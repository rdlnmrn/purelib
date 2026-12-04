(ns purelib.source.namespace-prefixes
  "Rank disjoint namespace-shaped source occurrences, retaining codepoint positions."
  (:require [clojure.string :as str] [purelib.source.facts :as facts] [purelib.source.text :as s]
            [purelib.source.lex :as lex] [purelib.file-input :as file]
            [purelib.unicode :as unicode] [purelib.validation :refer [require!]]))

(set! *warn-on-reflection* true)

(def lower-roots #{"formalisations" "papers" "scripts" "checkpoint" "observations" "saved" "benchmarks" "profiling"})
(def command (s/pattern "(?m)^[ \\t]*(?:(?:public|private|meta)\\s+)*(import|namespace|section|open|export|end|with_weak_namespace)\\b[^\\n]*"))
(def notation (s/pattern "(?m)^[ \\t]*(?:(?:public|private|local|scoped|meta)[ \\t]+)*(?:notation|infixl|infixr|infix|prefix|postfix)\\b"))
(def decl-start (s/pattern "(?:(?:public|private|protected|meta|unsafe|partial|noncomputable)[ \\t]+)*(?:def|abbrev|opaque|theorem|lemma|structure|inductive|class|instance|axiom)\\b"))
(def declaration (s/pattern (str "\\b(?:class\\s+inductive|def|abbrev|opaque|theorem|lemma|structure|inductive|class|instance|axiom)\\s+(" (.pattern lex/name-pattern) ")")))
(def defaults {:min_uses 6 :min_components 3 :min_prefix_chars 24 :min_lines 3})
(defn thresholds [overrides]
  (let [value (merge defaults overrides)]
    (require! (and (every? integer? (vals value)) (>= (:min_uses value) 2)
                     (every? pos? (map value [:min_components :min_prefix_chars :min_lines])))
                "min-uses must be at least 2; other thresholds must be positive") value))
(defn cp-count [^String value] (.codePointCount value 0 (.length value)))
(defn indentation [value] (- (cp-count value) (cp-count (s/lstrip value))))
(defn line-end [code position] (let [end (s/find code "\n" position)] (if (neg? end) (s/length code) end)))
(defn depth-change [value braces?]
  (reduce (fn [depth ch] (+ depth (cond (#{\( \[} ch) 1 (#{\) \]} ch) -1
                                       (and braces? (= ch \{)) 1 (and braces? (= ch \})) -1 :else 0)))
          0 (str/replace value #"«[^»]*»" "")))
(defn notation-spans [code]
  (mapv (fn [match]
          (let [start (:start match) indent (indentation (s/sub code start (:end match))) finish (line-end code (:end match))]
            [start (loop [finish finish position (inc finish) depth (depth-change (s/sub code start finish) true)]
                     (if (>= position (s/length code)) finish
                       (let [end (line-end code position) line (s/sub code position end) stripped (s/lstrip line)
                             boundary (or (str/starts-with? stripped "@[") (str/starts-with? stripped "#") (s/match decl-start stripped))]
                         (cond (empty? stripped) (recur finish (inc end) depth)
                               (and (zero? depth) (or boundary (<= (indentation line) indent))) finish
                               :else (recur end (inc end) (+ depth (depth-change line true)))))))]))
        (s/all notation code)))
(defn lower-bound [^ints values value]
  (let [index (s/offset-index values value)] (if (neg? index) (bit-not index) index)))
(defn command-spans [code tokens]
  (let [visible (filterv #(and (= "ident" (:kind %)) (not (s/white? (s/char code (:start %))))) tokens)
        ins (int-array (map :start (filter #(= "in" (:text %)) visible)))
        commands (reduce (fn [commands token]
                           (if (and (= "open" (:text token)) (not (contains? commands (:start token))))
                             (assoc commands (:start token) [(:start token) (line-end code (:end token)) "open"]) commands))
                         (into (sorted-map) (for [match (s/all command code)]
                                             [(first (nth (:spans match) 1)) [(:start match) (:end match) (s/group match 1)]])) visible)
        spans
        (into (notation-spans code)
          (for [[keyword [start finish kind]] commands
                :let [indent (indentation (s/sub code (s/line-start code keyword) keyword))
                      local-index (lower-bound ins keyword) local-in (when (< local-index (alength ins)) (aget ins local-index))
                      finish
                      (loop [finish finish position (inc finish) depth (depth-change (s/sub code keyword finish) false)]
                        (if (>= position (s/length code)) finish
                          (let [end (line-end code position) line (s/sub code position end) stripped (s/lstrip line)
                                word (or (s/group (s/match lex/name-pattern stripped) 0) "")
                                clause? (#{"renaming" "hiding" "scoped" "in"} word)
                                boundary (or (str/starts-with? stripped "@[") (str/starts-with? stripped "#")
                                             (and (seq word) (Character/isLowerCase (.codePointAt ^String word 0)) (not (lower-roots word)) (not clause?)))]
                            (cond (empty? stripped) (recur finish (inc end) depth)
                                  (and (zero? depth) (or boundary (and (<= (indentation line) indent) (not clause?)))) finish
                                  (and (= kind "open") local-in (< local-in end)) end
                                  :else (recur end (inc end) (+ depth (depth-change line false)))))))
                      finish (if (and (= kind "open") local-in (< local-in finish)) (+ local-in 2) finish)]]
            [start finish]))]
    (reduce (fn [merged [start finish]]
              (if (and (seq merged) (<= start (second (peek merged))))
                (conj (pop merged) [(first (peek merged)) (max finish (second (peek merged)))]) (conj merged [start finish])))
            [] (sort spans))))
(defn upper-first? [^String value]
  (let [value (if (str/starts-with? value "«") (subs value 1) value)]
    (and (seq value) (Character/isUpperCase (.codePointAt ^String value 0)))))
(defn references [value]
  (let [analysis (facts/prepare value) text (:text analysis) tokens (:tokens analysis) code @(:quoted analysis)
        blocked (command-spans code tokens) starts (int-array (map first blocked))
        declarations (set (map #(first (nth (:spans %) 1)) (s/all declaration code)))]
    (into []
      (keep (fn [token]
              (when (and (= "ident" (:kind token)) (str/includes? (:text token) ".") (not (s/white? (s/char code (:start token)))))
                (let [index (let [i (s/offset-index starts (:start token))] (if (neg? i) (dec (bit-not i)) i))]
                  (when (and (not (and (>= index 0) (< (:start token) (second (nth blocked index)))))
                             (not (declarations (:start token)))
                             (not (and (pos? (:start token)) (#{(char 96) \$} (s/char text (dec (:start token)))))))
                    (let [name (str/replace-first (:text token) #"^_root_\." "")
                          parts (vec (re-seq #"«[^»]*»|[^.]+" name))
                          first-name (str/replace-first (first parts) #"^«" "")]
                      (when (or (upper-first? (first parts)) (lower-roots first-name))
                        {:name (:text token) :parts parts :namespace_length (inc (count (take-while upper-first? (butlast (rest parts)))))
                         :line (s/line-number text (:start token)) :column (- (:start token) (s/rfind text "\n" (:start token)))
                         :start (:start token) :end (:end token)}))))))
            tokens))))
(defn inspect-source
  ([path value] (inspect-source path value defaults))
  ([path value requested]
   (let [analysis (facts/prepare value)]
     (inspect-source path analysis requested (file/sha256-text (s/text (:text analysis))))))
  ([path value requested source-sha256]
   (let [thresholds (thresholds requested) analysis (facts/prepare value) refs (references analysis)
         groups (reduce-kv (fn [groups index ref]
                             (reduce (fn [groups length]
                                       (let [prefix (str/join "." (take length (:parts ref)))]
                                         (if (>= (cp-count prefix) (:min_prefix_chars thresholds)) (update groups prefix (fnil conj []) index) groups)))
                                     groups (range (:min_components thresholds) (inc (min (dec (count (:parts ref))) (:namespace_length ref))))))
                           {} refs)
         findings
         (loop [groups groups claimed #{} findings []]
           (let [candidates (for [[prefix indices] groups :let [available (filterv #(not (claimed %)) indices) lines (vec (sort (set (map #(get-in refs [% :line]) available))))]
                                  :when (and (>= (count available) (:min_uses thresholds)) (>= (count lines) (:min_lines thresholds)))]
                              {:prefix prefix :indices available :lines lines :score (* (dec (count available)) (inc (cp-count prefix)))})
                 winner (first (sort (fn [a b] (let [order (compare (:score b) (:score a))] (if (zero? order) (unicode/compare-points (:prefix a) (:prefix b)) order))) candidates))]
             (if-not winner findings
               (let [indices (:indices winner) examples (reduce (fn [rows i] (let [row (nth refs i)]
                                                                             (if (some #(= (:name %) (:name row)) rows) rows
                                                                               (conj rows (select-keys row [:name :line :column]))))) [] indices)]
                 (recur (dissoc groups (:prefix winner)) (into claimed indices)
                        (conj findings {:prefix (:prefix winner) :uses (count indices) :lines (:lines winner)
                                        :repeated_chars (:score winner) :examples (vec (take 3 examples))}))))))]
     {:path path :source_sha256 source-sha256 :qualified_references (count refs) :prefixes findings
      :repeated_chars (reduce + (map :repeated_chars findings))})))
