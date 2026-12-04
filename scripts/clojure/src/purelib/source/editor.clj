(ns purelib.source.editor
  "Reviewed Lean source edits, with exact lineage, scope and prepared-payload checks."
  (:require [clojure.string :as str] [clojure.set :as set] [purelib.source.text :as s]
            [purelib.source.lex :as lex] [purelib.source.inventory :as inv] [purelib.source.labels :as labels]
            [purelib.json :as j] [purelib.artifacts.bytes :as b] [purelib.artifacts.names :as names] [purelib.file-input :as file]))

(set! *warn-on-reflection* true)

(def modes #{"import" "public import" "meta import" "public meta import" "import all" "public import all" "meta import all" "public meta import all" "remove"})
(def open-command (s/pattern (str "open\\s+(?:scoped\\s+)?" (.pattern lex/name-pattern)
  "(?:(?:\\s+" (.pattern lex/name-pattern) ")*|\\s*\\(\\s*" (.pattern lex/name-pattern) "(?:\\s+" (.pattern lex/name-pattern) ")*\\s*\\)|"
  "\\s+renaming\\s+" (.pattern lex/name-pattern) "\\s*(?:->|→)\\s*" (.pattern lex/name-pattern)
  "(?:\\s*,\\s*" (.pattern lex/name-pattern) "\\s*(?:->|→)\\s*" (.pattern lex/name-pattern) ")*)(?:\\s+in)?")))
(defn sha [value]
  (file/sha256-text (s/text value)))
(defn keyword-fields [value] (if (map? value) (into {} (map (fn [[k v]] [(if (string? k) (keyword k) k) v]) value)) value))
(defn decode-plan [value]
  (let [p (keyword-fields value)]
    (if-not (map? p) p
      (cond-> (reduce (fn [p k] (if (vector? (get p k)) (update p k #(mapv keyword-fields %)) p)) p [:imports :opens :open_edits :rewrites :declaration_renames])
        (map? (:prepared p)) (update :prepared #(let [v (keyword-fields %)] (cond-> v (vector? (:edits v)) (update :edits (fn [rows] (mapv keyword-fields rows))))))))))
(defn keys! [value allowed required where]
  (b/require! (map? value) (str where ": expected an object"))
  (b/require! (set/subset? (set (keys value)) allowed) (str where ": unknown keys " (set/difference (set (keys value)) allowed)))
  (b/require! (set/subset? required (set (keys value))) (str where ": missing keys " (set/difference required (set (keys value))))))
(defn nonempty! [value where] (b/require! (and (string? value) (not (s/blank? value))) (str where ": expected nonempty text")))
(defn name! [value where] (b/require! (and (string? value) (not (re-find #"[\r\n]" value)) (s/full? lex/name-pattern value)) (str where ": invalid Lean name " (pr-str value))))
(defn validate! [plan]
  (keys! plan #{:schema :path :source_sha256 :imports :opens :open_edits :rewrites :docstrings :review :prepared :declaration_renames :trim_trailing_whitespace :rewrite_calc_rhs :rewrite_type_rhs}
         #{:schema :path :source_sha256 :imports :opens :rewrites :docstrings :review} "plan")
  (b/require! (= 1 (:schema plan)) "unsupported schema")
  (doseq [flag [:trim_trailing_whitespace :rewrite_calc_rhs :rewrite_type_rhs]]
    (b/require! (boolean? (get plan flag false)) (str (name flag) ": expected a boolean")))
  (b/require! (s/full? #"[0-9a-f]{64}" (:source_sha256 plan)) "invalid source_sha256") (nonempty! (:review plan) "review")
  (let [renames (get plan :declaration_renames [])]
    (b/require! (vector? renames) "declaration_renames: expected a list")
    (doseq [row renames]
      (keys! row #{:from :to :reason} #{:from :to :reason} "declaration rename")
      (doseq [k [:from :to]] (b/require! (and (s/full? lex/name-pattern (get row k)) (not (str/starts-with? (get row k) "_root_."))) (str "declaration rename " (name k) ": expected an absolute declaration name without _root_")))
      (b/require! (not= (:from row) (:to row)) "declaration rename must change the name") (nonempty! (:reason row) "declaration rename reason"))
    (doseq [k [:from :to]] (b/require! (= (count renames) (count (set (map k renames)))) (str "duplicate declaration rename " (name k)))))
  (b/require! (vector? (get plan :open_edits [])) "open_edits: expected a list")
  (doseq [row (:open_edits plan)]
    (keys! row #{:from :to :count :reason} #{:from :to :count :reason} "open edit")
    (doseq [k [:from :to] :let [v (get row k) empty-to? (and (= k :to) (= "" v))]]
      (b/require! (and (string? v) (not (re-find #"[\r\n]" v))) (str "open edit " (name k) ": expected one command line"))
      (b/require! (or empty-to? (str/starts-with? v "open ")) "open edits only change open commands")
      (b/require! (not (or (str/includes? v "/-") (str/includes? v "--"))) "open edits cannot contain comments")
      (b/require! (or empty-to? (s/full? open-command v)) "unsupported open command syntax"))
    (b/require! (and (integer? (:count row)) (pos? (:count row))) "open edit count must be positive") (nonempty! (:reason row) "open edit reason"))
  (doseq [field [:imports :opens :rewrites]] (b/require! (vector? (get plan field)) (str (name field) ": expected a list")))
  (let [seen (volatile! #{})]
    (doseq [row (:imports plan)]
      (keys! row #{:module :mode :also :reason} #{:module :mode :reason} "import") (name! (:module row) "import.module")
      (b/require! (modes (:mode row)) (str "invalid import mode " (pr-str (:mode row))))
      (let [also (get row :also [])]
        (b/require! (and (vector? also) (every? #(and (string? %) ((disj modes "remove") %)) also)) "import.also: expected import modes")
        (b/require! (or (empty? also) (not= "remove" (:mode row))) "removed imports cannot have additional modes")
        (b/require! (= (count (set (cons (:mode row) also))) (inc (count also))) "duplicate import mode"))
      (nonempty! (:reason row) "import.reason") (b/require! (not (@seen (:module row))) (str "duplicate import decision: " (:module row))) (vswap! seen conj (:module row))))
  (let [aliases (volatile! #{})]
    (doseq [row (:opens plan)]
      (keys! row #{:namespace :names :renaming :scope :reason} #{:namespace :scope :reason} "open")
      (name! (:namespace row) "open.namespace") (nonempty! (:scope row) "open.scope") (nonempty! (:reason row) "open.reason")
      (b/require! (not (and (contains? row :names) (contains? row :renaming))) "choose names or renaming for an open")
      (when (contains? row :names)
        (b/require! (and (vector? (:names row)) (seq (:names row))) "open.names: expected nonempty list")
        (doseq [v (:names row)] (name! v "open.names")) (b/require! (= (count (set (:names row))) (count (:names row))) "duplicate selected open name"))
      (when (contains? row :renaming)
        (b/require! (and (map? (:renaming row)) (seq (:renaming row))) "open.renaming: expected nonempty map")
        (doseq [[k v] (:renaming row)] (name! k "renamed declaration") (name! v "alias")
          (b/require! (not (@aliases [(:scope row) v])) (str "duplicate alias: " v)) (vswap! aliases conj [(:scope row) v])))))
  (doseq [row (:rewrites plan)]
    (keys! row #{:from :to :scope :count :reason :match} #{:from :to :scope :count :reason} "rewrite")
    (b/require! (#{"exact" "prefix"} (get row :match "prefix")) "rewrite.match must be exact or prefix")
    (name! (:from row) "rewrite.from") (b/require! (str/includes? (:from row) ".") "rewrite.from must be qualified") (name! (:to row) "rewrite.to")
    (b/require! (not= (:from row) (:to row)) "rewrite must change its name")
    (b/require! (and (integer? (:count row)) (pos? (:count row))) "rewrite.count must be a positive integer")
    (nonempty! (:scope row) "rewrite.scope") (nonempty! (:reason row) "rewrite.reason"))
  (b/require! (map? (:docstrings plan)) "docstrings: expected declaration-to-text map")
  (doseq [[k v] (:docstrings plan)] (nonempty! k "docstring key") (nonempty! v (str "docstring for " k))
    (b/require! (not (or (str/includes? v "/-") (str/includes? v "-/"))) "docstrings must contain content without comment delimiters"))
  plan)
(defn instructions-hash [plan] (j/digest (dissoc plan :prepared) true))
(def ^:private module-header-pattern (s/pattern #"(?m)^module\s*$"))
(def ^:private trailing-whitespace-pattern (s/pattern #"[ \t]+(?=\n|\Z)"))
(defn compile-edits [plan value]
  (validate! plan) (b/require! (= (sha value) (:source_sha256 plan)) "source changed since review; inspect and review the new source")
  (let [text (s/source value) data (inv/inventory text) declarations (into {} (map (juxt :key identity) (:declarations data)))
        targets (into {} (map (juxt :key identity) (concat (:declarations data) (:children data)))) code (:code (meta data))
        edits (volatile! []) insertions (volatile! {})
        edit! (fn [a z after] (let [before (s/sub text a z)] (when (not= before after) (vswap! edits conj {:start a :end z :before before :after after}))))
        bounds (fn [scope] (cond (= scope "file") [0 (s/length text)]
                                (str/starts-with? scope "proof:") (let [key (subs scope 6)] (b/require! (contains? declarations key) (str "unknown proof scope: " key)) (inv/proof-bounds code (declarations key) key))
                                :else (do (b/require! (contains? declarations scope) (str "unknown or ambiguous declaration scope: " scope)) ((juxt :start :end) (declarations scope)))))
        decisions (into {} (map (juxt :module identity) (:imports plan))) actual (into {} (map (juxt :module identity) (:imports data)))
        render-import (fn [row] (str/join "\n" (map #(str % " " (:module row)) (cons (:mode row) (:also row))))) retained (volatile! #{})]
    (doseq [row (:declaration_renames plan)]
      (b/require! (contains? declarations (:from row)) (str "unknown declaration rename source: " (:from row)))
      (b/require! (not (contains? declarations (:to row))) (str "declaration rename target already exists: " (:to row)))
      (let [d (declarations (:from row))] (b/require! (< (:name_start d) (:name_end d)) "cannot rename an anonymous declaration") (edit! (:name_start d) (:name_end d) (str "_root_." (:to row)))))
    (b/require! (set/subset? (set (keys actual)) (set (keys decisions))) (str "missing import decisions: " (set/difference (set (keys actual)) (set (keys decisions)))))
    (doseq [row (:imports data) :let [module (:module row) decision (decisions module)]]
      (b/require! (or (<= (count (set (map :mode (filter #(= module (:module %)) (:imports data))))) 1) (contains? decision :also))
                  (str "mixed import modes for " module "; explicitly supply also, even if empty"))
      (edit! (:start row) (:end row) (if (or (= "remove" (:mode decision)) (@retained module)) "" (render-import decision))) (vswap! retained conj module))
    (let [header-end (reduce max 0 (map (fn [row] (let [i (s/find text "\n" (:end row))] (if (neg? i) (s/length text) (inc i)))) (:imports data)))
          header-end (if (pos? header-end) header-end
                       (let [header (s/search module-header-pattern code)]
                         (b/require! header "source needs an explicit module header")
                         (let [end (inc (s/find text "\n" (:start header)))] (b/require! (pos? end) "module header needs a following newline") end)))
          additions (for [row (:imports plan) :when (and (not (contains? actual (:module row))) (not= "remove" (:mode row)))] (str (render-import row) "\n"))
          replaced (volatile! #{}) seen (volatile! #{})]
      (b/require! (not-any? #(and (= "remove" (:mode %)) (not (contains? actual (:module %)))) (:imports plan)) "cannot remove an absent import")
      (when (seq additions) (vswap! insertions assoc header-end (str/join additions)))
      (doseq [row (:open_edits plan)]
        (let [matched (filterv (fn [[a z]] (= (:from row) (s/strip (s/sub code a z)))) (:commands data))]
          (b/require! (= (count matched) (:count row)) (str "open edit " (:from row) ": expected " (:count row) " occurrences, found " (count matched)))
          (doseq [[a z] matched :let [fragment (s/sub code a z)]]
            (edit! (+ a (- (s/length fragment) (s/length (s/lstrip fragment)))) (+ a (s/length (s/rstrip fragment))) (:to row)) (vswap! replaced conj [a z]))))
      (doseq [row (:opens plan) :let [scope (:scope row) _ (bounds scope)
                                     rendered (str "open " (:namespace row)
                                                   (when (contains? row :names) (str " (" (str/join " " (:names row)) ")"))
                                                   (when (contains? row :renaming) (str " renaming " (str/join ", " (map (fn [[a z]] (str a " -> " z)) (sort-by key names/string-compare (:renaming row)))))))]]
        (b/require! (not (@seen [scope rendered])) "duplicate open instruction") (vswap! seen conj [scope rendered])
        (b/require! (not-any? (fn [[a z]] (and (not (@replaced [a z])) (= rendered (s/strip (s/sub code a z))))) (:commands data)) (str "open already exists: " rendered))
        (let [[offset fragment] (cond (= scope "file") [header-end (str "\n" rendered "\n")]
                                      (str/starts-with? scope "proof:") [(first (bounds scope)) (str rendered " in ")]
                                      :else [(:anchor (declarations scope)) (str rendered " in\n")])]
          (vswap! insertions update offset #(str % fragment)))))
    (let [protected (concat (:commands data) (map (juxt :name_start :name_end) (concat (:declarations data) (:children data))))
          protected-labels (labels/assignment-labels text (:tokens data) plan data) counts (long-array (count (:rewrites plan))) syntax-counts (long-array (count (:rewrites plan)))
          ranges (mapv #(bounds (:scope %)) (:rewrites plan))]
      (doseq [token (:tokens data) :when (and (= "ident" (:kind token)) (not-any? (fn [[a z]] (<= a (:start token) (dec z))) protected)
                                                   (not (protected-labels (:start token))) (not (labels/quoted? text (:start token))))]
        (let [candidates (sort-by (comp - first)
                          (for [[i row] (map-indexed vector (:rewrites plan)) :let [[a z] (nth ranges i)]
                                :when (and (<= a (:start token) (dec z)) (or (= (:text token) (:from row))
                                          (and (= "prefix" (get row :match "prefix")) (str/starts-with? (:text token) (str (:from row) ".")))))]
                            [(s/length (:from row)) i row]))]
          (when (seq candidates)
            (b/require! (or (= 1 (count candidates)) (not= (ffirst candidates) (first (second candidates)))) (str "overlapping rewrite instructions at offset " (:start token)))
            (let [[_ i row] (first candidates)]
              (if (some #(<= (:start %) (:start token) (dec (:end %))) (:syntax_commands data)) (aset-long syntax-counts i (inc (aget syntax-counts i)))
                (do (edit! (:start token) (:end token) (str (:to row) (s/sub (:text token) (s/length (:from row))))) (aset-long counts i (inc (aget counts i)))))))))
      (doseq [[i row] (map-indexed vector (:rewrites plan))]
        (b/require! (= (aget counts i) (:count row)) (str "rewrite " (:from row) ": expected " (:count row) " references, found " (aget counts i)
          (when (pos? (aget syntax-counts i)) (str "; " (aget syntax-counts i) " references are in protected syntax commands (notation, macro or elaborator)")))))
      (doseq [[key doc] (:docstrings plan)]
        (b/require! (contains? targets key) (str "unknown or ambiguous docstring declaration: " key))
        (let [d (targets key) rendered (str "/-- " (s/strip doc) " -/")]
          (if-some [old (:doc d)] (edit! (:start old) (:end old) rendered)
            (vswap! insertions update (:attribute_start d) #(str % rendered (if (contains? d :parent) " " "\n"))))))
      (doseq [[offset value] @insertions] (edit! offset offset value))
      (when (:trim_trailing_whitespace plan)
        (doseq [m (s/all trailing-whitespace-pattern text) :let [a (:start m) z (:end m)]
                :when (and (not-any? #(and (< (:start %) z) (< a (:end %))) (:tokens data))
                           (not-any? #(and (< (:start %) z) (< a (:end %))) @edits))] (edit! a z "")))
      (let [edits (vec (sort-by (juxt :start :end) @edits))]
        (doseq [[a z] (partition 2 1 edits)] (b/require! (<= (:end a) (:start z)) (str "overlapping edits at offsets " (:start a) " and " (:start z)))) edits))))
(defn apply-edits [value edits]
  (reduce (fn [text row] (b/require! (= (s/sub text (:start row) (:end row)) (:before row)) "edit no longer matches source")
            (str (s/sub text 0 (:start row)) (:after row) (s/sub text (:end row)))) (s/text value) (rseq (vec edits))))
(defn prepare [plan text]
  (let [edits (compile-edits plan text) result (apply-edits text edits)]
    [(assoc plan :prepared {:instructions_sha256 (instructions-hash plan) :result_sha256 (sha result) :edits edits}) result]))
(defn recover-original [plan value]
  (validate! plan) (b/require! (contains? plan :prepared) "prior plan is not prepared")
  (let [text (s/text value) prepared (:prepared plan) _ (b/require! (= (sha text) (:result_sha256 prepared)) "source is not the prior plan result")
        shifted (loop [rows (:edits prepared) delta 0 out []]
                  (if (empty? rows) out
                    (let [row (first rows)]
                      (keys! row #{:start :end :before :after} #{:start :end :before :after} "prepared edit")
                      (b/require! (and (integer? (:start row)) (integer? (:end row)) (<= 0 (:start row) (:end row))) "invalid prepared edit offsets")
                      (b/require! (and (string? (:before row)) (string? (:after row))) "invalid prepared edit text")
                      (recur (next rows) (long (+ delta (- (long (s/length (:after row))) (long (s/length (:before row)))))) (conj out [(+ (:start row) delta) row])))))
        original (reduce (fn [text [start row]]
                           (b/require! (= (s/sub text start (+ start (s/length (:after row)))) (:after row)) "applied edit does not match prepared payload")
                           (str (s/sub text 0 start) (:before row) (s/sub text (+ start (s/length (:after row)))))) text (rseq shifted))
        [fresh result] (prepare plan original)]
    (b/require! (and (= (:prepared fresh) prepared) (= result text)) "prepared edits do not match reviewed instructions") original))
(defn reviewed-input
  ([plan text] (reviewed-input plan text nil))
  ([plan text prior]
   (if ((set [(:source_sha256 plan) (get-in plan [:prepared :result_sha256])]) (sha text)) text
     (do (b/require! prior "source differs from the reviewed original and result; supply its prior plan")
         (b/require! (and (= (:path prior) (:path plan)) (= (:source_sha256 prior) (:source_sha256 plan))) "prior plan must describe the same file and reviewed original")
         (recover-original prior text)))))
(defn require-documentation [text]
  (let [data (inv/inventory text) missing (mapv :key (remove :doc (concat (:declarations data) (:children data))))]
    (b/require! (empty? (:unsupported_children data)) (str "unsupported member forms: " (:unsupported_children data)))
    (b/require! (empty? missing) (str "missing docstrings: " missing))))
(defn apply-plan [plan text]
  (validate! plan) (b/require! (contains? plan :prepared) "plan is not prepared; run prepare first")
  (let [prepared (:prepared plan)]
    (keys! prepared #{:instructions_sha256 :result_sha256 :edits} #{:instructions_sha256 :result_sha256 :edits} "prepared")
    (b/require! (= (:instructions_sha256 prepared) (instructions-hash plan)) "instructions changed after preparation; prepare again")
    (if (= (sha text) (:result_sha256 prepared)) (do (recover-original plan text) text)
      (let [[fresh result] (prepare plan text)] (b/require! (= (:prepared fresh) prepared) "prepared edits do not match reviewed instructions") result))))
