(ns purelib.source.inventory
  "Lexical Lean declarations, scopes, members and protected syntax commands."
  (:require [clojure.string :as str] [purelib.source.text :as s] [purelib.source.lex :as lex]
            [purelib.validation :refer [require!]]))

(set! *warn-on-reflection* true)

(def decl-kinds "class\\s+inductive|def|abbrev|opaque|theorem|lemma|structure|class|inductive|instance|axiom|syntax|macro|elab|example")
(def decl (s/pattern (str "((?:@\\[[^\\n]*?\\]\\s*)*)((?:(?:public|private|protected|meta|unsafe|partial|nonrec|noncomputable|local|scoped)\\s+)*)(" decl-kinds ")\\b")))
(def import-pattern (s/pattern #"((?:public\s+)?(?:meta\s+)?import(?:\s+all)?)\s+([\w.]+)\s*$"))
(def command (s/pattern #"(?:namespace|end|section|mutual|open|export|variable|universe|attribute|set_option|local|scoped|notation|infix[lr]?|prefix|postfix|macro_rules|elab_rules|initialize|builtin_initialize)\b|#"))
(def syntax-command (s/pattern #"(?:@\[[^\]]*\]\s*)*(?:(?:public|private|protected|meta|unsafe|local|scoped)\s+)*(syntax|macro_rules|elab_rules|macro|elab|notation|infix[lr]?|prefix|postfix|declare_syntax_cat)\b"))
(def section-pattern (s/pattern #"(?:@\[[^\]]*\]\s*)*(?:(?:public|private|meta)\s+)?section(?:\s+\S+)?"))
(def ^:private whitespace-pattern (s/pattern #"\s+"))
(def ^:private component-pattern (s/pattern #"«[^»]+»|[^.]+"))
(def ^:private weak-namespace-pattern (s/pattern #"with_weak_namespace\b"))
(def ^:private inline-decl-pattern (s/pattern (str "\\bin\\s+(?:public\\s+|private\\s+)?(?:" decl-kinds ")\\b")))
(def ^:private bare-import-pattern (s/pattern #"(?:(?:public|meta)\s+)*import\b"))
(def ^:private section-name-pattern (s/pattern #"\bsection(?:\s+(\S+))?$"))
(def ^:private end-pattern (s/pattern #"end(?:\s+\S+)?"))
(def ^:private named-attr-pattern (s/pattern (str "\\(\\s*name\\s*:=\\s*(" (.pattern lex/name-pattern) ")\\s*\\)")))
(def modifiers #{"public" "private" "protected" "meta" "unsafe" "noncomputable" "partial" "nonrec" "local" "scoped"})
(defn normalized-mode [value] (str/join " " (str/split value whitespace-pattern)))
(defn previous-doc [docs code before prefix]
  (let [index (loop [a 0 z (count docs)]
                (if (= a z) (dec a) (let [m (quot (+ a z) 2)] (if (<= (:end (nth docs m)) before) (recur (inc m) z) (recur a m)))))]
    (loop [i index]
      (when (>= i 0)
        (let [t (nth docs i) prior? (<= (:end t) prefix)]
          (cond (s/blank? (s/sub code (:end t) (if prior? prefix before))) t
                prior? nil :else (recur (dec i))))))))
(defn anchor [code position]
  (loop [a position]
    (let [end (s/rtrim-end code a) previous (s/line-start code end)]
      (cond (modifiers (s/strip (s/sub code previous end))) (recur previous)
            (or (zero? end) (not= \] (s/char code (dec end)))) a
            :else (let [[j depth] (loop [j (- end 2) depth 1]
                                    (if (or (neg? j) (zero? depth)) [j depth]
                                      (recur (dec j) (+ depth (long (cond (= \] (s/char code j)) 1 (= \[ (s/char code j)) -1 :else 0))))))]
                    (if (or (pos? depth) (neg? j) (not= \@ (s/char code j))) a
                      (let [line (s/line-start code j)] (if (s/blank? (s/sub code line j)) (recur line) a))))))))
(defn body-start [code parent]
  (loop [i (:name_end parent) depth 0]
    (when (< i (:end parent))
      (let [ch (s/char code i) word (when (zero? depth) (s/match lex/name-pattern code i))]
        (cond word (if (= "where" (s/group word 0)) (:end word) (recur (:end word) depth))
              (and (zero? depth) (s/starts? code ":=" i)) (+ i 2)
              (and (zero? depth) (str/includes? (:kind parent) "inductive") (= ch \|)) i
              :else (recur (inc i) (+ depth (long (cond (#{\( \[ \{} ch) 1 (#{\) \] \}} ch) -1 :else 0)))))))))
(defn proof-bounds
  "Locate a declaration's top-level proof body within its original command."
  [code d key]
  (loop [i (:name_end d) depth 0]
    (require! (< i (:end d)) (str "proof scope has no top-level := body: " key))
    (let [ch (s/char code i) depth (+ depth (long (cond (#{\( \[ \{} ch) 1 (#{\) \] \}} ch) -1 :else 0)))
          word (when (and (zero? depth) (or (zero? i) (not (or (s/alnum? (s/char code (dec i))) (#{\_ \' \.} (s/char code (dec i))))))) (s/match lex/name-pattern code i))]
      (require! (not (and word (#{"let" "have"} (s/group word 0)))) (str "proof scope has an unsupported unparenthesized signature expression (" (s/group word 0) "): " key "; use a file or declaration opening"))
      (require! (not (and (zero? depth) (= ch \|) (s/blank? (s/sub code (s/line-start code i) i)))) (str "proof scope has equation clauses rather than a := body: " key))
      (require! (not (and (zero? depth) (s/starts? code "where" i) (or (zero? i) (s/white? (s/char code (dec i))))
                           (or (= (+ i 5) (s/length code)) (s/white? (s/char code (+ i 5)))))) (str "proof scope has a where body rather than a := body: " key))
      (if (and (zero? depth) (s/starts? code ":=" i)) [(loop [j (+ i 2)] (if (and (< j (:end d)) (s/white? (s/char code j))) (recur (inc j)) j)) (:end d)] (recur (inc i) depth)))))
(def member-modifiers (s/pattern #"(?:(?:@\[[^\]]*\]|private|protected|public|meta|unsafe)\s+)*"))
(defn keyed [rows]
  (let [counts (frequencies (map :name rows))]
    (mapv #(assoc % :key (if (= 1 (counts (:name %))) (:name %) (str (:name %) "@" (:line %)))) rows)))
(defn child-inventory [text code tokens declarations]
  (let [children (volatile! []) unsupported (volatile! []) docs (filterv #(= "doc" (:kind %)) tokens)]
    (doseq [parent declarations :when (#{"structure" "class" "inductive" "class inductive"} (:kind parent))]
      (let [inductive? (str/includes? (:kind parent) "inductive")
            warning (fn [offset reason] (vswap! unsupported conj {:parent (:key parent) :line (s/line-number text offset) :reason reason}))]
        (when-some [body (body-start code parent)]
          (loop [offset body field-column nil last-child nil]
            (when (< offset (:end parent))
              (let [e (s/find code "\n" offset (:end parent)) e (if (neg? e) (:end parent) e)
                    line-start (s/line-start code offset) fragment (s/sub code offset e)
                    head-start (+ offset (- (s/length fragment) (s/length (s/lstrip fragment))))
                    head (s/sub code head-start e)
                    member (when (and inductive? (str/starts-with? head "|"))
                             (loop [p (inc head-start) depth 0]
                               (when (< p e)
                                 (let [ch (s/char code p) suffix (when (and (zero? depth) (= ch \|) (s/white? (s/char code (dec p)))) (s/lstrip (s/sub code (inc p) e)))]
                                   (if (and (seq suffix) (or (s/match lex/name-pattern suffix) (str/starts-with? suffix "@["))) p
                                     (recur (inc p) (+ depth (long (cond (#{\( \[ \{} ch) 1 (#{\) \] \}} ch) -1 :else 0)))))))))
                    e (or member e) head (s/sub code head-start e) next-offset (or member (inc e))
                    raw (s/sub text line-start e) original-column (- (s/length raw) (s/length (s/lstrip raw)))
                    inline? (and (< line-start body) (not (s/blank? (s/sub code line-start body))))
                    column (if inline? (- head-start line-start) original-column)]
                (cond
                  (empty? head) (recur next-offset field-column last-child)
                  (or (str/starts-with? head "deriving ") (and (not inline?) (<= column (:column parent)) (not (str/starts-with? head "|")))) nil
                  (and inductive? (not (str/starts-with? head "|"))) (do (when-not last-child (warning head-start "expected a leading | constructor")) (recur next-offset field-column last-child))
                  (and (not inductive?) field-column (not inline?) (> column field-column)) (recur next-offset field-column last-child)
                  (and (not inductive?) field-column (< column field-column) (not (:inline_header last-child)))
                  (do (warning head-start "inconsistent field indentation") (recur next-offset field-column last-child))
                  :else
                  (let [field-column (if inductive? field-column (if (or (nil? field-column) (< column field-column)) column field-column))
                        cursor (loop [i (+ head-start (if inductive? 1 0))] (if (and (< i e) (s/white? (s/char code i))) (recur (inc i)) i))
                        cursor (:end (s/match member-modifiers code cursor e)) match (s/match lex/name-pattern code cursor e)
                        tail (when match (s/lstrip (s/sub code (:end match) e)))
                        kind (if (or inductive? (and tail (str/starts-with? tail "::"))) "constructor" "field")]
                    (cond
                      (nil? match) (do (warning head-start "unsupported member head (grouped binders, attributes or computed fields)") (recur next-offset field-column last-child))
                      (and (not inductive?) (= kind "field") (seq tail) (not (some #(str/starts-with? tail %) [":" "(" "{" "["])))
                      (do (warning head-start "unsupported field head; expected a single field name and signature") (recur next-offset field-column last-child))
                      :else
                      (let [leaf (s/group match 0) doc (previous-doc docs code (:start match) head-start)
                            full (if (str/starts-with? leaf "_root_.") (subs leaf 7) (str (:name parent) "." leaf))
                            child {:name full :key full :parent (:key parent) :kind kind :line (s/line-number text (:start match))
                                   :name_start (:start match) :name_end (:end match) :anchor (if doc (:start doc) head-start)
                                   :attribute_start head-start :doc doc :inline_header (boolean inline?)}]
                        (vswap! children conj child) (recur next-offset field-column child)))))))))))
    [(keyed @children) @unsupported]))
(defn inventory
  ([value] (let [text (s/source value) initial (lex/lex text)] (inventory text initial (lex/masked text initial))))
  ([value initial masked]
  (let [text (s/source value)
        spans (loop [search 0 out []]
                (let [a (s/find masked "`(" search)]
                  (if (neg? a) out
                    (let [end (loop [j (+ a 2) depth 1]
                                (require! (or (zero? depth) (< j (s/length masked))) (str "unclosed syntax quotation at offset " a))
                                (if (zero? depth) j (recur (inc j) (+ depth (case (s/char masked j) \( 1 \) -1 0)))))]
                      (recur (long end) (conj out [a end]))))))
        tokens (if (empty? spans) initial
                 (vec (sort-by :start (concat (remove (fn [t] (some (fn [[a b]] (<= a (:start t) (dec b))) spans)) initial)
                                             (map (fn [[a b]] {:kind "quotation" :start a :end b :text (s/sub text a b)}) spans)))))
        code (if (seq spans) (lex/masked text tokens) masked) docs (filterv #(= "doc" (:kind %)) tokens)
        imports (volatile! []) declarations (volatile! []) commands (volatile! []) boundaries (volatile! []) syntax (volatile! [])
        scopes (volatile! []) namespace (volatile! "")
        components #(if (seq %) (mapv (fn [m] (s/group m 0)) (s/all component-pattern %)) [""])
        push-scope (fn [header ns?] (doseq [part (components header)] (vswap! scopes conj [part @namespace]) (when ns? (vreset! namespace (str/join "." (remove empty? [@namespace part]))))))]
    (loop [lines (seq (s/lines code)) number 1 position 0]
      (when lines
        (let [line (s/source (first lines)) stripped (s/strip line) leading (- (s/length line) (s/length (s/lstrip line))) start (+ position leading)
              _ (require! (not (s/match weak-namespace-pattern stripped)) (str "with_weak_namespace requires elaborator-backed command scope at line " number))
              _ (require! (not (s/search inline-decl-pattern stripped))
                            (str "inline declaration wrapper at line " number "; put the declaration on its own line before review"))
              syntax-match (s/match syntax-command stripped)]
          (when syntax-match (vswap! syntax conj [position leading number (s/group syntax-match 1)]) (vswap! boundaries conj [position leading]))
          (when (s/match command stripped) (vswap! boundaries conj [position leading]))
          (require! (or (not (s/match bare-import-pattern stripped)) (s/full? import-pattern stripped))
                      (str "unsupported import layout at line " number "; use one complete import per line"))
          (cond
            (s/full? import-pattern stripped)
            (let [m (s/match import-pattern stripped)] (vswap! imports conj {:module (s/group m 2) :mode (normalized-mode (s/group m 1)) :start start :end (+ position (s/length (s/rstrip line))) :line number})
              (vswap! commands conj [position (+ position (s/length line))]))
            (str/starts-with? stripped "namespace ") (do (push-scope (second (str/split stripped whitespace-pattern)) true) (vswap! commands conj [position (+ position (s/length line))]))
            (s/full? section-pattern stripped) (push-scope (or (s/group (s/search section-name-pattern stripped) 1) "") false)
            (= stripped "mutual") (vswap! scopes conj ["" @namespace])
            (s/full? end-pattern stripped)
            (let [header (s/strip (subs stripped 3)) parts (components header) n (count parts)]
              (require! (and (<= n (count @scopes)) (= parts (mapv first (take-last n @scopes)))) (str "end scope header mismatch at line " number ": " (if (seq header) header "<anonymous>")))
              (dotimes [_ n] (vreset! namespace (second (peek @scopes))) (vswap! scopes pop)) (vswap! commands conj [position (+ position (s/length line))]))
            (or (str/starts-with? stripped "open ") (str/starts-with? stripped "export ")) (vswap! commands conj [position (+ position (s/length line))]))
          (when-some [m (s/match decl (s/lstrip line))]
            (let [after (+ start (:end m)) tail (s/sub code after (+ position (s/length line))) kind (s/group m 3)
                  anonymous? (#{"instance" "syntax" "macro" "elab" "example"} kind)
                  name-tail (if anonymous? tail (s/sub code after)) offset (+ after (- (s/length name-tail) (s/length (s/lstrip name-tail))))
                  token (s/match lex/name-pattern code offset)
                  named (when (and anonymous? (not= kind "example")) (s/search named-attr-pattern tail))
                  [leaf name-start name-end]
                  (cond named [(s/group named 1) (+ after (first (nth (:spans named) 1))) (+ after (second (nth (:spans named) 1)))]
                        (and token (not (#{"syntax" "macro" "elab" "example"} kind))
                             (not (and anonymous? (or (some #(str/starts-with? (s/lstrip tail) %) ["(" "[" "\""]) (= "where" (s/group token 0)))))) [(s/group token 0) (:start token) (:end token)]
                        :else (do (require! anonymous? (str "cannot locate declaration name at line " number)) [(str kind "@" number) after after]))
                  full (if (str/starts-with? leaf "_root_.") (subs leaf 7) (str/join "." (remove empty? [@namespace leaf])))
                  a (anchor code position) doc (previous-doc docs code a a)]
              (vswap! declarations conj {:name full :kind kind :line number :start start :column leading
                                        :anchor (if doc (:start doc) a) :attribute_start a :name_start name-start :name_end name-end :doc doc})))
          (recur (next lines) (inc number) (long (+ position (long (s/length line))))))))
    (let [decls (keyed @declarations)
          decls (mapv (fn [i d] (let [end (if (< (inc i) (count decls)) (:anchor (nth decls (inc i))) (s/length text))]
                                  (assoc d :end (reduce min end (for [[a col] @boundaries :when (and (< (:start d) a end) (<= col (:column d)))] a))))) (range) decls)
          starts (concat @boundaries (map (juxt :anchor :column) decls) (map #(vector (:start %) 0) @imports))
          syntax (mapv (fn [[a col line kind]] {:start a :end (reduce min (s/length text) (for [[z indent] starts :when (and (< a z) (<= indent col))] z)) :line line :kind kind}) @syntax)
          [children unsupported] (child-inventory text code tokens decls)]
      (with-meta {:imports @imports :declarations decls :children children :unsupported_children unsupported :commands @commands :syntax_commands syntax :tokens tokens}
        {:text text :code code :raw-tokens initial :raw-code masked})))))
