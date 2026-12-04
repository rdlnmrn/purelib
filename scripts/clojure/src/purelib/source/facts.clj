(ns purelib.source.facts
  "One lexical observation for Lean header, policy, naming and scope consumers."
  (:require [clojure.string :as str] [purelib.source.text :as s] [purelib.source.lex :as lex]
            [purelib.source.inventory :as inventory] [purelib.validation :refer [require!]]))

(set! *warn-on-reflection* true)

(def tick (str (char 96)))
(def labeled-quote (s/pattern (str tick "\\(\\s*\\w+\\s*\\|")))
(defn mask-quotes [code labeled?]
  (let [out (StringBuilder.) n (s/length code)]
    (loop [cursor 0]
      (let [start (if labeled? (:start (s/search labeled-quote code cursor n)) (let [i (s/find code (str tick "(") cursor)] (when-not (neg? i) i)))]
        (if (nil? start) (if (zero? cursor) code (do (.append out ^String (s/sub code cursor)) (s/source (str out))))
          (let [end (loop [i (+ start 2) depth 1]
                      (require! (or (zero? depth) (< i n)) "unterminated Lean syntax quotation")
                      (if (zero? depth) i (recur (inc i) (+ depth (case (s/char code i) \( 1 \) -1 0)))))]
            (.append out ^String (s/sub code cursor start))
            (.append out ^String (lex/blank-literal (s/sub code start end)))
            (recur (long end))))))))
(declare parse-imports)
(defrecord Analysis [text tokens code quoted labeled inventory imports])
(defn prepare [value]
  (if (instance? Analysis value) value
    (let [text (s/source value) tokens (lex/lex text) code (lex/masked text tokens)]
      (->Analysis text tokens code (delay (mask-quotes code false)) (delay (mask-quotes code true))
                  (delay (inventory/inventory text tokens code)) (delay (parse-imports code))))))
(defn code
  ([value] (:code (prepare value)))
  ([value quoted?] (let [analysis (prepare value)] (if quoted? @(:labeled analysis) (:code analysis)))))
(def import-pattern (s/pattern "(?:(public|private)\\s+)?(?:(meta)\\s+)?import(?:\\s+(all))?(?:\\s+(.+))?"))
(def header-commands (set (str/split "module prelude public private meta import namespace section end open export def theorem lemma abbrev opaque structure inductive class instance example variable variables universe universes set_option attribute initialize builtin_initialize run_cmd run_meta run_elab elab syntax macro macro_rules local scoped protected unsafe partial noncomputable mutual deriving" #" ")))
(def ^:private whitespace-pattern (s/pattern "\\s+"))
(defn header-names [value]
  (when value
    (let [names (str/split (s/strip value) whitespace-pattern)]
      (when (and (seq names) (every? #(and (s/full? lex/name-pattern %) (not (header-commands %))) names)) (vec names)))))
(defn- parse-imports [code]
  (let [lines (s/lines code)]
    (loop [index 0 out []]
      (if (>= index (count lines)) out
        (let [raw (nth lines index) line (s/strip raw) index (inc index)]
          (if (or (empty? line) (#{"module" "prelude"} line)) (recur index out)
            (if-let [match (when (s/full? import-pattern line) (s/match import-pattern line))]
              (let [mode (str/join " " (keep #(s/group match %) [1 2 3])) mode (if (empty? mode) "ordinary" mode)
                    modules (if (s/group match 4) (header-names (s/group match 4)) [])
                    indent (- (s/length raw) (s/length (s/lstrip raw)))]
                (if (nil? modules) out
                  (let [[index modules]
                        (loop [index index modules modules]
                          (if (>= index (count lines)) [index modules]
                            (let [raw (nth lines index) line (s/strip raw)]
                              (cond (empty? line) (recur (inc index) modules)
                                    (and (seq modules) (<= (- (s/length raw) (s/length (s/lstrip raw))) indent)) [index modules]
                                    :else (if-let [extra (header-names line)] (recur (inc index) (into modules extra)) [index modules])))))]
                    (if (empty? modules) out (recur (long index) (into out (map #(vector % mode) modules)))))))
              out)))))))
(defn imports [value]
  @(:imports (prepare value)))
