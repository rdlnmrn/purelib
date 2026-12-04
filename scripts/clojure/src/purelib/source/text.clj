(ns purelib.source.text
  "Unicode codepoint offsets over immutable JVM source strings."
  (:refer-clojure :exclude [char find re-matches])
  (:require [clojure.string :as str])
  (:import [java.util.regex Pattern Matcher]))

(set! *warn-on-reflection* true)

(defrecord Source [^String text size ^ints offsets ^ints line-starts])

(defn- astral-offsets [^String text n]
  (let [offsets (int-array (inc n))]
    (loop [i 0 u 0]
      (aset-int offsets i u)
      (when (< i n)
        (recur (inc i) (+ u (Character/charCount (.codePointAt text u))))))
    offsets))

(defn- line-starts [^String text ^ints offsets]
  (loop [start 0 lines [0]]
    (let [next (.indexOf text "\n" (int start))]
      (if (neg? next)
        (int-array lines)
        (let [line (inc next)
              index (if offsets (+ (peek lines) (.codePointCount text start line)) line)]
          (recur line (conj lines index)))))))

(defn source [value]
  (if (instance? Source value) value
    (let [^String text value size (.length text) n (.codePointCount text 0 size)
          offsets (when (not= n size) (astral-offsets text n))]
      (->Source text n offsets (line-starts text offsets)))))
(defn text [value] (:text (source value)))
(defn length [value] (:size (source value)))
(defn utf16 [value i]
  (if-let [^ints offsets (:offsets (source value))] (aget offsets (int i)) i))
(defn offset-index
  "Locate an offset, returning the complement of its insertion index when absent."
  [^ints offsets target]
  (loop [start 0 end (alength offsets)]
    (if (= start end)
      (bit-not start)
      (let [mid (quot (+ start end) 2) value (aget offsets (int mid))]
        (cond
          (< value target) (recur (inc mid) end)
          (> value target) (recur start mid)
          :else mid)))))
(defn codepoint [value u]
  (if-let [offsets (:offsets (source value))] (offset-index offsets (int u)) u))
(defn char [value i]
  (let [s (source value) cp (.codePointAt ^String (:text s) (utf16 s i))] (if (<= cp 65535) (clojure.core/char cp) cp)))
(defn white? [ch]
  (when ch
    (let [v (int ch)]
      (if (< v 133)
        (or (<= 9 v 13) (<= 28 v 32))
        (or (<= 8192 v 8202)
            (case v
              (133 160 5760 8232 8233 8239 8287 12288) true
              false))))))
(defn alnum? [ch]
  (when ch
    (let [v (int ch)]
      (or (Character/isLetter v)
          (case (Character/getType v)
            (9 10 11) true ;; DECIMAL_DIGIT_NUMBER, LETTER_NUMBER, OTHER_NUMBER
            false)))))
(defn bound [n i] (max 0 (min n (if (neg? i) (+ n i) i))))
(defn sub
  ([value start] (sub value start (length value)))
  ([value start end] (let [s (source value) n (length s) a (bound n start) z (bound n end)]
                      (if (> a z) "" (.substring ^String (:text s) (utf16 s a) (utf16 s z))))))
(defn starts? [value prefix i] (.startsWith ^String (text value) ^String prefix (utf16 value i)))
(defn find
  ([value needle] (find value needle 0 (length value)))
  ([value needle start] (find value needle start (length value)))
  ([value ^String needle start end]
   (let [s (source value) u (.indexOf ^String (:text s) needle (int (utf16 s start)))]
     (if (or (neg? u) (> (+ u (.length needle)) (utf16 s end))) -1 (codepoint s u)))))
(defn rfind
  ([value needle end] (rfind value needle 0 end))
  ([value ^String needle start end]
   (let [s (source value) u (.lastIndexOf ^String (:text s) needle (int (- (utf16 s end) (.length needle))))]
     (if (< u (utf16 s start)) -1 (codepoint s u)))))
(defn lstrip [value] (let [s (source value)] (loop [i 0] (if (and (< i (length s)) (white? (char s i))) (recur (inc i)) (sub s i)))))
(defn rtrim-end [value end]
  (loop [i end] (if (and (pos? i) (white? (char value (dec i)))) (recur (dec i)) i)))
(defn rstrip [value] (let [s (source value)] (loop [i (length s)] (if (and (pos? i) (white? (char s (dec i)))) (recur (dec i)) (sub s 0 i)))))
(defn strip [value] (lstrip (rstrip value)))
(defn blank? [value]
  (let [s (source value) n (long (length s))]
    (loop [i 0]
      (if (< i n)
        (if (white? (char s i)) (recur (inc i)) false)
        true))))
(defn line-start [value i] (inc (rfind value "\n" i)))
(defn line-number [value i]
  (let [index (offset-index (:line-starts (source value)) (int i))]
    (if (neg? index) (dec (- index)) (inc index))))
(def ^:private line-break #"\r\n|[\n\u000B\u000C\r\u001C-\u001E\u0085\u2028\u2029]")
(defn lines
  "Mirror source splitlines with retained terminators, including CRLF and Unicode separators."
  [value]
  (let [^String raw (text value) ^Matcher breaks (re-matcher line-break raw)]
    (loop [start 0 out []]
      (if (.find breaks)
        (let [end (.end breaks)]
          (recur end (conj out (.substring raw start end))))
        (cond-> out (< start (.length raw)) (conj (.substring raw start)))))))
(def word "[\\p{L}\\p{N}_]")
(def whitespace "[\\x{9}-\\x{d}\\x{1c}-\\x{20}\\x{85}\\x{a0}\\x{1680}\\x{2000}-\\x{200a}\\x{2028}\\x{2029}\\x{202f}\\x{205f}\\x{3000}]")
(defn compile-pattern
  "Compile the editor's fixed Python-style Unicode character classes and word boundaries."
  [value]
  (let [raw (if (instance? Pattern value) (.pattern ^Pattern value) value)
        flags (if (instance? Pattern value) (.flags ^Pattern value) 0)
        raw (-> raw (str/replace "\\w" word) (str/replace "\\W" "[^\\p{L}\\p{N}_]")
                (str/replace "\\d" "\\p{Nd}") (str/replace "\\s" whitespace)
                (str/replace "\\S" (str "[^" (subs whitespace 1 (dec (count whitespace))) "]"))
                (str/replace "\\b" (str "(?:(?<=" word ")(?!" word ")|(?<!" word ")(?=" word "))"))
                (str/replace "\\Z" "\\z"))]
    (Pattern/compile raw flags)))
(def pattern (memoize compile-pattern))
(defn observed [s ^Matcher matcher]
  (let [n (inc (.groupCount matcher)) spans (mapv (fn [i]
                                                    (let [g (int i)]
                                                      [(when-not (neg? (.start matcher g)) (codepoint s (.start matcher g)))
                                                       (when-not (neg? (.end matcher g)) (codepoint s (.end matcher g)))]))
                                                  (range n))]
    {:start (ffirst spans) :end (second (first spans)) :groups (mapv #(.group matcher (int %)) (range n)) :spans spans}))
(defn group [match i] (get (:groups match) i))
(defn match
  ([p value] (match p value 0 (length value)))
  ([p value start] (match p value start (length value)))
  ([^Pattern p value start end] (let [s (source value) m (doto (.matcher p ^CharSequence (:text s)) (.region (utf16 s start) (utf16 s end)))]
                                (when (.lookingAt m) (observed s m)))))
(defn search
  ([p value] (search p value 0 (length value)))
  ([p value start end] (let [s (source value) m (doto (.matcher ^Pattern p ^CharSequence (:text s)) (.region (utf16 s start) (utf16 s end)))]
                       (when (.find m) (observed s m)))))
(defn all [^Pattern p value]
  (let [s (source value) m (.matcher p ^CharSequence (:text s))]
    (loop [out []] (if (.find m) (recur (conj out (observed s m))) out))))
(defn full? [^Pattern p value] (and (string? value) (.matches (.matcher p ^CharSequence value))))
