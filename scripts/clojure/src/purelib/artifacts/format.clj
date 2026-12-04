(ns purelib.artifacts.format
  "Pinned Std.Format's pure string observer, with explicit finite work lists."
  (:refer-clojure :exclude [format])
  (:require [clojure.string :as str])
  (:import [java.util ArrayDeque]))

(set! *warn-on-reflection* true)

(def nil-format [:nil])
(def line [:line])
(defn text [value] [:text value])
(defn append [left right] [:append left right])
(defn char-count [^String value] (.codePointCount value 0 (.length value)))
(defn take-text [^String value n] (.substring value 0 (.offsetByCodePoints value 0 (int n))))
(defn join [values separator]
  (if-let [values (seq values)]
    (reduce #(append (append %1 separator) %2) (first values) (rest values)) nil-format))
(defn bracket
  ([left value right] (bracket left value right false))
  ([left value right fill] [:group [:nest (char-count left) (append (append (text left) value) (text right))] fill]))
(defn quote-string [^String value]
  (let [out (doto (StringBuilder.) (.append \"))]
    (loop [at 0]
      (when (< at (.length value))
        (let [c (.codePointAt value at)]
          (case c 10 (.append out "\\n") 9 (.append out "\\t") 92 (.append out "\\\\") 34 (.append out "\\\"")
            (if (or (<= c 31) (= c 127)) (.append out ^String (clojure.core/format "\\x%02x" c))
              (.appendCodePoint out c)))
          (recur (+ at (Character/charCount c))))))
    (.append out \") (.toString out)))

(defn split-line [^String value]
  (let [at (.indexOf value "\n")]
    (if (neg? at) [value false ""] [(.substring value 0 at) true (.substring value (inc at))])))

(defn space-format
  "Observe space up to a line, preserving the original lazy merge stopping."
  [fmt flatten margin width]
  (loop [tasks [[:eval fmt flatten margin width]] values []]
    (if (empty? tasks) (peek values)
      (let [[op f flat mar w] (peek tasks) tasks (pop tasks)]
        (case op
          :merge-first
          (let [[stop? _ size] (peek values)]
            (if (or (> size w) stop?) (recur tasks values)
              (recur (conj tasks [:merge-last size] [:eval f flat mar (- w size)]) (pop values))))
          :merge-last
          (let [[stop? hard? size] (peek values)]
            (recur tasks (conj (pop values) [stop? hard? (+ f size)])))
          :eval
          (let [[tag a c] f]
            (case tag
              :nil (recur tasks (conj values [false false 0]))
              :line (recur tasks (conj values [(not flat) false (if flat 1 0)]))
              :align (recur tasks (conj values (cond (and flat (not a)) [false false 0]
                                                    (< w mar) [false false (- mar w)] :else [true false 0])))
              :text (let [[before separator] (split-line a)]
                      (recur tasks (conj values [separator (and flat separator) (char-count before)])))
              :append (recur (conj tasks [:merge-first c flat mar w] [:eval a flat mar w]) values)
              :nest (recur (conj tasks [:eval c flat (- mar a) w]) values)
              :group (recur (conj tasks [:eval a true mar w]) values)
              :tag (recur (conj tasks [:eval c flat mar w]) values)
              (throw (ex-info "unknown Format alternative" {:tag tag})))))))))

(defn space-groups [groups column width]
  (loop [items (mapcat (fn [group] (map #(vector group %) (:items group))) groups) total 0]
    (if-let [[group [fmt indent]] (first items)]
      (let [remaining (max (- width total) 0)
            [stop? hard? size] (space-format fmt (true? (:fits group)) (- (+ remaining column) indent) remaining)
            total (long (+ total (long size)))]
        (if (or (> size remaining) stop?) [stop? hard? total] (recur (next items) total)))
      [false false total])))

(defn deque [items] (ArrayDeque. ^java.util.Collection (vec items)))
(defn push-group [fill items remainder width column]
  (let [candidate {:fits (not fill) :fill fill :items (deque items)} available (max (- width column) 0)
        [stop? hard? size :as first] (space-groups [candidate] column available)
        combined (if (or (> size available) stop?) first
                   (let [[stop? hard? last] (space-groups remainder column (- available size))]
                     [stop? hard? (+ size last)]))]
    (assoc candidate :fits (and (not hard?) (<= (nth combined 2) available)))))

(defn pretty
  "Render exact original formatting; optional diagnostic limits retain its prefix."
  ([fmt] (pretty fmt {}))
  ([fmt {:keys [width indent column max-chars] :or {width 120 indent 0 column 0}}]
   (when (or (neg? width) (neg? indent) (neg? column) (and max-chars (not (pos? max-chars))))
     (throw (ex-info "invalid pretty output bounds" {})))
   (let [^ArrayDeque groups (deque [{:fits nil :fill false :items (deque [[fmt indent]])}])
         output (StringBuilder.) state (volatile! {:column column :size 0 :truncated false})
         emit (fn [value]
                (let [length (char-count value) remaining (when max-chars (- max-chars (:size @state)))
                      clipped? (and remaining (> length remaining)) value (if clipped? (take-text value remaining) value)
                      length (char-count value)]
                  (.append output ^String value)
                  (vswap! state (fn [state] (-> state (update :column + length) (update :size + length)
                                                 (assoc :truncated (or (:truncated state) clipped?)))))))
         newline (fn [amount]
                   (let [amount (max amount 0) spaces (if max-chars (min amount (max (- max-chars (:size @state) 1) 0)) amount)]
                     (emit (str "\n" (str/join (repeat spaces " "))))
                     (vswap! state assoc :column amount)
                     (when (< spaces amount) (vswap! state assoc :truncated true))))]
     (while (and (not (.isEmpty groups)) (not (:truncated @state)))
       (let [group (.peekFirst groups) ^ArrayDeque items (:items group)]
         (if (.isEmpty items) (.removeFirst groups)
           (let [[[tag a c] level] (.removeFirst items)]
             (case tag
               :nil nil
               :tag (.addFirst items [c level])
               :append (do (.addFirst items [c level]) (.addFirst items [a level]))
               :nest (.addFirst items [c (+ level a)])
               :text (let [[before separator after] (split-line a)]
                       (emit before)
                       (when separator
                         (newline level) (.addFirst items [(text after) level])
                         (when (some? (:fits group))
                           (.removeFirst groups)
                           (.addFirst groups (push-group (:fill group) items groups width (:column @state))))))
               :line (if-not (:fill group)
                       (if (true? (:fits group)) (emit " ") (newline level))
                       (do (.removeFirst groups)
                           (let [candidate (when (true? (:fits group))
                                             (push-group true items groups (max (dec width) 0) (:column @state)))]
                             (if (:fits candidate) (do (emit " ") (.addFirst groups candidate))
                               (do (newline level) (.addFirst groups (push-group true items groups width (:column @state))))))))
               :align (when-not (and (true? (:fits group)) (not a))
                        (if (< (:column @state) level)
                          (let [amount (- level (:column @state)) spaces (if max-chars (min amount (- max-chars (:size @state))) amount)]
                            (emit (str/join (repeat spaces " ")))
                            (when (< spaces amount) (vswap! state assoc :truncated true)))
                          (newline level)))
               :group (if (true? (:fits group)) (.addFirst items [a level])
                        (.addFirst groups (push-group c [[a level]] groups width (:column @state))))
               (throw (ex-info "unknown Format alternative" {:tag tag})))))))
     (let [value (.toString output)]
       (if (:truncated @state) (str (take-text value (dec (char-count value))) "…") value)))))
