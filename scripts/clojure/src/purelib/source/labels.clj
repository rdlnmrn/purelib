(ns purelib.source.labels
  "Conservative assignment-label protection and explicitly reviewed relation endpoints."
  (:require [clojure.string :as str] [purelib.source.text :as s] [purelib.source.lex :as lex]
            [purelib.source.inventory :as inv]))

(set! *warn-on-reflection* true)

(def opening {\( \) \[ \] \{ \} \⦃ \⦄ \⟨ \⟩})
(def closing (set (vals opening)))
(def boundaries #{"where" "with" "by" "do" "then" "else" "in" "from" "def" "abbrev" "opaque" "theorem" "lemma" "instance" "structure" "class" "inductive" "example" "let" "have"})
(def ^:private assign-pattern (s/pattern #"\s*:="))
(def ^:private assign-by-pattern (s/pattern #"\s*:=\s*by\b"))
(def ^:private nonwhite-pattern (s/pattern #"\S"))
(defn top! [value f & args] (vswap! value update (dec (count @value)) #(apply f % args)))
(defn quoted? [code i] (#{"`" "$"} (s/sub code (max 0 (dec i)) i)))
(defn context [value tokens data]
  (let [text (s/source value)]
    {:text text :code (if (and (identical? tokens (:tokens data)) (identical? text (:text (meta data))) (:code (meta data)))
                       (:code (meta data)) (lex/masked text tokens))
     :identifiers (into {} (for [t tokens :when (= "ident" (:kind t))] [(:start t) t]))}))
(defn calc-rhs
  ([value tokens] (calc-rhs value tokens nil))
  ([value tokens data]
   (let [{:keys [code identifiers]} (context value tokens data) delimiters (volatile! []) contexts (volatile! []) allowed (volatile! #{})
         stops (into boundaries #{"show" "fun" "match" "if" "exact" "apply" "rw" "simp" "change" "intro" "refine" "constructor" "namespace" "end"})]
     (loop [i 0 line 0 at-line? true]
       (if (>= i (s/length code)) @allowed
         (let [ch (s/char code i) depth (count @delimiters)]
           (cond
             (= ch \newline) (recur (inc i) (inc i) true)
             (s/white? ch) (recur (inc i) line at-line?)
             :else
             (do
               (when at-line?
                 (loop []
                   (when (and (seq @contexts) (= (:depth (peek @contexts)) depth))
                     (let [c (peek @contexts) indent (- i line)]
                       (cond (or (= "pending" (:phase c)) (> indent (:indent c))) nil
                             (and (= indent (:indent c)) (= "proof" (:phase c))) (top! contexts assoc :phase "step" :relation false)
                             (< indent (:indent c)) (do (vswap! contexts pop) (recur)))))))
               (let [c (when (= depth (:depth (peek @contexts))) (peek @contexts))]
                 (when (= "pending" (:phase c))
                   (let [prefix (s/sub code line i)] (top! contexts assoc :phase "step" :relation false :indent (- (s/length prefix) (s/length (s/lstrip prefix)))))))
               (let [c (when (= depth (:depth (peek @contexts))) (peek @contexts))]
                 (if-some [token (identifiers i)]
                   (do
                     (when (= "step" (:phase c))
                       (cond (stops (:text token)) (vswap! contexts pop)
                             (and (not (quoted? code i)) (:relation c) (s/match assign-pattern code (:end token))) (vswap! allowed conj (:start token))))
                     (when (and (= "calc" (:text token)) (not (quoted? code i))) (vswap! contexts conj {:depth depth :phase "pending" :indent 0}))
                     (recur (long (:end token)) line false))
                   (cond
                     (opening ch) (do (vswap! delimiters conj (opening ch)) (recur (inc i) line false))
                     (closing ch) (do (if (= (peek @delimiters) ch)
                                      (do (vswap! delimiters pop) (loop [] (when (and (seq @contexts) (> (:depth (peek @contexts)) (count @delimiters))) (vswap! contexts pop) (recur))))
                                      (vreset! contexts [])) (recur (inc i) line false))
                     (s/starts? code ":=" i) (do (when (= "step" (:phase c)) (top! contexts assoc :phase "proof")) (recur (+ i 2) line false))
                     (or (s/starts? code "=>" i) (#{\; \|} ch)) (do (when (= "step" (:phase c)) (vswap! contexts pop)) (recur (inc i) line false))
                     :else (do (when (and (= "step" (:phase c)) (#{\= \< \> \≤ \≥ \≠} ch)) (top! contexts assoc :relation true)) (recur (inc i) line false)))))))))))))
(defn by-type-rhs
  ([value tokens] (by-type-rhs value tokens (inv/inventory value)))
  ([value tokens data]
   (let [{:keys [code identifiers]} (context value tokens data) allowed (volatile! #{})]
     (doseq [d (:declarations data) :when (#{"theorem" "lemma"} (:kind d))]
       (let [delimiters (volatile! []) annotated (volatile! false) signature (volatile! nil) indent (volatile! nil) exact (volatile! false)]
         (loop [i (:name_end d)]
           (when (< i (:end d))
             (let [ch (s/char code i) line (s/line-start code i) first? (s/blank? (s/sub code line i)) col (- i line)]
               (if (s/white? ch) (recur (inc i))
                 (when-not (and @signature first? (empty? @delimiters) @indent (< col @indent))
                   (when (and @signature first? (empty? @delimiters))
                     (when (nil? @indent) (vreset! indent col)) (when (= col @indent) (vreset! exact false)))
                   (if-some [token (identifiers i)]
                     (let [by? (and (empty? @delimiters) (not (quoted? code i)) (nil? @signature) @annotated (= "by" (:text token)))]
                       (cond
                         by? (when (str/ends-with? (s/rstrip (s/sub code (:name_end d) i)) "=") (vreset! signature (:end token)) (recur (:end token)))
                         :else
                         (do
                           (when (and (empty? @delimiters) (not (quoted? code i)) @signature first? (= col @indent) (= "exact" (:text token))) (vreset! exact true))
                           (if-some [tail (when (and (empty? @delimiters) (not (quoted? code i)) @signature @exact) (s/match assign-by-pattern code (:end token) (:end d)))]
                             (let [following (:end tail) next (s/search nonwhite-pattern code following (:end d))]
                               (when next (let [offset (:start next) next-line (inc (s/rfind code "\n" following offset))]
                                            (when (and (> next-line following) @indent (< (- offset next-line) @indent)) (vswap! allowed conj (:start token))))))
                             (recur (:end token))))))
                     (cond
                       (opening ch) (do (vswap! delimiters conj (opening ch)) (recur (inc i)))
                       (closing ch) (when (= (peek @delimiters) ch) (vswap! delimiters pop) (recur (inc i)))
                       (and (empty? @delimiters) (s/starts? code ":=" i)) (when @signature (recur (+ i 2)))
                       :else (do (when (and (empty? @delimiters) (= ch \:) (not= ":" (s/sub code (inc i) (+ i 2))) (not= ":" (s/sub code (dec i) i))) (vreset! annotated true))
                                 (when (and (empty? @delimiters) (= ch \;)) (vreset! exact false)) (recur (inc i))))))))))))
     @allowed)))
(defn annotated-endpoint [code identifiers start stop header-lets?]
  (loop [i start state {:delimiters [] :annotated false :relation false :prefix true :previous nil :let-indent nil :assigned false}]
    (when (< i stop)
      (let [ch (s/char code i) line (s/line-start code i) first? (s/blank? (s/sub code line i)) col (- i line)
            {:keys [delimiters let-indent assigned]} state]
        (if (s/white? ch) (recur (inc i) state)
          (when-not (and (empty? delimiters) let-indent assigned first? (< col let-indent))
            (let [state (if (and (empty? delimiters) let-indent assigned first? (= col let-indent))
                          (assoc state :let-indent nil :assigned false :prefix true :previous nil) state)
                  {:keys [annotated relation prefix previous let-indent]} state
                  top? (and (empty? delimiters) (nil? let-indent))]
              (if-some [token (identifiers i)]
                (let [word (:text token)
                      invalid? (and top? (or (and (not annotated) (#{"by" "where" "let" "have" "exact"} word))
                                             (and annotated (not (and header-lets? prefix (= word "let") first?))
                                                  (#{"by" "where" "let" "have" "fun" "match" "if" "do" "exact"} word))))]
                  (when-not invalid?
                    (recur (:end token)
                           (if-not top? state
                             (let [state (assoc state :previous token)]
                               (cond (not annotated) state
                                     (and header-lets? prefix (= word "let") first?) (assoc state :let-indent col)
                                     :else (assoc state :prefix false)))))))
                (cond
                  (opening ch) (recur (inc i) (update state :delimiters conj (opening ch)))
                  (closing ch) (when (= (peek delimiters) ch) (recur (inc i) (update state :delimiters pop)))
                  (and (empty? delimiters) (s/starts? code ":=" i))
                  (when annotated
                    (if let-indent (recur (+ i 2) (assoc state :assigned true))
                      (when (and relation previous (s/blank? (s/sub code (:end previous) i)) (not (quoted? code (:start previous)))) (:start previous))))
                  (and top? (#{\; \|} ch)) nil
                  :else
                  (recur (inc i)
                         (cond
                           (and top? (= ch \:) (not= ":" (s/sub code (inc i) (+ i 2))) (not= ":" (s/sub code (dec i) i))) (assoc state :annotated true)
                           (and top? annotated (#{\= \< \> \≤ \≥ \≠} ch) (not (s/starts? code "=>" i))) (assoc state :relation true :prefix false)
                           :else state)))))))))))
(defn type-rhs
  ([value tokens] (type-rhs value tokens (inv/inventory value)))
  ([value tokens data]
   (let [{:keys [code identifiers]} (context value tokens data) allowed (volatile! (by-type-rhs value tokens data))]
     (doseq [d (:declarations data) :when (#{"theorem" "lemma"} (:kind d))]
       (when-some [endpoint (annotated-endpoint code identifiers (:name_end d) (:end d) true)] (vswap! allowed conj endpoint))
       (loop [i (:name_end d) delimiters []]
         (when (< i (:end d))
           (if-some [token (identifiers i)]
             (do (when (and (= "have" (:text token)) (not-any? second delimiters) (#{"" "·"} (s/strip (s/sub code (s/line-start code i) i))))
                   (when-some [endpoint (annotated-endpoint code identifiers (:end token) (:end d) false)] (vswap! allowed conj endpoint)))
                 (recur (:end token) delimiters))
             (let [ch (s/char code i)]
               (cond (opening ch) (recur (inc i) (conj delimiters [(opening ch) (= "`" (s/sub code (max 0 (dec i)) i))]))
                     (closing ch) (when (= ch (first (peek delimiters))) (recur (inc i) (pop delimiters)))
                     :else (recur (inc i) delimiters)))))))
     @allowed)))
(defn assignment-labels
  ([value tokens options] (assignment-labels value tokens options nil))
  ([value tokens {:keys [rewrite_calc_rhs rewrite_type_rhs]} data]
   (let [{:keys [code identifiers]} (context value tokens data)
         protected
         (loop [i 0 stack [[nil false]] protected #{}]
           (if (>= i (s/length code)) protected
             (if-some [token (identifiers i)]
               (recur (long (:end token))
                      (if (boundaries (:text token)) (assoc-in stack [(dec (count stack)) 1] false) stack)
                      (cond-> protected
                        (and (s/match assign-pattern code (:end token)) (not (second (peek stack)))) (conj (:start token))))
               (let [ch (s/char code i) top (dec (count stack))]
                 (cond
                   (opening ch) (recur (inc i) (conj stack [(opening ch) false]) protected)
                   (closing ch) (recur (inc i) (if (and (pos? top) (= ch (first (peek stack)))) (pop stack) (assoc-in stack [top 1] false)) protected)
                   (or (s/starts? code ":=" i) (s/starts? code "=>" i)) (recur (+ i 2) (assoc-in stack [top 1] false) protected)
                   :else (recur (inc i)
                                (cond (#{\, \; \|} ch) (assoc-in stack [top 1] false)
                                      (and (= ch \:) (or (zero? i) (not= \: (s/char code (dec i)))) (not (#{":" ">"} (s/sub code (inc i) (+ i 2))))) (assoc-in stack [top 1] true)
                                      :else stack)
                                protected))))))
         result (if rewrite_calc_rhs (reduce disj protected (calc-rhs value tokens data)) protected)]
     (if rewrite_type_rhs (reduce disj result (type-rhs value tokens (or data (inv/inventory value)))) result))))
