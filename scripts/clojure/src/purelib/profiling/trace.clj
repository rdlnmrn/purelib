(ns purelib.profiling.trace
  "Read the literal command and environment in a Lake compiler trace."
  (:require [clojure.string :as str] [purelib.validation :refer [require!]]))

(set! *warn-on-reflection* true)

(defn shell-words
  "Split literal POSIX-shlex words without expanding or executing shell syntax."
  [^String value]
  (loop [index 0 quote nil started? false word (StringBuilder.) words []]
    (if (= index (.length value))
      (do (require! (nil? quote) "unclosed quote in compiler trace") (cond-> words started? (conj (str word))))
      (let [ch (.charAt value index) next-index (inc index)]
        (cond
          (= quote \') (if (= ch \') (recur next-index nil true word words)
                         (do (.append word ch) (recur next-index quote true word words)))
          (= quote \") (cond (= ch \") (recur next-index nil true word words)
                              (= ch \\) (do (require! (< next-index (.length value)) "incomplete escape in compiler trace")
                                             (let [next-ch (.charAt value next-index)]
                                               (when-not (#{\" \\} next-ch) (.append word \\))
                                               (.append word next-ch) (recur (+ index 2) quote true word words)))
                              :else (do (.append word ch) (recur next-index quote true word words)))
          (#{\space \tab \newline \return} ch)
          (recur next-index nil false (StringBuilder.) (cond-> words started? (conj (str word))))
          (#{\' \"} ch) (recur next-index ch true word words)
          (= ch \\) (do (require! (< next-index (.length value)) "incomplete escape in compiler trace")
                         (.append word (.charAt value next-index)) (recur (+ index 2) nil true word words))
          :else (do (.append word ch) (recur next-index nil true word words)))))))
(defn compiler-command
  "Retain the unique literal compiler command and its leading environment assignments."
  [trace data]
   (let [candidates (keep (fn [row]
                            (let [message (get row "message")]
                              (when (and (string? message) (str/starts-with? message ".> "))
                                (let [words (shell-words (subs message 3))]
                                  (when (and (some #{"--setup"} words) (some #{"-o"} words)) words))))) (get data "log"))]
     (require! (= 1 (count candidates)) (str "expected exactly one compiler command: " trace))
     (loop [command (first candidates) overrides {}]
       (require! (seq command) (str "missing compiler command: " trace))
       (if-let [[_ name value] (re-matches #"(?s)([A-Za-z_][A-Za-z0-9_]*)=(.*)" (first command))]
         (recur (subvec command 1) (assoc overrides name value)) [(vec command) overrides]))))

(defn leanir-command
  "Read the positional Lake 4.37 code-generation command for one exact driver."
  [trace data selected?]
  (let [commands (for [{message "message"} (get data "log")
                       :when (and (string? message) (str/starts-with? message ".> "))
                       :let [words (shell-words (subs message 3))
                             assignments (take-while #(re-matches #"(?s)[A-Za-z_][A-Za-z0-9_]*=.*" %) words)
                             command (subvec words (count assignments))]
                       :when (and (seq command) (selected? (first command)))]
                   [command (into {} (map #(str/split % #"=" 2)) assignments)
                    (count assignments)])
        [[command environment assignment-count]] commands]
    (require! (and (= 1 (count commands)) (= 4 (count command))
                   (= assignment-count (count environment)) (contains? environment "LEAN_PATH")
                   (every? true? (map str/ends-with? (subvec command 1) [".irsetup.json" ".ir" ".c"])))
              (str "expected exactly one positional leanir command: " trace))
    [command environment]))

(defn compiler-epoch
  "Recover the unique compiler epoch recorded as a pinned Lake elaboration input."
  [data]
  (let [epochs (for [[caption hash] (get data "inputs")
                     :when (and (string? caption) (str/starts-with? caption "Lean "))
                     :let [[_ epoch] (re-matches #"Lean [^,\s]+, commit ([^,\s]+)" caption)]
                     :when (and epoch (string? hash) (re-matches #"[a-f0-9]{16}" hash))]
                 epoch)]
    (require! (= 1 (count epochs)) "expected one original Lake compiler epoch")
    (first epochs)))
