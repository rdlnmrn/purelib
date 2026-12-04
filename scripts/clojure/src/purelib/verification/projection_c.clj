(ns purelib.verification.projection-c
  "Compare original prepared projection symbols in complete emitted Lean C."
  (:require [clojure.string :as str] [purelib.file-input :as file] [purelib.validation :refer [require!]])
  (:import [java.nio.file Files]))

(set! *warn-on-reflection* true)

(def projections ["endpoint" "terminalOwner" "stepCount" "parameterEdges" "preparedBoxes" "requests" "toClearPath"])
(def ^:private centered "_CenteredPathChain_dataOfCanonicalSubdivisionStored___redArg")
(def ^:private replay #"_PreparedSheetContinuation_(?:advance|advanceCached|prepared|recentered)___")
(defn- routes [models?]
  (if models? [centered] (mapv #(str "_Subdivision_" % "Stored___redArg") projections)))
(defn- mask-c
  "Keep C punctuation and positions while hiding comments and literal contents."
  [^String text]
  (let [length (.length text) result (StringBuilder. length)]
    (loop [at 0 mode :code escaped? false]
      (if (= at length)
        (do (require! (#{:code :line-comment} mode) "unterminated C comment or literal") (.toString result))
        (let [character (.charAt text at) next-char (when (< (inc at) length) (.charAt text (inc at)))
              hidden! (fn [] (.append result (if (= character \newline) \newline \space)))]
          (case mode
            :code (cond
                    (and (= character \/) (= next-char \/)) (do (.append result "  ") (recur (+ at 2) :line-comment false))
                    (and (= character \/) (= next-char \*)) (do (.append result "  ") (recur (+ at 2) :block-comment false))
                    (= character \") (do (hidden!) (recur (inc at) :string false))
                    (= character \') (do (hidden!) (recur (inc at) :character false))
                    :else (do (.append result character) (recur (inc at) mode false)))
            :line-comment (do (hidden!) (recur (inc at) (if (= character \newline) :code mode) false))
            :block-comment (if (and (= character \*) (= next-char \/))
                             (do (.append result "  ") (recur (+ at 2) :code false))
                             (do (hidden!) (recur (inc at) mode false)))
            (:string :character)
            (do (hidden!)
                (recur (inc at)
                       (if (and (not escaped?) (= character (if (= mode :string) \" \'))) :code mode)
                       (and (not escaped?) (= character \\))))))))))
(defn- reduce-functions [text f initial]
  (let [^String text (mask-c text)
        header (re-matcher #"(?m)^[ \t]*(LEAN_EXPORT|static)\s+[^;{}]*?\b([A-Za-z_][A-Za-z0-9_]*)\s*\([^;{}]*\)\s*\{" text)]
    (loop [result initial]
      (if-not (.find header) result
        (let [exported? (= "LEAN_EXPORT" (.group header 1)) name (.group header 2) start (dec (.end header))
              end (loop [at (inc start) depth 1]
                    (require! (< at (.length text)) (str "unterminated C function: " name))
                    (let [character (.charAt text at) depth (case character \{ (inc depth) \} (dec depth) depth)]
                      (if (zero? depth) (inc at) (recur (inc at) depth))))]
          (.region header end (.length text))
          (recur (f result name (.substring text (inc start) (dec end)) exported?)))))))
(defn check-consumer!
  "Require direct stored calls, optionally matching their complete owner-defined symbols."
  ([text models?] (check-consumer! text models? nil))
  ([text models? symbols]
  (let [required (routes models?)
        observed (reduce-functions text
                   (fn [seen _ body _]
                     (require! (not (re-find replay body))
                                 (if models? "canonical centered-data consumer replays owner preparation" "a public projection consumer replays owner preparation"))
                     (reduce (fn [seen [_ name]]
                               (if-let [route (some #(when (str/ends-with? name %) %) required)]
                                 (do (when symbols
                                       (require! (= name (get symbols route)) (str "consumer selects a different stored-data declaration: " name)))
                                     (conj seen route)) seen))
                             seen (re-seq #"\b([A-Za-z_][A-Za-z0-9_]*)\s*\(" body))) #{})]
    (doseq [[index route] (map-indexed vector required)]
      (require! (contains? observed route)
                  (if models? "canonical centered-data consumer did not select its stored-data implementation"
                      (str "missing direct stored-data implementation for " (nth projections index)))))
    true)))
(defn- owner-symbols
  [text models?]
  (let [required (routes models?)
        definitions (reduce-functions text
                 (fn [definitions name body exported?]
                   (if-let [route (when exported? (some #(when (str/ends-with? name %) %) required))]
                     (do (require! (not (re-find replay body))
                                     (if models? "centered-data projection replays owner preparation" "stored-data projection replays owner preparation"))
                         (update definitions route (fnil conj []) name)) definitions)) {})
        seen (reduce + 0 (map count (vals definitions)))]
    (require! (and (= (set required) (set (keys definitions))) (every? #(= 1 (count %)) (vals definitions)))
                (str (if models? "expected one stored centered-data implementation; found " "expected seven stored-data projection implementations; found ") seen))
    (into {} (map (fn [[route names]] [route (first names)]) definitions))))
(defn check-owner!
  "Inspect exactly one definition of every selected original stored-data traversal."
  [text models?]
  (owner-symbols text models?) true)
(defn check-pair!
  "Require consumer calls to the exact original symbols defined by the checked owner."
  [owner consumer models?]
  (check-consumer! consumer models? (owner-symbols owner models?)))

(defn- emitted! [path]
  (let [observed (file/signature path)]
    (require! (and (file/file? path) (not (Files/isSymbolicLink path)) (pos? (get-in observed [1 2] 0)))
              (str "missing complete emitted artifact: " path))
    observed))

(defn check-files!
  "Check both C outputs and the native owner object supplied by the build's prerequisites."
  [group owner object consumer]
  (let [models? (case group "subdivision" false "centered" true
                      (throw (ex-info (str "unknown prepared projection group: " group) {})))
        paths (mapv file/path [owner object consumer])
        [owner _ consumer] paths
        before (mapv emitted! paths)]
    (check-pair! (Files/readString owner) (Files/readString consumer) models?)
    (require! (= before (mapv emitted! paths)) "emitted projection artifacts changed during checking")
    (println (str "Prepared " group " projections call their original stored-data traversals."))))

(defn -main [& args]
  (try
    (require! (= 4 (count args)) "expected GROUP OWNER.c OWNER.c.o.export CONSUMER.c")
    (apply check-files! args)
    (catch Exception error
      (binding [*out* *err*] (println (str "prepared projections: " (.getMessage error))))
      (System/exit 1))))
