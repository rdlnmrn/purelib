(ns purelib.source.surfaces
  "Lake ownership, facade coverage and current project import boundaries."
  (:require [clojure.string :as str] [clojure.set :as set]
            [purelib.file-input :as file] [purelib.validation :refer [require!]]))

(set! *warn-on-reflection* true)

(def project-prefixes #{"Purelib" "TestPurelib" "scripts" "papers" "formalisations"})
(def publication-roots #{"papers.CCL.CCL" "papers.RFAP.RFAP" "papers.RFAP.RFAP2"
                       "formalisations.DivineProportions.DivineProportions" "formalisations.RationalRotations.RationalRotations"
                       "formalisations.MinkowskiRotations.MinkowskiRotations"})
(def reusable ["Purelib.Library" "Purelib.Measure" "Purelib.Riemann" "Purelib.Geometry" "Purelib.Geometry.Rotations" "Purelib.Curves"])
(defn starts? [name prefixes] (boolean (some #(str/starts-with? name %) prefixes)))
(defn closure [graph roots]
  (loop [pending (vec roots) seen #{}]
    (if (empty? pending) seen
      (let [name (peek pending) pending (pop pending)]
        (if (seen name) (recur pending seen)
          (do (require! (contains? graph name) (str "missing project module: " name))
              (recur (into pending (get graph name)) (conj seen name))))))))
(defn glob-directories
  "Directories that satisfy potentially empty Lake module globs."
  [config]
  (into (sorted-set)
        (for [target (get config "lean_lib" []) pattern (get target "globs" [])
              :when (str/ends-with? pattern ".+")]
          (str/replace (subs pattern 0 (- (count pattern) 2)) "." "/"))))
(defn target-sources [target active root]
  (require! (= "." (get target "srcDir" ".")) (str "unsupported Lake source directory: " (get target "name")))
  (let [patterns (cond-> (into (get target "roots" []) (get target "globs" [])) (contains? target "root") (conj (get target "root")))
        selected (reduce (fn [selected pattern]
                           (let [glob? (str/ends-with? pattern ".+")
                                 prefix (when glob? (subs pattern 0 (dec (count pattern))))
                                 matches (if glob? (set (filter #(str/starts-with? % prefix) active)) (set/intersection #{pattern} active))
                                 empty-directory? (and glob? (java.nio.file.Files/isDirectory
                                                               (.resolve (file/path root) ^String (str/replace (subs pattern 0 (- (count pattern) 2)) "." "/")) file/no-links))]
                             (require! (or (seq matches) empty-directory?)
                                         (str "Lake target " (get target "name") " has an empty or missing source pattern: " pattern))
                             (into selected matches))) #{} patterns)]
    (require! (seq selected) (str "Lake target has no current source ownership: " (get target "name"))) selected))
(defn check-test-dependencies [graph]
  (let [parents (reduce-kv (fn [parents owner deps] (reduce #(update %1 %2 (fnil conj #{}) owner) parents deps)) {} graph)
        roots (sort (filter #(str/starts-with? % "TestPurelib.") (keys graph)))
        routes (loop [pending (into clojure.lang.PersistentQueue/EMPTY roots) routes (into {} (map #(vector % [%]) roots))]
                 (if (empty? pending) routes
                   (let [dependency (peek pending) unseen (remove #(contains? routes %) (sort (get parents dependency)))]
                     (recur (into (pop pending) unseen) (reduce #(assoc %1 %2 (into [%2] (get routes dependency))) routes unseen)))))
        violations (for [name (sort (keys routes)) :when (starts? name ["Purelib." "papers." "formalisations."])]
                     (str/join " -> " (get routes name)))]
    (require! (empty? violations) (str "mathematical sources depend on regression modules: " (str/join "; " violations)))))
(defn missing! [message required covered]
  (let [missing (set/difference required covered)] (require! (empty? missing) (str message (str/join ", " (sort missing))))))
(def max-import-depth 234)
(defn max-import-chain
  "Find the deepest project-internal import chain [depth [root ... leaf]] iteratively."
  [graph]
  (let [memo (java.util.HashMap.)
        active (java.util.HashSet.)]
    (doseq [start (sort (keys graph))]
      (when-not (.containsKey memo start)
        (let [stack (java.util.ArrayDeque.)]
          (.push stack [:enter start])
          (while (not (.isEmpty stack))
            (let [[phase node] (.pop stack)]
              (if (= phase :enter)
                (when-not (.containsKey memo node)
                  (require! (not (.contains active node)) (str "project import cycle involving: " node))
                  (.add active node)
                  (.push stack [:exit node])
                  (doseq [dep (rseq (vec (sort (get graph node))))]
                    (when (and (contains? graph dep) (not (.containsKey memo dep)))
                      (require! (not (.contains active dep)) (str "project import cycle involving: " dep))
                      (.push stack [:enter dep]))))
                (do
                  (.remove active node)
                  (let [[best-d best-next]
                        (reduce (fn [[bd _ :as best] dep]
                                  (if-let [[d _] (.get memo dep)]
                                    (if (> d bd) [d dep] best)
                                    best))
                                [0 nil]
                                (sort (get graph node)))]
                    (.put memo node [(inc best-d) best-next])))))))))
    (let [[best-d best-root]
          (reduce (fn [[bd _ :as best] node]
                    (let [[d _] (.get memo node)]
                      (if (> d bd) [d node] best)))
                  [0 nil]
                  (sort (keys graph)))]
      (if-not best-root
        [0 []]
        (loop [cur best-root chain []]
          (if cur
            (let [[_ nxt] (.get memo cur)]
              (recur nxt (conj chain cur)))
            [best-d chain]))))))
(defn check-import-depth
  "Enforce the repository ceiling on project-internal import-chain depth."
  ([graph] (check-import-depth graph max-import-depth))
  ([graph limit]
   (let [[depth chain] (max-import-chain graph)]
     (require! (<= depth limit)
               (str "project import chain depth " depth " exceeds limit " limit ": "
                    (if (<= (count chain) 10)
                      (str/join " -> " chain)
                      (str (str/join " -> " (take 6 chain)) " -> ... -> " (str/join " -> " (take-last 4 chain)))))))))
(defn check [config graph root]
  (let [active (set (keys graph)) libraries (get config "lean_lib" []) executables (get config "lean_exe" [])
        targets (into libraries executables) names (mapv #(get % "name") targets)
        library-names (set (map #(get % "name") libraries))
        executable-names (set (map #(get % "name") executables))
        regressions (set (get config "runtimeRegressions" []))
        defaults (get config "defaultTargets" []) default-names (set defaults)]
    (require! (= (count names) (count (set names))) "duplicate Lake target name")
    (require! (= (count defaults) (count default-names)) "duplicate defaultTargets entry")
    (missing! "defaultTargets select undeclared targets: " default-names (set names))
    (missing! "defaultTargets omit declared libraries: " library-names default-names)
    (missing! "verifyRegressions selects undeclared executables: " regressions executable-names)
    (missing! "defaultTargets select executables outside verifyRegressions: "
              (set/intersection executable-names default-names) regressions)
    (let [resolved (into {} (map #(vector (get % "name") (target-sources % active root)) targets))
          owners (reduce (fn [owners target] (reduce #(update %1 %2 (fnil conj #{}) (get target "name")) owners (get resolved (get target "name")))) {} libraries)
          overlapping (filter #(> (count (val %)) 1) owners)]
      (require! (empty? overlapping) (str "overlapping Lake library owners: " (pr-str (into (sorted-map) overlapping))))
      (missing! "Lake targets omit active sources: " active (closure graph (reduce into #{} (vals resolved)))))
    (check-test-dependencies graph)
    (check-import-depth graph)
    (doseq [facade publication-roots] (closure graph [facade]))
    (missing! "CCL facade omits required publication providers: "
              #{"papers.CCL.Chapters.Paper" "papers.CCL.Chapters.Bridge" "papers.RFAP.Chapters.Paper"} (closure graph ["papers.CCL.CCL"]))
    (doseq [facade reusable]
      (let [foreign (filter #(starts? % ["Purelib.Examples." "TestPurelib." "papers." "formalisations." "scripts."]) (closure graph [facade]))]
        (require! (empty? foreign) (str "reusable facade " facade " reaches optional/publication/tool sources: " (pr-str (sort foreign))))))
    (missing! "optional example facade and library omit active examples: " (set (filter #(str/starts-with? % "Purelib.Examples.") active))
              (reduce into (closure graph ["Purelib.Examples.All"])
                      (map #(target-sources % active root) (filter #(= "PurelibExamples" (get % "name")) libraries))))
    (let [executables (keep #(when (str/starts-with? (get % "root") "TestPurelib.") (get % "root")) (get config "lean_exe" []))]
      (missing! "test facade and standalone executables omit regressions: " (set (filter #(str/starts-with? % "TestPurelib.") active))
                (closure graph (into ["TestPurelib.All"] executables))))))
(defn dependencies
  "Check an authored module's project imports against the complete active census."
  [active imports]
  (reduce (fn [deps [dependency _]]
            (require! (not (starts? dependency ["legacy." "CCL.Constructive."])) (str "retired implementation import: " dependency))
            (if-not (project-prefixes (first (str/split dependency #"\."))) deps
              (do (require! (active dependency) (str "missing current project import: " dependency))
                  (conj deps dependency)))) #{} imports))
