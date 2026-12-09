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
(def max-import-depth 185)
(def max-public-import-depth 149)
(def subtree-depth-limits
  "Internal import-depth ceilings for deep subtrees (prevents silent re-serialization)."
  {"Purelib.Curves.Superelliptic."          {:all 78 :public 66}
   "Purelib.Curves.Superelliptic.Infinity." {:all 59 :public 56}
   "Purelib.Curves.Superelliptic.Branches." {:all 61 :public 53}
   "Purelib.Curves.Hyperelliptic."          {:all 77 :public 65}
   "Purelib.Curves.Legendre."               {:all 56 :public 53}
   "Purelib.Examples.Geometry.Sphere."      {:all 27 :public 22}
   "Purelib.Geometry.Surfaces.Implicit."    {:all 48 :public 46}})
(def max-test-public-imports
  "Ceiling on `public import` edges in non-facade `TestPurelib.*` modules."
  332)
(def higher-math-domains
  #{"Algebra" "Approximation" "Calculus" "Curves" "Dynamics" "Geometry"
    "Integration" "LinearAlgebra" "Measure" "NumberTheory" "Polynomial"
    "RationalFunctions" "Riemann" "RootIsolation" "Topology"})
(def forbidden-domain-edges
  "Forbidden upward `Purelib.<Domain>.*` import edges enforcing the domain DAG."
  {"Logic"             (conj higher-math-domains "Data" "Computation" "CCL" "Physics")
   "Control"           (conj higher-math-domains "Data" "Computation" "CCL" "Physics")
   "System"            (conj higher-math-domains "Computation" "CCL" "Physics")
   "Elab"              (conj higher-math-domains "Data" "Computation" "CCL" "Control" "Physics")
   "Tactic"            #{"CCL" "Calculus" "Computation" "Curves" "Dynamics" "Geometry"
                         "Integration" "LinearAlgebra" "Measure" "NumberTheory" "Physics"
                         "RationalFunctions" "Riemann" "RootIsolation" "Topology"}
   "Data"              #{"Calculus" "Computation" "Curves" "Dynamics" "Integration" "Measure"
                         "NumberTheory" "Physics" "Polynomial" "RationalFunctions" "Riemann"
                         "RootIsolation" "System" "Topology"}
   "Computation"       (conj higher-math-domains "CCL" "Control" "Physics" "System" "Tactic")
   "Algebra"           #{"CCL" "Calculus" "Computation" "Curves" "Dynamics" "Integration"
                         "Measure" "Physics" "RationalFunctions" "Riemann" "Topology"}
   "Approximation"     #{"Calculus" "Curves" "Dynamics" "RationalFunctions" "Topology"}
   "Polynomial"        #{"Dynamics" "Integration" "Measure" "Physics"}
   "Geometry"          #{"Calculus" "Computation" "Dynamics" "Measure" "Physics" "RootIsolation"}
   "LinearAlgebra"     #{"Calculus" "Computation" "Curves" "Dynamics" "Integration" "Measure"
                         "NumberTheory" "Physics" "Topology"}
   "Topology"          #{"Calculus" "Computation" "Curves" "Dynamics" "Measure" "Physics"
                         "RationalFunctions" "RootIsolation"}
   "Calculus"          #{"Computation" "Curves" "Dynamics" "Integration" "Measure" "NumberTheory"
                         "Physics" "RationalFunctions" "Riemann" "RootIsolation" "Topology"}
   "CCL"               #{"Calculus" "Curves" "Dynamics" "Geometry" "LinearAlgebra" "Measure"
                         "NumberTheory" "Physics" "RationalFunctions" "Riemann" "RootIsolation"
                         "Topology"}
   "Measure"           #{"Calculus" "Computation" "Curves" "Dynamics" "LinearAlgebra" "NumberTheory"
                         "Physics" "Polynomial" "RationalFunctions" "Riemann" "RootIsolation" "Topology"}
   "NumberTheory"      #{"Computation" "Curves" "Dynamics" "Integration" "Physics"
                         "RationalFunctions" "Riemann" "Topology"}
   "RationalFunctions" #{"Computation" "Curves" "Dynamics" "Measure" "NumberTheory" "Physics"}
   "Integration"       #{"Dynamics" "NumberTheory" "Physics"}
   "Riemann"           #{"Calculus" "Dynamics" "Measure" "Physics" "RationalFunctions"}
   "RootIsolation"     #{"Dynamics" "Integration" "Measure" "NumberTheory" "Physics"}
   "Curves"            #{"Computation" "Dynamics" "Measure" "NumberTheory" "Physics"}
   "Dynamics"          #{"Calculus" "Computation" "Curves" "Integration" "Measure"
                         "Physics" "RationalFunctions" "Riemann" "Topology"}
   "Physics"           #{"Calculus" "Computation" "Curves" "Dynamics" "Integration" "LinearAlgebra"
                         "Measure" "NumberTheory" "Polynomial" "RationalFunctions" "Riemann"
                         "RootIsolation" "Topology"}})
(defn purelib-domain
  "Return the top-level domain segment of a `Purelib.<Domain>...` module, or nil."
  [module]
  (when (str/starts-with? module "Purelib.")
    (let [parts (str/split module #"\.")]
      (when (>= (count parts) 2)
        (nth parts 1)))))
(defn- measure-program-import? [owner dependency]
  (and (starts? owner ["Purelib.Measure.OptimalTransport." "Purelib.Measure.Filtration.NoArbitrage."])
       (str/starts-with? dependency "Purelib.LinearAlgebra.LinearProgramming.")))
(defn check-domain-dag
  "Enforce upward domain-layer boundaries across `Purelib.*` modules."
  [graph]
  (let [violations
        (for [owner (sort (keys graph))
              :let [from (purelib-domain owner)]
              :when from
              dep (sort (get graph owner))
              :let [to (purelib-domain dep)]
              :when (and to (not= from to)
                         (or (= to "Examples")
                             (and (contains? (get forbidden-domain-edges from) to)
                                  (not (measure-program-import? owner dep)))))]
          (str owner " -> " dep " (" from " -/-> " to ")"))]
    (require! (empty? violations)
              (str "forbidden upward domain imports: " (str/join "; " (take 10 violations))
                   (when (> (count violations) 10)
                     (str " ... (" (count violations) " total)"))))))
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
(defn check-public-import-depth
  "Enforce the repository ceiling on project-internal `public import` chain depth."
  ([public-graph] (check-public-import-depth public-graph max-public-import-depth))
  ([public-graph limit]
   (let [[depth chain] (max-import-chain public-graph)]
     (require! (<= depth limit)
               (str "project public-import chain depth " depth " exceeds limit " limit ": "
                    (if (<= (count chain) 10)
                      (str/join " -> " chain)
                      (str (str/join " -> " (take 6 chain)) " -> ... -> " (str/join " -> " (take-last 4 chain)))))))))
(defn restrict-graph
  "Restrict a dependency graph to modules matching `prefix`."
  [graph prefix]
  (reduce-kv (fn [acc mod deps]
               (if (str/starts-with? mod prefix)
                 (assoc acc mod (set (filter #(str/starts-with? % prefix) deps)))
                 acc))
             {}
             graph))
(defn check-subtree-depths
  "Enforce internal depth ceilings on tracked subtrees."
  ([graph public-graph] (check-subtree-depths graph public-graph subtree-depth-limits))
  ([graph public-graph limits]
   (doseq [[prefix {:keys [all public]}] (sort-by key limits)]
     (let [sub-all (restrict-graph graph prefix)]
       (when (seq sub-all)
         (let [[depth chain] (max-import-chain sub-all)]
           (require! (<= depth all)
                     (str "subtree " prefix " import depth " depth " exceeds limit " all ": "
                          (str/join " -> " (take 6 chain)))))))
     (when public-graph
       (let [sub-pub (restrict-graph public-graph prefix)]
         (when (seq sub-pub)
           (let [[depth chain] (max-import-chain sub-pub)]
             (require! (<= depth public)
                       (str "subtree " prefix " public-import depth " depth " exceeds limit " public ": "
                            (str/join " -> " (take 6 chain)))))))))))
(defn check-test-public-imports
  "Enforce the ratchet on `public import` edges in non-facade `TestPurelib.*` modules."
  ([public-graph] (check-test-public-imports public-graph max-test-public-imports))
  ([public-graph limit]
   (let [total (reduce-kv (fn [acc mod deps]
                            (if (and (str/starts-with? mod "TestPurelib.")
                                     (not= mod "TestPurelib.All"))
                              (+ acc (count deps))
                              acc))
                          0
                          public-graph)]
     (require! (<= total limit)
               (str "TestPurelib non-facade public-import edges " total " exceed limit " limit)))))
(defn check
  ([config graph root] (check config graph nil root))
  ([config graph public-graph root]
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
    (check-domain-dag graph)
    (check-import-depth graph)
    (when public-graph (check-public-import-depth public-graph))
    (check-subtree-depths graph public-graph)
    (when public-graph (check-test-public-imports public-graph))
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
                (closure graph (into ["TestPurelib.All"] executables)))))))
(defn dependencies
  "Check an authored module's project imports against the complete active census."
  [active imports]
  (reduce (fn [deps [dependency _]]
            (require! (not (starts? dependency ["legacy." "CCL.Constructive."])) (str "retired implementation import: " dependency))
            (if-not (project-prefixes (first (str/split dependency #"\."))) deps
              (do (require! (active dependency) (str "missing current project import: " dependency))
                  (conj deps dependency)))) #{} imports))
(defn public-dependencies
  "Select a module's project-internal `public import` dependencies."
  [active imports]
  (reduce (fn [deps [dependency mode]]
            (if (and (string? mode) (str/starts-with? mode "public") (active dependency))
              (conj deps dependency)
              deps))
          #{}
          imports))
