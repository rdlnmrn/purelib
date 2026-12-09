(require '[clojure.data.json :as json]
         '[clojure.string :as str]
         '[clojure.test :refer [deftest is run-tests]]
         '[purelib.file-input :as file]
         '[purelib.source.build-scan :as build]
         '[purelib.source.census :as census]
         '[purelib.source.scan :as scan]
         '[purelib.source.surfaces :as surfaces])
(import '[java.nio.file Files Path])

(defn put! [^Path root relative value]
  (let [path (.resolve root relative)]
    (Files/createDirectories (.getParent path) (make-array java.nio.file.attribute.FileAttribute 0))
    (spit (str path) value)
    path))

(defn source! [root module contents]
  (put! root (str (str/replace module "." "/") ".lean") contents))

(defn project [test]
  (let [root (Files/createTempDirectory "lake-source-scan-" (make-array java.nio.file.attribute.FileAttribute 0))
        roots (into (vec surfaces/reusable)
                    (sort (into surfaces/publication-roots
                                ["Purelib.Examples.All" "TestPurelib.All" "scripts.Support"
                                 "Purelib.Leaf" "papers.CCL.Chapters.Paper" "papers.CCL.Chapters.Bridge"
                                 "papers.RFAP.Chapters.Paper"])))
        config {"defaultTargets" ["Libraries" "regression"]
                "runtimeRegressions" ["regression"]
                "lean_lib" [{"name" "Libraries" "roots" roots}]
                "lean_exe" [{"name" "regression" "root" "TestPurelib.Standalone"}
                            {"name" "observation" "root" "TestPurelib.Observation"}]}]
    (try
      (doseq [module (conj roots "TestPurelib.Standalone" "TestPurelib.Observation")]
        (source! root module "module\n"))
      (source! root "papers.CCL.CCL" (str "module\nimport papers.CCL.Chapters.Paper\n"
                                          "import papers.CCL.Chapters.Bridge\nimport papers.RFAP.Chapters.Paper\n"))
      (source! root "Purelib.Library" "module\nimport Purelib.Leaf\n")
      (source! root "Purelib.Leaf" "module\ndef value := 1\n")
      (put! root "lakefile.lean" "import Lake\n")
      (let [config-file (put! root "config.json" (json/write-str config))
            paths (mapv #(census/label root %) (census/discover-active root config true))
            inventory (put! root "inventory.txt" (str (clojure.string/join "\n" paths) "\n"))
            output (.resolve root ".lake/source.json")
            options {:root root :config config-file :inventory inventory :output output}]
        (test options paths config))
      (finally
        (with-open [contents (Files/walk root (make-array java.nio.file.FileVisitOption 0))]
          (doseq [path (reverse (sort (iterator-seq (.iterator contents))))]
            (Files/deleteIfExists path)))))))

(defn manifest [output]
  (json/read-str (slurp (str output))))

(deftest source-bytes-and-selected-diagnostics
  (project
    (fn [{:keys [root output] :as opts} paths _]
      (is (= {:modules (count paths) :rescanned (count paths)} (build/run! opts)))
      (let [initial (manifest output)]
        (is (= {:modules (count paths) :rescanned 0} (build/run! opts)))
        (is (= initial (manifest output)))
        (let [leaf (.resolve ^Path root "Purelib/Leaf.lean")
              last-modified (Files/getLastModifiedTime leaf file/no-links)]
          (source! root "Purelib.Leaf" "module\ndef value := 2\n")
          (Files/setLastModifiedTime leaf last-modified)
          (is (= 1 (:rescanned (build/run! opts))))
          (is (not= (get-in initial ["modules" "Purelib.Leaf" "sha256"])
                    (get-in (manifest output) ["modules" "Purelib.Leaf" "sha256"]))))
        (let [source (str "module\nset_option /- limit -/ «maxHeartbeats» 0\n"
                          "/- 𝔸 is a comment -/ def witness := Classical.choice datum\n"
                          (apply str (for [n (range 6)]
                                       (str "def term" n " := Purelib.ReallyLongSubject.DeepNamespace.item" n "\n"))))]
          (source! root "Purelib.Leaf" source)
          (is (= 1 (:rescanned (build/run! opts))))
          (let [row (get-in (manifest output) ["modules" "Purelib.Leaf"])
                [mathematics engineering :as candidates] (get row "candidates")
                violations (get row "violations")]
            (is (= ["mathematics" "engineering"] (mapv #(get % "kind") candidates)))
            (is (= "Classical.choice"
                   (let [begin (.offsetByCodePoints source 0 (get mathematics "start"))
                         end (.offsetByCodePoints source 0 (get mathematics "end"))]
                     (subs source begin end))))
            (is (= 2 (get engineering "line")))
            (is (= ["Purelib/Leaf.lean:2: resource override: maxHeartbeats"
                    "Purelib/Leaf.lean:4: repeated namespace Purelib.ReallyLongSubject.DeepNamespace (6 uses on 6 lines)"]
                   violations))
            (is (= [] (get-in (manifest output) ["modules" "Purelib.Library" "violations"])))))
        (source! root "Purelib.Library" "module\nimport all Purelib.Leaf\n")
        (is (= 1 (:rescanned (build/run! opts))))
        (is (= ["Purelib/Library.lean:1: forbidden project-internal import all: Purelib.Leaf"]
               (get-in (manifest output) ["modules" "Purelib.Library" "violations"])))
        (source! root "Purelib.Library"
                 (str "module\nimport Purelib.Leaf\nstructure Wide where\n"
                      (apply str (for [n ["a" "b" "c" "d" "e" "f" "g" "h" "i"]]
                                   (str "  " n " : Nat\n")))))
        (is (= 1 (:rescanned (build/run! opts))))
        (is (= ["Purelib/Library.lean:3: structure Wide has 9 fields (limit 8); decompose into compact named sub-records"]
               (get-in (manifest output) ["modules" "Purelib.Library" "violations"])))
        (source! root "Purelib.Library"
                 (str "module\nimport Purelib.Leaf\ninductive WideInd where\n  | mk "
                      (apply str (for [i (range 16)] (str "(a" i " : Nat) ")))
                      ": WideInd\n"))
        (is (= 1 (:rescanned (build/run! opts))))
        (is (= ["Purelib/Library.lean:4: inductive constructor WideInd.mk has 16 binders (limit 15); bundle arguments into a compact payload structure"]
               (get-in (manifest output) ["modules" "Purelib.Library" "violations"])))
        (source! root "Purelib.Library" "module\nimport Purelib.Leaf\nabbrev Bad := Nat × Nat × Nat × Nat\n")
        (is (= 1 (:rescanned (build/run! opts))))
        (is (= ["Purelib/Library.lean:3: type alias Bad has 4 `Prod` (`×`) factors (limit 3); replace with a nominal `structure`"]
               (get-in (manifest output) ["modules" "Purelib.Library" "violations"])))
        (source! root "Purelib.Library" "module\nimport Purelib.Leaf\n")
        (is (= 1 (:rescanned (build/run! opts))))
        (is (= [] (get-in (manifest output) ["modules" "Purelib.Library" "violations"])))))))

(deftest damaged-evidence-and-failed-input-changes
  (project
    (fn [{:keys [root config inventory output] :as opts} paths package]
      (build/run! opts)
      (let [complete (slurp (str output))]
        (spit (str output) (json/write-str (assoc-in (manifest output) ["modules" "Purelib.Leaf" "imports"] [["Fabricated" "ordinary"]])))
        (is (= (count paths) (:rescanned (build/run! opts))))
        (is (= complete (slurp (str output))))
        (source! root "Purelib.Library" "module\nimport TestPurelib.All\n")
        (is (thrown-with-msg? clojure.lang.ExceptionInfo #"depend on regression" (build/run! opts)))
        (is (= complete (slurp (str output))))
        (source! root "Purelib.Library" "module\nimport Purelib.Leaf\n")
        (spit (str config) (json/write-str (update package "defaultTargets" conj "observation")))
        (is (thrown-with-msg? clojure.lang.ExceptionInfo #"executables outside verifyRegressions: observation" (build/run! opts)))
        (is (= complete (slurp (str output))))
        (spit (str config) (json/write-str (assoc package "defaultTargets" ["regression"])))
        (is (thrown-with-msg? clojure.lang.ExceptionInfo #"defaultTargets" (build/run! opts)))
        (is (= complete (slurp (str output))))
        (spit (str config) (json/write-str package))
        (spit (str inventory) "Purelib/Leaf.lean\n")
        (is (thrown-with-msg? clojure.lang.ExceptionInfo #"source census disagrees" (build/run! opts)))
        (spit (str inventory) (str (clojure.string/join "\n" paths) "\n"))
        (let [analyze scan/analyze]
          (source! root "Purelib.Leaf" "module\ndef value := 2\n")
          (with-redefs [scan/analyze (fn [path contents sha]
                                       (let [row (analyze path contents sha)]
                                         (source! root "Purelib.Leaf" "module\ndef value := 3\n")
                                         row))]
            (is (thrown-with-msg? clojure.lang.ExceptionInfo #"input changed" (build/run! opts)))))
        (is (= complete (slurp (str output))))
        (is (= 1 (:rescanned (build/run! opts))))))))

(let [{:keys [fail error]} (run-tests)]
  (shutdown-agents)
  (when (pos? (+ fail error)) (System/exit 1)))
