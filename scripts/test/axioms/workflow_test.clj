(ns purelib.axiom-workflow-test
  (:require [clojure.test :refer [deftest is run-tests]]
            [purelib.axioms.workflow :as workflow] [purelib.axioms.lake-prepared :as lake-prepared]
            [purelib.artifacts.bytes :as b] [purelib.kernel.inputs :as inputs]
            [purelib.artifacts.audit :as audit] [purelib.artifacts.imports :as imports]
            [purelib.resources :as resources])
  (:import [java.nio.file Files]))

(deftest independent-environments
  (let [records [["project" "Ordinary"] ["project" "scripts.First"] ["project" "Importer"] ["canonical" "@canonical"]]
        graph {"Ordinary" [] "scripts.First" [] "Importer" ["scripts.First"]}
        config {"lean_exe" [{"root" "scripts.First"}]}]
    (is (= [[["project" "Ordinary"] ["canonical" "@canonical"]]
            [["project" "scripts.First"]] [["project" "Importer"]]]
           (workflow/groups records graph config)))
    (doseq [bad [(conj records (first records)) [["project" "Unknown"]]
                 [["canonical" "Ordinary"]] [["invalid" "Ordinary"]]]]
      (is (thrown? clojure.lang.ExceptionInfo (workflow/groups bad graph config))))
    (is (thrown? clojure.lang.ExceptionInfo (workflow/groups records (assoc graph "Importer" ["Missing"]) config)))))

(deftest large-ordinary-scope-is-partitioned
  (let [ordinary (mapv #(vector "project" (str "Mod" %)) (range 350))
        graph (into {} (map #(vector (second %) [])) ordinary)
        partitioned (workflow/groups ordinary graph {})]
    (is (= 3 (count partitioned)))
    (is (= [160 160 30] (mapv count partitioned)))
    (is (= ordinary (vec (mapcat identity partitioned))))))

(deftest batches-share-imports-and-isolate-expensive-roots
  (let [records (mapv #(vector "project" %) ["A" "B" "C" "Large" "D" "Script"])
        graph {"A" ["X"] "B" ["X"] "C" ["U"] "Large" ["X" "Y" "Z"] "D" ["Y"]
               "Script" ["X"] "U" [] "X" [] "Y" [] "Z" []}
        config {"lean_exe" [{"root" "Script"}]}]
    (is (= [[(nth records 0) (nth records 1)] [(nth records 2)]
            [(nth records 3) (nth records 4)] [(nth records 5)]]
           (workflow/groups records graph config 10 1)))))

(deftest memory-and-core-admission
  (with-redefs [resources/cpus (constantly 8) resources/available-memory (constantly (* 32 resources/gib))]
    (doseq [[heap expected] [[4 1] [8 2] [16 2]]]
      (is (= expected (:workers (workflow/jobs {} 12
                                              8 (* 32 resources/gib) (* heap resources/gib))))))
    (is (= 1 (:workers (workflow/jobs {} 12 1 (* 32 resources/gib) (* 16 resources/gib)))))
    (is (= 1 (:workers (workflow/jobs {} 1))))
    (with-redefs [resources/available-memory (constantly nil)]
      (is (= 1 (:workers (workflow/jobs {} 4)))))
    (with-redefs [resources/available-memory (constantly (* 2 resources/gib))]
      (is (= 1 (:workers (workflow/jobs {} 4)))))))

(deftest controller-heap-respects-available-memory
  (with-redefs [resources/cpus (constantly 8) resources/available-memory (constantly (* 32 resources/gib))]
    (doseq [[available expected]
            [[(* 64 resources/gib) 32768]
             [(* 32 resources/gib) 24576]
             [(* 8 resources/gib) 6144]
             [(* 2 resources/gib) 1536]
             [nil 4096]]]
      (with-redefs [resources/available-memory (constantly available)]
        (is (= {:heap-mib expected :processors 8} (workflow/controller-budget {})))))
    (with-redefs [resources/cpus (constantly 1) resources/available-memory (constantly (* 8 resources/gib))]
      (is (= {:heap-mib 6144 :processors 1} (workflow/controller-budget {}))))))

(deftest exact-worker-results
  (let [path (Files/createTempFile "axiom-results-" ".tsv" (make-array java.nio.file.attribute.FileAttribute 0))
        selected [["project" "M" "key" "tool"] ["canonical" "@canonical" "key" "tool"]]
        hash-bytes (apply str (repeat 64 "a"))
        worker {:result path :records [["project" "M"] ["canonical" "@canonical"]]
                :logical-root-bindings {["project" "M"] [hash-bytes 0]
                                        ["canonical" "@canonical"] [hash-bytes 3]}}]
    (try
      (spit (str path) "project\tM\t0\ncanonical\t@canonical\t3\n")
      (is (= [(conj (first selected) hash-bytes 0) (conj (second selected) hash-bytes 3)]
             (#'workflow/checked-results [worker] selected)))
      (doseq [changed [(dissoc worker :logical-root-bindings)
                       (assoc-in worker [:logical-root-bindings ["project" "M"]] [hash-bytes 1])
                       (assoc-in worker [:logical-root-bindings ["project" "M"]] ["unknown" 0])]]
        (is (thrown-with-msg? clojure.lang.ExceptionInfo #"logical root identities"
                              (#'workflow/checked-results [changed] selected))))
      (doseq [bad ["" "project\tM\t1\n" "project\tM\t1\nproject\tM\t1\ncanonical\t@canonical\t3\n"
                   "project\tOther\t1\ncanonical\t@canonical\t3\n" "project\tM\t-1\ncanonical\t@canonical\t3\n"
                   "project\tM\t9223372036854775808\ncanonical\t@canonical\t3\n" "project\tM\ncanonical\t@canonical\t3\n"]]
        (spit (str path) bad)
        (is (thrown? clojure.lang.ExceptionInfo
              (#'workflow/checked-results [worker] selected))))
      (spit (str path) "canonical\t@canonical\t3\n")
      (is (thrown-with-msg? clojure.lang.ExceptionInfo #"outside its assigned scope"
            (#'workflow/checked-results [{:result path :records [["project" "M"]]}] selected)))
      (finally (Files/deleteIfExists path)))))

(deftest worker-diagnostics-only-when-requested
  (doseq [report? [false true]]
    (let [directory (Files/createTempDirectory "axiom-worker-files-" (make-array java.nio.file.attribute.FileAttribute 0))
          outputs #{"ProjectAxiomAudit.0.tsv" "ProjectAxiomAudit.0.tsv.closures.jsonl"}
          diagnostics #{"project-modules.0.txt" "assignments.0.tsv" "ProjectAxiomAudit.0.json" "ProjectAxiomAudit.0.log"}]
      (try
        (let [result (with-redefs [imports/retained-context identity
                                   audit/check (fn [request _ _ _]
                                                 (spit (get request "result") "project\tM\t1\n")
                                                 (spit (str (get request "result") ".closures.jsonl") "{}\n")
                                                 {:ok false :message "fixture rejected"})]
                       (#'workflow/worker! 0 [["project" "M"]] {:context {:search []}} ["M"]
                                           {:report (when report? "requested")} {} directory 1))]
          (is (false? (:ok result)))
          (is (= "error: fixture rejected\n" (:log result)))
          (with-open [files (Files/list directory)]
            (is (= (cond-> outputs report? (into diagnostics))
                   (set (map #(str (.getFileName %)) (iterator-seq (.iterator files))))))))
        (finally
          (with-open [files (Files/list directory)]
            (doseq [file (iterator-seq (.iterator files))] (Files/delete file)))
          (Files/delete directory))))))

(deftest lake-pins-cover-every-configured-executable-and-its-root
  (let [root (Files/createTempDirectory "axiom-executable-pins-" (make-array java.nio.file.attribute.FileAttribute 0))
        dir (.resolve root ".lake/build/bin")
        session {:root root :binding (inputs/bindings)}
        configuration {"lean_exe" [{"name" "observer.first" "root" "First.Main"}
                                    {"name" "second" "root" "Second.Main" "exeName" "other-binary"}]}
        modules ["First.Main" "Second.Main" "Unused"]
        read-pins (partial #'lake-prepared/executable-pins! session configuration modules)
        pin! (fn [module basename]
               (let [path (.resolve dir basename)]
                 (spit (str path) (str "executable for " module))
                 (is (.setExecutable (.toFile path) true))
                 {"root" module "path" (str path) "route" (str (.toRealPath path b/no-links))
                  "sha256" (b/file-sha path)}))]
    (try
      (Files/createDirectories dir (make-array java.nio.file.attribute.FileAttribute 0))
      (let [first-pin (pin! "First.Main" "observer-first")
            second-pin (pin! "Second.Main" "other-binary")
            pins {"observer.first" first-pin "second" second-pin}
            bound (read-pins pins)
            roots (lake-prepared/configured-executable-roots! configuration modules)]
        (is (= {"observer.first" "First.Main" "second" "Second.Main"} roots))
        (is (= (get first-pin "sha256") (get-in bound ["observer.first" :sha256])))
        (doseq [bad [(dissoc pins "second")
                     (assoc pins "unconfigured" first-pin)
                     (assoc-in pins ["second" "root"] "Unused")
                     (assoc pins "second" (assoc first-pin "root" "Second.Main"))
                     (assoc-in pins ["second" "route"] (get first-pin "route"))
                     (assoc-in pins ["second" "sha256"] (get first-pin "sha256"))]]
          (is (thrown? clojure.lang.ExceptionInfo (read-pins bad))))
        (is (thrown? clojure.lang.ExceptionInfo
                     (lake-prepared/configured-executable-roots! configuration ["First.Main"])))
        (is (thrown? clojure.lang.ExceptionInfo
                     (lake-prepared/configured-executable-roots!
                       (update configuration "lean_exe" conj (first (get configuration "lean_exe"))) modules)))
        (spit (get second-pin "path") "stale executable")
        (is (thrown-with-msg? clojure.lang.ExceptionInfo #"changed invocation input"
                              (inputs/verify-signatures! (:binding session)))))
      (finally (#'workflow/delete-tree! root)))))

(defn run-suite []
  (let [result (run-tests 'purelib.axiom-workflow-test)]
    (b/require! (zero? (+ (:fail result) (:error result))) "axiom workflow regressions failed")))
