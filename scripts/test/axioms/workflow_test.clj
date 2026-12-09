(ns purelib.axiom-workflow-test
  (:require [clojure.test :refer [deftest is run-tests]]
            [purelib.axioms.workflow :as workflow] [purelib.axioms.lake-prepared :as lake-prepared]
            [purelib.artifacts.bytes :as b] [purelib.kernel.inputs :as inputs]
            [purelib.artifacts.audit :as audit] [purelib.artifacts.imports :as imports]
            [purelib.artifacts.names :as names] [purelib.resources :as resources])
  (:import [java.nio.file Files] [java.util HashMap]))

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
    (doseq [[heap expected] [[4 1] [8 4] [16 8]]]
      (is (= expected (:workers (workflow/jobs {} 12
                                              8 (* 32 resources/gib) (* heap resources/gib))))))
    (is (= 24 (:workers (workflow/jobs {} 64 94 (* 128 resources/gib) (* 32 resources/gib)))))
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

(deftest execution-coverage-cache-round-trip-and-invalidation
  (let [dir (Files/createTempDirectory "axiom-exec-cache-" (make-array java.nio.file.attribute.FileAttribute 0))
        cache-file (.resolve dir "execution-passes-v1.json")
        sig-a (apply str (repeat 64 "1"))
        sig-b (apply str (repeat 64 "2"))
        key-m (apply str (repeat 64 "a"))
        key-n (apply str (repeat 64 "b"))
        wanted [["project" "Purelib.M" key-m sig-a]
                ["project" "Purelib.N" key-n sig-a]]
        clean-outcome {:ok true
                       :records [["project" "Purelib.M"]]
                       :execution-coverage {:ok true
                                            :visited_ir_nodes 42
                                            :verified_ctor_idx_registrations 3
                                            :verified_ctor_idx_reached 2
                                            :checked_csimp_edges 0
                                            :admitted_externs {"Init.Prelude:Nat.add" 1}
                                            :admitted_core_unsafes {}
                                            :violations []}}
        dirty-outcome {:ok true
                       :records [["project" "Purelib.N"]]
                       :execution-coverage {:ok false
                                            :visited_ir_nodes 10
                                            :verified_ctor_idx_registrations 0
                                            :verified_ctor_idx_reached 0
                                            :checked_csimp_edges 0
                                            :admitted_externs {}
                                            :admitted_core_unsafes {}
                                            :violations [{:kind :unadmitted-extern}]}}]
    (try
      (#'workflow/write-execution-cache! cache-file sig-a {:passes {} :summaries {}}
                                         [clean-outcome dirty-outcome] wanted (constantly nil))
      (let [loaded (#'workflow/read-execution-cache cache-file sig-a)
            k-m (#'workflow/execution-cache-key "project" "Purelib.M" key-m)
            k-n (#'workflow/execution-cache-key "project" "Purelib.N" key-n)
            sid (get-in loaded [:passes k-m])]
        (is (some? sid))
        (is (nil? (get-in loaded [:passes k-n])))
        (is (= 42 (get-in loaded [:summaries sid :visited_ir_nodes])))
        (is (= {"Init.Prelude:Nat.add" 1} (get-in loaded [:summaries sid :admitted_externs]))))
      (is (= {:passes {} :summaries {}} (#'workflow/read-execution-cache cache-file sig-b)))
      (finally (#'workflow/delete-tree! dir)))))

(deftest shortest-axiom-path-is-minimal-and-deterministic
  (let [pool (names/pool)
        n #(names/query pool (names/parse %))
        root (n "Purelib.Demo.claim")
        long-a (n "Purelib.Demo.longStep")
        long-b (n "Purelib.Demo.deeperStep")
        short-z (n "Purelib.Demo.zHelper")
        short-a (n "Purelib.Demo.aHelper")
        clean (n "Purelib.Demo.cleanHelper")
        ax-q (n "Quot.sound")
        ax-c (n "Classical.choice")
        projections (doto (HashMap.)
                      (.put root [clean long-a short-z short-a])
                      (.put clean [])
                      (.put long-a [long-b])
                      (.put long-b [ax-q])
                      (.put short-z [ax-q ax-c])
                      (.put short-a [ax-q]))
        answers (doto (HashMap.)
                  (.put root [ax-c ax-q])
                  (.put clean [])
                  (.put long-a [ax-q])
                  (.put long-b [ax-q])
                  (.put short-z [ax-c ax-q])
                  (.put short-a [ax-q])
                  (.put ax-q [ax-q])
                  (.put ax-c [ax-c]))
        service {:projections projections :answers answers}]
    (is (= ["Purelib.Demo.claim" "Purelib.Demo.aHelper" "Quot.sound"]
           (mapv names/render (audit/shortest-axiom-path service root ax-q))))
    (is (= ["Purelib.Demo.claim" "Purelib.Demo.zHelper" "Classical.choice"]
           (mapv names/render (audit/shortest-axiom-path service root ax-c))))
    (is (= ["Quot.sound"]
           (mapv names/render (audit/shortest-axiom-path service ax-q ax-q))))
    (is (nil? (audit/shortest-axiom-path service clean ax-q)))))

(defn run-suite []
  (let [result (run-tests 'purelib.axiom-workflow-test)]
    (b/require! (zero? (+ (:fail result) (:error result))) "axiom workflow regressions failed")))
