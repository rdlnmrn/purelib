(ns purelib.test.axioms
  "Authoritative audit cache selection, mathematical roots, execution coverage and mutation rejection."
  (:require [clojure.test :refer [deftest is]] [clojure.string :as str] [purelib.testing :as t]
            [purelib.testing.audit :as fixture] [purelib.artifacts.bytes :as b] [purelib.artifacts.audit :as audit]
            [purelib.axioms.workflow :as workflow] [purelib.jvm :as jvm] [purelib.compiled-graph :as graph]
            [purelib.file-input :as file] [purelib.verification.lock :as lock])
  (:import [java.nio.file Files]))

(defn- passes [result] (is (= 0 (:raw-exit-code result)) (:out result)) (:out result))

(deftest group-evidence-retains-both-ir-files-beyond-eight-entries
  (let [root (t/root)
        classpath (str (.resolve root "scripts/bb") ":" (.resolve root "scripts/clojure/src"))
        expression "(require 'purelib.build.axioms)
                    (let [pairs (partition 2 (mapv (fn [i] [i (- i)]) (range 22)))
                          files (zipmap (range) pairs)
                          selected (#'purelib.build.axioms/group-ir-evidence files (range 10))]
                      (prn (= selected (zipmap (range 20) (map - (range 20))))))"]
    (is (= "true" (str/trim (:out (t/exec! ["bb" "-cp" classpath "-e" expression])))))))

(deftest checked-environment-and-replay-share-the-artifact-read-lease
  (doseq [args [["Purelib.Target"] ["--no-build" "Purelib.Target"]]]
    (fixture/with-workflow!
      (fn [{:keys [root cache] :as data}]
        (let [build-lock (.resolve root ".lake/BUILD.lock")
              calls (.resolve root "calls")
              overrides {"EXPECT_AUDIT_LEASE" "shared"}]
          (lock/with-lock! build-lock
            (fn []
              (let [result (fixture/run! data args overrides)]
                (is (= 1 (:raw-exit-code result)) (:out result))
                (is (str/includes? (:out result) "another completion-check run is active"))
                (is (not (str/includes? (b/read-text calls) "env\u0000")))
                (is (not (Files/exists cache b/no-links))))))
          (passes (fixture/run! data args overrides))
          (let [result (fixture/run! data args (assoc overrides "FAIL_REPLAY" "1"))]
            (is (= 11 (:raw-exit-code result)) (:out result)))
          (is (= :released (lock/with-lock! build-lock (constantly :released)))))))))

(deftest inherited-build-lock-verification-checks-exclusivity-and-target
  (fixture/with-workflow!
    (fn [{:keys [root]}]
      (let [build-lock (.resolve root ".lake/BUILD.lock")]
        (#'lock/with-file-lock! build-lock 1 false true
          (fn [fd]
            (is (thrown-with-msg? clojure.lang.ExceptionInfo #"invalid inherited exclusive build lock"
                                  (lock/verify-inherited! build-lock (str fd))))
            (is (false? (boolean (lock/exclusive-descriptor? build-lock "self" fd))))))
        (lock/with-inheritable-lock! build-lock
          (fn [fd]
            (is (= fd (lock/verify-inherited! build-lock (str fd))))
            (is (thrown-with-msg? clojure.lang.ExceptionInfo #"invalid inherited exclusive build lock"
                                  (lock/verify-inherited! (.resolve root "lakefile.lean") (str fd))))))))))

(deftest scoped-cache-replay-and-exact-dependency-invalidation
  (fixture/with-workflow!
    (fn [{:keys [root module!] :as data}]
      (is (str/includes? (passes (fixture/run! data ["--no-build" "Purelib.Target"])) "0 hits, 3 checked"))
      (is (str/includes? (passes (fixture/run! data ["Purelib.Target"])) "3 hits, 0 checked"))
      (is (= ["replay" "replay"] (str/split-lines (b/read-text (.resolve root "replays")))))
      (module! "Purelib.Target" [["Purelib.Target.changed" 1 1 nil]])
      (is (str/includes? (passes (fixture/run! data ["Purelib.Target"])) "2 hits, 1 checked"))
      (module! (first (get audit/policy "support")) [["Support.changed" 1 1 nil]])
      (is (str/includes? (passes (fixture/run! data ["Purelib.Target"])) "0 hits, 3 checked")))))

(deftest full-cache-keeps-unselected-passes-and-real-zero-counts
  (fixture/with-workflow!
    (fn [{:keys [cache] :as data}]
      (passes (fixture/run! data ["--full"]))
      (is (str/includes? (passes (fixture/run! data ["Purelib.Target"])) "3 hits, 0 checked"))
      (passes (fixture/run! data []))
      (is (some #(and (str/includes? % "\tPurelib.Empty\t") (str/ends-with? % "\t0")) (str/split-lines (b/read-text cache)))))))

(deftest full-configured-audit-requires-authoritative-execution-coverage
  (fixture/with-workflow!
    (fn [{:keys [root cache module!] :as data}]
      (module! "scripts.AuditTarget" [["AuditTarget.value" 1 1 nil]])
      (module! (get audit/policy "regression_module") [["main" 1 1 nil]])
      (spit (str (.resolve root "lakefile.toml"))
            "\n[[lean_lib]]\nname='AuditTarget'\nroots=['scripts.AuditTarget']\n" :append true)
      (passes (fixture/run! data ["--configured-scripts" "scripts.AuditTarget"]))
      (let [before (str/split-lines (b/read-text cache))
            args ["--configured-scripts" "--full"]
            checked (fixture/run! data args)
            logical-passes (str/split-lines (b/read-text cache))
            obligations (.resolve root "cache/execution-obligations")
            first-path (with-open [files (Files/newDirectoryStream obligations "*.json")]
                         (first (iterator-seq (.iterator files))))
            first-report (b/read-text first-path)
            report (graph/parse-json first-report)
            scopes (into {} (map (juxt #(get % "module") identity)) (get report "scopes"))
            reused (fixture/run! data args)
            uncached (fixture/run! data args {"AXIOM_AUDIT_CACHE" "0"})]
        (doseq [result [checked reused uncached]]
          (is (= 1 (:raw-exit-code result)) (:out result))
          (is (str/includes? (:out result) "Implemented retained logical construction exclusions checked."))
          (is (str/includes? (:out result) "combined axiom audit incomplete: authoritative execution coverage")))
        (is (re-find #"3 hits, [1-9][0-9]* checked" (:out checked)))
        (is (> (count logical-passes) (count before)))
        (is (every? (set logical-passes) before))
        (is (str/includes? (:out reused) (str (count logical-passes) " hits, 0 checked")))
        (is (= logical-passes (str/split-lines (b/read-text cache))))
        (is (= "incomplete" (get report "status")))
        (is (true? (get report "diagnostic_only")))
        (is (= (str (file/sha256 (Files/readAllBytes first-path)) ".json")
               (str (.getFileName first-path))))
        (is (pos? (get-in report ["authoritative_execution_coverage" "violation_count"])))
        (let [passes (into {} (map (fn [line] (let [[_ module _ _ roots-sha256 count] (str/split line #"\t")]
                                                [module [roots-sha256 (parse-long count)]]))) logical-passes)]
          (is (= passes (into {} (map (fn [[module scope]]
                                        [module [(get scope "logical_roots_sha256") (get scope "root_count")]])) scopes)))
          (is (= (reduce + (map second (vals passes))) (get report "selected_root_assignments"))))
        (is (contains? scopes "scripts.AuditTarget"))
        (is (contains? scopes (get audit/policy "regression_module")))
        (is (= first-report (b/read-text first-path)))
        (doseq [result [reused uncached]]
          (is (str/includes? (:out result) (str first-path))))
        (is (str/includes? (:out uncached) (str "0 hits, " (count logical-passes) " checked")))
        (with-open [files (Files/newDirectoryStream obligations "*.json")]
          (is (= [first-path] (vec (iterator-seq (.iterator files))))))
        (is (= (repeat 4 "replay") (str/split-lines (b/read-text (.resolve root "replays")))))
        (is (str/includes? (passes (fixture/run! data ["--configured-scripts" "scripts.AuditTarget"]))
                           "3 hits, 0 checked"))))))

(deftest build-replay-input-and-scope-failures-preserve-the-previous-cache
  (doseq [[environment code message] [[{"FAIL_BUILD" "1"} 7 "build/currentness gate failed"]
                                      [{"FAIL_REPLAY" "1"} 11 "failed"]
                                      [{"ADD_SHADOW" "1"} 1 "resolution changed"]
                                      [{"ADD_SOURCE" "1"} 1 "changed source scope"]
                                      [{"MUTATE_ARTIFACT" "1"} 1 "changed invocation input"]]]
    (fixture/with-workflow!
      (fn [{:keys [cache] :as data}]
        (passes (fixture/run! data ["Purelib.Target"]))
        (let [before (b/read-text cache) result (fixture/run! data ["Purelib.Target"] environment)]
          (is (= code (:raw-exit-code result)) (:out result))
          (is (str/includes? (:out result) message))
          (is (= before (b/read-text cache))))))))

(deftest canonical-diagnostics-and-cached-audits-use-the-mathematical-root-policy
  (fixture/with-workflow!
    (fn [{:keys [root cache module!] :as data}]
      (let [canonical (first (get audit/policy "canonical")) options {:imports ["External.Facts"] :meta ["Canonical.hiddenMeta"]}
            declarations [["Canonical.clean" 1 1 nil] ["Canonical.hiddenMeta" 1 1 "propext"]
                          ["Canonical.generated.eq_def" 1 1 "propext"]]]
        (module! "External.Facts" [["propext" 0 0 nil]] {:source false})
        (module! canonical declarations options)
        (passes (fixture/run! data ["Purelib.Target"]))
        (let [before (b/read-text cache) reports (.resolve root "reports")]
          (passes (fixture/run! data ["Purelib/Target.lean" "Purelib.Empty" "--report-ir-only"]
                               {"AXIOM_AUDIT_REPORT_DIR" (str reports)}))
          (is (= before (b/read-text cache)))
          (with-open [entries (Files/newDirectoryStream reports "run.*")]
            (let [run (first (iterator-seq (.iterator entries)))
                  rows (map graph/parse-json (str/split-lines (b/read-text (.resolve run "closures.0.jsonl"))))]
              (is (= ["Canonical.clean"] (mapv #(get % "name") (filter #(= canonical (get % "scanned_module")) rows))))
              (doseq [name ["inputs.tsv" "module-inputs.json" "host-input-fingerprints.tsv" "metadata-fingerprints.tsv" "worker-plan.tsv"
                            "checker-clojure/purelib/axioms/workflow.clj" "checker-clojure/purelib/audit_graph.clj" "checker-clojure/purelib/compiled_graph.clj"]]
                (is (Files/isRegularFile (.resolve run name) b/no-links) name))))
          (module! canonical (conj declarations ["Canonical.consumer" 1 1 "Canonical.generated.eq_def"]) options)
          (let [failed (fixture/run! data ["Purelib.Target"])]
            (is (= 1 (:raw-exit-code failed)))
            (is (str/includes? (:out failed) "Canonical.consumer: [propext]"))
            (is (= before (b/read-text cache)))))))))

(deftest duplicate-pass-records-are-rechecked-and-empty-canonical-support-never-passes
  (fixture/with-workflow!
    (fn [{:keys [cache module!] :as data}]
      (passes (fixture/run! data ["Purelib.Target"]))
      (let [rows (str/split-lines (b/read-text cache)) target (first (filter #(str/starts-with? % "project\tPurelib.Target\t") rows))]
        (spit (str cache) (str (str/join "\n" (conj (vec rows) target)) "\n"))
        (is (str/includes? (passes (fixture/run! data ["Purelib.Target"])) "2 hits, 1 checked"))
        (let [repaired (str/split-lines (b/read-text cache))]
          (is (= (count repaired) (count (set repaired))))
          (spit (str cache) (str (str/join "\n" (map #(if (str/starts-with? % "canonical\t") (str/replace % #"\t[^\t]+$" "\t0") %) repaired)) "\n"))
          (let [failed (fixture/run! data ["Purelib.Target"])]
            (is (= 1 (:raw-exit-code failed)))
            (is (str/includes? (:out failed) "did not cover the complete audit surface")))))
      (doseq [name (get audit/policy "canonical")] (module! name []))
      (let [failed (fixture/run! data ["Purelib.Target"])]
        (is (= 1 (:raw-exit-code failed)))
        (is (str/includes? (:out failed) "canonical audit has no mathematical roots"))))))

(deftest scope-admission-and-malformed-worker-results
  (let [file "scripts/test/axioms/workflow_test.clj"
        expression (str "(load-file " (pr-str (str (.resolve (t/root) file))) ") (purelib.axiom-workflow-test/run-suite)")]
    (is (thrown-with-msg? Exception #"--report-ir-only requires"
                          (workflow/arguments ["--report-ir-only"] {})))
    (is (thrown-with-msg? Exception #"--full cannot be combined"
                          (workflow/arguments ["--full" "Purelib.Target"] {})))
    (is (re-find #"0 failures, 0 errors[.]" (:out (t/exec! (jvm/command {:heap-mib 1024} ["-e" expression])))))))
