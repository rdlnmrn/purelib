(ns tooling-test
  (:require [clojure.test :refer [*initial-report-counters* *report-counters* deftest do-report is run-tests test-vars]] [clojure.string :as str]
            [purelib.artifacts.bytes :as b] [purelib.json :as j] [purelib.testing]
            [purelib.verification.tooling :as tooling] [purelib.verification.inputs :as inputs]
            [purelib.verification.dependencies :as dependencies] [purelib.verification.pool :as pool]
            [purelib.verification.driver :as driver]
            [purelib.verification.policy :as policy]
            [purelib.verification.checkpoints :as checkpoints])
  (:import [java.nio.file Files]))

(def a "purelib.test.sample-a/one")
(def b "purelib.test.sample-b/one")
(defn put! [root name text] (purelib.testing/put! root name text))
(defn initialise! [root]
  (purelib.testing/git! root "init" "-q")
  (put! root ".gitignore" ".lake/\n")
  (put! root "scripts/clojure/src/purelib/verification/test_runner.clj" "(ns purelib.verification.test-runner)\n")
  (put! root "scripts/helper_a.clj" "7\n") (put! root "scripts/helper_b.clj" "7\n")
  (put! root "scripts/unrelated.clj" "1\n")
  (put! root "scripts/clojure/src/purelib/verification/policy.clj" "(ns purelib.verification.policy)\n")
  (put! root "scripts/expected_cpus.txt" (str/join "," (policy/affinity)))
  (doseq [suffix ["a" "b"]]
    (put! root (str "scripts/test/suites/" suffix ".clj")
      (str "(ns purelib.test.sample-" suffix " (:require [clojure.test :refer [deftest is]] [purelib.verification.policy :as policy]))\n"
           "(def helper (load-file \"scripts/helper_" suffix ".clj\"))\n"
           "(deftest one (is (= 7 helper)) "
           "(is (= (clojure.string/join \",\" (policy/affinity)) (slurp \"scripts/expected_cpus.txt\"))))\n"))))
(defn temporary [f]
  (purelib.testing/with-temp [root "tooling-controller-"] (initialise! root) (f root)))
(defn environment [root]
  (-> (into {} (System/getenv)) (dissoc "CCL_CORE_PREFIX" "LEAN_PATH")
      (assoc "LEAN_SYSROOT" (str root "/sdk"))))
(defn inventory [root names] (select-keys (tooling/discover! root) names))
(defn run-controller [root names extra]
  (tooling/execute! root (.resolve root ".lake/report") (or (:environment extra) (environment root))
    (merge {:resume true :memory (* 3 1024 1024 1024) :discover (fn [& _] (inventory root names)) :input-options {:compiled false}}
           (dissoc extra :environment))))

(deftest discovered-resource-budgets-and-case-policy
  (temporary
    (fn [root]
      (is (= #{a b} (set (keys (tooling/discover! root)))))
      (is (= (* 2 1024 1024 1024) (tooling/reservation (get (tooling/discover! root) a))))
      (let [env (assoc (environment root) "INVOCATION_ID" "secret"
                                       "PURELIB_RELEASE_EVIDENCE" "/supervisor-only/lake-evidence.json"
                                       "PURELIB_RELEASE_REQUEST" "/supervisor-only/request"
                                       "PURELIB_RELEASE_FRESH" "1")]
        (is (not-any? #(contains? (tooling/worker-environment env {}) %)
                     ["INVOCATION_ID" "PURELIB_RELEASE_EVIDENCE" "PURELIB_RELEASE_REQUEST" "PURELIB_RELEASE_FRESH"]))))))

(deftest literal-owners-reuse-selected-values-and-ignore-unrelated-files
  (temporary
    (fn [root]
      (put! root "scripts/clojure/src/purelib/verification/policy.clj" "(ns purelib.verification.policy)\n")
      (let [context (inputs/context root (environment root) nil) deps (dependencies/state context)
            select! #(dependencies/sources! deps (inputs/snapshot! context) %)
            first (select! a) other (select! b)]
        (is (contains? first "scripts/helper_a.clj")) (is (not (contains? first "scripts/helper_b.clj")))
        (is (contains? other "scripts/helper_b.clj")) (is (not (contains? other "scripts/helper_a.clj")))
        (is (not (contains? first "scripts/unrelated.clj")))
        (is (identical? first (select! a)))
        (put! root "scripts/unrelated.clj" "2\n")
        (is (identical? first (select! a)))
        (put! root "scripts/helper_a.clj" "8\n")
        (is (not= first (select! a)))))))

(deftest clojure-closures-resources-and-conservative-loading
  (temporary
    (fn [root]
      (let [entry "scripts/test/sample/closure.clj" helper "scripts/clojure/src/purelib/sample.clj"
            unused "scripts/clojure/src/purelib/unrelated.clj" resource "scripts/clojure/src/purelib/policy.json"
            context (inputs/context root (environment root) nil)
            select! (fn [] (let [snapshot (inputs/snapshot! context)]
                             (dependencies/clojure-sources! context snapshot (select-keys snapshot [entry]))))]
        (put! root entry "(ns fixture (:require [purelib.sample :as sample]))\n(sample/run)\n")
        (put! root helper "(ns purelib.sample)\n(defn run [] 1)\n")
        (put! root unused "(ns purelib.unrelated)\n")
        (put! root resource "{}")
        (let [first (select!)]
          (is (= #{entry helper resource} (set (keys first))))
          (put! root unused "(ns purelib.unrelated)\n(def changed 2)\n")
          (is (= first (select!)))
          (put! root entry "(ns fixture)\n(load-file (str \"scripts/\" \"dynamic.clj\"))\n")
          (is (contains? (select!) unused)))))))

(deftest checkpoint-validation-defers-only-dependents-not-independent-jobs
  (temporary
    (fn [root]
      (let [marker (.resolve root "refilled") dependent (.resolve root "dependent") validated (atom false)
            jobs [{:name "first" :command ["/bin/true"] :cost 3000000}
                  {:name "independent" :command ["/bin/sh" "-c" "touch \"$1\"; sleep .1" "fixture" (str marker)] :cost 2000000}
                  {:name "dependent" :command ["/bin/touch" (str dependent)] :depends ["first"] :cost 1000000}]
            requests (into {} (map (fn [{:keys [name command]}] [name {"name" name "command" command}]) jobs))
            result (pool/run! jobs (.resolve root ".lake/pool")
                     {:root root :workers 1 :memory (* 2 1024 1024 1024) :environment (environment root)
                      :store (checkpoints/store (.resolve root ".lake/checkpoints")) :requests requests
                      :validate (fn [names]
                                  (when (and (some #{"first"} names) (compare-and-set! validated false true))
                                    (let [deadline (+ (System/nanoTime) 10000000000)]
                                      (loop []
                                        (when (and (not (Files/exists marker b/no-links)) (< (System/nanoTime) deadline))
                                          (Thread/sleep 5) (recur))))
                                    (is (Files/exists marker b/no-links) "independent job runs while completed inputs are validated")
                                    (is (not (Files/exists dependent b/no-links)) "dependent job waits for validation")))})]
        (is (= "passed" (get result "status")))
        (is @validated)
        (is (Files/exists dependent b/no-links))))))

(deftest distinct-input-manifests-resume-independent-logs-and-unrelated-change
  (temporary
    (fn [root]
      (let [discoveries (atom 0) opts {:discover (fn [& _] (swap! discoveries inc) (inventory root [a b]))}
            first (run-controller root [a b] opts)]
        (is (= "passed" (get first "status")) (pr-str first))
        (is (= 2 @discoveries)) (is (= 1 (get first "worker_jvm_starts")))
        (let [checks (.resolve root ".lake/completion-checkpoints/tooling/checks")
              records (with-open [files (Files/list checks)] (mapv j/read-file (iterator-seq (.iterator files))))
              requests (mapv #(j/read-file (.resolve root (str ".lake/completion-checkpoints/tooling/inputs/" (get % "request") ".json"))) records)]
          (is (= 2 (count (set (map #(get-in % ["bindings" "sources"]) requests))))))
        (doseq [row (get first "results")] (Files/deleteIfExists (b/path (get row "log"))))
        (put! root "scripts/unrelated.clj" "2\n")
        (let [second (run-controller root [a b]
                       (assoc opts :environment (assoc (environment root) "LEAN_NUM_THREADS" "99")))]
          (is (= "passed" (get second "status")) (pr-str second))
          (is (= 0 (get second "worker_jvm_starts")))
          (is (every? #(get % "reused") (get second "results")))
          (is (= 4 @discoveries)))))))

(deftest interrupted-discovery-has-durable-status
  (temporary
    (fn [root]
      (let [interrupted (run-controller root [] {:discover (fn [& _] (throw (InterruptedException. "discovery interrupted")))})]
        (is (= "interrupted" (get interrupted "status")))
        (is (= "interrupted" (get (j/read-file (.resolve root ".lake/report/summary.json")) "status")))))))

(deftest changed-completion-inputs-cannot-publish-a-checkpoint
  (temporary
    (fn [root]
      (let [result (run-controller root [a]
                     {:run-pool (fn [jobs directory options]
                                  (pool/run! jobs directory
                                    (assoc options :on-result (fn [row]
                                                               (put! root "scripts/helper_a.clj" "9\n")
                                                               ((:on-result options) row)))))})]
        (is (= "failed" (get result "status")))
        (is (= 0 (get-in result ["results" 0 "raw_exit_code"])))
        (is (not (Files/exists (.resolve root ".lake/completion-checkpoints/tooling/checks") b/no-links)))))))

(deftest controller-boundary-preserves-stdout-and-stderr
  (temporary
    (fn [root]
      (is (= 0 (driver/exit-code (driver/run! ["/bin/sh" "-c" "printf stdout; printf stderr >&2"]
                                             {:output (str root "/out") :error (str root "/err")}))))
      (is (= "stdout" (b/read-text (.resolve root "out"))))
      (is (= "stderr" (b/read-text (.resolve root "err")))))))

(deftest controller-boundary-retains-the-cause-and-exit-of-a-reported-failure
  (temporary
    (fn [root]
      (let [directory (.resolve root ".lake/report")
            summary (.resolve directory "summary.json")]
        (checkpoints/write! summary {"status" "failed" "phase" "input-binding" "error" "input changed"})
        (is (= 1 (tooling/supervise! ["/bin/sh" "-c" "exit 1"] directory (environment root))))
        (is (= {"status" "failed" "phase" "input-binding" "error" "input changed"
                "controller_error" "tooling controller exited unsuccessfully" "controller_raw_exit_code" 1}
               (j/read-file summary)))))))

(deftest kernel-boundary-failure-cannot-leave-a-passed-controller-report
  (temporary
    (fn [root]
      (let [directory (.resolve root ".lake/report")]
        (checkpoints/write! (.resolve directory "summary.json") {"status" "passed" "inventory" [a] "results" []})
        (is (thrown? Exception
                     (tooling/supervise! ["/bin/sh" "-c" "/usr/bin/setsid /bin/sh -c 'trap \"\" TERM; exec /bin/sleep 30' & exit 0"]
                                         directory (environment root) {:grace-ms 100})))
        (let [report (j/read-file (.resolve directory "summary.json"))]
          (is (= "failed" (get report "status")))
          (is (= 0 (get report "controller_raw_exit_code"))))))))

(deftest per-suite-per-case-and-reuse-only-assemble-complete-inventory
  (temporary
    (fn [root]
      (let [missing (run-controller root [a b] {:reuse-only true})
            _ (is (= "failed" (get missing "status")))
            _ (is (str/includes? (get missing "error" "") "missing tooling checkpoint"))
            suite-a (run-controller root [a b] {:suite "purelib.test.sample-a"})
            case-b (run-controller root [a b] {:suite b})
            _ (is (= "passed" (get suite-a "status")) (pr-str suite-a))
            _ (is (= "passed" (get case-b "status")) (pr-str case-b))
            _ (is (= [a] (get suite-a "inventory")))
            _ (is (= [b] (get case-b "inventory")))
            assembled (run-controller root [a b]
                        {:reuse-only true
                         :run-pool (fn [& _] (throw (ex-info "reuse-only must not execute workers" {})))})]
        (is (= "passed" (get assembled "status")) (pr-str assembled))
        (is (= #{a b} (set (map #(get % "name") (get assembled "results")))))
        (is (every? #(true? (get % "reused")) (get assembled "results")))))))

(when-not (some-> (resolve (quote purelib.testing/*in-process*)) deref)
  (let [result (if (= "--shard" (first *command-line-args*))
                 (let [[k n] (mapv parse-long (str/split (second *command-line-args*) #"/"))
                       all-vars (->> (vals (ns-interns 'tooling-test))
                                     (filter #(:test (meta %)))
                                     (sort-by #(str (symbol %)))
                                     vec)
                       selected (vec (keep-indexed (fn [idx v] (when (= (dec k) (mod idx n)) v)) all-vars))]
                   (binding [*report-counters* (ref *initial-report-counters*)]
                     (do-report {:type :begin-test-ns :ns (the-ns 'tooling-test)})
                     (test-vars selected)
                     (do-report {:type :end-test-ns :ns (the-ns 'tooling-test)})
                     (let [summary (assoc @*report-counters* :type :summary)]
                       (do-report summary)
                       summary)))
                 (run-tests 'tooling-test))]
    (shutdown-agents)
    (System/exit (if (zero? (+ (:fail result) (:error result))) 0 1))))
