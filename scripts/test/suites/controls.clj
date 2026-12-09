(ns purelib.test.controls
  "Existing Clojure contracts with their isolated process and watchdog boundaries."
  (:require [clojure.test :as ct :refer [deftest is]] [clojure.string :as str]
            [purelib.testing :as t] [purelib.jvm :as jvm] [purelib.json :as j]
            [purelib.artifacts.bytes :as b] [purelib.resources :as resources]
            [purelib.verification.test-runner :as runner])
  (:import [java.io StringWriter]
           [java.util.concurrent Callable ExecutorService ExecutionException]))

(defn- run-var! [v]
  (let [out (StringWriter.)]
    (binding [*out* out
              ct/*test-out* out
              ct/*report-counters* (ref ct/*initial-report-counters*)]
      (ct/test-vars [v])
      (let [counts @ct/*report-counters*]
        {:fail (:fail counts 0) :error (:error counts 0) :out (str out)}))))

(defn- run-ns-parallel! [file ns-sym threads serial-names]
  (let [path (str (.resolve (t/root) ^String file))]
    (binding [t/*in-process* true]
      (when-not (find-ns ns-sym)
        (load-file path)))
    (let [all-vars (->> (vals (ns-interns ns-sym))
                        (filter #(:test (meta %)))
                        (sort-by #(str (symbol %)))
                        vec)
          serial-vars (filterv #(contains? serial-names (name (symbol %))) all-vars)
          parallel-vars (filterv #(not (contains? serial-names (name (symbol %)))) all-vars)
          workers (max 1 (min threads (resources/cpus) (count parallel-vars)))
          par-results (jvm/with-worker-pool! workers 15
                        (fn [^ExecutorService pool]
                          (let [futures (mapv (fn [v] (.submit pool ^Callable (bound-fn [] (run-var! v)))) parallel-vars)]
                            (mapv (fn [^java.util.concurrent.Future fut]
                                    (try (.get fut)
                                         (catch ExecutionException e (throw (or (.getCause e) e)))))
                                  futures))))
          ser-results (mapv run-var! serial-vars)
          results (into par-results ser-results)
          bad (reduce + 0 (map #(+ (:fail %) (:error %)) results))]
      {:raw-exit-code (if (zero? bad) 0 1)
       :out (str/join "\n" (remove str/blank? (map :out results)))})))

(deftest compiled-graph-contracts
  (is (zero? (:raw-exit-code (runner/run-script! "scripts/test/profiling/compiled_graph_clojure_test.clj" 'compiled-graph-clojure-test)))))

(deftest source-catalog-currentness
  (is (zero? (:raw-exit-code (runner/run-script! "scripts/test/verification/source_catalog_test.clj" 'source-catalog-test)))))

(deftest checkpoint-currentness-and-recovery
  (is (zero? (:raw-exit-code (runner/run-script! "scripts/test/verification/checkpoints_test.clj" 'checkpoints-test)))))

(deftest native-child-ownership-and-raw-waits
  (is (zero? (:raw-exit-code (t/script! "scripts/test/verification/children_test.clj")))))

(deftest module-watchdogs-and-reaping
  (is (zero? (:raw-exit-code (t/script! "scripts/test/verification/module_test.clj")))))

(deftest stage-errors-and-watchdogs
  (is (zero? (:raw-exit-code (t/script! "scripts/test/verification/stage_test.clj")))))

(deftest fifo-jobserver-coordination-and-token-conservation
  (is (zero? (:raw-exit-code (runner/run-script! "scripts/test/verification/jobserver_test.clj" 'jobserver-test)))))

(deftest mathematical-cache-compatibility
  (is (zero? (:raw-exit-code (runner/run-script! "scripts/test/verification/compatibility_test.clj" 'purelib.verification-compatibility-test)))))

(deftest sdk-preparation-and-identities
  (is (zero? (:raw-exit-code (runner/run-script! "scripts/test/toolchain/preparation_test.clj" 'preparation-test)))))

(deftest profiling-cost-identities
  (is (zero? (:raw-exit-code (runner/run-script! "scripts/test/profiling/costs_test.clj" 'profiling-costs-test)))))

(deftest dependency-chain-audits
  (is (zero? (:raw-exit-code (runner/run-script! "scripts/test/profiling/chains_test.clj" 'profiling-chains-test)))))

(deftest ^{:modular true :memory-gib 4} direct-modular-checkers-retain-private-owners-and-recover-checkpoints
  (let [selected (System/getenv "LEAN_SYSROOT")
        _ (b/require! (seq selected) "modular test requires the checked LEAN_SYSROOT")
        sysroot (b/path selected)]
    (is (zero? (:raw-exit-code
      (t/exec! ["scripts/test/verification/modular-check.sh"
                (.resolve sysroot "bin/lean") (.resolve sysroot "bin/purelib-supervise")]
               {:timeout-ms 300000}))))))

(deftest trace-names-modes-and-shared-runtime
  (is (zero? (:raw-exit-code (runner/run-script! "scripts/test/axioms/trace_test.clj" 'trace-controller-test)))))

(deftest paper-sources-outputs-and-owned-failures
  (is (zero? (:raw-exit-code (runner/run-script! "scripts/test/maintenance/papers_test.clj" 'papers-controller-test)))))

(deftest invocation-bindings-and-packet-publication
  (t/with-temp [directory "kernel-inputs-"]
    (is (zero? (:raw-exit-code
                (t/suite! directory "scripts/test/lean_module_data/kernel_inputs_test.clj"
                          "purelib.kernel-inputs-test/run-suite" {"directory" (str directory)} {}))))))

(deftest core-bootstrap-checkpoint-contracts
  (is (zero? (:raw-exit-code (runner/run-script! "scripts/test/toolchain/core_bootstrap_test.clj" 'core-bootstrap-test)))))

(deftest build-profiling-contracts
  (is (zero? (:raw-exit-code (runner/run-script! "scripts/test/profiling/build_test.clj" 'build-profile-test)))))

;; These fixtures own nested pools and need to dispatch even while Lake's
;; outer tooling case is holding the last shared jobserver slot.
(deftest ^{:isolated true} worker-pool-protocol-resources-and-failure-collection
  (let [result (run-ns-parallel! "scripts/test/verification/pool_test.clj" 'pool-test 6
                 #{"bounded-control-rejects-partial-duplicate-and-oversized-frames"
                   "broken-control-frames-and-worker-crashes-cannot-report-success"
                   "contemporaneous-completions-share-validation-and-recover-independent-saves"
                   "function-operations-retain-state-in-one-worker-with-private-arguments"
                   "cold-operation-loading-does-not-consume-the-child-watchdog"})]
    (is (zero? (:raw-exit-code result)) (:out result))))

(deftest ^{:isolated true} clojure-tooling-discovery-checkpoints-and-scheduling
  (let [result (run-ns-parallel! "scripts/test/verification/tooling_test.clj" 'tooling-test 4
                 #{"controller-boundary-preserves-stdout-and-stderr"
                   "controller-boundary-retains-the-cause-and-exit-of-a-reported-failure"
                   "kernel-boundary-failure-cannot-leave-a-passed-controller-report"})]
    (is (zero? (:raw-exit-code result)) (:out result))))

(deftest hot-namespaces-have-no-reflection-warnings
  (is (zero? (:raw-exit-code (t/script! "scripts/test/verification/reflection_test.clj")))))

(deftest ^{:memory-gib 4} native-module-service-retains-descriptors-exits-and-cancellation
  (t/with-temp [root "module-service-"]
    (let [client (.resolve root "module-client") request (.resolve root "request.json")
          source (str (.resolve (t/root) "scripts/verification/module_client.c"))]
      (t/exec! ["cc" "-std=c11" "-O2" "-Wall" "-Wextra" "-Werror" source "-o" client] {:timeout-ms 120000})
      (j/write-file! request {"directory" (str root) "client" (str client) "repo" (str (t/root))} false)
      (let [child (jvm/command {:heap-mib 512 :cores 2} [(str (.resolve (t/root) "scripts/test/verification/module_service_test.clj")) (str request)])
            result (t/exec! (jvm/command {:heap-mib 256 :cores 2} (into ["-m" "purelib.verification.driver"] child)))]
        (is (re-find #"Ran [1-9][0-9]* tests" (:out result)))
        (is (re-find #"0 failures, 0 errors[.]" (:out result)))))))
