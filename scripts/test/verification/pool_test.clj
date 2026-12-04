(ns pool-test
  (:require [clojure.test :refer [*initial-report-counters* *report-counters* deftest do-report is run-tests test-vars]]
            [clojure.string :as str] [purelib.kernel.inputs :as inputs]
            [purelib.artifacts.bytes :as b] [purelib.json :as j] [purelib.jvm :as jvm] [purelib.procfs :as procfs]
            [purelib.verification.pool :as pool] [purelib.verification.worker :as worker]
            [purelib.verification.policy :as policy] [purelib.verification.checkpoints :as checkpoints])
  (:import [java.nio.file Files Path] [java.io ByteArrayInputStream ByteArrayOutputStream]))

(def mib (* 1024 1024))
(defn temporary [f]
  (let [root (Files/createTempDirectory "verification-pool-" (make-array java.nio.file.attribute.FileAttribute 0))]
    (try (f root)
         (finally
           (with-open [paths (Files/walk root (make-array java.nio.file.FileVisitOption 0))]
             (doseq [path (reverse (sort (iterator-seq (.iterator paths))))] (Files/deleteIfExists path)))))))
(defn job [name command] {:name name :command ["/bin/sh" "-c" command] :cost (* 64 mib)})
(defn run-pool [root jobs options]
  (pool/run! jobs (.resolve ^Path root "run")
             (merge {:root root :workers 2 :memory (* 2048 mib) :grace-ms 200} options)))
(defn assert-reaped [report]
  (doseq [pid (set (keep #(get % "worker_pid") (get report "results")))] (is (nil? (procfs/stat pid)))))
(defn frame [text] (ByteArrayInputStream. (.getBytes ^String text "UTF-8")))
(defn operation-command [original]
  (let [command (original) index (inc (.indexOf ^java.util.List command "-cp"))]
    (-> (update command index str java.io.File/pathSeparator (System/getProperty "user.dir") "/scripts/test")
        (subvec 0 (- (count command) 2))
        (into ["-e" "(require 'verification.pool-operation 'purelib.verification.worker) (purelib.verification.worker/-main)"]))))

(deftest bounded-control-rejects-partial-duplicate-and-oversized-frames
  (is (nil? (worker/receive! (frame ""))))
  (doseq [text ["{}" "{\"op\":\"run\",\"op\":\"stop\"}\n" "[] nope\n"]]
    (is (thrown? Exception (worker/receive! (frame text)))))
  (with-redefs [worker/frame-limit 16]
    (is (thrown? Exception (worker/receive! (frame (str (apply str (repeat 17 "x")) "\n")))))
    (is (thrown? Exception (worker/send! (ByteArrayOutputStream.) {"too-large" "0123456789"})))))

(deftest serial-reuse-isolates-stdin-stdout-and-case-environments
  (temporary
    (fn [root]
      (let [env (into {} (System/getenv)) secret "worker-private-token-1198"
            jobs [(job "one" "test -z \"$(cat)\" && test -n \"$POOL_PRIVATE_TOKEN\" && printf '{\"event\":\"complete\",\"pid\":0}\\n'")
                  (job "two" "test -z \"$(cat)\" && test -z \"$POOL_PRIVATE_TOKEN\" && printf 'independent output\\n'")]
            report (run-pool root jobs {:workers 1 :environment-for #(cond-> env (= % "one") (assoc "POOL_PRIVATE_TOKEN" secret))})
            results (get report "results")]
        (is (= "passed" (get report "status")) (pr-str report))
        (is (= 1 (get report "worker_jvm_starts")))
        (is (= 1 (count (set (map #(get % "worker_pid") results)))))
        (is (= ["one" "two"] (mapv #(get % "name") results)))
        (is (= "{\"event\":\"complete\",\"pid\":0}\n" (b/read-text (get-in results [0 "log"]))))
        (is (= "independent output\n" (b/read-text (get-in results [1 "log"]))))
        (is (not (str/includes? (b/read-text (.resolve root "run/summary.json")) secret)))
        (assert-reaped report)))))

(deftest overlapping-workers-retain-controller-affinity-and-separate-parents
  (when (>= (count (policy/affinity)) 2)
    (temporary
      (fn [root]
        (let [command (jvm/command {:heap-mib 256} [(str (.resolve (inputs/repository) "scripts/test/verification/pool_test.clj")) "--affinity"])
              jobs (mapv #(assoc (job % "") :command command) ["a" "b"])
              env (into {} (System/getenv))
              expected-affinity (policy/affinity)
              report (run-pool root jobs {:environment-for #(assoc env "CASE_NAME" %)}) results (get report "results")]
          (is (= "passed" (get report "status")) (pr-str report))
          (is (= 2 (get report "peak_workers") (get report "worker_jvm_starts")))
          (is (= 2 (count (set (map #(get % "worker_pid") results)))))
          (doseq [result results :let [output (j/read-file (b/path (get result "log")))]]
            (is (= expected-affinity (get output "cpu")))
            (is (= (get result "worker_pid") (get output "parent"))))
          (is (pos? (get report "sampled_peak_combined_rss_bytes")))
          (assert-reaped report))))))

(deftest small-memory-budget-admits-one-heavy-case-and-counts-idle-jvm-overhead
  (temporary
    (fn [root]
      (let [jobs (mapv #(assoc (job % "printf done; sleep .12") :cost (* 12288 mib)) ["a" "b" "c"])
            report (run-pool root jobs {:memory (* 1024 mib)})]
        (is (= "passed" (get report "status")) (pr-str report))
        (is (= 1 (get report "worker_jvm_starts") (get report "peak_workers")))
        (is (= pool/worker-overhead (get report "worker_overhead_reservation_bytes")))
        (is (pos? (get report "sampled_peak_worker_jvm_rss_bytes")))
        (is (< (get report "sampled_peak_worker_jvm_rss_bytes") pool/worker-overhead))
        (assert-reaped report)))))

(deftest starting-workers-reserve-their-prospective-job-memory
  (temporary
    (fn [root]
      (let [jobs (mapv #(assoc (job % "printf done; sleep .12") :cost (* 3072 mib)) ["a" "b" "c"])
            report (run-pool root jobs {:workers 4 :memory (* 4096 mib)})]
        (is (= "passed" (get report "status")) (pr-str report))
        (is (= 1 (get report "worker_jvm_starts") (get report "peak_workers")))
        (is (= 3 (count (get report "results"))))
        (assert-reaped report)))))

(deftest a-completed-sibling-lends-memory-to-the-existing-pool
  (when (>= (count (policy/affinity)) 2)
    (temporary
      (fn [root]
        (let [parent (.resolve root "parent.json") initial (* 3072 mib)
              value {"status" "running" "inventory" ["tooling-tests" "lint"] "results" []
                     "memory_budget_bytes" (* 8192 mib) "worker_jvm_starts" 2 "cpu_budget" 4}
              _ (checkpoints/write! parent value)
              limit (pool/loan-resources parent "tooling-tests" {:memory initial :cores 1} (* 1024 mib))
              lender (future
                       (let [deadline (+ (System/nanoTime) 60000000000)]
                         (loop []
                           (when-not (Files/exists (.resolve root "a.started") b/no-links)
                             (when (> (System/nanoTime) deadline) (throw (ex-info "first borrower never started" {})))
                             (Thread/sleep 10) (recur))))
                       (checkpoints/write! parent
                         (assoc value "results" [{"name" "lint" "exit_code" 0 "raw_exit_code" 0 "timed_out" false
                                                  "interrupted" false "errors" [] "children_reaped" true}])))
              body (fn [own other]
                     (str "touch " own ".started; i=0; while test ! -f " other ".started && test \"$i\" -lt 1200; do "
                          "sleep .05; i=$((i+1)); done; test -f " other ".started"))
              jobs [(assoc (job "a" (body "a" "b")) :cost (* 2048 mib))
                    (assoc (job "b" (body "b" "a")) :cost (* 2048 mib))]
              report (run-pool root jobs {:memory initial :memory-limit #(:memory (limit))})]
          @lender
          (is (= "passed" (get report "status")) (pr-str report))
          (is (= initial (get report "initial_memory_budget_bytes")))
          (is (= (* 6144 mib) (get report "memory_budget_bytes")))
          (is (= 2 (get report "peak_workers")))
          (assert-reaped report))))))

(deftest memory-is-not-lent-before-successful-owned-cleanup
  (temporary
    (fn [root]
      (let [parent (.resolve root "parent.json") initial (* 3072 mib)
            value {"status" "running" "inventory" ["tooling-tests" "lint"]
                   "memory_budget_bytes" (* 8192 mib) "worker_jvm_starts" 2 "cpu_budget" 4}
            passed {"name" "lint" "exit_code" 0 "raw_exit_code" 0 "timed_out" false
                    "interrupted" false "errors" [] "children_reaped" true}
            limit (pool/loan-resources parent "tooling-tests" {:memory initial :cores 1} (* 1024 mib))]
        (is (= {:memory initial :cores 1} (limit)))
        (doseq [results [[] [(assoc passed "children_reaped" false)] [(assoc passed "raw_exit_code" -9)]]]
          (checkpoints/write! parent (assoc value "results" results))
          (is (= {:memory initial :cores 1} (limit))))
        (checkpoints/write! parent (assoc value "results" [passed]))
        (is (= {:memory (* 6144 mib) :cores 4} (limit)))
        (checkpoints/write! parent (assoc value "memory_budget_bytes" (* 4096 mib) "results" [passed]))
        (is (= {:memory (* 6144 mib) :cores 4} (limit)) "an admitted allowance must not shrink")))))

(deftest timeout-preserves-real-zero-wait-and-does-not-start-pending-cases
  (temporary
    (fn [root]
      (let [report (run-pool root [(assoc (job "timeout" "trap 'exit 0' TERM; echo $$ > leader.pid; while :; do sleep .01; done") :timeout-ms 900)
                                   (job "pending" "touch UNEXPECTED")] {:workers 1})
            result (first (get report "results"))]
        (is (= "failed" (get report "status")) (pr-str report))
        (is (= 124 (get result "exit_code"))) (is (= 0 (get result "raw_exit_code")))
        (is (true? (get result "timed_out")))
        (is (= ["timeout"] (mapv #(get % "name") (get report "results"))))
        (is (not (Files/exists (.resolve root "UNEXPECTED") b/no-links)))
        (is (nil? (procfs/stat (Long/parseLong (str/trim (b/read-text (.resolve root "leader.pid")))))))
        (assert-reaped report)))))

(deftest early-parent-exit-rejects-and-reaps-resistant-detached-descendants
  (temporary
    (fn [root]
      (let [report (run-pool root [(job "detached" "/usr/bin/setsid /bin/sh -c 'trap \"\" TERM; echo $$ > detached.pid; exec /bin/sleep 30' & exit 0")] {})
            result (first (get report "results")) pid (Long/parseLong (str/trim (b/read-text (.resolve root "detached.pid"))))]
        (is (= "failed" (get report "status")) (pr-str report))
        (is (= 1 (get result "exit_code"))) (is (= 0 (get result "raw_exit_code")))
        (is (some #(str/includes? % "still owns live descendants") (get result "errors")))
        (is (nil? (procfs/stat pid))) (assert-reaped report)))))

(deftest fail-fast-cancels-other-worker-and-every-adopted-child
  (when (>= (count (policy/affinity)) 2)
    (temporary
      (fn [root]
        (let [fail "while [ ! -s other.pid ] || [ ! -s orphan.pid ]; do sleep .01; done; exit 7"
              other "trap '' TERM; echo $$ > other.pid; /usr/bin/setsid /bin/sh -c 'trap \"\" TERM; echo $$ > orphan.pid; exec /bin/sleep 30' & wait"
              report (run-pool root [(job "fail" fail) (job "other" other) (job "pending" "touch UNEXPECTED")] {})
              results (into {} (map (juxt #(get % "name") identity) (get report "results")))]
          (is (= "failed" (get report "status")) (pr-str report))
          (is (= 7 (get-in results ["fail" "exit_code"])))
          (is (true? (get-in results ["other" "interrupted"])))
          (is (= -9 (get-in results ["other" "raw_exit_code"])))
          (doseq [file ["other.pid" "orphan.pid"]]
            (is (nil? (procfs/stat (Long/parseLong (str/trim (b/read-text (.resolve root file))))))))
          (is (not (Files/exists (.resolve root "UNEXPECTED") b/no-links)))
          (assert-reaped report))))))

(deftest broken-control-frames-and-worker-crashes-cannot-report-success
  (temporary
    (fn [root]
      (doseq [action ["printf '{broken\\n'"
                      "printf '{\"event\":\"started\",\"id\":\"wrong\",\"pid\":%s}\\n' $$"
                      "exit 7"]]
        (let [body (str "printf '%s' $$ > worker.pid; printf '{\"event\":\"ready\",\"protocol\":1,\"pid\":%s}\\n' $$; "
                        "IFS= read -r request; " action)
              report (with-redefs [pool/command (fn [] ["/usr/bin/setsid" "--" "/bin/sh" "-c" body])]
                       (run-pool root [(job "unstarted" "touch UNEXPECTED")] {}))
              pid (Long/parseLong (b/read-text (.resolve root "worker.pid")))]
          (is (= "failed" (get report "status")) (pr-str report))
          (is (nil? (procfs/stat pid)))
          (is (not (Files/exists (.resolve root "UNEXPECTED") b/no-links)))
          (is (not-any? #(= 0 (get % "exit_code")) (get report "results"))))))))

(deftest checkpoints-validate-success-before-save-and-full-inventory-once
  (temporary
    (fn [root]
      (let [jobs [(job "a" "printf alpha") (job "b" "printf beta")]
            store (checkpoints/store (.resolve root "checkpoints"))
            requests (into {} (map (fn [job] [(:name job) {"root" (str root) "name" (:name job) "command" (:command job)}]) jobs))
            validated (atom []) options {:workers 1 :store store :requests requests :validate #(swap! validated conj %)}
            first-run (run-pool root jobs options)]
        (is (= "passed" (get first-run "status")) (pr-str first-run))
        (is (= ["a" "b"] (vec (mapcat identity (butlast @validated)))))
        (is (= ["a" "b"] (last @validated)))
        (reset! validated [])
        (doseq [result (get first-run "results")] (Files/delete (b/path (get result "log"))))
        (let [second-run (run-pool root jobs options)]
          (is (= "passed" (get second-run "status")) (pr-str second-run))
          (is (= 0 (get second-run "worker_jvm_starts")))
          (is (= [["a" "b"]] @validated))
          (is (every? #(get % "reused") (get second-run "results")))
          (is (= ["alpha" "beta"] (mapv #(b/read-text (get % "log")) (get second-run "results")))))
        (let [bad (run-pool root jobs (assoc options :validate (fn [_] (throw (ex-info "changed inputs" {})))))]
          (is (= "failed" (get bad "status"))))))))

(deftest input-validation-failure-retains-raw-exit-without-saving-a-pass
  (temporary
    (fn [root]
      (let [jobs [(job "a" "printf alpha")]
            store (checkpoints/store (.resolve root "checkpoints")) request {"root" (str root) "name" "a" "command" (:command (first jobs))}
            report (run-pool root jobs {:store store :requests {"a" request} :validate (fn [_] (throw (ex-info "changed inputs" {})))})]
        (is (= "failed" (get report "status")))
        (is (= 0 (get-in report ["results" 0 "raw_exit_code"])))
        (is (nil? (checkpoints/lookup! store request))) (assert-reaped report)))))

(deftest independent-dispatch-precedes-validation-and-dependent-dispatch-follows-it
  (temporary
    (fn [root]
      (let [jobs [(job "a" "true") (job "b" "touch b.started; sleep 1; touch b.finished")
                  (assoc (job "dependent" "test -f validated; touch dependent.started") :depends ["a"])]
            requests (into {} (map #(vector (:name %) {"root" (str root) "name" (:name %) "command" (:command %)}) jobs))
            rounds (atom [])
            report (run-pool root jobs
                     {:workers 1 :store (checkpoints/store (.resolve root "checkpoints")) :requests requests
                      :validate (fn [names]
                                  (swap! rounds conj names)
                                  (when (= ["a"] names)
                                    (let [deadline (+ (System/nanoTime) 2000000000)]
                                      (loop []
                                        (when (and (not (Files/exists (.resolve root "b.started") b/no-links))
                                                   (< (System/nanoTime) deadline))
                                          (Thread/sleep 5) (recur))))
                                    (is (Files/exists (.resolve root "b.started") b/no-links))
                                    (is (not (Files/exists (.resolve root "b.finished") b/no-links)))
                                    (is (not (Files/exists (.resolve root "dependent.started") b/no-links)))
                                    (spit (str (.resolve root "validated")) "yes")))})]
        (is (= "passed" (get report "status")) (pr-str report))
        (is (= ["a"] (first @rounds)))
        (assert-reaped report)))))

(deftest contemporaneous-completions-share-validation-and-recover-independent-saves
  (doseq [mode [:pass :changed-input :interrupt-before-save :interrupt-between-saves]]
    (temporary
      (fn [root]
        (let [jobs (mapv #(assoc (job % "printf checked") :directory root) ["a" "b"])
              requests (into {} (map #(vector (:name %) {"root" (str root) "name" (:name %) "command" (:command %)}) jobs))
              store (checkpoints/store (.resolve root "checkpoints")) queue (java.util.concurrent.ArrayBlockingQueue. 8)
              owners (into (sorted-map)
                       (map-indexed (fn [index job]
                                      (let [name (:name job) pid (+ 100 index) id (str index)
                                            log (.resolve root (str name ".log"))
                                            result {"name" name "command" (:command job) "log" (str log) "seconds" 0.1
                                                    "exit_code" 0 "raw_exit_code" 0 "timed_out" false "interrupted" false "errors" []}]
                                        (spit (str log) name)
                                        (.put queue [index {"event" "complete" "pid" pid "id" id "result" result}])
                                        [index {:pid pid :id id :status :busy :started true :job job :stage-name name}])) jobs))
              state (atom {:workers owners :validation [] :validated #{} :report {"results" []}}) rounds (atom []) saved (atom []) save! checkpoints/save!
              validate (fn [names]
                         (swap! rounds conj names)
                         (is (= ["a" "b"] names))
                         (is (= [0 0] (mapv #(get % "raw_exit_code") (get-in @state [:report "results"]))))
                         (case mode
                           :changed-input (throw (ex-info "changed input" {}))
                           :interrupt-before-save (.interrupt (Thread/currentThread))
                           nil))
              outcome (with-redefs [checkpoints/save!
                                    (fn [store request result]
                                      (save! store request result)
                                      (swap! saved conj (get request "name"))
                                      (when (= mode :interrupt-between-saves) (throw (InterruptedException. "after first durable save"))))]
                        (try (let [failed (#'pool/messages! state (.resolve root "summary.json") queue)]
                               (#'pool/validate-completed! state store requests validate)
                               failed)
                             (catch Exception error error)
                             (finally (Thread/interrupted))))
              expected (case mode :pass ["a" "b"] :interrupt-between-saves ["a"] [])]
          (is (= [["a" "b"]] @rounds))
          (is (= 2 (count (get-in @state [:report "results"]))))
          (is (= expected @saved))
          (is (= expected (filterv #(checkpoints/lookup! store (get requests %)) ["a" "b"])))
          (if (= mode :pass) (is (false? outcome)) (is (instance? Exception outcome))))))))

(deftest invalid-budgets-and-watchdogs-fail-before-starting-a-worker
  (temporary
    (fn [root]
      (doseq [jobs [[(assoc (job "a" "exit 0") :timeout-ms 300001)]
                    [(assoc (job "a" "exit 0") :timeout-ms 600001 :configured-regression true)]
                    [(job "duplicate" "exit 0") (job "duplicate" "exit 0")]]]
        (is (thrown? Exception (run-pool root jobs {}))))
      (is (thrown? Exception (run-pool root [(job "a" "exit 0")] {:memory pool/worker-overhead})))
      (let [report (run-pool root [(assoc (job "explicit" "exit 0") :timeout-ms 600000 :configured-regression true)] {})]
        (is (= "passed" (get report "status"))) (is (= 600.0 (get-in report ["results" 0 "wall_timeout_seconds"])))))))

(deftest dependency-dispatch-prepares-after-completion-and-reuses-one-worker
  (temporary
    (fn [root]
      (let [dependencies {"a" [] "b" ["a"] "c" ["b"] "d" ["c"]}
            prepared (atom [])
            jobs (mapv #(assoc (dissoc (job % "") :command) :depends (dependencies %)) ["d" "c" "b" "a"])
            report (run-pool root jobs
                     {:workers 4
                      :prepare-job
                      (fn [task _]
                        (doseq [dependency (:depends task)]
                          (is (= dependency (b/read-text (.resolve root dependency)))))
                        (swap! prepared conj (:name task))
                        (assoc task :directory (.resolve root (str "logs/" (:name task))) :cwd root :stage-name "compile"
                                    :command ["/bin/sh" "-c" (str "printf " (:name task) " | tee " (:name task))]))})]
        (is (= "passed" (get report "status")) (pr-str report))
        (is (= ["a" "b" "c" "d"] @prepared))
        (is (= 1 (get report "worker_jvm_starts")))
        (doseq [result (get report "results")]
          (is (= (str (.resolve root (str "logs/" (get result "name") "/compile.log"))) (get result "log")))
          (is (= (get result "name") (b/read-text (get result "log")))))
        (assert-reaped report)))))

(deftest function-operations-retain-state-in-one-worker-with-private-arguments
  (temporary
    (fn [root]
      (let [report (with-redefs [pool/command (partial operation-command pool/command)]
                     (run-pool root
                       (mapv #(assoc (job (str %) "printf operation")
                                     :function "verification.pool-operation/execute!" :arguments {"value" (str "λ-" %)}) [1 2 3])
                       {:workers 1}))]
        (is (= "passed" (get report "status")) (pr-str report))
        (is (= 1 (get report "worker_jvm_starts")))
        (is (= [1 2 3] (mapv #(get % "operation_call") (get report "results"))))
        (is (= ["λ-1" "λ-2" "λ-3"] (mapv #(get % "argument") (get report "results"))))
        (assert-reaped report)))))

(deftest cold-operation-loading-does-not-consume-the-child-watchdog
  (temporary
    (fn [root]
      (let [report (with-redefs [pool/command (partial operation-command pool/command)]
                     (run-pool root [(assoc (job "cold" "printf loaded") :timeout-ms 900
                                           :function "verification.pool-operation/execute!" :arguments {"value" "cold"})]
                       {:workers 1 :environment (assoc (into {} (System/getenv)) "POOL_TEST_SLOW_OPERATION_LOAD" "1")}))]
        (is (= "passed" (get report "status")) (pr-str report))
        (is (= 0 (get-in report ["results" 0 "raw_exit_code"])))
        (is (= 0.9 (get-in report ["results" 0 "wall_timeout_seconds"])))
        (is (= "cold" (get-in report ["results" 0 "argument"])))
        (is (= "loaded" (b/read-text (get-in report ["results" 0 "log"]))))
        (assert-reaped report)))))

(deftest failed-and-unresolved-dependencies-never-start-descendants
  (temporary
    (fn [root]
      (let [report (run-pool root [(assoc (job "child" "touch UNEXPECTED") :depends ["parent"])
                                   (job "parent" "exit 7")] {})]
        (is (= "failed" (get report "status")))
        (is (= ["parent"] (mapv #(get % "name") (get report "results"))))
        (is (not (Files/exists (.resolve root "UNEXPECTED") b/no-links)))
        (assert-reaped report))
      (let [report (run-pool root [(assoc (job "a" "touch UNEXPECTED") :depends ["b"])
                                   (assoc (job "b" "touch UNEXPECTED") :depends ["a"])] {})]
        (is (= "failed" (get report "status")))
        (is (= 0 (get report "worker_jvm_starts"))))
      (is (thrown? Exception (run-pool root [(assoc (job "a" "exit 0") :depends ["missing"])] {})))
      (is (thrown? Exception (run-pool root [(assoc (job "a" "exit 0") :depends ["a"])] {}))))))

(deftest ordinary-test-failures-retain-independent-results-but-watchdogs-stop-admission
  (temporary
    (fn [root]
      (let [jobs [(assoc (job "failed-assertion" "exit 7") :cost (* 65 mib)) (job "independent" "printf retained")]
            report (run-pool root jobs {:workers 1 :collect-failures true})]
        (is (= "failed" (get report "status")))
        (is (= #{"failed-assertion" "independent"} (set (map #(get % "name") (get report "results")))))
        (is (= [7 0] (mapv #(get % "raw_exit_code") (get report "results"))))
        (assert-reaped report))
      (let [jobs [(assoc (job "watchdog" "trap 'exit 0' TERM; while :; do sleep .01; done") :cost (* 65 mib) :timeout-ms 50)
                  (job "unstarted" "touch UNEXPECTED")]
            report (run-pool root jobs {:workers 1 :collect-failures true})]
        (is (= "failed" (get report "status")))
        (is (= ["watchdog"] (mapv #(get % "name") (get report "results"))))
        (is (not (Files/exists (.resolve root "UNEXPECTED") b/no-links)))
        (assert-reaped report)))))

(cond
  (= "--affinity" (first *command-line-args*))
  (let [marker (b/path (str (System/getenv "CASE_NAME") ".started"))
        ;; A peer pinned to a busy CPU still has the pool's full startup allowance.
        deadline (+ (System/nanoTime) 60000000000)]
    (spit (str marker) "")
    (loop []
      (when-not (every? #(Files/exists (b/path %) b/no-links) ["a.started" "b.started"])
        (b/require! (< (System/nanoTime) deadline) "workers did not overlap")
        (Thread/sleep 10) (recur)))
    (println (j/encoded {"cpu" (policy/affinity) "parent" (.pid (.get (.parent (java.lang.ProcessHandle/current))))})))
  (= "--shutdown" (first *command-line-args*))
  (let [root (b/path (second *command-line-args*))]
    (run-pool root [(job "shutdown" "trap 'exit 0' TERM; echo $$ > leader.pid; /usr/bin/setsid /bin/sh -c 'trap \"\" TERM; echo $$ > orphan.pid; exec /bin/sleep 30' & wait")] {:workers 1}))
  :else (when-not (some-> (resolve (quote purelib.testing/*in-process*)) deref)
          (let [result (if (= "--shard" (first *command-line-args*))
                         (let [[k n] (mapv parse-long (str/split (second *command-line-args*) #"/"))
                               all-vars (->> (vals (ns-interns 'pool-test))
                                             (filter #(:test (meta %)))
                                             (sort-by #(str (symbol %)))
                                             vec)
                               selected (vec (keep-indexed (fn [idx v] (when (= (dec k) (mod idx n)) v)) all-vars))]
                           (binding [*report-counters* (ref *initial-report-counters*)]
                             (do-report {:type :begin-test-ns :ns (the-ns 'pool-test)})
                             (test-vars selected)
                             (do-report {:type :end-test-ns :ns (the-ns 'pool-test)})
                             (let [summary (assoc @*report-counters* :type :summary)]
                               (do-report summary)
                               summary)))
                         (run-tests 'pool-test))]
            (shutdown-agents)
            (System/exit (if (zero? (+ (:fail result) (:error result))) 0 1)))))
