(ns purelib.verification.tooling
  "Complete tooling discovery, case checkpoints and supervised execution."
  (:require [clojure.string :as str] [purelib.artifacts.bytes :as b] [purelib.json :as j]
            [purelib.cli :as cli] [purelib.kernel.inputs :as kernel]
            [purelib.kernel.broker :as broker] [purelib.resources :as resources]
            [purelib.verification.inputs :as inputs] [purelib.verification.dependencies :as dependencies]
            [purelib.verification.checkpoints :as checkpoints] [purelib.verification.report :as report]
            [purelib.verification.policy :as policy] [purelib.verification.pool :as pool]
            [purelib.verification.driver :as driver]
            [purelib.process :as process] [purelib.jvm :as jvm] [purelib.verification.test-runner :as runner])
  (:import [java.nio.file Files Path] [java.time Instant]))

(set! *warn-on-reflection* true)

(defn reservation [test] (* resources/gib (:memory-gib test)))
(defn worker-environment
  ([environment] (worker-environment environment nil))
  ([environment _test]
   (inputs/execution-environment environment true)))
(defn discover! [root] (runner/discover root))
(defn command [root name heap]
  (let [[java & arguments] (jvm/command {:heap-mib heap :cores (int (min 2 (resources/cpus)))} ["-m" "purelib.verification.test-runner" "--case" name])]
    (into [java (str "-Dpurelib.test.root=" root)] arguments)))
(defn- publish! [directory state f]
  (report/publish! (.resolve ^Path directory "summary.json") state f))
(defn- add-result [value result]
  (-> value
      (update "results" #(conj (filterv (fn [old] (not= (get old "name") (get result "name"))) %) result))
      (update "pending_cases" #(filterv (fn [name] (not= name (get result "name"))) %))))
(defn- suite-inventory [inventory suite]
  (if-not suite
    inventory
    (let [selected (into (array-map)
                         (filter (fn [[name meta]]
                                   (or (= suite name) (= suite (:namespace meta)))))
                         inventory)]
      (b/require! (seq selected) (str "unknown tooling suite or case: " suite))
      selected)))
(defn- default-memory-budget []
  (if-let [available (resources/available-memory)]
    (quot (* 3 available) 4)
    (* 24 resources/gib)))
(defn- emit-progress!
  ([lock id ok reused message] (emit-progress! lock id ok reused message nil))
  ([lock id ok reused message elapsed-ms]
   (locking lock
     (println (str "@@PROGRESS "
                   (j/encoded (cond-> {"id" id "ok" (boolean ok) "reused" (boolean reused)}
                                message (assoc "message" message)
                                (and elapsed-ms (pos? (long elapsed-ms))) (assoc "elapsedMs" (long elapsed-ms))))))
     (flush))))
(def ^:private compiled-audit-suites
  #{"purelib.test.compiled-audit" "purelib.test.execution-coverage"
    "purelib.test.implemented-by" "purelib.test.ir-calls" "purelib.test.natural-measure"
    "purelib.test.recursive-children" "purelib.test.structural-fields"
    "purelib.test.epoch" "purelib.test.native"})

(def ^:private heavy-load-suites
  (conj compiled-audit-suites "purelib.test.axioms"))

(defn- max-namespace-workers [job in-process?]
  (when (and in-process? (not (:modular job)))
    (let [ns-name (:namespace job)]
      (cond
        (and (not (:kernel job)) (contains? heavy-load-suites ns-name)) 1
        (= ns-name "purelib.test.implemented-by") 1
        (contains? compiled-audit-suites ns-name) 2
        :else nil))))

(defn- preselect-compiler! [root environment directory pending inventory]
  (when (some #(compiled-audit-suites (:namespace (get inventory %))) pending)
    (try
      ((requiring-resolve 'purelib.testing.compiled-audit/preselect-compiler!)
       root (worker-environment environment) (.resolve ^Path directory "compiler-selection.json"))
      (catch Throwable _ nil))))

(defn execute!
  "Bind each source owner once, run pending tooling cases and validate the final union."
  [root directory environment {:keys [resume discover run-pool input-options
                                      suite reuse-only quiet progress workers memory]
                                :or {discover discover! run-pool pool/run! workers 1}}]
  (let [root (b/path root) directory (b/path directory)
        resume (or resume reuse-only)
        store (when resume (checkpoints/store (.resolve root ".lake/completion-checkpoints/tooling")))
        context (inputs/context root (worker-environment environment) store)
        deps (dependencies/state context)
        state (atom {"status" "preparing" "phase" "discovery" "inventory" [] "results" [] "worker_jvm_starts" 0
                     "peak_workers" 0 "sampled_peak_combined_rss_bytes" 0})
        path (.resolve directory "summary.json")
        progress-lock (Object.)
        started-at (System/nanoTime)]
    (Files/createDirectories directory (make-array java.nio.file.attribute.FileAttribute 0))
    (publish! directory state identity)
    (report/with-shutdown! path state
      (fn []
        (try
          (let [inventory (suite-inventory (discover root) suite) names (vec (keys inventory))
                workers (long workers)
                memory (long (or memory (default-memory-budget)))
                _ (b/require! (and (seq names) (= (count names) (count (set names)))) "tooling requires a complete unique inventory")
                _ (b/require! (and (pos? workers) (> memory pool/worker-overhead)) "tooling requires positive workers and memory above the JVM reservation")
                jobs (mapv (fn [name] (merge (get inventory name) {:name name :command (command root name (:heap-mib (get inventory name))) :cost (reservation (get inventory name))
                                      :timeout-ms 300000 :configured-regression false})) names)
                by-name (into {} (map (juxt :name identity) jobs)) affinity (policy/affinity)
                initial-source (atom nil)
                request (fn [name]
                          (let [job (get by-name name) snapshot (inputs/sources! context) sources (dependencies/sources! deps snapshot name)]
                            (compare-and-set! initial-source nil snapshot)
                            (assoc (inputs/request! context name (:command job)
                              (merge {:sources sources :source-key (:namespace job)
                                      :modular (:modular job) :affinity affinity
                                      :limits {:timeout_ns (long (Math/ceil (* 1000000.0 (double (:timeout-ms job)))))
                                               :grace_ms 15000 :configured_regression false}} input-options))
                                   "environment" (j/digest (apply dissoc (worker-environment environment (get inventory name)) inputs/volatile-environment)))))
                bind (fn [] (locking context (inputs/with-batch! context (fn [_] (into {} (map #(vector % (request %)) names))))))
                _ (publish! directory state #(assoc % "inventory" names "workers" workers "memory_budget_bytes" memory
                                                    "phase" "input-binding" "default_case_timeout_seconds" 300))
                requests (when store (bind))
                source (or @initial-source (inputs/snapshot! context))
                cached (if store
                         (binding [checkpoints/*quiet* (boolean quiet)]
                           (into {} (keep (fn [name] (when-let [value (checkpoints/lookup! store (get requests name))] [name value])) names)))
                         {})
                pending (filterv #(not (contains? cached %)) names)
                _ (publish! directory state #(assoc % "results" (mapv cached (filter cached names)) "pending_cases" pending "phase" "test-execution"))
                _ (when progress
                    (doseq [name (filter cached names)]
                      (emit-progress! progress-lock name true true nil)))]
            (when reuse-only
              (b/require! (empty? pending)
                          (str "missing tooling checkpoint(s): " (str/join ", " (take 5 pending))
                               (when (> (count pending) 5) (str " (+" (- (count pending) 5) " more)")))))
            (let [validate (when store (fn [selected]
                                         (locking context (inputs/with-batch! context
                                           (fn [_] (doseq [name selected]
                                                     (b/require! (= (get requests name) (request name)) (str "tooling inputs changed during checks: " name))))))))
                  observe (fn [result]
                            (swap! state add-result result)
                            (when (or (not (zero? (get result "exit_code")))
                                      (zero? (mod (count (get @state "results")) 16)))
                              (publish! directory state identity))
                            (let [failed? (not (zero? (get result "exit_code")))]
                              (when progress
                                (emit-progress! progress-lock (get result "name") (not failed?)
                                                (boolean (get result "reused"))
                                                (when failed?
                                                  (str "failed (exit " (get result "exit_code")
                                                       (when-let [log (get result "log")] (str ", log: " log)) ")"))
                                                (when-let [secs (get result "seconds")]
                                                  (long (Math/round (* 1000.0 (double secs)))))))
                              (when (or failed? (not quiet))
                                (locking progress-lock
                                  (println (str "[" (count (get @state "results")) "/" (count names) "] "
                                                (get result "name") ": " (if failed? "FAIL" "PASS")
                                                (when (and quiet failed? (get result "log"))
                                                  (str " (" (get result "log") ")"))))
                                  (flush)))))
                  all-ok (if (empty? pending)
                           true
                           (let [in-process? (and (= run-pool pool/run!)
                                                  (try (= (.toRealPath root b/no-links) (.toRealPath (kernel/repository) b/no-links))
                                                       (catch Exception _ false)))
                                 compiler-selection (when in-process?
                                                      (preselect-compiler! root environment directory pending inventory))
                                 scope (mapv (fn [name]
                                               (let [job (get by-name name)
                                                     hint (if store (checkpoints/latest-seconds store (get requests name)) 0.0)
                                                     ns-cap (max-namespace-workers job in-process?)]
                                                 (cond-> (assoc job :expected-seconds hint)
                                                   ns-cap (assoc :max-namespace-workers ns-cap)
                                                   in-process?
                                                   (assoc :function "purelib.verification.test-runner/execute-worker!"
                                                          :arguments (cond-> {"root" (str root) "case" name "file" (:file job)
                                                                              "namespace" (:namespace job) "var" (:var job)
                                                                              "isolated" (boolean (:isolated job))}
                                                                       compiler-selection (assoc "compiler_selection" compiler-selection))))))
                                             pending)
                                 started (System/nanoTime)
                                 result (run-pool scope (.resolve directory "cases")
                                          (cond-> {:root root :workers workers :memory memory :environment environment
                                                   :environment-for #(worker-environment environment (get inventory %))
                                                   :store store :requests (when store (select-keys requests pending)) :validate validate
                                                   :final-validation false :collect-failures true :on-result observe}
                                            in-process? (assoc :worker-heap-mib 1536 :worker-cores (int (min 2 (resources/cpus))))))]
                             (publish! directory state
                               #(reduce add-result
                                  (-> % (assoc-in ["phase_seconds" "cases"] (/ (- (System/nanoTime) started) 1e9))
                                        (update "worker_jvm_starts" + (get result "worker_jvm_starts" 0))
                                        (update "peak_workers" max (get result "peak_workers" 0))
                                        (update "sampled_peak_combined_rss_bytes" max (get result "sampled_peak_combined_rss_bytes" 0)))
                                  (get result "results")))
                             (when-not (= "passed" (get result "status"))
                               (publish! directory state #(assoc % "status" (get result "status") "error" (get result "error"))))
                             (= "passed" (get result "status"))))]
              (when all-ok
                (publish! directory state #(assoc % "phase" "final-validation"))
                (when validate (validate names))
                (b/require! (= source (inputs/snapshot! context)) "tooling source tree changed during checks")
                (b/require! (= names (vec (keys (suite-inventory (discover root) suite)))) "tooling discovery changed during checks")
                (let [observed (mapv #(get % "name") (get @state "results"))]
                  (b/require! (and (= (count names) (count observed)) (= (set names) (set observed))) "tooling result does not cover the complete inventory"))
                (publish! directory state #(assoc % "status" "passed" "phase" "complete"))
                (when quiet
                  (let [total (count names)
                        reused-count (count cached)
                        ran-count (- total reused-count)
                        elapsed (/ (- (System/nanoTime) started-at) 1e9)]
                    (if (zero? ran-count)
                      (println (format "Tooling: %d/%d passed (%d reused, %.1fs)." total total reused-count elapsed))
                      (println (format "Tooling: %d/%d passed (%d reused, %d ran, %.1fs)." total total reused-count ran-count elapsed)))))))
            @state)
          (catch Throwable error
            (publish! directory state #(assoc % "status" (if (or (instance? InterruptedException error) (.isInterrupted (Thread/currentThread))) "interrupted" "failed")
                                              "error" (or (.getMessage error) (.getName (class error))))) @state))))))
(def usage "usage: scripts/check-tooling.sh [--resume | --fresh] [--quiet] [--progress] [--jobs N] [--report-dir DIR] [--list | --list-suites | --suite SUITE_OR_CASE | --reuse-only | --case CASE]")
(defn options [arguments]
  (cli/arguments arguments {:flags {"--resume" :resume "--fresh" :fresh "--quiet" :quiet "--progress" :progress
                                    "--list" :list "--list-suites" :list-suites
                                    "--reuse-only" :reuse-only "--help" :help "-h" :help}
                            :values {"--case" :case "--suite" :suite "--jobs" :jobs "--report-dir" :report-dir}
                            :positionals :rest :defaults {}}))
(defn- parse-jobs [text suite?]
  (if text
    (let [value (try (Long/parseLong text) (catch Exception _ nil))]
      (cli/usage! (and value (pos? value)) "--jobs must be a positive integer")
      (min value (resources/cpus)))
    (if suite? 1
      (max 1 (min (resources/cpus) (quot (default-memory-budget) (* 2 resources/gib)))))))
(defn controller! [arguments]
  (let [opts (options arguments) _ (cli/usage! (empty? (:rest opts)) "unexpected tooling arguments")
        _ (cli/usage! (not (and (:resume opts) (:fresh opts))) "cannot combine --resume and --fresh")
        modes (count (filter identity [(:list opts) (:list-suites opts) (:case opts) (:suite opts) (:reuse-only opts)]))
        _ (cli/usage! (<= modes 1) "conflicting tooling mode flags")
        root (kernel/repository) environment (into {} (System/getenv))
        workers (parse-jobs (:jobs opts) (boolean (:suite opts)))]
    (cond (:help opts) (do (println usage) 0)
          (:list opts) (do (doseq [name (keys (discover! root))] (println name)) 0)
          (:list-suites opts) (do (doseq [ns-name (sort (distinct (map :namespace (vals (discover! root)))))] (println ns-name)) 0)
          (:case opts) (let [name (:case opts) test (get (discover! root) name) _ (cli/usage! test "unknown tooling case") env (worker-environment environment test)
                             result (process/run! (process/registry) (command root name (:heap-mib test))
                                      {:cwd root :environment env :inherit-io true :timeout-ms 300000})]
                         (if (process/successful? result) 0 1))
          :else (let [base (or (:report-dir opts) (str root "/.lake/completion-checks/tooling-" (.toEpochMilli (Instant/now))))
                      result (execute! root (str base "/tooling-tests") environment
                               {:resume (and (not (:fresh opts)) (boolean (:resume opts)))
                                :quiet (boolean (:quiet opts))
                                :progress (boolean (:progress opts))
                                :workers workers
                                :suite (:suite opts)
                                :reuse-only (:reuse-only opts)})]
                  (case (get result "status") "passed" 0 "interrupted" 130 1)))))
(defn supervise!
  "Retain controller failures in its report, including failures after a zero owning wait."
  ([command directory environment] (supervise! command directory environment {}))
  ([command directory environment options]
   (let [record (fn [status error raw]
                  (when directory
                    (let [path (.resolve ^Path (b/path directory) "summary.json")
                          value (if (Files/exists path b/no-links) (j/read-file path) {"inventory" [] "results" []})
                          status (if (= "interrupted" (get value "status")) "interrupted" status)
                          reported (get value "error")
                          value (cond-> (assoc value "status" status)
                                  (nil? reported) (assoc "error" error)
                                  (and reported (not= reported error)) (assoc "controller_error" error)
                                  (some? raw) (assoc "controller_raw_exit_code" raw))]
                      (checkpoints/write! path value)))) ]
     (try
       (let [result (driver/run! command (assoc options :environment environment
                                                :on-shutdown (fn [_] (record "interrupted" "tooling controller interrupted" nil))))
             code (driver/exit-code result)]
         (when-not (zero? code) (record (if (= code 130) "interrupted" "failed") "tooling controller exited unsuccessfully" (:raw-exit-code result)))
         code)
       (catch Throwable error
         (record (if (.isInterrupted (Thread/currentThread)) "interrupted" "failed") (.getMessage error)
                 (get-in (ex-data error) [:raw-exit :raw-exit-code]))
         (throw error))))))
(defn -main [& arguments]
  (let [code (try
               (if (= "--controller" (first arguments))
                 (controller! (rest arguments))
                 (let [opts (options arguments)]
                   (if (some opts [:help :list :list-suites :case :suite :reuse-only])
                     (controller! arguments)
                     (let [root (kernel/repository) environment (into {} (System/getenv))
                           base (or (not-empty (:report-dir opts))
                                    (str root "/.lake/completion-checks/tooling-" (.toEpochMilli (Instant/now))))
                           directory (b/path (str base "/tooling-tests"))
                           child-args (cond-> (vec arguments)
                                        (not (:report-dir opts)) (into ["--report-dir" base]))]
                       (checkpoints/write! (.resolve directory "summary.json")
                                           {"status" "preparing" "phase" "controller-start" "inventory" [] "results" []})
                       (supervise! (into (broker/java-command 1536 "purelib.verification.tooling" (min 32 (max 2 (resources/cpus))))
                                         (cons "--controller" child-args))
                                   directory environment)))))
               (catch Throwable error (binding [*out* *err*] (println (.getMessage error)))
                      (if (:usage (ex-data error)) 2 (if (.isInterrupted (Thread/currentThread)) 130 1))))]
    (System/exit code)))
