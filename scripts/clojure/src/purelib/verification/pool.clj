(ns purelib.verification.pool
  "Reusable stage JVMs with memory admission, jobserver coordination and owned cancellation."
  (:refer-clojure :exclude [run!])
  (:require [purelib.artifacts.bytes :as b]
            [purelib.jobserver :as jobserver]
            [purelib.verification.stage :as stage]
            [purelib.json :as j] [purelib.kernel.native :as native] [purelib.process :as process] [purelib.procfs :as procfs]
            [purelib.verification.worker :as worker] [purelib.verification.policy :as policy]
            [purelib.verification.checkpoints :as checkpoints])
  (:import [java.nio.file Files Path] [java.util.concurrent ArrayBlockingQueue TimeUnit]))

(set! *warn-on-reflection* true)

;; The worker has a 256 MiB heap. Reserve space for its JVM and native allocations
;; in addition to the test's existing whole-process reservation, including idle workers.
(def worker-overhead (* 512 1024 1024))
(defn- command-with [{:keys [heap-mib cores root] :or {heap-mib 256 cores 2}}]
  (vec (concat ["/usr/bin/setsid" "--"
                (str (System/getProperty "java.home") "/bin/java") "--enable-native-access=ALL-UNNAMED"
                "-XX:-UsePerfData" "-Xms32m" (str "-Xmx" heap-mib "m") (str "-XX:ActiveProcessorCount=" cores)]
               (when root [(str "-Dpurelib.test.root=" root)])
               ["-cp" (System/getProperty "java.class.path") "clojure.main" "-m" "purelib.verification.worker"])))
(defn command
  ([] (command-with {}))
  ([options] (command-with options)))
(defn- publish! [state path f]
  (let [interrupted (Thread/interrupted)]
    (try (locking state (checkpoints/write! path (:report (swap! state #(-> % (update :report f) (assoc :published-at (System/nanoTime)))))))
         (finally (when interrupted (.interrupt (Thread/currentThread)))))))
(defn- start! [slot root environment directory queue grace-ms worker-options]
  (let [error (.resolve ^Path directory (str "worker-" slot ".stderr.log"))
        ^java.util.List cmd (if (seq worker-options) (command worker-options) (command))
        builder (doto (ProcessBuilder. cmd)
                  (.directory (.toFile ^Path root)) (.redirectError (.toFile error)))
        _ (.clear (.environment builder)) _ (.putAll (.environment builder) environment)
        process (.start builder) pid (.pid process)
        owner {:process process :pid pid :grace-ms grace-ms :known (atom {pid (native/record (.toHandle process))})}
        reader (Thread.
                 (fn []
                   (try
                     (loop []
                       (if-let [message (worker/receive! (.getInputStream process))]
                         (do (.put ^ArrayBlockingQueue queue [slot pid message]) (recur))
                         (.put ^ArrayBlockingQueue queue [slot pid {:closed true}])))
                     (catch InterruptedException _ nil)
                     (catch Throwable error
                       (try (.put ^ArrayBlockingQueue queue [slot pid {:error (.getMessage error)}])
                            (catch InterruptedException _ nil)))))
                 (str "stage-worker-" slot))]
    (try
      (.setDaemon reader true) (.start reader)
      (assoc owner :reader reader :status :starting :error error
                   :deadline (+ (System/nanoTime) 60000000000))
      (catch Throwable error (process/finish! owner grace-ms (fn [])) (throw error)))))
(defn- send! [owner value]
  (worker/send! (.getOutputStream ^Process (:process owner)) value))
(defn- record-entry! [state entry]
  (let [[slot pid message] (if (= 3 (count entry)) entry [(first entry) nil (second entry)])]
    (swap! state (fn [s] (if (and (contains? (:workers s) slot)
                                  (or (nil? pid) (= pid (get-in s [:workers slot :pid]))))
                           (update-in s [:workers slot :messages] (fnil conj []) message)
                           s)))))
(defn- collect! [state queue]
  (loop [remaining 128]
    (when (pos? remaining)
      (when-let [entry (.poll ^ArrayBlockingQueue queue)]
        (record-entry! state entry)
        (recur (dec remaining))))))
(declare completed!)
(defn- interrupted-results! [state path]
  (doseq [owner (vals (:workers @state)) :let [{:keys [job stage-name]} owner]
          :when (and job (not-any? #(= (:name job) (get % "name")) (get-in @state [:report "results"])))]
    (if-let [response (some #(when (and (= "complete" (get % "event")) (= (:pid owner) (get % "pid"))
                                        (= (:id owner) (get % "id"))) %)
                            (:messages owner))]
      (completed! state owner response)
      ;; A raw receipt can explain cancellation but cannot establish success.
      (let [raw (try (get (j/read-file (.resolve ^Path (:directory job) (str stage-name "-exit.json"))) "raw_exit_code")
                     (catch Exception _ nil))
            result {"name" (:name job) "command" (:command job) "worker_pid" (:pid owner)
                    "exit_code" 130 "raw_exit_code" raw "interrupted" true "timed_out" false "reused" false
                    "errors" ["stage worker stopped before a complete response"]
                    "log" (str (.resolve ^Path (:directory job) (str stage-name ".log")))}]
        (publish! state path #(update % "results" conj result))
        (when-let [observe (:on-result @state)] (observe result))))))
(defn- release-token! [state slot]
  (when-let [js (:jobserver @state)]
    (let [[old _] (swap-vals! state (fn [s]
                                      (if (get-in s [:workers slot :jobserver-token])
                                        (assoc-in s [:workers slot :jobserver-token] false)
                                        s)))]
      (when (get-in old [:workers slot :jobserver-token])
        (jobserver/release! js 1)))))
(defn- close! [state queue grace-ms]
  (locking state
    (when-not (:closed @state)
      (swap! state assoc :closed true)
      (let [owners (vals (:workers @state)) errors (atom []) interrupted (volatile! (Thread/interrupted))
            clear-interrupt! #(when (Thread/interrupted) (vreset! interrupted true))
            attempt (fn [f] (try (f)
                                (catch Throwable e (swap! errors conj e))
                                (finally (clear-interrupt!))))
            pause! (fn [] (try (Thread/sleep 10) (catch InterruptedException _ (vreset! interrupted true))))]
        (try
          ;; Signal active JVMs first: each remains the subreaper until its stage
          ;; has been waited for and every adopted child has been reaped.
          (doseq [owner owners]
            (attempt #(if (= :busy (:status owner)) (.destroy ^Process (:process owner)) (send! owner {"op" "stop"}))))
          (let [deadline (+ (System/nanoTime) (* 1000000 (+ grace-ms 2000)))]
            (loop []
              (collect! state queue)
              (when (and (some #(.isAlive ^Process (:process %)) owners) (< (System/nanoTime) deadline))
                (pause!) (recur))))
          (doseq [owner owners]
            (attempt #(process/finish! owner 1 (fn [])))
            (when (not= :busy (:status owner))
              (attempt #(b/require! (= 0 (.exitValue ^Process (:process owner))) "idle stage worker did not stop successfully")))
            (attempt #(.close (.getOutputStream ^Process (:process owner))))
            (attempt #(.close (.getInputStream ^Process (:process owner))))
            (.interrupt ^Thread (:reader owner))
            (let [deadline (+ (System/nanoTime) 1000000000)]
              (loop [] (when (and (.isAlive ^Thread (:reader owner)) (< (System/nanoTime) deadline)) (pause!) (recur))))
            (attempt #(b/require! (not (.isAlive ^Thread (:reader owner))) "worker control reader did not stop")))
          (collect! state queue)
          (attempt #(interrupted-results! state (.resolve ^Path (:directory @state) "summary.json")))
          (doseq [slot (keys (:workers @state))]
            (attempt #(release-token! state slot)))
          (when (seq @errors)
            (throw (ex-info "stage worker cleanup failed" {:errors (mapv #(.getMessage ^Throwable %) @errors)} (first @errors))))
          (finally (when @interrupted (.interrupt (Thread/currentThread)))))))))
(defn- sample! [state path]
  (let [workers (:workers @state)
        owners (vals workers)
        _ (doseq [owner owners] (native/observe! (:known owner)))
        owned (into {} (mapcat #(seq @(:known %)) owners))
        rss-by-pid (reduce-kv (fn [acc pid record]
                                (if (native/live? record)
                                  (assoc acc pid (or (:rss (procfs/stat pid)) 0))
                                  acc))
                              {} owned)
        rss (reduce + 0 (vals rss-by-pid))
        jvm-rss (reduce + 0 (map #(get rss-by-pid (:pid %) (or (:rss (procfs/stat (:pid %))) 0)) owners))]
    (doseq [[slot owner] workers :when (= :busy (:status owner))]
      (let [worker-rss (reduce-kv (fn [total pid _] (+ total (get rss-by-pid pid 0))) 0 @(:known owner))]
        (swap! state update-in [:workers slot :job :peak-rss] (fnil max 0) worker-rss)))
    (when (or (> rss (get-in @state [:report "sampled_peak_combined_rss_bytes"]))
              (> jvm-rss (get-in @state [:report "sampled_peak_worker_jvm_rss_bytes"])))
      (swap! state update :report #(-> % (update "sampled_peak_combined_rss_bytes" max rss)
                                        (update "sampled_peak_worker_jvm_rss_bytes" max jvm-rss))))
    (when (>= (- (System/nanoTime) (:published-at @state)) 5000000000)
      (publish! state path identity))))
(defn- successful? [result]
  (and (= 0 (get result "exit_code") (get result "raw_exit_code"))
       (false? (get result "timed_out")) (false? (get result "interrupted")) (empty? (get result "errors"))))
(defn- ordinary-failure? [result]
  (and (pos-int? (get result "raw_exit_code")) (= (get result "exit_code") (get result "raw_exit_code"))
       (false? (get result "timed_out")) (false? (get result "interrupted"))
       (true? (get result "children_reaped")) (empty? (get result "errors"))))
(defn loan-resources
  "Grow the last remaining job's CPU and memory allowances after successful sibling cleanup.

  Subtract resident JVMs and the borrower's own reserve. Granted resources never
  shrink, including while the parent publishes a replacement report."
  [filename name {:keys [memory cores] :as initial} reserve]
  (b/require! (and (string? name) (seq name) (integer? memory) (> memory worker-overhead)
                   (pos-int? cores) (integer? reserve) (not (neg? reserve))) "invalid borrower resource reservation")
  (let [path (b/path filename) observed (volatile! {:stamp nil :resources initial})]
    (fn []
      (let [stamp (checkpoints/stamp path)]
        (when (and stamp (not= stamp (:stamp @observed)))
          (let [report (j/read-file path) inventory (get report "inventory") results (get report "results")
                memory (get report "memory_budget_bytes") starts (get report "worker_jvm_starts") cores (get report "cpu_budget")]
            (b/require! (and (vector? inventory) (= (count inventory) (count (set inventory)))
                             (some #{name} inventory) (vector? results)
                             (every? (set inventory) (map #(get % "name") results))
                             (integer? memory) (pos? memory) (pos-int? cores) (pos-int? starts))
                        "invalid parent pool resource observation")
            (when (= stamp (checkpoints/stamp path))
              (let [remaining (reduce disj (set inventory) (map #(get % "name") results))
                    available (if (and (= "running" (get report "status")) (= #{name} remaining)
                                       (every? #(and (successful? %) (true? (get % "children_reaped"))) results))
                                {:memory (- memory (* worker-overhead starts) reserve) :cores cores} initial)]
                (vswap! observed #(assoc % :stamp stamp :resources (merge-with max (:resources %) available))))))))
      (:resources @observed))))
(defn- completed! [state owner response]
  (let [{:keys [job stage-name]} owner {:keys [name command]} job result (get response "result")]
    (b/require! (and (map? result) (= stage-name (get result "name")) (= command (get result "command"))
                     (integer? (get result "exit_code")) (contains? result "raw_exit_code")
                     (= (str (.resolve ^Path (:directory job) (str stage-name ".log"))) (get result "log")))
                "worker completion does not match the assigned stage")
    (let [result (cond-> (assoc result "name" name "worker_pid" (:pid owner) "reused" (true? (get result "reused"))
                                      "sampled_peak_rss_bytes" (get job :peak-rss 0))
                   (:execution-settings job) (assoc "execution_settings" (:execution-settings job))
                   (:execution-provenance job) (assoc "execution_provenance" (:execution-provenance job)))]
      ;; The worker already flushed its log and durable raw wait. Accumulate
      ;; contemporaneous completions before publishing the aggregate report.
      (swap! state update-in [:report "results"] conj result)
      (when-let [observe (:on-result @state)] (observe result))
      result)))
(defn- messages! [state path queue]
  (collect! state queue)
  (let [results
        (reduce
          (fn [results slot]
            (let [messages (get-in @state [:workers slot :messages])]
              (swap! state assoc-in [:workers slot :messages] [])
              (reduce
                (fn [results message]
                  (let [owner (get-in @state [:workers slot]) event (get message "event")]
                    (b/require! (and (map? message) (= (:pid owner) (get message "pid")))
                                (str "worker control stream failed: " (or (:error message) "unexpected close or PID")))
                    (case event
                      "ready" (do (b/require! (and (= :starting (:status owner)) (= worker/protocol (get message "protocol"))) "unexpected worker readiness")
                                  (swap! state update-in [:workers slot] #(-> % (assoc :status :idle :deadline nil) (dissoc :startup-cost))) results)
                      "started" (do (b/require! (and (= :busy (:status owner)) (not (:started owner)) (= (:id owner) (get message "id"))) "unexpected worker stage start")
                                    (swap! state update-in [:workers slot] assoc :started true
                                           :deadline (when-let [timeout (get-in owner [:job :timeout-ms] 300000)]
                                                       (+ (System/nanoTime) (* 1000000 (+ timeout (:grace-ms owner) 5000)))))
                                    results)
                      "complete" (do (b/require! (and (= :busy (:status owner)) (:started owner) (= (:id owner) (get message "id"))) "unexpected worker completion")
                                     (release-token! state slot)
                                     (let [result (completed! state owner message)
                                           results (conj results result)]
                                       (if (true? (get-in message ["result" "worker_exit"]))
                                         (do
                                           (try (process/finish! owner 2000 (fn [])) (catch Throwable _ nil))
                                           (try (.close (.getOutputStream ^Process (:process owner))) (catch Throwable _ nil))
                                           (try (.close (.getInputStream ^Process (:process owner))) (catch Throwable _ nil))
                                           (.interrupt ^Thread (:reader owner))
                                           (swap! state update :workers dissoc slot)
                                           (reduced results))
                                         (do
                                           (let [ns-tag (:namespace (:job owner))]
                                             (swap! state update-in [:workers slot]
                                                    #(cond-> (-> % (assoc :status :idle :deadline nil) (dissoc :job :id :started))
                                                       ns-tag (update :loaded-namespaces (fnil conj #{}) ns-tag))))
                                           results))))
                      (throw (ex-info "unexpected worker control event" {:event event})))))
                results messages))) [] (keys (:workers @state)))
        successes (filterv successful? results)
        failed (boolean (some #(and (not (successful? %))
                                    (not (and (:collect-failures @state) (ordinary-failure? %)))) results))
        published-at (:published-at @state)
        inventory-count (count (get-in @state [:report "inventory"]))
        results-count (count (get-in @state [:report "results"]))]
    (when (and (seq results)
               (or failed
                   (nil? published-at)
                   (<= (- inventory-count results-count) 1)
                   (>= (- (System/nanoTime) published-at) 1000000000)))
      (publish! state path identity))
    (swap! state update :validation into successes)
    failed))
(defn- validate-completed! [state store requests validate]
  (let [successes (:validation @state)]
    (when store
      (validate (mapv #(get % "name") successes))
      (doseq [result successes]
        (when (or (:cancelled @state) (Thread/interrupted)) (throw (InterruptedException. "tooling checkpoint publication interrupted")))
        (when-let [request (get requests (get result "name"))]
          (checkpoints/save! store request result))))
    (swap! state #(-> % (update :validated into (map (fn [result] (get result "name")) successes))
                       (assoc :validation [])))))
(defn- admission [state ready maximum memory]
  (let [owners (:workers @state)
        idle-entries (vec (for [[slot owner] (sort-by key owners) :when (= :idle (:status owner))] [slot owner]))
        idle (ffirst idle-entries)
        busy-or-starting? (boolean (some #(#{:busy :starting} (:status %)) (vals owners)))
        ns-counts (reduce (fn [acc owner]
                            (let [seen (cond-> (or (:loaded-namespaces owner) #{})
                                         (get-in owner [:job :namespace]) (conj (get-in owner [:job :namespace])))]
                              (reduce (fn [m ns-tag] (update m ns-tag (fnil inc 0))) acc seen)))
                          {} (vals owners))
        under-cap? (fn [job]
                     (let [cap (:max-namespace-workers job)
                           ns-tag (:namespace job)]
                       (or (nil? cap) (nil? ns-tag) (< (get ns-counts ns-tag 0) cap))))
        needed (+ (count ready) (count (filter #(= :busy (:status %)) (vals owners))))
        fresh (when (< (count owners) (min maximum needed)) (first (remove #(contains? owners %) (range maximum))))
        used (+ (* worker-overhead (count owners)) (reduce + 0 (keep #(or (get-in % [:job :cost]) (:startup-cost %)) (vals owners))))
        indexed (map-indexed vector ready)
        fits? (fn [overhead job]
                (let [cost (min (:cost job) (- memory worker-overhead))]
                  (when (<= (+ used overhead cost) memory) cost)))]
    (or
      ;; Pass 1: match a ready job to an idle worker that already loaded its namespace.
      (when (seq idle-entries)
        (some (fn [[index job]]
                (when-let [ns-tag (:namespace job)]
                  (when-let [cost (fits? 0 job)]
                    (when-let [[slot _] (some (fn [[_ owner :as entry]]
                                                (when (contains? (:loaded-namespaces owner) ns-tag) entry))
                                              idle-entries)]
                      [index slot cost false]))))
              indexed))
      ;; Pass 2: assign a ready job under its namespace worker cap to an idle worker.
      (when (some? idle)
        (or (some (fn [[index job]]
                    (when (under-cap? job)
                      (when-let [cost (fits? 0 job)]
                        [index idle cost false])))
                  indexed)
            (when-not busy-or-starting?
              (some (fn [[index job]]
                      (when-let [cost (fits? 0 job)]
                        [index idle cost false]))
                    indexed))))
      ;; Pass 3: start a fresh worker for a ready job under its namespace worker cap.
      (when (some? fresh)
        (or (some (fn [[index job]]
                    (when (under-cap? job)
                      (when-let [cost (fits? worker-overhead job)]
                        [index fresh cost true])))
                  indexed)
            (when-not busy-or-starting?
              (some (fn [[index job]]
                      (when-let [cost (fits? worker-overhead job)]
                        [index fresh cost true]))
                    indexed)))))))
(defn- init-ready-queue [ordered complete]
  (reduce (fn [{:keys [ready blocked remaining-deps dependents] :as acc} job]
            (let [unsatisfied (vec (distinct (remove complete (:depends job))))]
              (if (empty? unsatisfied)
                (update acc :ready conj job)
                (let [job-name (:name job)]
                  {:ready ready
                   :blocked (assoc blocked job-name job)
                   :remaining-deps (assoc remaining-deps job-name (count unsatisfied))
                   :dependents (reduce (fn [m dep] (update m dep (fnil conj []) job-name))
                                       dependents unsatisfied)}))))
          {:ready [] :blocked {} :remaining-deps {} :dependents {}}
          ordered))
(defn- unblock-ready [ready blocked remaining-deps dependents newly-validated]
  (if (or (empty? blocked) (empty? newly-validated))
    [ready blocked remaining-deps]
    (let [{:keys [blocked remaining-deps unblocked]}
          (reduce (fn [acc done-name]
                    (reduce (fn [{:keys [blocked remaining-deps unblocked] :as inner} dep-name]
                              (if-let [cnt (get remaining-deps dep-name)]
                                (let [next-cnt (dec cnt)]
                                  (if (zero? next-cnt)
                                    {:blocked (dissoc blocked dep-name)
                                     :remaining-deps (dissoc remaining-deps dep-name)
                                     :unblocked (conj unblocked (get blocked dep-name))}
                                    (assoc-in inner [:remaining-deps dep-name] next-cnt)))
                                inner))
                            acc (get dependents done-name)))
                  {:blocked blocked :remaining-deps remaining-deps :unblocked []}
                  newly-validated)]
      [(if (seq unblocked) (vec (sort-by :order (into ready unblocked))) ready)
       blocked remaining-deps])))
(defn- validate-pool-inputs! [jobs names cpus {:keys [workers memory memory-limit prepare-job store requests uncached validate grace-ms collect-failures]}]
  (let [name-set (set names)]
    (b/require! (and (seq jobs) (every? string? names) (= (count names) (count name-set)))
                "pool requires a nonempty unique inventory")
    (b/require! (and (integer? workers) (pos? workers) (seq cpus) (integer? memory) (> memory worker-overhead)
                     (integer? grace-ms) (<= 1 grace-ms 15000)
                     (or (nil? memory-limit) (fn? memory-limit))
                     (or (nil? prepare-job) (fn? prepare-job))
                     (every? #(and (integer? (:cost %)) (pos? (:cost %))
                                   (or prepare-job (and (seq (:command %)) (every? string? (:command %))))
                                   (every? name-set (:depends %)) (not (some #{(:name %)} (:depends %)))
                                   (stage/valid-stage-timeout? (or (:stage-name %) (:name %)) (get % :timeout-ms 300000) (:configured-regression %)))
                             jobs))
                "invalid pool resource or case watchdog budget")
    (b/require! (or (nil? store) (and (= name-set (set (keys requests)))
                                      (every? map? (vals requests)) (fn? validate)))
                "checkpointing requires exact requests and input validation")
    (b/require! (and (set? uncached) (every? name-set uncached)) "unknown uncached pool jobs")
    (b/require! (or (not collect-failures) (not-any? #(seq (:depends %)) jobs))
                "collecting failures requires independent jobs")))

(defn- start-worker! [state path slot cost root environment directory queue grace-ms worker-options]
  (locking state
    (b/require! (not (:closed @state)) "stage pool was closed")
    (swap! state assoc-in [:workers slot]
           (assoc (start! slot root environment directory queue grace-ms worker-options)
                  :startup-cost cost))
    (publish! state path #(update % "worker_jvm_starts" inc))))

(defn- dispatch-job! [state path js slot job cost busy now
                      {:keys [root directory environment environment-for prepare-job grace-ms]}]
  (try
    (let [owner (get-in @state [:workers slot])
          planned (if prepare-job (prepare-job job owner) job)
          _ (b/require! (and (map? planned) (= (:name job) (:name planned)) (= (:cost job) (:cost planned))
                             (seq (:command planned)) (every? string? (:command planned))
                             (stage/valid-stage-timeout? (or (:stage-name planned) (:name planned)) (get planned :timeout-ms 300000) (:configured-regression planned))
                             (or (nil? (:stage-name planned)) (and (string? (:stage-name planned))
                                                                   (re-matches #"[A-Za-z0-9][A-Za-z0-9_.-]*" (:stage-name planned))))
                             (or (nil? (:function planned)) (and (string? (:function planned)) (map? (:arguments planned)))))
                        "prepared worker job changed its identity, reservation or command")
          job (assoc planned :directory (b/path (or (:directory planned) directory)))
          id (str (:index job))
          stage-name (or (:stage-name job) (format "%04d" (:index job)))
          timeout-ms (get job :timeout-ms 300000)]
      (Files/createDirectories (:directory job) (make-array java.nio.file.attribute.FileAttribute 0))
      (when-not (:function job)
        (Files/deleteIfExists (.resolve ^Path (:directory job) (str stage-name "-exit.json"))))
      (swap! state update-in [:workers slot] assoc :status :busy :job (assoc job :cost cost) :id id :started false
             :jobserver-token (boolean js)
             :stage-name stage-name :deadline (+ now (* 1000000 60000)))
      (send! owner (cond-> {"op" "run" "id" id "name" stage-name "command" (:command job) "cwd" (str (or (:cwd job) root)) "directory" (str (:directory job))
                            "environment" (if environment-for (environment-for (:name job)) environment)
                            "timeout_ms" timeout-ms "grace_ms" grace-ms "configured_regression" (true? (:configured-regression job))}
                     (:function job) (assoc "function" (:function job) "arguments" (:arguments job))))
      (when (> (inc busy) (get-in @state [:report "peak_workers"]))
        (publish! state path #(assoc % "peak_workers" (inc busy)))))
    (catch Throwable e
      (if (get-in @state [:workers slot :jobserver-token])
        (release-token! state slot)
        (when js (jobserver/release! js 1)))
      (throw e))))

(defn run!
  "Run an exact inventory, retaining independent successes and validating the final set once.

  Jobs contain :name, :command and :cost. Optional :depends names delay dispatch
  until predecessors complete. A :prepare-job callback fills commands and local
  directories only after dependencies complete and a worker is ready; :function
  operations reuse that worker's JVM. Optional :timeout-ms overrides must be
  explicitly marked :configured-regression above five minutes. Worker environments
  are computed per job; the controller's environment belongs only to the JVMs.
  Function resolution uses the worker's one-minute readiness bound before the
  operation's child deadline starts. Workers inherit the controller's CPU
  affinity without single-core pinning. An optional :memory-limit callback
  grows admission without changing worker environments.
  :uncached names skip checkpoint lookup and publication but still validate
  their inputs before unblocking dependent jobs.
  :collect-failures finishes independent cases after an ordinary nonzero exit;
  supervisor failures and timeouts still stop the pool."
  [jobs directory {:keys [root workers memory memory-limit environment environment-for store requests uncached validate grace-ms on-result prepare-job final-validation collect-failures worker-heap-mib worker-cores]
                   :or {root (System/getProperty "user.dir") environment (into {} (System/getenv)) uncached #{} grace-ms 15000}
                   :as options}]
  (let [jobs (vec jobs) names (mapv :name jobs) cpus (policy/affinity)
        worker-options (when (or worker-heap-mib worker-cores)
                         (cond-> {:heap-mib (or worker-heap-mib 256) :cores (or worker-cores 1)}
                           worker-heap-mib (assoc :root (str (b/path root)))))
        _ (validate-pool-inputs! jobs names cpus (merge {:uncached uncached :grace-ms grace-ms} options))
        requests (apply dissoc requests uncached)
        maximum (min workers (count cpus)) directory (b/path directory) root (b/path root)
        dispatch-ctx {:root root :directory directory :environment environment
                      :environment-for environment-for :prepare-job prepare-job :grace-ms grace-ms}
        _ (Files/createDirectories directory (make-array java.nio.file.attribute.FileAttribute 0))
        path (.resolve directory "summary.json") queue (ArrayBlockingQueue. 128)
        js (jobserver/open)
        state (atom {:workers {} :closed false :cancelled false :collect-failures collect-failures :directory directory :on-result on-result :validation [] :validated #{} :jobserver js
                     :report {"status" "running" "inventory" names "results" [] "workers" maximum "peak_workers" 0
                              "initial_memory_budget_bytes" memory "memory_budget_bytes" memory "cpu_budget" (count cpus) "worker_overhead_reservation_bytes" worker-overhead
                              "worker_jvm_starts" 0 "sampled_peak_combined_rss_bytes" 0 "sampled_peak_worker_jvm_rss_bytes" 0}})
        caller (Thread/currentThread)
        hook (Thread. (fn [] (swap! state assoc :cancelled true) (.interrupt caller)
                        (try (close! state queue grace-ms)
                             (finally (publish! state path #(assoc % "status" "interrupted"))))) "tooling-pool-shutdown")]
    (publish! state path identity)
    (.addShutdownHook (Runtime/getRuntime) hook)
    (try
      (let [pending (reduce (fn [pending [index job]]
                              (if-let [saved (when-let [request (when store (get requests (:name job)))]
                                               (checkpoints/lookup! store request))]
                                (do (swap! state update-in [:report "results"] conj saved)
                                    (when on-result (on-result saved)) pending)
                                (conj pending (assoc job :index index :directory (b/path (or (:directory job) directory))
                                                         :command (vec (:command job))))))
                            [] (map-indexed vector jobs))]
        (swap! state assoc :validated (set (map #(get % "name") (get-in @state [:report "results"]))))
        (publish! state path identity)
        (let [ordered (vec (map-indexed (fn [order job] (assoc job :order order))
                                        (sort-by (fn [job] [(- (double (get job :expected-seconds 0.0))) (- (long (:cost job)))]) pending)))
              {:keys [ready blocked remaining-deps dependents]} (init-ready-queue ordered (:validated @state))]
          (loop [ready ready blocked blocked remaining-deps remaining-deps last-sample 0]
            (when (or (:cancelled @state) (Thread/interrupted)) (throw (InterruptedException. "tooling pool cancelled")))
            (let [failed (messages! state path queue) now (System/nanoTime)
                  ;; When no checkpoint store is attached, validation is a fast in-memory
                  ;; swap; unblock dependents immediately so critical-path work never stalls.
                  [ready blocked remaining-deps]
                  (if (and (not failed) (nil? store) (seq (:validation @state)))
                    (let [newly-validated (mapv #(get % "name") (:validation @state))]
                      (validate-completed! state store requests validate)
                      (unblock-ready ready blocked remaining-deps dependents newly-validated))
                    [ready blocked remaining-deps])
                  allowance (if memory-limit (memory-limit) memory)
                  _ (b/require! (and (integer? allowance) (>= allowance memory)) "pool memory allowance cannot shrink below its initial reservation")
                  _ (when (not= allowance (get-in @state [:report "memory_budget_bytes"]))
                      (publish! state path #(assoc % "memory_budget_bytes" allowance)))
                  worker-vals (vals (:workers @state))
                  busy (count (filter #(= :busy (:status %)) worker-vals))
                  starting? (boolean (some #(= :starting (:status %)) worker-vals))
                  admitted (when (seq ready) (admission state ready maximum allowance))]
              (cond
                failed (do (when (seq (:validation @state)) (validate-completed! state store requests validate))
                           (publish! state path #(assoc % "status" "failed")))
                ;; Refill independent slots before expensive validation/publication.
                ;; Dependent jobs see only validated predecessors.
                (and (nil? admitted) (seq (:validation @state))
                     (or (and (empty? ready) (empty? blocked))
                         (>= (count (:validation @state)) 32)
                         (seq blocked)))
                (let [newly-validated (mapv #(get % "name") (:validation @state))]
                  (validate-completed! state store requests validate)
                  (let [[next-ready next-blocked next-rem]
                        (unblock-ready ready blocked remaining-deps dependents newly-validated)]
                    (recur next-ready next-blocked next-rem last-sample)))
                (and (empty? ready) (empty? blocked) (zero? busy))
                (do (when (and validate (not= false final-validation)) (validate names))
                    (let [results (get-in @state [:report "results"])]
                      (b/require! (and (= (count names) (count results)) (= (set names) (set (map #(get % "name") results)))) "incomplete tooling inventory"))
                    (publish! state path #(assoc % "status" (if (every? successful? (get % "results")) "passed" "failed"))))
                (and (empty? ready) (seq blocked) (zero? busy) (not starting?))
                (throw (ex-info "cyclic or unresolved pool dependencies"
                                {:pending (mapv :name (sort-by :order (vals blocked)))}))
                (and (seq ready) (zero? busy) (not starting?) (nil? admitted))
                (throw (ex-info "pool cannot admit a ready job within retained worker memory"
                                {:pending (mapv :name ready)}))
                :else
                (do
                  (doseq [owner worker-vals]
                    (b/require! (or (nil? (:deadline owner)) (< now (:deadline owner))) "stage worker exceeded its control response watchdog"))
                  (if-let [[index slot cost fresh] admitted]
                    (let [job (nth ready index)]
                      (if fresh
                        (do
                          (start-worker! state path slot cost root environment directory queue grace-ms worker-options)
                          (when (>= (- now last-sample) 250000000) (sample! state path))
                          (recur ready blocked remaining-deps now))
                        (if (and js (zero? (jobserver/try-acquire! js 1)))
                          (let [sample? (>= (- now last-sample) 250000000)]
                            (when sample? (sample! state path))
                            (Thread/sleep 10)
                            (recur ready blocked remaining-deps (if sample? now last-sample)))
                          (do
                            (dispatch-job! state path js slot job cost busy now dispatch-ctx)
                            (when (>= (- now last-sample) 250000000) (sample! state path))
                            (recur (into (subvec ready 0 index) (subvec ready (inc index))) blocked remaining-deps now)))))
                    (let [sample? (>= (- now last-sample) 250000000)]
                      (when sample? (sample! state path))
                      (when-let [entry (.poll ^ArrayBlockingQueue queue 10 TimeUnit/MILLISECONDS)]
                        (record-entry! state entry))
                      (recur ready blocked remaining-deps (if sample? now last-sample))))))))))
      (catch Throwable error
        (publish! state path #(assoc % "status" (if (or (:cancelled @state) (instance? InterruptedException error)) "interrupted" "failed")
                                      "error" (or (.getMessage error) (.getName (class error)))))
        (when (instance? InterruptedException error) (.interrupt caller)))
      (finally
        (try (close! state queue grace-ms)
             (catch Throwable error (publish! state path #(assoc % "status" "failed" "cleanup_error" (.getMessage error))))
             (finally (jobserver/close! js)))
        (publish! state path identity)
        (try (.removeShutdownHook (Runtime/getRuntime) hook) (catch IllegalStateException _ nil))))
    (:report @state)))
