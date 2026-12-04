(ns purelib.verification.tasks
  "Bounded dependency scheduling for operations that own their subprocesses and deadlines."
  (:refer-clojure :exclude [run!])
  (:require [purelib.artifacts.bytes :as b])
  (:import [java.util.concurrent Executors ExecutorCompletionService Callable Future TimeUnit ExecutionException]))

(set! *warn-on-reflection* true)

(defn run!
  "Run ready jobs within both budgets, publishing results on the calling thread.

  Each :run receives the completed names. Cancellation interrupts operations and
  waits for their owned subprocess cleanup before returning the original failure."
  [jobs {:keys [workers memory on-result] :or {on-result (fn [_ _])}}]
  (let [jobs (vec jobs) names (set (map :name jobs))
        _ (b/require! (and (seq jobs) (= (count names) (count jobs)) (pos-int? workers) (pos-int? memory)
                           (every? #(and (ifn? (:run %)) (pos-int? (:cost %)) (<= (:cost %) memory)
                                         (every? names (:depends %)) (not (some #{(:name %)} (:depends %)))) jobs))
                      "invalid task graph or resource budgets")
        executor (Executors/newFixedThreadPool (min workers (count jobs)))
        completed (ExecutorCompletionService. executor) running (volatile! {}) failure (volatile! nil)]
    (try
      (loop [pending jobs results {}]
        (let [ready (set (keys results)) used (reduce + 0 (map :cost (vals @running)))
              job (when (< (count @running) workers)
                    (some #(when (and (every? ready (:depends %)) (<= (+ used (:cost %)) memory)) %) pending))]
          (cond
            job (let [future (.submit completed ^Callable (bound-fn [] ((:run job) ready)))]
                  (vswap! running assoc future job)
                  (recur (filterv #(not= (:name job) (:name %)) pending) results))
            (= (count results) (count jobs)) results
            :else
            (do
              (b/require! (seq @running) "cyclic or unadmittable task graph")
              (if-let [^Future future (.poll completed 200 TimeUnit/MILLISECONDS)]
                (let [job (get @running future)
                      value (try (.get future) (catch ExecutionException error (throw (.getCause error))))]
                  (vswap! running dissoc future)
                  (on-result (:name job) value)
                  (recur pending (assoc results (:name job) value)))
                (recur pending results))))))
      (catch Throwable error (vreset! failure error) (throw error))
      (finally
        (doseq [^Future future (keys @running)] (.cancel future true))
        (.shutdownNow executor)
        (let [interrupted (Thread/interrupted)]
          (try
            (b/require! (.awaitTermination executor 20 TimeUnit/SECONDS) "task workers did not finish owned cleanup")
            (catch Throwable error (if-let [primary @failure] (.addSuppressed ^Throwable primary error) (throw error)))
            (finally (when interrupted (.interrupt (Thread/currentThread))))))))))
