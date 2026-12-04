(ns purelib.verification.driver
  "Kernel ownership around concurrent controllers, isolated from JVM process reapers."
  (:refer-clojure :exclude [run!])
  (:require [purelib.artifacts.bytes :as b] [purelib.verification.children :as children]))

(set! *warn-on-reflection* true)

(defn run!
  "Retain the owning wait before metadata and reject unobserved live descendants.

  An optional deadline bounds a standalone task, including one whose TERM handler
  exits successfully. Aggregate controllers retain their existing unbounded wait."
  [command options]
  (let [{:keys [timeout-ms] :as options} options
        _ (b/require! (or (nil? timeout-ms) (and (integer? timeout-ms) (<= 1 timeout-ms 300000)))
                      "invalid standalone task deadline")
        state (volatile! {:waited nil :timed-out false})]
    (try
      (children/within!
        (fn [scope]
          (children/spawn! scope command (merge {:output :inherit :error :inherit} options))
          (let [deadline (when timeout-ms (+ (System/nanoTime) (* 1000000 timeout-ms)))]
            (loop [sleep-ms 1]
              (if-let [result (children/poll! scope)] result
                (do
                  (when (:reject-orphans options)
                    (b/require! (empty? (disj (children/children) (:leader (children/status scope))))
                                "controller abandoned live children"))
                  (if (and deadline (>= (System/nanoTime) deadline))
                    (do (vswap! state assoc :timed-out true)
                        (assoc (children/terminate! scope (get options :grace-ms 15000)) :timed-out true))
                    (do (Thread/sleep (long sleep-ms)) (recur (min 20 (* sleep-ms 2))))))))))
        (assoc (select-keys options [:grace-ms :on-shutdown]) :on-exit #(vswap! state assoc :waited %)))
      (catch Throwable error
        (let [{:keys [waited timed-out]} @state]
          (throw (ex-info (.getMessage error) (cond-> (ex-data error) waited (assoc :raw-exit waited)
                                              timed-out (assoc :timed-out true)) error)))))))
(defn exit-code [result]
  (let [raw (:raw-exit-code result)] (if (:timed-out result) 124 (if (neg? raw) (- 128 raw) raw))))
(defn -main
  "Own one complete concurrent controller, rejecting abandoned children immediately."
  [& command]
  (try (System/exit (exit-code (run! (vec command) {:reject-orphans true})))
       (catch Throwable error
         (.println System/err (str "verification driver failed: " (.getMessage error)))
         (let [raw (:raw-exit (ex-data error)) code (when raw (exit-code raw))]
           (System/exit (if (and code (not (zero? code))) code 1))))))
