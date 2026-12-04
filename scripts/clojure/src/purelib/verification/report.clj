(ns purelib.verification.report
  "Serialized durable progress reports which retain interruption before JVM shutdown."
  (:require [purelib.verification.checkpoints :as checkpoints]))

(set! *warn-on-reflection* true)

(defn publish! [path state update-report]
  (let [interrupted? (Thread/interrupted)]
    (try
      (locking state (checkpoints/write! path (swap! state update-report)))
      (finally (when interrupted? (.interrupt (Thread/currentThread)))))))
(defn with-shutdown!
  "Record cancellation outside stage execution as well as during owned worker cleanup."
  ([path state f] (with-shutdown! path state (fn [_]) f))
  ([path state on-shutdown f]
  (let [caller (Thread/currentThread)
        hook (Thread. (fn []
                        (locking state
                          (when (#{"running" "preparing"} (get @state "status"))
                            (.interrupt caller)
                            (publish! path state #(assoc % "status" "interrupted"))
                            (on-shutdown @state)))) "completion-report-shutdown")]
    (.addShutdownHook (Runtime/getRuntime) hook)
    (try (f)
         (finally (try (.removeShutdownHook (Runtime/getRuntime) hook) (catch IllegalStateException _ nil)))))))
