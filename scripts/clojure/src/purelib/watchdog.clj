(ns purelib.watchdog
  "Finite local computation phases with cooperative expiry and a hard JVM stop after grace."
  (:require [purelib.artifacts.bytes :as b])
  (:import [java.util.concurrent Executors ThreadFactory TimeUnit]))

(set! *warn-on-reflection* true)

(defn- expire!
  "Publish expiry and deliver its interrupt before completion may clear it."
  [state interrupt]
  (locking state
    (when-not (:complete @state)
      (swap! state assoc :expired true)
      (interrupt)
      true)))
(defn- complete!
  "Finish while excluding late expiry callbacks and clear an expired phase's interrupt."
  [state]
  (locking state
    (swap! state assoc :complete true)
    (when (:expired @state) (Thread/interrupted))))

(defn within!
  "Run a local phase and pass it an expiry check for atomic publication boundaries.

  Expiry interrupts the caller. A caller that cannot unwind within grace is
  halted with exit 124; callers own native subprocesses through their separate
  process registry. Aggregate guarded builds remain outside this local phase."
  [timeout-ms grace-ms f]
  (b/require! (and (integer? timeout-ms) (<= 1 timeout-ms 300000)
                   (integer? grace-ms) (<= 1 grace-ms 15000)) "invalid local computation watchdog")
  (let [caller (Thread/currentThread) state (atom {:expired false :complete false})
        deadline (+ (System/nanoTime) (* timeout-ms 1000000))
        scheduler (Executors/newScheduledThreadPool 2
                    (reify ThreadFactory
                      (newThread [_ task] (doto (Thread. task "purelib-local-watchdog") (.setDaemon true)))))
        check! #(locking state
                  (when (or (:expired @state) (>= (System/nanoTime) deadline))
                    (swap! state assoc :expired true) (throw (ex-info "local computation exceeded watchdog" {:watchdog true}))))
        interrupt (.schedule scheduler ^Runnable (fn [] (when (expire! state #(.interrupt caller))
                                                          (.println System/err "local computation watchdog expired; interrupting before the hard-stop grace")))
                             (long timeout-ms) TimeUnit/MILLISECONDS)
        kill (.schedule scheduler ^Runnable (fn [] (locking state (when-not (:complete @state) (.halt (Runtime/getRuntime) 124))))
                        (long (+ timeout-ms grace-ms)) TimeUnit/MILLISECONDS)]
    (try
      (let [result (f check!)] (check!) result)
      (catch Throwable error (check!) (throw error))
      (finally (complete! state) (.cancel interrupt false) (.cancel kill false) (.shutdownNow scheduler)))))
