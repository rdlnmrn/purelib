(ns verification.pool-operation
  "A reusable worker operation fixture with an actual watched child."
  (:require [purelib.verification.stage :as stage]))

(when (= "1" (System/getenv "POOL_TEST_SLOW_OPERATION_LOAD"))
  (Thread/sleep 7500))

(defonce calls (atom 0))
(defn execute! [request shutdown!]
  (assoc (stage/run! (get request "name") (get request "command")
                    {:directory (get request "directory") :cwd (get request "cwd")
                     :environment (get request "environment") :timeout-ms (get request "timeout_ms")
                     :grace-ms (get request "grace_ms") :on-shutdown shutdown!
                     :output-stream (java.io.OutputStream/nullOutputStream)})
         "operation_call" (swap! calls inc) "argument" (get-in request ["arguments" "value"])))
