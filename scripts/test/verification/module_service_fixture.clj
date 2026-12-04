(ns module-service-fixture
  "A live source compiler whose worker/controller is killed by the outer regression."
  (:require [purelib.artifacts.bytes :as b] [purelib.json :as j] [purelib.process :as process]
            [purelib.verification.module-service :as service])
  (:import [java.lang ProcessHandle]))

(let [request (j/read-file (first *command-line-args*)) root (b/path (get request "directory")) registry (process/registry)]
  (try
    (service/with-workers! {:client (get request "client") :workers 1 :directory (.resolve root "worker-logs")}
      (fn [pool]
        (j/write-file! (.resolve root "pool.json") (assoc pool :controller (.pid (ProcessHandle/current))) false)
        (let [command ["/bin/sh" "-c" "trap 'exit 0' TERM; echo $$ > leader; /usr/bin/setsid /bin/sh -c 'echo $$ > orphan; exec sleep 60' & wait" "Crash.lean"]
              result (process/run! registry (service/command pool (.resolve root "reports") command)
                                   {:cwd root :inherit-io true :timeout-ms 120000})]
          (when-not (process/successful? result) (throw (ex-info "compiler client failed" {}))))))
    (finally (process/stop! registry))))
