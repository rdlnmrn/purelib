(ns module-service-test
  "Exercise a whole scoped pool through independent descriptor clients."
  (:require [clojure.test :refer [deftest is run-tests]] [purelib.artifacts.bytes :as b] [purelib.json :as j] [purelib.jvm :as jvm] [purelib.kernel.inputs :as kernel]
            [purelib.process :as process] [purelib.resources :as resources]
            [purelib.verification.inputs :as inputs] [purelib.verification.module-service :as service])
  (:import [java.nio.file Files]))

(def request (j/read-file (first *command-line-args*)))
(def root (b/path (get request "directory")))
(deftest compiler-and-jvm-reservations-limit-admission-without-binding-pool-addresses
  (is (= 6 (:workers (service/budget {} 16 (* 16 resources/gib)))))
  (is (= 2 (:workers (service/budget {"LEAN_NUM_THREADS" "2"} 16 (* 16 resources/gib)))))
  (is (= 2 (:workers (service/budget {} 2 (* 16 resources/gib)))))
  (is (= 1 (:workers (service/budget {} 16 (* 5 resources/gib)))))
  (is (= 1 (:workers (service/budget {} 16 (* 4 resources/gib)))))
  (is (thrown-with-msg? Exception #"insufficient memory" (service/budget {} 16 (* 3 resources/gib))))
  (is (= {"CCL_MODULE_TIMEOUT_SECONDS" "120"}
         (apply dissoc (inputs/execution-environment {"CCL_MODULE_DIRECTORY" "/tmp/scoped-pool" "CCL_MODULE_WORKERS" "2"
                                                     "CCL_MODULE_TIMEOUT_SECONDS" "120"}) inputs/volatile-environment)))
  (is (= "/tmp/scoped-pool" (get (inputs/execution-environment {"CCL_MODULE_DIRECTORY" "/tmp/scoped-pool"}) "CCL_MODULE_DIRECTORY"))))
(deftest scoped-workers-serve-the-independent-client-suite-and-all-exit
  (let [registry (process/registry) retained (volatile! nil) sockets (volatile! nil)]
    (try
      (service/with-workers! {:client (get request "client") :workers 2 :directory (.resolve root "worker-logs")}
        (fn [pool]
          (vreset! retained (:pids pool)) (vreset! sockets (:directory pool))
          (j/write-file! (.resolve root "pool.json") (assoc pool :reports (str (.resolve root "reports"))) false)
          (let [result (process/run! registry (jvm/command {:heap-mib 512 :cores 2} [(str (.resolve (kernel/repository) "scripts/test/verification/module_service_client.clj")) (str (.resolve root "pool.json"))])
                                    {:cwd (get request "repo") :environment (into {} (System/getenv))
                                     :inherit-io true :timeout-ms 240000})]
            (is (process/successful? result)))))
      (is (= 2 (count @retained)))
      (is (every? #(not (Files/exists (b/path (str "/proc/" %)) b/no-links)) @retained))
      (is (not (Files/exists (b/path @sockets) b/no-links)))
      (finally (process/stop! registry)))))

(let [result (run-tests 'module-service-test)]
  (shutdown-agents)
  (System/exit (if (zero? (+ (:fail result) (:error result))) 0 1)))
