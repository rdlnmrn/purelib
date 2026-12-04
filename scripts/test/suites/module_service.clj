(ns purelib.test.module-service
  "Worker/controller death must fail the native client and reap retained compiler descendants."
  (:require [clojure.test :refer [deftest is]] [clojure.string :as str] [purelib.testing :as t]
            [purelib.jvm :as jvm] [purelib.json :as j] [purelib.artifacts.bytes :as b] [purelib.procfs :as procfs]
            [purelib.verification.descriptors :as descriptors] [purelib.verification.linux :as linux])
  (:import [java.nio.file Files] [java.util.concurrent TimeUnit Executors Callable]
           [java.nio.channels SocketChannel] [java.net StandardProtocolFamily UnixDomainSocketAddress]
           [java.lang.foreign ValueLayout]))

(defn- await! [predicate message]
  (let [deadline (+ (System/nanoTime) 60000000000)]
    (loop [] (when-not (predicate) (b/require! (< (System/nanoTime) deadline) message) (Thread/sleep 10) (recur)))))
(defn- crash! [victim]
  (t/with-temp [root "module-service-crash-"]
    (let [client (.resolve root "module-client") request (.resolve root "request.json") pids (volatile! nil) abandoned (volatile! nil)]
      (t/exec! ["cc" "-std=c11" "-O2" "-Wall" "-Wextra" "-Werror"
                (str (.resolve (t/root) "scripts/verification/module_client.c")) "-o" client] {:timeout-ms 120000})
      (j/write-file! request {"directory" (str root) "client" (str client)} false)
      (let [child (jvm/command {:heap-mib 512} [(str (.resolve (t/root) "scripts/test/verification/module_service_fixture.clj")) (str request)])
            command (jvm/command {:heap-mib 256} (into ["-m" "purelib.verification.driver"] child))]
        (t/with-child! command {:output (.resolve root "console.log")
                               ;; Observe before the outer test supervisor's fallback cleanup.
                               :on-exit (fn [_] (vreset! abandoned (filterv #(some? (procfs/stat %)) @pids)))}
          (fn [_ task]
            (await! #(every? (fn [name] (let [file (.resolve root name)] (and (Files/isRegularFile file b/no-links) (pos? (Files/size file)))))
                            ["pool.json" "leader" "orphan"]) "live compiler fixture did not become ready")
            (let [pool (j/read-file (.resolve root "pool.json")) compiler-pids (mapv #(parse-long (str/trim (b/read-text (.resolve root %)))) ["leader" "orphan"])]
              (vreset! pids (into [(get pool "controller")] (concat (get pool "pids") compiler-pids)))
              (t/exec! ["kill" "-KILL" (str (if (= victim :worker) (first (get pool "pids")) (get pool "controller")))])
              (is (not (zero? (:raw-exit-code (.get task 30 TimeUnit/SECONDS)))))
              (is (= [] @abandoned) "the production guardian reaps workers and compilers before its owning wait")
              (doseq [pid @pids] (is (nil? (procfs/stat pid))))
              (with-open [files (Files/newDirectoryStream (.resolve root "reports") "*.json")]
                (let [receipts (mapv j/read-file (iterator-seq (.iterator files)))]
                  (is (every? #(not= 0 (get % "exit_code")) receipts))
                  (when (= victim :controller)
                    (is (= 1 (count receipts)))
                    (is (true? (get (first receipts) "interrupted")))))))))))))

(deftest ^{:memory-gib 4} worker-kill-fails-and-guardian-reaps-compiler-orphans
  (crash! :worker))

(deftest ^{:memory-gib 4} controller-kill-fails-and-guardian-reaps-workers-and-compilers
  (crash! :controller))

(deftest full-worker-queue-cannot-hide-an-idle-worker
  (t/with-temp [root "module-admission-"]
    (let [client (.resolve root "module-client") busy (descriptors/listener! (.resolve root "0.sock"))
          ready (descriptors/listener! (.resolve root "1.sock"))
          listen (linux/bind "listen" ValueLayout/JAVA_INT [ValueLayout/JAVA_INT ValueLayout/JAVA_INT])]
      (try
        (t/exec! ["cc" "-std=c11" "-O2" "-Wall" "-Wextra" "-Werror"
                  (str (.resolve (t/root) "scripts/verification/module_client.c")) "-o" client] {:timeout-ms 120000})
        (is (= 0 (first (linux/call listen [(int busy) (int 0)]))))
        (with-open [queued (SocketChannel/open StandardProtocolFamily/UNIX)
                    executor (Executors/newSingleThreadExecutor)]
          (.connect queued (UnixDomainSocketAddress/of (.resolve root "0.sock")))
          (let [response (.submit executor ^Callable
                           (fn []
                             (let [deadline (+ (System/nanoTime) 5000000000)
                                   fd (loop [] (or (descriptors/accept! ready)
                                                   (do (b/require! (< (System/nanoTime) deadline) "client did not reach the idle worker")
                                                       (Thread/sleep 5) (recur))))]
                               (try
                                 (descriptors/write! fd (byte-array [82]))
                                 (let [request (descriptors/receive! fd)]
                                   (try (descriptors/reply! fd 0) (:command request)
                                        (finally (descriptors/close-descriptors! (:descriptors request)))))
                                 (finally (linux/close! fd))))))
                result (t/run! [client root "2" (.resolve root "reports") "/bin/true" "Fixture.lean"] {:timeout-ms 3000})]
            (is (= 0 (:raw-exit-code result)) (:out result))
            (is (= ["/bin/true" "Fixture.lean"] (.get response 10 TimeUnit/SECONDS)))))
        (finally (linux/close! ready) (linux/close! busy))))))
