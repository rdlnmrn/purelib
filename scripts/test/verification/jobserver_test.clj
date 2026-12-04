(ns jobserver-test
  (:require [clojure.test :refer [deftest is run-tests]]
            [clojure.string :as str]
            [purelib.artifacts.bytes :as b]
            [purelib.jobserver :as jobserver]
            [purelib.kernel.inputs :as kernel-inputs]
            [purelib.verification.pool :as pool])
  (:import [java.io File RandomAccessFile]
           [java.nio.file Files Path FileVisitOption]
           [java.util.concurrent Executors Callable Future]))

(defn temporary [f]
  (let [root (Files/createTempDirectory "verification-jobserver-" (make-array java.nio.file.attribute.FileAttribute 0))]
    (try (f root)
         (finally
           (with-open [paths (Files/walk root (make-array FileVisitOption 0))]
             (doseq [path (reverse (sort (iterator-seq (.iterator paths))))]
               (Files/deleteIfExists path)))))))

(defn with-fifo [n f]
  (temporary
    (fn [^Path root]
      (let [fifo (.resolve root "fifo")
            mk (.waitFor (.start (ProcessBuilder. ^java.util.List ["/usr/bin/mkfifo" "-m" "600" (str fifo)])))]
        (b/require! (zero? mk) "mkfifo failed")
        (with-open [keeper (RandomAccessFile. (.toFile fifo) "rw")]
          (.write keeper (byte-array n (byte \+)))
          (f root fifo))))))

(defn supervisor-binary [^Path root]
  (let [env-bin (when-let [sysroot (System/getenv "LEAN_SYSROOT")]
                  (let [p (.resolve (b/path sysroot) "bin/purelib-supervise")]
                    (when (Files/isExecutable p) p)))]
    (or env-bin
        (let [repo (kernel-inputs/repository)
              src (.resolve repo "scripts/verification/supervise.c")
              out (.resolve root "purelib-supervise")
              p (.start (ProcessBuilder. ^java.util.List
                          ["gcc" "-std=c11" "-O2" "-Wall" "-Wextra" "-Werror" (str src) "-o" (str out)]))
              code (.waitFor p)]
          (b/require! (zero? code) "failed to compile supervise.c for jobserver test")
          out))))

(defn exec-code [cmd]
  (let [pb (doto (ProcessBuilder. ^java.util.List (mapv str cmd))
             (.redirectError (File. "/dev/null"))
             (.redirectOutput (File. "/dev/null")))]
    (.waitFor (.start pb))))

(defn max-concurrency [events-text]
  (let [lines (remove str/blank? (str/split-lines events-text))]
    (reduce (fn [[cur peak] line]
              (let [next (case line "+" (inc cur) "-" (dec cur))]
                [next (max peak next)]))
            [0 0] lines)))

(defn count-tokens [fifo]
  (let [js (jobserver/open (str fifo))]
    (try
      (let [n (jobserver/try-acquire! js 64)]
        (jobserver/release! js n)
        n)
      (finally (jobserver/close! js)))))

(deftest tokens-cap-cross-process-concurrency-and-conserve-all-slots
  (with-fifo 2
    (fn [^Path root ^Path fifo]
      (let [sup (supervisor-binary root)
            events (.resolve root "events.log")
            lock (.resolve root "events.lock")
            script (str "/usr/bin/flock " lock " /bin/sh -c 'echo + >> " events "'; "
                        "/bin/sleep 0.06; "
                        "/usr/bin/flock " lock " /bin/sh -c 'echo - >> " events "'")
            pool (Executors/newFixedThreadPool 6)
            js (jobserver/open (str fifo))]
        (try
          (let [tasks (concat
                        (for [_ (range 3)]
                          (.submit pool ^Callable
                            (fn [] (exec-code [sup "--timeout" "10" "--jobserver" (str fifo) "--" "/bin/sh" "-c" script]))))
                        (for [_ (range 3)]
                          (.submit pool ^Callable
                            (fn [] (jobserver/with-slot js #(exec-code ["/bin/sh" "-c" script]))))))
                codes (mapv #(.get ^Future %) tasks)
                [final peak] (max-concurrency (b/read-text events))]
            (is (every? zero? codes) (pr-str codes))
            (is (= 0 final))
            (is (<= 1 peak 2) (str "expected peak concurrency in [1, 2], got " peak))
            (is (= 2 (count-tokens fifo))))
          (finally
            (jobserver/close! js)
            (.shutdownNow pool)))))))

(deftest burst-acquire-is-deadlock-free-and-releases-on-exception
  (with-fifo 4
    (fn [_ ^Path fifo]
      (let [js (jobserver/open (str fifo))]
        (try
          (is (= 1 (jobserver/acquire! js)))
          (is (= 1 (jobserver/acquire! js)))
          (let [seen (atom nil)]
            (is (thrown-with-msg? clojure.lang.ExceptionInfo #"boom"
                  (jobserver/with-slots js 8
                    (fn [k]
                      (reset! seen k)
                      (is (= 0 (jobserver/try-acquire! js 2)))
                      (throw (ex-info "boom" {}))))))
            (is (= 2 @seen)))
          (is (= 2 (count-tokens fifo)))
          (jobserver/release! js 2)
          (is (= 4 (count-tokens fifo)))
          (finally (jobserver/close! js)))))))

(deftest supervisor-returns-tokens-on-failure-and-timeout
  (with-fifo 1
    (fn [^Path root ^Path fifo]
      (let [sup (supervisor-binary root)]
        (is (= 7 (exec-code [sup "--timeout" "5" "--jobserver" (str fifo) "--" "/bin/sh" "-c" "exit 7"])))
        (is (= 1 (count-tokens fifo)))
        (is (= 124 (exec-code [sup "--timeout" "0.1" "--jobserver" (str fifo) "--" "/bin/sleep" "30"])))
        (is (= 1 (count-tokens fifo)))))))

(deftest supervisor-watchdog-excludes-jobserver-wait-time
  (with-fifo 1
    (fn [^Path root ^Path fifo]
      (let [sup (supervisor-binary root)
            js (jobserver/open (str fifo))]
        (try
          (is (= 1 (jobserver/acquire! js)))
          (let [proc (.start (doto (ProcessBuilder. ^java.util.List
                                     [(str sup) "--timeout" "0.2" "--jobserver" (str fifo) "--" "/bin/true"])
                               (.redirectError (File. "/dev/null"))
                               (.redirectOutput (File. "/dev/null"))))]
            (Thread/sleep 300)
            (jobserver/release! js 1)
            (is (= 0 (.waitFor proc))))
          (is (= 1 (count-tokens fifo)))
          (finally (jobserver/close! js)))))))

(deftest pool-respects-jobserver-slot-cap-and-returns-tokens
  (with-fifo 1
    (fn [^Path root ^Path fifo]
      (let [events (.resolve root "events.log")
            lock (.resolve root "events.lock")
            script (str "/usr/bin/flock " lock " /bin/sh -c 'echo + >> " events "'; "
                        "/bin/sleep 0.06; "
                        "/usr/bin/flock " lock " /bin/sh -c 'echo - >> " events "'")
            mib (* 1024 1024)
            jobs (mapv (fn [n] {:name n :command ["/bin/sh" "-c" script] :cost (* 64 mib)}) ["a" "b" "c"])
            orig-open jobserver/open
            report (with-redefs [jobserver/open (fn ([] (orig-open (str fifo))) ([p] (orig-open p)))]
                     (pool/run! jobs (.resolve root "run-ok")
                                {:root root :workers 2 :memory (* 2048 mib) :grace-ms 200}))
            [final peak] (max-concurrency (b/read-text events))]
        (is (= "passed" (get report "status")) (pr-str report))
        (is (= 1 (get report "peak_workers")))
        (is (= 0 final))
        (is (= 1 peak))
        (is (= 1 (count-tokens fifo)))
        (let [fail-report (with-redefs [jobserver/open (fn ([] (orig-open (str fifo))) ([p] (orig-open p)))]
                            (pool/run! [{:name "fail" :command ["/bin/sh" "-c" "exit 5"] :cost (* 64 mib)}]
                                       (.resolve root "run-fail")
                                       {:root root :workers 2 :memory (* 2048 mib) :grace-ms 200}))]
          (is (= "failed" (get fail-report "status")))
          (is (= 1 (count-tokens fifo))))))))

(when-not (some-> (resolve (quote purelib.testing/*in-process*)) deref)
  (let [result (run-tests 'jobserver-test)]
    (shutdown-agents)
    (System/exit (if (zero? (+ (:fail result) (:error result))) 0 1))))
