(ns stage-test
  (:require [clojure.test :refer [deftest is run-tests]] [clojure.string :as str] [clojure.data.json :as json]
            [purelib.artifacts.bytes :as b] [purelib.json :as j] [purelib.procfs :as procfs]
            [purelib.verification.stage :as stage] [purelib.verification.children :as children]
            [purelib.verification.pipe :as pipe])
  (:import [java.io ByteArrayOutputStream OutputStream IOException] [java.nio.file Files Path]))

(defn temporary [f]
  (let [root (Files/createTempDirectory "verification-stage-" (make-array java.nio.file.attribute.FileAttribute 0))]
    (try (f root)
         (finally
           (with-open [paths (Files/walk root (make-array java.nio.file.FileVisitOption 0))]
             (doseq [path (reverse (sort (iterator-seq (.iterator paths))))] (Files/deleteIfExists path)))))))
(defn run-stage [root command options]
  (stage/run! "fixture" ["/bin/sh" "-c" command]
              (merge {:cwd root :directory root :output-stream (ByteArrayOutputStream.) :progress-ms 25 :grace-ms 80} options)))
(defn receipt [root] (j/read-file (.resolve ^Path root "fixture-exit.json")))

(deftest real-ordered-output-and-raw-failure
  (temporary
    (fn [root]
      (let [output (ByteArrayOutputStream.) result (run-stage root "printf 'α\\r\\n'; printf 'β\\r\\n' >&2; exit 7" {:output-stream output})]
        (is (= 7 (get result "exit_code"))) (is (= 7 (get result "raw_exit_code")))
        (is (= "α\r\nβ\r\n" (b/read-text (.resolve root "fixture.log"))))
        (is (str/includes? (.toString output "UTF-8") "α\r\nβ\r\n"))
        (is (= {"raw_exit_code" 7} (receipt root)))
        (is (empty? (get result "errors"))) (is (false? (get result "timed_out")))))))
(deftest quiet-partial-and-closed-output-keep-live-progress
  (temporary
    (fn [root]
      (doseq [[command expected] [["sleep .12" ""] ["printf partial; sleep .12; printf ' done'" "partial done"]
                                 ["exec 1>&- 2>&-; sleep .12" ""]]]
        (let [output (ByteArrayOutputStream.) result (run-stage root command {:output-stream output})
              console (.toString output "UTF-8")]
          (is (= 0 (get result "exit_code")))
          (is (= expected (b/read-text (.resolve root "fixture.log"))))
          (is (str/includes? console "still running (")) (is (str/includes? console "since last output)"))
          (is (< (.indexOf console "still running (") (.lastIndexOf console "] passed"))))))))
(deftest pipe-backpressure-retains-the-complete-binary-output
  (temporary
    (fn [root]
      (let [result (run-stage root "/usr/bin/head -c 262144 /dev/zero" {})
            content (Files/readAllBytes (.resolve root "fixture.log"))]
        (is (= 0 (get result "exit_code"))) (is (= 262144 (alength content)))
        (is (every? zero? content)) (is (empty? (children/children)))))))
(deftest continuous-output-does-not-starve-the-watchdog
  (temporary
    (fn [root]
      (let [result (run-stage root "trap 'exit 0' TERM; while :; do printf 'watchdog-output\\n'; done" {:timeout-ms 120})]
        (is (= 124 (get result "exit_code"))) (is (true? (get result "timed_out")))
        (is (< (get result "seconds") 2.0)) (is (pos? (Files/size (.resolve root "fixture.log"))))
        (is (empty? (children/children)))))))
(deftest timeout-keeps-zero-exit-and-kills-signal-resistant-work
  (temporary
    (fn [root]
      (doseq [[command expected] [["trap 'kill $bg 2>/dev/null; wait $bg 2>/dev/null; exit 0' TERM; echo $$ > leader.pid.tmp && mv leader.pid.tmp leader.pid; sleep 30 & bg=$!; wait" 0]
                                 ["trap '' TERM; echo $$ > leader.pid.tmp && mv leader.pid.tmp leader.pid; exec /bin/sleep 30" -9]]]
        (Files/deleteIfExists (.resolve root "leader.pid"))
        (let [result (run-stage root command {:timeout-ms 250 :grace-ms 250})
              pid (Long/parseLong (str/trim (b/read-text (.resolve root "leader.pid"))))]
          (is (= 124 (get result "exit_code"))) (is (true? (get result "timed_out")))
          (is (= expected (get result "raw_exit_code"))) (is (= {"raw_exit_code" expected} (receipt root)))
          (is (nil? (procfs/stat pid))) (is (empty? (children/children))))))))
(deftest early-parent-exit-cannot-certify-a-detached-live-child
  (temporary
    (fn [root]
      (let [result (run-stage root "/usr/bin/setsid /bin/sh -c 'trap \"\" TERM; echo $$ > child.pid.tmp && mv child.pid.tmp child.pid; exec /bin/sleep 30' & while [ ! -f child.pid ]; do sleep .01; done; exit 0" {})
            pid (Long/parseLong (str/trim (b/read-text (.resolve root "child.pid"))))]
        (is (= 1 (get result "exit_code"))) (is (= 0 (get result "raw_exit_code")))
        (is (some #(str/includes? % "still owns live descendants") (get result "errors")))
        (is (= {"raw_exit_code" 0} (receipt root)))
        (is (nil? (procfs/stat pid))) (is (empty? (children/children)))))))
(deftest receipt-failure-retains-raw-exit-and-fails
  (temporary
    (fn [root]
      (let [result (with-redefs [j/write-file! (fn [& _] (throw (IOException. "receipt failure")))]
                     (run-stage root "exit 0" {}))]
        (is (= 1 (get result "exit_code"))) (is (= 0 (get result "raw_exit_code")))
        (is (some #(str/includes? % "receipt failure") (get result "errors")))
        (is (empty? (children/children)))))))
(deftest actual-log-write-failure-cannot-be-hidden-by-a-zero-child-exit
  (temporary
    (fn [root]
      (Files/createSymbolicLink (.resolve root "fixture.log") (b/path "/dev/full") (make-array java.nio.file.attribute.FileAttribute 0))
      (let [result (run-stage root "printf 'must persist'; exit 0" {})]
        (is (= 1 (get result "exit_code"))) (is (= 0 (get result "raw_exit_code")))
        (is (some #(str/includes? % "No space left") (get result "errors")))
        (is (= {"raw_exit_code" 0} (receipt root))) (is (empty? (children/children)))))))
(deftest log-and-receipt-errors-are-both-retained
  (temporary
    (fn [root]
      (Files/createSymbolicLink (.resolve root "fixture.log") (b/path "/dev/full") (make-array java.nio.file.attribute.FileAttribute 0))
      (let [result (with-redefs [j/write-file! (fn [& _] (throw (IOException. "receipt failure")))]
                     (run-stage root "printf 'must persist'; exit 0" {}))]
        (is (= 1 (get result "exit_code"))) (is (= 0 (get result "raw_exit_code")))
        (is (some #(str/includes? % "No space left") (get result "errors")))
        (is (some #(str/includes? % "receipt failure") (get result "errors")))
        (is (empty? (children/children)))))))
(deftest raw-exit-precedes-failing-cleanup-metadata
  (temporary
    (fn [root]
      (let [read-stat procfs/stat write-json j/write-file! spawn children/spawn! fail-next? (atom false) observed (atom [])
            result (with-redefs [procfs/stat (fn [pid]
                                              (if (compare-and-set! fail-next? true false)
                                                (do (swap! observed conj :metadata) (throw (IOException. "cleanup metadata failure")))
                                                (read-stat pid)))
                                children/spawn! (fn [& args]
                                                  (let [pid (apply spawn args) deadline (+ (System/nanoTime) 5000000000)]
                                                    ;; The root exits before its first owning wait.
                                                    ;; Arm failure for the next supervisor metadata read.
                                                    (loop []
                                                      (when-not (= "Z" (:state (read-stat pid)))
                                                        (b/require! (< (System/nanoTime) deadline) "fixture leader did not exit")
                                                        (Thread/sleep 1) (recur)))
                                                    (reset! fail-next? true) pid))
                                j/write-file! (fn [& args]
                                                (let [result (apply write-json args)]
                                                  (swap! observed conj :raw-exit) result))]
                     (run-stage root "exit 0" {}))]
        (is (= [:raw-exit :metadata] @observed))
        (is (= 1 (get result "exit_code"))) (is (= 0 (get result "raw_exit_code")))
        (is (= {"raw_exit_code" 0} (receipt root)))
        (is (some #(str/includes? % "cleanup metadata failure") (get result "errors")))
        (is (empty? (children/children)))))))
(defn failing-stream [^Path ready-file interrupt?]
  (proxy [OutputStream] []
    (write
      ([value])
      ([data offset size]
        (when (Files/exists ready-file b/no-links)
          (if interrupt? (.interrupt (Thread/currentThread)) (throw (IOException. "console failure"))))))))
(deftest console-and-progress-failures-still-stop-and-reap
  (temporary
    (fn [root]
      (let [ready (.resolve root "leader.pid")]
        (doseq [prefix ["printf actual-output; " ""]]
          (Files/deleteIfExists ready)
          (let [result (run-stage root (str "trap 'kill $bg 2>/dev/null; wait $bg 2>/dev/null; exit 0' TERM; "
                                            "echo $$ > leader.pid.tmp && mv leader.pid.tmp leader.pid; "
                                            prefix "sleep 30 & bg=$!; wait")
                                  {:output-stream (failing-stream ready false) :grace-ms 250})
                pid (Long/parseLong (str/trim (b/read-text ready)))]
            (is (= 1 (get result "exit_code"))) (is (= 0 (get result "raw_exit_code")))
            (is (some #(str/includes? % "console failure") (get result "errors")))
            (is (= {"raw_exit_code" 0} (receipt root)))
            (is (nil? (procfs/stat pid))) (is (empty? (children/children)))))))))
(deftest thread-interruption-is-an-explicit-failure-after-cleanup
  (temporary
    (fn [root]
      (let [ready (.resolve root "leader.pid")]
        (try
          (let [result (run-stage root (str "trap 'kill $bg 2>/dev/null; wait $bg 2>/dev/null; exit 0' TERM; "
                                            "echo $$ > leader.pid.tmp && mv leader.pid.tmp leader.pid; "
                                            "sleep 30 & bg=$!; wait")
                                  {:output-stream (failing-stream ready true) :grace-ms 250})
                interrupted? (Thread/interrupted)]
            (is (= 130 (get result "exit_code"))) (is (true? (get result "interrupted"))) (is interrupted?)
            (is (= 0 (get result "raw_exit_code"))) (is (= {"raw_exit_code" 0} (receipt root)))
            (is (empty? (children/children))))
          (finally (Thread/interrupted)))))))
(deftest pending-interruption-prevents-the-next-stage-from-starting
  (temporary
    (fn [root]
      (try
        (.interrupt (Thread/currentThread))
        (let [result (run-stage root "touch UNEXPECTED" {}) interrupted? (Thread/interrupted)]
          (is (= 130 (get result "exit_code"))) (is (true? (get result "interrupted"))) (is interrupted?)
          (is (nil? (get result "raw_exit_code"))) (is (not (Files/exists (.resolve root "UNEXPECTED") b/no-links)))
          (is (empty? (children/children))))
        (finally (Thread/interrupted))))))
(deftest bounded-leaves-and-recognized-aggregates
  (temporary
    (fn [root]
      (doseq [budget [nil 0 -1 300001]]
        (is (thrown-with-msg? Exception #"invalid verification stage" (run-stage root "exit 0" {:timeout-ms budget}))))
      (let [result (stage/run! "build" ["/bin/sleep" ".08"] {:directory root :output-stream (ByteArrayOutputStream.) :grace-ms 80 :progress-ms 25})]
        (is (= 0 (get result "exit_code"))) (is (nil? (get result "wall_timeout_seconds")))))))
(deftest unrelated-children-are-never-claimed
  (temporary
    (fn [root]
      (let [^Process unrelated (.start (ProcessBuilder. ^java.util.List ["/bin/sleep" "30"]))]
        (try
          (let [result (run-stage root "touch UNEXPECTED" {})]
            (is (= 1 (get result "exit_code"))) (is (nil? (get result "raw_exit_code")))
            (is (.isAlive unrelated)) (is (not (Files/exists (.resolve root "UNEXPECTED") b/no-links))))
          (finally (.destroyForcibly unrelated) (.waitFor unrelated)))))))
(defn fd-count []
  (with-open [entries (Files/newDirectoryStream (b/path "/proc/self/fd"))]
    (count (iterator-seq (.iterator entries)))))
(deftest repeated-stages-and-idempotent-pipe-close-retain-no-descriptors
  (temporary
    (fn [root]
      (run-stage root "printf warmup" {})
      (let [baseline (fd-count)]
        (doseq [_ (range 5)]
          (is (= 0 (get (run-stage root "printf retained" {}) "exit_code")))
          (is (= baseline (fd-count))))
        (let [p (pipe/open!)]
          (pipe/close-write! p) (is (= :eof (pipe/read! p (byte-array 16))))
          (.close p) (.close p) (is (= baseline (fd-count))))))))

(deftest lifecycle-callbacks-observe-spawn-before-poll-and-failure-cleans-up
  (temporary
    (fn [root]
      (let [seen (atom [])
            result (run-stage root "sleep .03; printf callback"
                     {:on-spawn #(do (is (some? (procfs/stat %))) (swap! seen conj %))
                      :on-poll #(when (= 1 (count @seen)) (swap! seen conj :polled))})]
        (is (= 0 (get result "exit_code")))
        (is (integer? (first @seen))) (is (= :polled (second @seen)))
        (is (nil? (procfs/stat (first @seen)))))
      (let [leader (atom nil)
            result (run-stage root "exec /bin/sleep 30"
                     {:on-spawn #(do (reset! leader %) (throw (IOException. "spawn observer failed")))})]
        (is (= 1 (get result "exit_code")))
        (is (some #(str/includes? % "spawn observer failed") (get result "errors")))
        (is (some? @leader)) (is (nil? (procfs/stat @leader)))
        (is (integer? (get result "raw_exit_code")))))))

(deftest duplex-replies-observe-flushed-child-bytes-without-console-metadata
  (temporary
    (fn [root]
      (with-open [input (pipe/input!)]
        (let [seen (ByteArrayOutputStream.) state (atom {:replied false :eof 0})
              result (run-stage root "printf 'request\\n'; IFS= read -r reply; [ \"$reply\" = response ] || exit 9; printf 'accepted\\000'"
                       {:input-pipe input :timeout-ms 2000
                        :on-output (fn [buffer size]
                                     (.write seen ^bytes buffer 0 (int size))
                                     (is (= (seq (.toByteArray seen))
                                            (seq (Files/readAllBytes (.resolve root "fixture.log")))))
                                     (when (and (not (:replied @state)) (str/includes? (.toString seen "UTF-8") "request\n"))
                                       (swap! state assoc :replied true)
                                       (pipe/write! input (.getBytes "response\n" "UTF-8"))))
                        :on-eof #(do (swap! state update :eof inc) (pipe/close-write! input))})]
          (is (= 0 (get result "exit_code") (get result "raw_exit_code")))
          (is (= "request\naccepted\u0000" (.toString seen "UTF-8")))
          (is (= {:replied true :eof 1} @state)) (is (true? (get result "children_reaped")))
          (is (empty? (children/children))))))))
(deftest live-stdout-eof-closes-duplex-input-before-the-child-exits
  (temporary
    (fn [root]
      (with-open [input (pipe/input!)]
        (let [eofs (atom 0)
              result (run-stage root "printf ready; exec 1>&- 2>&-; /usr/bin/tee stdin.txt >/dev/null; test ! -s stdin.txt"
                       {:input-pipe input :timeout-ms 2000
                        :on-eof #(do (swap! eofs inc) (pipe/close-write! input))})]
          (is (= 0 (get result "exit_code") (get result "raw_exit_code")))
          (is (= 1 @eofs)) (is (= "ready" (b/read-text (.resolve root "fixture.log"))))
          (is (zero? (Files/size (.resolve root "stdin.txt"))))
          (is (empty? (children/children))))))))
(deftest duplex-callback-failures-retain-the-raw-wait-and-reap-the-child
  (temporary
    (fn [root]
      (doseq [at [:output :eof]]
        (with-open [input (pipe/input!)]
          (let [calls (atom 0)
                result (run-stage root "trap 'exit 0' TERM; printf request; exec 1>&- 2>&-; while :; do sleep .01; done"
                         (merge {:input-pipe input :timeout-ms 2000}
                                (if (= at :output)
                                  {:on-output (fn [_ _] (swap! calls inc) (throw (IOException. "duplex callback failure")))}
                                  {:on-eof #(do (swap! calls inc) (throw (IOException. "duplex callback failure")))})))]
            (is (= 1 (get result "exit_code"))) (is (= 0 (get result "raw_exit_code")))
            (is (= 1 @calls)) (is (= {"raw_exit_code" 0} (receipt root)))
            (is (true? (get result "children_reaped")))
            (is (some #(str/includes? % "duplex callback failure") (get result "errors")))
            (is (= "request" (b/read-text (.resolve root "fixture.log"))))
            (is (empty? (children/children)))))))))
(deftest full-input-pipes-cannot-block-a-supervisor-callback
  (let [baseline (fd-count)]
    (with-open [input (pipe/input!)]
      (is (thrown-with-msg? Exception #"complete verification input reply"
                           (loop [] (pipe/write! input (byte-array 4096)) (recur)))))
    (is (= baseline (fd-count)))))

(cond
  (= "--metadata-failure" (first *command-line-args*))
  (let [[_ folder] *command-line-args* root (b/path folder) spawn children/spawn! read-stat procfs/stat armed (atom false)
        result (with-redefs [procfs/stat (fn [pid] (if @armed (throw (IOException. "persistent procfs failure")) (read-stat pid)))
                            children/spawn! (fn [& args]
                                              (let [pid (apply spawn args) file (.resolve root "leader.pid")
                                                    deadline (+ (System/nanoTime) 5000000000)]
                                                (loop []
                                                  (when-not (and (Files/exists file b/no-links) (pos? (Files/size file)))
                                                    (b/require! (< (System/nanoTime) deadline) "fixture leader did not start")
                                                    (Thread/sleep 1) (recur)))
                                                (reset! armed true) pid))]
                 (stage/run! "metadata" ["/bin/sh" "-c" "trap '' TERM; echo $$ > leader.pid; exec /bin/sleep 30"]
                             {:cwd root :directory root :grace-ms 80 :output-stream (ByteArrayOutputStream.)}))]
    (spit (.toFile (.resolve root "returned.json")) (json/write-str result))
    (System/exit (get result "exit_code")))
  (= "--shutdown" (first *command-line-args*))
  (let [[_ folder exit-kind] *command-line-args* root (b/path folder)
        command (str "trap '" (if (= exit-kind "zero") "exit 0" "") "' TERM; echo $$ > leader.pid; "
                     "/usr/bin/setsid /bin/sh -c 'trap \"\" TERM; echo $$ > detached.pid; exec /bin/sleep 30' & "
                     "printf 'retained output\\n'; wait")
        result (stage/run! "shutdown" ["/bin/sh" "-c" command]
                           {:cwd root :directory root :grace-ms 120 :progress-ms 25})]
    (spit (.toFile (.resolve root "returned.json")) (json/write-str result))
    (System/exit (get result "exit_code")))
  :else (let [result (run-tests 'stage-test)]
    (shutdown-agents)
    (System/exit (if (zero? (+ (:fail result) (:error result))) 0 1))))
