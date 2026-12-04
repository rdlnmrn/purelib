(ns children-test
  (:require [clojure.test :refer [deftest is run-tests]] [clojure.string :as str]
            [purelib.artifacts.bytes :as b] [purelib.procfs :as procfs] [purelib.verification.children :as children]
            [purelib.verification.driver :as driver])
  (:import [java.nio.file Files Path]))

(defn temporary [f]
  (let [root (Files/createTempDirectory "owned-native-stage-" (make-array java.nio.file.attribute.FileAttribute 0))]
    (try (f root)
         (finally
           (with-open [paths (Files/walk root (make-array java.nio.file.FileVisitOption 0))]
             (doseq [path (reverse (sort (iterator-seq (.iterator paths))))] (Files/deleteIfExists path)))))))
(defn await-exit [scope]
  (let [deadline (+ (System/nanoTime) 5000000000)]
    (loop []
      (or (children/poll! scope)
          (do (b/require! (< (System/nanoTime) deadline) "fixture leader failed to exit") (Thread/sleep 5) (recur))))))
(defn run-stage [root command options]
  (children/within! (fn [scope]
                      (children/spawn! scope command (merge {:cwd root :output (.resolve ^Path root "output.log")} options))
                      (await-exit scope))
                    {:grace-ms 80}))
(defn gone? [pid] (nil? (procfs/stat pid)))
(defn await-file [^Path path]
  (let [deadline (+ (System/nanoTime) 5000000000)]
    (loop []
      (when-not (and (Files/exists path b/no-links) (pos? (Files/size path)))
        (b/require! (< (System/nanoTime) deadline) "fixture did not publish its child") (Thread/sleep 5) (recur)))))

(deftest exiting-process-directory-errors-do-not-abandon-live-workers
  (let [path b/path]
    (doseq [error [(java.nio.file.NoSuchFileException. "/proc/vanished/task")
                  (java.nio.file.FileSystemException. "/proc/vanished/task" nil "No such process")]]
      (with-redefs [b/path (fn [value]
                             (if (= value "/proc/123/task") (throw error) (path value)))]
        (is (= [] (procfs/child-pids 123)))))
    (with-redefs [b/path (fn [value]
                           (if (= value "/proc/123/task")
                             (throw (java.nio.file.AccessDeniedException. "/proc/123/task")) (path value)))]
      (is (thrown? java.nio.file.AccessDeniedException (procfs/child-pids 123))))))

(deftest vanished-native-thread-does-not-hide-live-children-or-read-failures
  (temporary
    (fn [root]
      (let [live (.resolve ^Path root "live") exited (.resolve ^Path root "exited") original b/path]
        (doseq [path [live exited]]
          (Files/createDirectory path (make-array java.nio.file.attribute.FileAttribute 0)))
        (spit (str (.resolve live "children")) "11 22\n")
        ;; A thread can exit after its task directory was enumerated. The actual
        ;; byte reader raises FileNotFoundException for that missing entry.
        (with-redefs [b/path (fn [value] (if (= value "/proc/self/task") root (original value)))]
          (is (= #{11 22} (children/children)))
          (with-redefs [b/read-text (fn [_] (throw (java.io.FileNotFoundException. "unreadable existing entry")))]
            (is (thrown-with-msg? java.io.FileNotFoundException #"unreadable existing entry" (children/children))))
          (with-redefs [b/read-text (fn [_] (throw (java.io.IOException. "other read failure")))]
            (is (thrown-with-msg? java.io.IOException #"other read failure" (children/children)))))))))

(deftest true-posix-exits-are-kept-separate
  (temporary
    (fn [root]
      (doseq [[command expected] [["exit 137" 137] ["kill -KILL $$" -9] ["exit 7" 7] ["kill -TERM $$" -15]]]
        (let [result (run-stage root ["/bin/sh" "-c" command] {})]
          (is (= expected (:raw-exit-code result)))
          (is (= (if (neg? expected) (- expected) (bit-shift-left expected 8)) (:wait-status result)))))
      (is (empty? (children/children))))))
(deftest exact-argv-environment-cwd-and-merged-output
  (temporary
    (fn [root]
      (let [argument "$(touch UNEXPECTED); `touch UNEXPECTED` \"x\" α\r\nβ"
            result (run-stage root ["/bin/sh" "-c" "printf '%s\\n%s\\n%s\\n' \"$1\" \"$ONLY\" \"$PWD\"; printf 'stderr' >&2" "argument" argument]
                              {:environment {"ONLY" "literal $(touch OTHER)"}})]
        (is (zero? (:raw-exit-code result)))
        (is (= (str argument "\nliteral $(touch OTHER)\n" root "\nstderr") (b/read-text (.resolve root "output.log"))))
        (is (not (Files/exists (.resolve root "UNEXPECTED") b/no-links)))
        (is (not (Files/exists (.resolve root "OTHER") b/no-links)))))))
(deftest parent-exit-before-first-observation-cannot-hide-a-detached-child
  (temporary
    (fn [root]
      (let [previous (children/subreaper) exits (atom [])
            error (try
                    (children/within!
                      (fn [scope]
                        (is (= 1 (children/subreaper)))
                        (children/spawn! scope ["/bin/sh" "-c" "/usr/bin/setsid /bin/sh -c 'trap \"\" TERM; echo $$ > child.pid; exec /bin/sleep 30' & exit 0"]
                                         {:cwd root :output (.resolve root "output.log")})
                        (await-file (.resolve root "child.pid"))
                        ;; Do not poll or sample the ancestry before both parents exit.
                        (Thread/sleep 80) (await-exit scope))
                      {:grace-ms 80 :on-exit #(swap! exits conj %)})
                    (catch Exception error error))
            pid (Long/parseLong (str/trim (b/read-text (.resolve root "child.pid"))))]
        (is (re-find #"still owns live descendants" (.getMessage ^Throwable error)))
        (is (= [0] (mapv :raw-exit-code @exits)))
        (is (gone? pid) "detached child was not killed AND reaped")
        (is (= previous (children/subreaper)))
        (is (empty? (children/children)))))))
(deftest body-failure-terminates-and-reaps-before-returning-the-original-error
  (temporary
    (fn [root]
      (let [original (ex-info "body failed" {}) exits (atom [])
            error (try
                    (children/within!
                      (fn [scope]
                        (children/spawn! scope ["/bin/sh" "-c" "trap '' TERM; echo $$ > child.pid; exec /bin/sleep 30"]
                                         {:cwd root :output (.resolve root "output.log")})
                        (await-file (.resolve root "child.pid")) (throw original))
                      {:grace-ms 80 :on-exit #(swap! exits conj %)})
                    (catch Exception error error))
            pid (Long/parseLong (str/trim (b/read-text (.resolve root "child.pid"))))]
        (is (identical? original error))
        (is (= [-9] (mapv :raw-exit-code @exits)))
        (is (gone? pid)) (is (empty? (children/children)))))))
(deftest exit-callback-failure-does-not-lose-the-owning-wait
  (temporary
    (fn [root]
      (let [observed (atom [])
            error (try
                    (children/within!
                      (fn [scope]
                        (children/spawn! scope ["/bin/true"] {:output (.resolve root "output.log")})
                        (await-exit scope))
                      {:grace-ms 80 :on-exit (fn [result] (swap! observed conj result) (throw (ex-info "receipt failure" {})))})
                    (catch Exception error error))]
        (is (re-find #"receipt failure" (.getMessage ^Throwable error)))
        (is (= [0] (mapv :raw-exit-code @observed)))
        (is (= 0 (get-in (ex-data error) [:raw-exit :raw-exit-code])))
        (is (empty? (children/children)))))))
(deftest pre-existing-children-remain-unclaimed
  (let [^Process unrelated (.start (ProcessBuilder. ^java.util.List ["/bin/sleep" "30"])) previous (children/subreaper)]
    (try
      (is (thrown-with-msg? Exception #"pre-existing children" (children/within! (fn [_] (is false "stage must not start")) {})))
      (is (.isAlive unrelated)) (is (= previous (children/subreaper)))
      (finally (.destroyForcibly unrelated) (.waitFor unrelated)))))
(deftest concurrent-application-thread-rejects-stage-before-launch
  (let [waiting (promise) ^Thread thread (Thread. (fn [] @waiting) "unrelated-application")]
    (.start thread)
    (try
      (is (thrown-with-msg? Exception #"dedicated application thread" (children/within! (fn [_] (is false "stage must not start")) {})))
      (finally (deliver waiting true) (.join thread 1000)))))
(deftest nested-scope-and-second-stage-are-rejected
  (temporary
    (fn [root]
      (children/within!
        (fn [scope]
          (is (thrown-with-msg? Exception #"already active" (children/within! (fn [_]) {})))
          (children/spawn! scope ["/bin/true"] {:output (.resolve root "output.log")}) (await-exit scope)
          (is (thrown-with-msg? Exception #"exactly one stage" (children/spawn! scope ["/bin/true"] {:output (.resolve root "second.log")}))))
        {:grace-ms 80}))))
(deftest invalid-c-strings-are-rejected-before-spawn
  (temporary
    (fn [root]
      (doseq [[command options] [[["/bin/echo" "bad\u0000argument"] {}]
                                 [["/bin/true"] {:environment {"BAD=KEY" "value"}}]
                                 [["/bin/true"] {:environment {"KEY" "bad\u0000value"}}]]]
        (children/within!
          (fn [scope]
            (is (thrown-with-msg? Exception #"invalid native stage" (children/spawn! scope command (merge {:output (.resolve root "output.log")} options)))))
          {:grace-ms 80})))))

(deftest prior-subreaper-flags-survive-normal-and-exceptional-scopes
  (let [previous (children/subreaper)]
    (try
      (doseq [flag [0 1] failed? [false true]]
        (#'purelib.verification.children/prctl! 36 flag)
        (if failed?
          (is (thrown-with-msg? Exception #"fixture failure"
                (children/within! (fn [_] (throw (ex-info "fixture failure" {}))) {:grace-ms 80})))
          (is (= :returned (children/within! (fn [_] :returned) {:grace-ms 80}))))
        (is (= flag (children/subreaper))))
      (finally (#'purelib.verification.children/prctl! 36 previous)))))
(deftest interrupted-body-still-owns-the-raw-wait-and-restores-interruption
  (temporary
    (fn [root]
      (let [exits (atom []) previous (children/subreaper)]
        (try
          (let [[error interrupted?]
                (try
                  (children/within!
                    (fn [scope]
                      (children/spawn! scope ["/bin/sh" "-c" "trap '' TERM; echo $$ > child.pid; exec /bin/sleep 30"]
                                       {:cwd root :output (.resolve root "output.log")})
                      (await-file (.resolve root "child.pid"))
                      (.interrupt (Thread/currentThread)) (Thread/sleep 1000))
                    {:grace-ms 80 :on-exit #(swap! exits conj %)})
                  (catch Throwable error [error (Thread/interrupted)]))]
            ;; Capture before clojure.test's reporting, which may itself wait.
            (is (instance? InterruptedException error)) (is interrupted?))
          (is (= [-9] (mapv :raw-exit-code @exits)))
          (is (gone? (Long/parseLong (str/trim (b/read-text (.resolve root "child.pid"))))))
          (is (= previous (children/subreaper)))
          (finally (Thread/interrupted)))))))

(deftest standalone-deadlines-retain-the-actual-exit-and-streams
  (temporary
    (fn [root]
      (let [options {:cwd root :output (.resolve root "out") :error (.resolve root "err") :timeout-ms 200 :grace-ms 80}
            result (driver/run! ["/bin/sh" "-c" "trap 'exit 0' TERM; printf out; printf err >&2; while :; do :; done"] options)]
        (is (:timed-out result)) (is (= 0 (:raw-exit-code result))) (is (= 124 (driver/exit-code result)))
        (is (= "out" (b/read-text (.resolve root "out")))) (is (= "err" (b/read-text (.resolve root "err"))))
        (is (empty? (children/children)))))))
(deftest standalone-deadlines-reap-resistant-detached-descendants
  (temporary
    (fn [root]
      (let [result (driver/run! ["/bin/sh" "-c" "/usr/bin/setsid /bin/sh -c 'trap \"\" TERM; echo $$ > child.pid; exec /bin/sleep 30' & trap '' TERM; exec /bin/sleep 30"]
                                {:cwd root :output (.resolve root "out") :timeout-ms 200 :grace-ms 80})
            pid (Long/parseLong (str/trim (b/read-text (.resolve root "child.pid"))))]
        (is (:timed-out result)) (is (= -9 (:raw-exit-code result))) (is (= 124 (driver/exit-code result)))
        (is (gone? pid)) (is (empty? (children/children)))))))
(deftest invalid-standalone-deadlines-fail-before-spawning
  (temporary
    (fn [root]
      (doseq [timeout [0 -1 300001 1.5 Double/NaN]]
        (is (thrown-with-msg? Exception #"invalid standalone task deadline"
                             (driver/run! ["/bin/sh" "-c" "touch spawned"] {:cwd root :timeout-ms timeout}))))
      (is (not (Files/exists (.resolve root "spawned") b/no-links))))))

(let [result (run-tests 'children-test)]
  (shutdown-agents)
  (System/exit (if (zero? (+ (:fail result) (:error result))) 0 1)))
