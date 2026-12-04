(ns module-service-client-test
  "Real native descriptor clients against one scoped pair of compiler workers."
  (:require [clojure.test :refer [deftest is run-tests use-fixtures]] [clojure.string :as str] [purelib.testing :as t]
            [purelib.artifacts.bytes :as b] [purelib.json :as j] [purelib.procfs :as procfs]
            [purelib.verification.module-service :as service])
  (:import [java.nio.file Files] [java.util.concurrent Executors Callable TimeUnit]))

(def pool (j/read-file (first *command-line-args*)))
(def ^:dynamic *case* nil)
(use-fixtures :each
  (fn [f] (t/with-temp [root "module-client-"] (binding [*case* {:root root :reports (.resolve root "reports")}] (f)))))
(defn receipts []
  (let [path (:reports *case*)]
    (if-not (Files/isDirectory path b/no-links) []
      (with-open [files (Files/newDirectoryStream path "*.json")] (mapv j/read-file (sort (iterator-seq (.iterator files))))))))
(defn compiler! [body] (t/executable! (:root *case*) "compiler" (str "#!/bin/sh\n" body "\n")))
(defn command [compiler arguments]
  (service/command (into {} (map (fn [[k v]] [(keyword k) v]) pool)) (:reports *case*)
                   (into [(str compiler)] (conj (vec arguments) "Fixture.lean"))))
(defn invoke [body arguments options]
  (t/run! (command (compiler! body) arguments) (merge {:cwd (:root *case*) :timeout-ms 20000} options)))
(defn await! [predicate message]
  (let [deadline (+ (System/nanoTime) 20000000000)]
    (loop [] (when-not (predicate) (b/require! (< (System/nanoTime) deadline) message) (Thread/sleep 10) (recur)))))

(deftest original-descriptors-preserve-binary-offsets-and-append
  (let [root (:root *case*) payload (byte-array [0 -1 10 85 84 70 56 58 32 -50 -69 10])
        _ (t/put! root "input" (byte-array (concat (.getBytes "skip\n" "UTF-8") payload)))
        arguments (command (compiler! "cat; printf 'error-child\\n' >&2") [])]
    (doseq [append? [false true]]
      (t/put! root "out" "before\n") (t/put! root "err" "error-before\n")
      (let [script (str "set -eu\nexec 0<input\nIFS= read -r ignored\n"
                        (if append? "exec 1>>out 2>>err\n" "exec 1<>out 2<>err\nIFS= read -r ignored <&1\nIFS= read -r ignored <&2\n")
                        (str/join " " (map t/quote-shell arguments)) "\nprintf 'after\\n'\nprintf 'error-after\\n' >&2\n")]
        (is (zero? (:raw-exit-code (t/run! ["bash" "-c" script] {:cwd root}))))
        (is (= (vec (concat (.getBytes "before\n" "UTF-8") payload (.getBytes "after\n" "UTF-8")))
               (vec (Files/readAllBytes (.resolve root "out")))))
        (is (= "error-before\nerror-child\nerror-after\n" (b/read-text (.resolve root "err"))))))
    (doseq [row (receipts)] (is (= 0 (get row "raw_exit_code"))) (is (some #{(get row "supervisor_pid")} (get pool "pids"))))))

(deftest arguments-environment-and-working-directory-are-data
  (let [text "quotes ' \" $() `backticks`\nUnicode λ"
        result (invoke "printf '%s\\n%s\\n%s\\n' \"$PWD\" \"$CCL_TEST_SECRET_TRANSIENT\" \"$1\"" [text]
                       {:environment (assoc t/*environment* "CCL_TEST_SECRET_TRANSIENT" text)})]
    (is (= 0 (:raw-exit-code result)) (:out result))
    (is (= (str (:root *case*) "\n" text "\n" text "\n") (:out result)))
    (is (not (str/includes? (pr-str (receipts)) "CCL_TEST_SECRET_TRANSIENT")))))

(deftest large-binary-streams-keep-pipe-backpressure
  (let [root (:root *case*) payload (byte-array (map unchecked-byte (take (* 256 8192) (cycle (range 256)))))
        _ (t/put! root "input" payload) arguments (command (compiler! "cat") [])
        result (t/run! ["bash" "-c" (str "set -o pipefail; cat input | " (str/join " " (map t/quote-shell arguments)) " > output")]
                       {:cwd root :timeout-ms 20000})]
    (is (= 0 (:raw-exit-code result)) (:out result))
    (is (java.util.Arrays/equals payload (Files/readAllBytes (.resolve root "output"))))))

(deftest originally-closed-descriptors-stay-closed
  (doseq [descriptors [[0] [1] [2] [0 1 2]]]
    (let [body (str/join "; " (map #(str "if [ -e /proc/self/fd/" % " ]; then exit 9; fi") descriptors))
          arguments (command (compiler! body) [])
          script (str (str/join "; " (map #(str "exec " % (if (zero? %) "<&-" ">&-")) descriptors))
                      "; exec " (str/join " " (map t/quote-shell arguments)))
          result (t/run! ["bash" "-c" script] {:cwd (:root *case*)})]
      (is (= 0 (:raw-exit-code result)) (pr-str [descriptors result])))))

(deftest explicit-and-signal-exits-remain-distinct
  (doseq [[body expected] [["exit 137" 137] ["kill -KILL $$" 137] ["exit 143" 143] ["kill -TERM $$" 143]]]
    (is (= expected (:raw-exit-code (invoke body [] {})))))
  (is (= [-15 -9 137 143] (sort (map #(get % "raw_exit_code") (receipts))))))

(deftest deadline-is-failure-when-term-handler-returns-zero
  (let [result (invoke "trap 'exit 0' TERM; while :; do sleep .02; done" []
                       {:environment (assoc t/*environment* "CCL_MODULE_TIMEOUT_SECONDS" ".15")})
        [row] (receipts)]
    (is (= 124 (:raw-exit-code result)))
    (is (true? (get row "timed_out"))) (is (= 0 (get row "raw_exit_code")))
    (is (== 0.15 (get row "wall_timeout_seconds")))
    (is (str/includes? (:out result) "exceeded 0.15s; terminating"))))

(deftest concurrent-calls-reuse-exactly-two-workers
  (let [root (:root *case*) compiler (compiler! "sleep .05; printf '%s\\n' \"$1\"")
        reports (:reports *case*)]
    (with-open [executor (Executors/newFixedThreadPool 8)]
      (let [tasks (mapv (fn [i]
                          (.submit executor ^Callable
                            (fn [] (t/run! (service/command (into {} (map (fn [[k v]] [(keyword k) v]) pool)) reports
                                                           [(str compiler) (str i) "Parallel.lean"])
                                          {:cwd root :timeout-ms 30000})))) (range 16))
            results (mapv #(.get % 40 TimeUnit/SECONDS) tasks)]
        (is (every? #(zero? (:raw-exit-code %)) results))
        (is (= (mapv #(str % "\n") (range 16)) (mapv :out results)))))
    (is (= (set (get pool "pids")) (set (map #(get % "supervisor_pid") (receipts)))))
    (is (= 16 (count (receipts))))))

(defn disconnect! [signal environment]
  (let [root (:root *case*) compiler (compiler! "trap 'exit 0' TERM\necho $$ > leader\nsetsid sh -c 'echo $$ > orphan; exec sleep 60' &\nwait")]
    (t/with-child! (command compiler []) {:cwd root :environment environment :output (.resolve root "client.log")}
      (fn [owner task]
        (await! #(every? (fn [name] (let [p (.resolve root name)] (and (Files/isRegularFile p b/no-links) (pos? (Files/size p))))) ["leader" "orphan"])
                "compiler descendants did not start")
        (t/exec! ["kill" (str "-" signal) (str (:pid owner))])
        (let [result (.get task 20 TimeUnit/SECONDS)] (is (= (if (= signal "KILL") 137 130) (:raw-exit-code result))))
        (await! #(seq (receipts)) "client cancellation did not retain its receipt")
        (let [[row] (receipts)] (is (true? (get row "interrupted"))) (is (= 130 (get row "exit_code"))))
        (doseq [name ["leader" "orphan"]] (is (nil? (procfs/stat (parse-long (str/trim (b/read-text (.resolve root name))))))))))
    (is (= 0 (:raw-exit-code (invoke "exit 0" [] {}))))))

(deftest client-disconnect-cleans-detached-compiler-and-keeps-worker
  (disconnect! "KILL" t/*environment*))
(deftest client-term-waits-for-cleanup-and-keeps-worker
  (disconnect! "TERM" t/*environment*))
(deftest client-interrupt-waits-for-cleanup-and-keeps-worker
  (disconnect! "INT" t/*environment*))

(defn settled-descriptors []
  (let [last (volatile! nil) stable (volatile! 0)]
    (await! (fn []
              (let [counts (mapv (fn [pid] (with-open [paths (Files/list (b/path (str "/proc/" pid "/fd")))] (.count paths))) (get pool "pids"))]
                (if (= counts @last) (vswap! stable inc) (vreset! stable 0))
                (vreset! last counts) (>= @stable 5))) "module worker descriptors did not settle") @last))

(deftest declined-and-truncated-requests-do-not-leak-descriptors
  (let [root (:root *case*) executable (.resolve root "truncated-client") before (settled-descriptors)]
    (t/exec! ["cc" "-std=c11" "-O2" "-Wall" "-Wextra" "-Werror"
              (str (.resolve (t/root) "scripts/test/verification/truncated_client.c")) "-o" executable] {:timeout-ms 120000})
    (t/exec! [executable (get pool "directory") (str (get pool "workers"))])
    (is (= before (settled-descriptors)))
    (is (= 0 (:raw-exit-code (invoke "exit 0" [] {}))))))

(deftest cancellation-retries-after-the-handlers-send-would-block
  (let [root (:root *case*) library (.resolve root "would-block.so")]
    (t/exec! ["cc" "-std=c11" "-Wall" "-Wextra" "-Werror" "-shared" "-fPIC"
              (str (.resolve (t/root) "scripts/test/verification/would_block.c")) "-o" library] {:timeout-ms 120000})
    (disconnect! "TERM" (assoc t/*environment* "LD_PRELOAD" (str library)))))

(let [result (run-tests 'module-service-client-test)]
  (System/exit (if (zero? (+ (:fail result) (:error result))) 0 1)))
