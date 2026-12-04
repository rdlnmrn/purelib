(ns purelib.verification.test-runner
  "Discover literal Clojure tests and run one selected contract in its watched JVM."
  (:require [clojure.string :as str] [clojure.test :as test] [clojure.java.io :as io]
            [purelib.artifacts.bytes :as b] [purelib.kernel.inputs :as inputs] [purelib.cli :as cli]
            [purelib.process :as process] [purelib.testing :as t] [purelib.verification.children :as children])
  (:import [java.nio.file Files Path] [java.io FileOutputStream OutputStreamWriter PrintWriter PushbackReader]
           [java.nio.charset StandardCharsets] [java.lang ProcessHandle]))

(set! *warn-on-reflection* true)

(defonce ^:private loaded-files (atom {}))

(defn- tests-in [root path]
  (with-open [reader (PushbackReader. (io/reader (str path)))]
    (binding [*read-eval* false *data-readers* {}]
      (loop [namespace nil tests []]
        (let [form (read {:eof ::end :read-cond :allow :features #{:clj}} reader)]
          (if (= ::end form) tests
            (cond
              (and (seq? form) (= 'ns (first form)))
              (let [name (str (second form))]
                (b/require! (and (nil? namespace) (str/starts-with? name "purelib.test.")) "test source requires one owned namespace")
                (recur name tests))
              (and (seq? form) (#{'deftest 'clojure.test/deftest} (first form)))
              (let [var (second form) metadata (meta var) memory (get metadata :memory-gib 2) heap (get metadata :heap-mib 512)]
                (b/require! (and namespace (symbol? var) (nil? (clojure.core/namespace var)) (pos-int? memory)
                                 (pos-int? heap) (<= heap (* 1024 memory))) "invalid Clojure test declaration or heap budget")
                (recur namespace (conj tests (merge (select-keys metadata [:kernel :horner :modular :isolated])
                                              {:name (str namespace "/" var) :namespace namespace :var (str var)
                                               :memory-gib memory :heap-mib heap :file (str (.relativize ^Path root ^Path path))}))))
              :else (recur namespace tests))))))))
(defn discover
  "Read names without executing fixtures, requiring a nonempty unique inventory."
  [root]
  (let [root (b/path root) directory (.resolve root "scripts/test/suites")]
    (b/require! (Files/isDirectory directory b/no-links) "missing Clojure test suites")
    (with-open [paths (Files/walk directory (make-array java.nio.file.FileVisitOption 0))]
      (let [tests (mapcat (fn [path]
                            (try (tests-in root path)
                                 (catch Exception error
                                   (throw (ex-info (str "Cannot read tests in " path ": " (.getMessage error)) {:path (str path)} error)))))
                          (sort (filter #(str/ends-with? (str %) ".clj") (iterator-seq (.iterator paths)))))
            result (into (sorted-map) (map (juxt :name identity) tests))]
        (b/require! (and (seq result) (= (count result) (count tests))) "empty or duplicate Clojure test inventory") result))))
(defn run-case!
  "Use clojure.test fixtures and reporting while preserving the process exit as authority."
  [root name]
  (let [{:keys [file namespace var]} (or (get (discover root) name) (throw (ex-info (str "unknown test: " name) {:usage true})))]
    (load-file (str (.resolve (b/path root) ^String file)))
    (let [selected (ns-resolve (symbol namespace) (symbol var))]
      (b/require! (:test (meta selected)) "selected test no longer exists")
      (binding [test/*report-counters* (ref test/*initial-report-counters*)
                test/*test-out* *out*]
        (test/test-vars [selected])
        (let [result @test/*report-counters*]
          (test/do-report (assoc result :type :summary))
          (if (zero? (+ (:fail result) (:error result))) 0 1))))))

(defn run-script!
  "Load and run a standalone Clojure test script in-process inside the current supervised worker."
  [file test-ns]
  (let [path (str (.resolve (t/root) ^String file))
        out (java.io.StringWriter.)]
    (binding [t/*in-process* true
              *ns* (the-ns 'user)]
      (load-file path)
      (let [result (binding [test/*test-out* out
                             *out* out]
                     (test/run-tests test-ns))]
        (b/require! (and (pos? (:test result))
                         (zero? (+ (:fail result) (:error result))))
                    (str "in-process regression failed: " file "\n" out))
        {:raw-exit-code 0 :out (str out)}))))

(defn- reap-stray-children! [grace-ms]
  (let [signal! (fn [pids action!]
                  (run! (fn [pid] (some-> (.orElse (ProcessHandle/of (long pid)) nil) action!)) pids))]
    (when-let [pids (seq (children/children))]
      (signal! pids #(.destroy ^ProcessHandle %))
      (let [deadline (+ (System/nanoTime) (* 1000000 (long (min 2000 grace-ms))))]
        (loop []
          (when (and (seq (children/children)) (< (System/nanoTime) deadline))
            (Thread/sleep 10) (recur))))
      (signal! (children/children) #(.destroyForcibly ^ProcessHandle %))
      (let [deadline (+ (System/nanoTime) 1000000000)]
        (loop []
          (when (and (seq (children/children)) (< (System/nanoTime) deadline))
            (Thread/sleep 10) (recur)))))
    (empty? (children/children))))

(defn- execute-isolated! [stage-name command cwd directory environment timeout-ms grace-ms complete!]
  (let [started (System/nanoTime)
        log (.resolve (b/path directory) (str stage-name ".log"))
        registry (process/registry)
        interrupted (atom false)
        hook (Thread.
               (fn []
                 (reset! interrupted true)
                 (process/stop! registry)
                 (complete! {"name" stage-name "command" (vec command) "exit_code" 130 "raw_exit_code" nil
                             "timed_out" false "interrupted" true "children_reaped" (reap-stray-children! grace-ms)
                             "wall_timeout_seconds" (when timeout-ms (/ timeout-ms 1000.0))
                             "errors" [] "seconds" (/ (- (System/nanoTime) started) 1e9) "log" (str log)}))
               (str "isolated-test-shutdown-" stage-name))]
    (Files/createDirectories (b/path directory) (make-array java.nio.file.attribute.FileAttribute 0))
    (.addShutdownHook (Runtime/getRuntime) hook)
    (try
      (let [result (process/run! registry (mapv str command)
                     {:cwd cwd :environment environment :output log :timeout-ms timeout-ms :grace-ms grace-ms})
            reaped? (reap-stray-children! grace-ms)
            raw (:raw-exit-code result)
            timed-out? (boolean (:timed-out result))
            cancelled? (or @interrupted (boolean (:cancelled result)))
            exit-code (cond cancelled? 130 timed-out? 124 (nil? raw) 1 (neg? raw) (- 128 raw) :else raw)]
        {"name" stage-name "command" (vec command) "exit_code" exit-code "raw_exit_code" raw
         "timed_out" timed-out? "interrupted" cancelled? "children_reaped" reaped?
         "wall_timeout_seconds" (when timeout-ms (/ timeout-ms 1000.0))
         "errors" (if reaped? [] ["isolated test left live child processes"])
         "seconds" (/ (- (System/nanoTime) started) 1e9) "log" (str log)})
      (finally
        (process/stop! registry)
        (try (.removeShutdownHook (Runtime/getRuntime) hook) (catch IllegalStateException _ nil))))))

(defn- residual-application-threads? []
  (boolean
    (some (fn [^Thread thread]
            (and (not= thread (Thread/currentThread))
                 (not (and (.isDaemon thread)
                           (#{"system" "InnocuousThreadGroup"} (some-> thread .getThreadGroup .getName))))))
          (keys (Thread/getAllStackTraces)))))

(defn execute-worker!
  "Execute one tooling test directly on the worker's main thread so native subreaper scopes remain valid."
  [request complete!]
  (let [{:strs [name command cwd directory environment timeout_ms grace_ms arguments]} request
        {:strs [root file namespace var isolated compiler_selection]} arguments
        grace-ms (or grace_ms 15000)]
    (if isolated
      (execute-isolated! name command cwd directory environment timeout_ms grace-ms complete!)
      (let [started (System/nanoTime)
            dir (b/path directory)
            log (.resolve dir (str name ".log"))
            _ (Files/createDirectories dir (make-array java.nio.file.attribute.FileAttribute 0))
            caller (Thread/currentThread)
            state (atom {:raw nil :interrupted false})
            writer (PrintWriter. (OutputStreamWriter. (FileOutputStream. (.toFile log)) StandardCharsets/UTF_8) true)
            hook (Thread.
                   (fn []
                     (swap! state assoc :interrupted true)
                     (.interrupt caller)
                     (try (.flush writer) (catch Throwable _ nil))
                     (complete! {"name" name "command" (vec command) "exit_code" 130 "raw_exit_code" nil
                                 "timed_out" false "interrupted" true "children_reaped" (reap-stray-children! grace-ms)
                                 "wall_timeout_seconds" (when timeout_ms (/ timeout_ms 1000.0))
                                 "errors" [] "seconds" (/ (- (System/nanoTime) started) 1e9) "log" (str log)}))
                   (str "tooling-case-shutdown-" name))]
        (.addShutdownHook (Runtime/getRuntime) hook)
        (try
          (when compiler_selection
            ((requiring-resolve 'purelib.testing.compiled-audit/load-preselected-compiler!) compiler_selection))
          (let [source-path (str (.resolve (b/path root) ^String file))]
            (locking loaded-files
              (when-not (contains? @loaded-files source-path)
                (load-file source-path)
                (swap! loaded-files assoc source-path true))))
          (let [selected (ns-resolve (symbol namespace) (symbol var))]
            (b/require! (:test (meta selected)) "selected test no longer exists")
            (binding [t/*environment* environment
                      *out* writer
                      *err* writer
                      test/*test-out* writer
                      test/*report-counters* (ref test/*initial-report-counters*)]
              (test/test-vars [selected])
              (let [result @test/*report-counters*]
                (test/do-report (assoc result :type :summary))
                (.flush writer)
                (swap! state assoc :raw (if (zero? (+ (:fail result) (:error result))) 0 1)))))
          (catch Throwable error
            (try
              (.println writer (str "Clojure test runner error: " (or (.getMessage error) (.getName (class error)))))
              (.printStackTrace error writer)
              (.flush writer)
              (catch Throwable _ nil))
            (swap! state assoc :raw 1))
          (finally
            (try (.removeShutdownHook (Runtime/getRuntime) hook) (catch IllegalStateException _ nil))
            (try (.flush writer) (.close writer) (catch Throwable _ nil))))
        (let [{:keys [raw interrupted]} @state
              reaped? (reap-stray-children! grace-ms)
              exit-code (cond interrupted 130 (nil? raw) 1 :else raw)
              errors (if reaped? [] ["test left live child processes"])
              residual? (residual-application-threads?)]
          (cond-> {"name" name "command" (vec command) "exit_code" (if (and (zero? exit-code) (seq errors)) 1 exit-code)
                   "raw_exit_code" (if interrupted nil raw)
                   "timed_out" false "interrupted" (boolean interrupted)
                   "children_reaped" reaped?
                   "wall_timeout_seconds" (when timeout_ms (/ timeout_ms 1000.0))
                   "errors" errors "seconds" (/ (- (System/nanoTime) started) 1e9) "log" (str log)}
            residual? (assoc "worker_exit" true)))))))
(defn -main [& arguments]
  (try
    (let [options (cli/arguments arguments {:flags {"--list" :list} :values {"--root" :root "--case" :case} :positionals :rest})
          root (b/path (get options :root (System/getProperty "purelib.test.root" (str (inputs/repository))))) ]
      (cli/usage! (and (empty? (:rest options)) (not= (boolean (:list options)) (boolean (:case options)))) "select --list or --case NAME")
      (if (:list options) (doseq [name (keys (discover root))] (println name))
          (System/exit (run-case! root (:case options)))))
    (catch Throwable error
      (.println System/err (str "Clojure test runner: " (.getMessage error)))
      (when-let [cause (.getCause error)]
        (.println System/err (loop [cause cause] (if-let [nested (.getCause cause)] (recur nested) (.getMessage cause)))))
      (System/exit (if (:usage (ex-data error)) 2 1)))))
