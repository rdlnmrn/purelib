(ns purelib.verification.stage
  "Live verification stages with durable logs, raw POSIX exits and owned watchdogs."
  (:refer-clojure :exclude [run!])
  (:require [purelib.artifacts.bytes :as b] [purelib.json :as j]
            [purelib.verification.children :as children] [purelib.verification.pipe :as pipe])
  (:import [java.io FileOutputStream OutputStream PrintStream] [java.nio.charset StandardCharsets]
           [java.nio.file Files]))

(set! *warn-on-reflection* true)

(def aggregate-stages #{"build" "tooling-tests" "regressions" "lint" "axioms" "verify"})
(defn prepare!
  "Initialize native supervision before a worker accepts a child with its own deadline."
  []
  (children/subreaper)
  (with-open [_ (pipe/open!)] nil))
(defn valid-timeout? [value configured?]
  (and (number? value) (Double/isFinite (double value)) (< 0 value)
       (<= value (if (true? configured?) 600000 300000))))
(defn valid-stage-timeout?
  "Allow an absent aggregate deadline only for the established aggregate gates."
  [name value configured?]
  (or (and (nil? value) (contains? aggregate-stages name)) (valid-timeout? value configured?)))
(defn- emit! [^OutputStream stream ^bytes buffer size]
  (.write stream buffer 0 (int size)) (.flush stream)
  (when (instance? PrintStream stream)
    (b/require! (not (.checkError ^PrintStream stream)) "verification console output failed")))
(defn- message! [stream text]
  (let [buffer (.getBytes ^String text StandardCharsets/UTF_8)] (emit! stream buffer (alength buffer))))
(defn- pump!
  "Forward at most one MiB so continuously written output cannot starve a watchdog."
  [pipe ^bytes buffer log stream io-lock on-output on-eof]
  (loop [remaining 16 total 0]
    (let [size (locking io-lock
                 (let [size (pipe/read! pipe buffer)]
                   (when (integer? size) (emit! log buffer size)) size))]
      (if (integer? size)
        (do (when on-output (on-output buffer size))
            (when stream (emit! stream buffer size))
            (if (> remaining 1) (recur (dec remaining) (long (+ total (long size)))) {:bytes (+ total size) :status :pending}))
        (do (when (and (= :eof size) on-eof) (on-eof)) {:bytes total :status size})))))
(defn- drain-output! [pipe log stream io-lock deadline state on-output on-eof]
  (let [buffer (byte-array 65536)]
    (loop []
      (let [{:keys [status]} (pump! pipe buffer log stream io-lock on-output on-eof)]
        (when-not (= :eof status)
          (if (and deadline (>= (System/nanoTime) deadline)) (swap! state assoc :timed-out true)
            (do (Thread/sleep 1) (recur))))))))
(defn- exit-code [raw interrupted? timed-out? errors]
  (cond interrupted? 130 timed-out? 124 (seq errors) 1 (nil? raw) 1 (neg? raw) (- 128 raw) :else raw))
(defn- error-text [^Throwable error]
  (or (.getMessage error) (.getName (class error))))
(defn- error-texts [errors]
  (vec (distinct (mapcat (fn [error] (map error-text (tree-seq #(seq (.getSuppressed ^Throwable %)) #(seq (.getSuppressed ^Throwable %)) error))) errors))))
(defn- stage-result [name command log seconds timeout-ms {:keys [raw interrupted timed-out errors scope]}]
  {"name" name "command" (vec command) "exit_code" (exit-code raw interrupted timed-out errors)
   "raw_exit_code" raw "timed_out" timed-out "interrupted" interrupted
   "children_reaped" (boolean (and scope (children/closed? scope)))
   "wall_timeout_seconds" (when timeout-ms (/ timeout-ms 1000.0))
   "errors" (error-texts errors) "seconds" seconds "log" (str log)})
(defn run!
  "Run one dedicated verification stage, preserving diagnostics before reporting failure.

  Known aggregate gates retain their workers' leaf watchdogs and may omit an
  aggregate deadline. Other stages retain a five-minute maximum, except exact
  operator-configured regression deadlines, which may reach ten minutes. A log is the
  child's merged output, persisted by the supervisor. Log, console and progress
  errors fail the stage without losing its owning wait or raw-exit receipt.

  :input-pipe supplies a duplex child-input endpoint. :on-output receives each
  actual child byte slice after its log flush; :on-eof runs once, including when
  the child closes stdout before exiting. Both callbacks must remain bounded."
  [name command {:keys [directory cwd environment input input-pipe output-stream timeout-ms grace-ms progress-ms on-spawn on-poll on-shutdown on-output on-eof configured-regression]
                 :or {cwd (System/getProperty "user.dir") environment (into {} (System/getenv))
                      output-stream System/out grace-ms 15000 progress-ms 30000}
                 :as options}]
  (let [timeout-ms (if (contains? options :timeout-ms) timeout-ms (when-not (aggregate-stages name) 300000))]
    (b/require! (and (string? name) (re-matches #"[A-Za-z0-9][A-Za-z0-9_.-]*" name) directory
                     (seq command) (every? string? command) (instance? OutputStream output-stream)
                     (or (nil? input-pipe) (and (nil? input) (= :input (:direction input-pipe))))
                     (or (nil? on-output) (fn? on-output)) (or (nil? on-eof) (fn? on-eof))
                     (valid-stage-timeout? name timeout-ms configured-regression)
                     (integer? grace-ms) (<= 1 grace-ms 15000) (integer? progress-ms) (<= 1 progress-ms 300000))
                "invalid verification stage, watchdog or output options")
    (let [directory (b/path directory) log (.resolve directory (str name ".log")) receipt (.resolve directory (str name "-exit.json"))
          started (System/nanoTime) deadline (when timeout-ms (+ started (long (Math/ceil (* 1000000.0 (double timeout-ms))))))
          state (atom {:raw nil :errors [] :interrupted false :timed-out false :scope nil :output-eof false})
          eof! (fn []
                 (when-not (:output-eof @state)
                   (swap! state assoc :output-eof true)
                   (when on-eof (on-eof))))
          failed! (fn [error]
                    (let [flag (Thread/interrupted)
                          interrupted? (or flag (instance? InterruptedException error) (some-> (:scope @state) children/cancelled?))]
                      (swap! state (fn [s] (cond-> (update s :errors conj error) interrupted? (assoc :interrupted true))))))
          record! (fn [result]
                    (swap! state assoc :raw (:raw-exit-code result))
                    (j/write-file! receipt {"raw_exit_code" (:raw @state)} true))]
      (try
        (Files/createDirectories directory (make-array java.nio.file.attribute.FileAttribute 0))
        (message! output-stream (str "\n[" name "] " (pr-str (vec command)) "\n"))
        (with-open [log-output (FileOutputStream. (.toFile log)) output-pipe (pipe/open!)]
          (let [buffer (byte-array 65536) io-lock (Object.)]
            (try
              (children/within!
                (fn [scope]
                  (swap! state assoc :scope scope)
                  (try (let [pid (children/spawn! scope command
                                  (cond-> {:cwd cwd :environment environment :input (if input-pipe (pipe/reader-path input-pipe) input)
                                           :output (pipe/writer-path output-pipe)}
                                    input-pipe (assoc :close-fds [(:read-fd input-pipe) (:write-fd output-pipe)])))]
                         (when on-spawn (on-spawn pid)))
                       (finally (pipe/close-write! output-pipe) (when input-pipe (pipe/close-read! input-pipe))))
                  (loop [last-output started next-progress (+ started (* 1000000 progress-ms))]
                    (when on-poll (on-poll))
                    (let [returned (children/poll! scope) now (System/nanoTime)]
                      (cond
                        (children/cancelled? scope) (throw (InterruptedException. "verification stage cancelled"))
                        (and deadline (>= now deadline))
                        (do (swap! state assoc :timed-out true)
                            (message! output-stream (str "\n[" name "] exceeded " (/ timeout-ms 1000.0) "s; stopping owned processes\n"))
                            (children/terminate! scope grace-ms))
                        returned returned
                        :else
                        (let [bytes (:bytes (pump! output-pipe buffer log-output output-stream io-lock on-output eof!)) now (System/nanoTime)
                              last-output (if (pos? bytes) now last-output)
                              progress? (>= now next-progress)]
                          (when progress?
                            (message! output-stream (format "\n[%s] still running (%.0fs elapsed; %.0fs since last output)\n"
                                                           name (/ (- now started) 1e9) (/ (- now last-output) 1e9))))
                          (Thread/sleep 10)
                          (recur last-output (if progress? (+ now (* 1000000 progress-ms)) next-progress)))))))
                {:grace-ms grace-ms :on-exit record!
                 :on-shutdown (fn [scope]
                                (try
                                  (when-not (pipe/closed? output-pipe)
                                    (b/require! (children/closed? scope) "owned children must be reaped before shutdown log draining")
                                    (pipe/close-write! output-pipe)
                                    (drain-output! output-pipe log-output nil io-lock nil state nil nil)
                                    (.sync (.getFD log-output)))
                                  (catch Throwable error (failed! error) (throw error))
                                  (finally
                                    (when on-shutdown
                                      (on-shutdown (stage-result name command log (/ (- (System/nanoTime) started) 1e9) timeout-ms
                                                    (-> @state (assoc :interrupted true) (update :errors into (:errors (children/status scope))))))))))})
              (catch Throwable error (failed! error)))
            ;; Every writer is now reaped. Drain the finite tail without losing
            ;; the original log if forwarding itself fails or exhausts the budget.
            (pipe/close-write! output-pipe)
            (let [forward? (empty? (:errors @state))]
              (drain-output! output-pipe log-output (when forward? output-stream) io-lock deadline state
                             (when forward? on-output) (when forward? eof!)))
            (.sync (.getFD log-output))))
        (catch Throwable error (failed! error)))
      (let [seconds (/ (- (System/nanoTime) started) 1e9)]
        (try
          (message! output-stream (format "[%s] %s in %.1fs; %s\n" name
                                         (if (zero? (exit-code (:raw @state) (:interrupted @state) (:timed-out @state) (:errors @state))) "passed" "FAILED") seconds log))
          (catch Throwable error (failed! error)))
        (when (Thread/interrupted) (swap! state assoc :interrupted true))
        (let [outcome @state result (stage-result name command log seconds timeout-ms outcome)]
          (when (:interrupted outcome) (.interrupt (Thread/currentThread)))
          result)))))
