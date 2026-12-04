(ns purelib.process
  "Bounded commands with owned Linux sessions, cancellation and complete log output."
  (:refer-clojure :exclude [run!])
  (:require [clojure.string :as str] [purelib.artifacts.bytes :as b] [purelib.kernel.native :as native]
            [purelib.procfs :as procfs] [purelib.verification.linux :as linux])
  (:import [java.lang.foreign ValueLayout] [java.nio.file Files Path]
           [java.lang ProcessHandle] [java.util.concurrent TimeUnit]))

(set! *warn-on-reflection* true)

(def ^:private kill-fn
  (delay (linux/bind "kill" ValueLayout/JAVA_INT [ValueLayout/JAVA_INT ValueLayout/JAVA_INT])))

(defn- process-group-empty? [pgid]
  (and (pos? (long pgid))
       (<= (long pgid) Integer/MAX_VALUE)
       (let [[result errno] (linux/call @kill-fn [(int (- (long pgid))) (int 0)])]
         (and (= -1 result) (= 3 errno)))))

(defn registry [] {:lock (Object.) :cancelled (atom false) :running (atom #{})})
(defn successful? [outcome]
  (and (zero? (:raw-exit-code outcome)) (not (:timed-out outcome)) (not (:cancelled outcome))))
(defn proc-stat [pid]
  (procfs/stat pid))
(defn live? [{:keys [^ProcessHandle handle] :as process}]
  (and (native/live? process) (not= "Z" (:state (proc-stat (.pid handle))))))
(defn observe-group!
  "Recover members of this retained session even when the original parent has exited."
  [owner]
  (native/observe! (:known owner))
  (when-not (process-group-empty? (:pid owner))
    (with-open [entries (Files/newDirectoryStream (b/path "/proc"))]
      (clojure.core/run! (fn [^Path path]
              (let [name (str (.getFileName path))]
                (when (re-matches #"[0-9]+" name)
                  (let [pid (Long/parseLong name) stat (proc-stat pid)]
                    (when (and (= (:pid owner) (:group stat) (:session stat)) (not= "Z" (:state stat)))
                      (when-let [handle (.orElse (ProcessHandle/of pid) nil)]
                        (swap! (:known owner)
                          (fn [known]
                            (if (some-> (get known pid) live?) known (assoc known pid (native/record handle)))))))))))
            (iterator-seq (.iterator entries))))))
(defn terminate! [owner grace-ms]
  (observe-group! owner)
  (when (some live? (vals @(:known owner)))
    (clojure.core/run! (fn [[_ {:keys [^ProcessHandle handle] :as process}]]
            (when (live? process) (.destroy handle)))
          @(:known owner))
    (let [deadline (+ (System/nanoTime) (* 1000000 grace-ms))]
      (loop []
        (observe-group! owner)
        (when (and (some live? (vals @(:known owner))) (< (System/nanoTime) deadline))
          (clojure.core/run! (fn [[_ {:keys [^ProcessHandle handle] :as process}]]
                  (when (live? process) (.destroy handle)))
                @(:known owner))
          (Thread/sleep 10) (recur))))
    (observe-group! owner)
    (when (some live? (vals @(:known owner)))
      (clojure.core/run! (fn [[_ {:keys [^ProcessHandle handle] :as process}]]
              (when (live? process) (.destroyForcibly handle)))
            @(:known owner))
      (let [deadline (+ (System/nanoTime) 1000000000)]
        (loop []
          (observe-group! owner)
          (when (some live? (vals @(:known owner)))
            (b/require! (< (System/nanoTime) deadline) "owned command descendants did not exit after SIGKILL")
            (Thread/sleep 10) (recur)))))))
(defn stop! [registry]
  (let [owners (locking (:lock registry) (reset! (:cancelled registry) true) @(:running registry))]
    (doseq [owner owners] (terminate! owner (:grace-ms owner)))))
(defn finish!
  "Preserve the owning wait and raw exit even if cleanup metadata or exit persistence fails."
  [owner grace-ms record!]
  (let [^Process process (:process owner) errors (atom []) interrupted (atom (Thread/interrupted))
        attempt (fn [f] (try (f) (catch Throwable error
                                  (when (instance? InterruptedException error) (reset! interrupted true))
                                  (swap! errors conj error))))
        await (fn [] (loop [] (let [result (try {:exit (.waitFor process)}
                                                (catch InterruptedException _ (reset! interrupted true) nil))]
                               (if result (:exit result) (recur)))))]
    (try
      ;; A finished leader's raw exit precedes process-group inspection.
      (when-not (.isAlive process) (await) (attempt record!))
      (attempt #(terminate! owner grace-ms))
      (when (.isAlive process) (attempt #(.destroyForcibly process)))
      (await) (attempt record!)
      (when (seq @errors)
        (doseq [[_ {:keys [^ProcessHandle handle] :as child}] @(:known owner)]
          (attempt #(when (native/live? child) (.destroyForcibly handle))))
        (attempt #(let [deadline (+ (System/nanoTime) 1000000000)]
                    (loop []
                      (when (some live? (vals @(:known owner)))
                        (b/require! (< (System/nanoTime) deadline) "owned command fallback cleanup did not finish")
                        (Thread/sleep 10) (recur)))))
        (throw (ex-info (str "owned command cleanup or exit persistence failed: " (str/join "; " (map #(.getMessage ^Throwable %) @errors)))
                        {:raw-exit-code (.exitValue process) :errors (mapv #(.getMessage ^Throwable %) @errors)} (first @errors))))
      (finally (when @interrupted (.interrupt (Thread/currentThread)))))))
(defn run!
  "Run in a fresh owned session, retaining raw timeout status and ordered output.

  Aggregate guarded builds may omit their overall deadline and inherit stdio.
  A progress callback may identify completed finite batches; each change starts
  the next batch's watchdog. Its caller validates strictly advancing coverage."
  [registry command {:keys [cwd environment input output error timeout-ms grace-ms aggregate inherit-io on-exit progress]
                     :or {timeout-ms 300000 grace-ms 15000}}]
  (b/require! (and (seq command) (every? string? command)
                   (or (and aggregate (nil? timeout-ms)) (and (integer? timeout-ms) (<= 1 timeout-ms 300000)))
                   (or inherit-io (some? output)) (not (and inherit-io error))
                   (or (nil? progress) (and (ifn? progress) timeout-ms))
                   (integer? grace-ms) (<= 1 grace-ms 15000)) "invalid owned command or watchdog")
  (let [output (when output (b/path output)) error (when error (b/path error))
        _ (doseq [^java.nio.file.Path path (remove nil? [output error]) :when (not inherit-io)]
            (Files/createDirectories (.getParent path) (make-array java.nio.file.attribute.FileAttribute 0)))
        builder (ProcessBuilder. ^java.util.List (into ["setsid" "--"] command))
        _ (if inherit-io (.inheritIO builder) (doto builder (.redirectErrorStream (nil? error)) (.redirectOutput (.toFile output))))
        _ (when error (.redirectError builder (.toFile error)))
        _ (when input (.redirectInput builder (.toFile (b/path input))))
        _ (when cwd (.directory builder (.toFile (b/path cwd))))
        _ (when environment (.clear (.environment builder)) (.putAll (.environment builder) environment))
        started (System/nanoTime)
        owner (locking (:lock registry)
                (b/require! (not @(:cancelled registry)) "owned command registry was cancelled")
                (let [process (.start builder) pid (.pid process)
                      owner {:process process :pid pid :known (atom {pid (native/record (.toHandle process))}) :grace-ms grace-ms}]
                  (swap! (:running registry) conj owner) owner))
        ^Process process (:process owner) reason (volatile! :running) recorded (atom false) shutting-down (atom false)
        record! (fn [shutdown?]
                  (when on-exit
                    (locking recorded
                      (when (compare-and-set! recorded false true)
                        (on-exit {:raw-exit-code (.exitValue process) :timed-out (= :timeout @reason)
                                  :cancelled (or shutdown? @shutting-down (= :cancelled @reason) @(:cancelled registry))})))))
        shutdown (Thread. (fn [] (reset! shutting-down true) (finish! owner grace-ms #(record! true))))
        deadline (when timeout-ms (+ started (* timeout-ms 1000000)))]
    (.addShutdownHook (Runtime/getRuntime) shutdown)
    (try
      (let [finished-reason (loop [deadline deadline prior-progress nil]
                     (native/observe! (:known owner))
                     (let [finished (.waitFor process 20 TimeUnit/MILLISECONDS) now (System/nanoTime)
                           expired (and deadline (>= now deadline))
                           observed (when progress (progress))
                           deadline (if (and progress (not expired) (not= prior-progress observed)) (+ now (* timeout-ms 1000000)) deadline)]
                       (cond @(:cancelled registry) :cancelled
                             expired :timeout
                             finished :finished
                             :else (recur deadline observed))))]
        (vreset! reason finished-reason))
      (catch InterruptedException error (vreset! reason :cancelled) (throw error))
      (finally
        (try
          (finish! owner grace-ms #(record! false))
          (finally
            (locking (:lock registry) (swap! (:running registry) disj owner))
            (try (.removeShutdownHook (Runtime/getRuntime) shutdown) (catch IllegalStateException _ nil))))))
    {:raw-exit-code (.exitValue process) :timed-out (= :timeout @reason)
     :cancelled (or @shutting-down (= :cancelled @reason) @(:cancelled registry))
     :seconds (/ (- (System/nanoTime) started) 1e9) :output output :error error}))
