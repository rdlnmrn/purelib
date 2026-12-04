(ns purelib.kernel.native
  "Owned process-tree observation, termination and bounded subprocess execution."
  (:refer-clojure :exclude [run!])
  (:require [purelib.artifacts.bytes :as b] [purelib.procfs :as procfs])
  (:import [java.lang ProcessHandle]
           [java.nio.file Files]
           [java.util.concurrent TimeUnit]))

(set! *warn-on-reflection* true)

(defn transport-error [message data] (ex-info message (assoc data :failure :transport)))

(defn record [^ProcessHandle process]
  {:handle process :start (.orElse (.startInstant (.info process)) nil)})
(defn live? [{:keys [^ProcessHandle handle start]}]
  (and (.isAlive handle) (= start (.orElse (.startInstant (.info handle)) nil))))
(defn observe!
  "Follow owned thread-child lists once per process, retaining actual creation identities."
  [known]
  (loop [pending (vec (vals @known)) seen #{}]
    (when-let [owner (peek pending)]
      (let [^ProcessHandle handle (:handle owner) pid (.pid handle) identity [pid (:start owner)]
            pending (pop pending)]
        (if (or (seen identity) (not (live? owner))) (recur pending seen)
          (let [children
                (vec (keep (fn [pid]
                             (when-let [^ProcessHandle handle (.orElse (ProcessHandle/of pid) nil)]
                               (when-let [^ProcessHandle parent (.orElse (.parent handle) nil)]
                                 (when (and (= (.pid parent) (.pid ^ProcessHandle (:handle owner)))
                                            (= (:start owner) (:start (record parent))))
                                   (let [old (get @known pid)]
                                     (if (and old (live? old)) old (record handle)))))))
                           (procfs/child-pids pid)))]
            (swap! known #(reduce (fn [state child] (assoc state (.pid ^ProcessHandle (:handle child)) child)) % children))
            (recur (into pending children) (conj seen identity))))))))
(defn terminate! [known grace-ms]
  (observe! known)
  (doseq [[_ {:keys [^ProcessHandle handle] :as owner}] @known :when (live? owner)] (.destroy handle))
  (let [deadline (+ (System/nanoTime) (* 1000000 grace-ms))]
    (loop []
      (observe! known)
      (when (and (some live? (vals @known)) (< (System/nanoTime) deadline)) (Thread/sleep 10) (recur))))
  (doseq [[_ {:keys [^ProcessHandle handle] :as owner}] @known :when (live? owner)] (.destroyForcibly handle)))

(defn run!
  "Run an owned command; compiler callers select a two-minute watchdog and sanitized environment."
  ([command directory label] (run! command directory label {}))
  ([command directory label {:keys [timeout-ms grace-ms environment cwd] :or {timeout-ms 300000 grace-ms 15000}}]
   (b/require! (and (integer? timeout-ms) (pos? timeout-ms) (<= timeout-ms 300000)
                    (integer? grace-ms) (pos? grace-ms) (<= grace-ms 15000)) "invalid command watchdog")
   (let [directory (b/path directory) _ (Files/createDirectories directory (make-array java.nio.file.attribute.FileAttribute 0))
         stdout (.resolve directory (str label ".stdout")) stderr (.resolve directory (str label ".stderr"))
         builder (doto (ProcessBuilder. ^java.util.List (mapv str command))
                   (.redirectOutput (.toFile stdout)) (.redirectError (.toFile stderr)))
         _ (when environment (.clear (.environment builder)) (.putAll (.environment builder) environment))
         _ (when cwd (.directory builder (.toFile (b/path cwd))))
         process (.start builder)
         known (atom {(.pid process) (record (.toHandle process))})
         started (System/nanoTime) deadline (+ started (* timeout-ms 1000000))
         result (fn [timed-out] {:raw-exit-code (.exitValue process) :timed-out timed-out
                                 :seconds (/ (- (System/nanoTime) started) 1e9)
                                 :stdout (Files/readAllBytes stdout) :stderr (Files/readAllBytes stderr)})
         shutdown (Thread. (fn [] (terminate! known grace-ms) (.waitFor process 15 TimeUnit/SECONDS)))]
     (.addShutdownHook (Runtime/getRuntime) shutdown)
     (try
       (loop []
         (observe! known)
         (let [finished (.waitFor process 20 TimeUnit/MILLISECONDS) expired (>= (System/nanoTime) deadline)]
           (cond
             expired (do (terminate! known grace-ms) (.waitFor process)
                         (throw (transport-error "native preparation exceeded watchdog" (result true))))
             finished (do
                        (when (some live? (vals @known))
                          (terminate! known grace-ms) (throw (transport-error "native preparation left live descendants" (result false))))
                        (result false))
             :else (recur))))
       (finally
         (when (.isAlive process) (terminate! known grace-ms) (.waitFor process))
         (try (.removeShutdownHook (Runtime/getRuntime) shutdown) (catch IllegalStateException _ nil)))))))
