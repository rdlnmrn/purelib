(ns purelib.verification.pipe
  "Nonblocking supervisor endpoints and explicitly inherited child pipe endpoints."
  (:require [purelib.artifacts.bytes :as b] [purelib.verification.linux :as linux])
  (:import [java.lang.foreign Arena MemorySegment ValueLayout Linker$Option] [java.io Closeable]))

(set! *warn-on-reflection* true)

(def ^:private abi
  (delay {:pipe (linux/bind "pipe2" ValueLayout/JAVA_INT [ValueLayout/ADDRESS ValueLayout/JAVA_INT])
          :fcntl (linux/bind "fcntl" ValueLayout/JAVA_INT [ValueLayout/JAVA_INT ValueLayout/JAVA_INT ValueLayout/JAVA_INT] (Linker$Option/firstVariadicArg 2))
          :read (linux/bind "read" ValueLayout/JAVA_LONG [ValueLayout/JAVA_INT ValueLayout/ADDRESS ValueLayout/JAVA_LONG])
          :write (linux/bind "write" ValueLayout/JAVA_LONG [ValueLayout/JAVA_INT ValueLayout/ADDRESS ValueLayout/JAVA_LONG])}))
(declare close!)
(defrecord Pipe [read-fd write-fd arena buffer lock state]
  Closeable (close [this] (close! this)))
(defn close-write!
  "Drop the parent's writer after spawn so complete child exits produce EOF."
  [pipe]
  (locking (:lock pipe)
    (when-not (:write-closed @(:state pipe))
      (swap! (:state pipe) assoc :write-closed true) (linux/close! (:write-fd pipe)))))
(defn close-read!
  "Drop the parent's reader after the child has inherited its input endpoint."
  [pipe]
  (locking (:lock pipe)
    (when-not (:read-closed @(:state pipe))
      (swap! (:state pipe) assoc :read-closed true) (linux/close! (:read-fd pipe)))))
(defn closed? [pipe] (:closed @(:state pipe)))
(defn close! [pipe]
  (locking (:lock pipe)
    (when-not (closed? pipe)
      (swap! (:state pipe) assoc :closed true)
      (let [errors (into [] (keep (fn [operation] (try (operation) nil (catch Throwable error error))))
                         [#(close-write! pipe) #(close-read! pipe) #(.close ^Arena (:arena pipe))])]
        (when-let [error (first errors)]
          (doseq [other (rest errors)] (.addSuppressed ^Throwable error other))
          (throw error))))))
(defn- open-pipe! [direction]
  (with-open [temporary (Arena/ofConfined)]
    (let [fds (.allocate temporary 8 4) [result errno] (linux/call (:pipe @abi) [fds (int 524288)])]
      (b/require! (zero? result) (str "cannot create verification output pipe: errno " errno))
      (let [read-fd (.get fds ValueLayout/JAVA_INT 0) write-fd (.get fds ValueLayout/JAVA_INT 4)
            arena (Arena/ofShared)]
        (try
          (doseq [[fd operation flags] (if (= :input direction)
                                         [[read-fd 2 0] [write-fd 4 2048]]
                                         [[read-fd 4 2048] [write-fd 2 0]])]
            (let [[result errno] (linux/call (:fcntl @abi) [(int fd) (int operation) (int flags)])]
              (b/require! (not= -1 result) (str "cannot configure verification output pipe: errno " errno))))
          (assoc (->Pipe read-fd write-fd arena (.allocate arena 65536 1) (Object.)
                         (atom {:closed false :read-closed false :write-closed false})) :direction direction)
          (catch Throwable error
            (doseq [cleanup [#(linux/close! read-fd) #(linux/close! write-fd) #(.close arena)]]
              (try (cleanup) (catch Throwable other (.addSuppressed error other))))
            (throw error)))))))
(defn open!
  "Create an inherited child-output writer and nonblocking parent reader.

  Pass writer-path to spawn!, then close-write! immediately. Retain the reader
  until after child cleanup so early closure cannot change the child's exit."
  ^Closeable [] (open-pipe! :output))
(defn input!
  "Create an inherited child-input reader and nonblocking parent writer.

  Close the parent's reader after spawn. The child must also close the original
  inherited descriptor after redirecting stdin, retaining only descriptor zero."
  [] (open-pipe! :input))
(defn writer-path [pipe] (str "/proc/self/fd/" (:write-fd pipe)))
(defn reader-path [pipe] (str "/proc/self/fd/" (:read-fd pipe)))
(defn read!
  "Read available bytes, returning a byte count, :pending, or :eof."
  [pipe ^bytes buffer]
  (locking (:lock pipe)
    (b/require! (and (not (closed? pipe)) (not (:read-closed @(:state pipe)))) "verification output pipe is closed")
    (let [amount (min 65536 (alength buffer))
          _ (b/require! (pos? amount) "empty verification output buffer")
          [result errno] (linux/call (:read @abi) [(int (:read-fd pipe)) (:buffer pipe) (long amount)])]
      (cond (pos? result) (do (MemorySegment/copy ^MemorySegment (:buffer pipe) ValueLayout/JAVA_BYTE 0 buffer 0 (int result)) (int result))
            (zero? result) :eof
            (#{4 11} errno) :pending
            :else (throw (ex-info (str "cannot read verification output pipe: errno " errno) {}))))))
(defn write!
  "Write one bounded input reply without blocking the supervisor's watchdog.

  A full pipe or short write fails the exchange; callbacks must not wait on an
  unresponsive child. Replies may contain up to sixty-four KiB."
  [pipe ^bytes buffer]
  (locking (:lock pipe)
    (b/require! (and (= :input (:direction pipe)) (not (closed? pipe))
                     (not (:write-closed @(:state pipe))) (<= 1 (alength buffer) 65536)) "invalid or closed verification input pipe")
    (MemorySegment/copy buffer 0 ^MemorySegment (:buffer pipe) ValueLayout/JAVA_BYTE 0 (alength buffer))
    (let [[written errno] (linux/call (:write @abi) [(int (:write-fd pipe)) (:buffer pipe) (long (alength buffer))])]
      (b/require! (= written (alength buffer)) (str "cannot write complete verification input reply: errno " errno)))))
