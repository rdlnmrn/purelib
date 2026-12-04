(ns purelib.verification.lock
  "BSD flock ownership shared by completion processes."
  (:require [purelib.artifacts.bytes :as b] [purelib.verification.linux :as linux])
  (:import [java.lang.foreign Arena ValueLayout Linker$Option] [java.nio.file Files LinkOption]))

(set! *warn-on-reflection* true)

(def ^:private abi
  (delay {:open (linux/bind "open" ValueLayout/JAVA_INT [ValueLayout/ADDRESS ValueLayout/JAVA_INT ValueLayout/JAVA_INT] (Linker$Option/firstVariadicArg 2))
          :flock (linux/bind "flock" ValueLayout/JAVA_INT [ValueLayout/JAVA_INT ValueLayout/JAVA_INT])}))
(defn- with-file-lock! [filename operation wait? inheritable? f]
  (let [path (b/path filename) _ (Files/createDirectories (.getParent path) (make-array java.nio.file.attribute.FileAttribute 0))
        fd (with-open [arena (Arena/ofConfined)]
             ;; Open the named lock with O_NOFOLLOW and close on exec by default.
             (let [flags (bit-or 2 64 131072 (if inheritable? 0 524288))
                   [fd errno] (linux/call (:open @abi) [(.allocateFrom arena (str path)) (int flags) (int 384)])]
               (b/require! (not (neg? fd)) (str "cannot open completion lock: errno " errno)) fd))]
    (try
      (loop []
        (let [[code errno] (linux/call (:flock @abi) [(int fd) (int (bit-or 4 operation))])]
          (if (and (not (zero? code)) wait? (= errno 11)) (do (Thread/sleep 20) (recur))
            (b/require! (zero? code) (if (= errno 11) "another completion-check run is active in this worktree" (str "cannot lock completion checks: errno " errno))))))
      (f fd)
      (finally (linux/close! fd)))))
(defn with-lock!
  ([filename f] (with-lock! filename false f))
  ([filename wait? f] (with-file-lock! filename 2 wait? false (fn [_] (f)))))
(defn with-shared-lock!
  "Hold a nonblocking build read lease for artifact observation and publication."
  [filename f] (with-file-lock! filename 1 false false (fn [_] (f))))
(defn with-inheritable-lock!
  "Retain the same locked open-file description across an owned POSIX exec."
  [filename f] (with-file-lock! filename 2 false true f))
(defn exclusive-descriptor?
  "Observe an exclusive BSD flock on the actual lock inode without acquiring or converting it."
  [filename pid fd]
  (and (integer? fd) (<= 3 fd)
       (try
         (let [path (b/path filename)
               descriptor (b/path (str "/proc/" pid "/fd/" fd))
               named-lock? #(and (Files/isRegularFile path (into-array LinkOption [LinkOption/NOFOLLOW_LINKS]))
                                 (Files/isSameFile descriptor path))]
           (and (named-lock?)
                (re-find #"(?m)^lock:\s+\d+:\s+FLOCK\s+ADVISORY\s+WRITE\s"
                         (b/read-text (str "/proc/" pid "/fdinfo/" fd)))
                (named-lock?)))
         (catch java.io.IOException _ false))))

(defn verify-inherited!
  "Require ownership of the selected lock through an already locked inherited descriptor."
  [filename descriptor]
  (let [fd (try (Integer/parseInt descriptor) (catch Exception _ -1))]
    (b/require! (exclusive-descriptor? filename "self" fd) "invalid inherited exclusive build lock")
    fd))

(defn- ancestor-exclusive-lease [filename]
  (loop [^java.lang.ProcessHandle handle (.orElse (.parent (java.lang.ProcessHandle/current)) nil)]
    (when handle
      (let [pid (.pid handle)
            fd-dir (b/path (str "/proc/" pid "/fd"))
            found (try
                    (when (Files/isDirectory fd-dir (into-array LinkOption [LinkOption/NOFOLLOW_LINKS]))
                      (with-open [stream (Files/list fd-dir)]
                        (some (fn [^java.nio.file.Path entry]
                                (let [fd (try (Integer/parseInt (str (.getFileName entry)))
                                              (catch Exception _ -1))]
                                  (when (exclusive-descriptor? filename pid fd)
                                    [pid fd])))
                              (iterator-seq (.iterator stream)))))
                    (catch java.io.IOException _ nil))]
        (or found (recur (.orElse (.parent handle) nil)))))))

(defn with-ancestor-or-shared-lock!
  "Reuse an owning ancestor process's exclusive build lease (e.g. Lake verifyTooling
   under scripts/run-lake.sh), or acquire a nonblocking shared read lock standalone."
  [filename f]
  (if-some [[pid fd] (ancestor-exclusive-lease filename)]
    (let [result (f)]
      (b/require! (exclusive-descriptor? filename pid fd)
                  "ancestor exclusive build lease ended while reading artifacts")
      result)
    (with-shared-lock! filename f)))
