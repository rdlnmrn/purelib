(ns purelib.verification.children
  "Kernel-owned children for a dedicated, serialized Linux verification driver.

  Spawn through libc rather than ProcessBuilder: the JVM's process reaper must
  never race this scope's waitpid, and POSIX signal status must remain available.
  The caller may have JVM service threads, but no other application threads or
  pre-existing children. Do not embed this boundary in a concurrent application."
  (:require [clojure.string :as str] [purelib.artifacts.bytes :as b] [purelib.procfs :as procfs]
            [purelib.verification.linux :as linux])
  (:import [java.lang.foreign Arena MemorySegment ValueLayout Linker$Option]
           [java.lang ProcessHandle] [java.nio.file Files Path]))

(set! *warn-on-reflection* true)

(defonce ^:private active (atom nil))
(def ^:private abi
  (delay
    {:prctl (linux/bind "prctl" ValueLayout/JAVA_INT [ValueLayout/JAVA_INT ValueLayout/JAVA_LONG ValueLayout/JAVA_LONG ValueLayout/JAVA_LONG ValueLayout/JAVA_LONG]
                        (Linker$Option/firstVariadicArg 1))
     :spawn (linux/bind "posix_spawnp" ValueLayout/JAVA_INT (repeat 6 ValueLayout/ADDRESS))
     :wait (linux/bind "waitpid" ValueLayout/JAVA_INT [ValueLayout/JAVA_INT ValueLayout/ADDRESS ValueLayout/JAVA_INT])
     :actions-init (linux/bind "posix_spawn_file_actions_init" ValueLayout/JAVA_INT [ValueLayout/ADDRESS])
     :actions-destroy (linux/bind "posix_spawn_file_actions_destroy" ValueLayout/JAVA_INT [ValueLayout/ADDRESS])
     :actions-dup (linux/bind "posix_spawn_file_actions_adddup2" ValueLayout/JAVA_INT [ValueLayout/ADDRESS ValueLayout/JAVA_INT ValueLayout/JAVA_INT])
     :actions-close (linux/bind "posix_spawn_file_actions_addclose" ValueLayout/JAVA_INT [ValueLayout/ADDRESS ValueLayout/JAVA_INT])
     :kill (linux/bind "kill" ValueLayout/JAVA_INT [ValueLayout/JAVA_INT ValueLayout/JAVA_INT])}))

(defn- call [kind args]
  (linux/call (get @abi kind) args))
(defn- prctl! [operation argument]
  (let [[result errno] (call :prctl [(int operation) (long argument) (long 0) (long 0) (long 0)])]
    (b/require! (zero? result) (str "cannot change/inspect child subreaper setting: errno " errno))))
(defn subreaper
  "Read the actual process-wide Linux child-subreaper flag."
  []
  (with-open [arena (Arena/ofConfined)]
    (let [value (.allocate arena ValueLayout/JAVA_INT)]
      (prctl! 37 (.address value)) (.get value ValueLayout/JAVA_INT 0))))
(defn- owner-identity [pid] (select-keys (procfs/stat pid) [:started :group :session]))
(defn- namespace-id [] (str (Files/readSymbolicLink (b/path "/proc/self/ns/pid"))))
(defn children
  "Read all native threads' children, tolerating only confirmed vanished procfs entries."
  []
  (with-open [tasks (Files/newDirectoryStream (b/path "/proc/self/task"))]
    (into #{} (mapcat (fn [^Path task]
                       (let [path (.resolve task "children")]
                         (try (mapv #(Long/parseLong %) (remove str/blank? (str/split (b/read-text path) #"\s+")))
                              (catch java.io.IOException error
                                (if (Files/notExists path b/no-links) [] (throw error)))))))
          (iterator-seq (.iterator tasks)))))
(defn- application-threads []
  (remove (fn [^Thread thread]
            (or (= thread (Thread/currentThread))
                (and (.isDaemon thread) (#{"system" "InnocuousThreadGroup"} (some-> thread .getThreadGroup .getName)))))
          (keys (Thread/getAllStackTraces))))
(defn- check! [scope]
  (b/require! (and (= scope @active) (= (:pid scope) (.pid (ProcessHandle/current)))
                   (= (:identity scope) (owner-identity (:pid scope))) (= (:namespace scope) (namespace-id)))
              "stage supervisor identity or PID namespace changed"))
(defn- require-thread! [scope]
  (b/require! (and (= scope @active) (= (:thread scope) (Thread/currentThread)))
              "stage supervision requires its original active calling thread"))
(defn- require-caller! [scope] (require-thread! scope) (check! scope))
(defn- c-array [^Arena arena values]
  (let [array (.allocate arena (* 8 (inc (count values))) 8)]
    (doseq [[index value] (map-indexed vector values)]
      (.setAtIndex array ValueLayout/ADDRESS (long index) (.allocateFrom arena ^String value)))
    (.setAtIndex array ValueLayout/ADDRESS (count values) MemorySegment/NULL) array))
(defn- c-string? [s] (and (string? s) (not (str/includes? s "\u0000"))))
(defn spawn!
  "Launch one stage in a fresh session with exact argv, cwd, environment and log.

  The fixed shell only redirects descriptors and changes directory. All paths
  and command arguments travel as positional parameters, never shell source.
  Output or error :inherit keeps its existing descriptor and offset; a nil error
  merges stderr into the selected stdout. Optional :close-fds names inherited
  pipe descriptors to close after redirection; its fixed Bash wrapper never
  evaluates command arguments or descriptor text as shell source."
  [scope command {:keys [cwd environment output input error descriptors file-actions-abi close-fds]
                  :or {cwd (System/getProperty "user.dir") environment (into {} (System/getenv))}}]
  (locking (:lock scope)
    (require-caller! scope)
    (b/require! (not (:cancelled @(:state scope))) "stage scope was cancelled")
    (b/require! (empty? (application-threads)) "stage supervision requires a dedicated application thread")
    (b/require! (and (seq command) (every? c-string? command) (not (str/blank? (first command)))
                     (or (= :inherit output) (and output (c-string? (str output))))
                     (c-string? (str cwd)) (or (nil? input) (c-string? (str input)))
                     (or (= :inherit error) (nil? error) (c-string? (str error))) (map? environment)
                     (every? (fn [[k v]] (and (c-string? k) (not (str/blank? k)) (not (str/includes? k "=")) (c-string? v))) environment))
                "invalid native stage command, path or environment")
    (b/require! (or (nil? close-fds)
                    (and (vector? close-fds) (= (count close-fds) (count (set close-fds)))
                         (every? #(and (integer? %) (<= 3 % Integer/MAX_VALUE)) close-fds)))
                "invalid inherited pipe descriptors")
    (when descriptors
      (b/require! (and (vector? descriptors) (= 3 (count descriptors))
                       (= (count (remove nil? descriptors)) (count (set (remove nil? descriptors))))
                       (every? #(or (nil? %) (and (integer? %) (<= 3 % Integer/MAX_VALUE))) descriptors)
                       (integer? (:file-actions-size file-actions-abi)) (<= 1 (:file-actions-size file-actions-abi) 65536)
                       (#{1 2 4 8 16} (:file-actions-align file-actions-abi)))
                  "invalid received stage descriptors or native file-action ABI"))
    (b/require! (nil? (:leader @(:state scope))) "a child scope owns exactly one stage")
    (let [output (when-not (= :inherit output) (b/path output))
          _ (when output (Files/createDirectories (.getParent output) (make-array java.nio.file.attribute.FileAttribute 0)))
          error-mode (cond (= :inherit error) "inherit" error "path" :else "merge")
          duplex? (seq close-fds)
          redirect "if [ -n \"$output\" ]; then exec > \"$output\"; fi; case \"$error_mode\" in path) exec 2> \"$error\";; merge) exec 2>&1;; inherit) :;; esac; if [ -n \"$input\" ]; then exec < \"$input\"; fi; "
          script (str "output=$1; cwd=$2; input=$3; error=$4; error_mode=$5; "
                      (if duplex? "close_count=$6; shift 6; " "shift 5; ") redirect
                      (when duplex? "while [ \"$close_count\" -gt 0 ]; do fd=$1; shift; exec {fd}>&-; close_count=$((close_count - 1)); done; ")
                      "cd -- \"$cwd\" || exit 125; exec \"$@\"")
          command (into ["/usr/bin/setsid" "--" (if duplex? "/bin/bash" "/bin/sh") "-c" script
                         "purelib-stage" (if output (str output) "") (str (b/path cwd)) (if input (str (b/path input)) "")
                         (if (= "path" error-mode) (str (b/path error)) "") error-mode]
                        (concat (when duplex? (cons (str (count close-fds)) (map str close-fds))) command))]
      (with-open [arena (Arena/ofConfined)]
        (let [pid (.allocate arena ValueLayout/JAVA_INT)
              actions (when descriptors (.allocate arena (long (:file-actions-size file-actions-abi)) (long (:file-actions-align file-actions-abi))))]
          (when actions (let [[code _] (call :actions-init [actions])]
                          (b/require! (zero? code) (str "cannot initialize stage descriptor actions: errno " code))))
          (try
            (doseq [[target source] (map-indexed vector descriptors)]
              (let [[code _] (if source (call :actions-dup [actions (int source) (int target)])
                                  (call :actions-close [actions (int target)]))]
                (b/require! (zero? code) (str "cannot retain stage descriptor: errno " code))))
            (let [[result _] (call :spawn [pid (.allocateFrom arena ^String (first command)) (or actions MemorySegment/NULL) MemorySegment/NULL
                                          (c-array arena command) (c-array arena (mapv (fn [[k v]] (str k "=" v)) environment))])]
              ;; posix_spawn returns its error number directly, independently of errno.
              (b/require! (zero? result) (str "cannot spawn verification stage: errno " result))
              (let [leader (.get pid ValueLayout/JAVA_INT 0)]
                (swap! (:state scope) assoc :leader leader) leader))
            (finally (when actions (call :actions-destroy [actions])))))))))
(defn- remember! [scope pid status]
  (let [signal (bit-and status 127) exited? (zero? signal)
        _ (b/require! (or exited? (< signal 127)) "unexpected stopped/continued child wait status")
        result {:pid pid :wait-status status :raw-exit-code (if exited? (bit-and 255 (bit-shift-right status 8)) (- signal))}]
    (swap! (:state scope) assoc-in [:exits pid] result)
    (when (and (= pid (:leader @(:state scope))) (:on-exit scope))
      (try ((:on-exit scope) result) (catch Throwable error (swap! (:state scope) update :errors conj error))))
    result))
(defn- wait-one! [scope pid]
  (with-open [arena (Arena/ofConfined)]
    (let [status (.allocate arena ValueLayout/JAVA_INT)
          [result errno] (call :wait [(int pid) status (int 1)])]
      (cond (pos? result) (remember! scope result (.get status ValueLayout/JAVA_INT 0))
            (zero? result) :live
            (= errno 10) :empty
            (= errno 4) :interrupted
            :else (throw (ex-info (str "cannot reap verification child: errno " errno) {}))))))
(defn- poll-leader! [scope]
  (let [pid (:leader @(:state scope))]
    (b/require! pid "stage has not been spawned")
    (or (get (:exits @(:state scope)) pid)
        (let [result (wait-one! scope pid)]
          (b/require! (not= :empty result) "stage owning wait was lost")
          (when (map? result) result)))))
(defn poll!
  "Collect the stage leader's raw POSIX exit before inspecting cleanup metadata."
  [scope]
  (locking (:lock scope)
    (require-thread! scope)
    ;; waitpid only collects our actual retained kernel child. It does not use
    ;; procfs ownership metadata to claim or signal any other process.
    (let [result (poll-leader! scope)] (check! scope) result)))
(defn status
  "Read one coherent immutable snapshot of the supervisor lifecycle."
  [scope] @(:state scope))
(defn cancelled? [scope] (:cancelled (status scope)))
(defn closed? [scope] (:closed (status scope)))
(defn- termination-deadline [scope grace-ms]
  (let [deadline (+ (System/nanoTime) (* 1000000 grace-ms))]
    (:termination-deadline
      (swap! (:state scope) update :termination-deadline #(or % deadline)))))
(defn- drain! [scope terminate? grace-ms]
  (let [deadline (when terminate? (termination-deadline scope grace-ms)) signalled (volatile! #{}) interrupted (volatile! false)]
    (try
      (loop []
        (check! scope)
        (when terminate?
          (let [signal (if (>= (System/nanoTime) deadline) 9 15)]
            (doseq [pid (children) :let [key [pid (:started (procfs/stat pid)) signal]] :when (not (contains? @signalled key))]
              ;; An unreaped direct child cannot have its PID recycled.
              (let [[result errno] (call :kill [(int pid) (int signal)])]
                (b/require! (or (zero? result) (= errno 3)) (str "cannot terminate owned child: errno " errno)))
              (vswap! signalled conj key))))
        (let [result (wait-one! scope -1)]
          (when (not= :empty result)
            (when (= :live result)
              (b/require! terminate? "stage supervisor still owns live descendants")
              (try (Thread/sleep 10) (catch InterruptedException _ (vreset! interrupted true))))
            (recur))))
      (finally (when @interrupted (.interrupt (Thread/currentThread)))))))
(defn terminate!
  "Stop and reap the owned stage, retaining its actual raw exit and adoption scope."
  [scope grace-ms]
  (b/require! (and (integer? grace-ms) (<= 1 grace-ms 15000)) "invalid child termination grace")
  (locking (:lock scope)
    (require-thread! scope)
    (poll-leader! scope)
    (check! scope)
    (drain! scope true grace-ms)
    (get (:exits @(:state scope)) (:leader @(:state scope)))))
(defn- finish-leader!
  "Keep the owning wait if procfs failed during cleanup.

  A successful nonblocking wait for this exact PID proves that it is still our
  unreaped direct child. Only that child may be signalled by this fallback."
  [scope grace-ms]
  (let [pid (:leader @(:state scope)) deadline (termination-deadline scope grace-ms) interrupted (volatile! false)]
    (try
      (when (and pid (not (contains? (:exits @(:state scope)) pid)))
        (loop [sent nil]
          (let [result (wait-one! scope pid)]
            (b/require! (not= :empty result) "stage owning wait was lost during fallback cleanup")
            (when-not (map? result)
              (let [signal (if (>= (System/nanoTime) deadline) 9 15)]
                (when (and (= :live result) (not= signal sent))
                  (let [[result errno] (call :kill [(int pid) (int signal)])]
                    (b/require! (or (zero? result) (= errno 3)) (str "cannot stop actual stage child: errno " errno))))
                (try (Thread/sleep 10) (catch InterruptedException _ (vreset! interrupted true)))
                (recur (if (= :live result) signal sent)))))))
      (finally (when @interrupted (.interrupt (Thread/currentThread)))))))
(defn- finish! [scope terminate? grace-ms]
  (locking (:lock scope)
    (when-not (:closed @(:state scope))
      ;; Interrupted NIO operations must not prevent durable raw-exit callbacks.
      (let [interrupted (Thread/interrupted) cleaned (volatile! false)]
        (try
          (when (:leader @(:state scope))
            (try (poll-leader! scope) (check! scope) (catch Throwable error (swap! (:state scope) update :errors conj error))))
          (try (drain! scope terminate? grace-ms) (vreset! cleaned true)
               (catch Throwable error
                 (swap! (:state scope) update :errors conj error)
                 (try (drain! scope true grace-ms) (vreset! cleaned true)
                      (catch Throwable cleanup (swap! (:state scope) update :errors conj cleanup)))))
          (when-not @cleaned
            (try (finish-leader! scope grace-ms) (catch Throwable error (swap! (:state scope) update :errors conj error))))
          (when @cleaned
            (try (check! scope) (prctl! 36 (:previous scope))
                 (catch Throwable error (swap! (:state scope) update :errors conj error)))
            (swap! (:state scope) assoc :closed true) (reset! active nil))
          (finally (when interrupted (.interrupt (Thread/currentThread)))))))))
(defn- shutdown! [scope grace-ms]
  (locking (:lock scope)
    (when-not (:closed @(:state scope))
      (swap! (:state scope) assoc :cancelled true)
      (.interrupt ^Thread (:thread scope))
      (finish! scope true grace-ms))
    ;; The interrupted caller may win cleanup while this registered hook is
    ;; starting. Its shutdown observer still must publish the completed wait.
    (when-let [callback (:on-shutdown scope)]
      (try (callback scope) (catch Throwable error (swap! (:state scope) update :errors conj error))))
    (when (seq (:errors @(:state scope)))
      (.println System/err (str "verification shutdown cleanup: " (str/join "; " (map #(.getMessage ^Throwable %) (:errors @(:state scope)))))))))
(defn within!
  "Own one serialized stage and restore adoption only after every child is reaped.

  A returned leader exit of zero does not forgive live descendants, callback
  errors or failed cleanup. An exception from the body retains precedence;
  subsequent cleanup errors are attached to it."
  [f {:keys [grace-ms on-exit on-shutdown] :or {grace-ms 15000}}]
  (b/require! (and (integer? grace-ms) (<= 1 grace-ms 15000)) "invalid child termination grace")
  (when (.isInterrupted (Thread/currentThread)) (throw (InterruptedException. "verification caller was already interrupted")))
  (b/require! (compare-and-set! active nil ::opening) "verification child scope is already active")
  (let [opened (volatile! false) failure (volatile! nil) result (volatile! nil)]
    (try
      (b/require! (and (empty? (application-threads)) (empty? (children)))
                  "stage supervision requires a dedicated application thread without pre-existing children")
      (let [pid (.pid (ProcessHandle/current)) scope {:pid pid :thread (Thread/currentThread) :identity (owner-identity pid)
             :namespace (namespace-id) :previous (subreaper) :on-exit on-exit :on-shutdown on-shutdown
             :lock (Object.) :state (atom {:leader nil :exits {} :errors [] :closed false :cancelled false :termination-deadline nil})}
            hook (Thread. #(shutdown! scope grace-ms) "verification-child-shutdown")]
        (b/require! (= pid (Long/parseLong (str/trim (first (str/split (b/read-text "/proc/self/stat") #"\(")))))
                    "stage supervision requires procfs in the caller's PID namespace")
        (prctl! 36 1) (vreset! opened true) (reset! active scope)
        (try
          (.addShutdownHook (Runtime/getRuntime) hook)
          (vreset! result (f scope))
          (catch Throwable error (vreset! failure error))
          (finally
            (finish! scope (or (boolean @failure) (:cancelled @(:state scope))) grace-ms)
            (when (:closed @(:state scope))
              (try (.removeShutdownHook (Runtime/getRuntime) hook) (catch IllegalStateException _ nil)))))
        (let [{:keys [errors exits leader]} (status scope)]
          (when (seq errors)
            (if-let [error @failure]
              (doseq [other errors] (.addSuppressed ^Throwable error other))
              (vreset! failure (ex-info (str/join "; " (map #(.getMessage ^Throwable %) errors))
                                      {:raw-exit (get exits leader) :errors errors} (first errors))))))
        (when @failure (throw @failure))
        @result)
      (finally
        ;; A failed cleanup retains both the scope lock and the adoption flag.
        (when-not @opened (reset! active nil))
        (when (instance? InterruptedException @failure) (.interrupt (Thread/currentThread)))))))
