(ns purelib.verification.module-service
  "Scoped reusable compiler workers with exact caller descriptors and owned cancellation."
  (:refer-clojure :exclude [run!])
  (:require [clojure.edn :as edn] [clojure.string :as str] [purelib.artifacts.bytes :as b] [purelib.kernel.native :as native]
            [purelib.process :as process] [purelib.resources :as resources] [purelib.verification.children :as children]
            [purelib.verification.descriptors :as descriptors] [purelib.verification.linux :as linux]
            [purelib.verification.module :as module] [purelib.toolchain.files :as files])
  (:import [java.nio.file Files Path OpenOption FileVisitOption]
           [java.nio.file.attribute FileAttribute PosixFilePermissions]))

(set! *warn-on-reflection* true)

(def worker-reservation (* 512 1024 1024))
(def compiler-reservation (* 2 resources/gib))
(defn- requested-cpus [environment cpus]
  (let [raw (get environment "LEAN_NUM_THREADS")]
    (if (and (string? raw) (re-matches #"[1-9][0-9]*" raw))
      (min cpus (Long/parseLong raw))
      cpus)))
(defn budget
  "Reuse the Core compiler's whole-process reservation and include each worker JVM.

  CPU affinity, LEAN_NUM_THREADS and available memory bound the reusable compiler pool."
  ([environment] (budget environment (resources/cpus) (resources/available-memory)))
  ([environment cpus available]
   (let [cpus (requested-cpus environment cpus)
         memory (or available (* 16 resources/gib))
         reserve resources/gib
         slots (quot (max 0 (- memory reserve)) (+ compiler-reservation worker-reservation))
         _ (b/require! (pos? slots) "insufficient memory headroom for a compiler and its shared JVM worker")]
     {:workers (int (min cpus slots)) :memory-bytes memory :controller-reservation-bytes reserve
      :compiler-reservation-bytes compiler-reservation :worker-reservation-bytes worker-reservation})))
(defn environment
  "Keep a live pool address in execution context, outside artifact identity."
  [pool inherited]
  (assoc inherited "CCL_MODULE_DIRECTORY" (:directory pool) "CCL_MODULE_WORKERS" (str (:workers pool))))

(defn- invocation! [fd abi]
  (descriptors/write! fd (byte-array [(byte (int \R))]))
  (when-let [{:keys [reports cwd command environment] :as request} (descriptors/receive! fd)]
    (try
      (let [planned (module/plan (first command) (subvec command 1) environment)
            _ (b/require! (= :source (:mode planned)) "compiler service accepts source compilation only")
            result (module/run! command (:module planned) reports
                                ;; A compiler may invoke a nested compiler. Do not
                                ;; let it queue behind itself in this fixed pool.
                                {:cwd cwd :environment (dissoc environment "CCL_MODULE_DIRECTORY" "CCL_MODULE_WORKERS")
                                 :descriptors (:descriptors request)
                                 :file-actions-abi abi :timeout (:timeout planned) :cancelled? #(descriptors/cancelled? fd)
                                 :diagnostic nil})]
        ;; Request cancellation interrupts that invocation, not this reusable worker.
        (Thread/interrupted)
        (descriptors/reply! fd (get result "exit_code")
                            (str/join "" (map #(str % "\n") (concat (get result "diagnostics")
                                                                 (map #(str "module " (:module planned) ": " %) (get result "errors")))))))
      (finally (Thread/interrupted) (descriptors/close-descriptors! (:descriptors request))))))
(defn worker!
  "Serve one compiler at a time on this JVM's original application thread."
  [socket abi]
  (descriptors/validate-abi! abi)
  (let [listener (descriptors/listener! socket)]
    (try
      (loop []
        (if-let [fd (descriptors/accept! listener)]
          (try
            (try (invocation! fd abi)
                 (catch Throwable error
                   (Thread/interrupted)
                   (when-not (:client-closed (ex-data error))
                     (.println System/err (str "module request failed: " (.getMessage error))))
                   (try (descriptors/reply! fd 125) (catch Throwable _ nil))))
            (finally (linux/close! fd)))
          (Thread/sleep 5))
        (b/require! (empty? (children/children)) "module worker retained unexpected children")
        (recur))
      (finally (linux/close! listener) (Files/deleteIfExists (b/path socket))))))
(defn worker-command [socket abi-file]
  [(str (System/getProperty "java.home") "/bin/java") "--enable-native-access=ALL-UNNAMED"
   "-XX:-UsePerfData" "-Xms32m" "-Xmx256m" "-XX:ActiveProcessorCount=2"
   "-cp" (System/getProperty "java.class.path") "clojure.main" "-m" "purelib.verification.module-service"
   "worker" (str socket) (str abi-file)])
(defn- close! [state]
  (locking state
    (when-not (:closed @state)
      (swap! state assoc :closed true)
      (let [owners (:owners @state) interrupted (volatile! (Thread/interrupted)) errors (volatile! [])]
        (try
          (doseq [owner owners] (.destroy ^Process (:process owner)))
          ;; Each active worker keeps adoption until its compiler and detached
          ;; descendants have been reaped. Give all workers that same grace.
          (let [deadline (+ (System/nanoTime) 17000000000)]
            (loop []
              (when (and (some #(.isAlive ^Process (:process %)) owners) (< (System/nanoTime) deadline))
                (try (Thread/sleep 10) (catch InterruptedException _ (vreset! interrupted true))) (recur))))
          (doseq [owner owners]
            (try (process/finish! owner 1 (fn []))
                 (catch Throwable error (vswap! errors conj error))
                 (finally (when (Thread/interrupted) (vreset! interrupted true)))))
          (when (seq @errors) (throw (ex-info "module worker cleanup failed" {:errors (mapv #(.getMessage ^Throwable %) @errors)} (first @errors))))
          (finally (when @interrupted (.interrupt (Thread/currentThread)))))))))
(defn with-workers!
  "Own a fixed worker pool for a complete build and close every worker before returning.

  The client path selects a transport executable, not compiler policy. At most
  :workers JVMs are started; their heaps are 256 MiB each. The caller supplies a
  reservation for native compilers and these workers before choosing this count.
  Run this concurrent controller below verification.driver, whose kernel adoption
  boundary also owns children orphaned by an uncatchable worker/controller kill."
  [{:keys [client workers directory] :or {workers 1}} f]
  (b/require! (and client (integer? workers) (<= 1 workers 256)) "invalid module worker pool")
  (let [abi (descriptors/validate-abi! (edn/read-string (:stdout (files/run! [client "--abi"] {:capture? true}))))
        directory (b/path directory) _ (Files/createDirectories directory (make-array FileAttribute 0))
        sockets (Files/createTempDirectory "ccl-mod-" (into-array FileAttribute [(PosixFilePermissions/asFileAttribute (PosixFilePermissions/fromString "rwx------"))]))
        abi-file (.resolve sockets "ABI.edn") _ (Files/writeString abi-file (pr-str abi) (make-array OpenOption 0))
        state (atom {:owners [] :closed false}) hook (Thread. #(close! state) "module-workers-shutdown")]
    (.addShutdownHook (Runtime/getRuntime) hook)
    (try
      (doseq [slot (range workers)]
        (let [socket (.resolve sockets (str slot ".sock")) log (.resolve directory (str "module-worker-" slot ".log"))
              builder (doto (ProcessBuilder. ^java.util.List (worker-command socket abi-file))
                        (.redirectErrorStream true) (.redirectOutput (.toFile log)))
              child (.start builder) pid (.pid child)]
          (swap! state update :owners conj {:process child :pid pid :grace-ms 15000 :known (atom {pid (native/record (.toHandle child))}) :socket socket})))
      (let [deadline (+ (System/nanoTime) 60000000000)]
        (loop []
          (b/require! (every? #(.isAlive ^Process (:process %)) (:owners @state)) "module worker failed during startup; inspect worker logs")
          (when-not (every? #(Files/exists ^Path (:socket %) b/no-links) (:owners @state))
            (b/require! (< (System/nanoTime) deadline) "module workers did not become ready")
            (Thread/sleep 10) (recur))))
      (let [result (f {:client (str client) :directory (str sockets) :workers workers
                       :pids (mapv :pid (:owners @state))})]
        (b/require! (every? #(.isAlive ^Process (:process %)) (:owners @state)) "module worker exited during the build; inspect worker logs") result)
      (finally
        (try (close! state)
             (finally
               (try (.removeShutdownHook (Runtime/getRuntime) hook) (catch IllegalStateException _ nil))
               (with-open [paths (Files/walk sockets (make-array FileVisitOption 0))]
                 (doseq [path (reverse (sort (iterator-seq (.iterator paths))))] (Files/deleteIfExists path)))))))))
(defn command [pool reports command]
  (into [(:client pool) (:directory pool) (str (:workers pool)) (str reports)] command))
(defn -main [mode socket abi-file]
  (try
    (b/require! (= "worker" mode) "expected worker SOCKET ABI")
    (worker! socket (edn/read-string (b/read-text abi-file)))
    (catch Throwable error (.println System/err (str "module worker failed: " (.getMessage error))) (System/exit 1))))
