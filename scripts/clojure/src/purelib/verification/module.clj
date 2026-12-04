(ns purelib.verification.module
  "Individual module execution with kernel-owned cleanup and durable raw-exit reports."
  (:refer-clojure :exclude [run!])
  (:require [clojure.data.json :as json] [clojure.string :as str]
            [purelib.artifacts.bytes :as b] [purelib.json :as j]
            [purelib.verification.children :as children])
  (:import [java.lang ProcessHandle] [java.nio.file Files Path OpenOption CopyOption StandardCopyOption]
           [java.nio.file.attribute PosixFilePermissions FileAttribute]
           [java.nio.channels FileChannel] [java.nio.charset StandardCharsets]))

(set! *warn-on-reflection* true)

(def default-timeout 120.0)
(def termination-grace 15.0)
(def performance-target 30.0)

(defn selected-timeout
  "Read a finite positive decimal module deadline, retaining the 120s default and 300s bound."
  [environment]
  (let [message "CCL_MODULE_TIMEOUT_SECONDS must be a finite number in (0, 300]"
        value (get environment "CCL_MODULE_TIMEOUT_SECONDS" "120")
        value (if (number? value) (str value) value)]
    (b/require! (string? value) message)
    (let [text (str/replace value #"(?U)^\s+|\s+$" "")
          text (str/join (map (fn [point]
                                (if (= (Character/getType (int point)) Character/DECIMAL_DIGIT_NUMBER)
                                  (str (Character/digit (int point) 10)) (String. (Character/toChars (int point)))))
                              (iterator-seq (.iterator (.codePoints ^String text)))))
          _ (b/require! (re-matches #"[+-]?(?:[0-9](?:_?[0-9])*(?:\.(?:[0-9](?:_?[0-9])*)?)?|\.[0-9](?:_?[0-9])*)(?:[eE][+-]?[0-9](?:_?[0-9])*)?" text) message)
          seconds (Double/parseDouble (str/replace text "_" ""))]
      (b/require! (and (Double/isFinite seconds) (< 0 seconds) (<= seconds 300)) message) seconds)))
(defn- finite-positive? [value maximum]
  (and (number? value) (Double/isFinite (double value)) (< 0 value) (<= value maximum)))
(defn plan
  "Separate ordinary source compilation from queries, servers and executed programs."
  [compiler arguments environment]
  (let [sources (filterv #(and (str/ends-with? % ".lean") (not (str/starts-with? % "-"))) arguments)
        command (into [compiler] arguments)]
    (if (or (empty? sources) (some #{"--run" "--server" "--worker"} arguments))
      {:mode :direct :command command}
      {:mode :source :command command :module (str/join "," sources) :timeout (selected-timeout environment)})))
(defn- messages [errors]
  (vec (distinct (for [error errors
                      cause (tree-seq #(seq (.getSuppressed ^Throwable %)) #(seq (.getSuppressed ^Throwable %)) error)]
                  (or (.getMessage ^Throwable cause) (.getName (class cause)))))))
(defn- publish! [^Path directory target report]
  (let [temporary (Files/createTempFile directory ".module-" ".partial"
                    (into-array FileAttribute [(PosixFilePermissions/asFileAttribute (PosixFilePermissions/fromString "rw-------"))]))]
    (try
      (with-open [out (Files/newBufferedWriter temporary StandardCharsets/UTF_8 (make-array OpenOption 0))]
        (json/write report out :escape-unicode true :escape-slash false) (.write out "\n"))
      (with-open [channel (FileChannel/open temporary (into-array OpenOption [java.nio.file.StandardOpenOption/WRITE]))] (.force channel true))
      (Files/move temporary target (into-array CopyOption [StandardCopyOption/ATOMIC_MOVE StandardCopyOption/REPLACE_EXISTING]))
      (finally (Files/deleteIfExists temporary)))))
(defn run!
  "Run one module, returning its operational report after every owned child is reaped.

  Inherited descriptors retain their offsets and separation. Explicit output and
  error paths use ordinary stage redirection. A zero TERM-handler exit remains
  a timeout; detached descendants and receipt failures cannot become success."
  ([command module directory] (run! command module directory {}))
  ([command module directory {:keys [timeout grace output error receipt-path target-seconds diagnostic]
                              :or {timeout default-timeout grace termination-grace output :inherit
                                   target-seconds performance-target diagnostic #(.println System/err %)}
                              :as options}]
   (b/require! (and (seq command) (every? string? command) (string? module) (seq module)
                    (finite-positive? timeout 300) (finite-positive? grace 15)
                    (or (nil? target-seconds) (and (number? target-seconds) (Double/isFinite (double target-seconds)) (<= 0 target-seconds))))
               "invalid module command, watchdog or performance target")
   (let [directory (b/path directory) _ (Files/createDirectories directory (make-array FileAttribute 0))
         target (if receipt-path (b/path receipt-path) (.resolve directory (str (java.util.UUID/randomUUID) ".json")))
         _ (Files/createDirectories (.getParent target) (make-array FileAttribute 0))
         started (System/nanoTime) deadline (+ started (long (Math/ceil (* 1e9 (double timeout)))))
         grace-ms (long (Math/ceil (* 1000 (double grace))))
         state (atom {:raw nil :timed-out false :interrupted false :errors [] :diagnostics [] :report nil :scope nil})
         emit! (fn [text] (swap! state update :diagnostics conj text) (when diagnostic (diagnostic text)))
         finish! (fn []
                   (locking state
                     (or (:report @state)
                         (let [{:keys [raw timed-out interrupted errors]} @state
                               seconds (/ (- (System/nanoTime) started) 1e9)
                               code (cond interrupted 130 timed-out 124 (seq errors) 1 (nil? raw) 1 (neg? raw) (- 128 raw) :else raw)
                               warning (when (and target-seconds (>= seconds target-seconds))
                                         (format "module %s: %.3fs (target <%ss); profile before integration into master" module seconds target-seconds))
                               report {"module" module "command" (vec command) "supervisor_pid" (.pid (ProcessHandle/current)) "raw_exit_code" raw "exit_code" code
                                       "timed_out" timed-out "interrupted" interrupted "errors" (messages errors) "seconds" seconds
                                       "diagnostics" (cond-> (:diagnostics @state) warning (conj warning))
                                       "wall_timeout_seconds" timeout "termination_grace_seconds" grace}]
                           (try (publish! directory target report)
                             (catch Throwable error
                               (throw (ex-info "cannot publish module execution receipt" {:report report :receipt (str target)} error))))
                           (swap! state assoc :report report) report))))]
     (try
       (children/within!
         (fn [scope]
           (swap! state assoc :scope scope)
           (children/spawn! scope command
                            (merge (select-keys options [:cwd :environment :input :descriptors :file-actions-abi]) {:output output
                                    :error (if (contains? options :error) error (when (= :inherit output) :inherit))}))
           (loop []
             (when (and (:cancelled? options) ((:cancelled? options)))
               (throw (InterruptedException. "module caller disconnected or cancelled")))
             (or (children/poll! scope)
                 (if (>= (System/nanoTime) deadline)
                   (do (swap! state assoc :timed-out true)
                       (emit! (str "module " module ": exceeded " timeout "s; terminating"))
                       (children/terminate! scope grace-ms))
                   (do (Thread/sleep 5) (recur))))))
         {:grace-ms grace-ms :on-exit #(swap! state assoc :raw (:raw-exit-code %))
          :on-shutdown (fn [scope]
                         (swap! state #(-> % (assoc :interrupted true)
                                            (update :errors into (:errors (children/status scope)))))
                         (finish!))})
       (catch Throwable exception
         (let [flag (Thread/interrupted)]
           (swap! state #(cond-> (update % :errors conj exception)
                          (or flag (instance? InterruptedException exception) (some-> (:scope %) children/cancelled?))
                          (assoc :interrupted true))))))
     (when (Thread/interrupted) (swap! state assoc :interrupted true))
     (let [report (finish!)]
       (when (:interrupted @state) (.interrupt (Thread/currentThread)))
       (assoc report "receipt" (str target))))))

(defn- request! [path]
  (let [request (j/read-file path)
        options (into {} (map (fn [[key value]] [(keyword key) value])) (get request "options"))
        options (cond-> options (= "inherit" (:output options)) (assoc :output :inherit)
                                (= "inherit" (:error options)) (assoc :error :inherit))]
    (run! (get request "command") (get request "module") (get request "directory") options)))
(defn -main
  "Run a standalone source invocation or an existing structured regression request."
  [& arguments]
  (try
    (let [result (if (= "--lean" (first arguments))
                   (let [[_ compiler reports & args] arguments
                         planned (plan compiler (vec args) (into {} (System/getenv)))]
                     (b/require! (= :source (:mode planned)) "module runner requires a source compilation")
                     (run! (:command planned) (:module planned) reports {:timeout (:timeout planned)}))
                   (do (b/require! (= 1 (count arguments)) "expected --lean COMPILER REPORTS SOURCE... or REQUEST.json")
                       (request! (first arguments))))]
      (System/exit (get result "exit_code")))
    (catch Throwable error (.println System/err (str "module execution failed: " (.getMessage error))) (System/exit 1))))
