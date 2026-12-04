(ns purelib.toolchain.epoch-job
  "Complete Core emission jobs and historical receipts, independent of their coordinating process."
  (:require [clojure.string :as str] [purelib.artifacts.bytes :as b] [purelib.artifacts.names :as names]
            [purelib.compiled-graph :as graph] [purelib.json :as j] [purelib.kernel.inputs :as inputs]
            [purelib.kernel.native :as native] [purelib.procfs :as procfs]
            [purelib.toolchain.files :as f] [purelib.toolchain.preparation :as sdk]
            [purelib.verification.checkpoints :as checkpoints] [purelib.verification.stage :as stage])
  (:import [java.nio.file Files Path CopyOption] [java.nio.charset StandardCharsets]
           [java.security MessageDigest] [java.util HexFormat]
           [java.lang ProcessHandle] [java.io OutputStream Writer]))

(set! *warn-on-reflection* true)

(def parts [".olean" ".olean.server" ".olean.private" ".ir.sig" ".ir"])
(defn import-artifacts [part-path]
  [(mapv part-path [".olean" ".olean.server" ".olean.private"])
   (mapv part-path [".ir.sig" ".ir"])])
(def emitted-parts (into parts [".ilean" ".c"]))
(def pass "PASS_PRIVATE_COMPLETE_EMISSION_PENDING_DOWNSTREAM_KERNEL_AUDIT")
(defonce ^:private consumed (delay (inputs/bindings)))
(defn module-path [module]
  (b/require! (and (string? module) (seq module) (not (re-find #"[/\\\s]" module))
                   (every? seq (str/split module #"\." -1))) "invalid epoch module path")
  (str/replace module "." "/"))
(defn namespace-id [] (long (Files/getAttribute (b/path "/proc/self/ns/pid") "unix:ino" b/no-links)))
(defn process-identity [pid]
  (when-let [record (procfs/stat pid)]
    {"pid" pid "start_ticks" (str (:started record)) "namespace" (namespace-id) "pgid" (:group record)}))
(defn check-previous!
  "Never reinterpret a foreign unfinished handle or replace an owned live worker."
  [previous job]
  (doseq [marker (keep #(get previous %) ["worker_owner" "worker"])]
    (b/require! (= (get marker "namespace") (namespace-id)) (str "Cannot rule out worker in another process namespace: " job))
    (let [current (procfs/stat (get marker "pid"))]
      (b/require! (not (and current (= (str (:started current)) (str (get marker "start_ticks")))))
                  (str "Previous owned worker is still alive: " job)))
    (when (= marker (get previous "worker"))
      (with-open [entries (Files/newDirectoryStream (b/path "/proc"))]
        (doseq [entry entries :let [text (str (.getFileName ^Path entry))] :when (re-matches #"[0-9]+" text)
                :let [current (procfs/stat (Long/parseLong text))] :when (= (:group current) (get marker "pgid"))]
          (throw (ex-info (str "Previous owned process-group members are still alive: " job) {})))))))
(defn- sha256-utf8 ^String [^String text]
  (.formatHex (HexFormat/of) (.digest (MessageDigest/getInstance "SHA-256")
                                      (.getBytes text StandardCharsets/UTF_8))))

(defn- write-object-with-key!
  ([path ^String key-json rest-map] (write-object-with-key! path key-json rest-map (fn [])))
  ([path ^String key-json rest-map check!]
   (j/atomic-write! path
     (fn [^Writer out]
       (.write out "{\"key\":")
       (.write out key-json)
       (doseq [[k v] rest-map]
         (.write out 44)
         (checkpoints/write-json! out k)
         (.write out 58)
         (checkpoints/write-json! out v))
       (.write out "}\n"))
     check!)))

(defn- encode-key-json ^String [module source host context compiler-environment selected parts-json arts-json]
  (let [sb (StringBuilder. (+ 1024 (* 256 (count selected))))]
    (.append sb "{\"all_import_parts\":[")
    (loop [xs (seq selected) first? true]
      (when xs
        (when-not first? (.append sb \,))
        (.append sb ^String (parts-json (first xs)))
        (recur (next xs) false)))
    (.append sb "]")
    (when compiler-environment
      (.append sb ",\"compiler_environment\":")
      (.append sb ^String (f/record-text compiler-environment true)))
    (.append sb ",\"context\":")
    (.append sb ^String (f/record-text context true))
    (.append sb ",\"host\":")
    (.append sb ^String (f/record-text host true))
    (.append sb ",\"module\":")
    (.append sb ^String (f/record-text module true))
    (.append sb ",\"setup\":{\"dynlibs\":[],\"importArts\":{")
    (loop [xs (seq selected) first? true]
      (when xs
        (when-not first? (.append sb \,))
        (.append sb ^String (arts-json (first xs)))
        (recur (next xs) false)))
    (.append sb "},\"imports\":null,\"isModule\":")
    (.append sb ^String (f/record-text (get context "isModule") true))
    (.append sb ",\"name\":")
    (.append sb ^String (f/record-text module true))
    (.append sb ",\"options\":{},\"package\":")
    (.append sb ^String (f/record-text (get context "package") true))
    (.append sb ",\"plugins\":[]},\"source\":")
    (.append sb ^String (f/record-text source true))
    (.append sb "}")
    (.toString sb)))

(defn description
  ([out module source host context ledger dependencies compiler-environment]
   (description out module source host context ledger dependencies compiler-environment nil))
  ([out module source host context ledger dependencies compiler-environment caches]
   (let [selected (if (:sorted? caches) dependencies (sort names/string-compare dependencies))
         parts-json (:parts-json caches)
         arts-json (:arts-json caches)]
     (if (and parts-json arts-json)
       (let [key-json (encode-key-json module source host context compiler-environment selected parts-json arts-json)
             digest (sha256-utf8 key-json)
             key-delay (delay (graph/parse-json key-json))]
         {:key-delay key-delay :key-json key-json :module module :source source :host host
          :digest digest :directory (f/child out (str "jobs/" (module-path module) "/" digest))})
       (let [import-parts (:import-parts caches)
             import-arts (:import-arts caches)
             imports (if import-parts
                       (into [] (mapcat import-parts) selected)
                       (mapv (fn [[name part]] (assoc (get-in ledger [name part]) "module" name "part" part))
                             (for [name selected part parts] [name part])))
             arts (if import-arts
                    (persistent! (reduce (fn [m name] (assoc! m name (import-arts name))) (transient {}) selected))
                    (into {} (for [name selected] [name (import-artifacts #(get-in ledger [name % "path"]))])))
             setup {"name" module "package" (get context "package") "isModule" (get context "isModule") "imports" nil
                    "importArts" arts
                    "options" {} "dynlibs" [] "plugins" []}
             key (cond-> {"source" source "module" module "host" host "setup" setup "all_import_parts" imports "context" context}
                   compiler-environment (assoc "compiler_environment" compiler-environment))
             key-json (f/record-text key true)
             digest (sha256-utf8 key-json)]
         {:key key :key-json key-json :module module :source source :host host
          :digest digest :directory (f/child out (str "jobs/" (module-path module) "/" digest))})))))
(defn description-key [description]
  (or (:key description) (force (:key-delay description))))
(defn cached!
  "Validate complete historical work without interpreting its namespace or worker as a live lease."
  [binding {:keys [directory] :as description}]
  (let [receipt (f/child directory "COMPILE.json") state (f/child directory "STATE.json")]
    (when (Files/exists receipt b/no-links)
      (let [key (description-key description)
            candidate (j/read-file receipt)]
        (b/require! (= key (get candidate "key")) (str "epoch receipt key differs: " receipt))
        (when (= 0 (get candidate "exit_code"))
          (let [record (f/read! binding receipt)
                previous (when (Files/exists state b/no-links) (f/read! binding state))]
          (b/require! (and previous (= key (get previous "key")) (= "TERMINAL" (get previous "status"))
                           (= key (get record "key")) (= 0 (get record "exit_code"))
                           (= 0 (get previous "exit_code")) (= pass (get record "status"))
                           (= 0 (get record "raw_exit_code" 0)) (not (get record "timed_out")) (not (get record "interrupted"))
                           (= [] (get record "live_handles")) (= (set emitted-parts) (set (keys (get record "parts")))))
                      (str "incomplete terminal epoch receipt: " receipt))
          (doseq [reference (get key "all_import_parts")] (f/verify! binding reference))
          (f/verify! binding (get key "source")) (f/verify! binding (get key "host"))
          (b/require! (= (get-in key ["source" "sha256"]) (get (f/bind! binding (f/verify! binding (get record "source"))) "sha256")) "cached epoch source differs")
          (b/require! (= (get key "setup") (j/read-file (f/verify! binding (get record "setup")))) "cached epoch setup differs")
          (doseq [reference (vals (get record "parts"))] (f/verify! binding reference)) record))))))
(defn prepare!
  "Retain a prior successful job, or open one recoverable job after ownership review."
  [description supervisor owner]
  (let [{:keys [key-json directory]} description state (f/child directory "STATE.json") receipt (f/child directory "COMPILE.json")
        exists? (Files/exists directory b/no-links)]
    (when exists?
      (let [previous (sdk/read-cache state) compiled (sdk/read-cache receipt)]
        (when-not (and (= 0 (get compiled "exit_code")) (= "TERMINAL" (get previous "status")))
          (let [key (description-key description)]
            (b/require! previous (str "Unrecorded pending directory requires owned-process review: " directory))
            (b/require! (= key (get previous "key")) "pending epoch job key differs")
            (check-previous! previous directory)
            (when (and (= "PREPARING" (get previous "status")) (nil? (get previous "worker")))
              (throw (ex-info (str "Unrecorded pending launch requires owned-process review: " directory) {})))
            (b/require! (or (not compiled) (= "STOPPED" (get previous "status")))
                        (str "Preserved prior semantic failure; revise inputs before retry: " receipt))
            (Files/move directory (b/path (str directory ".interrupted." (System/nanoTime))) (make-array CopyOption 0))))))
    (when-not (Files/exists directory b/no-links)
      (sdk/mkdir! directory)
      (if key-json
        (write-object-with-key! state key-json {"status" "PREPARING" "supervisor" supervisor "worker_owner" owner "worker" nil})
        (sdk/write! state {"key" (description-key description) "status" "PREPARING" "supervisor" supervisor "worker_owner" owner "worker" nil})))
    (assoc description :state (f/bind! (inputs/bindings) state))))
(defn command [description source-in-place?]
  (let [{:keys [key directory]} description
        module-name (or (:module description) (get key "module"))
        module (module-path module-name)
        source-path (or (get-in description [:source "path"]) (get-in key ["source" "path"]))
        host-path (or (get-in description [:host "path"]) (get-in key ["host" "path"]))
        source (if source-in-place? source-path (str (f/child directory (str "source/" module ".lean"))))
        stem (str (f/child directory (str "parts/" module)))]
    [host-path "-R" (str (f/child directory "source")) "--setup" (str (f/child directory "setup.json"))
     "-DwarningAsError=true" source "-o" (str stem ".olean") "-i" (str stem ".ilean") "-c" (str stem ".c")]))
(defn- finish! [binding job-paths workspace descriptor ^String key-json state-meta command initial measurement result]
  (let [interrupted (Thread/interrupted)]
    (try
      (let [{:keys [key directory]} descriptor stopped (or (get result "interrupted") (get result "timed_out"))
            code (get result "exit_code")
            output (try
                     (inputs/verify-signatures! binding job-paths) (inputs/verify-signatures! workspace)
                     {:parts (if (zero? code) (into {} (for [part emitted-parts]
                                                        [part (f/bind! workspace (str (f/child directory (str "parts/" (module-path (get key "module")))) part))])) {})}
                     (catch Throwable error {:parts {} :error (.getMessage error)}))
            code (if (:error output) 1 code)
            state-rest (assoc state-meta "status" (if stopped "STOPPED" "TERMINAL") "exit_code" code
                              "raw_exit_code" (get result "raw_exit_code") "timed_out" (boolean (get result "timed_out")))
            record-rest (merge initial {"status" (if (zero? code) pass "FAIL_PRIVATE_EMISSION") "parts" (:parts output)
                                        "command" command "exit_code" code "raw_exit_code" (get result "raw_exit_code")
                                        "timed_out" (boolean (get result "timed_out")) "interrupted" (boolean (get result "interrupted"))
                                        "seconds" (get result "seconds") "whole_owned_PGID_peak_rss_kib" (:group @measurement)
                                        "sampled_whole_worker_peak_rss_kib" (:worker @measurement) "live_handles" []}
                               (when (:error output) {"error" (:error output)}))
            receipt (f/child directory "COMPILE.json")]
        (write-object-with-key! (f/child directory "STATE.json") key-json state-rest)
        (write-object-with-key! receipt key-json record-rest
                                #(when (zero? code) (inputs/verify-signatures! workspace) (inputs/verify-signatures! binding job-paths)))
        (assoc result "exit_code" code "command" command "epoch_receipt" (f/bind! (inputs/bindings) receipt)))
      (finally (when interrupted (.interrupt (Thread/currentThread)))))))
(defn execute!
  "Run one epoch operation in a reusable stage worker; persist completion before replying."
  [request shutdown!]
  (let [arguments (get request "arguments") directory (b/path (get request "directory"))
        binding @consumed workspace (inputs/bindings)
        state-path (f/verify! (inputs/bindings) (get arguments "state")) state (j/read-file state-path) key (get state "key")
        key-json (f/record-text key true)
        descriptor {:key key :key-json key-json :digest (get arguments "digest") :directory directory}
        expected (command descriptor (get arguments "source_in_place"))]
    (b/require! (and (= (:digest descriptor) (sha256-utf8 key-json)) (= expected (get request "command"))) "worker epoch plan differs")
    (when-let [environment (get key "compiler_environment")]
      (b/require! (= environment (select-keys (get request "environment") (keys environment))) "worker epoch compiler environment differs"))
    (if-let [cached (cached! binding descriptor)]
      {"name" (get request "name") "command" expected "log" (str (f/child directory "compile.log"))
       "exit_code" 0 "raw_exit_code" (get cached "raw_exit_code" 0) "timed_out" false "interrupted" false
       "errors" [] "reused" true "seconds" 0.0 "epoch_receipt" (f/bind! (inputs/bindings) (f/child directory "COMPILE.json"))}
      (let [source (f/verify! binding (get key "source")) _ (f/verify! binding (get key "host"))
            _ (doseq [reference (get key "all_import_parts")] (f/verify! binding reference))
            job-paths (into [(str (b/path (f/path (get-in key ["source" "path"]))))
                             (str (b/path (f/path (get-in key ["host" "path"]))))]
                            (map #(str (b/path (f/path (get % "path")))))
                            (get key "all_import_parts"))
            actual (b/path (nth expected 6)) setup (f/child directory "setup.json")
            _ (when-not (get arguments "source_in_place") (sdk/copy! binding source actual))
            _ (sdk/write! setup (get key "setup"))
            _ (sdk/mkdir! (.getParent (b/path (nth expected 8))))
            initial {"source" (f/bind! workspace actual) "setup" (f/bind! workspace setup)}
            worker-owner (process-identity (.pid (ProcessHandle/current)))
            prev-owner (get state "worker_owner")
            state-meta (atom (assoc (dissoc state "key") "worker_owner" worker-owner))
            _ (when-not (= worker-owner prev-owner)
                (write-object-with-key! state-path key-json @state-meta))
            run-command (into ["/usr/bin/time" "-v" "-o" (str (f/child directory "compile.time"))] expected)
            pid (.pid (ProcessHandle/current)) known (atom {pid (native/record (ProcessHandle/current))})
            measurement (volatile! {:group 0 :worker 0 :leader nil :next 0})
            sample! (fn []
                      (let [now (System/nanoTime)]
                        (when (>= now (:next @measurement))
                          (native/observe! known)
                          (let [stats (keep (fn [[pid marker]] (when (native/live? marker) (procfs/stat pid))) @known)
                                group (reduce + 0 (map :rss (filter #(= (:leader @measurement) (:group %)) stats)))
                                worker (reduce + 0 (map :rss stats))]
                            (vswap! measurement #(-> % (assoc :next (+ now 250000000))
                                                      (update :group max (quot group 1024)) (update :worker max (quot worker 1024))))))))
            finish (fn [result]
                     (locking measurement
                       (or (:result @measurement)
                           (let [completed (finish! binding job-paths workspace descriptor key-json @state-meta expected
                                             (cond-> (assoc initial "log" (f/bind! (inputs/bindings) (f/child directory "compile.log")))
                                               (Files/exists (f/child directory "compile.time") b/no-links)
                                               (assoc "time" (f/bind! (inputs/bindings) (f/child directory "compile.time")))) measurement result)]
                             (vswap! measurement assoc :result completed) completed))))
            result (stage/run! (get request "name") run-command
                              {:directory directory :cwd (get request "cwd") :environment (get request "environment") :input "/dev/null"
                               :output-stream (OutputStream/nullOutputStream) :timeout-ms (get request "timeout_ms") :grace-ms (get request "grace_ms")
                               :on-spawn (fn [pid] (vswap! measurement assoc :leader pid)
                                           (let [running (swap! state-meta assoc "status" "RUNNING" "worker" (assoc (process-identity pid) "pgid" pid))]
                                             (write-object-with-key! state-path key-json running)))
                               :on-poll sample!
                               :on-shutdown #(shutdown! (finish %))})]
        (finish result)))))
