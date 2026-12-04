(ns purelib.verification.checkpoints
  "Content-bound local execution records; these are not proof or producer certificates."
  (:require [clojure.string :as str] [clojure.walk :as walk]
            [purelib.artifacts.bytes :as b] [purelib.json :as j])
  (:import [java.nio.file Files Path LinkOption OpenOption StandardOpenOption CopyOption StandardCopyOption]
           [java.nio.channels FileChannel] [java.io Writer] [java.nio.file.attribute FileTime]
           [java.util.concurrent TimeUnit]))

(set! *warn-on-reflection* true)

(def ^:private ^String hex-digits "0123456789abcdef")

(defn- write-json-string! [^Writer out ^String s]
  (.write out 34)
  (let [n (.length s)]
    (loop [i (int 0) start (int 0)]
      (if (< i n)
        (let [c (int (.charAt s i))]
          (if (and (>= c 32) (not= c 34) (not= c 92))
            (recur (unchecked-inc-int i) start)
            (do
              (when (> i start) (.write out s start (unchecked-subtract-int i start)))
              (case c
                34 (.write out "\\\"")
                92 (.write out "\\\\")
                8 (.write out "\\b")
                12 (.write out "\\f")
                10 (.write out "\\n")
                13 (.write out "\\r")
                9 (.write out "\\t")
                (do
                  (.write out "\\u00")
                  (.write out (int (.charAt hex-digits (bit-and (unsigned-bit-shift-right c 4) 15))))
                  (.write out (int (.charAt hex-digits (bit-and c 15))))))
              (let [next-i (unchecked-inc-int i)]
                (recur next-i next-i)))))
        (when (> n start) (.write out s start (unchecked-subtract-int n start))))))
  (.write out 34))

(defn write-json!
  "Stream UTF-8 JSON quickly without escaping slashes or non-ASCII code points."
  [^Writer out value]
  (cond
    (string? value) (write-json-string! out value)
    (map? value)
    (do
      (.write out 123)
      (loop [xs (seq value) first? true]
        (when xs
          (let [entry (first xs) k (key entry)]
            (when-not first? (.write out 44))
            (cond
              (string? k) (write-json-string! out k)
              (keyword? k) (write-json-string! out (if-let [ns-name (namespace k)] (str ns-name "/" (name k)) (name k)))
              :else (write-json-string! out (str k)))
            (.write out 58)
            (write-json! out (val entry))
            (recur (next xs) false))))
      (.write out 125))
    (or (sequential? value) (set? value))
    (do
      (.write out 91)
      (loop [xs (seq value) first? true]
        (when xs
          (when-not first? (.write out 44))
          (write-json! out (first xs))
          (recur (next xs) false)))
      (.write out 93))
    (nil? value) (.write out "null")
    (boolean? value) (.write out (if value "true" "false"))
    (integer? value) (.write out (str value))
    (number? value)
    (let [d (double value)]
      (b/require! (Double/isFinite d) "non-finite JSON number")
      (.write out (Double/toString d)))
    (keyword? value) (write-json-string! out (if-let [ns-name (namespace value)] (str ns-name "/" (name value)) (name value)))
    :else (throw (ex-info "unsupported checkpoint JSON value" {:value value}))))

(defn write!
  "Publish a complete JSON report after flushing its bytes, retaining the existing mode."
  [path value]
  (j/atomic-write! path (fn [^Writer out] (write-json! out value) (.write out "\n"))))
(defn stamp
  "Observe replacements, permission changes, symlink retargets and in-place writes."
  [filename]
  (let [path (b/path filename)]
    (try
      (let [^java.util.Map attrs (Files/readAttributes path "unix:dev,ino,size,lastModifiedTime,ctime,mode" ^"[Ljava.nio.file.LinkOption;" (into-array LinkOption [LinkOption/NOFOLLOW_LINKS]))
            local (mapv #(.get attrs %) ["dev" "ino" "size" "lastModifiedTime" "ctime" "mode"])]
        (if (Files/isSymbolicLink path)
          [local (str (Files/readSymbolicLink path))
           (try (b/identity-of path) (catch java.nio.file.NoSuchFileException _ nil))]
          local))
      (catch java.nio.file.NoSuchFileException _ nil))))
(defn store [directory]
  (let [directory (.normalize (b/path directory))]
    ;; Establish the ignored output directory before observing source ancestors.
    (Files/createDirectories directory (make-array java.nio.file.attribute.FileAttribute 0))
    {:directory directory :state (atom {:manifests {} :misses #{}})}))
(defn encoded-stamp
  "Retain nanosecond precision when passing physical observations to a child controller."
  [value]
  (walk/postwalk #(if (instance? FileTime %) (.to ^FileTime % TimeUnit/NANOSECONDS) %) value))
(defn- key? [key] (and (string? key) (re-matches #"[0-9a-f]{64}" key)))
(defn- file [store kind key]
  (b/require! (key? key) "invalid checkpoint input key")
  (.resolve ^Path (:directory store) (str kind "/" key ".json")))
(defn- read-stable! [path]
  (loop [attempt 0]
    (let [before (stamp path) value (j/read-file path)]
      (if (and before (= before (stamp path)))
        {:value value :stamp before}
        (if (< attempt 8)
          (do (Thread/sleep 10) (recur (inc attempt)))
          (throw (ex-info "input manifest changed while reading" {})))))))
(defn request-key!
  "Retain an immutable shared input manifest, repairing corrupt bytes before use."
  [store request]
  (let [key (j/digest request) path (file store "inputs" key) before (stamp path)]
    (when-not (and before (= before (get (:manifests @(:state store)) key)))
      (let [existing (when before (try (read-stable! path) (catch Exception _ nil)))
            observed (if (and existing (= request (:value existing))) existing (do (write! path request) (read-stable! path)))]
        (b/require! (= request (:value observed)) "checkpoint manifest changed during publication")
        (swap! (:state store) assoc-in [:manifests key] (:stamp observed))))
    key))
(defn verify-bindings!
  "Verify every referenced manifest, reusing only an unchanged physical observation."
  [store request]
  (when (get request "binding_manifests")
    (b/require! (map? (get request "bindings")) "invalid shared checkpoint bindings")
    (doseq [key (vals (get request "bindings"))]
      (let [path (file store "inputs" key) before (stamp path)]
        (b/require! before "missing input manifest")
        (when-not (= before (get (:manifests @(:state store)) key))
          (let [{:keys [value stamp]} (read-stable! path)]
            (b/require! (= key (j/digest value)) "changed input manifest")
            (swap! (:state store) assoc-in [:manifests key] stamp)))))))
(defn- successful? [request result]
  (and (map? result) (= (get request "name") (get result "name")) (= (get request "command") (get result "command"))
       (integer? (get result "exit_code")) (zero? (get result "exit_code"))
       (integer? (get result "raw_exit_code")) (zero? (get result "raw_exit_code"))
       (false? (get result "timed_out")) (not (get result "interrupted")) (empty? (get result "errors"))
       (number? (get result "seconds")) (Double/isFinite (double (get result "seconds"))) (<= 0 (get result "seconds"))
       (string? (get result "log"))))
(def ^:dynamic *quiet* false)
(defn- index-path [store request]
  (file store "latest" (j/digest (mapv request ["root" "name" "command"]))))
(defn latest-seconds
  "Read the last recorded duration of a matching check as an advisory scheduling hint."
  [store request]
  (try
    (let [previous (get (j/read-file (index-path store request)) "request")
          seconds (get-in (j/read-file (file store "checks" previous)) ["result" "seconds"])]
      (if (and (number? seconds) (Double/isFinite (double seconds)) (<= 0 seconds))
        (double seconds)
        0.0))
    (catch Exception _ 0.0)))
(defn- explain! [store request message]
  (let [key [(j/digest request) message]]
    (when-not (contains? (:misses @(:state store)) key)
      (swap! (:state store) update :misses conj key)
      (when-not *quiet*
        (println (str "Invalidating " (get request "name") ": " message))))))
(defn- explain-inputs! [store request]
  (try
    (let [previous (get (j/read-file (index-path store request)) "request") old (j/read-file (file store "inputs" previous))
          labels {"sources" "source dependencies" "compiled" "compiled artifacts or SDK" "native" "native tooling"}
          changed (concat (for [[key value] request :when (and (not= key "bindings") (not= value (get old key)))] key)
                          (for [[key value] (get request "bindings") :when (not= value (get-in old ["bindings" key]))] (get labels key key)))]
      (when (seq changed) (explain! store request (str/join ", " (sort changed)))))
    (catch Exception _ nil)))
(defn lookup!
  "Return only a validated success with the exact request and independent retained log."
  [store request]
  (let [key (j/digest request) path (file store "checks" key)]
    (if-not (Files/exists path b/no-links) (do (explain-inputs! store request) nil)
      (try
        (let [saved (j/read-file path) manifest (file store "inputs" key)
              _ (b/require! (and (= 2 (get saved "schema")) (= key (get saved "request")) (= request (j/read-file manifest))) "input manifest mismatch")
              _ (verify-bindings! store request) result (get saved "result")
              _ (b/require! (successful? request result) "checkpoint is not a completed success")
              log (.toRealPath (b/path (get result "log")) b/no-links) root (.toRealPath ^Path (:directory store) b/no-links)
              _ (b/require! (and (.startsWith log root) (not= log root)) "output is outside the checkpoint store")
              before (stamp log) sha (b/file-sha log)]
          (b/require! (and (= sha (get saved "log_sha256")) (= before (stamp log))) "completed output changed")
          (assoc result "reused" true "checkpoint" (str path)))
        (catch Exception error (explain! store request (or (.getMessage error) "invalid checkpoint")) nil)))))
(defn save!
  "Publish a success after caller input validation; commit its checked log before the marker."
  [store request result]
  (b/require! (successful? request result) "cannot checkpoint an unsuccessful or incomplete check")
  (verify-bindings! store request)
  (let [key (request-key! store request) source (b/path (get result "log")) before (stamp source) sha (b/file-sha source)
        target (.resolve ^Path (:directory store) (str "logs/" sha ".log")) parent (.getParent target)
        _ (Files/createDirectories parent (make-array java.nio.file.attribute.FileAttribute 0))
        pending (Files/createTempFile parent "pending-" ".log" (make-array java.nio.file.attribute.FileAttribute 0))]
    (try
      (Files/copy source pending ^"[Ljava.nio.file.CopyOption;" (into-array CopyOption [StandardCopyOption/REPLACE_EXISTING]))
      (with-open [out (FileChannel/open pending (into-array OpenOption [StandardOpenOption/WRITE]))] (.force out true))
      (b/require! (and (= sha (b/file-sha pending)) (= before (stamp source))) "output changed while checkpointing")
      (Files/move pending target (into-array CopyOption [StandardCopyOption/ATOMIC_MOVE StandardCopyOption/REPLACE_EXISTING]))
      (write! (file store "checks" key) {"schema" 2 "request" key "result" (assoc result "log" (str target) "reused" false) "log_sha256" sha})
      (write! (index-path store request) {"request" key})
      (finally (Files/deleteIfExists pending)))))
