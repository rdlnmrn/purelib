(ns purelib.toolchain.files
  "Invocation-bound SDK inputs, detached files and compatible epoch records."
  (:refer-clojure :exclude [read! run!])
  (:require [clojure.string :as str]
            [purelib.artifacts.bytes :as b] [purelib.artifacts.names :as names]
            [purelib.compiled-graph :as graph] [purelib.kernel.inputs :as inputs]
            [purelib.source.catalog :as catalog] [purelib.verification.driver :as driver])
  (:import [java.io BufferedWriter OutputStream OutputStreamWriter StringWriter Writer]
           [java.nio.file Files Path Paths OpenOption StandardOpenOption CopyOption StandardCopyOption]
           [java.nio.file.attribute FileAttribute PosixFilePermissions] [java.nio.channels FileChannel]
           [java.nio.charset StandardCharsets] [java.security DigestOutputStream MessageDigest] [java.util HexFormat]))

(set! *warn-on-reflection* true)

(defn path ^Path [value]
  (let [text (str value) absolute? (str/starts-with? text "/")
        parts (remove #{"" "."} (str/split text #"/"))
        text (str (when absolute? "/") (str/join "/" parts))]
    (Paths/get (if (empty? text) "." text) (make-array String 0))))
(defn canonical ^Path [value] (.toPath (.getCanonicalFile (.toFile (path value)))))
(defn child ^Path [parent filename] (path (.resolve (path parent) ^String filename)))
(defn sha!
  "Share a target's hash while retaining the actual route, including symlink/.. traversal."
  [binding filename]
  (let [path (b/path (path filename))
        key (str path)
        {:keys [rows signatures]} @binding
        cached (get rows key)]
    (if (and cached (:sha256 cached) (some #{"sdk-input"} (:roles cached))
             (= (get signatures key) (inputs/signature path)))
      (:sha256 cached)
      (let [before (inputs/signature path)
            row (inputs/observe! binding (or (first before) path) "sdk-input" true)]
        (b/require! (= before (inputs/signature path)) (str "changed input route while binding: " path))
        (:sha256 (inputs/retain! binding (assoc row :path key) before))))))
(defn bind! [binding filename] {"path" (str (path filename)) "sha256" (sha! binding filename)})
(defn verify! [binding reference]
  (let [filename (get reference "path")]
    (b/require! (and filename (= (get reference "sha256") (sha! binding filename)))
                (str "missing or stale bytes: " filename))
    (path filename)))
(defn read! [binding filename] (graph/parse-json (catalog/read! {:binding binding} (path filename))))

(defn copy-new!
  "Break a file link and copy checked bytes into a fresh writable file.

  Existing regular files are never overwritten. Destinations remain unbound until
  patching or archive updates finish; their source observations remain immutable."
  [binding source destination]
  (let [source (path source) destination (path destination) expected (sha! binding source)]
    (Files/createDirectories (.getParent destination) (make-array java.nio.file.attribute.FileAttribute 0))
    (if (Files/isSymbolicLink destination) (Files/delete destination)
      (b/require! (not (Files/exists destination b/no-links)) (str "refusing to overwrite existing prefix file: " destination)))
    (with-open [in (Files/newInputStream source (make-array OpenOption 0))
                out (Files/newOutputStream destination (into-array OpenOption [StandardOpenOption/CREATE_NEW StandardOpenOption/WRITE]))]
      (.transferTo in out))
    (let [before (inputs/signature destination) actual (b/file-sha destination)]
      (b/require! (and (= expected actual) (= before (inputs/signature destination)))
                  (str "detached copy changed: " destination)))
    (inputs/verify-signatures! binding [(str (b/path source))])
    destination))

(def ^:private ^String hex-digits "0123456789abcdef")

(defn- write-json-string! [^Writer out ^String s]
  (.write out 34)
  (let [n (.length s)]
    (loop [i (int 0) start (int 0)]
      (if (< i n)
        (let [c (int (.charAt s i))]
          (if (and (>= c 32) (< c 127) (not= c 34) (not= c 92))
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
                  (.write out "\\u")
                  (.write out (int (.charAt hex-digits (bit-and (unsigned-bit-shift-right c 12) 15))))
                  (.write out (int (.charAt hex-digits (bit-and (unsigned-bit-shift-right c 8) 15))))
                  (.write out (int (.charAt hex-digits (bit-and (unsigned-bit-shift-right c 4) 15))))
                  (.write out (int (.charAt hex-digits (bit-and c 15))))))
              (let [next-i (unchecked-inc-int i)]
                (recur next-i next-i)))))
        (when (> n start) (.write out s start (unchecked-subtract-int n start))))))
  (.write out 34))

(defn write-record!
  "Stream the original Python sorted, ASCII, spaced JSON used by SDK epoch keys."
  ([out value] (write-record! out value false))
  ([^Writer out value compact?]
   (cond
     (string? value) (write-json-string! out value)
     (map? value)
     (let [entries (sort-by key names/string-compare value)
           sep (if compact? "," ", ")
           colon (if compact? ":" ": ")]
       (.write out 123)
       (loop [xs (seq entries) first? true]
         (when xs
           (let [entry (first xs) k (key entry)]
             (when-not first? (.write out ^String sep))
             (b/require! (string? k) "SDK record keys must be strings")
             (write-json-string! out k)
             (.write out ^String colon)
             (write-record! out (val entry) compact?)
             (recur (next xs) false))))
       (.write out 125))
     (sequential? value)
     (let [sep (if compact? "," ", ")]
       (.write out 91)
       (loop [xs (seq value) first? true]
         (when xs
           (when-not first? (.write out ^String sep))
           (write-record! out (first xs) compact?)
           (recur (next xs) false)))
       (.write out 93))
     (nil? value) (.write out "null")
     (boolean? value) (.write out (if value "true" "false"))
     (integer? value) (.write out (str value))
     :else (throw (ex-info "unsupported SDK record value" {:value value})))))
(defn record-text
  ([value] (record-text value false))
  ([value compact?] (let [out (StringWriter.)] (write-record! out value compact?) (str out))))
(defn record-key
  ([value] (record-key value false))
  ([value compact?]
   (let [md (MessageDigest/getInstance "SHA-256")]
     (with-open [w (BufferedWriter.
                     (OutputStreamWriter.
                       (DigestOutputStream. (OutputStream/nullOutputStream) md)
                       StandardCharsets/UTF_8)
                     8192)]
       (write-record! w value compact?))
     (.formatHex (HexFormat/of) (.digest md)))))
(defn publish-record!
  "Check the invocation before atomically publishing an SDK record with ordinary umask permissions."
  [binding filename value]
  (let [destination (b/path filename)
        temporary (Files/createTempFile (.getParent destination) "sdk-" ".partial"
                                        (into-array FileAttribute [(PosixFilePermissions/asFileAttribute
                                                                    (PosixFilePermissions/fromString "rw-rw-rw-"))]))]
    (try
      (with-open [out (Files/newBufferedWriter temporary StandardCharsets/UTF_8 (make-array OpenOption 0))]
        (write-record! out value) (.write out "\n"))
      (with-open [channel (FileChannel/open temporary (into-array OpenOption [StandardOpenOption/WRITE]))] (.force channel true))
      (inputs/verify-signatures! binding)
      (Files/move temporary destination (into-array CopyOption [StandardCopyOption/ATOMIC_MOVE StandardCopyOption/REPLACE_EXISTING]))
      (finally (Files/deleteIfExists temporary)))))

(defn run!
  "Run one bounded SDK command, retaining raw status and distinct output streams."
  ([command] (run! command {}))
  ([command {:keys [capture?] :as options}]
   (let [directory (Files/createTempDirectory "sdk-command-" (make-array java.nio.file.attribute.FileAttribute 0))
         stdout (.resolve directory "stdout") stderr (.resolve directory "stderr")]
     (try
       (let [result (driver/run! (mapv str command)
                                (merge {:timeout-ms 300000} (dissoc options :capture?) {:output stdout :error stderr}))
             result (assoc result :stdout (b/read-text stdout) :stderr (b/read-text stderr))]
         (when-not capture? (print (:stdout result)) (flush)
                   (binding [*out* *err*] (print (:stderr result)) (flush)))
         (when-not (zero? (driver/exit-code result))
           (throw (ex-info (str "SDK command failed (exit " (driver/exit-code result) ", raw " (:raw-exit-code result) "): "
                                (str/join " " command) (when capture? (str "\n" (:stdout result) (:stderr result))))
                           {:command (mapv str command) :result result :raw-exit (select-keys result [:pid :wait-status :raw-exit-code])
                            :timed-out (boolean (:timed-out result))})))
         result)
       (finally (Files/deleteIfExists stdout) (Files/deleteIfExists stderr) (Files/delete directory))))))
