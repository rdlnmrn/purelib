(ns purelib.files
  "Atomic-checkpoint file locks and byte observations shared by whole tooling phases."
  (:require [purelib.artifacts.bytes :as b] [purelib.kernel.inputs :as inputs])
  (:import [java.nio.file Files StandardOpenOption] [java.nio.channels FileChannel]
           [java.util.concurrent ConcurrentHashMap] [java.util.function Function] [java.security MessageDigest DigestInputStream] [java.util HexFormat]
           [java.io BufferedReader InputStreamReader] [java.nio.charset StandardCharsets CodingErrorAction]))

(set! *warn-on-reflection* true)

(def ^:private ^ConcurrentHashMap locks (ConcurrentHashMap.))
(defn locked [filename f]
  (let [file (.normalize (b/path filename)) _ (Files/createDirectories (.getParent file) (make-array java.nio.file.attribute.FileAttribute 0))
        canonical (.getCanonicalPath (.toFile file)) mutex (.computeIfAbsent locks canonical (reify Function (apply [_ _] (Object.))))]
    (locking mutex
      (with-open [channel (FileChannel/open file (into-array java.nio.file.OpenOption [StandardOpenOption/CREATE StandardOpenOption/WRITE]))
                  _lock (.lock channel)] (f)))))
(defn read!
  "Hash and return the same bytes, retaining the exact path incarnation around the read."
  [binding filename role]
  (let [path (.normalize (b/path filename)) before (inputs/signature path) data (Files/readAllBytes path)
        sha (.formatHex (HexFormat/of) (.digest (MessageDigest/getInstance "SHA-256") data))]
    (b/require! (= before (inputs/signature path)) (str "changed while reading: " path))
    (inputs/retain! binding {:path (str path) :sha256 sha :bytes (alength data) :roles [role]} before) data))
(defn with-reader!
  "Consume a complete UTF-8 file while hashing the same bytes and retaining its unchanged incarnation."
  [binding filename role consume]
  (let [path (.normalize (b/path filename)) before (inputs/signature path) size (Files/size path)
        digest (MessageDigest/getInstance "SHA-256")
        decoder (doto (.newDecoder StandardCharsets/UTF_8) (.onMalformedInput CodingErrorAction/REPORT) (.onUnmappableCharacter CodingErrorAction/REPORT))
        result (with-open [source (DigestInputStream. (Files/newInputStream path (make-array java.nio.file.OpenOption 0)) digest)
                           reader (BufferedReader. (InputStreamReader. source decoder))]
                 (let [value (consume reader)]
                   (b/require! (nil? (.readLine reader)) (str "incomplete streamed input: " path)) value))]
    (b/require! (= before (inputs/signature path)) (str "changed while reading: " path))
    (inputs/retain! binding {:path (str path) :sha256 (.formatHex (HexFormat/of) (.digest digest)) :bytes size :roles [role]} before)
    result))
