(ns purelib.file-input
  "Exact file observations shared by native and JVM checks."
  (:require [clojure.string :as str] [purelib.unicode :as unicode]
            [purelib.validation :refer [require!]])
  (:import [java.io ByteArrayOutputStream FileInputStream]
           [java.nio ByteBuffer]
           [java.nio.charset CodingErrorAction StandardCharsets]
           [java.nio.file Files FileVisitOption LinkOption Path Paths]
           [java.security MessageDigest]
           [java.util HexFormat]))

(set! *warn-on-reflection* true)

(def ^"[Ljava.nio.file.LinkOption;" no-links (make-array LinkOption 0))

(defn path ^Path [value]
  (let [^Path selected (if (instance? Path value) value (Paths/get (str value) (make-array String 0)))]
    (.toAbsolutePath selected)))

(defn file? [value]
  (Files/isRegularFile (path value) no-links))

(defn files-in
  "List files in the selected directory, retaining the original root path."
  [root recursive? suffix]
  (let [root (path root)]
    (if-not (Files/isDirectory root no-links)
      []
      (let [real (.toRealPath root no-links)
            depth (int (if recursive? Integer/MAX_VALUE 1))]
        (with-open [paths (Files/walk real depth (make-array FileVisitOption 0))]
          (vec (sort-by str unicode/compare-points
                       (for [file (iterator-seq (.iterator paths))
                             :when (and (Files/isRegularFile file no-links)
                                        (or (nil? suffix) (str/ends-with? (str file) suffix)))]
                         (.resolve root (.relativize real file))))))))))

(defn identity-of
  "Observe the current file incarnation and nanosecond modification identities."
  [^Path file]
  (let [attrs (Files/readAttributes file "unix:dev,ino,size,lastModifiedTime,ctime" no-links)]
    (mapv #(get attrs %) ["dev" "ino" "size" "lastModifiedTime" "ctime"])))

(defn signature [^Path file]
  (when (Files/exists file no-links)
    [(str (.toRealPath file no-links)) (identity-of file)]))

(defn utf8 [^bytes data]
  (.toString (.decode (doto (.newDecoder StandardCharsets/UTF_8)
                        (.onMalformedInput CodingErrorAction/REPORT)
                        (.onUnmappableCharacter CodingErrorAction/REPORT))
                     (ByteBuffer/wrap data))))

(defn read-text
  "Read UTF-8 text without file size or seek assumptions, including Linux procfs files."
  [filename]
  (with-open [input (FileInputStream. (.toFile (path filename)))
              output (ByteArrayOutputStream.)]
    (.transferTo input output)
    (utf8 (.toByteArray output))))

(defn sha256 [^bytes data]
  (.formatHex (HexFormat/of) (.digest (MessageDigest/getInstance "SHA-256") data)))

(defn sha256-text [^String text]
  (require! (.canEncode (.newEncoder StandardCharsets/UTF_8) text) "invalid Unicode source text")
  (sha256 (.getBytes text StandardCharsets/UTF_8)))

(defn observe!
  "Read and hash the same raw bytes, retaining the original path incarnation."
  [filename]
  (let [path (path filename)
        _ (require! (file? path) (str "missing regular input: " path))
        before (signature path)
        data (Files/readAllBytes path)]
    (require! (and (some? before) (= before (signature path)) (= (alength data) (get-in before [1 2])))
              (str "changed while reading: " path))
    {:path path :signature before :bytes data :sha256 (sha256 data)}))
