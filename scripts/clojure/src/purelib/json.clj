(ns purelib.json
  "Deterministic JSON and hashes for source review and retained contract records."
  (:require [clojure.data.json :as json] [purelib.artifacts.bytes :as b]
            [purelib.artifacts.names :as names] [purelib.compiled-graph :as graph])
  (:import [java.io Writer StringWriter OutputStreamWriter OutputStream] [java.nio.charset StandardCharsets]
           [java.security MessageDigest DigestOutputStream] [java.util HexFormat]))

(set! *warn-on-reflection* true)

(defn key-text [key]
  (cond (keyword? key) (subs (str key) 1) (string? key) key
        :else (throw (ex-info "expected a string JSON object key" {}))))
(defn quoted [^String text]
  (b/require! (.canEncode (.newEncoder StandardCharsets/UTF_8) text) "invalid Unicode scalar in JSON string")
  (json/write-str text :escape-unicode false :escape-slash false :escape-js-separators false))
(defn write!
  "Stream sorted JSON with exact compact or two-space indented encoding, without recursive traversal."
  [^Writer out value pretty?]
  (let [tasks (java.util.ArrayDeque.)
        emit (fn [^String text] (.write out text))
        line (fn [depth] (when pretty? (.write out "\n") (dotimes [_ depth] (.write out "  "))))]
    (.push tasks [:value value 0])
    (while (not (.isEmpty tasks))
      (let [[kind value depth object? first? previous] (.pop tasks)]
        (if (= kind :entries)
          (if-some [entries (seq value)]
            (let [entry (first entries) key (when object? (key-text (key entry)))]
              (b/require! (or (not object?) first? (not= previous key)) "ambiguous JSON object key")
              (when-not first? (emit ",")) (line (inc depth))
              (when object? (emit (quoted key)) (emit (if pretty? ": " ":")))
              (.push tasks [:entries (next entries) depth object? false key])
              (.push tasks [:value (if object? (val entry) entry) (inc depth)]))
            (do (when-not first? (line depth)) (emit (if object? "}" "]"))))
          (cond
            (map? value) (do (emit "{") (.push tasks [:entries (sort-by (comp key-text key) names/string-compare value) depth true true nil]))
            (sequential? value) (do (emit "[") (.push tasks [:entries value depth false true nil]))
            (string? value) (emit (quoted value))
            (nil? value) (emit "null")
            (true? value) (emit "true")
            (false? value) (emit "false")
            (integer? value) (emit (str value))
            :else (throw (ex-info "unsupported retained JSON value" {:value value}))))))))
(defn encoded
  ([value] (encoded value false))
  ([value pretty?]
   (let [out (StringWriter.)] (write! out value pretty?) (str out (when pretty? "\n")))))
(defn digest
  "Hash the JSON stream without allocating an encoded snapshot."
  ([value] (digest value false))
  ([value pretty?]
   (let [digest (MessageDigest/getInstance "SHA-256")]
     (with-open [out (OutputStreamWriter. (DigestOutputStream. (OutputStream/nullOutputStream) digest) StandardCharsets/UTF_8)]
       (write! out value pretty?) (when pretty? (.write out "\n")))
     (.formatHex (HexFormat/of) (.digest digest)))))
(defn read-file
  "Reject duplicate object keys through the existing checked JSON transport parser."
  [path] (graph/parse-json (b/read-text path)))

(defn atomic-write!
  "Flush a replacement, check its inputs, then publish it atomically with retained permissions."
  ([filename write] (atomic-write! filename write (fn [])))
  ([filename write check!]
  (let [path (b/path filename) parent (.getParent path)
        _ (java.nio.file.Files/createDirectories parent (make-array java.nio.file.attribute.FileAttribute 0))
        mode (if (java.nio.file.Files/exists path b/no-links)
               (java.nio.file.Files/getPosixFilePermissions path b/no-links)
               (java.nio.file.attribute.PosixFilePermissions/fromString "rw-r--r--"))
        temporary (java.nio.file.Files/createTempFile parent "review-" ".json" (make-array java.nio.file.attribute.FileAttribute 0))]
    (try
      (with-open [out (java.nio.file.Files/newBufferedWriter temporary StandardCharsets/UTF_8 (make-array java.nio.file.OpenOption 0))]
        (write out))
      (with-open [channel (java.nio.channels.FileChannel/open temporary (into-array java.nio.file.OpenOption [java.nio.file.StandardOpenOption/WRITE]))]
        (.force channel true))
      (java.nio.file.Files/setPosixFilePermissions temporary mode)
      (check!)
      (java.nio.file.Files/move temporary path (into-array java.nio.file.CopyOption [java.nio.file.StandardCopyOption/ATOMIC_MOVE java.nio.file.StandardCopyOption/REPLACE_EXISTING]))
      (finally (java.nio.file.Files/deleteIfExists temporary))))))

(defn write-file!
  "Atomically replace a JSON output while retaining its existing permissions."
  [filename value pretty?]
  (atomic-write! filename (fn [out] (write! out value pretty?) (when pretty? (.write ^Writer out "\n")))))
