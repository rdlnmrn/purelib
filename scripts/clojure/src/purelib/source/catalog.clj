(ns purelib.source.catalog
  "Current source scopes and raw UTF8 observations shared by source checks.

  A scan retains input identities, not every source's text and lexical arrays.
  Consumers share one Analysis while processing each file, then release it."
  (:require [clojure.string :as str] [purelib.artifacts.bytes :as b]
            [purelib.file-input :as file] [purelib.kernel.inputs :as inputs]
            [purelib.kernel.native :as native] [purelib.source.census :as census] [purelib.source.facts :as facts]
            [purelib.lake-config :as lake-config])
  (:import [java.nio.file Files]))

(set! *warn-on-reflection* true)

(def module-name census/module-name)
(def file? file/file?)
(def label census/label)
(defn read!
  "Decode and hash the same raw bytes, retaining their unchanged file incarnation."
  ([session filename] (read! session filename "source-check-input"))
  ([session filename role]
   (let [{:keys [path signature sha256 bytes]} (file/observe! filename)]
     (inputs/retain! (:binding session) {:path (str path) :sha256 sha256 :bytes (alength ^bytes bytes) :roles [role]} signature)
     (file/utf8 bytes))))
(defn session
  "Share a source census and parsed configuration over the invocation's retained input binding."
  ([root] (session root (inputs/bindings)))
  ([root binding]
   (let [base {:root (b/path root) :binding binding :scopes (atom {})}]
     (assoc base :config (delay (dissoc (lake-config/read! (:root base) #(read! base %)) "version"))))))
(def configured-scripts census/configured-scripts)
(defn discover-active
  "Perform a complete active source discovery."
  [root config include-scripts?]
  (census/discover-active root config include-scripts?))
(defn command-output [root command]
  (let [temporary (Files/createTempDirectory "source-scope-" (make-array java.nio.file.attribute.FileAttribute 0))]
    (try
      (let [result (native/run! command temporary "scope" {:cwd root})]
        (b/require! (zero? (:raw-exit-code result)) (str "source discovery failed: " (b/utf8 (:stderr result))))
        (b/utf8 (:stdout result)))
      (finally
        (with-open [paths (Files/walk temporary (make-array java.nio.file.FileVisitOption 0))]
          (doseq [path (reverse (sort (iterator-seq (.iterator paths))))] (Files/deleteIfExists path)))))))
(defn visible [root kind]
  (let [root (b/path root) command (case kind
                                    :git ["git" "ls-files" "-z" "--cached" "--others" "--exclude-standard" "--" "*.lean"]
                                    :rg ["rg" "--files" "-0" "-g" "*.lean"])
        paths (set (map #(.resolve root ^String %) (remove empty? (str/split (command-output root command) #"\x00"))))]
    (vec (sort (filter file? paths)))))
(defn select!
  "Select a scope once and retain its census for the publication check."
  [session key discover]
  (if-some [old (get @(:scopes session) key)] (:paths old)
    (let [paths (mapv b/path (discover))]
      (b/require! (and (seq paths) (= (count paths) (count (set paths)))) "source scope must be nonempty and contain distinct files")
      (b/require! (every? file? paths) "explicit scope requires existing .lean files")
      (swap! (:scopes session) assoc key {:paths paths :discover discover}) paths)))
(defn scope! [session kind explicit]
  (select! session [kind explicit]
    (if (seq explicit)
      (fn [] (let [paths (mapv b/path explicit)]
               (b/require! (every? #(and (str/ends-with? (str %) ".lean") (file? %)) paths) "explicit scope requires existing .lean files")
               (vec (sort paths))))
      (case kind :active #(discover-active (:root session) @(:config session) true)
                 (:git :rg) #(visible (:root session) kind)))))
(defn reduce-sources [session paths f initial]
  (reduce (fn [state path] (f state path (facts/prepare (read! session path)))) initial paths))
(defn verify-scopes! [session]
  (doseq [[key {:keys [paths discover]}] @(:scopes session)]
    (b/require! (= paths (mapv b/path (discover))) (str "changed source scope: " key))))
(defn verify! [session]
  (inputs/verify! (:binding session))
  (verify-scopes! session)
  (inputs/verify-signatures! (:binding session)))
