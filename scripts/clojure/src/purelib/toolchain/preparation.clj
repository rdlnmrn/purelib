(ns purelib.toolchain.preparation
  "Shared SDK preparation, complete native input bindings and checked compile checkpoints."
  (:refer-clojure :exclude [run!])
  (:require [clojure.string :as str] [purelib.artifacts.bytes :as b] [purelib.file-input :as file-input]
            [purelib.artifacts.inputs :as compiled]
            [purelib.json :as j] [purelib.kernel.inputs :as inputs] [purelib.resources :as resources]
            [purelib.runtime :as runtime]
            [purelib.toolchain.files :as f] [purelib.verification.stage :as stage]
            [purelib.verification.checkpoints :as checkpoints])
  (:import [java.nio.file Files Path CopyOption StandardCopyOption FileVisitOption]
           [java.nio.file.attribute FileTime]
           [java.util.concurrent Callable Executors ExecutionException TimeUnit]))

(set! *warn-on-reflection* true)

(defn- parallel-mapv [f items]
  (let [n (count items)
        workers (min 16 (max 1 (int (resources/cpus))))]
    (if (or (<= workers 1) (<= n 32))
      (mapv f items)
      (let [chunk-size (max 1 (quot (+ n workers -1) workers))
            chunks (vec (partition-all chunk-size items))
            executor (Executors/newFixedThreadPool (min workers (count chunks)))]
        (try
          (let [futures (mapv (fn [chunk]
                                (.submit executor ^Callable (fn [] (mapv f chunk))))
                              chunks)]
            (into [] (mapcat (fn [^java.util.concurrent.Future fut]
                               (try (.get fut)
                                    (catch ExecutionException e (throw (.getCause e))))))
                  futures))
          (finally
            (.shutdownNow executor)
            (.awaitTermination executor 15 TimeUnit/SECONDS)))))))

(def compiled-parts [".olean" ".olean.server" ".olean.private" ".ir.sig" ".ir"])
(def parts (into compiled-parts [".ilean" ".c"]))
(defn session
  ([] (session (into {} (System/getenv))))
  ([environment]
   (let [binding (inputs/bindings)]
     {:binding binding :environment environment :runtime (delay (inputs/runtime! binding)) :trees (volatile! {})})))
(defn reader! [session namespace]
  (let [selected @(:runtime session)]
    {"schema" "purelib-sdk-reader-v2" "contract" "purelib-native-sdk-v1" "java" (:java selected) "version" (:version selected)
     "classpath" (:classpath selected) "key" (runtime/phase-key (:binding session) [namespace])
     ;; Namespace dependencies select code. Retain non-code classpath resources
     ;; conservatively, including the compiled reader's loaded policy tables.
     "resources" (into (sorted-map)
                   (for [row (inputs/rows (:binding session))
                         :when (and (some #{"host-reader-source"} (:roles row))
                                    (not (re-find #"\.cljc?$" (:path row))))]
                     [(:path row) (:sha256 row)]))}))
(defn reader-identity
  "Separate producer provenance from the native SDK generation and validation contract."
  [reader]
  (case (get reader "schema")
    "purelib-sdk-reader-v1" (assoc (dissoc reader "schema" "key") "contract" "purelib-native-sdk-v1")
    "purelib-sdk-reader-v2" (dissoc reader "schema" "key")
    reader))
(defn signature [filename]
  (let [path (b/path filename) [dev ino size ^FileTime modified ^FileTime changed] (b/identity-of path)]
    [(str (.toRealPath path b/no-links)) dev ino size (.to modified TimeUnit/NANOSECONDS) (.to changed TimeUnit/NANOSECONDS)]))
(defn bind! [binding filename]
  (let [row (f/bind! binding filename)] (assoc row "signature" (signature filename))))
(defn refresh-rows
  "Refresh cached metadata after checked bytes, without freezing mutable build outputs."
  [rows]
  (try
    (when (vector? rows)
      (let [memo (java.util.concurrent.ConcurrentHashMap.)]
        (parallel-mapv
          (fn [row]
            (b/require! (and (map? row) (string? (get row "path")) (string? (get row "sha256"))
                             (vector? (get row "signature"))) "incomplete SDK byte binding")
            (let [path (b/path (get row "path")) before (signature path)
                  actual (if (= before (get row "signature")) (get row "sha256")
                           (or (.get memo before)
                               (let [sha (b/file-sha path)]
                                 (.putIfAbsent memo before sha)
                                 sha)))]
              (b/require! (and (= actual (get row "sha256")) (= before (signature path))) "stale SDK byte binding")
              (assoc row "signature" before)))
          rows)))
    (catch Exception _ nil)))
(defn adopt! [binding rows]
  (let [checked (parallel-mapv
                  (fn [row]
                    (let [path (b/path (get row "path"))
                          observed (inputs/signature path)]
                      (b/require! (some? observed) (str "missing SDK input: " path))
                      (let [[real [dev ino size ^FileTime modified ^FileTime changed]] observed
                            sig [real dev ino size (.to modified TimeUnit/NANOSECONDS) (.to changed TimeUnit/NANOSECONDS)]]
                        (b/require! (= (get row "signature") sig) "SDK bytes changed before adoption")
                        [row path observed size])))
                  rows)]
    (clojure.core/run! (fn [[row path observed size]]
                         (inputs/retain! binding {:path (str path) :sha256 (get row "sha256") :bytes size :roles ["sdk-input"]} observed))
                       checked))
  rows)
(defn emission [rows stem]
  (when (and (vector? rows) (= (count parts) (count rows))
             (= (set (map #(str stem %) parts)) (set (map #(get % "path") rows)))) (refresh-rows rows)))
(defn read-cache [filename] (try (j/read-file filename) (catch Exception _ nil)))
(defn write! [filename value] (checkpoints/write! filename value))
(defn mkdir! ^Path [filename]
  (Files/createDirectories (b/path filename) (make-array java.nio.file.attribute.FileAttribute 0)))
(defn copy! [binding source destination]
  (let [expected (f/sha! binding source) destination (b/path destination)]
    (mkdir! (.getParent destination))
    (Files/copy (b/path source) destination ^"[Ljava.nio.file.CopyOption;" (into-array CopyOption [StandardCopyOption/REPLACE_EXISTING StandardCopyOption/COPY_ATTRIBUTES]))
    (b/require! (= expected (b/file-sha destination)) (str "SDK copy differs: " destination))
    (inputs/verify-signatures! binding) destination))
(def files-in file-input/files-in)
(defn tree! [session root recursive? suffix]
  (let [key [(str (b/path root)) recursive? suffix] paths (files-in root recursive? suffix)]
    (if-some [old (get @(:trees session) key)] (b/require! (= old paths) (str "SDK input census changed: " root))
      (vswap! (:trees session) assoc key paths)) paths))
(defn verify! [session]
  (doseq [[[root recursive? suffix] paths] @(:trees session)]
    (b/require! (= paths (files-in root recursive? suffix)) (str "SDK input census changed: " root)))
  (inputs/verify-signatures! (:binding session)))
(defn verify-rows! [rows]
  (parallel-mapv (fn [row] (b/require! (= (get row "signature") (signature (get row "path"))) "SDK output changed before selection")) rows)
  nil)
(defn publish! [session workspace filename value]
  (j/atomic-write! filename
    #(do (.write ^java.io.Writer % ^String (f/record-text value)) (.write ^java.io.Writer % "\n"))
    #(do (verify! session) (inputs/verify-signatures! workspace) (verify-rows! (get value "outputs" [])))))
(declare links)
(defn cached! [session filename key reader selection]
  (try
    (let [saved (read-cache filename)
          _ (b/require! (and (= key (get saved "key")) (= (reader-identity reader) (reader-identity (get saved "reader")))
                             (string? (get saved selection)) (seq (get saved "inputs")) (seq (get saved "outputs"))
                             (map? (get saved "links"))) "no current SDK selection")
          in (refresh-rows (get saved "inputs")) out (refresh-rows (get saved "outputs"))
          selected (b/path (get saved selection)) directory (if (= selection "lake") (.getParent (.getParent selected)) selected)]
      (b/require! (and in out (= (get saved "links") (links directory))) "stale SDK selection")
      (adopt! (:binding session) in) (verify! session) (verify-rows! out)
      (let [updated (assoc saved "inputs" in "outputs" out)]
        (when-not (= updated saved) (publish! session (inputs/bindings) filename updated)) updated))
    (catch Exception _ nil)))
(defn selection!
  "Adopt compatible v1 receipts only after matching their complete recipe and checking native bytes."
  [session cache recipe reader selection]
  (let [key (f/record-key recipe) receipt (f/child cache (str key ".json"))]
    (or (cached! session receipt key reader selection)
        (some (fn [candidate]
                (let [old (read-cache candidate) producer (get old "reader")]
                  (when (and (= "purelib-sdk-reader-v1" (get producer "schema"))
                             (= (reader-identity reader) (reader-identity producer))
                             (= (get old "key") (f/record-key (assoc recipe "reader" producer))))
                    (when-let [saved (cached! session candidate (get old "key") reader selection)]
                      ;; Retain the original producer, selected paths and checked emissions.
                      (let [adopted (assoc saved "key" key)]
                        (publish! session (inputs/bindings) receipt adopted) adopted)))))
              ;; Prefer the most recently selected compatible SDK so a migration
              ;; does not switch paths to an older equivalent native build.
              (sort-by #(Files/getLastModifiedTime (b/path %) b/no-links)
                       #(compare %2 %1) (files-in cache false ".json"))))))
(defn executable! [session name]
  (let [path (some (fn [directory]
                    (let [path (.resolve (b/path (if (str/blank? directory) "." directory)) ^String name)]
                      (when (and (Files/isRegularFile path b/no-links) (Files/isExecutable path)) (.toRealPath path b/no-links))))
                  (str/split (get (:environment session) "PATH" "") #":" -1))]
    (b/require! path (str "missing tool: " name)) (bind! (:binding session) path) path))
(defn tool-inputs! [session prefix]
  (let [paths (vec (concat (mapcat #(tree! session (f/child prefix %) true nil) ["include" "lib/clang" "lib/glibc"])
                           (tree! session (f/child prefix "lib/lean") false ".so")
                           (map #(executable! session %) ["ar" "nm" "patch"])))
        binding (:binding session)
        observed (parallel-mapv
                   (fn [filename]
                     (let [path (b/path filename)
                           before (inputs/signature path)]
                       (b/require! (some? before) (str "missing SDK tool input: " path))
                       (let [sha (b/file-sha path)
                             after (inputs/signature path)]
                         (b/require! (= before after) (str "SDK tool input changed while reading: " path))
                         (let [[real [dev ino size ^FileTime modified ^FileTime changed]] before]
                           {:path path :sha sha :observed before :size size
                            :row {"path" (str path) "sha256" sha
                                  "signature" [real dev ino size (.to modified TimeUnit/NANOSECONDS) (.to changed TimeUnit/NANOSECONDS)]}}))))
                   paths)]
    (mapv (fn [{:keys [path sha observed size row]}]
            (inputs/retain! binding {:path (str path) :sha256 sha :bytes size :roles ["sdk-input"]} observed)
            row)
          observed)))
(defn compiled! [session request]
  (let [result (compiled/execute (assoc request "signatures" true))
        pins (into {} (map (fn [row] [(:path row) {"path" (:path row) "sha256" (:sha256 row) "signature" (:signature row)}])) (:inputs result))]
    (adopt! (:binding session) (vec (vals pins))) (assoc result :pins pins)))
(defn artifacts [prepared directory inventory]
  (mapv (fn [owner]
          (let [module (:name owner) paths (mapv #(str (f/child directory (str (str/replace module "." "/") %))) compiled-parts)
                pins (mapv #((:pins prepared) %) paths)]
            (b/require! (every? some? pins) (str "missing compiled SDK provider: " module))
            {:name module :paths paths :pins pins})) (:modules inventory)))
(defn environment [session]
  (apply dissoc (:environment session) ["LEAN_SYSROOT" "LEAN_PATH" "LEAN_GITHASH" "LAKE_OVERRIDE_LEAN"]))
(defn run!
  ([command directory environment label] (run! command directory environment label {}))
  ([command directory environment label options]
   (let [compilation? (some #(str/ends-with? (str %) ".lean") command)
         record! #(write! (f/child directory (str "process-receipts/" label ".json")) %)
         _ (mkdir! (f/child directory "process-receipts"))
         result (stage/run! label (mapv str command)
                           (merge {:directory directory :cwd directory :environment environment :output-stream System/err
                                   :timeout-ms (if compilation? 120000 300000) :on-shutdown record!} options))]
     (record! result)
     (b/require! (zero? (get result "exit_code")) (str label " failed (" (get result "exit_code") "); see " (get result "log")))
     (when (and compilation? (>= (get result "seconds") 30))
       (.println System/err (str label " exceeded the 30s integration target; profile before integration"))) result)))
(defn query! [session command cwd]
  (:stdout (f/run! command {:cwd cwd :environment (environment session) :capture? true})))
(defn compile! [session workspace directory environment label command key stem]
  (let [checkpoint (f/child directory (str label ".json")) saved (read-cache checkpoint)
        old (when (= key (get saved "key")) (emission (get saved "outputs") stem))]
    (if old (do (adopt! workspace old) (verify! session) (inputs/verify-signatures! workspace) old)
      (do (run! command directory environment label)
          (let [out (mapv #(bind! workspace (str stem %)) parts)]
            (publish! session workspace checkpoint {"key" key "outputs" out}) out)))))
(defn links [target]
  (with-open [paths (Files/walk (b/path target) (make-array FileVisitOption 0))]
    (into {} (for [path (iterator-seq (.iterator paths)) :when (Files/isSymbolicLink path)]
               [(str path) (str (Files/readSymbolicLink path))]))))
(defn overlay! [prefix target replacements]
  (let [prefix (b/path prefix) target (b/path target) selected (set (map f/path (keys replacements)))]
    (letfn [(visit [^Path owner ^Path destination ^Path relative]
              (mkdir! destination)
              (with-open [entries (Files/newDirectoryStream owner)]
                (doseq [^Path entry entries :let [path (.resolve relative (.getFileName entry))]]
                  (cond (selected path) nil
                        (some #(.startsWith ^Path % path) selected)
                        (do (b/require! (Files/isDirectory entry b/no-links) (str "replacement parent is not a directory: " entry))
                            (visit entry (.resolve destination (.getFileName entry)) path))
                        :else (Files/createSymbolicLink (.resolve destination (.getFileName entry)) entry (make-array java.nio.file.attribute.FileAttribute 0))))))]
      (visit prefix target (java.nio.file.Paths/get "" (make-array String 0))))
    (doseq [[relative source] replacements]
      (let [destination (.resolve target (f/path relative))]
        (mkdir! (.getParent destination))
        (Files/copy (b/path source) destination ^"[Ljava.nio.file.CopyOption;" (into-array CopyOption [StandardCopyOption/COPY_ATTRIBUTES])))) target))
