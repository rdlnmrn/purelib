(ns purelib.toolchain.prefix
  "Materialize and validate a detached, byte-bound Core compiler epoch."
  (:require [clojure.string :as str] [purelib.artifacts.bytes :as b] [purelib.artifacts.names :as names]
            [purelib.compiled-graph :as graph] [purelib.file-input :as file-input] [purelib.json :as j]
            [purelib.kernel.inputs :as inputs] [purelib.toolchain.combined :as combined]
            [purelib.toolchain.combined-receipt :as receipt] [purelib.toolchain.core-bootstrap :as core]
            [purelib.toolchain.epoch-job :as job] [purelib.toolchain.files :as f]
            [purelib.toolchain.preparation :as sdk] [purelib.verification.lock :as lock])
  (:import [java.nio.file Files Path SimpleFileVisitor FileVisitResult CopyOption LinkOption StandardCopyOption]
           [java.nio.file.attribute PosixFilePermissions]))

(set! *warn-on-reflection* true)

(defn- truthy? [value]
  (not (or (nil? value) (false? value) (and (number? value) (zero? value))
           (and (or (string? value) (coll? value)) (empty? value)))))
(defn read-config!
  "Read and bind a supported Core configuration."
  [binding path]
  (let [config (f/read! binding path)]
    (b/require! (= (contains? config "combined_frontend") (get config "rebuild_all" false))
                "full Core regeneration requires the combined frontend contract")
    config))

(defn check!
  "Verify the reviewed configuration and every retained source, native and compiled part."
  ([binding config prefix] (check! (assoc (sdk/session) :binding binding) config prefix nil))
  ([session config prefix frontend]
  (let [binding (:binding session) prefix (f/canonical prefix)
        cfg (read-config! binding config) record (f/read! binding (f/child prefix "CORE-PREFIX.json"))]
    (b/require! (and (map? record) (contains? record "epoch_key")
                     (every? #(vector? (get record %)) ["selected_source_inputs" "selected_sources" "native_inputs" "required_roots_missing" "rows"]))
                "incomplete Core prefix record")
    (b/require! (not (truthy? (get cfg "production_review_pending" true)))
                "Core compatibility review is pending; this prefix is a private checkpoint")
    (b/require! (= (get-in record ["config" "sha256"]) (f/sha! binding config)) "Core source configuration changed")
    (b/require! (= (contains? cfg "combined_frontend") (contains? record "combined_frontend"))
                "combined frontend provenance differs from the Core configuration")
    (receipt/verify-pins! binding [(get record "selected_source_inputs") (get record "selected_sources") (get record "native_inputs")])
    (b/require! (empty? (get record "required_roots_missing")) "Core boundary providers are missing")
    (if (contains? cfg "combined_frontend")
      (let [base (f/canonical (get record "base_sysroot"))
            frontend-pin (combined/frontend-config! binding cfg config frontend)
            recorded-frontend (get record "combined_frontend")
            _ (b/require! (and (= (f/record-key (dissoc record "epoch_key")) (get record "epoch_key"))
                               (= (get frontend-pin "sha256") (get recorded-frontend "sha256"))
                               (= (get cfg "upstream_compiler_sha256") (get-in record ["upstream_compiler" "sha256"])))
                          "combined Core content key or frontend/compiler pin differs")
            _ (doseq [pin [recorded-frontend (get record "upstream_compiler")]] (f/verify! binding pin))
            native-path (f/verify! binding (get record "native_test_receipt"))
            native (f/read! binding native-path)
            legacy? (not (contains? native "schema"))
            _ (b/require! (or legacy? (= "purelib-combined-native-v1" (get native "schema")))
                          "unsupported combined native receipt")
            checked (receipt/epoch! session cfg config base (combined/installed-owners session base) (get record "epoch") legacy?)
            archives (receipt/native! binding cfg base record checked native legacy?)]
        (receipt/paths! binding cfg prefix record (:compiled checked) archives native))
      (doseq [row (get record "rows")]
        (b/require! (map? (get row "parts")) "missing Core provider parts")
        (doseq [reference (vals (get row "parts"))] (f/verify! binding reference))))
    (sdk/verify! session)
    (get record "epoch_key"))))

(defn- validation-recipe! [session prefix config frontend]
  (let [binding (:binding session)]
    {"schema" "purelib-combined-prefix-validation-v1"
     "manifest" (f/bind! binding (f/child prefix "CORE-PREFIX.json"))
     "config" (f/bind! binding config)
     "frontend" (f/bind! binding frontend)
     "validator" (sdk/reader! session 'purelib.toolchain.prefix)}))

(defn- recorded-trees [session]
  (mapv (fn [[[root recursive? suffix] paths]] [root recursive? suffix (mapv str paths)])
        (sort-by (comp str key) @(:trees session))))

(defn- retain-validation! [session validation]
  (let [binding (:binding validation)
        {:keys [signatures]} @binding
        entries (mapv (fn [row] [row (get signatures (:path row))]) (inputs/rows binding))]
    (inputs/retain-many! (:binding session) entries))
  (doseq [[key paths] @(:trees validation)]
    (let [old (get @(:trees session) key)]
      (b/require! (or (nil? old) (= old paths)) "combined SDK input census changed during selection")
      (vswap! (:trees session) assoc key paths))))

(defn- validation-coverage! [session recipe manifest row-count]
  (let [binding (:binding session) observed (:rows @binding)
        bound (fn [path] (get observed (str (b/path (f/path path)))))
        prefix-pins (concat (keep manifest ["epoch" "native_test_receipt" "upstream_compiler" "combined_frontend"])
                            (mapcat manifest ["selected_source_inputs" "selected_sources" "native_inputs"])
                            (mapcat #(vals (get % "parts")) (get manifest "rows")))
        required (concat (map recipe ["manifest" "config" "frontend"]) prefix-pins)
        installed-root (str (f/child (f/canonical (get manifest "base_sysroot")) "lib/lean"))]
    (b/require! (and (= row-count (count observed)) (seq (get @(:trees session) [installed-root true ".olean"]))
                     (every? (fn [{:strs [path sha256]}] (and path sha256 (= sha256 (:sha256 (bound path))))) required))
                "incomplete combined SDK validation coverage")))

(def ^:private verdict-prefix "{\"digest\":\"")
(def ^:private verdict-middle "\",\"verdict\":")

(defn- parse-cached-verdict [filename]
  (when (Files/isRegularFile (f/path filename) b/no-links)
    (let [^String text (b/read-text (f/path filename))
          prefix-len (count verdict-prefix)
          middle-pos (+ prefix-len 64)
          payload-pos (+ middle-pos (count verdict-middle))]
      (if (and (> (count text) payload-pos)
               (str/starts-with? text verdict-prefix)
               (str/starts-with? (subs text middle-pos) verdict-middle)
               (= \} (.charAt text (dec (count text)))))
        (let [digest (subs text prefix-len middle-pos)
              payload (subs text payload-pos (dec (count text)))]
          (when (= digest (file-input/sha256-text payload))
            (graph/parse-json payload)))
        (let [{:strs [verdict verdict_json digest]} (sdk/read-cache filename)]
          (cond
            (and (string? verdict_json) (= digest (file-input/sha256-text verdict_json)))
            (graph/parse-json verdict_json)

            (and (map? verdict) (= digest (j/digest verdict)))
            verdict

            :else nil))))))

(defn- reload-validation! [filename session recipe manifest]
  (try
    (let [verdict (parse-cached-verdict filename)
          {:strs [epoch inputs trees]} verdict
          validation (sdk/session (:environment session))]
      (b/require! (and (map? verdict) (= recipe (get verdict "recipe")) (= epoch (get manifest "epoch_key"))
                       (vector? inputs) (seq inputs) (vector? trees)) "no intact combined SDK validation")
      (inputs/adopt-observations! (:binding validation) inputs)
      (doseq [[root recursive? suffix paths] trees]
        (b/require! (= paths (mapv str (sdk/tree! validation root recursive? suffix)))
                    "combined SDK validation census changed"))
      (validation-coverage! validation recipe manifest (count inputs))
      (b/require! (= (count trees) (count @(:trees validation))) "duplicate combined SDK validation census")
      validation)
    (catch java.lang.InterruptedException error (throw error))
    (catch Exception _ nil)))

(defn check-combined!
  "Reuse an intact full validation while the exact validator, input incarnations and censuses match."
  [session config prefix frontend cache manifest]
  (let [prefix (f/canonical prefix) config (b/path config) frontend (b/path frontend)
        recipe (validation-recipe! session prefix config frontend)
        directory (sdk/mkdir! (f/child cache "accepted-core"))
        key (j/digest recipe) filename (f/child directory (str key ".json"))]
    (if-let [validation (reload-validation! filename session recipe manifest)]
      (do (retain-validation! session validation) (get manifest "epoch_key"))
      (lock/with-lock! (f/child directory (str key ".lock")) true
        (fn []
          (if-let [validation (reload-validation! filename session recipe manifest)]
            (do (retain-validation! session validation) (get manifest "epoch_key"))
            (let [validation (sdk/session (:environment session))
                  epoch (check! validation config prefix frontend)
                  binding (:binding validation)
                  rows (inputs/rows binding)
                  _ (b/require! (= epoch (get manifest "epoch_key")) "combined SDK manifest changed during validation")
                  _ (validation-coverage! validation recipe manifest (count rows))
                  verdict {"recipe" recipe "epoch" epoch "inputs" (inputs/observations binding rows)
                           "trees" (recorded-trees validation)}
                  payload (j/encoded verdict)
                  digest (file-input/sha256-text payload)]
              (retain-validation! session validation)
              (j/atomic-write! filename
                (fn [^java.io.Writer writer]
                  (.write writer ^String verdict-prefix)
                  (.write writer ^String digest)
                  (.write writer ^String verdict-middle)
                  (.write writer ^String payload)
                  (.write writer "}"))
                #(sdk/verify! session))
              epoch)))))))

(defn- copy-directory!
  "Copy a directory link's target while retaining links within that target."
  [^Path source ^Path destination]
  (Files/walkFileTree source
    (proxy [SimpleFileVisitor] []
      (preVisitDirectory [directory attrs]
        (Files/createDirectories (.resolve destination (.relativize source directory)) (make-array java.nio.file.attribute.FileAttribute 0))
        FileVisitResult/CONTINUE)
      (visitFile [file attrs]
        (Files/copy ^Path file (.resolve destination (.relativize source file))
                    ^"[Ljava.nio.file.CopyOption;" (into-array CopyOption [LinkOption/NOFOLLOW_LINKS StandardCopyOption/COPY_ATTRIBUTES]))
        FileVisitResult/CONTINUE)
      (postVisitDirectory [directory error]
        (when error (throw error))
        (let [target (.resolve destination (.relativize source directory))]
          (Files/setPosixFilePermissions target (Files/getPosixFilePermissions directory b/no-links))
          (Files/setLastModifiedTime target (Files/getLastModifiedTime directory b/no-links)))
        FileVisitResult/CONTINUE))))
(defn- layout!
  "Create real directories and per-file links, detaching linked directory targets."
  [^Path base ^Path prefix]
  (Files/walkFileTree base
    (proxy [SimpleFileVisitor] []
      (preVisitDirectory [directory attrs]
        (Files/createDirectories (.resolve prefix (.relativize base directory)) (make-array java.nio.file.attribute.FileAttribute 0))
        FileVisitResult/CONTINUE)
      (visitFile [file attrs]
        (let [destination (.resolve prefix (.relativize base file))]
          (if (and (Files/isSymbolicLink file) (Files/isDirectory file b/no-links))
            (copy-directory! (.toRealPath ^Path file b/no-links) destination)
            (Files/createSymbolicLink destination file (make-array java.nio.file.attribute.FileAttribute 0))))
        FileVisitResult/CONTINUE))))
(defn- sources! [binding cfg ^Path config ^Path base ^Path prefix]
  (reduce
    (fn [state row]
      (let [relative (str (str/replace (get row "module") "." "/") ".lean")
            old (f/child base (str "src/lean/" relative)) new (f/child prefix (str "src/lean/" relative))
            patch (f/child (or (.getParent config) (f/path ".")) (get row "patch"))]
        (b/require! (= (f/sha! binding old) (get row "original_source_sha256")) (str "original Core source mismatch: " old))
        (b/require! (= (f/sha! binding patch) (get row "patch_sha256")) "patch mismatch")
        (f/copy-new! binding old new)
        (f/run! ["patch" "--batch" "--fuzz=0" "--no-backup-if-mismatch" "-p1" "-d" (f/child prefix "src/lean") "-i" (f/canonical patch)])
        (b/require! (= (f/sha! binding new) (get row "candidate_source_sha256")) "patched source mismatch")
        (-> state (update :inputs conj (f/bind! binding patch)) (update :selected conj (f/bind! binding new)))))
    {:inputs [] :selected []} (get cfg "sources")))
(defn- compiled-parts [epoch]
  (reduce (fn [parts row]
            (let [module (get row "module")]
              (if (#{"Init" "Lean" "Std" "Lake"} (first (str/split module #"\.")))
                (assoc-in parts [module (get row "part")] (get row "immutable")) parts)))
          {} (get epoch "rows")))
(defn- retain-parts! [binding epoch parts prefix]
  (let [compiled (into {} (map (juxt #(get % "module") identity)) (get epoch "compiled_rows"))]
    (core/parallel-mapv! 16
      (fn [[module selected]]
        (b/require! (= (set job/parts) (set (keys selected)))
                    "incomplete Core provider artifact set")
        {"module" module
         "parts" (into {}
                   (for [[extension reference] (concat selected (when-let [row (get compiled module)]
                                                                 (map #(vector % (get-in row ["parts" %])) [".c" ".ilean"])))]
                     (let [target (f/child prefix (str "lib/lean/" (str/replace module "." "/") extension))]
                       (f/copy-new! binding (f/verify! binding reference) target)
                       [extension (f/bind! binding target)])))})
      (sort-by key names/string-compare parts))))
(defn- executable! [binding source destination]
  (f/copy-new! binding source destination)
  (Files/setPosixFilePermissions (f/path destination) (PosixFilePermissions/fromString "rwxr-xr-x")) destination)
(defn- native! [binding cfg options base prefix]
  (let [{:keys [native-tests archive archive-sha256 objects-json object object-sha256]} options
        host (f/read! binding native-tests) exe (f/child prefix "bin/lean") lake (f/child prefix "bin/lake")
        combined? (contains? cfg "combined_frontend")
        archive-reference {"path" archive "sha256" archive-sha256}
        main-archive (f/child prefix "lib/lean/libLean.a")
        receipt (if objects-json (f/read! binding objects-json) {"objects" [{"path" object "sha256" object-sha256}]})
        _ (when combined?
            (b/require! (and (= "POST_BOOTSTRAP_COMPLETE_CORE" (get host "phase"))
                             (= (get-in host ["final_native" "archive_receipt"]) (f/bind! binding objects-json))
                             (true? (get receipt "objects_in_archives"))
                             (= archive-reference (get receipt "archive")))
                        "combined prefix must retain the original final native archive"))
        _ (executable! binding (f/verify! binding (get host "host")) exe)
        _ (f/copy-new! binding (f/verify! binding archive-reference) main-archive)
        _ (b/require! (and (vector? (get receipt "objects"))
                           (every? #(or (not (contains? receipt %)) (vector? (get receipt %))) ["archives" "object_archives"]))
                      "incomplete native object receipt")
        archives (reduce
                   (fn [archives row]
                     (let [name (get row "name") reference (get row "binding")]
                       (b/require! (#{"libLean.a" "libInit.a" "libStd.a"} name) "unsupported native archive")
                       (if (= name "libLean.a")
                         (do (b/require! (= (get reference "sha256") archive-sha256) "main native archive differs")
                             (f/verify! binding reference) archives)
                         (let [destination (f/child prefix (str "lib/lean/" name))]
                           (b/require! (not-any? #(= name (first %)) archives) "duplicate native archive")
                           (f/copy-new! binding (f/verify! binding reference) destination)
                           (conj archives [name destination])))))
                   [["libLean.a" main-archive]] (get receipt "archives"))
        assignments (get receipt "object_archives" (mapv #(hash-map "object" % "archive" "libLean.a") (get receipt "objects")))
        required (set (map #(get % "archive" "libLean.a") (get cfg "native_replacements")))
        available (set (map first archives))]
    (b/require! (= (mapv #(get % "object") assignments) (get receipt "objects")) "native object archive assignments differ")
    (b/require! (every? available required) "native replacement archives are missing")
    (let [objects (mapv (fn [row]
                          (let [reference (get row "object") name (get row "archive")
                                destination (f/child prefix (str "core-native/" (.getFileName (f/path (get reference "path"))))) ]
                            (b/require! (available name) "native object archive is missing")
                            (f/copy-new! binding (f/verify! binding reference) destination)
                            {:archive name :path destination})) assignments)
          grouped (group-by :archive objects)]
      (doseq [[name archive] archives :let [selected (get grouped name)] :when (and (not combined?) (seq selected))]
        (f/run! (into [(f/child base "bin/llvm-ar") "rcs" archive] (map :path selected))))
      (executable! binding (f/child base "bin/lake") lake)
      (mapv #(f/bind! binding %) (concat [exe lake] (map second archives) (map :path objects))))))

(defn materialize!
  "Retain selected sources, complete compiled providers and patched native tools in a fresh sysroot."
  [binding {:keys [config epoch base prefix native-tests] :as options}]
  (let [config (f/path config) cfg (read-config! binding config) epoch-value (f/read! binding epoch)
        base (f/canonical base) prefix (f/canonical prefix)
        frontend (when (contains? cfg "combined_frontend") (combined/frontend-config! binding cfg config))]
    (b/require! (and (every? #(vector? (get cfg %)) ["sources" "native_replacements" "project_boundary_roots"])
                     (vector? (get epoch-value "rows"))
                     (or (not (contains? epoch-value "compiled_rows")) (vector? (get epoch-value "compiled_rows"))))
                "incomplete Core configuration or epoch")
    (b/require! (not (.startsWith prefix base)) "prefix must be outside the original toolchain")
    (b/require! (not (Files/exists prefix b/no-links)) "use a fresh detached prefix; no mutation of an accepted epoch")
    (b/require! (= (f/sha! binding (f/child base "bin/lean")) (get cfg "upstream_compiler_sha256"))
                "original compiler differs from the pinned baseline")
    (when frontend
      (let [native (f/read! binding native-tests) request (f/read! binding (f/verify! binding (get epoch-value "request")))
            graph (f/read! binding (f/verify! binding (get request "full_import_graph")))
            rows (get epoch-value "compiled_rows") emitted (set (map #(get % "module") rows))]
        (b/require! (and (= (f/bind! binding epoch) (get native "epoch"))
                         (= (get request "host") (get native "bootstrap_host"))
                         (= (get request "source_config") (f/bind! binding config))
                         (true? (get request "regenerate_all_core"))
                         (= (count rows) (count emitted))
                         (= emitted (set (keys graph)) (set (get request "topological_order")))
                         (every? emitted (get request "installed_core_owners"))
                         (every? #(= (set job/emitted-parts) (set (keys (get % "parts")))) rows))
                    "combined prefix requires the complete linked Core epoch")))
    (layout! base prefix)
    (let [{:keys [inputs selected]} (sources! binding cfg config base prefix)
          parts (compiled-parts epoch-value) rows (retain-parts! binding epoch-value parts prefix)
          native (native! binding cfg options base prefix)
          driver (f/child (or (.getParent config) (f/path ".")) (get cfg "native_driver_source"))]
      (b/require! (= (f/sha! binding driver) (get cfg "native_driver_source_sha256")) "native CLI source mismatch")
      (let [contents (cond-> {"config" (f/bind! binding config) "epoch" (f/bind! binding epoch)
                      "native_test_receipt" (f/bind! binding native-tests) "native_inputs" native
                      "selected_source_inputs" (conj inputs (f/bind! binding driver)) "selected_sources" selected
                      "rows" rows "required_roots_missing" (vec (sort names/string-compare (remove (set (keys parts)) (set (get cfg "project_boundary_roots")))))
                      "base_sysroot" (str base) "upstream_compiler" (f/bind! binding (f/child base "bin/lean"))
                      "status" "PRIVATE_PREFIX_MATERIALIZED_REQUIRES_CORE_COMPATIBILITY_REVIEW"
                              "shared_frontend" "Original shared libraries retained; patched static host/archive and actual plugin regression are separately bound."}
                       frontend (assoc "combined_frontend" frontend))
            contents (assoc contents "epoch_key" (f/record-key contents)) target (f/child prefix "CORE-PREFIX.json")]
        (doseq [[option expected] [["--print-prefix" prefix] ["--print-libdir" (f/child prefix "lib/lean")]]]
          (b/require! (= (str expected) (str/trim (:stdout (f/run! [(f/child prefix "bin/lean") option] {:capture? true}))))
                      "native CLI selected wrong detached prefix"))
        (f/publish-record! binding target contents)
        target))))

(def usage "Usage: prepare_prefix {materialize,check} --config CONFIG --prefix PREFIX [--epoch EPOCH --base BASE --native-tests RECEIPT --archive ARCHIVE --archive-sha256 SHA --objects-json RECEIPT | --object OBJECT --object-sha256 SHA]")
(def option-names #{"config" "prefix" "epoch" "base" "native-tests" "archive" "archive-sha256" "objects-json" "object" "object-sha256"})
(defn arguments [args]
  (let [[mode & args] args]
    (b/require! (#{"materialize" "check"} mode) "expected materialize or check")
    (loop [args (mapcat #(if (str/starts-with? % "--") (str/split % #"=" 2) [%]) args) options {:mode mode}]
      (if (empty? args)
        (do (b/require! (every? options [:config :prefix]) "--config and --prefix are required") options)
        (let [[arg value & more] args name (when (str/starts-with? arg "--") (subs arg 2))]
          (b/require! (and (option-names name) value (not (str/starts-with? value "--"))) (str "invalid option or missing value: " arg))
          (recur more (assoc options (keyword name) value)))))))
(defn main! [args]
  (if (some #{"-h" "--help"} args) (do (println usage) 0)
    (let [parsed (try (arguments args) (catch Exception error error))]
      (if (instance? Throwable parsed)
        (do (binding [*out* *err*] (println (.getMessage ^Throwable parsed)) (println usage)) 2)
        (try
          (let [{:keys [mode config prefix] :as options} parsed binding (inputs/bindings)]
            (if (= mode "check") (println (check! binding config prefix))
              (do (b/require! (and (every? options [:epoch :base :native-tests :archive :archive-sha256])
                                   (or (:objects-json options) (every? options [:object :object-sha256])))
                              "materialize requires epoch/base/native tests/archive/object bindings")
                  (println (str (materialize! binding options)))))) 0
          (catch Throwable error (binding [*out* *err*] (println (str "Core prefix error: " (.getMessage error)))) 1))))))
(defn -main [& args] (System/exit (main! args)))
