(ns purelib.toolchain.rebuild
  "Reconstruct detached Core prefixes from pinned originals and tracked source patches."
  (:refer-clojure :exclude [run!])
  (:require [clojure.java.io :as io] [clojure.string :as str] [clojure.walk :as walk]
            [purelib.artifacts.bytes :as b] [purelib.artifacts.names :as names]
            [purelib.json :as j] [purelib.kernel.inputs :as inputs] [purelib.resources :as resources]
            [purelib.toolchain.combined :as combined]
            [purelib.toolchain.core-bootstrap :as core] [purelib.toolchain.epoch :as epoch]
            [purelib.toolchain.epoch-job :as job] [purelib.toolchain.files :as f]
            [purelib.toolchain.preparation :as sdk] [purelib.toolchain.prefix :as prefix]
            [purelib.verification.lock :as lock])
  (:import [java.nio.file Files Path CopyOption]))

(set! *warn-on-reflection* true)

(defn- record!
  "Publish an immutable content-addressed metadata record, retaining identical existing bytes."
  ([session directory label value] (record! session directory label value nil))
  ([session directory label value workspace]
  (let [path (f/child directory (str label "." (f/record-key value true) ".json"))]
    ;; Intermediate records are immutable facts; validate the batch at dispatch
    ;; and at each public checkpoint, instead of rescanning it for every record.
    (core/write-unchanged! path value #(when workspace (sdk/verify! session) (inputs/verify-signatures! workspace)))
    (core/canonical-bind! (:binding session) path))))
(defn discover!
  "Read the complete original four-phase import closure once, including additional configured imports."
  [session base config]
  (let [installed (when (get config "rebuild_all") (combined/installed-owners session base))
        roots (vec (distinct (concat (get config "project_boundary_roots") (map #(get % "module") (get config "sources"))
                                     (get config "proof_import_roots") (get config "native_driver_imports") installed)))
        prepared (sdk/compiled! session {"modules" roots "search" [(str (f/child base "lib/lean"))] "mode" "audit" "contexts" true})
        contexts (into {} (map (fn [context] (let [context (walk/stringify-keys context)] [(get context "module") context]))) (:contexts prepared))
        graph (into {} (for [[module context] contexts]
                         [module (vec (sort names/string-compare (set (mapcat #(map (fn [row] (get row "name")) (get % "ordered_imports"))
                                                                             (get context "headers")))))]))
        graph (reduce-kv (fn [graph module extra]
                           (b/require! (and (contains? graph module) (every? #(contains? graph %) extra)) "additional Core import is outside the original closure")
                           (update graph module #(vec (sort names/string-compare (set (concat % extra))))))
                         graph (get config "additional_imports" {}))
        _ (core/topological graph (keys graph))
        _ (b/require! (every? #(contains? graph %) roots) "missing configured or installed Core owner")
        originals (into {} (for [module (keys graph)]
                             [module (core/canonical-bind! (:binding session) (f/child base (str "src/lean/" (job/module-path module) ".lean")))]))]
    {:contexts contexts :graph graph :originals originals :installed installed
     :parts (into {} (map (fn [[module context]] [module (get context "parts")])) contexts)}))
(defn- legacy-compatible? [candidate config tools discovered]
  (try
    (let [saved (j/read-file (f/child candidate "BUILD-KEY.json"))
          contexts (into {} (map #(vector (get % "module") %) (get (j/read-file (f/child candidate "CONTEXTS.json")) "rows")))
          recovery (j/read-file (f/child candidate "ORIGINAL.json"))]
      (and (nil? (get saved "recipe"))
           (= (dissoc config "production_review_pending") (get saved "semantic_config")) (= tools (get saved "system_tools"))
           (= (:contexts discovered) contexts)
           (= (:graph discovered) (dissoc (j/read-file (f/child candidate "GRAPH.json")) "PrivateLeanCLI"))
           (= (:parts discovered)
              (reduce #(assoc-in %1 [(get %2 "module") (get %2 "part")] (get %2 "immutable")) {} (get recovery "rows")))
           (= (into {} (map (fn [[module pin]] [module (get pin "sha256")])) (:originals discovered))
              (into {} (map #(vector (get % "module") (get-in % ["immutable" "sha256"]))) (get recovery "original_sources")))))
    (catch Exception _ false)))
(defn- candidates [cache]
  (if-not (Files/isDirectory cache b/no-links) []
    (with-open [entries (Files/newDirectoryStream cache)]
      (vec (sort-by (fn [path] [(if (Files/exists (f/child path "epoch/EPOCH.json") b/no-links) 0 1)
                              (if (Files/exists (f/child path "native/HOST.json") b/no-links) 0 1) (str path)])
                    (filter #(and (Files/isDirectory % b/no-links) (not (Files/isSymbolicLink %))
                                   (Files/exists (f/child % "BUILD-KEY.json") b/no-links)) (iterator-seq (.iterator entries))))))))
(defn- with-idle-epoch! [old action]
  (let [jobs (f/child old "jobs")]
    (if-not (Files/exists old b/no-links) (action)
      (lock/with-lock! (f/child old "WRITER.lock")
        (fn []
          (when (Files/exists jobs b/no-links)
            (b/require! (Files/isDirectory jobs b/no-links) "historical epoch jobs are not a directory")
            (with-open [entries (Files/walk jobs (make-array java.nio.file.FileVisitOption 0))]
              (doseq [^Path directory (iterator-seq (.iterator entries))
                      :when (and (Files/isDirectory directory b/no-links) (re-matches #"[0-9a-f]{64}" (str (.getFileName directory))))
                      :let [state (sdk/read-cache (f/child directory "STATE.json")) record (sdk/read-cache (f/child directory "COMPILE.json"))
                            complete? (and state (= "TERMINAL" (get state "status")) (= 0 (get state "exit_code"))
                                           (= (get state "key") (get record "key")) (= 0 (get record "exit_code"))
                                           (= job/pass (get record "status")) (= [] (get record "live_handles"))
                                           (= (set job/emitted-parts) (set (keys (get record "parts")))))]
                      :when (not complete?)]
                (b/require! (and (map? (get state "key")) (#{"PREPARING" "RUNNING" "STOPPED" "TERMINAL"} (get state "status"))
                                 (or (get state "worker") (#{"STOPPED" "TERMINAL"} (get state "status"))))
                            (str "Unrecorded pending launch requires owned-process review: " directory))
                (job/check-previous! state directory))))
          (action))))))
(defn- with-workspace! [_session base cache recipe config tools discovered native-only? action]
  (b/require! (not (.startsWith ^Path cache ^Path base)) "cache must be outside the installed toolchain")
  (sdk/mkdir! cache)
  (let [key (f/record-key recipe true) selected (f/child cache key)
        legacy (when-not (Files/exists (f/child selected "BUILD-KEY.json") b/no-links)
                 (some #(when (legacy-compatible? % config tools discovered) %) (candidates cache)))
        target (or legacy selected)]
    (lock/with-lock! (f/child target "PREPARE.lock")
      (fn []
        (if legacy
          (b/require! (legacy-compatible? target config tools discovered) "historical Core workspace changed before lock acquisition")
          (let [saved (sdk/read-cache (f/child target "BUILD-KEY.json"))]
            (when saved (b/require! (= recipe (get saved "recipe")) "Core semantic workspace identity differs"))
            (when-not saved (core/write-unchanged! (f/child target "BUILD-KEY.json")
                                                  {"key" key "recipe" recipe "semantic_config" (dissoc config "production_review_pending")
                                                   "system_tools" tools "excluded_acceptance_field" "production_review_pending"}))))
        (let [reuse-only? (and native-only? (some #(Files/exists (f/child target %) b/no-links) ["epoch" "epoch-v2"]))]
          (if reuse-only? (action target key (boolean legacy) true)
            (with-idle-epoch! (f/child target "epoch") #(action target key (boolean legacy) false))))))))
(defn- source-path [cache module]
  (let [path (f/child cache (str "source/" (job/module-path module) ".lean"))]
    (b/require! (.startsWith (f/canonical path) ^Path cache) "Core source workspace escapes its owner") path))
(defn sources!
  "Apply exact tracked patches and retain detached original source copies for the whole graph."
  [session _base cache config config-path discovered]
  (let [binding (:binding session) source-root (sdk/mkdir! (f/child cache "source"))
        patched (into {}
                  (for [row (get config "sources")
                        :let [module (get row "module") original (get-in discovered [:originals module])
                              patch (f/canonical (f/child (.getParent ^Path config-path) (get row "patch")))
                              destination (source-path cache module)
                              _ (b/require! (and (= (get original "sha256") (get row "original_source_sha256"))
                                                (= (f/sha! binding patch) (get row "patch_sha256"))) (str "source or tracked patch differs: " module))
                              _ (b/require! (not (Files/isSymbolicLink destination)) "patched Core sources must be detached regular files")
                              existing (when (Files/exists destination b/no-links) (b/file-sha destination))
                              _ (when (and existing (not (#{(get row "original_source_sha256") (get row "candidate_source_sha256")} existing)))
                                  (Files/move destination (f/path (str destination ".interrupted." (System/nanoTime))) (make-array CopyOption 0)))
                              _ (when-not (Files/exists destination b/no-links) (core/copy-checked! binding (get original "path") destination))
                              _ (when (= (b/file-sha destination) (get row "original_source_sha256"))
                                  (sdk/run! ["patch" "--batch" "--fuzz=0" "--no-backup-if-mismatch" "-p1" "-d" source-root "-i" patch]
                                            cache (assoc (sdk/environment session) "LEAN_NUM_THREADS" "1") (str module ".patch")))
                              pin (core/canonical-bind! binding destination)
                              _ (b/require! (= (get pin "sha256") (get row "candidate_source_sha256")) (str "patched source mismatch: " module))]]
                    [module pin]))
        originals (core/parallel-mapv! (min 16 (max 1 (resources/cpus)))
                    (fn [module]
                      (let [original (get-in discovered [:originals module])
                            selected (if (contains? patched module) original
                                       (core/canonical-bind! binding (core/copy-checked! binding (get original "path") (source-path cache module))))]
                        {"module" module "immutable" selected}))
                    (sort names/string-compare (keys (:graph discovered))))]
    {:patched patched :originals originals}))
(defn- affected [graph roots]
  (loop [selected (set roots)]
    (let [next (into selected (for [[module dependencies] graph :when (some selected dependencies)] module))]
      (if (= selected next) selected (recur next)))))
(defn- retained-sources! [session cache config discovered]
  (let [binding (:binding session) configured (into {} (map #(vector (get % "module") %)) (get config "sources"))
        pins (into {} (for [module (keys (:graph discovered))
                           :let [expected (if-let [row (configured module)] (get row "candidate_source_sha256")
                                            (get-in discovered [:originals module "sha256"]))
                                 pin (core/canonical-bind! binding (source-path cache module))
                                 _ (b/require! (= expected (get pin "sha256"))
                                               (str "native-only inspection cannot repair a prior epoch source: " module))]]
                       [module pin]))]
    {:patched (select-keys pins (keys configured))
     :originals (mapv #(hash-map "module" % "immutable" (if (configured %) (get-in discovered [:originals %]) (pins %)))
                      (sort names/string-compare (keys pins)))}))
(defn- prepare-workspace!
  [session {:keys [base work config config-path discovered reader workspace-key legacy? reuse-only? native-only? tools patches repo frontend]}]
  (let [session (assoc session :reuse-only? reuse-only?)
        metadata (sdk/mkdir! (f/child work "metadata"))
        source (if reuse-only? (retained-sources! session work config discovered) (sources! session base work config config-path discovered))
        contexts (record! session metadata "contexts" {"rows" (mapv (:contexts discovered) (sort names/string-compare (keys (:contexts discovered))))
                                                       "options_dynlibs_plugins" "Empty reconstructed checkpoint choices, not historical setup provenance."})
        graph (record! session metadata "graph" (:graph discovered))
        recovery (record! session metadata "original" {"rows" (vec (for [[module parts] (sort-by key names/string-compare (:parts discovered))
                                                                                       part job/parts] {"module" module "part" part "immutable" (get parts part)}))
                                                     "original_sources" (:originals source)})
        config-pin (core/canonical-bind! (:binding session) config-path)
        control (record! session metadata "control" {"schema" 2 "workspace_key" workspace-key "workspace" (str work) "legacy_workspace" legacy?
                                                      "config" (core/canonical-bind! (:binding session) config-path) "reader" reader
                                                      "repo" (str (f/canonical (or repo (System/getProperty "user.dir"))))
                                                      "inputs" {"contexts" contexts "graph" graph "original" recovery "patches" patches "system_tools" tools}})
        _ (sdk/verify! session)
        native (core/prepare! session base work config config-path (:graph discovered) (:contexts discovered)
                              (:patched source) (:originals source))
        checkpoint {"build_key" control "status" "COLD_BOOTSTRAP_NATIVE_RELINK_COMPLETE_PENDING_REGRESSIONS"
                    "host" (:host native) "config" (core/canonical-bind! (:binding session) config-path) "archive" (:archive native)
                    "historical_setup_options" "Not claimed; reconstructed empty choices."}]
    (sdk/verify! session) (inputs/verify-signatures! (:workspace native))
    {:metadata metadata :native native
     :checkpoint (when native-only? (record! session metadata "native-checkpoint" checkpoint (:workspace native)))
     :request (when-not native-only?
                (record! session metadata "request"
                  (cond-> {"root_private_compilation_authorized" true "source_in_place" true "recovery" recovery "contexts" contexts
                           "full_import_graph" graph "host" (:host native) "candidate_sources" (:patched source)
                           "topological_order" (core/topological (:graph discovered)
                                                                 (or (when frontend (keys (:graph discovered)))
                                                                     (affected (:graph discovered) (keys (:patched source)))))
                           "inputs" (vec (concat [control config-pin] patches (vals tools) (when frontend [frontend])))}
                    frontend (assoc "source_config" config-pin "regenerate_all_core" true "installed_core_owners" (:installed discovered)
                                    "compiler_environment" core/compiler-environment "producer" reader "native_tools" tools))))}))

(defn- native-after-epoch!
  [session base work config config-path discovered bootstrap retained report]
  (let [emissions (get report "compiled_rows")
        parts (into {} (map (juxt #(get % "module") #(get % "parts"))) emissions)
        _ (b/require! (and (= (count parts) (count emissions)) (= (set (keys parts)) (set (keys (:graph discovered))))
                           (every? #(= (set job/emitted-parts) (set (keys %))) (vals parts)))
                      "combined Core epoch did not emit every owner completely")
        ledger (update-vals parts #(select-keys % job/parts))
        native (core/native-stage! (assoc session :resolver (f/child work "epoch-v2/resolver")) (inputs/bindings)
                                   base work config config-path (:graph discovered) {:parts parts :ledger ledger}
                                   (get-in bootstrap [:host "path"]) "final-native")]
    (assoc native :record {"schema" "purelib-combined-native-v1" "phase" "POST_BOOTSTRAP_COMPLETE_CORE"
                           "epoch" retained "host" (:host native) "source" (:cli native) "bootstrap_host" (:host bootstrap)
                           "bootstrap" (:stage bootstrap) "final_native" (:stage native)})))
(defn- retain-historical-jobs!
  "Expose only terminal historical job directories; active and stopped jobs keep their original owner."
  [cache output]
  (let [old (f/child cache "epoch/jobs")]
    (when (Files/isDirectory old b/no-links)
      (with-open [entries (Files/walk old (make-array java.nio.file.FileVisitOption 0))]
        (doseq [^Path receipt (iterator-seq (.iterator entries))
                :when (= "COMPILE.json" (str (.getFileName receipt)))
                :let [directory (.getParent receipt) record (sdk/read-cache receipt) state (sdk/read-cache (f/child directory "STATE.json"))]
                :when (and (= 0 (get record "exit_code")) (= job/pass (get record "status")) (= "TERMINAL" (get state "status"))
                           (= 0 (get state "exit_code")) (= (get state "key") (get record "key")))
                :let [destination (.resolve (f/child output "jobs") (.relativize old directory))]]
          (sdk/mkdir! (.getParent destination))
          (when-not (Files/exists destination b/no-links)
            (Files/createSymbolicLink destination directory (make-array java.nio.file.attribute.FileAttribute 0))))))))
(defn- existing-prefix! [session config-path target]
  (let [binding (:binding session) receipt (f/child target "CORE-PREFIX.json") saved (f/read! binding receipt)
        config (f/read! binding config-path)]
    (b/require! (and (every? #(vector? (get saved %)) ["selected_source_inputs" "selected_sources" "native_inputs" "required_roots_missing" "rows"])
                     (seq (get saved "rows")) (empty? (get saved "required_roots_missing")))
                "incomplete existing prefix record")
    (b/require! (and (= (f/sha! binding config-path) (get-in saved ["config" "sha256"]))
                     (vector? (get saved "rows")) (contains? saved "epoch_key")) "existing prefix is another configuration")
    (let [modules (set (map #(get % "module") (get saved "rows")))]
      (b/require! (every? modules (concat (get config "project_boundary_roots") (map #(get % "module") (get config "sources"))))
                  "existing prefix does not retain its configured Core providers"))
    (doseq [row (get saved "rows")]
      (b/require! (and (every? (set (keys (get row "parts"))) job/parts) (every? (set job/emitted-parts) (keys (get row "parts"))))
                  "incomplete existing prefix provider"))
    (doseq [pin (concat [(get saved "epoch")] (get saved "selected_source_inputs") (get saved "selected_sources") (get saved "native_inputs")
                       (mapcat #(vals (get % "parts")) (get saved "rows")))] (f/verify! binding pin))
    (sdk/verify! session)
    ;; This returns the retained private receipt, without changing its review status.
    receipt))
(defn run!
  "Prepare a complete private Core prefix, preserving compatible native and compiler checkpoints."
  [{:keys [base config prefix cache repo jobs stop-after-native environment]
    :or {environment (into {} (System/getenv))}}]
  (let [jobs (or jobs (epoch/default-jobs))
        session (sdk/session environment) binding (:binding session)
        base (f/canonical base) config-path (f/canonical config) target (f/canonical prefix) cache (f/canonical cache)
        config (prefix/read-config! binding config-path)
        frontend (when (contains? config "combined_frontend") (combined/frontend-config! binding config config-path))
        _ (b/require! (and (= 1 (get config "schema")) (pos-int? jobs)
                           (vector? (get config "sources")) (seq (get config "sources"))
                           (= (count (get config "sources")) (count (set (map #(get % "module") (get config "sources"))))))
                      "unsupported Core configuration or worker count")
        _ (b/require! (and (not (.startsWith target base)) (not (.startsWith cache base))) "Core outputs must be outside the installed toolchain")
        _ (b/require! (= (f/sha! binding (f/child base "bin/lean")) (get config "upstream_compiler_sha256")) "wrong original compiler")
        native-tools (into {} (for [[relative expected] (get config "upstream_native_tools")
                                   :let [pin (core/canonical-bind! binding (f/child base relative))
                                         _ (b/require! (= expected (get pin "sha256")) (str "wrong pinned native input: " relative))]] [relative pin]))]
    (if (and (not stop-after-native) (Files/exists target b/no-links))
      (if frontend
        (do (prefix/check! binding config-path target) (f/child target "CORE-PREFIX.json"))
        (existing-prefix! session config-path target))
      (let [tools (into {} (for [name ["ar" "nm" "patch"]] [name (core/canonical-bind! binding (sdk/executable! session name))]))
            discovered (discover! session base config)
            patches (mapv #(core/canonical-bind! binding (f/child (.getParent config-path) (get % "patch"))) (get config "sources"))
            _ (doseq [[row pin] (map vector (get config "sources") patches)] (b/require! (= (get row "patch_sha256") (get pin "sha256")) "tracked Core patch changed"))
            reader (sdk/reader! session 'purelib.toolchain.rebuild)
            recipe (cond-> {"schema" "purelib-core-workspace-v2" "base" (str base) "config" (dissoc config "production_review_pending")
                            "system_tools" tools "native_tools" native-tools "patches" patches "original_sources" (:originals discovered)
                            "original_compiled_parts" (:parts discovered)}
                     frontend (assoc "frontend" frontend "compiler_environment" core/compiler-environment))]
        (with-workspace! session base cache recipe config tools discovered stop-after-native
          (fn [work workspace-key legacy? reuse-only?]
            (let [prepare #(prepare-workspace! session
                              {:base base :work work :config config :config-path config-path :discovered discovered :reader reader
                               :workspace-key workspace-key :legacy? legacy? :reuse-only? reuse-only? :native-only? stop-after-native
                               :tools tools :patches patches :repo repo :frontend frontend})
                  {:keys [metadata native request checkpoint]} (if reuse-only? (prepare)
                                                                (with-idle-epoch! (f/child work "epoch-v2") prepare))]
              (if stop-after-native
                (f/path (get checkpoint "path"))
                (let [_ (sdk/verify! session) output (sdk/mkdir! (f/child work "epoch-v2"))
                      _ (retain-historical-jobs! work output)
                      report (with-open [log (io/writer (str (f/child work "epoch-v2.log")))]
                               (clojure.core/binding [*out* log] (epoch/run! (get request "path") output jobs {:environment (sdk/environment session) :session session})))
                      retained (record! session metadata "epoch" (dissoc report "seconds") (:workspace native))
                      final-native (if frontend (native-after-epoch! session base work config config-path discovered native retained report) native)
                      native-record (record! session metadata "native" (or (:record final-native) {"host" (:host native) "source" (:cli native)})
                                             (:workspace final-native))]
                  (sdk/verify! session) (inputs/verify-signatures! (:workspace native))
                  (if (Files/exists target b/no-links) (existing-prefix! session config-path target)
                    (with-open [log (io/writer (str (f/child work "materialize.log")))]
                      (clojure.core/binding [*out* log *err* log]
                        (prefix/materialize! binding {:config config-path :prefix target :base base :epoch (get retained "path")
                                                       :native-tests (get native-record "path") :archive (get-in final-native [:archive "archive" "path"])
                                                       :archive-sha256 (get-in final-native [:archive "archive" "sha256"])
                                                       :objects-json (:archive-receipt final-native)})))))))))))))

(def usage "Usage: rebuild_prefix --base BASE --config CONFIG --prefix PREFIX --cache CACHE [--repo REPO --jobs N --stop-after-native]")
(defn arguments [args]
  (loop [pending (seq (mapcat #(if (str/starts-with? % "--") (str/split % #"=" 2) [%]) args)) result {}]
    (if-not pending
      (do (b/require! (every? result [:base :config :prefix :cache]) usage)
          (update result :jobs #(or % (epoch/default-jobs))))
      (let [[name value & more] pending]
        (if (= name "--stop-after-native") (recur (next pending) (assoc result :stop-after-native true))
          (do (b/require! (and (#{"--base" "--config" "--prefix" "--cache" "--repo" "--jobs"} name)
                               value (not (str/starts-with? value "--"))) usage)
              (recur (seq more) (assoc result (keyword (subs name 2)) (if (= name "--jobs") (Long/parseLong value) value)))))))))
(defn main! [args]
  (if (some #{"--help" "-h"} args) (do (println usage) 0)
    (let [options (try (arguments args) (catch Exception error error))]
      (if (instance? Throwable options)
        (do (binding [*out* *err*] (println (.getMessage ^Throwable options))) 2)
        (try (println (str (run! options))) 0
          (catch Throwable error (binding [*out* *err*] (println (str "Core rebuild error: " (.getMessage error)))) 1))))))
(defn -main [& args] (System/exit (main! args)))
