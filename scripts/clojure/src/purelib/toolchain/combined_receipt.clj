(ns purelib.toolchain.combined-receipt
  "Checked reads of complete Core emissions and the compiler linked from them."
  (:require [clojure.string :as str] [clojure.walk :as walk]
            [purelib.artifacts.bytes :as b] [purelib.artifacts.names :as names]
            [purelib.kernel.inputs :as inputs]
            [purelib.source.catalog :as catalog] [purelib.toolchain.core-bootstrap :as core]
            [purelib.toolchain.epoch-job :as job] [purelib.toolchain.files :as f]
            [purelib.toolchain.preparation :as sdk])
  (:import [java.nio.file Path]))

(set! *warn-on-reflection* true)

(defn- read-pin! [binding pin]
  (let [path (get pin "path")
        _ (b/require! (string? path) "missing combined SDK record path")
        value (f/read! binding path)]
    (f/verify! binding pin)
    value))

(defn- index! [rows field description]
  (b/require! (vector? rows) (str "missing " description))
  (let [indexed (into {} (map (juxt #(get % field) identity)) rows)]
    (b/require! (and (not (contains? indexed nil)) (= (count indexed) (count rows)))
                (str "duplicate or incomplete " description))
    indexed))

(defn- observe-pin-path [^Path p]
  (let [before (inputs/signature p)
        target (when before (b/path (first before)))
        target-before (when target (inputs/signature target))
        sha (when target-before (b/file-sha target))
        target-after (when target (inputs/signature target))
        after (inputs/signature p)]
    (when (and target target-before sha (= target-before target-after) (= before after))
      {:target-key (str target) :target-sig target-before
       :path-key (str p) :path-sig before
       :sha sha :bytes (nth (second target-after) 2)})))

(defn- receipt-workers []
  (max 1 (min 32 (.availableProcessors (Runtime/getRuntime)))))

(defn- prehash-paths! [binding paths]
  (let [known (:rows @binding)
        candidates (into [] (comp (map #(b/path (f/path %)))
                                  (remove #(contains? known (str %)))
                                  (distinct))
                         paths)
        workers (receipt-workers)]
    (when (and (> (count candidates) 1) (> workers 1))
      ;; Bounded scoped pool shuts down before native subreaper stages check thread isolation.
      (let [observed (into [] (keep identity) (core/parallel-mapv! workers observe-pin-path candidates))
            entries (into [] (mapcat (fn [{:keys [target-key target-sig path-key path-sig sha bytes]}]
                                       (let [row {:path target-key :sha256 sha :bytes bytes :roles ["sdk-input"]}]
                                         (if (= target-key path-key)
                                           [[row target-sig]]
                                           [[row target-sig] [(assoc row :path path-key) path-sig]]))))
                          observed)]
        (inputs/retain-many! binding entries)))))

(defn- verify-pins-serial! [binding value]
  (let [pin? #(and (map? %) (contains? % "path") (contains? % "sha256"))]
    (doseq [pin (filter pin? (tree-seq coll? seq value))]
      (f/verify! binding pin))))

(defn verify-pins! [binding value]
  (let [pin? #(and (map? %) (contains? % "path") (contains? % "sha256"))
        pins (into [] (filter pin?) (tree-seq coll? seq value))]
    (prehash-paths! binding (map #(get % "path") pins))
    (run! #(f/verify! binding %) pins)))

(def ^:private original-programs
  ["scripts/__init__.py" "scripts/paths.py" "scripts/toolchain/__init__.py"
   "scripts/toolchain/rebuild_prefix.py" "scripts/toolchain/epoch_worker.py"
   "scripts/toolchain/prepare_prefix.py" "scripts/toolchain/observer_supervisor.py"])

(defn- original-producers! [session _request-pin request]
  (let [binding (:binding session) sources (get request "producer_sources")
        inputs (set (get request "inputs"))
        matches (filterv #(str/ends-with? (get % "path") "/scripts/toolchain/rebuild_prefix.py") sources)
        _ (b/require! (= 1 (count matches)) "combined original producer tree is ambiguous")
        root (nth (iterate #(.getParent ^Path %) (f/path (get (first matches) "path"))) 3)
        files (sort-by str names/string-compare
                       (concat (map #(f/child root %) original-programs)
                               (sdk/tree! session (f/child root "scripts/lean_module_data") true ".py")))
        pairs (mapv (fn [path]
                      (b/require! (= (f/canonical path) path) "historical Core producer escapes its root")
                      (f/bind! binding path)) files)]
    (b/require! (and (= sources pairs) (every? inputs sources))
                "historical Core producer scope or bytes differ")
    (doseq [input (remove (set sources) (get request "inputs"))] (f/verify! binding input))))

(defn- require-wait! [supervisor owner owner-deadline]
  (b/require! (and (= true (get supervisor "complete")) (= 0 (get supervisor "raw_exit_code"))
                   (= false (get supervisor "timed_out")) (= false (get supervisor "interrupted"))
                   (= false (get supervisor "residual_descendants")) (= [] (get supervisor "errors"))
                   (= true (get owner "complete")) (= 0 (get owner "raw_exit_code"))
                   (= false (get owner owner-deadline)) (= false (get owner "residual_descendants")))
              "combined native stage has no complete owning wait"))

(defn- native-stage! [binding pin legacy?]
  (let [record (read-pin! binding pin)]
    (verify-pins-serial! binding record)
    (if legacy?
      (do (require-wait! (read-pin! binding (get record "supervisor"))
                         (read-pin! binding (get record "owner")) "deadline_exceeded")
          record)
      (let [process (read-pin! binding (get record "process"))]
        (b/require! (and (= 0 (get process "exit_code") (get process "raw_exit_code")) (true? (get process "children_reaped"))
                         (= [] (get process "errors")) (= false (get process "interrupted")) (= false (get process "timed_out")))
                    "combined native process did not complete cleanly")
        (assoc record "command" (get process "command"))))))

(defn- imports! [module dependencies ledger dep-arts imports]
  (b/require! (vector? imports) (str "combined emission import ledger differs: " module))
  (let [n-parts (count job/parts)
        expected-count (* (count dependencies) n-parts)
        seen (java.util.HashSet. (int (max 16 expected-count)))]
    (b/require! (= (count imports) expected-count)
                (str "combined emission import ledger differs: " module))
    (doseq [row imports]
      (let [dep (get row "module")
            part (get row "part")
            expected-pin (get-in ledger [dep part])]
        (b/require! (and (contains? dependencies dep)
                         (some? expected-pin)
                         (= (get expected-pin "path") (get row "path"))
                         (= (get expected-pin "sha256") (get row "sha256"))
                         (.add seen (clojure.lang.MapEntry/create dep part)))
                    (str "combined emission import ledger differs: " module))))
    (persistent!
      (reduce (fn [acc dep] (assoc! acc dep (get dep-arts dep)))
              (transient {}) dependencies))))

(defn- emission! [binding module row context source host ledger dep-arts dependencies request legacy?]
  (let [receipt (read-pin! binding (get row "receipt")) key (get receipt "key")
        parts (get row "parts") setup-pin (get row "setup")
        setup (read-pin! binding setup-pin) source-pin (get row "source")
        expected-setup {"name" module "package" (get context "package") "isModule" (get context "isModule")
                        "imports" nil "importArts" (imports! module dependencies ledger dep-arts (get key "all_import_parts"))
                        "options" {} "dynlibs" [] "plugins" []}
        directory (.getParent (f/path (get-in row ["receipt" "path"])))
        stem (str (f/child directory (str "parts/" (job/module-path module))))
        expected-command [(get host "path") "-R" (str (f/child directory "source"))
                          "--setup" (str (f/child directory "setup.json")) "-DwarningAsError=true"
                          (get source-pin "path") "-o" (str stem ".olean") "-i" (str stem ".ilean") "-c" (str stem ".c")]]
    (b/require! (and (= job/pass (get receipt "status")) (= 0 (get receipt "exit_code") (get receipt "raw_exit_code"))
                     (= [] (get receipt "live_handles")) (= false (get receipt "timed_out"))
                     (= (get request "compiler_environment") (get key "compiler_environment"))
                     (or legacy? (false? (get receipt "interrupted")))
                     (= (select-keys row ["source" "setup" "parts"]) (select-keys receipt ["source" "setup" "parts"]))
                     (= module (get key "module")) (= source (get key "source"))
                     (= (get source "sha256") (get source-pin "sha256"))
                     (= host (get key "host")) (= context (get key "context"))
                     (= setup expected-setup (get key "setup"))
                     (= expected-command (get receipt "command"))
                     (= (str (f/child directory "setup.json")) (get setup-pin "path"))
                     (= (set job/emitted-parts) (set (keys parts)))
                     (every? (fn [[extension pin]] (= (str stem extension) (get pin "path"))) parts))
                (str "combined compiler emission differs: " module))
    (when legacy?
      (let [supervisor (read-pin! binding (get receipt "time"))
            wait (read-pin! binding (get receipt "supervisor_wait"))
            state (f/read! binding (f/child directory "STATE.json"))]
        (b/require! (and (every? (set (get request "inputs")) (map key ["producer" "supervisor"]))
                         (= key (get state "key")) (= "TERMINAL" (get state "status"))
                         (= 0 (get state "exit_code") (get state "raw_exit_code") (get wait "raw_exit_code"))
                         (= false (get state "timed_out")) (= false (get supervisor "timed_out"))
                         (= true (get supervisor "complete")) (= 0 (get supervisor "raw_exit_code"))
                         (= false (get supervisor "interrupted")) (= false (get supervisor "residual_descendants"))
                         (= [] (get supervisor "errors")))
                    (str "combined module has no complete owning wait: " module))))
    (verify-pins-serial! binding [source-pin (get receipt "log") parts])))

(defn- current-contexts! [session base modules]
  (let [prepared (sdk/compiled! session {"modules" (vec modules) "search" [(str (f/child base "lib/lean"))]
                                          "mode" "audit" "contexts" true})]
    (index! (mapv walk/stringify-keys (:contexts prepared)) "module" "installed Core contexts")))

(defn epoch!
  "Validate complete compiler receipts and the independently observed installed import graph."
  [session config config-path base expected-owners epoch-pin legacy?]
  (let [binding (:binding session) epoch (read-pin! binding epoch-pin)
        request-pin (get epoch "request") request (read-pin! binding request-pin)
        source-config (get request "source_config") semantic #(dissoc % "production_review_pending")
        _ (b/require! (and (= true (get request "root_private_compilation_authorized"))
                           (= true (get request "regenerate_all_core"))
                           (= core/compiler-environment (get request "compiler_environment"))
                           (some #{source-config} (get request "inputs"))
                           (= (semantic config) (semantic (read-pin! binding source-config)))
                           (= "PASS_COMPLETE_COHERENT_PRIVATE_CORE_EMISSIONS_PENDING_FINAL_ROOT_ACCEPTANCE" (get epoch "status"))
                           (= [] (get epoch "live_handles"))) "combined epoch lacks a complete reviewed generation")
        _ (if legacy? (original-producers! session request-pin request)
              (verify-pins! binding (get request "inputs")))
        _ (verify-pins! binding (select-keys request ["host" "native_tools"]))
        graph (read-pin! binding (get request "full_import_graph"))
        recorded (index! (get (read-pin! binding (get request "contexts")) "rows") "module" "epoch contexts")
        originals (index! (get (read-pin! binding (get request "recovery")) "original_sources") "module" "epoch sources")
        candidates (get request "candidate_sources")
        configured (index! (get config "sources") "module" "configured sources")
        compiled (index! (get epoch "compiled_rows") "module" "combined compiler emissions")
        order (get request "topological_order")
        modules (set (keys graph))
        _ (b/require! (and (seq expected-owners) (= (set expected-owners) (set (get request "installed_core_owners")))
                           (= (count expected-owners) (count (get request "installed_core_owners")))
                           (every? modules expected-owners)
                           (= modules (set (keys compiled)) (set (keys recorded)) (set (keys originals)) (set order))
                           (= (count modules) (count order))
                           (= (set (keys candidates)) (set (keys configured))))
                      "combined epoch owner coverage differs")
        ledger (into {} (map (fn [[module row]] [module (select-keys (get row "parts") job/parts)])) compiled)
        expected-ledger (set (for [[module parts] ledger [part pin] parts] [module part pin]))
        epoch-ledger (get epoch "rows")
        _ (b/require! (and (= (count epoch-ledger) (count expected-ledger))
                           (= expected-ledger (set (map (juxt #(get % "module") #(get % "part") #(get % "immutable")) epoch-ledger))))
                      "combined epoch part ledger differs")
        observed (current-contexts! session base order)
        positions (zipmap order (range))]
    (b/require! (= observed recorded) "combined epoch original compiled contexts differ")
    (prehash-paths! binding (map #(f/child base (key %)) (get config "upstream_native_tools")))
    (doseq [[relative sha] (get config "upstream_native_tools")]
      (b/require! (= sha (f/sha! binding (f/child base relative))) (str "combined upstream native input differs: " relative)))
    (let [closures (reduce (fn [acc module]
                             (let [deps (get graph module)]
                               (assoc acc module (into (set deps) (mapcat acc) deps))))
                           {} order)
          dep-arts (into {} (map (fn [[dep parts]]
                                   [dep (job/import-artifacts #(get-in parts [% "path"]))]))
                         ledger)
          workers (receipt-workers)
          order-vec (vec order)
          n (count order-vec)
          k (int (min workers n))
          chunks (mapv (fn [w] (mapv #(nth order-vec %) (range w n k))) (range k))
          chunk-bindings
          (core/parallel-mapv! workers
            (fn [chunk]
              (let [local-binding (inputs/bindings)]
                (doseq [module chunk]
                  (let [context (observed module) row (compiled module) candidate (configured module)
                        source (or (candidates module) (get-in originals [module "immutable"]))
                        original (f/child base (str "src/lean/" (job/module-path module) ".lean"))
                        original-sha (f/sha! local-binding original)
                        dependencies (into (set (get-in config ["additional_imports" module]))
                                           (comp (mapcat #(get % "ordered_imports")) (map #(get % "name")))
                                           (get context "headers"))]
                    (b/require! (and (= dependencies (set (get graph module)))
                                     (every? #(< (positions %) (positions module)) dependencies)
                                     (or (not legacy?) (= request-pin (get row "producer_request")))
                                     (if candidate
                                       (and (= original-sha (get candidate "original_source_sha256"))
                                            (= (get source "sha256") (get candidate "candidate_source_sha256"))
                                            (= (get candidate "patch_sha256")
                                               (f/sha! local-binding (f/child (.getParent (f/path config-path)) (get candidate "patch")))))
                                       (= original-sha (get source "sha256"))))
                                (str "combined original source or import graph differs: " module))
                    (emission! local-binding module row context source (get request "host") ledger dep-arts (get closures module) request legacy?)))
                local-binding))
            chunks)]
      (inputs/retain-many! binding
        (into [] (mapcat (fn [lb]
                           (let [{:keys [signatures]} @lb]
                             (map (fn [row] [row (get signatures (:path row))]) (inputs/rows lb)))))
              chunk-bindings)))
    {:compiled compiled :graph graph :request request}))

(defn- parts-for [ledger dependencies]
  (vec (for [module (sort names/string-compare dependencies) part job/parts]
         (get-in ledger [module part]))))

(defn- native-emission!
  [binding receipt module compiler source graph ledger context tools compiler-environment legacy?]
  (let [record (native-stage! binding receipt legacy?) key (get record "key")
        parts (get record "parts") dependencies (core/closure graph (get graph module))
        complete (parts-for ledger dependencies)
        stem (str/replace (get-in parts [".olean" "path"] "") #"\.olean$" "")
        setup-path (str stem ".setup.json")
        setup {"name" module "package" (get context "package") "isModule" (get context "isModule")
               "imports" nil "options" {} "dynlibs" [] "plugins" []
               "importArts" (into {} (map (fn [dep] [dep (job/import-artifacts #(get-in ledger [dep % "path"]))])) dependencies)}
        source-root (nth (iterate #(.getParent ^Path %) (f/path (get source "path"))) (count (str/split module #"\.")))
        command [(get compiler "path") "-R" (str source-root) "--setup" setup-path "-DwarningAsError=true" (get source "path")
                 "-o" (get-in parts [".olean" "path"]) "-i" (get-in parts [".ilean" "path"]) "-c" (get-in parts [".c" "path"])]
        recipe {"command" command "source" source "setup" setup "complete_import_parts" complete "tools" tools "compiler" compiler}]
    (b/require! (and (= (set job/emitted-parts) (set (keys parts)))
                     (every? (fn [[part pin]] (= (str stem part) (get pin "path"))) parts)
                     (= complete (get record "complete_import_parts"))
                     (= setup (f/read! binding setup-path))
                     (if legacy? (= recipe key)
                       (let [expected (assoc recipe "compiler_environment" compiler-environment)]
                         (and (= command (get record "command"))
                              (= expected (get record "recipe")) (= (f/record-key expected) key)))))
                (str "combined native compiler emission differs: " module))
    parts))

(defn- archive-stage! [binding config base stage emitted compiler graph ledger compiler-environment legacy?]
  (let [replacements (get config "native_replacements")
        objects (get stage "objects") leanc (f/bind! binding (f/child base "bin/leanc"))
        _ (b/require! (= (mapv #(get % "module") replacements) (mapv #(get % "module") objects))
                      "combined native replacement coverage differs")
        object-pins
        (core/parallel-mapv! (receipt-workers)
          (fn [{:strs [module source_C object receipt]}]
            (let [record (native-stage! binding receipt legacy?) key (get record "key")
                  flags ["-DLEAN_EXPORTING" "-O3"]
                  command (into [(get leanc "path")] (concat flags ["-c" (get source_C "path") "-o" (get object "path")]))]
              (b/require! (and (= source_C (get-in emitted [module ".c"]) (get key "c"))
                               (= leanc (get key "leanc")) (= flags (get key "flags"))
                               (= object (get record (if legacy? "output" "object")))
                               (= command (get record "command")))
                          (str "combined native object does not bind the selected emission: " module))
              object))
          objects)
        archive (read-pin! binding (get stage "archive_receipt"))
        _ (verify-pins! binding archive)
        names (conj (set (map #(get % "archive" "libLean.a") replacements)) "libLean.a")
        _ (prehash-paths! binding (map #(f/child base (str "lib/lean/" %))
                                       (concat names ["libInit.a" "libStd.a" "libleancpp.a" "libleanrt.a"])))
        original (into {} (map #(vector % (f/bind! binding (f/child base (str "lib/lean/" %))))) names)
        assignments (mapv #(hash-map "object" %2 "archive" (get %1 "archive" "libLean.a")) replacements object-pins)
        archives (index! (get archive "archives") "name" "combined native archives")
        archive-pin (get-in archives ["libLean.a" "binding"])
        _ (b/require! (and (= names (set (keys archives))) (= true (get archive "objects_in_archives"))
                           (= archive-pin (get archive "archive"))
                           (= object-pins (get archive "objects") (get-in archive ["recipe" "objects"]))
                           (= assignments (get archive "object_archives") (get-in archive ["recipe" "object_archives"]))
                           (= original (get-in archive ["recipe" "original_archives"]))
                           (= replacements (get-in archive ["recipe" "replacements"])))
                      "combined native archive provenance differs")
        host (native-stage! binding (get stage "host_receipt") legacy?) key (get host "key")
        selected (get stage "host") entry (get key "entry")
        libraries (mapv #(or (get-in archives [% "binding"]) (f/bind! binding (f/child base (str "lib/lean/" %))))
                        ["libInit.a" "libStd.a" "libleancpp.a" "libleanrt.a"])
        command (into [(get leanc "path") "-O3" "-Wl,--export-dynamic" "-o" (get selected "path") (get entry "path")
                       "-Wl,--whole-archive" (get archive-pin "path")]
                      (concat (map #(get % "path") libraries) ["-Wl,--no-whole-archive"]))
        cli-receipt (get stage "cli_compile_receipt")
        cli (read-pin! binding cli-receipt)
        cli-source (get-in cli [(if legacy? "key" "recipe") "source"])
        cli-parts (native-emission! binding cli-receipt "PrivateLeanCLI" compiler cli-source
                                    (assoc graph "PrivateLeanCLI" (get config "native_driver_imports"))
                                    ledger {"package" nil "isModule" true} (get config "upstream_native_tools") compiler-environment legacy?)
        c (catalog/read! {:binding binding} (get-in cli-parts [".c" "path"]))
        old "res = runtime_initialize_PrivateLeanCLI(1 /* builtin */);"]
    (b/require! (and (= selected (get host (if legacy? "output" "host")))
                     (= command (get key "link") (get host "command"))
                     (= leanc (get key "leanc")) (= archive-pin (get key "archive"))
                     (= libraries (get key "libraries")) (= object-pins (get key "objects"))
                     (= (get config "native_driver_source_sha256") (get cli-source "sha256") (get-in stage ["source" "sha256"]))
                     (= 1 (count (re-seq (re-pattern (java.util.regex.Pattern/quote old)) c)))
                     (= (str/replace c old "res = initialize_PrivateLeanCLI(1 /* builtin */);")
                        (catalog/read! {:binding binding} (get entry "path"))))
                "combined native compiler did not link the selected archive and final CLI")
    (into {} (map (fn [[name row]] [name (get row "binding")])) archives)))

(defn native!
  "Verify that bootstrap inputs and final native links match their respective complete emissions."
  [binding config base manifest {:keys [compiled graph request]} native legacy?]
  (let [bootstrap (get native "bootstrap") final (merge (select-keys native ["host" "source"]) (get native "final_native"))
        original-compiler (f/bind! binding (f/child base "bin/lean"))
        order (into (vec (get config "native_bootstrap_modules"))
                    (core/topological graph (mapv #(get % "module") (get config "native_replacements"))))
        sources (core/bootstrap-sources! binding base config (get request "candidate_sources")
                                         (get (read-pin! binding (get request "recovery")) "original_sources"))
        contexts (index! (get (read-pin! binding (get request "contexts")) "rows") "module" "bootstrap contexts")
        _ (b/require! (and (= "POST_BOOTSTRAP_COMPLETE_CORE" (get native "phase"))
                           (= (get manifest "epoch") (get native "epoch"))
                           (= (get request "host") (get native "bootstrap_host") (get bootstrap "host"))
                           (= (count order) (count (set order)))
                           (= (set order) (set (map #(get % "module") (get bootstrap "emissions"))))
                           (= (count order) (count (get bootstrap "emissions")))) "combined bootstrap or final native provenance differs")
        initial-ledger (into {} (map (fn [[module row]] [module (get row "parts")])) contexts)
        ;; Replay the recorded dependency order, which may differ between valid
        ;; topological orderings of independent native owners.
        environment (get request "compiler_environment")
        emissions (get bootstrap "emissions")
        _ (verify-pins! binding [bootstrap final])
        emitted-list (core/parallel-mapv! (receipt-workers)
                       (fn [{:strs [module receipt]}]
                         (let [lb (inputs/bindings)
                               record (native-stage! lb receipt legacy?)
                               {:keys [signatures]} @lb]
                           {:module module :receipt receipt :record record :parts (get record "parts")
                            :entries (mapv (fn [row] [row (get signatures (:path row))]) (inputs/rows lb))}))
                       emissions)
        _ (inputs/retain-many! binding (into [] (mapcat :entries) emitted-list))
        ledgers (reduce (fn [[acc cur] {:keys [module parts]}]
                          [(assoc acc module cur) (assoc cur module parts)])
                        [{} initial-ledger] emitted-list)
        ledger-before (first ledgers)
        emitted (into {} (map (juxt :module :parts)) emitted-list)
        _ (core/parallel-mapv! (receipt-workers)
            (fn [{:keys [module receipt]}]
              (native-emission! binding receipt module original-compiler (sources module) graph
                                (get ledger-before module) (contexts module)
                                (get config "upstream_native_tools") environment legacy?))
            emitted-list)
        final-parts (into {} (map (fn [[module row]] [module (get row "parts")])) compiled)
        [_ res-final]
        (core/parallel-mapv! 2
          (fn [[s e c l]]
            (archive-stage! binding config base s e c graph l environment legacy?))
          [[bootstrap emitted original-compiler (merge initial-ledger emitted)]
           [final final-parts (get request "host") final-parts]])]
    res-final))

(defn paths!
  "Bind selected sources, complete module artifacts, native archives and compiler at their actual lookup paths."
  [binding config prefix record compiled archives native]
  (let [retained (index! (get record "rows") "module" "materialized Core owners")
        selected (get record "selected_sources")
        native-inputs (get record "native_inputs")
        native-pins (index! native-inputs "path" "materialized native inputs")
        expected-sources (into {} (map (fn [{:strs [module candidate_source_sha256]}]
                                         [(str (f/child prefix (str "src/lean/" (job/module-path module) ".lean"))) candidate_source_sha256]))
                               (get config "sources"))]
    (b/require! (and (= (set (keys retained)) (set (keys compiled)))
                     (= expected-sources (into {} (map (juxt #(get % "path") #(get % "sha256"))) selected))
                     (= (count selected) (count expected-sources))
                     (= (get-in native ["host" "sha256"]) (get-in native-pins [(str (f/child prefix "bin/lean")) "sha256"]))
                     (every? (fn [[name pin]] (= (get pin "sha256") (get-in native-pins [(str (f/child prefix (str "lib/lean/" name))) "sha256"]))) archives)
                     (every? #(.startsWith (f/path %) (f/path prefix)) (keys native-pins)))
                "combined materialized source, compiler or archive paths differ")
    (prehash-paths! binding (map (fn [[module _]] (f/child prefix (str "src/lean/" (job/module-path module) ".lean"))) compiled))
    (doseq [[module row] compiled
            :let [relative (job/module-path module)
                  source (f/child prefix (str "src/lean/" relative ".lean"))
                  actual (get-in retained [module "parts"])]]
      (b/require! (and (= (get-in row ["source" "sha256"]) (f/sha! binding source))
                       (= (set job/emitted-parts) (set (keys actual)))
                       (every? (fn [[part pin]]
                                 (= pin {"path" (str (f/child prefix (str "lib/lean/" relative part)))
                                         "sha256" (get-in row ["parts" part "sha256"])})) actual))
                  (str "combined materialized Core emission differs: " module)))
    (verify-pins! binding [selected native-inputs (mapv #(get % "parts") (vals retained))])))
