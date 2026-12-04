(ns purelib.toolchain.core-bootstrap
  "Checked bootstrap emissions, native replacement archives and a detached Core compiler."
  (:require [clojure.string :as str] [purelib.artifacts.bytes :as b]
            [purelib.artifacts.names :as names] [purelib.json :as j] [purelib.kernel.inputs :as inputs]
            [purelib.resources :as resources]
            [purelib.toolchain.epoch-job :as job] [purelib.toolchain.files :as f]
            [purelib.toolchain.preparation :as sdk]
            [purelib.verification.pool :as pool] [purelib.verification.stage :as stage])
  (:import [java.nio.file Files Path CopyOption OpenOption]
           [java.util.concurrent Callable ExecutionException Executors TimeUnit]))

(set! *warn-on-reflection* true)

(defn parallel-mapv!
  "Execute independent work items across up to `workers` threads, preserving input order and exact causes."
  [workers f items]
  (let [items (vec items)
        n (count items)
        threads (long (min n (max 1 workers)))]
    (if (<= threads 1)
      (mapv f items)
      (let [executor (Executors/newFixedThreadPool threads)]
        (try
          (let [tasks (mapv (fn [item] (let [^Callable task (bound-fn [] (f item))] (.submit executor task))) items)]
            (mapv (fn [^java.util.concurrent.Future task]
                    (try (.get task)
                         (catch ExecutionException error (throw (.getCause error)))))
                  tasks))
          (finally
            (.shutdownNow executor)
            (.awaitTermination executor 15 TimeUnit/SECONDS)))))))

(defn closure
  "Collect complete dependencies, refusing a missing graph owner."
  [graph roots]
  (loop [pending (vec roots) found #{}]
    (if (empty? pending) found
      (let [name (peek pending) pending (pop pending)]
        (if (found name) (recur pending found)
          (do (b/require! (contains? graph name) (str "missing Core import graph owner: " name))
              (recur (into pending (get graph name)) (conj found name))))))))

(defn topological
  "Order a selected module inventory while preserving its complete import graph."
  [graph selected]
  (b/require! (every? #(contains? graph %) selected) "selected Core graph owner is missing")
  (let [selected (set selected)
        ;; Two replacement owners can depend on each other through modules
        ;; retained from the original installation during bootstrap.
        dependencies (if (= selected (set (keys graph))) graph
                       (into {} (map #(vector % (closure graph (get graph %)))) selected))]
    (loop [pending selected order []]
      (if (empty? pending) order
        (let [ready (vec (sort names/string-compare (remove #(some pending (get dependencies %)) pending)))]
          (b/require! (seq ready) "Core import cycle")
          (recur (apply disj pending ready) (into order ready)))))))
(defn canonical-bind! [binding filename] (f/bind! binding (f/canonical filename)))
(defn write-unchanged!
  "Publish a compatible compact record only when its exact bytes differ."
  ([filename value] (write-unchanged! filename value (fn [])))
  ([filename value validate!]
  (let [path (b/path filename) text (str (f/record-text value true) "\n")]
    (if (and (Files/exists path b/no-links) (= text (b/read-text path))) (validate!)
      (do (sdk/mkdir! (.getParent path))
          (j/atomic-write! path #(.write ^java.io.Writer % ^String text) validate!)))
    path)))
(defn copy-checked!
  "Retain an existing identical file, or copy a checked original into a fresh file."
  [binding source destination]
  (let [source (f/path source) destination (f/path destination) expected (f/sha! binding source)]
    (b/require! (not= (f/canonical source) (f/canonical destination)) "Core copy aliases its original input")
    (if (Files/isSymbolicLink destination) (Files/delete destination)
      (when (Files/exists destination b/no-links)
        (b/require! (= expected (b/file-sha destination)) (str "stale existing Core output: " destination))))
    (when-not (Files/exists destination b/no-links)
      (sdk/mkdir! (.getParent destination))
      (let [temporary (f/child (.getParent destination) (str "." (.getFileName destination) ".copy." (java.util.UUID/randomUUID)))]
        (try
          (f/copy-new! binding source temporary)
          ;; A hard-link publication exposes complete copied bytes atomically
          ;; and refuses a competing destination without replacing it.
          (Files/createLink destination temporary)
          (finally (Files/deleteIfExists temporary))))) destination))
(defn install!
  "Replace only resolver links with the exact four retained compiler providers."
  [binding resolver module parts]
  (b/require! (= (set job/parts) (set (keys parts))) (str "incomplete Core provider: " module))
  (doseq [part job/parts :let [source (f/verify! binding (get parts part))
                              target (f/child resolver (str (job/module-path module) part))]]
    (sdk/mkdir! (.getParent target))
    (if (Files/isSymbolicLink target) (Files/delete target)
      (b/require! (not (Files/exists target b/no-links)) (str "resolver contains a regular file: " target)))
    (Files/createSymbolicLink target source (make-array java.nio.file.attribute.FileAttribute 0))))
(defn- checked-parts! [workspace stem parts]
  (b/require! (and (= (set job/emitted-parts) (set (keys parts)))
                   (every? (fn [[part pin]] (= (str (f/canonical (str stem part))) (get pin "path"))) parts))
              (str "incomplete or relocated bootstrap checkpoint: " stem))
  (doseq [pin (vals parts)] (f/verify! workspace pin)) parts)

(def compiler-environment {"MIMALLOC_EAGER_COMMIT" "0" "MIMALLOC_ARENA_EAGER_COMMIT" "0"})

(defn process-pin!
  "Bind the successful owning SDK wait for the exact native or compiler command."
  [binding directory label command]
  (let [path (f/child directory (str "process-receipts/" label ".json"))
        record (f/read! binding path)]
    (b/require! (and (= (mapv str command) (get record "command"))
                     (= 0 (get record "exit_code") (get record "raw_exit_code"))
                     (false? (get record "timed_out")) (false? (get record "interrupted"))
                     (true? (get record "children_reaped")) (= [] (get record "errors")))
                (str "incomplete bootstrap process receipt: " path))
    (canonical-bind! binding path)))

(defn execute-sdk-command!
  "Execute one bounded SDK command in a reusable pool worker and persist its process receipt."
  [request shutdown!]
  (let [directory (b/path (get request "directory"))
        label (get request "name")
        command (vec (get request "command"))
        record! #(sdk/write! (f/child directory (str "process-receipts/" label ".json")) %)
        _ (sdk/mkdir! (f/child directory "process-receipts"))
        result (stage/run! label command
                           {:directory directory :cwd directory :environment (get request "environment")
                            :output-stream System/err :timeout-ms (get request "timeout_ms" 300000)
                            :grace-ms (get request "grace_ms" 15000)
                            :on-shutdown (fn [r] (record! r) (shutdown! r))})]
    (record! result)
    result))

(defn- run-sdk-batch!
  "Run multiple independent SDK commands across reusable worker JVMs when profitable."
  [tasks pool-dir]
  (let [n (count tasks)
        budget (long (or (resources/available-memory) (* 24 resources/gib)))
        cost (* 1 resources/gib)
        max-workers (long (min n (max 1 (resources/cpus))
                               (max 1 (quot budget (+ cost pool/worker-overhead)))))]
    (if (or (<= n 1) (<= max-workers 1))
      (doseq [{:keys [command directory environment label timeout-ms]} tasks]
        (sdk/run! command directory environment label (when timeout-ms {:timeout-ms timeout-ms})))
      (let [env-by-name (into {} (map (juxt :name :environment)) tasks)
            pool-jobs (mapv (fn [{:keys [name command directory label timeout-ms]}]
                              {:name name :command (mapv str command) :directory directory
                               :cwd (str directory) :stage-name label :cost cost
                               :timeout-ms (or timeout-ms 300000)
                               :function "purelib.toolchain.core-bootstrap/execute-sdk-command!"
                               :arguments {}})
                            tasks)
            report (pool/run! pool-jobs pool-dir
                              {:root (System/getProperty "user.dir")
                               :workers max-workers :memory budget :grace-ms 15000
                               :environment (into {} (System/getenv))
                               :environment-for #(get env-by-name %)})]
        (b/require! (= "passed" (get report "status"))
                    (str "parallel SDK batch failed: " (get report "error") "; " (f/child pool-dir "summary.json")))))))

(defn- plan-bootstrap!
  [session workspace compiler cache output-root config graph ledger module source context]
  (let [binding (:binding session) resolver (get session :resolver (f/child cache "bootstrap/lib"))
        combined? (contains? config "combined_frontend")
        output (f/child output-root (job/module-path module))
        _ (sdk/mkdir! (.getParent output)) dependencies (sort names/string-compare (closure graph (get graph module [])))
        complete (vec (for [name dependencies part job/parts] (get-in ledger [name part])))
        _ (doseq [pin complete] (f/verify! binding pin))
        setup {"name" module "package" (get context "package") "isModule" (get context "isModule") "imports" nil
               "importArts" (into {} (for [name dependencies]
                                        [name (job/import-artifacts #(get-in ledger [name % "path"]))]))
               "options" {} "dynlibs" [] "plugins" []}
        setup-path (f/path (str output ".setup.json"))
        _ (when (:reuse-only? session)
            (b/require! (and (Files/exists setup-path b/no-links) (= (str (f/record-text setup true) "\n") (b/read-text setup-path)))
                        "native-only inspection needs its existing bootstrap setup"))
        _ (write-unchanged! setup-path setup)
        source-pin (canonical-bind! binding source)
        command (mapv str [compiler "-R" (f/child cache "source") "--setup" setup-path
                          "-DwarningAsError=true" source "-o" (str output ".olean") "-i" (str output ".ilean") "-c" (str output ".c")])
        recipe (cond-> {"command" command "source" source-pin "setup" setup
                       "complete_import_parts" complete "tools" (get config "upstream_native_tools")}
                 combined? (assoc "compiler" (canonical-bind! binding compiler) "compiler_environment" compiler-environment))
        key (f/record-key recipe)
        receipt (f/path (str output ".COMPILE.json")) saved (sdk/read-cache receipt)
        label (str (.getFileName output))
        _ (when saved (b/require! (= key (get saved "key")) (str "bootstrap checkpoint consumes different inputs: " receipt)))
        _ (when (and saved combined?)
            (b/require! (and (= recipe (get saved "recipe"))
                             (= (get saved "process") (process-pin! workspace (.getParent output) label command)))
                        "combined bootstrap receipt changed"))
        _ (when-not saved
            (b/require! (not (:reuse-only? session)) "native-only inspection cannot rebuild a bootstrap module"))]
    {:module module :combined? combined? :output output :complete complete :setup setup :setup-path setup-path
     :source-pin source-pin :command command :recipe recipe :key key :receipt receipt :saved saved :label label
     :environment (cond-> (assoc (sdk/environment session) "LEAN_NUM_THREADS" "1" "LEAN_PATH" (str resolver))
                    combined? (merge compiler-environment))}))

(defn- finalize-bootstrap!
  [session workspace {:keys [combined? output complete setup setup-path source-pin command recipe key receipt saved label]}]
  (let [binding (:binding session)
        parts (if saved
                (checked-parts! workspace output (get saved "parts"))
                (into {} (for [part job/emitted-parts] [part (canonical-bind! workspace (str output part))])))]
    (doseq [pin complete] (f/verify! binding pin))
    (f/verify! binding source-pin)
    (b/require! (= setup (f/read! (inputs/bindings) setup-path)) "bootstrap setup changed during compilation")
    (when-not saved
      (let [record (cond-> {"key" key "complete_import_parts" complete "parts" parts}
                     combined? (assoc "recipe" recipe "process" (process-pin! workspace (.getParent ^Path output) label command)))]
        (write-unchanged! receipt record #(do (sdk/verify! session) (inputs/verify-signatures! workspace)))))
    {:parts parts :receipt (when combined? (canonical-bind! workspace receipt))}))

(defn bootstrap!
  "Compile one complete source against its exact retained providers, or validate its checkpoint."
  [session workspace compiler cache output-root config graph ledger module source context]
  (let [plan (plan-bootstrap! session workspace compiler cache output-root config graph ledger module source context)]
    (when-not (:saved plan)
      (sdk/run! (:command plan) (.getParent ^Path (:output plan)) (:environment plan) (:label plan)))
    (finalize-bootstrap! session workspace plan)))

(defn- plan-object!
  [session _workspace base native module parts native-context environment]
  (let [binding (:binding session) object (f/child native (str module ".o"))
        receipt (f/child native (str module ".OBJECT.json"))
        key (cond-> {"c" (get parts ".c") "leanc" (canonical-bind! binding (f/child base "bin/leanc")) "flags" ["-DLEAN_EXPORTING" "-O3"]}
              native-context (assoc "native_context" native-context "environment" environment))
        command [(f/child base "bin/leanc") "-DLEAN_EXPORTING" "-O3" "-c" (get-in parts [".c" "path"]) "-o" object]
        label (str module ".object")
        saved (sdk/read-cache receipt)
        cached? (and saved (= key (get saved "key")))]
    (when-not cached?
      (b/require! (not (:reuse-only? session)) "native-only inspection cannot rebuild a native object"))
    {:module module :parts parts :object object :receipt receipt :key key :command command :label label
     :saved saved :cached? cached? :native native :native-context native-context :environment environment}))

(defn- finalize-object!
  [session workspace {:keys [module parts object receipt key command label saved cached? native native-context]}]
  (if cached?
    (do (b/require! (= (str (f/canonical object)) (get-in saved ["object" "path"])) "native object checkpoint moved")
        (f/verify! workspace (get saved "object")))
    (let [record (cond-> {"key" key "object" (canonical-bind! workspace object)}
                   native-context (assoc "process" (process-pin! workspace native label command)))]
      (write-unchanged! receipt record #(do (sdk/verify! session) (inputs/verify-signatures! workspace)))))
  (let [record (when native-context (f/read! workspace receipt))]
    (when native-context
      (b/require! (= (get record "process") (process-pin! workspace native label command)) "combined native object process differs"))
    {"module" module "source_C" (get parts ".c") "object" (canonical-bind! workspace object)
     "receipt" (when native-context (canonical-bind! workspace receipt))}))

(defn- archives!
  [session workspace base native config objects native-context environment]
  (let [binding (:binding session) rows (get config "native_replacements")
        ar (if native-context (sdk/executable! session "ar") "ar")
        nm (if native-context (sdk/executable! session "nm") "nm")
        names (sort (conj (set (map #(get % "archive" "libLean.a") rows)) "libLean.a"))
        _ (b/require! (every? #{"libLean.a" "libInit.a" "libStd.a"} names) "unsupported native replacement archive")
        archives (into {} (for [name names] [name (f/child native (str (subs name 0 (- (count name) 2)) "-patched.a"))]))
        assignments (mapv #(hash-map "object" %2 "archive" (get %1 "archive" "libLean.a")) rows objects)
        recipe (cond-> {"original_archives" (into {} (for [name names] [name (canonical-bind! binding (f/child base (str "lib/lean/" name)))]))
                        "replacements" rows "objects" objects "object_archives" assignments}
                 native-context (assoc "objects_in_archives" true "native_context" native-context "environment" environment))
        receipt (f/child native "ARCHIVE.json") saved (sdk/read-cache receipt)]
    (if (= recipe (get saved "recipe"))
      (do (b/require! (and (= (set names) (set (map #(get % "name") (get saved "archives"))))
                           (= (count names) (count (get saved "archives"))) (= assignments (get saved "object_archives"))
                           (= objects (get saved "objects"))
                           (= (get saved "archive") (some #(when (= "libLean.a" (get % "name")) (get % "binding")) (get saved "archives"))))
                      "incomplete native archive checkpoint")
          (doseq [row (get saved "archives")]
            (b/require! (= (str (f/canonical (archives (get row "name")))) (get-in row ["binding" "path"])) "native archive checkpoint moved")
            (f/verify! workspace (get row "binding"))))
      (do
        (b/require! (not (:reuse-only? session)) "native-only inspection cannot replace a native archive")
        (doseq [[name path] archives]
          (when (Files/exists path b/no-links)
            (Files/move path (f/path (str path ".interrupted." (System/nanoTime))) (make-array CopyOption 0)))
          (copy-checked! binding (f/child base (str "lib/lean/" name)) path))
        (let [members (into {} (for [owner (set (map #(get % "archive" "libLean.a") rows))]
                                 [owner (frequencies (str/split-lines (sdk/query! session [ar "t" (archives owner)] native)))]))
              removals
              (mapv (fn [[index row]]
                      (let [owner (get row "archive" "libLean.a") archive (archives owner) member (get row "archive_member")
                            _ (b/require! (and (string? member) (= member (str (.getFileName (f/path member))))) "invalid archive member name")
                            _ (b/require! (= (get-in members [owner member] 0) (get row "original_member_count")) "archive member count differs")
                            extract (sdk/mkdir! (f/child native (str (get row "module") ".original-member")))
                            _ (sdk/run! [ar "xN" (get row "instance") archive member] extract environment (str "extract-" index))
                            symbols (sdk/query! session [nm "--defined-only" (f/child extract member)] native)]
                        (b/require! (some #(= (get row "initializer_symbol") (last (str/split (str/trim %) #"\s+"))) (str/split-lines symbols))
                                    "wrong archive member instance")
                        (when-let [expected (get row "original_member_sha256")]
                          (b/require! (= expected (b/file-sha (f/child extract member))) "original native member bytes differ"))
                        [owner member (get row "instance")])) (map-indexed vector rows))]
          (b/require! (= (count removals) (count (set removals))) "duplicate native archive member selection")
          (doseq [[index [owner member instance]] (map-indexed vector (sort #(compare %2 %1) removals))]
            (sdk/run! [ar "dN" instance (archives owner) member] native environment (str "remove-" index))))
        (when native-context
          (doseq [[name path] archives
                  :let [selected (mapv #(get-in % ["object" "path"]) (filter #(= name (get % "archive")) assignments))]
                  :when (seq selected)]
            (sdk/run! (into [(f/child base "bin/llvm-ar") "rcs" path] selected) native environment (str "insert-" name))))
        (sdk/verify! session) (inputs/verify-signatures! workspace)
        (write-unchanged! receipt (cond-> {"recipe" recipe "archive" (canonical-bind! workspace (archives "libLean.a"))
                                          "archives" (mapv #(hash-map "name" % "binding" (canonical-bind! workspace (archives %))) names)
                                          "objects" objects "object_archives" assignments}
                                   native-context (assoc "objects_in_archives" true)))))
    {:receipt receipt :state (f/read! workspace receipt) :archives archives}))
(defn native-stage!
  "Link a native compiler from the specified emissions and dependency ledger."
  [session workspace base cache config config-path graph {:keys [ledger parts]} compiler label]
  (let [binding (:binding session) combined? (contains? config "combined_frontend")
        cli (f/child (.getParent (f/path config-path)) (get config "native_driver_source"))
        _ (b/require! (= (f/sha! binding cli) (get config "native_driver_source_sha256")) "CLI source differs")
        native (sdk/mkdir! (f/child cache label))
        native-context (when combined?
                         (into (mapv #(canonical-bind! binding (f/child base %))
                                     (sort (conj (set (keys (get config "upstream_native_tools"))) "bin/ld.lld")))
                               (sdk/tool-inputs! session base)))
        environment (if combined?
                      (merge compiler-environment
                             {"PATH" (str (f/child base "bin") ":/usr/bin:/bin") "LEAN_SYSROOT" (str base)
                              "LEAN_NUM_THREADS" "1" "LC_ALL" "C" "LANG" "C" "TZ" "UTC" "TMPDIR" (str native)})
                      (assoc (sdk/environment session) "LEAN_NUM_THREADS" "1"))
        rows (get config "native_replacements")
        unique-modules (vec (distinct (map #(get % "module") rows)))
        object-plans (mapv (fn [module]
                             (let [emissions (get parts module)]
                               (b/require! (= (set job/emitted-parts) (set (keys emissions)))
                                           (str "missing native compiler emissions: " module))
                               (plan-object! session workspace base native module emissions native-context environment)))
                           unique-modules)
        uncached-objects (filterv #(not (:cached? %)) object-plans)
        _ (when (seq uncached-objects)
            (run-sdk-batch!
              (mapv (fn [{:keys [module command label]}]
                      {:name module :command command :directory native :environment environment
                       :label label :timeout-ms 300000})
                    uncached-objects)
              (f/child native "object-workers")))
        compiled-objects (into {} (map (fn [plan] [(:module plan) (finalize-object! session workspace plan)])) object-plans)
        objects (mapv #(get compiled-objects (get % "module")) rows)
        object-pins (mapv #(get % "object") objects)
        archive (archives! session workspace base native config object-pins native-context environment)
        cli-copy (f/child cache "source/PrivateLeanCLI.lean")
        _ (when (:reuse-only? session)
            (b/require! (and (Files/exists cli-copy b/no-links) (= (b/file-sha cli-copy) (get config "native_driver_source_sha256")))
                        "native-only inspection needs its retained CLI source"))
        _ (copy-checked! binding cli cli-copy)
        cli-output (f/child cache (if combined? (str label "-cli") "bootstrap"))
        {cli-parts :parts cli-receipt :receipt}
        (bootstrap! session workspace compiler cache cli-output config (assoc graph "PrivateLeanCLI" (get config "native_driver_imports"))
                    ledger "PrivateLeanCLI" cli-copy {"package" nil "isModule" true})
        text (b/read-text (get-in cli-parts [".c" "path"])) old "res = runtime_initialize_PrivateLeanCLI(1 /* builtin */);"
        _ (b/require! (= 1 (count (re-seq (re-pattern (java.util.regex.Pattern/quote old)) text))) "generated CLI entry shape changed")
        entry (f/child native "PrivateLeanCLI-full-init.c") contents (str/replace text old "res = initialize_PrivateLeanCLI(1 /* builtin */);")
        _ (when-not (and (Files/exists entry b/no-links) (= contents (b/read-text entry)))
            (b/require! (not (:reuse-only? session)) "native-only inspection cannot replace the CLI entry")
            (Files/writeString entry contents (make-array OpenOption 0)))
        host (f/child cache (str label "-sysroot/bin/lean")) _ (sdk/mkdir! (.getParent host))
        library (f/child cache (str label "-sysroot/lib/lean")) _ (sdk/mkdir! (.getParent library))
        _ (if (Files/exists library b/no-links)
            (b/require! (and (Files/isSymbolicLink library) (= (f/canonical library) (f/canonical (f/child base "lib/lean")))) "native sysroot library link differs")
            (do (b/require! (not (:reuse-only? session)) "native-only inspection cannot repair the native sysroot")
                (Files/createSymbolicLink library (f/child base "lib/lean") (make-array java.nio.file.attribute.FileAttribute 0))))
        libraries (mapv #(get (:archives archive) % (f/child base (str "lib/lean/" %))) ["libInit.a" "libStd.a" "libleancpp.a" "libleanrt.a"])
        link (mapv str (concat [(f/child base "bin/leanc") "-O3" "-Wl,--export-dynamic" "-o" host entry]
                              (when-not combined? (map #(get % "path") object-pins))
                              ["-Wl,--whole-archive" (get-in archive [:archives "libLean.a"])]
                              libraries ["-Wl,--no-whole-archive"]))
        key (cond-> {"entry" (canonical-bind! workspace entry) "archive" (get-in archive [:state "archive"]) "objects" object-pins
                     "libraries" (mapv #(canonical-bind! workspace %) libraries)
                     "leanc" (canonical-bind! binding (f/child base "bin/leanc")) "link" link}
              combined? (assoc "native_context" native-context "environment" environment))
        receipt (f/child native "HOST.json") saved (sdk/read-cache receipt)]
    (if (= key (get saved "key"))
      (do (b/require! (= (str (f/canonical host)) (get-in saved ["host" "path"])) "native compiler checkpoint moved")
          (f/verify! workspace (get saved "host")))
      (do (b/require! (not (:reuse-only? session)) "native-only inspection cannot replace the native compiler")
          (sdk/run! link native environment "link")
          (let [record (cond-> {"key" key "host" (canonical-bind! workspace host) "entry" (get key "entry") "link" link}
                         combined? (assoc "process" (process-pin! workspace native "link" link)))]
            (write-unchanged! receipt record #(do (sdk/verify! session) (inputs/verify-signatures! workspace))))))
    (when combined?
      (b/require! (and (Files/isExecutable host)
                       (= (get (f/read! workspace receipt) "process") (process-pin! workspace native "link" link)))
                  "combined native compiler process differs"))
    (sdk/verify! session) (inputs/verify-signatures! workspace)
    (let [host-pin (canonical-bind! workspace host) source-pin (canonical-bind! binding cli)]
      {:host host-pin :cli source-pin :archive (:state archive) :archive-receipt (str (:receipt archive))
       :workspace workspace
       :stage (when combined?
                {"host" host-pin "source" source-pin "archive_receipt" (canonical-bind! workspace (:receipt archive))
                 "host_receipt" (canonical-bind! workspace receipt) "cli_compile_receipt" cli-receipt "objects" objects})})))

(defn bootstrap-sources!
  "Add explicitly pinned unchanged native owners to the detached bootstrap source ledger."
  [binding base config candidates originals]
  (let [originals (into {} (map (juxt #(get % "module") #(get % "immutable"))) originals)]
    (reduce (fn [sources row]
              (if-not (contains? row "reemit_source_sha256")
                sources
                (let [{:strs [module reemit_source_sha256]} row
                      pin (originals module)
                      original (f/child base (str "src/lean/" (job/module-path module) ".lean"))]
                  (b/require! (and (contains? config "combined_frontend")
                                   (not (contains? sources module)) (string? reemit_source_sha256)
                                   (= reemit_source_sha256 (get pin "sha256") (f/sha! binding original)))
                              (str "invalid unchanged native source: " module))
                  (f/verify! binding pin)
                  (assoc sources module pin))))
            candidates (get config "native_replacements"))))

(defn prepare!
  "Prepare complete bootstrap providers and a checked detached native Core compiler.

  The caller owns the workspace lock and immutable graph, context and source
  bindings. Historical successful checkpoints are retained byte-for-byte."
  ([session base cache config config-path graph contexts sources]
   (prepare! session base cache config config-path graph contexts sources []))
  ([session base cache config config-path graph contexts sources originals]
  (let [workspace (inputs/bindings)
        configured (into {} (map #(vector (get % "module") %)) (get config "sources"))
        _ (b/require! (and (= (count configured) (count (get config "sources"))) (= (set (keys sources)) (set (keys configured))))
                      "bootstrap source inventory differs from the reviewed configuration")
        _ (doseq [[module pin] sources]
            (b/require! (= (get pin "sha256") (get-in configured [module "candidate_source_sha256"])) (str "native source differs: " module))
            (f/verify! (:binding session) pin))
        sources (bootstrap-sources! (:binding session) base config sources originals)
        resolver (sdk/mkdir! (f/child cache "bootstrap/lib"))
        output (f/child cache "bootstrap") compiler (f/child base "bin/lean")
        ledger (into {} (map (fn [[module context]] [module (get context "parts")])) contexts)
        _ (doseq [[module parts] ledger] (install! (:binding session) resolver module parts))
        modules (into (vec (get config "native_bootstrap_modules"))
                      (topological graph (mapv #(get % "module") (get config "native_replacements"))))
        _ (b/require! (= (count modules) (count (set modules))) "duplicate bootstrap module")
        _ (run! (fn [module]
                  (b/require! (and (get sources module) (get contexts module)) "native module has no selected source or context"))
                modules)
        ;; Group independent bootstrap modules into topological waves so each wave
        ;; compiles across reusable pool JVMs while preserving exact resolver state.
        closures (into {} (map #(vector % (closure graph (get graph % [])))) modules)
        waves (loop [pending modules acc []]
                (if (empty? pending)
                  acc
                  (let [pending-set (set pending)
                        ready (filterv #(not-any? pending-set (get closures %)) pending)
                        _ (b/require! (seq ready) "Core bootstrap import cycle")
                        ready-set (set ready)]
                    (recur (filterv #(not (ready-set %)) pending) (conj acc ready)))))
        providers (reduce (fn [acc [wave-index wave]]
                            (let [plans (mapv (fn [module]
                                                (plan-bootstrap! session workspace compiler cache output config graph
                                                                 (:ledger acc) module (get-in sources [module "path"]) (contexts module)))
                                              wave)
                                  uncached (filterv #(not (:saved %)) plans)]
                              (when (seq uncached)
                                (run-sdk-batch!
                                  (mapv (fn [{:keys [module command output environment label]}]
                                          {:name module :command command :directory (.getParent ^Path output)
                                           :environment environment :label label :timeout-ms 120000})
                                        uncached)
                                  (f/child cache (str "bootstrap-workers/wave-" wave-index))))
                              (reduce (fn [inner plan]
                                        (let [module (:module plan)
                                              {:keys [parts receipt]} (finalize-bootstrap! session workspace plan)]
                                          (install! workspace resolver module (select-keys parts job/parts))
                                          (cond-> (-> inner
                                                      (assoc-in [:ledger module] (select-keys parts job/parts))
                                                      (assoc-in [:parts module] parts))
                                            receipt (update :emissions conj {"module" module "receipt" receipt}))))
                                      acc plans)))
                          {:ledger ledger :parts {} :emissions []}
                          (map-indexed vector waves))
        native (native-stage! session workspace base cache config config-path graph providers compiler "native")]
    (update native :stage #(when % (assoc % "emissions" (:emissions providers)))))))
