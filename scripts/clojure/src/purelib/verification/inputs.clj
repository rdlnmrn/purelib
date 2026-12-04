(ns purelib.verification.inputs
  "Shared physical input observations and immutable manifests for completion checks."
  (:require [clojure.string :as str] [clojure.walk :as walk] [purelib.artifacts.bytes :as b] [purelib.json :as j] [purelib.jvm :as jvm]
            [purelib.kernel.inputs :as kernel] [purelib.process :as process] [purelib.resources :as resources]
            [purelib.verification.checkpoints :as checkpoints])
  (:import [java.nio.file Files Path] [java.lang.management ManagementFactory]
           [java.util.concurrent Callable Executors Future]))

(set! *warn-on-reflection* true)

(def allowed-environment
  #{"PATH" "HOME" "USER" "TMPDIR" "LANG" "LC_ALL" "LC_CTYPE" "TZ"
    "JAVA_HOME" "LD_LIBRARY_PATH"
    "LEAN_SYSROOT" "LEAN_PATH" "LEAN_SRC_PATH" "LEAN_GITHASH" "LEAN_CC" "LEAN_AR"
    "LEAN_ABORT_ON_PANIC" "LEAN_NUM_THREADS"
    "LAKE" "LAKE_HOME" "LAKE_OVERRIDE_LEAN" "ELAN_HOME" "ELAN_NO_UPDATE_CHECK"
    "CC" "CXX" "CFLAGS" "LDFLAGS" "MACOSX_DEPLOYMENT_TARGET"
    "MIMALLOC_EAGER_COMMIT" "MIMALLOC_ARENA_EAGER_COMMIT"
    "CCL_CORE_PREFIX" "CCL_MODULE_TIMEOUT_SECONDS"
    "CCL_MODULE_DIRECTORY" "CCL_MODULE_WORKERS" "CCL_BUILD_LOCK_FD"
    "PURELIB_NATIVE_BUILD" "PURELIB_COMPILER_THREADS"})
(def volatile-environment
  #{"PURELIB_NATIVE_BUILD" "PURELIB_COMPILER_THREADS" "LEAN_NUM_THREADS"
    "CCL_MODULE_DIRECTORY" "CCL_MODULE_WORKERS" "CCL_BUILD_LOCK_FD"})
(defn- execution-path [path]
  (str/join ":"
    (remove #(or (re-find #"/\.codex-profiles/[^/]+/(?:tmp/arg0[^/]*(?:/|$)|packages/app-server-daemon/releases/[^/]+/codex-path(?:/|$))" %)
                 (re-find #"/node_modules/@openai/codex/.*?/codex-path$" %))
            (str/split path #":" -1))))
(defn execution-environment
  ([environment]
   (let [cleaned (select-keys environment allowed-environment)]
     (cond-> cleaned
       (contains? cleaned "PATH") (update "PATH" execution-path))))
  ([environment isolated?]
   (cond-> (execution-environment environment) isolated? (dissoc "CCL_BUILD_LOCK_FD"))))
(defn context
  "Bind stage inputs, sharing the controller's live observations when supplied."
  ([root environment store] (context root environment store nil))
  ([root environment store binding]
   (let [root (.normalize (b/path root))]
     {:root root :environment (execution-environment (into {} environment)) :store store
      :state (atom {:hashes {} :adopted binding :pins {} :trees {} :groups {} :manifest-keys {} :batch nil})})))
(defn- stable! [context key value]
  (let [old (get (:groups @(:state context)) key)]
    (if (= old value) old (do (swap! (:state context) assoc-in [:groups key] value) value))))
(defn- watch! [context path observed]
  (when-let [round (:batch @(:state context))]
    (b/require! (= (:environment context) (:environment round)) "worker environment changed during input binding batch")
    (swap! (:state context) update-in [:batch :watches]
      (fn [rows]
        (when (contains? rows path) (b/require! (= (get rows path) observed) (str "input changed during binding batch: " path)))
        (assoc rows path observed)))))
(defn- once! [context key build]
  (if-let [round (:batch @(:state context))]
    (do (b/require! (= (:environment context) (:environment round)) "worker environment changed during input binding batch")
        (if (contains? (:values round) key) (get (:values round) key)
          (let [value (build)] (swap! (:state context) assoc-in [:batch :values key] value) value)))
    (build)))
(defn- adopted-hash [binding path]
  (when binding
    (let [key (str path) {:keys [rows signatures]} @binding]
      (when-some [sha (:sha256 (rows key))]
        (b/require! (= (signatures key) (kernel/signature path)) (str "shared input changed before request binding: " path))
        sha))))
(defn hash!
  "Reuse bytes only while their complete physical identity and route remain unchanged."
  [context filename]
  (let [path (.normalize (b/path filename)) before (checkpoints/stamp path)
        {:keys [hashes adopted]} @(:state context)
        old (get hashes path) retained (or (when (= before (:stamp old)) (:sha256 old)) (adopted-hash adopted path))
        sha (or retained (b/file-sha path))]
    (b/require! (and before sha (= before (checkpoints/stamp path))) (str "input changed while hashing: " path))
    (watch! context path before)
    (when-not retained
      (swap! (:state context) assoc-in [:hashes path] {:stamp before :sha256 sha}))
    sha))
(defn adopt!
  "Keep the live verified ledger and reuse its observations on demand."
  [context binding]
  (kernel/verify-signatures! binding)
  (swap! (:state context) assoc :adopted binding :compiled-adopted true))
(defn- canonical [^Path path] (.getCanonicalPath (.toFile path)))
(defn pin! [context filename]
  (let [path (.normalize (b/path filename))]
    (once! context [:pin path]
      #(let [before (checkpoints/stamp path)]
         (watch! context path before)
         (let [old (get (:pins @(:state context)) path)]
           (if (and old (= before (:stamp old))) (:value old)
             (let [value (if-not (Files/exists path b/no-links) {"missing" true}
                           {"path" (canonical path) "sha256" (hash! context path)
                            "executable" (not (zero? (bit-and 73 (long (Files/getAttribute path "unix:mode" b/no-links)))))})
                   value (if (= value (:value old)) (:value old) value)]
               (b/require! (= before (checkpoints/stamp path)) (str "input changed while binding: " path))
               (swap! (:state context) assoc-in [:pins path] {:stamp before :value value}) value)))))))
(defn resolve-executable [context command]
  (let [cwd ^Path (:root context) candidates (if (str/includes? command "/") [(.resolve cwd ^String command)]
                                            (map #(.resolve (.resolve cwd ^String %) ^String command) (str/split (get (:environment context) "PATH" "") #":" -1)))]
    (some #(when (and (Files/isRegularFile % b/no-links) (Files/isExecutable %)) (.normalize ^Path %)) candidates)))
(defn capture!
  "Run a finite metadata query outside any stage's exclusive child scope."
  [context command]
  (let [log (Files/createTempFile "completion-inputs-" ".log" (make-array java.nio.file.attribute.FileAttribute 0))
        result (process/run! (process/registry) (mapv str command) {:cwd (:root context) :environment (:environment context) :output log :timeout-ms 30000})
        text (b/read-text log)]
    (if (process/successful? result) (do (Files/delete log) text)
      (throw (ex-info (str "input metadata command failed: " (pr-str command) "; " log "\n" text) {:result result :output text})))))
(defn- source-names! [context]
  (disj (set (str/split (capture! context ["git" "ls-files" "-z" "--cached" "--others" "--exclude-standard"]) #"\u0000")) ""))
(defn- prehash!
  "Hash uncached regular files in parallel while preserving exact physical-stamp verification."
  [context paths]
  (let [workers (int (min 32 (max 1 (resources/cpus))))]
    (when (and (> workers 1) (>= (count paths) 64))
      (let [{:keys [hashes adopted]} @(:state context)
            adopted-rows (when adopted (:rows @adopted))
            todo (into []
                       (keep (fn [filename]
                               (let [path (.normalize (b/path filename))]
                                 (when (and (not (contains? hashes path))
                                            (not (and adopted-rows (some? (:sha256 (get adopted-rows (str path))))))
                                            (Files/isRegularFile path b/no-links))
                                   path))))
                       paths)]
        (when (>= (count todo) 64)
          (let [pool (Executors/newFixedThreadPool workers)
                chunk-size (max 16 (quot (+ (count todo) (* workers 4) -1) (* workers 4)))
                hash-chunk (fn [chunk]
                             (mapv (fn [^Path path]
                                     (let [before (checkpoints/stamp path)
                                           sha (when before (b/file-sha path))]
                                       (when (and before sha (= before (checkpoints/stamp path)))
                                         [path {:stamp before :sha256 sha}])))
                                   chunk))]
            (try
              (let [tasks (mapv (fn [chunk] (.submit pool ^Callable (let [f (bound-fn [] (hash-chunk chunk))] (reify Callable (call [_] (f))))))
                                (partition-all chunk-size todo))
                    entries (into {} (comp (mapcat (fn [^Future f] (.get f))) (remove nil?)) tasks)]
                (when (seq entries)
                  (swap! (:state context) update :hashes #(merge entries %))))
              (finally (.shutdownNow pool)))))))))
(defn snapshot!
  "Bind and watch every source path, including missing files and nonregular symlinks."
  [context]
  (let [names (sort (source-names! context)) root ^Path (:root context)
        resolved (mapv (fn [name] [name (.resolve root ^String name)]) names)]
    ;; A new source necessarily changes a containing directory. Observe the
    ;; existing ancestors too, so a frozen round cannot publish a partial census.
    (doseq [path (into #{root} (mapcat (fn [[_ ^Path path]]
                                       (take-while #(and % (.startsWith ^Path % root))
                                                   (iterate #(some-> ^Path % .getParent) (.getParent path)))) resolved))]
      (watch! context path (checkpoints/stamp path)))
    (prehash! context (map second resolved))
    (into (sorted-map)
    (for [[name ^Path path] resolved
          :let [_ (watch! context path (checkpoints/stamp path))]]
      [name (cond (Files/isSymbolicLink path) (str "symlink:" (Files/readSymbolicLink path)
                                                 (when (Files/isRegularFile path b/no-links) (str ":" (hash! context path))))
                  (Files/exists path b/no-links) (hash! context path)
                  :else "missing")]))))
(defn sources! [context] (once! context [:sources] #(stable! context :sources (snapshot! context))))
(defn- retain-row [rows key value]
  (if (= value (get rows key)) rows (assoc rows key value)))
(defn- observed-stamp [stamps path]
  (let [observed (checkpoints/stamp path)]
    (when (contains? stamps path)
      (b/require! (= observed (get stamps path)) "input tree changed while binding"))
    (assoc stamps path observed)))
(defn- census! [context roots suffixes previous]
  (let [matching? (fn [^Path path] (or (nil? suffixes) (some #(str/ends-with? (str (.getFileName path)) %) suffixes)))
        ;; Collect directory structure and matching files first so cold SHA-256 hashing can run in parallel.
        {:keys [root-rows files stamps names]}
        (loop [pending (mapv (fn [path] [path true]) (reverse roots)) seen #{} stamps {} root-rows [] files [] names #{}]
          (if (empty? pending)
            {:root-rows root-rows :files files :stamps stamps :names names}
            (let [[^Path path root?] (peek pending) pending (pop pending)
                  stamps (observed-stamp stamps path) real (canonical path) directory? (Files/isDirectory path b/no-links)
                  root-rows (if root? (conj root-rows [(str path) {"directory" real "exists" directory?}]) root-rows)
                  names (if root? (conj names (str path)) names)]
              (if (and directory? (not (contains? seen real)))
                (let [entries (with-open [entries (Files/newDirectoryStream path)] (vec (sort (iterator-seq (.iterator entries)))))
                      folders (filterv #(Files/isDirectory % b/no-links) entries)
                      [files stamps names]
                      (reduce (fn [[files stamps names :as acc] file]
                                (if (and (not (Files/isDirectory file b/no-links)) (matching? file))
                                  [(conj files file) (observed-stamp stamps file) (conj names (str file))]
                                  acc))
                              [files stamps names] entries)]
                  (recur (into pending (map #(vector % false) (reverse folders))) (conj seen real) stamps root-rows files names))
                (recur pending seen stamps root-rows files names)))))]
    (prehash! context files)
    (let [rows (reduce (fn [rows [k v]] (retain-row rows k v)) previous root-rows)
          rows (reduce (fn [rows file] (retain-row rows (str file) (pin! context file))) rows files)]
      {:value (reduce dissoc rows (remove names (keys rows))) :stamps stamps})))
(defn tree!
  "Retain complete names and resolution routes, sharing unchanged immutable inventories."
  ([context roots] (tree! context roots nil))
  ([context roots suffixes]
   (let [roots (mapv #(.normalize (.resolve ^Path (:root context) ^String (str %))) roots) key [roots suffixes]]
     (once! context [:tree key]
       (fn []
         (let [old (get-in @(:state context) [:trees key])
               inventory (if (and old (every? (fn [[path observed]] (= observed (checkpoints/stamp path))) (:stamps old)))
                           old (census! context roots suffixes (or (:value old) {})))]
           (doseq [[path observed] (:stamps inventory)]
             (b/require! (= observed (checkpoints/stamp path)) "input tree changed while binding")
             (watch! context path observed))
           (swap! (:state context) assoc-in [:trees key] inventory)
           (:value inventory)))))))
(declare executable!)
(defn- script-interpreter [context header]
  (let [[interpreter & arguments] (str/split (str/trim (subs (first (str/split-lines header)) 2)) #"\s+")
        env? (= "env" (str (.getFileName (b/path interpreter))))]
    (when env? (b/require! (and (= 1 (count arguments)) (not (str/starts-with? (first arguments) "-"))) "unsupported env interpreter arguments"))
    (cond-> [interpreter] env? (conj (str (or (resolve-executable context (first arguments))
                                                           (throw (ex-info "missing script interpreter" {}))))))))
(defn executable!
  "Bind the executable's bytes, kernel interpreter and freshly resolved dynamic libraries."
  [context filename]
  (let [path (.normalize (b/path filename))]
    (once! context [:executable path]
      #(let [file (pin! context path)]
         (if (get file "missing") {"file" file}
           (let [^bytes header (with-open [input (Files/newInputStream path (make-array java.nio.file.OpenOption 0))] (.readNBytes input 4096))
                 elf? (and (>= (alength header) 4) (= [127 69 76 70] (vec (take 4 header))))
                 script? (and (>= (alength header) 2) (= [35 33] (vec (take 2 header))))
                 dependencies (cond
                                elf? (let [text (try (capture! context ["ldd" (str path)])
                                                    (catch clojure.lang.ExceptionInfo error
                                                      (let [text (:output (ex-data error))]
                                                        (if (and text (re-find #"not a dynamic executable|statically linked" text)) text (throw error)))))]
                                       (b/require! (not (str/includes? text "not found")) (str "missing executable library: " text))
                                       (distinct (map second (re-seq #"(?:^|\s)(/[^\s()]+)" text))))
                                script? (script-interpreter context (b/utf8 (byte-array (take-while (fn [value] (not= 10 value)) header))))
                                :else [])]
             {"file" file "libraries" (into (sorted-map) (map (fn [name] [name (if script? (executable! context name) (pin! context name))]) dependencies))}))))))
(defn compiled! [context]
  (once! context [:compiled]
    #(let [env (:environment context) root ^Path (:root context)
           sdks (sort (conj (set (remove str/blank? (map env ["LEAN_SYSROOT" "CCL_CORE_PREFIX"]))) (str (.resolve root ".lake/core-toolchain"))))
           roots (concat [(str (.resolve root ".lake/build/lib/lean"))]
                         (when (contains? env "LEAN_PATH") (map (fn [s] (if (str/blank? s) "." s)) (str/split (get env "LEAN_PATH") #":" -1)))
                         (map (fn [sdk] (str sdk "/lib/lean")) sdks))]
       (stable! context :compiled {"modules" (tree! context roots [".olean" ".olean.private" ".olean.server" ".ir.sig" ".ir" ".so" ".a"])
                                  "sdk" (tree! context (for [sdk sdks folder ["bin" "include" "src"]] (str sdk "/" folder)))}))))
(defn runtime! [context]
  (once! context [:runtime]
    #(let [home (b/path (System/getProperty "java.home")) tool-root (kernel/repository)
           classpath (jvm/classpath-entries)
           files (concat (map (fn [suffix] (.resolve home ^String suffix)) ["bin/java" "release" "lib/modules" "lib/server/libjvm.so"])
                         [(.resolve ^Path tool-root "scripts/clojure/deps.edn")]
                         (map b/path (remove (fn [path] (Files/isDirectory (b/path path) b/no-links)) classpath)))
           selected-java (if-let [selected (get (:environment context) "JAVA_HOME")] (b/path (str selected "/bin/java")) (resolve-executable context "java"))
           cli (resolve-executable context "clojure")]
       (stable! context :runtime {"java_version" (System/getProperty "java.version") "classpath" classpath
        "arguments_sha256" (j/digest (vec (.getInputArguments (ManagementFactory/getRuntimeMXBean))))
        "files" (into (sorted-map) (map (fn [path] [(str path) (pin! context path)]) files))
        "vm" (executable! context (.resolve home "lib/server/libjvm.so"))
        "native_libraries" (tree! context [(.resolve home "lib")] [".so"])
        ;; Repository Clojure sources belong to each request's selected namespace
        ;; closure. Keep unfamiliar classpath directories conservative.
        "sources" (tree! context (filter (fn [path] (and (Files/isDirectory (b/path path) b/no-links)
                                                         (not= (.normalize (.resolve ^Path tool-root "scripts/clojure/src"))
                                                               (.normalize (b/path path))))) classpath))
        "selected_java" (when selected-java (executable! context selected-java)) "clojure_cli" (when cli (executable! context cli))}))))
(defn- modular-test-inputs! [context]
  (let [root ^Path (:root context) config (.resolve root "scripts/verification/modular-checkers.json")
        config-binding (pin! context config) pins (get (j/read-file config) "checkers")
        bb (resolve-executable context "bb")
        files ["scripts/check-modular.sh" "scripts/test/verification/modular-check.sh"
               "scripts/bb/purelib/build/modular.clj" "scripts/bb/purelib/build/modular_tools.clj"
               "scripts/bb/purelib/build/artifacts.clj" "scripts/clojure/src/purelib/file_input.clj"
               "scripts/clojure/src/purelib/jobserver.clj"
               "scripts/clojure/src/purelib/resources.clj" "scripts/clojure/src/purelib/validation.clj"
               "scripts/clojure/src/purelib/verification/compatibility.clj"]]
    (b/require! (and bb (map? pins) (= #{"con-leche" "con-ron"} (set (keys pins))))
                "missing modular tooling test inputs")
    {"configuration" config-binding "interpreter" (executable! context bb)
     "sources" (into (sorted-map) (map #(vector % (pin! context (.resolve root ^String %)))) files)
     "checkers" (into (sorted-map)
                  (for [[checker descriptor] pins :let [revision (get descriptor "revision")]]
                    (do (b/require! (and (string? revision) (re-matches #"[0-9a-f]{40}" revision))
                                    "invalid pinned modular checker")
                        (let [directory (.resolve root (str ".external/modular-checkers/" checker "-" revision))]
                          [checker {"tool" (executable! context (.resolve directory ^String checker))
                                    "receipt" (pin! context (.resolve directory "tool.json"))}]))))}))
(defn verify-observations!
  "Check one frozen boundary before publishing a result without rediscovering or rehashing inputs."
  [context]
  (let [{:keys [watches manifests]} (:batch @(:state context))]
    (doseq [[path observed] watches]
      (b/require! (= observed (checkpoints/stamp path)) (str "source, artifact or runtime input changed during input binding batch: " path)))
    (when (and (:store context) manifests)
      (checkpoints/verify-bindings! (:store context) {"binding_manifests" true "bindings" manifests}))))
(defn with-batch!
  "Share one discovery/validation round; mutations invalidate the entire round."
  [context f]
  (swap! (:state context)
    (fn [state]
      (b/require! (nil? (:batch state)) "input binding batches must not overlap")
      (assoc state :batch {:values {} :watches {} :manifests {} :environment (:environment context)})))
  (try
    (let [result (f context)
          sources (get-in @(:state context) [:batch :values [:sources]])]
      (when sources
        (b/require! (= (set (keys sources)) (source-names! context)) "source inventory changed during input binding batch"))
      (verify-observations! context)
      result)
    (catch Throwable error
      (swap! (:state context) assoc :manifest-keys {}) (throw error))
    (finally (swap! (:state context) assoc :batch nil))))
(defn- manifest! [context group value]
  (let [{:keys [batch manifest-keys]} @(:state context)]
    (if (contains? (:manifests batch) group) (get-in batch [:manifests group])
      (let [prior (some (fn [[_ entry]] (when (identical? value (:value entry)) entry)) manifest-keys)
            key (if prior
                  (do (when-not (some #{(:key prior)} (vals (:manifests batch)))
                        (checkpoints/verify-bindings! (:store context) {"binding_manifests" true "bindings" {group (:key prior)}}))
                      (:key prior))
                  (checkpoints/request-key! (:store context) value))]
        (swap! (:state context)
          (fn [state] (cond-> (assoc-in state [:manifest-keys group] {:value value :key key})
                        (:batch state) (assoc-in [:batch :manifests group] key))))
        key))))
(defn request!
  "Bind the exact stage, physical inputs and configuration without serializing secret env values."
  [context name command {:keys [compiled modular affinity limits source-key] :as options}]
  (b/require! (and (seq command) (every? string? command)) "checkpoint requires an exact nonempty command")
  (let [root ^Path (:root context) env (:environment context)
        compiled? (if (contains? options :compiled) compiled (not (str/starts-with? (first command) ".lake/build/bin/")))
        sources (if (contains? options :sources) (:sources options) (sources! context))
        groups (once! context [:groups compiled? (boolean modular)]
                 (fn [] {"compiled" (when compiled? (compiled! context))
                         "native" (when modular (modular-test-inputs! context)) "runtime" (runtime! context)}))
        groups (assoc groups "sources" sources)
        groups (if (:store context)
                 (into {} (map (fn [[key value]]
                                 [key (manifest! context
                                        (case key
                                          "compiled" [key (boolean compiled?)]
                                          "native" [key (boolean modular)]
                                          "sources" (if source-key [key source-key] key)
                                          key)
                                        value)]) groups)) groups)
        arguments (into (sorted-map)
                    (for [argument (rest command) :when (not (str/starts-with? argument "-"))
                          :let [path (.normalize (.resolve root ^String argument))] :when (Files/exists path b/no-links)]
                      [argument (if (Files/isDirectory path b/no-links) (tree! context [path]) (pin! context path))]))]
    {"schema" 2 "name" name "root" (str root) "command" (vec command) "bindings" groups
     "binding_manifests" (boolean (:store context)) "environment" (j/digest (apply dissoc (execution-environment env) volatile-environment))
     "arguments" arguments "affinity" affinity "limits" (walk/stringify-keys limits)
     "executable" (executable! context (or (resolve-executable context (first command)) (.resolve root ^String (first command))))}))
