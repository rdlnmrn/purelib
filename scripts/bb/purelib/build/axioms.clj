(ns purelib.build.axioms
  "JVM-free supervision of retained axiom and original source-role checks."
  (:require [babashka.cli :as cli]
            [babashka.fs :as fs]
            [babashka.process :as process]
            [cheshire.core :as json]
            [clojure.java.io :as io]
            [clojure.string :as str]
            [purelib.build.artifacts :as artifacts]
            [purelib.jobserver :as jobserver]
            [purelib.profiling.trace :as trace]
            [purelib.resources :as resources]
            [purelib.source.build-scan :as source-scan]
            [purelib.source.commands :as commands]
            [purelib.source.facts :as facts]
            [purelib.source.policy :as source-policy]
            [purelib.verification.compatibility :as claims])
  (:import [java.util.concurrent ArrayBlockingQueue Callable Executors Future Semaphore]
           [java.util.concurrent.atomic AtomicInteger]))

(def ^:private schema (claims/revision :lake-axioms))
(def ^:private worker "scripts/axioms/ArtifactAudit.lean")
(def ^:private observer "scripts/verification/SourceCommandObserver.lean")
(def ^:private policy-path "scripts/clojure/src/purelib/artifacts/policy.json")
(def ^:private source-policy-owner "scripts/clojure/src/purelib/source/policy.clj")
(def ^:private tools
  [worker observer source-policy-owner "scripts/bb/purelib/build/axioms.clj" "scripts/bb/purelib/build/artifacts.clj"
   "scripts/clojure/src/purelib/profiling/trace.clj" "scripts/clojure/src/purelib/source/commands.clj"
   "scripts/clojure/src/purelib/file_input.clj" "scripts/clojure/src/purelib/jobserver.clj"
   "scripts/clojure/src/purelib/resources.clj"
   "scripts/clojure/src/purelib/verification/compatibility.clj"])

(def ^:private scheduler-variables
  [])

(def ^:private replay-allowed-variables
  #{"PATH" "HOME" "USER" "TMPDIR" "LANG" "LC_ALL" "LC_CTYPE" "TZ"
    "LEAN_SYSROOT" "LEAN_PATH" "LEAN_SRC_PATH" "LEAN_GITHASH" "LEAN_CC" "LEAN_AR"
    "LAKE" "LAKE_HOME" "LAKE_OVERRIDE_LEAN" "ELAN_HOME" "ELAN_NO_UPDATE_CHECK"
    "CC" "CXX" "CFLAGS" "LDFLAGS" "MACOSX_DEPLOYMENT_TARGET"
    "MIMALLOC_EAGER_COMMIT" "MIMALLOC_ARENA_EAGER_COMMIT"
    "CCL_CORE_PREFIX" "CCL_MODULE_TIMEOUT_SECONDS"})

(defn- strip-launcher-env [environment]
  (select-keys environment replay-allowed-variables))

(defn- read-json [file]
  (json/parse-string-strict (slurp (fs/file file) :encoding "UTF-8")))

(defn- unique? [values]
  (= (count values) (count (set values))))

(defn- workers! [jobs tasks work]
  (let [n (count tasks)]
    (cond
      (zero? n) []
      (or (<= jobs 1) (<= n 1)) (mapv work tasks)
      :else
      (let [indexed (mapv vector (range n) tasks)
            pending (ArrayBlockingQueue. n false indexed)
            pool (Executors/newFixedThreadPool (int (min jobs n)))
            results (object-array n)
            err (atom nil)
            loop-worker (fn []
                          (loop []
                            (when-not @err
                              (when-let [[idx task] (.poll pending)]
                                (try
                                  (aset results idx (work task))
                                  (catch Exception e
                                    (compare-and-set! err nil e)))
                                (recur)))))]
        (try
          (let [futures (mapv (fn [_] (.submit pool ^Callable (bound-fn [] (loop-worker)))) (range (min jobs n)))]
            (doseq [^Future f futures] (.get f)))
          (when-let [e @err] (throw e))
          (vec results)
          (finally (.shutdownNow pool)))))))

(defn- observe-and-hash! [cache pin-cache file optional?]
  (if-let [entry (when pin-cache (get @pin-cache file))]
    (do (artifacts/require! (or (:digest entry) optional?) (str "missing verification input " file))
        entry)
    (let [observation (artifacts/observe file)
          _ (artifacts/require! (or observation optional?) (str "missing verification input " file))
          receipt (when observation (fs/path cache "files" (str (artifacts/digest observation) ".json")))
          saved (when receipt (artifacts/read-receipt receipt))
          digest (when observation
                   (if (and (= observation (:input saved)) (string? (:digest saved))
                            (re-matches #"[0-9a-f]{64}" (:digest saved)))
                     (:digest saved)
                     (let [digest (artifacts/fingerprint file observation)]
                       (artifacts/write-receipt! receipt {:input observation :digest digest})
                       digest)))
          entry {:observation observation :digest digest}]
      (when pin-cache
        (swap! pin-cache
               (fn [m]
                 (if-let [prev (get m file)]
                   (do (artifacts/require! (= prev entry) (str "input changed during axiom audit: " file))
                       m)
                   (assoc m file entry)))))
      entry)))

(defn- pin!
  "Observe a file and retain whether its bytes supply checked evidence or execution provenance."
  ([binding path optional?] (pin! binding path optional? :evidence))
  ([{:keys [cache files pin-cache]} path optional? role]
   (let [file (str path)]
     (if-let [{:keys [digest roles]} (get @files file)]
       (do (artifacts/require! (or digest optional?) (str "missing verification input " file))
           (when-not (roles role) (swap! files update-in [file :roles] conj role))
           digest)
       (let [{:keys [observation digest]} (observe-and-hash! cache pin-cache file optional?)]
         (swap! files assoc file {:observation observation :digest digest :roles #{role}})
         digest)))))

(defn- verify-files! [{:keys [files]}]
  (let [entries (vec @files)
        parallelism (int (max 1 (min (resources/cpus) 32)))]
    (workers! parallelism entries
              (fn [[file {:keys [observation]}]]
                (artifacts/require! (= observation (artifacts/observe file))
                                    (str "input changed during axiom audit: " file))))))

(defn- guard-compiler!
  "Check the underlying compiler and exact helpers selected by the workspace guard."
  [binding launcher]
  (pin! binding launcher false :provenance)
  (let [record (fs/path (fs/parent (fs/parent launcher)) "MODULE-GUARD.json")
        _ (pin! binding record false :provenance)
        guard (read-json record)
        compiler (fs/path (get guard "prefix") "bin/lean")]
    (artifacts/require! (and (= "purelib-module-guard-v2" (get guard "schema"))
                             (map? (get guard "helpers"))
                             (= (get guard "compiler") (pin! binding compiler false)))
                        (str "invalid or stale compiler guard " record))
    (doseq [[helper digest] (get guard "helpers")]
      (artifacts/require! (= digest (pin! binding helper false :provenance))
                          (str "guarded compiler helper changed: " helper)))
    compiler))

(defn- suffix [path extension]
  (str path extension))

(defn- replace-olean [path extension]
  (str (str/replace-first path #"\.olean$" "") extension))

(defn- owner-outputs [build module]
  (let [name (artifacts/module-name module)
        stem (apply fs/path build "lib/lean" name)
        ir (apply fs/path build "ir" name)]
    {:artifacts (mapv str [(suffix stem ".olean") (suffix stem ".olean.server") (suffix stem ".olean.private")
                          (suffix stem ".ir.sig") (suffix stem ".ir") (suffix stem ".ilean") (suffix ir ".c")])
     :setup (suffix ir ".setup.json") :trace (suffix stem ".trace")}))

(defn- source-inputs! [binding graph root build module source]
  (let [{:keys [artifacts setup trace] :as outputs} (owner-outputs build module)
        original (str (fs/path root (get source "path")))
        parts (get-in graph [:modules (artifacts/module-name module) :parts])]
    (artifacts/require! (= (mapv first parts) (subvec artifacts 0 3))
                        (str "source attribution uses an unexpected compiled owner: " module))
    (doseq [file (into [setup trace] artifacts)] (pin! binding file false))
    (let [spec (read-json setup)
          providers (into (get spec "dynlibs") (map #(get % "path") (get spec "plugins")))]
      (artifacts/require! (and (= module (get spec "name")) (true? (get spec "isModule"))
                               (not (contains? spec "imports")) (map? (get spec "options"))
                               (map? (get spec "importArts")) (vector? (get spec "dynlibs"))
                               (vector? (get spec "plugins")))
                          (str "unsupported original source setup: " module))
      (doseq [[import paths] (get spec "importArts")]
        (let [parts (get-in graph [:modules (artifacts/module-name import) :parts])
              main (ffirst parts)
              compiled (vec (keep (fn [[file observed _]] (when observed file)) parts))
              interpreter (when main (mapv #(replace-olean main %) [".ir.sig" ".ir"]))]
          (artifacts/require! (and main (vector? paths) (<= 1 (count paths) 2)
                                   (every? vector? paths) (seq (first paths))
                                   (every? true? (map (fn [actual expected]
                                                        (and (<= (count actual) (count expected))
                                                             (= actual (vec (take (count actual) expected)))))
                                                      paths [compiled interpreter])))
                              (str "original setup selects a different import: " import))
          (doseq [part paths path part] (pin! binding path false))))
      (doseq [provider providers]
        (artifacts/require! (fs/absolute? provider) (str "nonabsolute compiler provider: " provider))
        (pin! binding provider false))
      (artifacts/require! (= (get source "sha256") (pin! binding original false))
                          (str "checked source scan differs from original bytes: " original))
      (assoc outputs :original original :providers providers))))

(defn- original-recipe!
  [binding current-compiler {:keys [trace setup artifacts original]}]
  (let [[recorded env] (trace/compiler-command trace (read-json trace))
        [olean _ _ _ _ ilean code] artifacts
        expected [original "-o" olean "-i" ilean "-c" code "--setup" setup "--json"]]
    (artifacts/require! (and (= expected (subvec recorded 1)) (= #{"LEAN_PATH"} (set (keys env))))
                        (str "compiler trace differs from the original recipe: " trace))
    (let [compiler (guard-compiler! binding (first recorded))]
      (artifacts/require! (= (pin! binding compiler false) (pin! binding current-compiler false))
                          (str "source replay compiler differs from the original build: " original)))
    env))

(defn- checked!
  [root supervisor seconds environment command stdin]
  (let [argv (into [(str supervisor) "--timeout" (str seconds) "--"] (map str command))
        opts {:dir (str root) :env environment :in (or stdin :inherit) :out :inherit :err :inherit}
        outcome @(process/process argv opts)]
    (artifacts/require! (zero? (:exit outcome))
                        (str "checked Lean command failed (" (:exit outcome) "): " (first command)))))

(defn- runtime-inputs!
  "Retain the resolved native compiler or plugin libraries under the actual loader environment."
  [binding root supervisor environment executable]
  (let [ldd "/usr/bin/ldd"
        _ (pin! binding ldd false :provenance)
        ldd-cache (:ldd-cache binding)
        cache-key [(str executable) (vec (sort-by key environment))]
        files (or (when ldd-cache (get @ldd-cache cache-key))
                  (let [argv [(str supervisor) "--timeout" "30" "--" ldd (str executable)]
                        result @(process/process argv {:dir (str root) :env environment :out :string :err :string})
                        found (vec (keep #(second (re-find #"(?:=>\s+|^\s*)(/.+?)\s+\(0x[0-9a-fA-F]+\)" %))
                                         (str/split-lines (:out result))))]
                    (artifacts/require! (and (zero? (:exit result)) (seq found))
                                        (str "cannot identify checked compiler runtime: " executable))
                    (when ldd-cache (swap! ldd-cache assoc cache-key found))
                    found))]
    (doseq [file files] (pin! binding file false))))

(defn- driver-imports [root file]
  (into ["Init"] (map first) (facts/imports (slurp (fs/file (fs/path root file)) :encoding "UTF-8"))))

(defn- replay!
  [binding root supervisor environment compiler input claim directory]
  (let [{:keys [artifacts setup original recipe]} input
        source (slurp original :encoding "UTF-8")
        recorded (get claim "owned")
        omitted (get claim "omitted")
        _ (artifacts/require! (and (vector? recorded) (vector? omitted)
                                   (unique? recorded) (unique? omitted)
                                   (every? (set recorded) omitted))
                              "original scope names were omitted, duplicated or substituted")
        emit (mapv #(str (fs/path directory %))
                   ["Module.olean" "Module.olean.server" "Module.olean.private" "Module.ir.sig" "Module.ir" "Module.ilean" "Module.c"])
        environment (merge environment recipe)
        journal (fs/path directory "commands.json")]
    (fs/create-dirs directory)
    (with-open [stdin (io/input-stream original)]
      (checked! root supervisor 120 environment
                [compiler "-DwarningAsError=true" "--stdin" original "-o" (emit 0) "-i" (emit 5) "-c" (emit 6)
                 "--setup" setup "--json"] stdin))
    (doseq [[original produced] (map vector artifacts emit)]
      (artifacts/require! (= (pin! binding original false) (artifacts/fingerprint produced (artifacts/observe produced)))
                          (str "source did not reproduce the complete checked emission: " original)))
    (with-open [stdin (io/input-stream original)]
      (checked! root supervisor 120 environment
                [compiler "-DwarningAsError=true" "--run" (fs/path root observer) original setup journal (get claim "sha256")]
                stdin))
    (let [rows (commands/decode (read-json journal) (get claim "owner") original source (set recorded))
          candidates (mapv (fn [entry] (update (update-keys entry keyword) :kind keyword)) (get claim "candidates"))
          errors (commands/violations candidates rows (set omitted))]
      (artifacts/require! (empty? errors)
                          (str/join "\n" (map (fn [[line message]] (str original ":" line ": " message)) errors))))))

(defn- complete-counts? [rows assigned canonical]
  (let [expected (into (if (seq canonical) #{["canonical" "@canonical"]} #{})
                       (map #(vector "project" %) assigned))]
    (and (vector? rows)
         (every? (fn [row]
                   (and (vector? row) (= 3 (count row))
                        (let [[kind owner total] row]
                          (and (expected [kind owner]) (integer? total)
                               (if (= kind "project") (not (neg? total)) (pos? total)))))) rows)
         (= (frequencies (map #(subvec % 0 2) rows)) (zipmap expected (repeat 1))))))

(defn- checked-counts [file assigned canonical]
  (let [rows (mapv (fn [line]
                     (let [[kind owner value :as row] (str/split line #"\t" -1)]
                       (artifacts/require! (and (= 3 (count row)) (re-matches #"[0-9]+" value))
                                           "invalid verified axiom declaration count")
                       [kind owner (parse-long value)]))
                   (str/split-lines (slurp (fs/file file))))]
    (artifacts/require! (complete-counts? rows assigned canonical) "axiom audit omitted or duplicated requested owners")
    rows))

(defn- run-worker!
  [{:keys [root supervisor worker-env replay-env compiler binding]} directory
   assigned canonical support candidates sources]
  (let [request (fs/path directory "request.json")
        result (fs/path directory "result")
        source-scan (fs/path directory "sources.json")
        assignment {:assigned assigned :canonical canonical :support support :sources (str source-scan)
                    :result (str result) :report false
                    :completedPrefixes source-policy/completed-imports}]
    (spit (fs/file request) (json/generate-string assignment) :encoding "UTF-8")
    (spit (fs/file source-scan) (json/generate-string {:modules sources}) :encoding "UTF-8")
    (checked! root supervisor 300 worker-env [compiler "-DwarningAsError=true" "--run" (fs/path root worker) request] nil)
    (let [counts (checked-counts result assigned canonical)
          claims (read-json (suffix result ".attribution.json"))
          seen (mapv #(get % "owner") claims)]
      (artifacts/require! (and (vector? claims) (unique? seen)) "invalid or duplicated source attribution request")
      (doseq [[index claim] (map-indexed vector claims)]
        (let [module (get claim "owner")
              source (sources module)
              input (candidates module)]
          (artifacts/require! (and input (= (get claim "sha256") (get source "sha256"))
                                   (= (get claim "path") (get source "path")))
                              "source attribution request differs from the checked source")
          (replay! binding root supervisor replay-env compiler input claim (fs/path directory (str index)))))
      {:counts counts :source-attributed (vec (sort seen))})))

(declare inventory)

(defn- subset
  ([graph roots] (subset graph roots true))
  ([graph roots trim-maps?]
   (let [modules (:modules graph)
         selected (loop [todo roots, selected (transient #{})]
                    (if-let [name (peek todo)]
                      (if (contains? selected name)
                        (recur (pop todo) selected)
                        (let [todo' (reduce (fn [acc [dep _]]
                                              (if (contains? selected dep) acc (conj acc dep)))
                                            (pop todo)
                                            (:imports (modules name)))]
                          (recur todo' (conj! selected name))))
                      (persistent! selected)))
         order (filterv selected (:order graph))]
     (if trim-maps?
       (assoc graph :roots roots :modules (select-keys modules selected)
              :owners (select-keys (:owners graph) (set (map first selected)))
              :order order)
       (assoc graph :roots roots :order order)))))

(defn- prepare!
  [{:keys [root supervisor input-cache source-scan canonical assigned manifest isolate-path] :as opts}]
  (let [pin-cache (atom {})
        ldd-cache (atom {})
        candidate-cache (atom {})
        binding {:cache input-cache :files (atom {}) :pin-cache pin-cache :ldd-cache ldd-cache}
        _ (doseq [file tools] (pin! binding (fs/path root file) false :provenance))
        _ (doseq [file (remove nil? [supervisor source-scan manifest isolate-path])]
            (pin! binding file false :provenance))
        assigned (if manifest (inventory manifest) assigned)
        isolate (if isolate-path (inventory isolate-path) [])
        _ (pin! binding (fs/path root policy-path) false)
        policy (read-json (fs/path root policy-path))
        sources (source-scan/verify-manifest (read-json source-scan))
        _ (artifacts/require! (and (or (seq assigned) canonical) (unique? assigned))
                              "axiom audit requires distinct project owners or a canonical request")
        canonical (if canonical (vec (get policy "canonical")) [])
        support (vec (get policy "support"))
        _ (artifacts/require! (and (seq support) (apply distinct? support) (every? (set support) canonical)
                                   (every? sources (into assigned canonical)))
                              "axiom assignment or policy includes an owner outside the checked project inventory")
        replay-env (strip-launcher-env (into {} (System/getenv)))
        prefix (get replay-env "LEAN_SYSROOT")
        _ (artifacts/require! (and (seq prefix) (seq (get replay-env "LEAN_PATH"))) "missing checked Lake environment")
        worker-env (assoc (select-keys replay-env ["LEAN_PATH" "LEAN_SYSROOT"]) "PATH" "/usr/bin:/bin" "LC_ALL" "C.UTF-8")
        compiler (guard-compiler! binding (fs/path prefix "bin/lean"))
        _ (doseq [file ["/etc/ld.so.cache" "/etc/ld.so.preload"]] (pin! binding file true))
        _ (runtime-inputs! binding root supervisor worker-env compiler)
        search (conj (vec (str/split (get worker-env "LEAN_PATH") #":" -1)) (str (fs/path prefix "lib/lean")))
        scope (mapv artifacts/module-name (distinct (concat assigned support)))
        driver-names (into #{worker} (when (some #(seq (get % "candidates")) (vals sources)) [observer]))
        driver-roots (mapv artifacts/module-name (distinct (mapcat #(driver-imports root %) (sort driver-names))))
        snapshot (artifacts/graph! input-cache search (vec (distinct (concat scope driver-roots))))
        graph (subset snapshot scope)
        driver-graph (subset snapshot driver-roots)
        driver-ir-files (vec (for [name (:order driver-graph), part [".ir.sig" ".ir"]]
                               (replace-olean (get-in driver-graph [:modules name :parts 0 0]) part)))
        any-candidates? (boolean (some #(seq (get % "candidates")) (vals sources)))
        graph-ir-files (if any-candidates?
                         (vec (for [name (:order graph), part [".ir.sig" ".ir"]]
                                (replace-olean (get-in graph [:modules name :parts 0 0]) part)))
                         [])
        all-ir-files (vec (distinct (concat driver-ir-files graph-ir-files)))
        _ (workers! (int (max 1 (min (resources/cpus) 32))) all-ir-files
                    #(observe-and-hash! input-cache pin-cache % true))
        _ (doseq [file driver-ir-files] (pin! binding file true))
        graph-ir-by-mod (if any-candidates?
                          (let [pc @pin-cache
                                modules (:modules graph)]
                            (into {}
                              (map (fn [name]
                                     (let [main (ffirst (:parts (modules name)))
                                           sig-file (replace-olean main ".ir.sig")
                                           ir-file (replace-olean main ".ir")]
                                       [name [[sig-file (:digest (get pc sig-file))]
                                              [ir-file (:digest (get pc ir-file))]]])))
                              (:order graph)))
                          {})
        rules {:completed-import-prefixes source-policy/completed-imports
               :forbidden (vec (sort source-policy/forbidden))
               :named-declarations (vec (sort source-policy/named-declarations))
               :resource-options (vec (sort source-policy/resource-options))}
        driver-fingerprints (mapv #(get-in driver-graph [:modules % :fingerprint]) (:roots driver-graph))
        worker-env-digest (artifacts/digest worker-env)
        replay-env-digest (artifacts/digest replay-env)]
    (assoc opts :worker-env worker-env :replay-env replay-env :compiler compiler :inputs @(:files binding)
           :pin-cache pin-cache :ldd-cache ldd-cache :candidate-cache candidate-cache
           :graph-ir-by-mod graph-ir-by-mod
           :rules rules :driver-fingerprints driver-fingerprints
           :worker-env-digest worker-env-digest :replay-env-digest replay-env-digest
           :driver-graph driver-graph :snapshot snapshot
           :graph graph :sources sources :canonical canonical :support support
           :assigned assigned :isolate isolate)))

(defn- file-rows [observations role]
  (vec (sort-by first (keep (fn [[file {:keys [digest roles]}]]
                             (when (roles role) [file digest])) observations))))

(defn- previous-input
  "Read current keys or derive the same key from a retained pass of the initial receipt format."
  [prior input observations root]
  (when (map? prior)
    (if (contains? prior :rules)
      prior
      (let [rows (:files prior)
            policy (str (fs/path root source-policy-owner))
            policy-digest (get-in observations [policy :digest])]
        (when (and (= schema (:schema prior)) (vector? rows)
                   (every? #(and (vector? %) (= 2 (count %)) (string? (first %))) rows)
                   (unique? (map first rows)) (string? policy-digest)
                   (= policy-digest (get (into {} rows) policy)))
          ;; Initial receipts bound these rule values through the exact lexical policy source.
          (assoc prior :rules (:rules input)
                       :files (filterv (fn [[path]]
                                         (let [roles (get-in observations [path :roles])]
                                           (or (nil? roles) (roles :evidence)))) rows)))))))

(defn- execution-provenance [observations]
  {:files (file-rows observations :provenance)
   :babashka (System/getProperty "babashka.version")
   :settings (mapv (fn [name] [name (System/getenv name)]) scheduler-variables)})

(defn- cached-candidate!
  [{:keys [root build-dir input-cache compiler pin-cache ldd-cache candidate-cache]} graph name source]
  (or (when candidate-cache (get @candidate-cache name))
      (let [local-binding {:cache input-cache :files (atom {}) :pin-cache pin-cache :ldd-cache ldd-cache}
            input (source-inputs! local-binding graph root build-dir name source)
            recipe (original-recipe! local-binding compiler input)
            entry {:input (assoc input :recipe recipe) :files @(:files local-binding)}]
        (when candidate-cache (swap! candidate-cache assoc name entry))
        entry)))

(defn- audit-group!
  [{:keys [root input-cache inputs pin-cache ldd-cache graph-ir-by-mod sources support
           rules driver-fingerprints worker-env-digest replay-env-digest
           driver-graph supervisor replay-env reuse-only defer-verify? worker-semaphore jobserver] :as context}
   graph assigned canonical output]
  (let [binding {:cache input-cache :files (atom inputs) :pin-cache pin-cache :ldd-cache ldd-cache}
        source-rows (into {} (keep (fn [name]
                                    (let [text (artifacts/spelling name)]
                                      (when-let [row (sources text)] [text row])))) (:order graph))
        need-sources? (some #(seq (get % "candidates")) (vals source-rows))
        ir-evidence (if need-sources?
                      (let [acc (transient {})]
                        (doseq [name (:order graph)
                                [file digest] (get graph-ir-by-mod name)]
                          (assoc! acc file digest))
                        (persistent! acc))
                      {})
        candidates (into {}
                        (keep (fn [[name source]]
                                (when (some #(= "mathematics" (get % "kind")) (get source "candidates"))
                                  (let [{:keys [input files]} (cached-candidate! context graph name source)]
                                    (swap! (:files binding)
                                           (fn [m]
                                             (reduce-kv
                                               (fn [acc file entry]
                                                 (if-let [existing (get acc file)]
                                                   (assoc acc file (update existing :roles into (:roles entry)))
                                                   (assoc acc file entry)))
                                               m files)))
                                    [name input]))))
                        source-rows)
        _ (doseq [[provider env] (set (mapcat (fn [{:keys [providers recipe]}]
                                               (map #(vector % (merge replay-env recipe)) providers))
                                             (vals candidates)))]
            (runtime-inputs! binding root supervisor env provider))
        binding-files @(:files binding)
        evidence-map (reduce-kv (fn [acc file {:keys [digest roles]}]
                                  (if (roles :evidence) (assoc acc file digest) acc))
                                ir-evidence binding-files)
        evidence-rows (vec (sort-by first evidence-map))
        input {:schema schema :scope (mapv #(get-in graph [:modules % :fingerprint]) (:roots graph))
               :drivers driver-fingerprints
               :assigned assigned :canonical canonical :sources (artifacts/digest source-rows)
               :rules rules
               :worker-env worker-env-digest
               :replay-env (when (seq candidates) replay-env-digest)
               :search (:search-dirs graph)
               :files evidence-rows}
        previous (artifacts/read-receipt output)
        context (assoc context :binding binding)
        validate! (fn []
                    (verify-files! binding)
                    (when (seq ir-evidence)
                      (let [pc @pin-cache]
                        (workers! (int (max 1 (min (resources/cpus) 32))) (keys ir-evidence)
                                  (fn [file]
                                    (let [obs (:observation (get pc file))]
                                      (artifacts/require! (= obs (artifacts/observe file))
                                                          (str "input changed during axiom audit: " file)))))))
                    (let [observed (-> (subset graph (:roots graph) true)
                                       (update :modules merge (:modules driver-graph))
                                       (update :owners merge (:owners driver-graph)))]
                      (artifacts/verify! observed)))]
    (if (and (= input (previous-input (:input previous) input binding-files root))
             (complete-counts? (:counts previous) assigned canonical)
             (vector? (:source-attributed previous)) (unique? (:source-attributed previous))
             (every? candidates (:source-attributed previous)))
      (do (when-not defer-verify? (validate!)) {:record previous :reused true})
      (do (artifacts/require! (not reuse-only)
                              (str "no current axiom pass for " (if (seq canonical) "canonical owners"
                                                                   (str/join ", " assigned))))
          (when worker-semaphore (.acquire ^Semaphore worker-semaphore))
          (try
            (jobserver/with-slot jobserver
              (fn []
                (fs/create-dirs (fs/parent output))
                (let [directory (fs/create-temp-dir {:dir (fs/parent output) :prefix "axiom-audit-"})]
                  (try
                    (let [result (assoc (run-worker! context directory assigned canonical support candidates source-rows)
                                        :input input
                                        :provenance (execution-provenance @(:files binding)))]
                      (if defer-verify?
                        {:record result :reused false :pending-receipt output}
                        (do (artifacts/write-receipt! output result validate!)
                            {:record result :reused false})))
                    (finally (fs/delete-tree directory))))))
            (finally
              (when worker-semaphore (.release ^Semaphore worker-semaphore))))))))

(defn- isolated-importers
  "Keep each independently linked main and every module importing it in a separate environment."
  [{:keys [order modules]} entrypoints]
  (reduce (fn [isolated name]
            (if (some #(isolated (first %)) (:imports (modules name)))
              (conj isolated name)
              isolated))
          (set (map artifacts/module-name entrypoints)) order))

(defn- scope-groups [{:keys [graph assigned canonical isolate]}]
  (let [isolated (isolated-importers graph isolate)
        {separate true ordinary false} (group-by #(boolean (isolated (artifacts/module-name %))) assigned)]
    (into (if (seq canonical) [[[] canonical]] [])
          (concat (map #(vector (vec %) []) (partition-all 256 ordinary))
                  (map #(vector [%] []) separate)))))

(defn- worker-budget []
  (let [processors (resources/cpus)
        fallback (* 5 resources/gib)
        available (or (resources/available-memory) fallback)
        memory (quot (max 0 (- available (quot resources/gib 2))) (* 4 resources/gib))]
    (artifacts/require! (pos? memory) "insufficient memory headroom for axiom audit")
    (int (min (resources/axiom-jobs processors available) memory))))

(defn- parse-shard [text]
  (let [[_ k n] (re-matches #"([0-9]+)/([0-9]+)" (str text))
        index (when k (parse-long k))
        total (when n (parse-long n))]
    (artifacts/require! (and index total (pos? total) (<= 1 index total))
                        (str "invalid --shard specification (expected K/N with 1 <= K <= N): " text))
    [index total]))

(defn- make-progress [steps total]
  (when (and steps (pos? steps))
    (let [done (AtomicInteger. 0)
          emitted (AtomicInteger. 0)
          bucket-fresh (atom false)
          last-mark (atom (System/nanoTime))
          lock (Object.)
          emit-up-to! (fn [target]
                        (locking lock
                          (loop []
                            (let [next (inc (.get emitted))]
                              (when (<= next target)
                                (.set emitted next)
                                (let [now (System/nanoTime)
                                      prev @last-mark
                                      _ (reset! last-mark now)
                                      elapsed-ms (quot (- now prev) 1000000)
                                      reused? (not (first (reset-vals! bucket-fresh false)))
                                      payload (cond-> {"id" (str next) "ok" true "reused" reused?}
                                                (and (not reused?) (pos? elapsed-ms))
                                                (assoc "elapsedMs" elapsed-ms))]
                                  (println (str "@@PROGRESS " (json/generate-string payload)))
                                  (flush))
                                (recur))))))]
      {:tick! (fn [reused?]
                (when-not reused? (reset! bucket-fresh true))
                (let [n (.incrementAndGet done)
                      limit (max 0 (dec steps))
                      target (if (pos? total) (min limit (quot (* n steps) total)) limit)]
                  (emit-up-to! target)))
       :finish! (fn [] (emit-up-to! steps))})))

(defn audit!
  "Check requested project and canonical owners and publish only complete bound passes."
  [{:keys [output manifest shard jobs quiet progress] :as opts}]
  (let [js (jobserver/open)]
    (try
      (let [{:keys [graph snapshot pin-cache assigned canonical support input-cache] :as context} (assoc (prepare! opts) :jobserver js)]
        (if-not manifest
          (:record (audit-group! context graph assigned canonical output))
          (let [groups (scope-groups context)
                budget (if jobs (min (worker-budget) jobs) (worker-budget))
                semaphore (Semaphore. (int (max 1 budget)))
                group-context (assoc context :defer-verify? true :worker-semaphore semaphore)
            tracker (when-not shard (make-progress progress (count groups)))
            check! (fn [[assigned canonical :as scope]]
                     (let [roots (vec (distinct (concat assigned support)))
                           current (subset graph (mapv artifacts/module-name roots) false)
                           receipt (fs/path input-cache "axiom-groups" (str (artifacts/digest scope) ".json"))
                           outcome (audit-group! group-context current assigned canonical receipt)]
                       (when tracker ((:tick! tracker) (boolean (:reused outcome))))
                       outcome))
            run-groups! (fn [selected]
                          (let [parallelism (int (max 1 (min (resources/cpus) (max 4 budget) 16)))]
                            (workers! parallelism selected check!)))
            validate-all! (fn []
                            (verify-files! {:files pin-cache})
                            (artifacts/verify! snapshot))
            commit-group-receipts! (fn [checked]
                                     (let [pending (filterv :pending-receipt checked)]
                                       (when (seq pending)
                                         (workers! (int (max 1 (min (resources/cpus) 16))) pending
                                                   (fn [{:keys [pending-receipt record]}]
                                                     (artifacts/write-receipt! pending-receipt record))))))]
        (if shard
          (let [[k n] shard
                selected (vec (keep-indexed (fn [idx group] (when (= (dec k) (mod idx n)) group)) groups))
                checked (run-groups! selected)
                results (mapv :record checked)
                summary {:schema schema :shard [k n] :total-groups (count groups)
                         :groups (mapv artifacts/digest results)}]
            (validate-all!)
            (commit-group-receipts! checked)
            (when-not (= summary (artifacts/read-receipt output))
              (artifacts/write-receipt! output summary))
            (when-not quiet
              (println (str "Axiom shard " k "/" n ": verified " (count selected) " of " (count groups) " groups."))))
          (let [checked (run-groups! groups)
                results (mapv :record checked)
                reused-count (count (filter :reused checked))
                counts (into [] (mapcat :counts) results)
                _ (artifacts/require! (complete-counts? counts assigned canonical)
                                      "axiom jobs omitted or duplicated requested owners")
                summary {:schema schema :counts counts :assigned assigned :canonical canonical
                         :groups (mapv artifacts/digest results)}]
            (validate-all!)
            (commit-group-receipts! checked)
            (when-not (= summary (artifacts/read-receipt output))
              (artifacts/write-receipt! output summary))
            (when tracker ((:finish! tracker)))
            (when-not quiet
              (println (str "Verified " (count assigned) " axiom owners across " (count groups)
                            " groups (" reused-count " reused)."))))))))
      (finally
        (jobserver/close! js)))))

(defn- inventory [path]
  (let [rows (str/split-lines (slurp (fs/file path) :encoding "UTF-8"))]
    (artifacts/require! (and (seq rows) (every? seq rows) (unique? rows)) (str "invalid scope inventory: " path))
    (mapv #(do (artifacts/module-name %) %) rows)))

(defn -main [& args]
  (try
    (let [{:keys [opts args]}
          (cli/parse-args args {:spec {:source-scan {:require true} :output {:require true}
                                      :supervisor {:require true} :root {:default "."}
                                      :build-dir {} :input-cache {} :canonical {:coerce :boolean}
                                      :reuse-only {:coerce :boolean}
                                      :quiet {:coerce :boolean}
                                      :progress {:coerce :int}
                                      :shard {:coerce :string} :jobs {:coerce :int}
                                      :manifest {} :isolate {}}})
          root (fs/real-path (:root opts))
          paths #(fs/absolutize (fs/path %))
          manifest (some-> (:manifest opts) paths)
          isolate-path (some-> (:isolate opts) paths)
          shard (some-> (:shard opts) parse-shard)
          jobs (:jobs opts)
          _ (artifacts/require! (or (nil? manifest) (empty? args)) "cannot combine manifest and explicit owners")
          _ (artifacts/require! (or (nil? shard) (some? manifest)) "--shard requires --manifest")
          _ (artifacts/require! (not (and shard (:reuse-only opts))) "cannot combine --shard and --reuse-only")
          _ (artifacts/require! (or (nil? jobs) (pos? jobs)) "--jobs must be a positive integer")]
      (audit! (assoc opts :root root :assigned (vec args) :manifest manifest :isolate-path isolate-path
                     :shard shard :jobs jobs
                     :source-scan (paths (:source-scan opts)) :output (paths (:output opts))
                     :supervisor (paths (:supervisor opts))
                     :build-dir (paths (or (:build-dir opts) (fs/path root ".lake/build")))
                     :input-cache (paths (or (:input-cache opts) (fs/path root ".lake/verification/input"))))))
    (catch Exception error
      (binding [*out* *err*] (println "Purelib axiom audit failed:" (ex-message error)))
      (System/exit 1))
    (finally (shutdown-agents))))
