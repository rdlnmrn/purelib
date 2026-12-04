(ns purelib.artifacts.inputs
  "Compiled-input discovery and complete versioned Merkle binding."
  (:require [clojure.data.json :as json] [purelib.artifacts.bytes :as b]
            [purelib.artifacts.names :as names] [purelib.artifacts.imports :as imports]
            [purelib.artifacts.module-data :as data]
            [purelib.artifacts.typed :as t] [purelib.compiled-graph :as graph]
            [purelib.resources :as resources])
  (:import [java.nio ByteBuffer ByteOrder] [java.nio.charset StandardCharsets]
           [java.nio.file Files] [java.security MessageDigest]
           [java.util ArrayList HashMap HashSet HexFormat]
           [java.util.concurrent Callable Executors ExecutionException TimeUnit]))

(set! *warn-on-reflection* true)

(defn frame-hash
  "Hash UTF-8 fields with explicit little-endian byte lengths and a versioned domain."
  [fields]
  (let [digest (MessageDigest/getInstance "SHA-256") buffer (doto (ByteBuffer/allocate 4) (.order ByteOrder/LITTLE_ENDIAN))]
    (doseq [field fields]
      (let [data (.getBytes ^String field StandardCharsets/UTF_8)]
        (.clear buffer) (.putInt buffer (alength data)) (.update digest (.array buffer)) (.update digest data)))
    (.formatHex (HexFormat/of) (.digest digest))))

(defn input-imports
  ([module] (input-imports module []))
  ([^purelib.artifacts.imports.Module module extra]
  (let [^purelib.artifacts.typed.Decoder decoder (.-decoder module) parts (.-parts decoder)
        pool (.-names ^purelib.artifacts.typed.Store (.-store decoder)) found (HashMap.)]
    (doseq [region (concat (.-roots module) extra)]
      (let [{:keys [isModule imports]} (imports/import-header module region)]
        (b/require! (or (= isModule (.-modern module))
                        (.endsWith (str (.-path ^purelib.artifacts.bytes.Region region)) ".ir.sig"))
                    "modern/legacy part disagreement")
        (doseq [[pointer _] imports]
          (let [name (imports/import-name parts pool pointer)
                id (.-payload ^purelib.artifacts.names.Value name)]
            (b/require! (seq (names/parts name)) "anonymous module")
            (if-some [old (.get found id)] (b/require! (= old name) "inconsistent computed name hash")
              (.put found id name))))))
    (mapv names/render (sort names/quick-compare (.values found))))))

(defn keys-for-nodes
  "Bind proof and optional IR keys in one bottom-up walk, preserving both hash domains."
  [nodes roots include-ir?]
  (let [completed (HashMap.) active (HashSet.)]
    (doseq [root roots]
      (loop [tasks [[root false]]]
        (when (seq tasks)
          (let [[name finish?] (peek tasks) tasks (pop tasks) node (get nodes name)]
            (b/require! node (str "missing compiled input dependency: " name))
            (if (.containsKey completed name) (recur tasks)
              (if finish?
                (let [parts (into [name (str (count (:parts node)))]
                                  (mapcat (fn [r] [(:path r) (:sha256 r) (str (:bytes r))]) (:parts node)))
                      ir-parts (:ir-parts node)
                      ir-fields (if (seq ir-parts)
                                  (into [] (mapcat (fn [{:keys [path sha256 bytes]}] [path sha256 (str bytes)])) ir-parts)
                                  ["legacy-no-separate-IR"])
                      keys (mapv (fn [index domain]
                                   (frame-hash
                                     (into (cond-> (into [domain] parts) (= index 1) (into ir-fields))
                                           (into [(str (count (:imports node)))]
                                                 (mapcat #(vector % (nth (.get completed %) index)) (:imports node))))))
                                 (range) (cond-> ["purelib-compiled-proof-inputs-v1"] include-ir? (conj "purelib-compiled-inputs-v1")))]
                  (.put completed name keys) (.remove active name) (recur tasks))
                (do (b/require! (.add active name) "cyclic compiled input imports")
                    (recur (into (conj tasks [name true]) (map #(vector % false) (reverse (:imports node))))))))))))
    {:metadata_keys (mapv #(vector % (first (.get completed %))) roots)
     :keys (when include-ir? (mapv #(vector % (second (.get completed %))) roots))}))

(defn pin [^purelib.artifacts.bytes.Region region]
  {:path (str (.-path region)) :bytes (.-size region) :sha256 (.-sha region)})

(defn- rebind-module [cache store ^purelib.artifacts.imports.Module module]
  (let [parts (b/parts)
        roots (ArrayList. ^java.util.Collection (mapv #(b/attach-region! parts (b/retained-region cache %)) (.-roots module)))]
    (purelib.artifacts.imports.Module.
      (.-name module) (.-path module) (t/decoder parts store) roots (.-modern module)
      (HashMap.) (HashMap.) (HashMap.))))

(defn- load-module-entry [context _search name include-ir? ir-imports? contexts? packages retained-context?]
  (let [^purelib.artifacts.imports.Module module (imports/load! context name false)
        _ (when (and contexts? (= 1 (.size ^ArrayList (.-roots module))))
            (run! (fn [suffix]
                    (.add ^ArrayList (.-roots module)
                          (b/add-region! (.-parts ^purelib.artifacts.typed.Decoder (.-decoder module))
                                         (:cache context) (str (.-path module) suffix))))
                  [".server" ".private"]))
        parts (mapv pin (.-roots module))
        path (.-path module)
        ir-path (str (subs path 0 (- (count path) 6)) ".ir")
        ir-module (when (and include-ir? (Files/exists (b/path ir-path) b/no-links))
                    (when retained-context? (imports/load! context name true)))
        ir-parts (when (and include-ir? (Files/exists (b/path ir-path) b/no-links))
                   (if retained-context?
                     (vec (.-roots ^purelib.artifacts.imports.Module ir-module))
                     (imports/open-interpreter-parts (:cache context) ir-path)))
        _ (when ir-imports?
            (run! #(b/attach-region! (.-parts ^purelib.artifacts.typed.Decoder (.-decoder module)) %) ir-parts))
        dependencies (input-imports module (when ir-imports? ir-parts))]
    (b/require! (or (not include-ir?) (seq ir-parts) (not (.-modern module)))
                (str "missing compiled interpreter input: " ir-path))
    {:name name :module module :ir-module ir-module :parts parts :ir-parts ir-parts
     :ir-path ir-path :dependencies dependencies
     :package-value (when (contains? packages name)
                      (data/package-value module (.get ^ArrayList (.-roots module) 0)))
     :context-value (when contexts? (data/complete-context module ir-parts))}))

(defn execute
  ([request] (execute request nil))
  ([request retained-context]
  (let [started (System/nanoTime) roots (mapv #(names/render-parts (names/parse %)) (get request "modules")) search (get request "search")
        _ (b/require! (and (vector? roots) (seq roots) (= (count roots) (count (set roots)))) "empty or duplicate compiled input roots")
        include-ir? (not= "inventory" (get request "mode"))
        contexts? (get request "contexts") packages (set (map #(names/render-parts (names/parse %)) (get request "packages" [])))
        ir-imports? (or contexts? (true? (get request "ir_imports")))
        _ (b/require! (and (every? (set roots) packages) (or (not ir-imports?) include-ir?)
                           (or (nil? (get request "ir_imports")) (boolean? (get request "ir_imports")))) "invalid compiler metadata scope")
        contexts (ArrayList.) package-values (HashMap.)
        context (or retained-context (imports/context search))
        _ (b/require! (= (mapv str (:search context)) (mapv #(str (b/path %)) search)) "compiled preparation context has a different search path")
        seen (HashSet.) rows (ArrayList.) regions (ArrayList.)
        parallel-workers (if (and (nil? (:open-region context)) (not (:frozen-inputs context)))
                           (min 16
                                (max 1 (int (resources/cpus)))
                                (max 1 (int (quot (.maxMemory (Runtime/getRuntime)) (* 256 1024 1024)))))
                           1)
        executor (when (> parallel-workers 1) (Executors/newFixedThreadPool parallel-workers))
        local-context (fn []
                        (imports/->Context (:search context) (b/page-cache (* 256 1024))
                                           (t/store names/shared-pool) (HashMap.) (HashMap.)))]
    (try
      (loop [frontier (vec (filter #(.add seen %) roots)) nodes {}]
        (if (empty? frontier)
          (let [{keys :keys metadata :metadata_keys} (keys-for-nodes nodes roots include-ir?)
                shared (mapv #(names/render-parts (names/parse %)) (get request "shared" []))
                _ (b/require! (and (vector? shared) (= (count shared) (count (set shared)))
                                   (every? (set roots) shared)) "invalid shared audit input roots")
                by-name (into {} keys)
                common (when (seq shared) (frame-hash (into ["purelib-shared-audit-inputs-v1"]
                                                          (mapcat #(vector % (get by-name %)) shared))))
                cache-keys (if common (mapv (fn [[name key]] [name (frame-hash ["purelib-audit-worker-input-v1" key common])]) keys) keys)]
            (run! b/verify! regions)
            (cond-> {:schema "purelib-compiled-inputs-v1"
             :inventory {:schema 1 :roots roots :modules (vec rows)}
             :inputs (vec (sort-by :path (map #(cond-> (pin %) (get request "signatures") (assoc :signature (data/signature %))) regions)))
             :keys keys :metadata_keys metadata :cache_keys cache-keys
             :absent_ir (when include-ir? (vec (sort (keep (fn [[_ node]] (when (empty? (:ir-parts node)) (:ir-path node))) nodes))))
             :hashed_bytes (reduce + 0 (map #(.-size ^purelib.artifacts.bytes.Region %) regions))
             :seconds (/ (- (System/nanoTime) started) 1e9)}
              (seq packages) (assoc :packages (into {} package-values))
              contexts? (assoc :contexts (vec contexts))
              (get request "groups") (assoc :groups (mapv #(data/scope-inventory (vec rows) (mapv (fn [name] (names/render-parts (names/parse name))) %)) (get request "groups")))))
          (let [use-pool? (and executor (> (count frontier) 4))
                entries (if use-pool?
                          (let [existing-mods ^HashMap (:modules context)
                                futures (mapv (fn [name]
                                                (if (.containsKey existing-mods name)
                                                  [:sync name]
                                                  [:async (.submit executor
                                                            ^Callable (fn []
                                                                        (let [lctx (local-context)]
                                                                          (try
                                                                            (load-module-entry lctx search name
                                                                                               include-ir? ir-imports? contexts?
                                                                                               packages (boolean retained-context))
                                                                            (finally
                                                                              (.clear ^java.util.LinkedHashMap (.-pages ^purelib.artifacts.bytes.PageCache (:cache lctx))))))))]))
                                              frontier)]
                            (mapv (fn [[kind item]]
                                    (if (= kind :sync)
                                      (load-module-entry context search item include-ir? ir-imports? contexts? packages (boolean retained-context))
                                      (try
                                        (let [entry (.get ^java.util.concurrent.Future item)]
                                          (if retained-context
                                            (let [rebound (rebind-module (:cache context) (:store context) (:module entry))
                                                  rebound-ir (when-let [im (:ir-module entry)]
                                                               (rebind-module (:cache context) (:store context) im))]
                                              (.put ^HashMap (:modules context) (:name entry) rebound)
                                              (when rebound-ir (.put ^HashMap (:ir context) (:name entry) rebound-ir))
                                              (assoc entry :module rebound :ir-module rebound-ir
                                                     :ir-parts (if rebound-ir (vec (.-roots ^purelib.artifacts.imports.Module rebound-ir))
                                                                   (mapv #(b/retained-region (:cache context) %) (:ir-parts entry)))))
                                            entry))
                                        (catch ExecutionException error (throw (.getCause error))))))
                                  futures))
                          (mapv #(load-module-entry context search % include-ir? ir-imports? contexts? packages (boolean retained-context))
                                frontier))
                next-frontier (transient [])
                next-nodes
                (reduce (fn [acc {:keys [name module parts ir-parts ir-path dependencies package-value context-value]}]
                          (run! (fn [dep] (when (.add seen dep) (conj! next-frontier dep))) dependencies)
                          (.addAll regions (.-roots ^purelib.artifacts.imports.Module module))
                          (when (seq ir-parts) (.addAll regions ir-parts))
                          (.add rows {:name name :imports dependencies :files (mapv :path parts)
                                      :interpreter_files (mapv #(:path (pin %)) ir-parts)})
                          (when (contains? packages name) (.put package-values name package-value))
                          (when contexts? (.add contexts context-value))
                          (assoc acc name {:parts parts :ir-parts (mapv pin ir-parts) :ir-path ir-path :imports dependencies}))
                        nodes entries)]
            (recur (persistent! next-frontier) next-nodes))))
      (finally
        (when executor
          (.shutdownNow executor)
          (.awaitTermination executor 15 TimeUnit/SECONDS)))))))

(defn -main [& arguments]
  (try
    (let [options (if (and (= 2 (count arguments)) (not (.startsWith ^String (first arguments) "--")))
                    {"--input" (first arguments) "--output" (second arguments)} (apply hash-map arguments))
          _ (b/require! (and (options "--input") (options "--output")
                             (every? #{"--input" "--output" "--hold-after-query-ms"} (keys options)))
                        "expected input request and output response paths")
          result (execute (json/read-str (slurp (options "--input"))))]
      (graph/write-result (options "--output") result)
      (when-some [hold (options "--hold-after-query-ms")]
        (System/gc) (Thread/sleep (Long/parseLong hold)) (java.lang.ref.Reference/reachabilityFence result)))
    (catch java.nio.file.NoSuchFileException error
      (binding [*out* *err*] (println "missing compiled input:" (.getMessage error))) (System/exit 1))
    (catch Throwable error
      (binding [*out* *err*] (println (.getMessage error))) (System/exit 1))))
