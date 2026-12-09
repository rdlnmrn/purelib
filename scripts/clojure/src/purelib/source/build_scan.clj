(ns purelib.source.build-scan
  "Prepare one checked source manifest for the Lake module jobs."
  (:refer-clojure :exclude [run!])
  (:require [clojure.data.json :as json] [clojure.java.io :as io] [clojure.string :as str] [clojure.walk :as walk]
            [purelib.file-input :as file] [purelib.source.census :as census] [purelib.source.scan :as scan]
            [purelib.source.surfaces :as surfaces] [purelib.validation :refer [require!]])
  (:import [java.io FileOutputStream]
           [java.nio.charset StandardCharsets]
           [java.nio.file Files Path StandardCopyOption]
           [java.util.concurrent Callable Executors Future]))

(set! *warn-on-reflection* true)

(def schema 1)
(def implementation
  ["file_input.clj" "unicode.clj" "validation.clj"
   "source/build_scan.clj" "source/census.clj" "source/scan.clj" "source/text.clj" "source/lex.clj"
   "source/facts.clj" "source/inventory.clj" "source/policy.clj"
   "source/namespace_prefixes.clj" "source/structure_limits.clj" "source/surfaces.clj"])

(defn- encode [value]
  (json/write-str (walk/postwalk (fn [value] (if (map? value) (into (sorted-map) value) value)) value)
                  :escape-unicode false :escape-slash false :escape-js-separators false))

(defn- digest [value] (file/sha256-text (encode value)))

(defn- observe [filename]
  (dissoc (file/observe! filename) :bytes))

(defn- text [observation] (file/utf8 (:bytes observation)))

(defn verify-manifest
  "Validate the source observation schema and exact module map digest."
  [{:strs [modules modules_sha256] version "schema"}]
  (require! (and (= version schema) (map? modules) (= modules_sha256 (digest modules)))
            "source manifest schema or module map digest mismatch")
  modules)

(defn- read-previous [output checker]
  (try
    (let [previous (json/read-str (text (file/observe! output)))]
      (when (= (get previous "checker") checker)
        (assoc previous "modules" (verify-manifest previous))))
    (catch Exception _ nil)))

(defn- diagnostics [path candidates findings size-findings]
  (-> (mapv (fn [{:keys [line message]}] (str path ":" line ": " message))
            (filter #(= :engineering (:kind %)) candidates))
      (into (map (fn [{:keys [prefix uses lines examples]}]
                   (str path ":" (:line (first examples)) ": repeated namespace " prefix
                        " (" uses " uses on " (count lines) " lines)")) findings))
      (into (map (fn [{:keys [line message]}] (str path ":" line ": " message)) size-findings))))

(defn- source-row [root previous filename]
  (let [{:keys [path signature sha256] :as observation} (file/observe! filename)
        label (census/label root path) name (census/module-name label) old (get previous name)]
    (if (and (= (get old "path") label) (= (get old "sha256") sha256))
      [name old path signature false]
      (let [{:keys [imports candidates namespace structure-limits]}
            (try (scan/analyze label (text observation) sha256)
                 (catch Exception error
                   (throw (ex-info (str label ": " (ex-message error)) {} error))))
            findings (:prefixes namespace)]
        [name {"path" label "sha256" sha256 "imports" imports
               "candidates" (mapv #(update % :kind clojure.core/name) candidates)
               "namespace" findings "violations" (diagnostics label candidates findings structure-limits)}
         path signature true]))))

(defn- current-census [root config inventory]
  (let [paths (census/discover-active root config true)]
    (when inventory
      (let [observed (set (map #(census/label root %) paths))]
        (require! (= inventory observed)
                  (str "Lake source census disagrees with package. Missing "
                       (pr-str (sort (remove inventory observed))) ", unexpected "
                       (pr-str (sort (remove observed inventory)))))))
    paths))

(defn- scan-rows [root previous paths]
  (let [workers (min 32 (.. Runtime getRuntime availableProcessors))
        scan #(source-row root previous %)]
    (if (or (< (count paths) 64) (= workers 1))
      (mapv scan paths)
      (let [pool (Executors/newFixedThreadPool workers)]
        (try
          (let [jobs (mapv (fn [paths] (.submit pool ^Callable #(mapv scan paths))) (partition-all 16 paths))]
            (into [] cat (map (fn [^Future job] (.get job)) jobs)))
          (finally (.shutdownNow pool)))))))

(defn- glob-directories [^Path root config]
  (mapv (fn [relative] (Files/isDirectory (.resolve root ^String relative) file/no-links))
        (surfaces/glob-directories config)))

(defn- check-surfaces! [root config modules]
  (let [active (set (keys modules))
        graph (into {} (map (fn [[name row]] [name (surfaces/dependencies active (get row "imports"))])) modules)
        public-graph (into {} (map (fn [[name row]] [name (surfaces/public-dependencies active (get row "imports"))])) modules)]
    (surfaces/check config graph public-graph root)))

(defn- encode-manifest [checker surface-key modules]
  (let [body (encode modules)
        header (encode {"schema" schema "checker" checker "surface_key" surface-key
                        "modules_sha256" (file/sha256-text body)})]
    (str (subs header 0 (dec (count header))) ",\"modules\":" body "}\n")))

(defn- publish! [^Path output manifest check-inputs!]
  (let [parent (.getParent output)
        _ (Files/createDirectories parent (make-array java.nio.file.attribute.FileAttribute 0))
        temporary (Files/createTempFile parent "source-scan-" ".json"
                    (make-array java.nio.file.attribute.FileAttribute 0))]
    (try
      (with-open [stream (FileOutputStream. (.toFile temporary))]
        (.write stream (.getBytes ^String manifest StandardCharsets/UTF_8))
        (.force (.getChannel stream) true))
      (check-inputs!)
      (Files/move temporary output (into-array java.nio.file.CopyOption
                                     [StandardCopyOption/ATOMIC_MOVE StandardCopyOption/REPLACE_EXISTING]))
      (finally (Files/deleteIfExists temporary)))))

(defn- inventory-paths [observation]
  (when observation
    (let [paths (str/split-lines (text observation)) selected (set paths)]
      (require! (and (seq paths) (not (selected "")) (= (count selected) (count paths)))
                "Lake source census must be nonempty and contain distinct paths")
      selected)))

(defn run!
  "Check the complete surface graph and atomically retain shared per-module facts."
  [{:keys [root config inventory output]}]
  (let [root (file/path root)
        output (file/path output)
        configuration (file/observe! config)
        inventory-file (when inventory (file/observe! inventory))
        config (json/read-str (text configuration))
        inventory (inventory-paths inventory-file)
        helpers (mapv (fn [name]
                        (let [resource (io/resource (str "purelib/" name))]
                          (require! (and resource (= "file" (.getProtocol resource)))
                                    (str "missing source checker implementation: " name))
                          (observe (io/file resource))))
                      implementation)
        checker (digest [(System/getProperty "babashka.version") (System/getProperty "java.version")
                         (mapv :sha256 helpers)])
        previous (read-previous output checker)
        old-modules (get previous "modules")
        paths (current-census root config inventory)
        glob-present (glob-directories root config)
        surface-key (digest [(:sha256 configuration) glob-present])
        rows (scan-rows root old-modules paths)
        modules (into (sorted-map) (map (fn [[name row]] [name row])) rows)
        rescanned (filterv peek rows)
        observation-inputs (cond-> (conj helpers configuration) inventory-file (conj inventory-file))
        static-inputs (map (juxt :path :signature) observation-inputs)
        bound (into (vec static-inputs) (map (fn [[_ _ path signature]] [path signature])) rows)]
    (when-not (and (= surface-key (get previous "surface_key"))
                   (= (seq (keys modules)) (seq (sort (keys old-modules))))
                   (every? (fn [[name row]] (= (get row "imports") (get-in old-modules [name "imports"])))
                           rescanned))
      (check-surfaces! root config modules))
    (publish! output (encode-manifest checker surface-key modules)
      (fn []
        (require! (= paths (current-census root config inventory)) "package source census changed during the scan")
        (require! (= glob-present (glob-directories root config)) "Lake source glob directories changed during the scan")
        (doseq [[path signature] bound]
          (require! (= signature (file/signature path)) (str "input changed during the scan: " path)))))
    {:modules (count modules) :rescanned (count rescanned)}))

(defn -main [& arguments]
  (try
    (let [allowed {"--root" :root "--config" :config "--inventory" :inventory "--output" :output}
          options (reduce (fn [options [option value]]
                            (let [key (allowed option)]
                              (require! (and key value (not (contains? options key))) (str "invalid source scan option: " option))
                              (assoc options key value))) {} (partition-all 2 arguments))]
      (require! (and (:config options) (:output options))
                "source scan needs --config FILE --output FILE [--inventory FILE] [--root DIR]")
      (let [{:keys [modules rescanned]} (run! (merge {:root "."} options))]
        (println (str "Purelib source surfaces cover " modules " modules (" rescanned " rescanned)"))))
    (catch Exception error
      (binding [*out* *err*] (println (str "Purelib source check failed: " (ex-message error))))
      (System/exit 1))))
