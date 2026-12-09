(ns purelib.testing.compiled-audit
  "Real checked compiler emissions and authoritative audit requests with separate fixture outputs."
  (:require [clojure.string :as str] [purelib.testing :as t] [purelib.artifacts.bytes :as b]
            [purelib.testing.sdk :as sdk] [purelib.json :as j]
            [purelib.artifacts.audit :as audit] [purelib.artifacts.imports :as imports]
            [purelib.artifacts.inputs :as inputs]
            [purelib.compiled-graph :as graph] [purelib.profiling.build :as build])
  (:import [java.nio.file Files Path]
           [java.util.concurrent Callable Executors ExecutionException TimeUnit]))

(set! *warn-on-reflection* true)

(defonce ^:private compiler-cache (atom nil))
(defonce ^:private region-cache (atom {}))

(defn- file-id [^Path path]
  (when (Files/exists path b/no-links) (mapv str (b/identity-of path))))

(defn- compiler-cache-key [^Path project env]
  (let [^String prefix (or (not-empty (get env "CCL_CORE_PREFIX")) ".lake/core-toolchain")
        prefix-path (.resolve project prefix)]
    [(str project)
     (get env "CCL_CORE_PREFIX")
     (get env "LEAN_SYSROOT")
     (get env "PATH")
     (get env "ELAN_HOME")
     (file-id (.resolve project "scripts/toolchain/config.json"))
     (file-id (.resolve prefix-path "CORE-PREFIX.json"))]))

(defn preselect-compiler!
  "Select the checked SDK and Lake environment once and write a verifiable cache file for workers."
  [project env target-path]
  (let [project (b/path project)
        cache-key (compiler-cache-key project env)
        selected (build/select-sdk! project env)
        environment (build/lake-environment! project selected)
        record {"key" cache-key
                "guard" (str (:guard selected))
                "lake" (str (:lake selected))
                "environment" environment
                "lake_id" (file-id (b/path (:lake selected)))
                "lean_id" (file-id (b/path (str (:guard selected) "/bin/lean")))}]
    (j/write-file! (b/path target-path) record false)
    (str target-path)))

(defn load-preselected-compiler!
  "Seed the worker-local compiler cache from the controller's verified selection file."
  [source-path]
  (when (and source-path (nil? @compiler-cache))
    (try
      (let [{:strs [key guard lake environment lake_id lean_id]} (j/read-file (b/path source-path))]
        (when (and (vector? key) (string? guard) (string? lake) (map? environment))
          (reset! compiler-cache {:key key
                                  :selected {:guard guard :lake lake}
                                  :environment environment
                                  :lake-id lake_id
                                  :lean-id lean_id})))
      (catch Exception _ nil))))

(defn select-compiler! [project env]
  (let [cache-key (compiler-cache-key project env)
        cached @compiler-cache]
    (if (and cached
             (= cache-key (:key cached))
             (= (:lake-id cached) (file-id (b/path (:lake (:selected cached)))))
             (= (:lean-id cached) (file-id (b/path (str (:guard (:selected cached)) "/bin/lean")))))
      cached
      (let [selected (build/select-sdk! project env)
            environment (build/lake-environment! project selected)
            entry {:key cache-key :selected selected :environment environment
                   :lake-id (file-id (b/path (:lake selected)))
                   :lean-id (file-id (b/path (str (:guard selected) "/bin/lean")))}]
        (reset! compiler-cache entry)
        entry))))

(defn- cached-open-region [^Path objects]
  (let [objects-prefix (str (.toRealPath objects b/no-links) "/")]
    (fn [cache filename]
      (let [file (.toRealPath (b/path filename) b/no-links)
            key (str file)]
        (if (str/starts-with? key objects-prefix)
          (b/open-region cache filename)
          (if-let [saved (get @region-cache key)]
            (try
              (b/retained-region cache saved)
              (catch Exception _
                (let [fresh (b/open-region cache filename)]
                  (swap! region-cache assoc key fresh)
                  fresh)))
            (let [fresh (b/open-region cache filename)]
              (swap! region-cache assoc key fresh)
              fresh)))))))

(defn with-compiler! [f]
  (let [project (t/root)
        {:keys [selected environment]} (select-compiler! project (sdk/environment))]
    (t/with-temp [root "compiled-audit-"]
      (let [source (.resolve root "source") objects (.resolve root "objects")
            _ (Files/createDirectories objects (make-array java.nio.file.attribute.FileAttribute 0))
            search (vec (distinct (concat [(str objects)] (str/split (get environment "LEAN_PATH") #":")
                                          [(str (:guard selected) "/lib/lean")])))
            environment (assoc environment "LEAN_PATH" (str/join ":" search))]
        (binding [imports/*default-open-region* (cached-open-region objects)]
          (f {:root root :source source :objects objects :search search :environment environment
              :lean (str (:guard selected) "/bin/lean") :serial (volatile! 0)}))))))

(defn compile! [{:keys [source objects lean environment]} module text]
  (let [^Path objects objects
        stem (str/replace module "." "/") file (t/put! source (str stem ".lean") text)
        output (.resolve objects (str stem ".olean"))]
    (Files/createDirectories (.getParent output) (make-array java.nio.file.attribute.FileAttribute 0))
    (t/exec! [lean "-E" "warning" "-DgenInjectivity=false" (str "--root=" source) "-o" output file]
             {:environment (assoc environment "LEAN_NUM_THREADS" "1") :timeout-ms 120000}) output))

(defn compile-all!
  "Compile independent fixture modules concurrently using a bounded pool that shuts down cleanly."
  [compiler specs]
  (let [specs (vec specs)
        n (count specs)]
    (if (<= n 1)
      (mapv (fn [[module text]] (compile! compiler module text)) specs)
      (let [pool (Executors/newFixedThreadPool (min 4 n))]
        (try
          (let [futures (mapv (fn [[module text]]
                                (let [^Callable task (bound-fn [] (compile! compiler module text))]
                                  (.submit pool task)))
                              specs)]
            (mapv (fn [^java.util.concurrent.Future fut]
                    (try (.get fut)
                         (catch ExecutionException e (throw (.getCause e)))))
                  futures))
          (finally
            (.shutdownNow pool)
            (.awaitTermination pool 15 TimeUnit/SECONDS)))))))

(defn audit! [{:keys [root objects search serial]} modules & [{:keys [ir canonical policy imports assigned]}]]
  (let [^Path root root
        path (.resolve root (str "audit-" (vswap! serial inc) ".tsv"))
        request {"project" modules "assigned" (or assigned modules) "canonical" (boolean canonical) "result" (str path)
                 "search" search "imports" imports "report_ir_only" (boolean ir)}
        context (assoc (imports/context search) :open-region (cached-open-region objects))
        result (audit/check request (or policy audit/policy) context)
        rows (into [] (comp (remove str/blank?) (map graph/parse-json))
                   (str/split-lines (b/read-text (b/path (str path ".closures.jsonl")))))]
    {:result result :rows rows :path path}))

(defn keys! [{:keys [search]} modules] (inputs/execute {"modules" modules "search" search}))

(def modules ["ModuleVerification.Explicit" "ModuleVerification.Facade" "ModuleVerification.Legacy"])

(defn module-fixtures! [data]
  (doseq [module modules]
    (compile! data module
      (str/replace (b/read-text (.resolve (t/root) (str "scripts/test/fixtures/module_verification/" (last (str/split module #"\.")) ".lean")))
                   "propext Iff.rfl" "rfl")))
  data)

(defn replace-explicit! [{:keys [source] :as data} before after]
  (let [^Path source source
        file (.resolve source "ModuleVerification/Explicit.lean") text (b/read-text file)]
    (b/require! (str/includes? text before) "fixture replacement must change its intended source")
    (compile! data (first modules) (str/replace text before after))))
