(ns purelib.artifacts.preparation
  "Shared complete-header preparation, bound artifact bytes and retained import routes."
  (:require [purelib.artifacts.bytes :as b] [purelib.artifacts.names :as names]
            [purelib.artifacts.imports :as imports] [purelib.artifacts.inputs :as compiled]
            [purelib.jvm :as jvm] [purelib.kernel.inputs :as inputs]
            [purelib.nanoda.planning :as planning])
  (:import [java.nio.file Path]
           [java.util.concurrent Callable ConcurrentHashMap ExecutionException ExecutorService Future]))

(set! *warn-on-reflection* true)

(defn canonical ^Path [path] (.toRealPath (b/path path) b/no-links))
(defn- observe-compiled!
  "Observe every proof and IR header once; consumers reuse this exact context and byte binding."
  [binding modules search]
  (let [roots (vec modules) search (mapv #(.normalize (b/path %)) search)
        context (imports/context (mapv str search))
        prepared (compiled/execute {"modules" roots "search" (mapv str search) "mode" "audit" "ir_imports" true} context)
        _ (b/require! (= roots (get-in prepared [:inventory :roots])) "compiled roots must use canonical module names")
        graph (into {} (map #(vector (:name %) %) (get-in prepared [:inventory :modules])))
        regions (vals (into {} (map #(vector (str (.-path ^purelib.artifacts.bytes.Region %)) %) (imports/regions context))))
        _ (run! #(inputs/adopt-region! binding % "compiled-input") regions)
        _ (run! #(inputs/observe! binding % "absent-interpreter-input" false) (:absent_ir prepared))
        canonical-by-path (into {} (map (fn [^purelib.artifacts.bytes.Region region]
                                          [(str (.-path region)) (str (canonical (.-path region)))]))
                                regions)
        resolutions (into {} (map (fn [[name node]]
                                    (let [p (first (:files node))]
                                      [name (or (get canonical-by-path p) (str (canonical p)))])))
                          graph)
        files (into {} (map (fn [^purelib.artifacts.bytes.Region region]
                              [(get canonical-by-path (str (.-path region))) (.-sha region)]))
                    regions)
        record {"schema" 2 "selected_modules" roots
                "inventory" {"schema" 1 "roots" roots
                             "modules" (mapv (fn [node] {"name" (:name node) "imports" (:imports node) "files" (:files node)
                                                       "interpreter_files" (:interpreter_files node)})
                                             (get-in prepared [:inventory :modules]))}
                "files" files "resolutions" resolutions
                "absent_ir" (vec (sort (map #(.getCanonicalPath (.toFile (b/path %))) (:absent_ir prepared))))}]
    {:binding binding :context context :search search :roots roots :graph graph :artifact-inputs record :inventory (planning/index record) :compiled-response prepared
     :node-inputs (into {} (map (fn [[name node]] [name (into (set (:files node)) (:interpreter_files node))]) graph))
     :package-routes (into {} (map (fn [[name _]] [(second (first (names/parse name))) {:module name :canonical (get resolutions name)}]) graph))
     :resolutions resolutions}))
(defn compiled!
  "Observe complete compiled headers, retaining independent decoder state for each consumer."
  [binding modules search]
  (observe-compiled! binding modules search))
(defn verify-packages!
  "Check first-prefix routing once per package; file incarnations retain the individual routes."
  [{:keys [search package-routes]}]
  (doseq [[package {module :module expected :canonical}] package-routes]
    (b/require! (= expected (try (str (canonical (imports/find-olean search module)))
                                (catch java.nio.file.NoSuchFileException _ nil)))
                (str "compiled package resolution changed: " package))))
(defn verify-resolutions! [{:keys [context resolutions]}]
  (let [search (:search context)
        pkg-cache (ConcurrentHashMap.)
        items (vec resolutions)
        n (count items)
        check-one! (fn [[module expected]]
                     (b/require! (= expected (str (canonical (imports/find-olean search pkg-cache module))))
                                 (str "compiled module resolution changed: " module)))
        threads (int (min 32 (max 1 (.availableProcessors (Runtime/getRuntime))) n))]
    (if (or (<= threads 1) (< n 256))
      (run! check-one! items)
      (let [chunk-size (long (max 1 (quot (+ n threads -1) threads)))
            chunks (mapv #(subvec items % (min n (+ % chunk-size))) (range 0 n chunk-size))]
        (jvm/with-worker-pool! (count chunks) 30
          (fn [^ExecutorService pool]
            (let [futures (mapv #(.submit pool ^Callable (fn [] (run! check-one! %))) chunks)]
              (doseq [^Future fut futures]
                (try (.get fut)
                     (catch ExecutionException e (throw (or (.getCause e) e))))))))))))
(defn verify! [prepared]
  (verify-packages! prepared)
  (if (get-in prepared [:context :frozen-inputs])
    (inputs/verify-signatures! (:binding prepared))
    (inputs/verify! (:binding prepared))))
