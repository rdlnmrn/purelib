(ns purelib.nanoda.planning
  "One shared ordinary graph, with standalone owners and all their importers isolated."
  (:require [clojure.string :as str] [purelib.artifacts.bytes :as b]
            [purelib.artifacts.names :as names] [purelib.kernel.inputs :as inputs]))

(set! *warn-on-reflection* true)

(defn entrypoints [config]
  (set (for [kind ["lean_lib" "lean_exe"] target (get config kind [])
             name (cond-> (get target "roots" []) (contains? target "root") (conj (get target "root")))
             :when (or (= kind "lean_exe") (str/starts-with? name "scripts."))] name)))
(defn closure [graph roots]
  (loop [pending (vec roots) seen #{}]
    (if (empty? pending) seen
      (let [name (peek pending) pending (pop pending)]
        (if (seen name) (recur pending seen)
          (let [dependencies (get graph name)]
            (b/require! (some? dependencies) (str "missing compiled group dependency: " name))
            (recur (into pending dependencies) (conj seen name))))))))
(defn importers [graph roots]
  (let [reverse (reduce-kv (fn [reverse name dependencies]
                             (reduce (fn [reverse dependency]
                                       (b/require! (contains? graph dependency) (str "missing compiled import inventory: " name " -> " dependency))
                                       (update reverse dependency conj name)) reverse dependencies))
                           (zipmap (keys graph) (repeat [])) graph)]
    (closure reverse (filter #(contains? graph %) roots))))
(defn modules! [modules]
  (b/require! (and (vector? modules) (seq modules) (every? #(and (string? %) (seq %)) modules)
                   (= (count modules) (count (set modules)))) "empty or duplicate selected modules") modules)
(defn- nodes [record]
  (let [rows (get-in record ["inventory" "modules"]) indexed (into {} (map #(vector (get % "name") %) rows))]
    (b/require! (and (= 2 (get record "schema")) (= 1 (get-in record ["inventory" "schema"])) (vector? rows)
                     (every? (fn [row] (and (map? row) (string? (get row "name")) (seq (get row "name"))
                                            (vector? (get row "imports")) (every? #(and (string? %) (seq %)) (get row "imports"))
                                            (vector? (get row "files")) (seq (get row "files"))
                                            (every? #(and (string? %) (seq %)) (get row "files")))) rows))
                "invalid compiled input inventory")
    (b/require! (= (count rows) (count indexed)) "duplicate compiled inventory module") indexed))
(defn canonical-path [path] (.getCanonicalPath (.toFile (b/path path))))

(defrecord ^{:doc "Validated immutable import graph, transport data and shared canonical path sets."}
  Inventory [record nodes graph node-paths ir-paths canonical])

(defn index
  "Validate one immutable compiled inventory and retain its graph and canonical paths."
  [record]
  (let [nodes (nodes record) graph (update-vals nodes #(get % "imports"))
        ir-paths (update-vals nodes #(canonical-path (inputs/interpreter-path (first (get % "files")))))
        node-paths (into {} (map (fn [[name node]]
                                  (let [proof (set (map canonical-path (get node "files"))) ir (get ir-paths name)
                                        interpreter (if (contains? node "interpreter_files")
                                                      (let [saved (get node "interpreter_files")]
                                                        (b/require! (vector? saved) "invalid interpreter part inventory")
                                                        (let [body (inputs/interpreter-path (first (get node "files")))
                                                              signature (b/path (str body ".sig"))
                                                              selectors (mapv b/path saved)]
                                                          (b/require! (if (= 3 (count proof))
                                                                        (or (= [body] selectors) (= [signature body] selectors))
                                                                        (or (empty? selectors) (= [body] selectors)))
                                                                      "incomplete or mixed interpreter part inventory")
                                                          (mapv canonical-path selectors)))
                                                      (when (or (= 3 (count proof)) (contains? (get record "files") ir))
                                                        [ir]))
                                        paths (into proof interpreter)]
                                    (b/require! (every? #(contains? (get record "files") %) paths)
                                                "group compiled input binding omits emitted artifacts")
                                    [name paths])) nodes))
        canonical (update-in record ["inventory" "modules"]
                             #(vec (sort-by (fn [node] (get node "name")) names/string-compare %)))]
    (->Inventory record nodes graph node-paths ir-paths canonical)))

(defn scope
  "Select an immutable group view, sharing its validated nodes, graph and canonical paths."
  [inventory modules]
  (b/require! (instance? Inventory inventory) "expected an indexed compiled inventory")
  (modules! modules)
  (let [record (:record inventory) reached (closure (:graph inventory) modules)
        nodes (select-keys (:nodes inventory) reached)
        selected (mapv nodes (sort names/string-compare reached))
        node-paths (select-keys (:node-paths inventory) reached)
        ir-paths (select-keys (:ir-paths inventory) reached)
        paths (reduce into #{} (vals node-paths))
        scoped (cond-> {"schema" (get record "schema") "selected_modules" modules
                        "inventory" {"schema" 1 "roots" modules "modules" selected}
                        "files" (select-keys (get record "files") paths)}
                 (contains? record "absent_ir")
                 (assoc "absent_ir" (vec (sort names/string-compare (filter (set (vals ir-paths)) (get record "absent_ir")))))
                 (contains? record "resolutions")
                 (assoc "resolutions" (into {} (map (fn [name]
                                                      (b/require! (contains? (get record "resolutions") name) (str "missing compiled resolution: " name))
                                                      [name (get-in record ["resolutions" name])]) reached))))]
    (->Inventory scoped nodes (select-keys (:graph inventory) reached) node-paths ir-paths scoped)))

(defn canonical-record
  "Return the retained canonical transport value without rebuilding its validated inventory."
  [inventory]
  (b/require! (instance? Inventory inventory) "expected an indexed compiled inventory")
  (:canonical inventory))
