(ns purelib.source.audit
  "Resolve source policy under the invocation's complete retained mathematical and execution scope."
  (:require [clojure.string :as str]
            [purelib.artifacts.bytes :as b]
            [purelib.artifacts.imports :as imports]
            [purelib.artifacts.names :as names]
            [purelib.artifacts.observations :as obs]
            [purelib.nanoda.planning :as planning]
            [purelib.source.catalog :as catalog]
            [purelib.source.checks :as checks]
            [purelib.source.commands :as commands]
            [purelib.source.observer :as observer]
            [purelib.source.policy :as policy]
            [purelib.source.retained :as retained])
  (:import [java.nio.file Path]
           [java.util HashMap LinkedHashMap]))

(set! *warn-on-reflection* true)

(defn scan!
  "Scan original project owners from the exact compiled import inventory."
  [{:keys [root] :as session} project graph]
  (let [paths (mapv (fn [module] (.resolve ^Path root (str (str/replace module "." "/") ".lean")))
                    (filter #(contains? graph %) project))]
    (into {} (map (fn [[filename candidates]]
                   [(catalog/module-name (catalog/label root filename)) {:path filename :candidates candidates}]))
          (checks/candidate-sources! session paths))))

(defn- failures [filename diagnostics]
  (b/require! (empty? diagnostics)
              (str/join "\n" (map (fn [[line message]] (str filename ":" line ": " message)) diagnostics))))

(defn- declared [env module]
  (let [^HashMap owners (:owners env) ^LinkedHashMap by-name (:by-name env)
        artifact (get-in env [:state module :module])]
    (b/require! artifact (str "missing retained source-policy owner: " module))
    (into {}
          (keep (fn [[name _ _]] (when (= module (.get owners name)) [name (.get by-name name)])))
          (imports/entries artifact true))))

(defn check!
  "Check candidate-bearing sources in the worker's selected proof and import scope."
  [session checked prepared scans {:keys [env metadata requests modules]}]
  (let [explicit (set modules) ^HashMap owners (:owners env)]
    (doseq [[owner {:keys [path candidates]}] scans
            :when (contains? (:state env) owner)]
      (let [owned-roots (planning/importers (:graph prepared) [owner])
            roots (into [] (comp (filter #(owned-roots (:module %))) (map :name)) requests)]
        (when (or (explicit owner) (seq roots))
          (failures path (policy/engineering-diagnostics candidates))
          (let [rewrites (mapcat #(obs/rewrite-proofs metadata %) (filter owned-roots (:order env)))
                {:keys [complete? retained name reason]} (retained/uses env roots rewrites)
                selected? (set roots)
                retained-owners (when complete? (into #{} (keep #(.get owners %)) retained))
                relevant? (or (explicit owner) (not complete?) (retained-owners owner))]
            (when relevant?
              (when-not complete?
                (throw (ex-info (str path ": incomplete retained source-role coverage for " (names/render name) " (" reason ")") {})))
              (let [original (declared env owner)
                    retained-completed? (some policy/completed-owner? retained-owners)
                    candidates (if retained-completed? candidates (remove #(= :import (:kind %)) candidates))
                    commands (when (some #(= :mathematics (:kind %)) candidates)
                               (observer/replay! (:root session) checked prepared owner (catalog/read! session path)
                                                 path (into #{} (map (comp names/render key)) original)))
                    omitted (into #{} (keep (fn [[name ref]]
                                              (when (and ref (not (retained name)) (not (selected? name))
                                                         (or (not (explicit owner)) (not (obs/audit-root? env metadata name ref))))
                                                (names/render name)))) original)]
                (failures path (commands/violations candidates commands omitted))))))))))
