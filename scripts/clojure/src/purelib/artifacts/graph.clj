(ns purelib.artifacts.graph
  "Compiled axiom queries over retained artifact references in the same JVM."
  (:require [purelib.artifacts.names :as names] [purelib.artifacts.typed]
            [purelib.artifacts.observations :as obs]
            [purelib.audit-graph :as audit] [purelib.compiled-graph :as graph])
  (:import [java.util ArrayList BitSet HashMap LinkedHashMap]))

(set! *warn-on-reflection* true)

(defn build-graph
  "Project reachable records from the selected environment.

  With tables, preserve Lean's imported summaries for diagnostic queries.
  Without tables, follow the complete retained logical dependencies."
  [env tables queries projections]
  (let [values (ArrayList.) positions (HashMap.) owners (ArrayList.) chunks (ArrayList.)
        cached (ArrayList.) flags (BitSet.) references (BitSet.)
        pool (.-names ^purelib.artifacts.typed.Store (:store (:context env)))
        dependencies (if tables
                       #(:dependencies (obs/project % pool false))
                       (obs/logical-dependency-reader pool))]
    (letfn [(index! [name]
              (if-some [id (.get positions name)] id
                (let [id (.size values)] (.put positions name id) (.add values name) id)))]
      (let [roots (int-array (map index! queries))]
        (loop [cursor 0 total 0]
          (if (< cursor (.size values))
            (let [name (.get values cursor) ref (.get ^LinkedHashMap (:by-name env) name)
                  entry (when tables (obs/persisted-axioms env tables name))
                  deps (if (and (nil? entry) ref)
                         (if-some [old (.get ^HashMap projections name)]
                           old
                           (let [deps (dependencies ref)]
                             (.put ^HashMap projections name deps)
                             deps))
                         [])]
              (.add owners (.get ^HashMap (:owners env) name))
              (.add chunks (int-array (map index! deps)))
              (.add cached (when (some? entry) (int-array (map index! entry))))
              (when ref (.set references cursor))
              (when (= 0 (:kind ref)) (.set flags cursor))
              (recur (inc cursor) (+ total (count deps))))
            (assoc (graph/compact-graph
                     {:names (vec values) :owners (vec owners) :owner-ids (int-array (range (.size values)))
                      :chunks chunks :row-order (int-array (range (.size values))) :roots roots
                      :axiom-flags flags :edge-count total})
                   :cached (vec cached) :reference-flags references)))))))

(defn service
  "Memoize answers and projected edges across root and dirty-trace queries.

  Supply tables for imported-summary queries, or nil for a retained audit."
  [env tables]
  {:env env :tables tables :answers (HashMap.) :projections (HashMap.)})

(defn closures [service queries]
  (let [^HashMap answers (:answers service)
        missing (vec (distinct (remove #(.containsKey answers %) queries)))]
    (when (seq missing)
      (let [g (build-graph (:env service) (:tables service) missing (:projections service))]
        (if (and (nil? (:tables service)) (.isEmpty ^BitSet (:axiom-flags g)))
          (doseq [name (:names g)] (.put answers name []))
          (let [g (audit/summarize g)]
            (doseq [node (range (count (:names g)))]
              (let [name (nth (:names g) node) entry (nth (:cached g) node)]
                (.put answers name (if (some? entry) (mapv #(nth (:names g) %) entry)
                                       (vec (sort names/compare (graph/query g node)))))))))))
    (mapv #(.get answers %) queries)))
