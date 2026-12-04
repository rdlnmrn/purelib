(ns purelib.runtime
  "Phase-specific producer identities over the actual bound JVM, jars and required source closure."
  (:require [clojure.java.io :as io] [clojure.string :as str] [purelib.artifacts.bytes :as b]
            [purelib.kernel.inputs :as inputs] [purelib.json :as j])
  (:import [java.io PushbackReader StringReader] [java.nio.file Paths]))

(set! *warn-on-reflection* true)

(defn libraries [prefix spec]
  (let [join #(symbol (str (when prefix (str prefix ".")) %))]
    (cond (symbol? spec) [(join spec)]
          (and (vector? spec) (symbol? (first spec))) [(join (first spec))]
          (and (seq? spec) (symbol? (first spec))) (mapcat #(libraries (join (first spec)) %) (rest spec))
          :else (throw (ex-info "unsupported required-library specification" {:spec spec})))))
(defn required [text]
  (with-open [reader (PushbackReader. (StringReader. text))]
    (let [form (binding [*read-eval* false *data-readers* {}] (read {:eof nil :read-cond :allow :features #{:clj}} reader))]
      (b/require! (and (seq? form) (= 'ns (first form))) "producer source must start with a namespace declaration")
      (vec (mapcat #(mapcat (partial libraries nil) (rest %)) (filter #(and (seq? %) (#{:require :use} (first %))) (rest form)))))))
(defn source [namespace]
  (some #(io/resource (str (-> (str namespace) (str/replace "." "/") (str/replace "-" "_")) %)) [".clj" ".cljc"]))
(defn source-paths [binding roots]
  (loop [pending (conj (vec roots) 'purelib.runtime) seen #{} paths #{}]
    (if (empty? pending) paths
      (let [namespace (peek pending) pending (pop pending)]
        (if (seen namespace) (recur pending seen paths)
          (let [^java.net.URL resource (source namespace)]
            (b/require! resource (str "missing producer namespace: " namespace))
            (if-not (= "file" (.getProtocol resource)) (recur pending (conj seen namespace) paths)
              (let [path (Paths/get (.toURI resource)) key (str path)]
                (b/require! (contains? (:rows @binding) key) (str "producer source is outside bound runtime: " path))
                (inputs/verify-signatures! binding [key])
                (let [dependencies (required (b/read-text path))]
                  (inputs/verify-signatures! binding [key])
                  (recur (into pending dependencies) (conj seen namespace) (conj paths key)))))))))))
(defn phase-key
  "Keep unrelated source namespaces out of a phase identity; retain complete runtime byte bindings."
  [binding roots]
  (let [sources (source-paths binding roots)
        files (into (sorted-map)
                (for [row (inputs/rows binding)
                      :when (or (sources (:path row))
                                (some #(#{"host-runtime" "host-native-library"} %) (:roles row)))]
                  [(:path row) (:sha256 row)]))]
    (j/digest {:schema "purelib-phase-runtime-v1" :namespaces (mapv str roots) :files files})))
