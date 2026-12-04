(ns purelib.source.authored-names
  "Source-bound authored owner and visibility-tag names, without elaboration claims."
  (:require [clojure.string :as str] [purelib.source.facts :as facts] [purelib.source.text :as s]
            [purelib.source.lex :as lex] [purelib.source.editor :as editor]
            [purelib.artifacts.names :as names] [purelib.artifacts.bytes :as b]))

(set! *warn-on-reflection* true)

(def project-roots #{"Purelib" "TestPurelib" "papers" "formalisations" "scripts"})
(defn parsed [name] (try (names/parse name) (catch Exception _ nil)))
(defn components [name]
  (let [parts (parsed name)] (b/require! (seq parts) (str "unsupported Lean name: " (pr-str name))) (mapv second (filter #(= 1 (first %)) parts))))
(defn underscore-owners [parts] (filterv #(str/starts-with? % "_") parts))
(def namespace-pattern (s/pattern (str "\\s*namespace\\s+(" (.pattern lex/name-pattern) ")")))
(defn inspect-source [path value]
  (let [analysis (facts/prepare value) text (:text analysis) data @(:inventory analysis)
        owners (into []
                 (keep (fn [declaration]
                         (let [name (:name declaration)
                               parts (if (= (:name_start declaration) (:name_end declaration))
                                       (let [dot (s/rfind name "." (s/length name))] (if (neg? dot) [] (components (s/sub name 0 dot))))
                                       (let [parts (components name)] (if (#{"structure" "class" "inductive" "class inductive"} (:kind declaration)) parts (vec (butlast parts)))))
                               bad (underscore-owners parts)]
                           (when (seq bad) {:kind "declaration" :name name :line (:line declaration) :components bad}))))
                 (:declarations data))
        owners (into owners
                 (keep-indexed (fn [index line]
                                 (when-let [match (s/match namespace-pattern line)]
                                   (let [name (s/group match 1) bad (underscore-owners (components name))]
                                     (when (seq bad) {:kind "namespace" :name name :line (inc index) :components bad}))))
                               (s/lines (:code (meta data)))))
        references (into []
                     (keep (fn [token]
                             (when-let [parsed (when (and (= "ident" (:kind token)) (str/includes? (:text token) "_")) (seq (parsed (:text token))))]
                               (let [parts (mapv second (filter #(= 1 (first %)) parsed)) suffixes (filterv #(str/ends-with? % "_public") parts)
                                     project (if (= "_root_" (first parts)) (subvec parts 1) parts)
                                     bad (if (project-roots (first project)) (underscore-owners (butlast project)) [])]
                                 (when (or (seq suffixes) (seq bad))
                                   {:name (:text token) :line (s/line-number text (:start token)) :start (:start token) :end (:end token)
                                    :suffix_components suffixes :owner_components bad})))))
                     (:tokens analysis))]
    {:path path :source_sha256 (editor/sha text) :declarations (count (:declarations data)) :owners owners :references references}))
