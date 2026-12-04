(ns purelib.toml
  "Parse complete TOML 1.0 configurations into persistent maps and vectors."
  (:require [clojure.string :as str] [purelib.artifacts.bytes :as b])
  (:import [org.tomlj Toml TomlTable TomlArray]))

(set! *warn-on-reflection* true)

(defn persistent-value [value]
  (cond (instance? TomlTable value) (into {} (map (fn [[key value]] [key (persistent-value value)]) (.toMap ^TomlTable value)))
        (instance? TomlArray value) (mapv persistent-value (.toList ^TomlArray value))
        :else value))
(defn parse [source]
  (let [result (Toml/parse ^String source)]
    (b/require! (empty? (.errors result)) (str "invalid TOML: " (str/join "; " (.errors result))))
    (persistent-value result)))
(defn build-configuration
  "Retain all build settings while separating the package's publication version."
  [source]
  (dissoc (parse source) "version"))
