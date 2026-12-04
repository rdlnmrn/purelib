(ns purelib.lint.request
  "Lake command selection, complete default lint scopes and ordered provider requests."
  (:require [clojure.string :as str] [purelib.artifacts.bytes :as b]
            [purelib.artifacts.names :as names] [purelib.source.catalog :as catalog]))

(set! *warn-on-reflection* true)

(def global-values #{"-d" "--dir" "-f" "--file" "-K" "--config" "--log-level" "--fail-level"})
(def lint-values #{"--linters" "--lint-only"})
(def plain-globals #{"--wfail" "--no-build" "--quiet" "-q" "--verbose" "-v" "--no-ansi" "--ansi"
                     "--rehash" "--old" "--offline" "--keep-going"})
(defn valid-name? [value] (try (boolean (seq (names/parse value))) (catch Exception _ false)))
(defn alternate? [arg]
  (or (#{"-d" "--dir" "-f" "--file"} arg) (str/starts-with? arg "--dir=") (str/starts-with? arg "--file=")))
(defn global-index [args providers?]
  (loop [index 0]
    (when (< index (count args))
      (let [arg (nth args index)]
        (cond (or (#{"--" "--help" "-h" "--version"} arg) (alternate? arg) (and providers? (= arg "--no-build"))) nil
              (global-values arg) (recur (+ index 2))
              (str/starts-with? arg "-") (recur (inc index))
              :else index)))))
(defn expand
  "Expand only lint's absent module list; preserve alternate and explicit Lake requests."
  [args discover]
  (let [args (vec args) command (global-index args false)]
    (if-not (and command (= "lint" (nth args command))) args
      (loop [index (inc command)]
        (if (or (= index (count args)) (= "--" (nth args index)))
          (let [modules (vec (discover))]
            (b/require! (and (seq modules) (every? valid-name? modules)) "default lint requires a nonempty valid project module inventory")
            (b/require! (= (count modules) (count (set modules))) "default lint inventory contains duplicate modules")
            (into (into (subvec args 0 index) modules) (subvec args index)))
          (let [arg (nth args index)]
            (cond (#{"--help" "-h"} arg) args
                  (lint-values arg) (if (= (inc index) (count args)) args (recur (+ index 2)))
                  (str/starts-with? arg "-") (recur (inc index))
                  :else args)))))))
(defn build-options [args]
  (let [args (vec args) command (global-index args true)]
    (when (and command (#{"build" "lint"} (nth args command)) (not-any? #{"--help" "-h"} (subvec args (inc command))))
      (subvec args 0 command))))
(defn inside? [root cwd] (.startsWith (b/path cwd) (b/path root)))
(defn plain-request [root cwd args config]
  (let [args (vec args)]
    (when (and (inside? root cwd) (true? (get config "builtinLint"))
               (let [driver (get config "lintDriver")] (not (if (string? driver) (seq driver) driver))))
      (let [index (count (take-while plain-globals args)) modules (subvec args (min (count args) (inc index)))]
        (when (and (< index (count args)) (= "lint" (nth args index)) (seq modules)
                   (= (count modules) (count (set modules)))
                   (every? #(and (valid-name? %) (not (str/starts-with? % "-")) (not (str/includes? % "/"))) modules))
          [(subvec args 0 index) modules])))))
(defn provider-commands [root cwd lake args config]
  (let [options (build-options args)]
    (if (and (inside? root cwd) (some? options))
      (mapv #(into (into [lake] options) ["build" %]) (into (get config "dynlibs" []) (get config "plugins" []))) [])))
(defn project-modules [session]
  (mapv #(catalog/module-name (catalog/label (:root session) %)) (catalog/scope! session :active [])))
(defn source-paths
  "Select exact authored sources; missing project modules fail and dependency-only scopes remain valid."
  [root modules]
  (b/require! (seq modules) "namespace lint requires a nonempty module scope")
  (reduce (fn [paths module]
            (let [parts (try (names/parse module) (catch Exception _ nil))]
              (b/require! (and (seq parts) (every? #(= 1 (first %)) parts)) (str "invalid source lint module: " module))
              (let [path (.resolve (b/path root) ^String (str (str/join "/" (map second parts)) ".lean"))]
                (cond (catalog/file? path) (conj paths path)
                      (#{"Purelib" "TestPurelib" "scripts" "papers" "formalisations"} (second (first parts)))
                      (throw (ex-info (str "missing source for namespace lint: " module) {}))
                      :else paths)))) [] modules))
