(ns purelib.cli
  "Argument and invocation-path handling shared by whole Clojure commands."
  (:require [clojure.string :as str] [purelib.artifacts.bytes :as b] [purelib.jvm :as jvm])
  (:import [java.nio.file Path]))

(set! *warn-on-reflection* true)

(defn usage! [condition message] (when-not condition (throw (ex-info message {:usage true}))))
(defn quoted-literal
  "Quote strings using the established diagnostic spelling."
  [^String value]
  (let [quote (if (and (str/includes? value "'") (not (str/includes? value "\""))) \" \')
        out (doto (StringBuilder.) (.append quote))]
    (doseq [point (iterator-seq (.iterator (.codePoints value)))]
      (cond (= point (int quote)) (do (.append out \\) (.appendCodePoint out (int point)))
            (= point 92) (.append out "\\\\") (= point 9) (.append out "\\t")
            (= point 10) (.append out "\\n") (= point 13) (.append out "\\r")
            (and (not= point 32) (#{Character/UNASSIGNED Character/CONTROL Character/FORMAT Character/PRIVATE_USE
                                    Character/SURROGATE Character/SPACE_SEPARATOR Character/LINE_SEPARATOR Character/PARAGRAPH_SEPARATOR}
                                  (Character/getType (int point))))
            (.append out ^String (format (cond (< point 256) "\\x%02x" (< point 65536) "\\u%04x" :else "\\U%08x") point))
            :else (.appendCodePoint out (int point))))
    (.append out quote) (str out)))
(defn arguments [args {:keys [commands values flags repeated many defaults positionals]}]
  (loop [args args opts defaults positions []]
    (if (empty? args)
      (if positionals (assoc opts positionals positions)
        (do (usage! (and (= 1 (count positions)) (contains? commands (first positions))) "select one valid command")
            (assoc opts :command (first positions))))
      (let [raw (first args) [arg inline] (str/split raw #"=" 2) inline? (str/includes? raw "=")]
        (cond
          (= raw "--") (recur [] opts (into positions (rest args)))
          (contains? flags arg) (do (usage! (not inline?) (str arg " does not take a value")) (recur (rest args) (assoc opts (get flags arg) true) positions))
          (contains? values arg)
          (let [key (get values arg) value (if inline? inline (second args)) remaining (if inline? (rest args) (nnext args))]
            (usage! (and (some? value) (or inline? (not (str/starts-with? value "--")))) (str "missing value for " arg))
            (if (contains? many arg)
              (let [[extra rest] (split-with #(not (str/starts-with? % "--")) remaining)]
                (recur rest (update opts key (fnil into []) (cons value extra)) positions))
              (recur remaining (if (contains? repeated arg) (update opts key (fnil conj []) value) (assoc opts key value)) positions)))
          (str/starts-with? raw "-") (throw (ex-info (str "unknown argument: " raw) {:usage true}))
          :else (recur (rest args) opts (conj positions raw)))))))
(defn normalize-classpath!
  "Retain absolute classpath slots so owned JVMs can change working directories safely."
  []
  (System/setProperty "java.class.path" (jvm/absolute-classpath)))
(defn invocation-path ^Path [value]
  (.normalize (.resolve (b/path (System/getProperty "purelib.invocation.cwd" (System/getProperty "user.dir"))) ^String (str value))))
(defn positive-integer [value option]
  (let [n (try (Long/parseLong value) (catch NumberFormatException _ nil))]
    (usage! (and n (pos? n) (<= n Integer/MAX_VALUE)) (str option " must be positive")) n))
(defn checked-search [artifact-root]
  (let [sysroot (System/getenv "LEAN_SYSROOT")]
    (b/require! sysroot "missing checked LEAN_SYSROOT; use the public launcher")
    (vec (distinct (concat [(str artifact-root)] (map #(str (b/path %)) (str/split (or (System/getenv "LEAN_PATH") "") #":" -1))
                           [(str sysroot "/lib/lean")])))))
