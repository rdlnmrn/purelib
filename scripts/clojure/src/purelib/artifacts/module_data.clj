(ns purelib.artifacts.module-data
  "Ordered module headers and package identities for checked compiler preparation."
  (:require [purelib.artifacts.bytes :as b] [purelib.artifacts.names :as names]
            [purelib.artifacts.typed :as t] [purelib.artifacts.imports])
  (:import [java.nio.file.attribute FileTime]
           [java.util ArrayList] [java.util.concurrent TimeUnit]))

(set! *warn-on-reflection* true)

(def package-tag "_private.Lean.Compiler.ModPkgExt.0.Lean.modPkgExt")
(defn signature [^purelib.artifacts.bytes.Region region]
  (let [[dev ino size ^FileTime modified ^FileTime changed] (.-identity region)]
    [(str (.toRealPath ^java.nio.file.Path (.-path region) b/no-links)) dev ino size
     (.to modified TimeUnit/NANOSECONDS) (.to changed TimeUnit/NANOSECONDS)]))

(defn header [^purelib.artifacts.imports.Module module region]
  (let [^purelib.artifacts.typed.Decoder decoder (.-decoder module)
        {:keys [isModule imports]} (purelib.artifacts.imports/import-header module region)]
    {:isModule isModule
     :ordered_imports (mapv (fn [[pointer flags]]
                             (let [name (t/observe-name (.-store decoder) (t/decode decoder "Name" pointer))]
                               (b/require! (seq (names/parts name)) "invalid module import")
                               {:name (names/render name) :flags flags})) imports)}))

(defn package-value [^purelib.artifacts.imports.Module module region]
  (let [^purelib.artifacts.typed.Decoder decoder (.-decoder module) parts (.-parts decoder) store (.-store decoder)
        fields (nth (b/module-data parts region) 2)
        expected (names/query (.-names ^purelib.artifacts.typed.Store store) (names/parse package-tag))
        entries (keep (fn [pointer]
                        (let [fields (nth (b/ctor parts pointer 0 2 0) 2)
                              name (t/observe-name store (t/decode decoder "Name" (first fields)))]
                          (when (= expected name) (second fields)))) (b/array-pointers parts (nth fields 4)))]
    (b/require! (= 1 (count entries)) "missing or ambiguous module package")
    (let [values (b/array-pointers parts (first entries))]
      (b/require! (= 1 (count values)) "ambiguous module package value")
      (when-not (= 1 (first values))
        (b/string-value parts (first (nth (b/ctor parts (first values) 1 1 0) 2)) false)))))

(defn complete-context [^purelib.artifacts.imports.Module module ir-parts]
  (b/require! (and (= 3 (.size ^ArrayList (.-roots module))) (seq ir-parts))
              "compiler context requires complete module and interpreter parts")
  (let [regions (into (vec (.-roots module)) ir-parts)
        phases (into [".olean" ".olean.server" ".olean.private"]
                     (if (= 2 (count ir-parts)) [".ir.sig" ".ir"] [".ir"]))
        headers (mapv #(assoc (header module %1) :phase %2) regions phases)
        ;; Lean emits an empty signature placeholder when the body is compiled eagerly.
        complete-parts (keep-indexed #(when (not= ".ir.sig" (nth phases %1)) %2) regions)
        packages (mapv #(package-value module %) complete-parts)]
    (b/require! (= 1 (count (set packages))) "package disagreement by phase")
    (b/require! (= 1 (count (set (map :isModule (remove #(= ".ir.sig" (:phase %)) headers)))))
                "module-mode disagreement")
    {:module (.-name module) :package (first packages) :isModule (:isModule (first headers)) :headers headers
     :parts (into {} (map (fn [phase ^purelib.artifacts.bytes.Region region]
                           [phase {:path (str (.toRealPath ^java.nio.file.Path (.-path region) b/no-links)) :sha256 (.-sha region)}]) phases regions))}))

(defn scope-inventory [rows roots]
  (b/require! (and (vector? roots) (seq roots) (= (count roots) (count (set roots)))) "invalid compiler input group")
  (let [nodes (into {} (map #(vector (:name %) %) rows))]
    (loop [queue (vec roots) at 0 seen #{} selected []]
      (if (= at (count queue)) {:schema 1 :roots roots :modules selected}
        (let [name (nth queue at) node (get nodes name)]
          (b/require! node (str "missing prepared module " name))
          (if (contains? seen name) (recur queue (inc at) seen selected)
            (recur (into queue (:imports node)) (inc at) (conj seen name) (conj selected node))))))))
