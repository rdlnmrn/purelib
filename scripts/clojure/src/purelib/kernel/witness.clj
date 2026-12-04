(ns purelib.kernel.witness
  "Sanitized compiler environment and dynamic library observation helpers."
  (:require [clojure.string :as string]
            [purelib.artifacts.bytes :as b]
            [purelib.kernel.inputs :as inputs]
            [purelib.kernel.native :as native]
            [purelib.verification.inputs :as execution])
  (:import [java.nio.file Files Path]))

(set! *warn-on-reflection* true)

(defn remove-tree! [path]
  (with-open [files (Files/walk (b/path path) (make-array java.nio.file.FileVisitOption 0))]
    (doseq [^Path file (reverse (sort (iterator-seq (.iterator files))))] (Files/deleteIfExists file))))

(defn compiler-runtime!
  "Retain dynamically linked compiler or plugin inputs in the replay environment."
  [binding compiler environment]
  (locking binding
    (if-let [paths (get-in @binding [:witness-runtimes (str compiler)])]
      (do (inputs/verify-signatures! binding paths) paths)
      (let [directory (Files/createTempDirectory "witness-runtime-" (make-array java.nio.file.attribute.FileAttribute 0))]
        (try
          (let [result (native/run! ["ldd" (str compiler)] directory "libraries" {:environment environment})
                _ (b/require! (zero? (:raw-exit-code result)) "cannot bind source compiler runtime")
                paths (vec (keep #(second (re-find #"(?:=>\s+|^\s*)(/.+?)\s+\(0x[0-9a-fA-F]+\)" %))
                                 (string/split-lines (b/utf8 (:stdout result)))))]
            (b/require! (seq paths) "source compiler runtime is empty")
            (doseq [path paths] (inputs/observe! binding path "source-compiler-runtime" true))
            (swap! binding assoc-in [:witness-runtimes (str compiler)] paths) paths)
          (finally (remove-tree! directory)))))))

(defn compiler-environment
  "Run compiler checks without launcher or unrelated checker controls, retaining actual compiler settings."
  [environment search]
  (-> (apply dissoc (execution/execution-environment environment true)
             ["LD_PRELOAD" "LD_LIBRARY_PATH" "PYTHONPATH" "NANODA_BIN" "NANODA_CACHE_ROOT" "NANODA_MODULE_MANIFEST"
              "NANODA_EXPORT_JOBS" "NANODA_POST_EXPORT_CHECKS" "NANODA_JOBS" "NANODA_PIPELINE"])
      (cond-> (contains? environment "PATH") (update "PATH" #(string/join ":" (distinct (string/split % #":" -1)))))
      (assoc "LEAN_PATH" (string/join ":" search))))
