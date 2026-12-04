(ns purelib.artifacts.search-path
  "Caller-relative compiled roots followed by the selected compiler's builtin root."
  (:require [clojure.string :as str] [purelib.artifacts.bytes :as b]
            [purelib.verification.driver :as driver])
  (:import [java.nio.file Files]))

(set! *warn-on-reflection* true)

(defn roots
  "Preserve explicit roots, empty LEAN_PATH entries, and the compiler's builtin root."
  [options]
  (if-some [search (:search options)] (mapv #(str (b/path %)) search)
    (let [environment (System/getenv "LEAN_PATH")
          toolchain (:toolchain options)
          prefix (or toolchain (System/getenv "LEAN_SYSROOT")
                     (let [output (Files/createTempFile "lean-prefix-" ".txt" (make-array java.nio.file.attribute.FileAttribute 0))]
                       (try
                         (let [result (driver/run! ["lean" "--print-prefix"] {:output output :error :inherit :timeout-ms 120000})]
                           (b/require! (zero? (driver/exit-code result)) "cannot query Lean builtin prefix")
                           (str/replace (b/read-text output) #"^[ \t\r\n]+|[ \t\r\n]+$" ""))
                         (finally (Files/deleteIfExists output)))))
          roots (if environment (str/split environment #":" -1) [])
          roots (if toolchain (remove empty? roots) roots)]
      (mapv #(str (b/path %)) (concat roots [(str (.resolve (b/path prefix) "lib/lean"))])))))
