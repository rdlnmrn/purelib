(ns reflection-test
  (:require [clojure.java.io :as io]
            [clojure.string :as str]
            [clojure.test :refer [deftest is run-tests]])
  (:import [java.nio.file Files FileVisitOption LinkOption Path Paths]))

(defn- source-files []
  (let [anchor (io/resource "purelib/runtime.clj")
        src-root (.getParent (.getParent (Paths/get (.toURI anchor))))
        purelib-root (.resolve src-root "purelib")]
    (with-open [stream (Files/walk purelib-root (make-array FileVisitOption 0))]
      {:src-root src-root
       :files (->> (iterator-seq (.iterator stream))
                   (filter (fn [^Path p]
                             (and (Files/isRegularFile p (make-array LinkOption 0))
                                  (str/ends-with? (str p) ".clj"))))
                   (sort-by str)
                   vec)})))

(defn- path->ns [^Path src-root ^Path file]
  (-> (str (.relativize src-root file))
      (str/replace #"\.clj$" "")
      (str/replace "/" ".")
      (str/replace "_" "-")
      symbol))

(deftest all-purelib-namespaces-enable-and-pass-reflection-checks
  (let [{:keys [src-root files]} (source-files)
        namespaces (mapv #(path->ns src-root %) files)
        missing-opt-in (filterv #(not (str/includes? (Files/readString ^Path %) "(set! *warn-on-reflection* true)"))
                                files)
        output (java.io.StringWriter.)]
    (is (seq namespaces) "expected to discover purelib source namespaces")
    (is (empty? missing-opt-in)
        (str "missing (set! *warn-on-reflection* true) in:\n"
             (str/join "\n" (map str missing-opt-in))))
    (binding [*warn-on-reflection* true
              *err* (java.io.PrintWriter. output)]
      (doseq [ns-sym namespaces]
        (require ns-sym)))
    (let [warnings (vec (remove str/blank? (str/split-lines (str output))))]
      (is (empty? warnings) (str/join "\n" warnings)))))

(let [{:keys [fail error]} (run-tests 'reflection-test)]
  (System/exit (if (zero? (+ fail error)) 0 1)))
