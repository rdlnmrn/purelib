(ns purelib.maintenance.papers
  "Bounded regeneration of the four main publication PDFs."
  (:require [purelib.artifacts.bytes :as b] [purelib.cli :as cli]
            [purelib.kernel.inputs :as inputs] [purelib.verification.stage :as stage]
            [purelib.verification.checkpoints :as checkpoints] [purelib.verification.inputs :as execution])
  (:import [java.nio.file Files Path] [java.util UUID]))

(set! *warn-on-reflection* true)

(def manuscripts ["papers/RFAP/RFAP.tex" "papers/RFAP/RFAP-2.tex" "papers/CCL/CCL-1.tex" "papers/CCL/CCL-2.tex"])
(defn execute!
  "Build each manuscript in its owner directory, retaining raw failures before stopping."
  ([root] (execute! root {}))
  ([root {:keys [run! environment directory] :or {run! stage/run!}}]
   (let [root (b/path root) environment (or environment (into {} (System/getenv)))
         directory (or directory (.resolve root (str ".lake/paper-builds/" (UUID/randomUUID))))
         _ (doseq [name manuscripts]
             (b/require! (Files/isRegularFile (.resolve root ^String name) b/no-links) (str "missing manuscript: " name)))
         context (execution/context root environment nil)
         sources (execution/tree! context ["papers"] [".tex" ".bib" ".sty" ".cls" ".bst"])
         watches (into {} (for [[path row] sources :when (get row "sha256")] [path (checkpoints/stamp path)]))
         verify! #(do (doseq [[path before] watches]
                        (b/require! (= before (checkpoints/stamp path)) "manuscript inputs changed during PDF generation"))
                      (b/require! (= sources (execution/tree! context ["papers"] [".tex" ".bib" ".sty" ".cls" ".bst"]))
                                  "manuscript inputs changed during PDF generation"))]
     (loop [remaining manuscripts ordinal 1]
       (if-let [relative (first remaining)]
         (let [_ (verify!) source (.resolve root ^String relative)
               report (run! (str "paper-" ordinal) ["tectonic" (str (.getFileName source))]
                            {:directory directory :cwd (.getParent source) :environment environment :timeout-ms 300000 :grace-ms 15000})
               _ (checkpoints/write! (.resolve ^Path directory (str "paper-" ordinal ".json")) report)
               code (get report "exit_code")]
           (b/require! (integer? code) "paper compiler did not retain its actual exit")
           (if-not (and (zero? code) (= 0 (get report "raw_exit_code"))
                        (false? (get report "timed_out")) (false? (get report "interrupted"))
                        (= [] (get report "errors")) (true? (get report "children_reaped")))
             (if (pos? code) code 1)
             (let [pdf (.resolveSibling source ^String (str (subs (str (.getFileName source)) 0 (- (count (str (.getFileName source))) 4)) ".pdf"))]
               (verify!)
               (b/require! (and (Files/isRegularFile pdf b/no-links) (pos? (Files/size pdf))) (str "paper compiler produced no PDF: " relative))
               (recur (next remaining) (inc ordinal))))) (do (verify!) 0))))))
(defn main! [args]
  (try
    (if (some #{"--help" "-h"} args) (do (println "usage: build-papers.sh") 0)
      (do (cli/usage! (empty? args) "usage: build-papers.sh") (execute! (inputs/repository))))
    (catch Throwable error
      (binding [*out* *err*] (println (or (.getMessage error) (str error))))
      (if (:usage (ex-data error)) 2 1))))
(defn -main [& args] (System/exit (main! args)))
