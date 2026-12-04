(ns purelib.testing.epoch
  "Synthetic byte producers for Core epoch ownership and checkpoint tests."
  (:require [purelib.testing :as t] [purelib.json :as j] [purelib.artifacts.bytes :as b]
            [purelib.toolchain.epoch-job :as job])
  (:import [java.nio.file Files Path]))

(set! *warn-on-reflection* true)

(defn pin [path] {"path" (str path) "sha256" (b/file-sha path)})
(defn put! [root name value] (t/put! root name (str (j/encoded value) "\n")))
(defn snapshots [root]
  (with-open [paths (Files/walk root (make-array java.nio.file.FileVisitOption 0))]
    (into {} (for [path (iterator-seq (.iterator paths)) :when (Files/isRegularFile path b/no-links)] [(str path) (b/file-sha path)]))))
(defn receipts [root]
  (with-open [paths (Files/walk root (make-array java.nio.file.FileVisitOption 0))]
    (into {} (for [^Path path (iterator-seq (.iterator paths)) :when (= "COMPILE.json" (str (.getFileName path)))
                  :let [record (j/read-file path)]] [(get-in record ["key" "module"]) record]))))

(defn foreign! [^Path root {:keys [complete stale state] :or {complete true stale false state "TERMINAL"}}]
  (let [source (t/put! root "CacheReader.lean" "module\n") host (pin (b/path "/usr/bin/false"))
        context {"module" "CacheReader" "package" "readerFixture" "isModule" true}
        recovery (put! root "recovery.json" {"rows" [] "original_sources" [{"module" "CacheReader" "immutable" (pin source)}]})
        contexts (put! root "contexts.json" {"rows" [context]}) graph (put! root "graph.json" {"CacheReader" []})
        request (put! root "request.json" {"root_private_compilation_authorized" true "source_in_place" true
                    "host" host "recovery" (pin recovery) "contexts" (pin contexts) "full_import_graph" (pin graph) "topological_order" ["CacheReader"]})
        output (.resolve root ".lake/reader-epoch")
        setup {"name" "CacheReader" "package" "readerFixture" "isModule" true "imports" nil "importArts" {} "options" {} "dynlibs" [] "plugins" []}
        key {"source" (pin source) "module" "CacheReader" "host" host "setup" setup "all_import_parts" [] "context" context}
        directory (.resolve output (str "jobs/CacheReader/" (j/digest key))) setup-path (put! directory "setup.json" setup)
        parts (into {} (for [suffix job/emitted-parts]
                         [suffix (pin (t/put! directory (str "synthetic-reader-fixture" suffix) (str "READER-ONLY, NOT A LEAN ARTIFACT " suffix)))]))]
    (put! directory "STATE.json" {"key" key "status" state "exit_code" 0
                                  "worker" {"namespace" (inc (job/namespace-id)) "pid" 999999 "pgid" 999999 "start_ticks" "0"}})
    (when complete
      (put! directory "COMPILE.json" {"key" key "exit_code" 0 "parts" parts "status" job/pass
                                      "source" (pin source) "setup" (pin setup-path) "live_handles" []
                                      "seconds" 0 "whole_owned_PGID_peak_rss_kib" 0}))
    (when stale (t/put! directory "synthetic-reader-fixture.ir" "CORRUPT READER FIXTURE"))
    {:request request :output output :directory directory :preserved (snapshots directory)}))

(def compiler
  (str "#!/bin/sh\nset -eu\nroot=$(dirname \"$0\")\nsource=$6\nmode=$(cat \"$source\")\n"
       "while [ \"$1\" != -o ]; do shift; done\nstem=${2%.olean}\nname=${stem##*/}\n"
       "mkdir -p \"$root/counts\"\nprintf 'compiled\\n' >> \"$root/counts/$name\"\n"
       "case $mode in fail) exit 7;; wait) printf '%s' $$ > \"$root/WAITING\"; while [ ! -e \"$root/RELEASE\" ]; do sleep .01; done;;"
       " mutate) printf 'CHANGED WHILE COMPILING' > \"$source\";; esac\n"
       "for suffix in .olean .olean.server .olean.private .ir.sig .ir .ilean .c; do\n"
       "if [ \"$mode:$suffix\" = missing:.ir ]; then continue; fi\n"
       "printf 'SYNTHETIC ONLY %s %s %s' \"$name\" \"$mode\" \"$suffix\" > \"$stem$suffix\"\ndone\n"
       "printf 'synthetic emission %s\\n' \"$name\"\n"))
(defn fresh! [^Path root graph modes]
  (let [host (t/executable! root "synthetic-compiler" compiler)
        sources (mapv (fn [name] {"module" name "immutable" (pin (t/put! root (str name ".lean") (get modes name "ok")))}) (keys graph))
        recovery (put! root "recovery.json" {"rows" [] "original_sources" sources})
        contexts (put! root "contexts.json" {"rows" (mapv (fn [name] {"module" name "package" "syntheticFixture" "isModule" true}) (keys graph))})
        graph-path (put! root "graph.json" graph)
        request (put! root "request.json" {"root_private_compilation_authorized" true "host" (pin host)
                                           "recovery" (pin recovery) "contexts" (pin contexts) "full_import_graph" (pin graph-path)
                                           "topological_order" (vec (reverse (keys graph)))})]
    {:request request :output (.resolve root ".lake/fresh-epoch") :host host}))
