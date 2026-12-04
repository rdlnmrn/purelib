(ns purelib.testing.prefix
  "Finite source and archive bytes for detached SDK materialization contracts."
  (:require [clojure.string :as str] [purelib.testing :as t] [purelib.artifacts.bytes :as b]
            [purelib.source.editor :as editor] [purelib.json :as j])
  (:import [java.nio.file Files Path]))

(set! *warn-on-reflection* true)

(def archives ["libLean.a" "libInit.a" "libStd.a"])
(def parts [".olean" ".olean.server" ".olean.private" ".ir.sig" ".ir" ".c" ".ilean"])
(defn pin [path] {"path" (str path) "sha256" (b/file-sha path)})
(defn fixture! [^Path root]
  (let [base (.resolve root "base") module "Lean.Fixture"
        source (t/put! base "src/lean/Lean/Fixture.lean" "-- old source\n")
        compiler (t/executable! base "bin/lean" "#!/bin/sh\necho original\n")
        _ (t/executable! base "bin/lake" "#!/bin/sh\necho lake\n")
        ar (str/trim (:out (t/exec! ["sh" "-c" "command -v ar"])))
        _ (Files/createSymbolicLink (.resolve base "bin/llvm-ar") (b/path ar) (make-array java.nio.file.attribute.FileAttribute 0))
        _ (doseq [part parts] (t/put! base (str "lib/lean/Lean/Fixture" part) (str "original " part)))
        _ (t/put! base "lib/lean/unchanged" "untouched")
        shared (.resolve root "linked-directory") _ (t/put! shared "plain" "directory target")
        _ (Files/createSymbolicLink (.resolve shared "inner-link") (Path/of "plain" (make-array String 0)) (make-array java.nio.file.attribute.FileAttribute 0))
        _ (Files/createSymbolicLink (.resolve base "linked-directory") shared (make-array java.nio.file.attribute.FileAttribute 0))
        _ (Files/createSymbolicLink (.resolve base "broken-file-link") (Path/of "absent" (make-array String 0)) (make-array java.nio.file.attribute.FileAttribute 0))
        _ (doseq [^String archive archives :let [path (.resolve root archive)]]
            (t/exec! [ar "rcs" path])
            (Files/copy path (.resolve base (str "lib/lean/" archive)) ^"[Ljava.nio.file.CopyOption;" (make-array java.nio.file.CopyOption 0)))
        patch (t/put! root "source.patch" "--- a/Lean/Fixture.lean\n+++ b/Lean/Fixture.lean\n@@ -1 +1 @@\n--- old source\n+-- new source\n")
        driver (t/put! root "driver.cpp" "// synthetic native host input\n")
        config {"production_review_pending" false "upstream_compiler_sha256" (b/file-sha compiler)
                 "sources" [{"module" module "original_source_sha256" (b/file-sha source) "patch" "source.patch" "patch_sha256" (b/file-sha patch)
                              "candidate_source_sha256" (editor/sha "-- new source\n")}]
                 "native_driver_source" "driver.cpp" "native_driver_source_sha256" (b/file-sha driver)
                 "native_replacements" (mapv #(hash-map "archive" %) archives) "project_boundary_roots" [module]}
        selected (into {} (for [part parts] [part (pin (t/put! root (str "immutable/Fixture" part) (str "candidate " part)))]))
        epoch {"rows" (conj (mapv #(hash-map "module" module "part" % "immutable" (get selected %)) (take 5 parts))
                             {"module" "Ignored.Module" "part" ".ir" "immutable" {"path" "absent" "sha256" "absent"}})
               "compiled_rows" [{"module" module "parts" selected}]}
        host (t/executable! root "host"
               "#!/bin/sh\nprefix=$(CDPATH= cd -- \"$(dirname -- \"$0\")/..\" && pwd)\ncase \"$1\" in\n--print-prefix) printf '%s\\n' \"$prefix\";;\n--print-libdir) printf '%s/lib/lean\\n' \"$prefix\";;\nesac\n")
        objects (mapv #(pin (t/put! root % (str "fixture archive member: " %))) ["lean.o" "init.o" "std.o"])
        options {"config" "./configuration.json" "epoch" "epoch.json" "base" "base" "prefix" "prefix"
                  "native-tests" "native-tests.json" "archive" "libLean.a" "archive-sha256" (b/file-sha (.resolve root "libLean.a")) "objects-json" "objects.json"}]
    (doseq [[^String name value] {"configuration.json" config "epoch.json" epoch "native-tests.json" {"host" (pin host)}
                         "objects.json" {"objects" objects "archives" (mapv #(hash-map "name" % "binding" (pin (.resolve root ^String %))) archives)
                                         "object_archives" (mapv #(hash-map "object" %1 "archive" %2) objects archives)}
                         "request.json" {"options" options}}]
      (j/write-file! (.resolve root name) value false))
    options))

(defn snapshot [^Path root]
  (with-open [paths (Files/walk root (make-array java.nio.file.FileVisitOption 0))]
    (into {} (for [^Path path (iterator-seq (.iterator paths))]
               [(str (.relativize root path))
                (cond (Files/isSymbolicLink path) [:link (str (Files/readSymbolicLink path))]
                      (Files/isRegularFile path b/no-links) [:file (Files/getPosixFilePermissions path b/no-links) (vec (Files/readAllBytes path))]
                      :else [:directory (Files/getPosixFilePermissions path b/no-links)])]))))
