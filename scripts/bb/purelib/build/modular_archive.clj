(ns purelib.build.modular-archive
  "Transfer the verified import closure to CI checker jobs without rebuilding it."
  (:require [babashka.fs :as fs]
            [babashka.process :as process]
            [cheshire.core :as json]
            [clojure.string :as str]
            [purelib.build.artifacts :as artifacts]
            [purelib.build.launcher :as launcher]
            [purelib.build.modular-tools :as tools]))

(defn- link! [stage relative source]
  (let [dest (fs/path stage relative)]
    (fs/create-dirs (fs/parent dest))
    (fs/create-sym-link dest (fs/real-path source))))

(defn- stage-module! [library name {:keys [parts]}]
  (let [stem (str/join "/" name)
        base (ffirst parts)]
    (doseq [[[file _ digest] suffix] (map vector parts [".olean" ".olean.server" ".olean.private"])
            :when digest]
      (link! library (str stem suffix) file))
    ;; The temporary umbrella compiler also needs interpreter code for imports.
    (doseq [suffix [".ir" ".ir.sig"]
            :let [file (str (fs/strip-ext base) suffix)]
            :when (fs/regular-file? file)]
      (link! library (str stem suffix) file))))

(defn -main [archive]
  (let [root (fs/real-path ".")
        sdk (launcher/checked-sdk! root nil)
        guard (get sdk "sysroot")
        report (json/parse-string (slurp ".lake/verification/sources/sources.json"))
        names (sort (keys (get report "modules")))
        packages (get (json/parse-string (slurp "lake-manifest.json")) "packages")
        search (into [".lake/build/lib/lean" (str (fs/path guard "lib/lean"))]
                     (map #(str (fs/path ".lake/packages" (get % "name") ".lake/build/lib/lean"))) packages)
        graph (artifacts/graph! ".lake/verification/input" search (mapv artifacts/module-name names))]
    (fs/with-temp-dir [stage {:prefix "modular-archive-"}]
      (let [sdk-dir (fs/path stage ".lake/modular-inputs")
            library (fs/path sdk-dir "lib/lean")]
        (doseq [[name row] (:modules graph)]
          (stage-module! library name row))
        (spit (fs/file sdk-dir "modules") (str (str/join "\n" names) "\n"))
        (link! sdk-dir "bin/lean" (fs/path (get sdk "core") "bin/lean"))
        (link! sdk-dir "bin/purelib-supervise" (fs/path guard "bin/purelib-supervise"))
        (doseq [[checker pin] (tools/pins root)
                :let [binary (:path (tools/installed root checker pin))]
                file [binary (fs/path (fs/parent binary) "tool.json")]]
          (link! stage (fs/relativize root file) file))
        (println "Packing" (count names) "roots and" (count (:modules graph)) "modules")
        (process/shell "tar" "-chf" archive "--zstd" "-C" (str stage) ".lake" ".external")
        (artifacts/verify! graph)
        (launcher/checked-sdk! root (get sdk "record_sha256"))
        nil))))
