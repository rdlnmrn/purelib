(ns purelib.lake-config
  "Read build settings from the project's configured Lake package."
  (:require [purelib.artifacts.bytes :as b]
            [purelib.kernel.native :as native]
            [purelib.toml :as toml])
  (:import [java.nio.file Files Path]))

(set! *warn-on-reflection* true)

(defn path ^Path [root]
  (let [root (b/path root)
        lean (.resolve root "lakefile.lean")]
    (if (Files/isRegularFile lean b/no-links) lean (.resolve root "lakefile.toml"))))

(defn read!
  "Retain the configuration while obtaining the same portable view used by the build."
  [root read-text!]
  (let [path (path root)
        source (read-text! path)]
    (if (= "lakefile.toml" (str (.getFileName path)))
      (toml/parse source)
      (let [directory (Files/createTempDirectory "purelib-lake-config-" (make-array java.nio.file.attribute.FileAttribute 0))]
        (try
          (let [result (native/run! ["lake" "--offline" "script" "run" "verificationConfig"] directory "config"
                                    {:cwd root :timeout-ms 120000})]
            (b/require! (zero? (:raw-exit-code result))
                        (str "Lake configuration query failed: " (b/utf8 (:stderr result))))
            (b/require! (= source (read-text! path)) "Lake configuration changed during query")
            (toml/parse (b/utf8 (:stdout result))))
          (finally
            (Files/deleteIfExists (.resolve directory "config.stdout"))
            (Files/deleteIfExists (.resolve directory "config.stderr"))
            (Files/deleteIfExists directory)))))))
