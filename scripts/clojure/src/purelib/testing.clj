(ns purelib.testing
  "Small owned-process and temporary-input helpers for the repository's Clojure tests."
  (:refer-clojure :exclude [run!])
  (:require [clojure.string :as str] [purelib.artifacts.bytes :as b] [purelib.kernel.inputs :as inputs]
            [purelib.jvm :as jvm] [purelib.json :as json] [purelib.process :as process])
  (:import [java.nio.file Files Path OpenOption] [java.nio.file.attribute PosixFilePermissions]
           [java.time Duration] [java.util.concurrent Callable FutureTask]))

(set! *warn-on-reflection* true)

(def ^:dynamic *environment* (into {} (System/getenv)))
(def ^:dynamic *in-process* false)
(defn root ^Path [] (inputs/repository))
(defn remove-tree! [directory]
  (when (Files/exists directory b/no-links)
    (with-open [paths (Files/walk directory (make-array java.nio.file.FileVisitOption 0))]
      (clojure.core/run! #(Files/deleteIfExists ^Path %) (reverse (sort (iterator-seq (.iterator paths))))))))
(defmacro with-temp [[name prefix] & body]
  `(let [~name (Files/createTempDirectory ~prefix (make-array java.nio.file.attribute.FileAttribute 0))]
     (try ~@body (finally (remove-tree! ~name)))))
(defn put!
  "Write a fixture without normalizing its text or bytes."
  [directory filename value]
  (let [path (.resolve ^Path directory ^String filename)]
    (Files/createDirectories (.getParent path) (make-array java.nio.file.attribute.FileAttribute 0))
    (if (string? value) (Files/writeString path ^String value (make-array OpenOption 0))
        (Files/write path ^bytes value ^"[Ljava.nio.file.OpenOption;" (make-array OpenOption 0))) path))
(defn executable! [directory filename value]
  (let [path (put! directory filename value)]
    (Files/setPosixFilePermissions path (PosixFilePermissions/fromString "rwxr-xr-x")) path))
(defn quote-shell [value] (str "'" (str/replace (str value) "'" "'\"'\"'") "'"))
(defn run!
  "Keep complete output and the actual exit of a bounded, owned command."
  ([command] (run! command {}))
  ([command options]
   (with-temp [directory "purelib-command-"]
     (let [registry (process/registry) output (.resolve directory "output.log")]
       (try
         (let [result (process/run! registry (mapv str command)
                        (merge {:cwd (root) :environment *environment* :output output :timeout-ms 300000 :grace-ms 15000} options))]
           (assoc result :out (if (Files/exists output b/no-links) (b/read-text output) "")))
         (finally (process/stop! registry)))))))
(defn exec!
  "Require a successful owned command before consuming its output."
  ([command] (exec! command {}))
  ([command options]
   (let [result (run! command options)]
     (b/require! (process/successful? result) (str command "\n" (:out result))) result)))
(defn script!
  "Run an existing standalone Clojure regression with its original watched process boundary."
  ([file] (script! file [] {}))
  ([file arguments] (script! file arguments {}))
  ([file arguments {:keys [heap-mib cores cwd] :or {heap-mib 1024 cores 2} :as options}]
   (let [command (jvm/command {:heap-mib heap-mib :cores cores} (into [(str (.resolve (root) ^String file))] (map str arguments)))
         command (if cwd (into [(first command) (str "-Dpurelib.invocation.cwd=" cwd)] (rest command)) command)
         result (exec! command (dissoc options :heap-mib :cores))]
     (b/require! (and (re-find #"(?m)^Ran [1-9][0-9]* tests containing [1-9][0-9]* assertions[.]" (:out result))
                      (re-find #"(?m)^0 failures, 0 errors[.]" (:out result)))
                 (str "regression did not report executed successful tests: " file "\n" (:out result)))
     result)))
(defn suite!
  "Pass an ephemeral JSON request to a Clojure fixture suite."
  [directory file function value options]
  (let [request (.resolve ^Path directory "request.json")
        _ (json/write-file! request value false)
        expression (str "(load-file " (pr-str (str (.resolve (root) ^String file))) ") (" function " " (pr-str (str request)) ")")
        result (exec! (jvm/command {:heap-mib 1536} ["-e" expression]) options)]
    (b/require! (and (re-find #"(?m)^Ran [1-9][0-9]* tests containing [1-9][0-9]* assertions[.]" (:out result))
                     (re-find #"(?m)^0 failures, 0 errors[.]" (:out result)))
                (str "regression did not execute successful tests: " file "\n" (:out result))) result))

(defn request!
  "Run a standalone regression with its finite request."
  ([directory file value] (request! directory file value {}))
  ([directory file value options]
   (let [path (.resolve ^Path directory "request.json")]
     (json/write-file! path value false)
     (script! file [path] options))))

(defn git! [directory & arguments]
  (str/trim (:out (exec! (into ["git" "-C" (str directory) "-c" "user.name=Fixture" "-c" "user.email=fixture@example.invalid"
                               "-c" "commit.gpgsign=false" "-c" "core.hooksPath=/dev/null"
                               "-c" "maintenance.auto=false"] arguments)))))

(defn with-child!
  "Observe a running owned child and always retain its wait and stop its descendants."
  [command options f]
  (let [registry (process/registry)
        options (merge {:cwd (root) :environment *environment* :timeout-ms 300000 :grace-ms 1000} options)
        task (FutureTask. ^Callable (fn [] (process/run! registry (mapv str command) options)))
        owner-thread (Thread. task "purelib-test-child")
        deadline (+ (System/nanoTime) 10000000000)]
    (.start owner-thread)
    (try
      (let [owner (loop []
                    (or (first @(:running registry))
                        (do
                          (when (.isDone task)
                            (let [{:keys [output raw-exit-code]} (.get task)]
                              (throw (ex-info (str "test child exited before startup (" raw-exit-code "): "
                                                   (str/join " " command)
                                                   (when output (str "\n" (b/read-text output)))) {}))))
                          (b/require! (< (System/nanoTime) deadline) (str "test child did not start: " (str/join " " command)))
                          (Thread/sleep 5)
                          (recur))))]
        (f owner task))
      (finally
        (try
          (process/stop! registry)
          (finally
            (b/require! (.join owner-thread (Duration/ofSeconds 20)) "test child owner thread did not exit")
            (.get task)))))))
