(ns purelib.lint.cli
  "Checked Lake dispatch and shared compiler-service entry point."
  (:require [clojure.string :as str] [purelib.artifacts.bytes :as b] [purelib.cli :as cli]
            [purelib.json :as j] [purelib.kernel.inputs :as inputs] [purelib.process :as process]
            [purelib.source.catalog :as catalog] [purelib.lint.request :as request]
            [purelib.verification.driver :as driver] [purelib.verification.module-service :as modules])
  (:import [java.nio.file Files Path]))

(set! *warn-on-reflection* true)

(def ^:dynamic *compiler-environment* nil)
(defn aggregate! [registry command cwd]
  (let [result (process/run! registry (mapv str command) {:cwd cwd :environment *compiler-environment*
                                                       :inherit-io true :aggregate true :timeout-ms nil})]
    (if (:cancelled result) 130 (:raw-exit-code result))))
(defn capture! [registry command cwd environment]
  (let [file (Files/createTempFile "lint-environment-" ".log" (make-array java.nio.file.attribute.FileAttribute 0))]
    (try
      (let [result (process/run! registry (mapv str command) {:cwd cwd :environment (or environment *compiler-environment*)
                                                           :output file :error "/dev/null" :timeout-ms 120000})]
        ;; Keep metadata on stdout separate from diagnostics. The environment
        ;; can contain credentials, so discard the captured bytes after parsing.
        (b/require! (process/successful? result) "cannot read the checked Lake environment")
        (b/read-text file))
      (finally (Files/deleteIfExists file)))))
(defn checked-environment [registry root lake options]
  (let [raw (capture! registry (into (into [lake] options) ["env" "/usr/bin/env" "-0"]) root nil)]
    (reduce (fn [environment entry]
              (let [equal (.indexOf ^String entry "=")]
                (b/require! (pos? equal) "malformed checked Lake environment")
                (let [key (subs entry 0 equal)]
                  (b/require! (not (contains? environment key)) "duplicate checked Lake environment key")
                  (assoc environment key (subs entry (inc equal)))))) {} (remove empty? (str/split raw #"\x00")))))
(defn- with-default-wfail [args]
  (let [args (vec args)]
    (loop [i 0 build? false fail-level "warning" explicit-wfail? false value? false]
      (if (>= i (count args))
        (if (and build? (not value?) (not explicit-wfail?)
                 (not (#{"trace" "info" "information"} (str/lower-case fail-level))))
          (conj args "--wfail")
          args)
        (let [arg (args i)]
          (if value?
            (recur (inc i) build? (if (= value? :fail-level) arg fail-level) explicit-wfail? false)
            (cond
              (= arg "--") (if (and build? (not explicit-wfail?)
                                    (not (#{"trace" "info" "information"} (str/lower-case fail-level))))
                             (into (conj (subvec args 0 i) "--wfail") (subvec args i))
                             args)
              (or (= arg "-h") (= arg "--help")) args
              (= arg "--iofail") (recur (inc i) build? "info" explicit-wfail? false)
              (= arg "--wfail") (recur (inc i) build? "warning" true false)
              (= arg "--fail-level") (recur (inc i) build? fail-level explicit-wfail? :fail-level)
              (or (str/starts-with? arg "--fail-level=") (str/starts-with? arg "--fail-level "))
              (recur (inc i) build? (subs arg 13) explicit-wfail? false)
              (request/global-values arg) (recur (inc i) build? fail-level explicit-wfail? true)
              (str/starts-with? arg "-") (recur (inc i) build? fail-level explicit-wfail? false)
              (not build?) (if (= arg "build")
                             (recur (inc i) true fail-level explicit-wfail? false)
                             args)
              :else (recur (inc i) build? fail-level explicit-wfail? false))))))))
(defn dispatch! [root lake args cwd]
  (let [session (catalog/session (.toRealPath (b/path root) b/no-links)) registry (process/registry)]
    (try
      (let [args (with-default-wfail (request/expand args #(request/project-modules session)))
            providers (if (and (request/inside? root cwd) (some? (request/build-options args)))
                        (request/provider-commands root cwd lake args @(:config session))
                        [])]
        (loop [providers providers]
          (if (seq providers)
            (let [code (aggregate! registry (first providers) (:root session))]
              (if (zero? code) (recur (rest providers)) code))
            (do (catalog/verify! session) (aggregate! registry (into [lake] args) cwd)))))
      (finally (process/stop! registry)))))
(defn main! [root lake args cwd]
  (try (b/require! (seq lake) "expected a checked Lake executable")
       (let [code (dispatch! root lake args cwd)] (flush) code)
       (catch Exception error (binding [*out* *err*] (println (str "checked Lake runner failed: " (.getMessage error)))) 1)))
(defn source-command?
  "Share compilers across builds and tooling programs; ordinary metadata keeps its fast path."
  [args]
  (let [args (vec args)
        index (loop [index 0]
                (when (< index (count args))
                  (let [arg (args index)]
                    (cond (#{"--" "--help" "-h" "--version"} arg) nil
                          (request/global-values arg) (recur (+ index 2))
                          (str/starts-with? arg "-") (recur (inc index))
                          :else index))))]
    (or (and index (#{"build" "lint"} (args index)) (not-any? #{"--help" "-h"} (subvec args (inc index))))
        (and index (= "env" (args index)) (< (inc index) (count args))
             (let [command (.getFileName (b/path (args (inc index)))) tail (subvec args (+ index 2))]
               (if (= "lean" (str command))
                 (and (some #(and (str/ends-with? % ".lean") (not (str/starts-with? % "-"))) tail)
                      (not-any? #{"--run" "--server" "--worker"} tail))
                 (not (#{"env" "printenv" "printf" "true" "false" "pwd" "uname"} (str command)))))))))
(defn- guard-record [lake check-helpers?]
  (let [path (.resolve (.getParent (.getParent (b/path lake))) "MODULE-GUARD.json")]
    (when (Files/isRegularFile path b/no-links)
      (let [record (j/read-file path)]
        (b/require! (= "purelib-module-guard-v2" (get record "schema")) "prepare the current Clojure module guard before building")
        (when check-helpers?
          (doseq [[file sha] (get record "helpers")]
            (b/require! (= sha (b/file-sha (b/path file))) (str "module guard helper changed; prepare the checked SDK: " file))))
        {:path path :record record :client (.resolve (.getParent path) "bin/purelib-module-client")}))))
(defn- controller! [root lake args cwd selected]
  (let [inherited (into {} (System/getenv)) budget (modules/budget inherited)
        directory (.resolve ^Path root (str ".lake/module-times/service-" (java.util.UUID/randomUUID)))]
    (modules/with-workers! {:client (:client selected) :workers (:workers budget) :directory directory}
      (fn [pool]
        (j/write-file! (.resolve directory "SERVICE.json")
                       (assoc budget :worker-pids (:pids pool) :guard (str (:path selected))
                                     :cwd (str cwd) :command (into [lake] args)) true)
        (binding [*compiler-environment* (modules/environment pool inherited)]
          (main! root lake args cwd))))))
(defn -main [lake & args]
  (try
    (let [controller? (= lake "--module-controller") [lake args] (if controller? [(first args) (vec (rest args))] [lake (vec args)])
          root (inputs/repository) cwd (cli/invocation-path ".") inherited (System/getenv)
          active? (and (seq (get inherited "CCL_MODULE_DIRECTORY")) (seq (get inherited "CCL_MODULE_WORKERS")))
          selected (when (and (not active?) (source-command? args) (not-any? #{"--no-build"} args)) (guard-record lake controller?))
          code (cond (and selected controller?) (controller! root lake args cwd selected)
                     selected
                     (driver/exit-code
                       (driver/run! (into [(str (System/getProperty "java.home") "/bin/java") "--enable-native-access=ALL-UNNAMED"
                                     "-XX:-UsePerfData" "-Xms32m" "-Xmx1536m" "-XX:ActiveProcessorCount=2"
                                     (str "-Dpurelib.invocation.cwd=" cwd) "-cp" (System/getProperty "java.class.path") "clojure.main"
                                     "-m" "purelib.lint.cli" "--module-controller" lake] args)
                                    {:reject-orphans true}))
                     :else (main! root lake args cwd))]
      (System/exit code))
    (catch Throwable error
      (let [raw (:raw-exit (ex-data error)) code (when raw (driver/exit-code raw))]
        (.println System/err (str "checked Lake failed: " (.getMessage error)
                                 (when raw (str "; raw controller exit=" (:raw-exit-code raw)))))
        (System/exit (if (and code (not (zero? code))) code 1))))))
