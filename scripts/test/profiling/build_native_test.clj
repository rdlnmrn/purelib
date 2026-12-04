(ns build-profile-native-test
  (:require [clojure.test :refer [deftest is run-tests]] [purelib.profiling.build :as build]
            [purelib.artifacts.bytes :as b] [purelib.kernel.inputs :as inputs]
            [purelib.toolchain.files :as files] [purelib.toolchain.preparation :as preparation]
            [purelib.verification.driver :as driver]
            [purelib.json :as j] [purelib.resources :as resources])
  (:import [java.nio.file Files Path]))

(defn put! [root name content]
  (let [path (.resolve ^Path root ^String name)] (preparation/mkdir! (.getParent path)) (spit (str path) content) path))
(defn native-scenario! []
  (let [repository (inputs/repository) jobs (min 4 (resources/cpus))
        environment (assoc (into {} (System/getenv)) "LEAN_NUM_THREADS" (str jobs))
        selected (build/select-sdk! repository environment)
        root (Files/createTempDirectory "native-build-profile-space-" (make-array java.nio.file.attribute.FileAttribute 0))]
    (try
      (put! root "lakefile.toml" "name = \"profile_fixture\"\nversion = \"0.1.0\"\ndefaultTargets = [\"Probe\"]\n\n[[lean_lib]]\nname = \"Probe\"\n")
      (put! root "lean-toolchain" (b/read-text (.resolve repository "lean-toolchain")))
      (put! root "Probe.lean" "module\nimport Init.Prelude\n\n/-- A small executable Core-only value for full native emission. -/\ndef value : Nat := 2 + 3\n")
      (put! root ".gitignore" ".lake/\nlake-manifest.json\n")
      (doseq [args [["init" "-q" "-b" "topic"] ["add" "."]
                    ["-c" "user.name=Native profile fixture" "-c" "user.email=native@example.invalid"
                     "-c" "commit.gpgsign=false" "-c" "core.hooksPath=/dev/null"
                     "-c" "maintenance.auto=false" "commit" "-qm" "fixture"]]]
        (files/run! (into ["git" "-C" (str root)] args) {:capture? true}))
      (build/with-compilers! repository selected ["build"]
        (fn [pool environment]
          (let [command [(:lake selected) "-d" (str root) "--wfail" "build"]
                code (build/execute! root root ["--profile" "--profile-jobs" (str jobs) "--threshold" "0" "build"]
                       {:environment environment :binding (get-in selected [:session :binding]) :inventory (constantly ["Probe"])
                        :configuration [(.resolve root "lakefile.toml") (.resolve root "lean-toolchain")]
                        :command command :build! #(build/run-build! root %1 %2 %3)
                        :profile! #(build/profile-modules! root selected pool %1 %2 %3 %4)})
                reports (preparation/files-in (.resolve root ".lake/build-profiles") true "summary.json")
                _ (is (= 0 code)) _ (is (= 1 (count reports)))
                report (.getParent ^Path (first reports)) summary (j/read-file (first reports))
                diagnostics (j/read-file (.resolve report "diagnostics.json")) row (first diagnostics)
                warm (build/profile-modules! root selected pool ["Probe"] jobs environment report)]
            (is (= ["Probe"] (vec (keys (get summary "module_seconds")))))
            (is (= 1 (count diagnostics))) (is (true? (get row "valid_quiet_runs")))
            (is (= #{"full" "header" "check" "profile"} (set (keys (get row "runs")))))
            (doseq [[mode result] (get row "runs")]
              (is (= 0 (get result "exit_code") (get result "raw_exit_code")) mode)
              (is (false? (get result "timed_out")))
              (is (false? (get result "reused")))
              (when-not (= mode "check")
                (doseq [suffix [".olean" ".olean.private" ".olean.server" ".ir" ".ilean" ".c"]]
                  (is (Files/isRegularFile (.resolve (.getParent (b/path (get result "receipt"))) (str "Module" suffix)) b/no-links)))))
            (is (every? #(true? (get % "reused")) (vals (get (first warm) "runs"))))
            (is (= (get-in row ["runs" "full" "outputs"]) (get-in (first warm) ["runs" "full" "outputs"])))
            (println "Actual checked Core-only Lake build and four native replays passed; all four warm receipts reused."))))
      (finally
        (with-open [paths (Files/walk root (make-array java.nio.file.FileVisitOption 0))]
          (doseq [path (reverse (sort (iterator-seq (.iterator paths))))] (Files/deleteIfExists path)))))))

(deftest actual-build-and-replay (native-scenario!))
(if (= "--scenario" (first *command-line-args*))
  (let [result (run-tests 'build-profile-native-test)]
    (shutdown-agents)
    (System/exit (if (zero? (+ (:fail result) (:error result))) 0 1)))
  (let [java (str (System/getProperty "java.home") "/bin/java")
        command [java "--enable-native-access=ALL-UNNAMED" "-XX:-UsePerfData" "-Xms32m" "-Xmx1536m" (str "-XX:ActiveProcessorCount=" (min 4 (resources/cpus)))
                 "-cp" (System/getProperty "java.class.path") "clojure.main" *file* "--scenario"]]
    (System/exit (driver/exit-code (driver/run! command {:timeout-ms 300000 :reject-orphans true})))))
