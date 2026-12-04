(ns build-profile-test
  (:require [clojure.test :refer [deftest is run-tests]] [clojure.string :as str]
            [purelib.profiling.build :as build] [purelib.artifacts.bytes :as b]
            [purelib.toolchain.files :as files] [purelib.json :as j]
            [purelib.process :as process] [purelib.verification.checkpoints :as checkpoints]
            [purelib.verification.lock :as lock] [purelib.verification.driver :as driver]
            [purelib.lint.cli :as lint]
            [purelib.verification.module-service :as compiler-service])
  (:import [java.nio.file Files Path] [java.io StringWriter ByteArrayOutputStream]))

(deftest root-builds-respect-the-nearest-lake-project
  (let [root (Files/createTempDirectory "project-boundary-" (make-array java.nio.file.attribute.FileAttribute 0))
        nested (.resolve root "fixture") child (.resolve nested "src")]
    (try
      (Files/createDirectories child (make-array java.nio.file.attribute.FileAttribute 0))
      (spit (str (.resolve nested "lakefile.toml")) "name = 'fixture'\n")
      (is (#'build/root-build? root root ["build"]))
      (is (not (#'build/root-build? root child ["build"])))
      (Files/delete (.resolve nested "lakefile.toml"))
      (is (#'build/root-build? root child ["build"]))
      (finally (Files/deleteIfExists (.resolve nested "lakefile.toml"))
               (Files/delete child) (Files/delete nested) (Files/delete root)))))

(def modules ["Purelib.A" "Purelib.B"])
(defn put! [root name text]
  (let [path (.resolve ^Path root ^String name)]
    (Files/createDirectories (.getParent path) (make-array java.nio.file.attribute.FileAttribute 0))
    (spit (str path) text) path))
(defn fixture [f]
  (let [root (Files/createTempDirectory "build-profile-space-α-" (make-array java.nio.file.attribute.FileAttribute 0))]
    (try
      (put! root ".gitignore" ".lake/\n")
      (put! root "Purelib/A.lean" "module\nimport Init\n")
      (put! root "Purelib/B.lean" "module\nimport Init\n")
      (put! root "scripts/run-lake.sh" "#!/bin/sh\nexit 0\n")
      (put! root "config.json" "{\"fixture\":true}\n")
      (doseq [args [["init" "--quiet" "--initial-branch=topic"] ["add" "."]
                    ["-c" "user.name=Build fixture" "-c" "user.email=build@example.invalid"
                     "-c" "commit.gpgsign=false" "-c" "core.hooksPath=/dev/null"
                     "-c" "maintenance.auto=false" "commit" "--quiet" "-m" "fixture"]]]
        (files/run! (into ["git" "-C" (str root)] args) {:capture? true}))
      (put! root ".lake/build/old" "previous compiled bytes")
      (f root)
      (finally
        (Thread/interrupted)
        (with-open [paths (Files/walk root (make-array java.nio.file.FileVisitOption 0))]
          (doseq [path (reverse (sort (iterator-seq (.iterator paths))))] (Files/deleteIfExists path)))))))
(def environment
  (assoc (into {} (System/getenv)) "LEAN_NUM_THREADS" "3"))
(def complete-log "✔ [1/2] Built Purelib.A (750ms)\n✔ [2/2] Built Purelib.B (30.0s)\n")
(defn options [root & [extra]]
  (merge {:environment environment :inventory (fn [] modules)
          :configuration [(.resolve ^Path root "config.json")]
          :build! (fn [_ _ directory]
                    (let [log (put! directory "build.log" complete-log)]
                      {"exit_code" 0 "raw_exit_code" 0 "timed_out" false "interrupted" false
                       "errors" [] "seconds" 1.25 "log" (str log)}))
          :profile! (fn [& _] (throw (Exception. "unexpected diagnostic compilation")))} extra))
(defn execute! [root args opts]
  (binding [*out* (StringWriter.)] (build/execute! root root args (options root opts))))
(defn reports [root]
  (let [directory (.resolve ^Path root ".lake/build-profiles")]
    (if-not (Files/isDirectory directory b/no-links) []
      (with-open [paths (Files/newDirectoryStream directory)]
        (vec (filter #(Files/isDirectory % b/no-links) (iterator-seq (.iterator paths))))))))
(defn run-report [root] (let [found (reports root)] (is (= 1 (count found))) (first found)))
(defn readable? [root name] (Files/isRegularFile (.resolve ^Path root ^String name) b/no-links))
(defn diagnostic [module quiet? profiler-code]
  {"module" module "valid_quiet_runs" quiet?
   "estimated_import_setup_seconds" 0.1 "estimated_declaration_seconds" 0.2 "estimated_emission_seconds" 0.3
   "runs" {"profile" {"exit_code" profiler-code "frames" []}}})
(defn competing-writer! [path]
  (driver/run! ["flock" "--nonblock" "--conflict-exit-code" "17" (str path) "true"]
               {:timeout-ms 10000 :grace-ms 1000}))

(deftest flags-retain-literal-lake-arguments
  (is (= {:arguments ["--wfail" "-K" "--cold" "build" "Purelib.A"] :profile true :cold true :threshold nil :profile-jobs nil}
         (build/flags ["--profile" "--wfail" "-K" "--cold" "build" "Purelib.A" "--cold"])))
  (is (= {:arguments ["build" "Purelib.A"] :profile true :cold false :threshold "15" :profile-jobs "2"}
         (build/flags ["--profile" "--threshold" "15" "--profile-jobs=2" "build" "Purelib.A"])))
  (is (= {:arguments ["build" "--" "--profile" "--cold"] :profile false :cold false :threshold nil :profile-jobs nil}
         (build/flags ["build" "--" "--profile" "--cold"])))
  (is (= {:arguments ["env" "lean" "--profile"] :profile false :cold false :threshold nil :profile-jobs nil}
         (build/flags ["env" "lean" "--profile"])))
  (is (= {:arguments ["--file" "--profile" "build"] :profile false :cold true :threshold nil :profile-jobs nil}
         (build/flags ["--file" "--profile" "--cold" "build"])))
  (is (true? (build/project-build? ["--wfail" "build" "Purelib.A"]))))

(deftest compilation-uses-the-admitted-pool-across-lake-entry-points
  (fixture
    (fn [root]
      (doseq [[arguments requested expected] [[["build" "Purelib.A"] 4 4]
                                             [["env" "java"] 4 4]
                                             [["env" "java"] 2 2]]]
        (let [selected {:client "fixture-client" :guard root :environment {"LEAN_NUM_THREADS" "8"}}
              retained (atom nil)]
          (with-redefs [compiler-service/budget (fn [_] {:workers requested})
                        compiler-service/with-workers! (fn [options f]
                                                         (reset! retained options)
                                                         (f {:directory "fixture-pool" :workers (:workers options)}))]
            (is (= expected (build/with-compilers! root selected arguments
                              (fn [pool environment]
                                (is (= "8" (get environment "LEAN_NUM_THREADS")))
                                (:workers pool))))))
          (is (= expected (:workers @retained))))))))
(deftest unsupported-contexts-cannot-preserve-or-remove-artifacts
  (fixture
    (fn [root]
      (doseq [args [["env" "lean"] ["--dir=/tmp/other" "build"] ["--file" "other" "build"]
                    ["--no-build" "build"] ["build" "--help"]]]
        (is (false? (build/project-build? args)))
        (is (thrown? Exception (execute! root (into ["--cold" "--profile"] args)
                          {:build! (fn [& _] (is false "unsupported command reached execution"))})))
        (is (= "previous compiled bytes" (b/read-text (.resolve root ".lake/build/old")))))
      (is (thrown? Exception (build/execute! root (.getParent root) ["--cold" "build"] (options root))))
      (is (empty? (reports root))))))

(deftest current-builds-and-no-build-checks-start-no-compiler-supervisors
  (fixture
    (fn [root]
      (doseq [probe [0 3 7]]
        (let [calls (atom []) pools (atom 0) selected {:lake "fixture-lake" :environment {}}]
          (with-redefs [build/select-sdk! (constantly selected)
                        lint/main! (fn [_ _ arguments _] (swap! calls conj arguments)
                                     (if (some #{"--no-build"} arguments) probe 0))
                        build/with-compilers! (fn [_ _ _ _ f] (swap! pools inc) (f nil {}))]
            (is (= (if (= 3 probe) 0 probe) (#'build/controller! root root ["build"])))
            (is (= (if (= 3 probe) 1 0) @pools))
            (is (= (if (= 3 probe) [["--no-build" "build"] ["build"]] [["--no-build" "build"]]) @calls)))))
      (with-redefs [compiler-service/with-workers! (fn [& _] (throw (Exception. "no-build started workers")))]
        (is (= :current (build/with-compilers! root {:client "fixture" :environment {}} ["--no-build" "build"]
                                             (fn [pool _] (is (nil? pool)) :current))))))))
(deftest invalid-resource-settings-reject-before-cold-mutation
  (fixture
    (fn [root]
      (doseq [args [["--cold" "--profile" "--profile-jobs" "0" "build"]
                    ["--cold" "--profile" "--profile-jobs" "5" "build"]
                    ["--cold" "--profile" "--profile-jobs" "bad" "build"]
                    ["--cold" "--profile" "--threshold" "-1" "build"]
                    ["--cold" "--profile" "--threshold" "NaN" "build"]
                    ["--cold" "--profile" "--threshold" "Infinity" "build"]]]
        (is (thrown? Exception (execute! root args {})))
        (is (= "previous compiled bytes" (b/read-text (.resolve root ".lake/build/old")))))
      (doseq [value ["0" "-1" "bad"]]
        (is (thrown? Exception (execute! root ["--cold" "--profile" "build"] {:environment (assoc environment "LEAN_NUM_THREADS" value)})))
        (is (= "previous compiled bytes" (b/read-text (.resolve root ".lake/build/old")))))
      (is (empty? (reports root))))))
(deftest scoped-cold-build-retains-old-store-and-measured-scope
  (fixture
    (fn [root]
      (let [calls (atom [])]
        (is (= 0 (execute! root ["--cold" "--wfail" "build" "Purelib.A"]
                           {:build! (fn [command env directory]
                                      (swap! calls conj [command env])
                                      (is (not (Files/exists (.resolve root ".lake/build") b/no-links)))
                                      (put! root ".lake/build/new" "fresh emitted bytes")
                                      (let [log (put! directory "build.log" "✔ [1/1] Built Purelib.A (1.0s)\n")]
                                        {"exit_code" 0 "raw_exit_code" 0 "timed_out" false "interrupted" false
                                         "errors" [] "seconds" 1.0 "log" (str log)}))})))
        (let [directory (run-report root) summary (j/read-file (.resolve directory "summary.json")) inputs (j/read-file (.resolve directory "inputs.json"))]
          (is (= "previous compiled bytes" (b/read-text (.resolve directory "preserved-build/old"))))
          (is (= "fresh emitted bytes" (b/read-text (.resolve root ".lake/build/new"))))
          (is (= {"Purelib.A" 1.0} (get summary "module_seconds")))
          (is (= ["Purelib.B"] (get summary "unmeasured_modules")))
          (is (= modules (get inputs "modules")))
          (is (true? (get inputs "cold"))))
        (let [[command env] (first @calls)]
          (is (= 1 (count (filter #{"--no-cache"} command))))
          (is (some #{"Purelib.A"} command))
          (is (not-any? #{"--cold" "--profile"} command))
          (is (= "3" (get env "LEAN_NUM_THREADS"))))))))
(deftest unscoped-cold-build-requires-every-configured-module-with-trailing-flags
  (doseq [args [["--cold" "build"] ["--cold" "build" "--quiet"]]]
    (fixture
      (fn [root]
        (is (thrown? Exception (execute! root args
                          {:build! (fn [_ _ directory]
                                     {"exit_code" 0 "raw_exit_code" 0 "timed_out" false "interrupted" false "errors" []
                                      "seconds" 1.0 "log" (str (put! directory "build.log" "✔ [1/1] Built Purelib.A (1.0s)\n"))})})))
        (let [directory (run-report root)]
          (is (= 0 (get (j/read-file (.resolve directory "result.json")) "raw_exit_code")))
          (is (not (readable? directory "summary.json")))
          (is (readable? directory "preserved-build/old")))))))
(deftest default-and-explicit-thresholds-select-in-measured-order
  (doseq [[threshold expected] [[nil ["Purelib.B"]] ["0" ["Purelib.B" "Purelib.A"]]]]
    (fixture
      (fn [root]
        (let [calls (atom [])
              args (cond-> ["--profile" "--profile-jobs" "1"] threshold (into ["--threshold" threshold]) true (into ["build" "Purelib.A" "Purelib.B"]))]
          (is (= 0 (execute! root args
                             {:environment environment :profile! (fn [selected jobs actual-env _]
                                                                   (swap! calls conj [selected jobs actual-env])
                                                                   (mapv #(diagnostic % true 0) selected))})))
          (let [[selected jobs actual-env] (first @calls)]
            (is (= expected selected)) (is (= 1 jobs)) (is (= "3" (get actual-env "LEAN_NUM_THREADS"))))
          (let [summary (j/read-file (.resolve (run-report root) "summary.json"))]
            (is (= {"Purelib.A" 0.75 "Purelib.B" 30.0} (get summary "module_seconds")))
            (is (= 30.75 (get summary "summed_module_seconds")))))))))
(deftest build-failures-and-watchdogs-retain-raw-status-without-diagnostics
  (doseq [[code raw timed-out interrupted errors] [[17 17 false false []] [124 0 true false []]
                                                  [137 -9 false false []] [1 0 false false ["pipe failed"]] [130 0 false true []]]]
    (fixture
      (fn [root]
        (is (= code (execute! root ["--cold" "--profile" "build"]
                            {:build! (fn [_ _ directory]
                                       {"exit_code" code "raw_exit_code" raw "timed_out" timed-out "interrupted" interrupted "errors" errors
                                        "seconds" 0.25 "log" (str (put! directory "build.log" complete-log))})})))
        (let [directory (run-report root) saved (j/read-file (.resolve directory "result.json"))]
          (is (= code (get saved "exit_code"))) (is (= raw (get saved "raw_exit_code")))
          (is (= timed-out (get saved "timed_out")))
          (is (= interrupted (get saved "interrupted")))
          (is (not (readable? directory "summary.json"))) (is (not (readable? directory "diagnostics.json")))
          (is (= "previous compiled bytes" (b/read-text (.resolve directory "preserved-build/old")))))))))
(deftest source-configuration-and-inventory-mutations-cannot-publish-success
  (doseq [mutation [:source :configuration :configuration-delete :inventory :explicit-verification]]
    (fixture
      (fn [root]
        (let [state (atom {:inventory modules :built false}) original (:build! (options root))]
          (is (thrown? Exception
                (execute! root ["--profile" "build" "Purelib.A"]
                  {:inventory #(:inventory @state)
                   :verify! #(when (and (:built @state) (= mutation :explicit-verification)) (throw (Exception. "new source census entry")))
                   :build! (fn [command env directory]
                             (let [result (original command env directory)]
                               (case mutation
                                 :source (put! root "Purelib/B.lean" "module\nimport Init\n-- concurrently changed\n")
                                 :configuration (put! root "config.json" "{\"fixture\":false}\n")
                                 :configuration-delete (Files/delete (.resolve root "config.json"))
                                 :inventory (do (put! root "Purelib/C.lean" "module\nimport Init\n") (swap! state update :inventory conj "Purelib.C"))
                                 :explicit-verification nil)
                               (swap! state assoc :built true)
                               result))})))
          (let [directory (run-report root)]
            (is (= 0 (get (j/read-file (.resolve directory "result.json")) "raw_exit_code")))
            (is (not (readable? directory "summary.json")))
            (is (not (readable? directory "diagnostics.json")))))))))
(deftest duplicate-timing-records-cannot-publish-summary-or-diagnostics
  (fixture
    (fn [root]
      (is (thrown? Exception (execute! root ["--profile" "build"]
                        {:build! (fn [_ _ directory]
                                   {"exit_code" 0 "raw_exit_code" 0 "timed_out" false "interrupted" false "errors" [] "seconds" 1.0
                                    "log" (str (put! directory "build.log" (str complete-log complete-log)))})})))
      (let [directory (run-report root)]
        (is (= 0 (get (j/read-file (.resolve directory "result.json")) "raw_exit_code")))
        (is (not (readable? directory "summary.json")))
        (is (not (readable? directory "diagnostics.json")))))))
(deftest optional-profiler-failure-is-separate-from-quiet-replay-failure
  (doseq [[quiet? profile-code expected] [[true 9 0] [false 0 1]]]
    (fixture
      (fn [root]
        (is (= expected (execute! root ["--profile" "build"]
                                {:profile! (fn [selected & _] (mapv #(diagnostic % quiet? profile-code) selected))})))
        (let [rows (j/read-file (.resolve (run-report root) "diagnostics.json"))]
          (is (= quiet? (get (first rows) "valid_quiet_runs")))
          (is (= profile-code (get-in rows [0 "runs" "profile" "exit_code"]))))))))
(deftest missing-duplicate-and-unsolicited-diagnostics-cannot-pass-the-request
  (doseq [[threshold returned] [[nil []] [nil [(diagnostic "Purelib.A" true 0)]]
                                [nil [(diagnostic "Purelib.B" true 0) (diagnostic "Purelib.B" true 0)]]
                                ["0" [(diagnostic "Purelib.A" true 0) (diagnostic "Purelib.B" true 0)]]]]
    (fixture
      (fn [root]
        (let [args (cond-> ["--profile"] threshold (into ["--threshold" threshold]) true (conj "build"))]
          (is (thrown? Exception (execute! root args
                            {:environment environment
                             :profile! (fn [& _] returned)}))))))))
(deftest inherited-writer-lock-survives-posix-exec-and-excludes-real-competitors
  (fixture
    (fn [root]
      (let [path (.resolve root ".lake/BUILD.lock")
            script (str (.resolve (b/path (System/getProperty "user.dir")) "scripts/test/profiling/build_test.clj"))
            java (str (System/getProperty "java.home") "/bin/java")]
        (lock/with-inheritable-lock! path
          (fn [fd]
            (is (= 17 (:raw-exit-code (competing-writer! path))))
            (is (= fd (lock/verify-inherited! path (str fd))))
            (let [result (driver/run! [java "--enable-native-access=ALL-UNNAMED" "-XX:-UsePerfData" "-Xms32m" "-Xmx256m"
                                      "-XX:ActiveProcessorCount=1" "-cp" (System/getProperty "java.class.path") "clojure.main"
                                      script "--lock-child" (str path) (str fd)]
                                     {:timeout-ms 30000 :grace-ms 1000})]
              (is (= 0 (:raw-exit-code result)))
              (is (not (:timed-out result))))))
        (is (= 0 (:raw-exit-code (competing-writer! path))))))))

(deftest quiet-builds-retain-console-bytes-and-replay-only-failures
  (fixture
    (fn [root]
      (doseq [[raw report-code missing? expected] [[0 0 false 0] [9 9 false 9] [17 0 false 1] [1 nil true nil]]]
        (let [directory (Files/createTempDirectory root "quiet-build-" (make-array java.nio.file.attribute.FileAttribute 0))
              errors (ByteArrayOutputStream.)
              invoke #(build/run-build! root ["fixture"] {} directory {:quiet true :error-stream errors})]
          (with-redefs [process/run! (fn [_ _ options]
                                     (is (nil? (:inherit-io options)))
                                     (Files/write (.resolve directory "build-console.log") (byte-array [0 65 -1]) (make-array java.nio.file.OpenOption 0))
                                     (when-not missing?
                                       (checkpoints/write! (.resolve directory "build-stage.json") {"exit_code" report-code "raw_exit_code" raw "errors" []}))
                                     {:raw-exit-code raw :timed-out false :cancelled false})]
            (if missing? (is (thrown? Exception (invoke))) (is (= expected (get (invoke) "exit_code")))))
          (is (= (if (zero? (or expected 1)) [] [0 65 -1]) (vec (.toByteArray errors))))
          (with-open [paths (Files/list directory)]
            (is (not-any? #(str/starts-with? (str (.getFileName ^Path %)) ".build-environment-") (iterator-seq (.iterator paths))))))))))

(when-not (some-> (resolve (quote purelib.testing/*in-process*)) deref)
  (if (= "--lock-child" (first *command-line-args*))
    (let [[_ filename fd] *command-line-args*]
      (lock/verify-inherited! (b/path filename) fd)
      (System/exit (if (= 17 (:raw-exit-code (competing-writer! filename))) 0 29)))
    (let [result (run-tests 'build-profile-test)]
      (shutdown-agents)
      (System/exit (if (zero? (+ (:fail result) (:error result))) 0 1)))))
