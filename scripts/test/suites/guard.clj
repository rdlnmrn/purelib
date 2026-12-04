(ns purelib.test.guard
  "The public Lake launcher keeps original SDK identities, reuses workers and preserves source failures."
  (:require [clojure.test :refer [deftest is]] [clojure.edn :as edn] [clojure.string :as str] [purelib.testing :as t]
            [purelib.artifacts.bytes :as b] [purelib.json :as j] [purelib.jvm :as jvm] [purelib.procfs :as procfs] [purelib.process :as process]
            [purelib.toolchain.guard :as module-guard] [purelib.toolchain.preparation :as preparation]
            [purelib.verification.stage :as stage])
  (:import [java.io OutputStream] [java.nio.file Files]))

(def examples @(load-file "scripts/test/toolchain/guard_sources.clj"))
(defn- select-cli! [root environment]
  (let [stderr (.resolve root "selection.stderr")
        result (t/run! [(str (.resolve (t/root) "scripts/toolchain/module_guard.sh")) "--prefix" (.resolve root "sdk") "--cache" (.resolve root "cache")]
                        {:environment environment :error stderr})]
    (b/require! (process/successful? result) (str (:out result) (b/read-text stderr)))
    (b/path (str/trim (:out result)))))
(defn- select! [root environment]
  (module-guard/prepare! (preparation/session environment) (t/root) (.resolve root "sdk") (.resolve root "cache")))
(defn- receipt-files []
  (let [directory (.resolve (t/root) ".lake/module-times/lean")]
    (if (Files/isDirectory directory b/no-links)
      (with-open [paths (Files/newDirectoryStream directory "*.json")]
        (into #{} (iterator-seq (.iterator paths))))
      #{})))
(defn- new-records [before compiler]
  (let [directory (.resolve (t/root) ".lake/module-times/lean")
        expected (str compiler)]
    (if (Files/isDirectory directory b/no-links)
      (with-open [paths (Files/newDirectoryStream directory "*.json")]
        (into {} (for [path (iterator-seq (.iterator paths))
                       :when (not (contains? before path))
                       :let [record (j/read-file path)]
                       :when (= expected (get-in record ["command" 0]))]
                   [path record])))
      {})))
(defn- service-records []
  (let [directory (.resolve (t/root) ".lake/module-times")]
    (if (Files/isDirectory directory b/no-links)
      (with-open [paths (Files/newDirectoryStream directory "service-*")]
        (into {} (for [path (iterator-seq (.iterator paths)) :let [file (.resolve path "SERVICE.json")]
                       :when (Files/isRegularFile file b/no-links)] [file (j/read-file file)]))) {})))

(deftest checked-launcher-and-preparation-share-the-symlinked-sdk-inventory
  (t/with-temp [root "checked-sdk-census-"]
    (t/put! root "headers/first.h" "first")
    (t/put! root "headers/nested/second.h" "second")
    (t/put! root "headers/nested/ignored" "other suffix")
    (let [outside (t/put! root "extra/third.h" "third")
          alias! (fn [name target]
                   (Files/createSymbolicLink (.resolve root name) target (make-array java.nio.file.attribute.FileAttribute 0)))
          selected (alias! "include" (.resolve root "headers"))
          _ (alias! "headers/linked.h" outside)
          _ (alias! "headers/unfollowed" (.getParent outside))
          expected (mapv #(str (.resolve selected %)) ["first.h" "linked.h" "nested/second.h"])
          project (t/root)
          classpath (str (.resolve project "scripts/bb") ":" (.resolve project "scripts/clojure/src"))
          expression (str "(require '[purelib.build.launcher] '[purelib.file-input :as file]) "
                          "(prn (mapv str (file/files-in (first *command-line-args*) true \".h\")))")
          result (t/exec! ["bb" "-cp" classpath "-e" expression (str selected)] {})]
      (is (= expected (mapv str (preparation/files-in selected true ".h"))))
      (is (= expected (edn/read-string (:out result)))))))

(deftest guard-selection-keeps-its-path-across-deadline-changes-and-rejects-invalid-numbers
  (t/with-temp [root "guard-selection-"]
    (t/put! root "sdk/bin/lean" "checked compiler metadata fixture")
    (t/put! root "sdk/bin/lake" "checked Lake metadata fixture")
    (Files/createDirectories (.resolve root "sdk/lib/lean") (make-array java.nio.file.attribute.FileAttribute 0))
    (let [first-path (select-cli! root (assoc t/*environment* "CCL_MODULE_TIMEOUT_SECONDS" "120"))
          second-path (select! root (assoc t/*environment* "CCL_MODULE_TIMEOUT_SECONDS" "300"))]
      (is (== 300 (get (j/read-file (.resolve second-path "MODULE-GUARD.json")) "module_timeout_seconds")))
      (is (= first-path second-path)))
    (is (thrown-with-msg? Exception #"finite number" (select! root (assoc t/*environment* "CCL_MODULE_TIMEOUT_SECONDS" "0x1p2"))))))

(deftest guarded-positional-leanir-preserves-driver-and-owns-timeout
  (t/with-temp [root "guarded-leanir-"]
    (t/put! root "sdk/bin/lean" "checked compiler metadata fixture")
    (t/put! root "sdk/bin/lake" "checked Lake metadata fixture")
    (let [legacy (select! root t/*environment*)
          synchronous (.resolve legacy "bin/lean")
          synchronous-sha (b/file-sha synchronous)
          legacy-entry (.resolve legacy "bin/leanir")
          driver-source "#!/bin/sh
case \"$1\" in
  *.success.irsetup.json)
    printf '%s\\n' \"$LEAN_PATH\" \"$LEAN_NUM_THREADS\" \"$CCL_REPLACEMENT_PROBE_DIR\" \\
      \"$CCL_REPLACEMENT_PROBE_REGISTRY\" \"$CCL_REPLACEMENT_PROBE_RESUME\" \"$CCL_REPLACEMENT_PROBE_RESUME_OUTCOME\" > \"$2\"
    printf '%s\\n' \"$3\" > \"$3\";;
  *.timeout.irsetup.json) trap 'exit 0' TERM; setsid sleep 60 & printf '%s\\n' \"$!\" > \"$1.pid\"; wait;;
  *.failure.irsetup.json) exit 23;;
  *) printf 'exact selected driver\\n';;
esac
"
          driver (t/executable! root "sdk/bin/leanir" driver-source)
          other-driver (t/executable! root "sdk/bin/alternate" driver-source)
          _ (Files/createSymbolicLink (.resolve legacy "bin/alternate") other-driver (make-array java.nio.file.attribute.FileAttribute 0))
          _ (Files/createSymbolicLink legacy-entry other-driver (make-array java.nio.file.attribute.FileAttribute 0))
          environment (-> t/*environment* (dissoc "CCL_MODULE_DIRECTORY" "CCL_MODULE_WORKERS")
                          (assoc "CCL_MODULE_TIMEOUT_SECONDS" "5" "LEAN_PATH" "selected import path"
                                 "LEAN_NUM_THREADS" "2" "PURELIB_COMPILER_THREADS" "1"
                                 "CCL_REPLACEMENT_PROBE_DIR" (str (.resolve root "compiler events"))
                                 "CCL_REPLACEMENT_PROBE_REGISTRY" "1" "CCL_REPLACEMENT_PROBE_RESUME" "1"
                                 "CCL_REPLACEMENT_PROBE_RESUME_OUTCOME" "1"))
          _ (is (thrown-with-msg? Exception #"invalid module guard code-generation entry point" (select! root environment)))
          _ (Files/delete legacy-entry)
          _ (Files/createSymbolicLink legacy-entry driver (make-array java.nio.file.attribute.FileAttribute 0))
          guard (select! root environment)
          entry (.resolve guard "bin/leanir")
          saved (j/read-file (.resolve guard "MODULE-GUARD.json"))
          before (receipt-files)
          args (fn [outcome] [(str (.resolve root (str "Owner node." outcome ".irsetup.json")))
                              (str (.resolve root "Owner node.ir"))
                              (str (.resolve root "Owner node.c"))])]
      (is (= legacy guard))
      (is (= synchronous (.resolve guard "bin/lean")))
      (is (= synchronous-sha (b/file-sha synchronous)))
      (is (not (Files/isSymbolicLink entry)))
      (is (= {"path" (str driver) "sha256" (b/file-sha driver)} (get saved "leanir")))
      (is (= (b/file-sha entry) (get-in saved ["execution_files" "leanir"])))
      (is (= (b/file-sha driver) (get-in saved ["helpers" (str driver)])))
      (is (= guard (select! root (assoc environment "CCL_MODULE_TIMEOUT_SECONDS" "120"))))
      (let [query (t/run! [entry "--version"] {:environment environment})]
        (is (= 0 (:raw-exit-code query)))
        (is (= "exact selected driver" (str/trim (:out query))))
        (is (empty? (new-records before driver))))
      (let [success (args "success") failure (args "failure") timeout (args "timeout")
            run (fn [arguments environment]
                  (t/run! (into [entry] arguments) {:environment environment}))
            selection (stage/run! "compile" (into [(str entry)] success)
                                  {:directory (.resolve root "diagnostic") :cwd root
                                   :environment (dissoc environment "CCL_MODULE_TIMEOUT_SECONDS")
                                   :input "/dev/null" :output-stream (OutputStream/nullOutputStream)
                                   :timeout-ms 120000 :grace-ms 15000})]
        (is (= [0 0 true] (mapv selection ["exit_code" "raw_exit_code" "children_reaped"])))
        (is (= ["selected import path" "2" (get environment "CCL_REPLACEMENT_PROBE_DIR") "1" "1" "1"]
               (str/split-lines (b/read-text (nth success 1)))))
        (is (= (nth success 2) (str/trim (b/read-text (nth success 2)))))
        (is (= 23 (:raw-exit-code (run failure environment))))
        (is (= 124 (:raw-exit-code (run timeout (assoc environment "CCL_MODULE_TIMEOUT_SECONDS" ".5")))))
        (is (nil? (procfs/stat (parse-long (str/trim (b/read-text (str (first timeout) ".pid")))))))
        (let [fresh (vals (new-records before driver))
              by-module (into {} (map #(vector (get % "module") %)) fresh)]
          (is (= 3 (count fresh)))
          (doseq [[arguments exit raw timed-out] [[success 0 0 false] [failure 23 23 false] [timeout 124 0 true]]
                  :let [report (by-module (first arguments))]]
            (is (= (into [(str driver)] arguments) (get report "command")))
            (is (= [exit raw timed-out] (mapv report ["exit_code" "raw_exit_code" "timed_out"]))))))
      (t/executable! root "sdk/bin/leanir" (str driver-source "# changed driver bytes\n"))
      (is (not= guard (select! root environment))))))

(deftest native-guard-keeps-timeout-status-and-cleans-up-detached-descendants
  (t/with-temp [root "native-guard-"]
    (doseq [[name source] examples] (t/executable! root (str "sdk/bin/" name) source))
    (Files/createDirectories (.resolve root "sdk/lib/lean") (make-array java.nio.file.attribute.FileAttribute 0))
    (let [guard (select! root t/*environment*)
          supervisor (str (.resolve guard "bin/purelib-supervise"))
          compiler (str (.resolve guard "bin/lean"))
          before (receipt-files)
          environment (-> t/*environment*
                          (dissoc "CCL_MODULE_DIRECTORY" "CCL_MODULE_WORKERS")
                          (assoc "PURELIB_NATIVE_BUILD" "1" "CCL_MODULE_TIMEOUT_SECONDS" ".15"))
          outcome (t/run! [supervisor "--" compiler "Timeout.lean"] {:environment environment})
          [report :as fresh] (vals (new-records before (.resolve root "sdk/bin/lean")))]
      (is (= 124 (:raw-exit-code outcome)))
      (is (= 1 (count fresh)))
      (is (= 0 (get report "raw_exit_code")))
      (is (= 124 (get report "exit_code")))
      (is (true? (get report "timed_out")))
      (let [pidfile (.resolve root "detached.pid")
            result (t/run! [supervisor "--" "sh" "-c"
                            "setsid sleep 60 & printf '%s\\n' \"$!\" > \"$1\"" "sh" (str pidfile)])]
        (is (= 1 (:raw-exit-code result)))
        (is (nil? (procfs/stat (parse-long (str/trim (b/read-text pidfile))))))))))

(deftest native-guard-preserves-earlier-receipts-on-publish-collision
  (t/with-temp [root "receipt-collision-"]
    (let [source (.resolve (t/root) "scripts/verification/supervise.c")
          supervisor (.resolve root "purelib-supervise")
          reports (.resolve root "reports")
          previous (str (j/encoded {"module" "Earlier.lean" "exit_code" 0
                                    "raw_exit_code" 0 "timed_out" false}) "\n")
          ;; Preoccupy the first real destination, leaving later link calls untouched.
          collision (t/put! root "collision.c"
                            "int __real_link(const char *, const char *);
int __wrap_link(const char *source, const char *target) {
    static int first = 1;
    if (first) {
        first = 0;
        if (__real_link(\"previous.json\", target) != 0) return -1;
    }
    return __real_link(source, target);
}
")
          command ["/bin/sh" "-c" "exit 17" "sh" "Collision.lean"]]
      (Files/createDirectories reports (make-array java.nio.file.attribute.FileAttribute 0))
      (t/put! root "previous.json" previous)
      (t/exec! ["cc" "-std=c11" "-O2" "-Wall" "-Wextra" "-Werror" source collision
                "-Wl,--wrap=link" "-o" supervisor] {:timeout-ms 120000})
      (let [result (t/run! (into [supervisor "--timeout" "2" "--module" reports "--"] command)
                           {:cwd root :environment (dissoc t/*environment* "CCL_MODULE_TIMEOUT_SECONDS")})]
        (is (= 17 (:raw-exit-code result)) (:out result))
        (with-open [stream (Files/newDirectoryStream reports)]
          (let [paths (vec (iterator-seq (.iterator stream)))
                receipts (into {} (map (fn [path]
                                        (let [row (j/read-file path)]
                                          [(get row "module") [path row]])) paths))
                earlier (first (get receipts "Earlier.lean"))
                current (second (get receipts "Collision.lean"))]
            (is (= 2 (count paths)))
            (is (every? #(re-matches #"module-.+\.json" (str (.getFileName %))) paths))
            (is (= #{"Earlier.lean" "Collision.lean"} (set (keys receipts))))
            (is (= previous (when earlier (b/read-text earlier))))
            (is (= command (get current "command")))
            (is (= 17 (get current "exit_code") (get current "raw_exit_code")))
            (is (false? (get current "timed_out")))))))))

(deftest ^{:memory-gib 4} public-lake-reuses-workers-preserves-raw-failures-and-reaps-crashed-compiler-descendants
  (t/with-temp [root "public-guard-"]
    (doseq [[name source] examples] (t/executable! root (str "sdk/bin/" name) source))
    (Files/createDirectories (.resolve root "sdk/lib/lean") (make-array java.nio.file.attribute.FileAttribute 0))
    (let [guard (select! root t/*environment*) compiler (.resolve root "sdk/bin/lean")
          command (jvm/command {:heap-mib 256 :cores 2} ["-m" "purelib.lint.cli" (str (.resolve guard "bin/lake"))])
          environment (-> t/*environment*
                          (dissoc "CCL_MODULE_DIRECTORY" "CCL_MODULE_WORKERS")
                          (assoc "LEAN_NUM_THREADS" "2"))
          options {:cwd root :environment environment}
          guard-path (str (.resolve guard "MODULE-GUARD.json"))
          guard-services (fn [] (filter #(= guard-path (get % "guard")) (vals (service-records))))
          metadata (t/exec! (conj command "--version") options)]
      (is (= "fixture Lake metadata\n" (:out metadata)))
      (is (empty? (guard-services)))
      (let [before (receipt-files) result (t/exec! (into command ["build" "success"]) options)
            fresh (vals (new-records before compiler))
            pools (guard-services)
            pool (first pools)]
        (is (= (mapv #(str "Module" % ".lean") (range 1 7)) (sort (str/split-lines (:out result)))))
        (is (= 6 (count fresh))) (is (= 1 (count pools))) (is (pos? (get pool "workers")))
        (is (every? #(some #{(get % "supervisor_pid")} (get pool "worker-pids")) fresh))
        (is (every? #(nil? (procfs/stat %)) (get pool "worker-pids"))))
      (let [single-env (assoc environment "LEAN_NUM_THREADS" "1")
            crash (.resolve root "crash")
            _ (Files/createDirectories crash (make-array java.nio.file.attribute.FileAttribute 0))
            abandoned (volatile! nil)
            before (receipt-files)
            failure-futs (mapv (fn [[mode expected raw]]
                                 (future
                                   [mode expected raw
                                    (t/run! (into command ["build" mode])
                                            (assoc options :environment
                                                   (assoc single-env "CCL_MODULE_TIMEOUT_SECONDS"
                                                          (if (= mode "timeout") ".15" "120"))))]))
                               [["timeout" 124 0] ["exit" 17 17] ["signal" 137 -9]])
            nested-fut (future
                         (t/exec! (into command ["build" "nested"])
                                  (assoc options :environment (assoc environment "GUARD_NESTED_COMPILER" (str (.resolve guard "bin/lean"))))))
            crash-fut (future
                        (t/run! (into command ["build" "crash"])
                                (assoc options :environment (assoc single-env "GUARD_CRASH_DIRECTORY" (str crash))
                                       :on-exit (fn [_]
                                                  (vreset! abandoned
                                                    (filterv (fn [name]
                                                               (let [pid (parse-long (str/trim (b/read-text (.resolve crash name))))]
                                                                 (some? (procfs/stat pid)))) ["leader" "orphan"]))))))
            outcomes (mapv deref failure-futs)
            nested-result @nested-fut
            crash-result @crash-fut
            fresh (vals (new-records before compiler))
            by-module (into {} (map (juxt #(get % "module") identity)) fresh)]
        (is (= 6 (count fresh)))
        (doseq [[mode expected raw result] outcomes
                :let [mod (case mode "timeout" "Timeout.lean" "exit" "Exit.lean" "signal" "Signal.lean")
                      row (get by-module mod)]]
          (is (= expected (:raw-exit-code result)) (:out result))
          (is (some? row) (str "missing receipt for " mod))
          (is (= raw (get row "raw_exit_code")))
          (is (= (= mode "timeout") (get row "timed_out"))))
        (is (= "Inner.lean\n" (:out nested-result)))
        (let [nested-rows (mapv by-module ["Nested.lean" "Inner.lean"])]
          (is (every? some? nested-rows))
          (is (= 2 (count (set (map #(get % "supervisor_pid") nested-rows))))))
        (is (= 137 (:raw-exit-code crash-result)) (:out crash-result))
        (is (= [] @abandoned) "the production guardian reaps both compilers before the outer owning wait")
        (let [crash-row (get by-module "Crash.lean")]
          (is (some? crash-row))
          (is (true? (get crash-row "interrupted")))
          (is (not= 0 (get crash-row "exit_code"))))))))
