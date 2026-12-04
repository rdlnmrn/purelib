(ns profiling-costs-test
  (:require [clojure.test :refer [deftest is run-tests]] [clojure.string :as str]
            [purelib.profiling.costs :as costs] [purelib.profiling.trace :as trace] [purelib.artifacts.bytes :as b]
            [purelib.files :as files] [purelib.json :as j] [purelib.kernel.inputs :as inputs]
            [purelib.verification.checkpoints :as checkpoints])
  (:import [java.nio.file Files Path OpenOption] [java.util.concurrent CountDownLatch TimeUnit]))

(defn put! [root name contents]
  (let [path (.resolve ^Path root ^String name)]
    (Files/createDirectories (.getParent path) (make-array java.nio.file.attribute.FileAttribute 0))
    (Files/writeString path contents (make-array OpenOption 0)) path))
(defn quote-word [value] (str "'" (str/replace (str value) "'" "'\\''") "'"))
(defn fixture [f]
  (let [root (Files/createTempDirectory "clj-profile-costs-" (make-array java.nio.file.attribute.FileAttribute 0))
        compiler (put! root "toolchain/bin/lean" "fixture compiler")
        source (put! root "Purelib/A.lean" "module\n/- preamble -/\npublic import Init\nmeta import all Lean.Meta.FunInfo\n\nnamespace Owner\nend Owner\n")
        _ (doseq [name ["Init.olean" "Init.olean.private" "Init.olean.server" "Init.ir.sig" "Init.ir"]] (put! root (str "imports/" name) name))
        plugin (put! root "plugin.so" "plugin") dynlib (put! root "dynlib.so" "dynlib")
        _ (put! root "toolchain/lib/lean/libleanshared.so" "native runtime")
        setup (.resolve root "setup.json")
        command [(str compiler) (str source) "-o" (str (.resolve root "Lake.olean")) "-i" (str (.resolve root "Lake.ilean"))
                 "-c" (str (.resolve root "Lake.c")) "--setup" (str setup) "--json"]
        trace (.resolve root ".lake/build/lib/lean/Purelib/A.trace")]
    (try
      (checkpoints/write! setup {"importArts" {"Init" [[(str (.resolve root "imports/Init.olean"))]
                                                               [(str (.resolve root "imports/Init.ir.sig"))]]}
                                 "plugins" [{"path" (str plugin)}] "dynlibs" [(str dynlib)]})
      (checkpoints/write! trace {"log" [{"message" (str ".> LEAN_PATH=" (quote-word "a path") " CCL_MODULE_DIRECTORY=obsolete "
                                                         (str/join " " (map quote-word command)))}]})
      (f root {:compiler compiler :source source :setup setup :trace trace :command command})
      (finally
        (Thread/interrupted)
        (with-open [paths (Files/walk root (make-array java.nio.file.FileVisitOption 0))]
          (doseq [path (reverse (sort (iterator-seq (.iterator paths))))] (Files/deleteIfExists path)))))))
(defn mode [command]
  (cond (some #{"-Dtrace.profiler=true"} command) "profile"
        (some #(str/ends-with? % "/Header.lean") command) "header"
        (some #{"-o"} command) "full" :else "check"))
(defn runner [calls behavior]
  (fn [{:keys [command directory environment] :as request}]
    (let [mode (mode command) overrides (or (behavior mode request) {})
          report (merge {"exit_code" 0 "raw_exit_code" 0 "timed_out" false "interrupted" false "errors" []
                         "seconds" ({"full" 4.0 "header" 1.0 "check" 3.0 "profile" 5.0} mode)} overrides)
          receipt (.resolve ^Path directory "worker.json")]
      (swap! calls conj {:mode mode :request request})
      (is (= "8" (get environment "LEAN_NUM_THREADS")))
      (is (= "current" (get environment "CCL_MODULE_DIRECTORY")))
      (is (some #{"-DwarningAsError=true"} command))
      (when (zero? (get report "exit_code"))
        (doseq [[option suffix] [["-o" ".olean"] ["-i" ".ilean"] ["-c" ".c"]]
                :let [index (.indexOf ^java.util.List command option)] :when (not (neg? index))]
          (let [path (b/path (nth command (inc index)))]
            (is (.startsWith path ^Path directory))
            (Files/writeString path (str "emitted " suffix) (make-array OpenOption 0))
            (when (= suffix ".olean")
              (doseq [name ["Module.olean.private" "Module.olean.server" "Module.ir.sig" "Module.ir"]] (put! directory name name))))))
      (put! directory "output.log" (if (= mode "profile") "[Kernel] [0.123] frame\n  [Elab.step] [0.005] nested\n" "quiet\n"))
      (checkpoints/write! receipt report)
      (assoc report "receipt" (str receipt)))))
(defn context [root calls behavior]
  (costs/context root (.resolve ^Path root "cache") 8 {"CCL_MODULE_DIRECTORY" "current" "CCL_MODULE_WORKERS" "2"}
                 (runner calls behavior) {:producer "fixture-profile-v1"}))

(deftest literal-shell-and-compiler-context
  (is (= ["a\nb"] (trace/shell-words "a\\\nb")))
  (is (= ["a\\$b" "ab" "" "$(touch nope);#literal"] (trace/shell-words "\"a\\$b\" 'a'\"b\" '' '$(touch nope);#literal'")))
  (is (thrown? Exception (trace/shell-words "unclosed'")))
  (fixture (fn [_ {:keys [trace command]}]
             (is (= [command {"LEAN_PATH" "a path" "CCL_MODULE_DIRECTORY" "obsolete"}] (trace/compiler-command trace (j/read-file trace))))
             (is (thrown? Exception (trace/compiler-command trace {"log" []})))
             (is (thrown? Exception (trace/compiler-command trace {"log" [{"message" ".> lean --setup x -o y"} {"message" ".> lean --setup x -o y"}]}))))))
(deftest real-lexical-header-and-fresh-timings
  (let [header "module\r\n/- import Fake -/\r\npublic import Init\r\nmeta import all\r\n  Lean.Meta.FunInfo\r\n  «Name with spaces»\r\n"
        body "\r\ndef example := r#\"\nimport AlsoFake\n\"#\n/-\nimport Bad\n-/\n"]
    (is (= header (costs/import-header "fixture" (str header body)))))
  (is (thrown? Exception (costs/import-header "fixture" "module\n/- import Fake -/\ndef x := 1\n")))
  (is (= {"Purelib.A" 0.75 "Purelib.B" 5.0}
         (costs/timings "✔ [1/3] Built Purelib.A (750ms)\n✔ [2/3] Built Purelib.B (5.0s)\n" ["Purelib.A" "Purelib.B" "Purelib.C"])))
  (is (thrown? Exception (costs/timings "[1/1] Built Purelib.A (1s)\n[2/2] Built Purelib.A (2s)" ["Purelib.A"]))))
(deftest complete-modes-cache-and-single-input-preparation
  (fixture
    (fn [root _]
      (let [calls (atom []) ctx (context root calls (fn [& _])) reads (atom []) original files/read!
            result (with-redefs [files/read! (fn [binding path role] (swap! reads conj role) (original binding path role))]
                     (costs/module! ctx "Purelib.A"))]
        (is (= ["full" "header" "check" "profile"] (mapv :mode @calls)))
        (is (= ["profile-compiler-trace" "profile-compiler-setup" "profile-source"] @reads))
        (is (true? (get result "valid_quiet_runs")))
        (is (= 1.0 (get result "estimated_import_setup_seconds")))
        (is (= 2.0 (get result "estimated_declaration_seconds")))
        (is (= 1.0 (get result "estimated_emission_seconds")))
        (is (= "Kernel" (get-in result ["runs" "profile" "frames" 0 "kind"])))
        (is (not (Files/exists (.resolve root "Lake.olean") b/no-links)))
        (is (not (contains? (get-in result ["runs" "full" "inputs" "environment"]) "CCL_MODULE_DIRECTORY")))
        (is (every? #(true? (get % "reused")) (vals (get (costs/module! ctx "Purelib.A") "runs"))))
        (is (= 4 (count @calls)))))))
(deftest new-optional-artifacts-and-runtime-membership-must-not-escape-binding
  (fixture
    (fn [root _]
      (Files/delete (.resolve root "imports/Init.ir"))
      (let [calls (atom []) ctx (context root calls (fn [& _])) first (costs/run! ctx "Purelib.A" "full")]
        (is (nil? (get-in first ["inputs" "files" (str (.resolve root "imports/Init.ir"))])))
        (put! root "imports/Init.ir" "appeared")
        (is (thrown? Exception (costs/run! ctx "Purelib.A" "header")))
        (is (= 1 (count @calls)))
        (let [fresh (context root calls (fn [& _])) second (costs/run! fresh "Purelib.A" "full")]
          (is (not= (get first "receipt") (get second "receipt")))
          (put! root "toolchain/lib/lean/libnewshared.so" "new runtime")
          (is (thrown? Exception (costs/run! fresh "Purelib.A" "header"))))))))
(deftest existing-controller-input-hashes-and-bindings-are-reused
  (fixture
    (fn [root {:keys [source setup trace]}]
      (let [calls (atom []) binding (inputs/bindings)
            _ (doseq [path [source setup trace]] (inputs/observe! binding path "controller-input" true))
            ctx (costs/context root (.resolve root "cache") 8 {"CCL_MODULE_DIRECTORY" "current" "CCL_BUILD_LOCK_FD" "9"}
                               (runner calls (fn [& _])) {:producer "same-controller" :binding binding})
            result (with-redefs [files/read! (fn [& _] (throw (Exception. "rehashed controller input")))]
                     (costs/run! ctx "Purelib.A" "full"))]
        (is (identical? binding (:binding ctx)))
        (is (= 0 (get result "exit_code")))
        (is (contains? (:rows @binding) (str source)))
        (is (not (contains? (get-in result ["inputs" "environment"]) "CCL_BUILD_LOCK_FD")))))))
(deftest prepared-modules-retain-their-source-root-under-shared-sdk-bindings
  (fixture
    (fn [left _]
      (fixture
        (fn [right _]
          (let [calls (atom []) binding (inputs/bindings)
                context-for (fn [root] (costs/context root (.resolve ^Path root "cache") 8 {"CCL_MODULE_DIRECTORY" "current"}
                                                     (runner calls (fn [& _])) {:producer "shared-sdk-producer" :binding binding}))
                first (costs/run! (context-for left) "Purelib.A" "full") second (costs/run! (context-for right) "Purelib.A" "full")]
            (is (contains? (get-in first ["inputs" "files"]) (str (.resolve left "Purelib/A.lean"))))
            (is (contains? (get-in second ["inputs" "files"]) (str (.resolve right "Purelib/A.lean"))))
            (is (= (str (.resolve right "Purelib/A.lean")) (get-in second ["inputs" "command" 1])))
            (is (not= (get first "receipt") (get second "receipt")))
            (is (= 2 (count @calls)))))))))
(deftest selected-compiler-cannot-be-bypassed-by-a-prepared-or-warm-cache-hit
  (fixture
    (fn [root {:keys [compiler]}]
      (let [calls (atom []) original (context root calls (fn [& _]))
            selected (assoc original :options (assoc (:options original) :compiler compiler))
            first (costs/run! selected "Purelib.A" "full")
            shim (.resolve root "other-guard/bin/lean")]
        (Files/createDirectories (.getParent shim) (make-array java.nio.file.attribute.FileAttribute 0))
        (Files/createSymbolicLink shim compiler (make-array java.nio.file.attribute.FileAttribute 0))
        (is (true? (get (costs/run! selected "Purelib.A" "full") "reused")))
        (is (Files/isSameFile shim compiler))
        (let [different (costs/context root (.resolve root "cache") 8 {"CCL_MODULE_DIRECTORY" "current"}
                                       (runner calls (fn [& _])) {:producer "fixture-profile-v1" :binding (:binding selected) :compiler shim})]
          (is (thrown-with-msg? Exception #"selected checked compiler" (costs/run! different "Purelib.A" "full"))))
        (is (= 1 (count @calls)))
        (is (Files/isRegularFile (b/path (get first "receipt")) b/no-links))))))
(deftest exact-output-inventory-corruption-and-no-stale-retry
  (fixture
    (fn [root _]
      (let [calls (atom []) ctx (context root calls (fn [& _])) first (costs/run! ctx "Purelib.A" "full")
            receipt (b/path (get first "receipt")) artifact (.resolve (.getParent receipt) "Module.ir")]
        (Files/delete artifact)
        (checkpoints/write! receipt (update (j/read-file receipt) "outputs" dissoc "Module.ir"))
        (is (thrown? Exception (costs/run! ctx "Purelib.A" "full")))
        (is (= 1 (count @calls)))))))
(deftest profiler-failure-does-not-invalidate-quiet-success-or-become-reusable
  (fixture
    (fn [root _]
      (let [calls (atom []) behavior (fn [mode _] (when (= mode "profile") {"exit_code" 9 "raw_exit_code" 9}))
            first (costs/module! (context root calls behavior) "Purelib.A")
            second (costs/module! (context root calls behavior) "Purelib.A")]
        (is (true? (get first "valid_quiet_runs")))
        (is (= 9 (get-in first ["runs" "profile" "raw_exit_code"])))
        (is (str/ends-with? (get-in first ["runs" "profile" "receipt"]) "failure.json"))
        (is (not= (get-in first ["runs" "profile" "receipt"]) (get-in second ["runs" "profile" "receipt"])))
        (is (= 5 (count @calls)))))))
(deftest timed-out-zero-stops-the-invocation-and-retains-prior-success
  (fixture
    (fn [root _]
      (let [calls (atom []) ctx (context root calls (fn [mode _] (when (= mode "header") {"exit_code" 124 "raw_exit_code" 0 "timed_out" true})))
            error (try (costs/module! ctx "Purelib.A") nil (catch Exception error error)) result (:result (ex-data error))]
        (is (true? (:timed-out (ex-data error))))
        (is (= 0 (get result "raw_exit_code")))
        (is (= 124 (get result "exit_code")))
        (is (= ["full" "header"] (mapv :mode @calls)))
        (is (= {"raw_exit_code" 0 "timed_out" true "interrupted" false "errors" []}
               (j/read-file (.resolve (.getParent (b/path (get result "receipt"))) "exit.json"))))
        (is (thrown? Exception (costs/run! ctx "Purelib.A" "check")))
        (is (true? (get (costs/run! (context root calls (fn [& _])) "Purelib.A" "full") "reused")))))))
(deftest raw-exit-precedes-post-wait-input-validation
  (fixture
    (fn [root _]
      (let [calls (atom []) base (runner calls (fn [& _]))
            ctx (assoc (context root calls (fn [& _])) :runner
                       (fn [request] (let [report (base request)] (put! root "Purelib/A.lean" "changed after owning wait") report)))
            error (try (costs/run! ctx "Purelib.A" "full") nil (catch Exception error error))
            pending (b/path (:directory (ex-data error)))]
        (is (str/includes? (.getMessage error) "changed invocation input"))
        (is (= 0 (get (j/read-file (.resolve pending "exit.json")) "raw_exit_code")))
        (is (Files/isRegularFile (.resolve pending "failure.json") b/no-links))
        (is (not (Files/exists (.resolve pending "result.json") b/no-links)))))))
(deftest incomplete-attempt-artifacts-cannot-satisfy-a-later-emission
  (fixture
    (fn [root _]
      (let [calls (atom []) failed-runner (runner calls (fn [& _] {"exit_code" 9 "raw_exit_code" 9}))
            first-ctx (assoc (context root calls (fn [& _])) :runner
                             (fn [request] (let [report (failed-runner request)]
                                             (doseq [name costs/emitted] (put! (:directory request) name "stale incomplete emission")) report)))
            first (costs/run! first-ctx "Purelib.A" "full")
            previous (.resolve (.getParent (b/path (get first "receipt"))) "Module.ir")
            base (runner calls (fn [& _]))
            next-ctx (assoc (context root calls (fn [& _])) :runner
                            (fn [request] (let [report (base request)] (Files/delete (.resolve ^Path (:directory request) "Module.ir")) report)))
            error (try (costs/run! next-ctx "Purelib.A" "full") nil (catch Exception error error))]
        (is (= "stale incomplete emission" (b/read-text previous)))
        (is (str/includes? (.getMessage error) "missing emitted artifact"))
        (is (not= (str (.getParent previous)) (:directory (ex-data error))))
        (is (= 0 (get (j/read-file (.resolve (b/path (:directory (ex-data error))) "exit.json")) "raw_exit_code")))
        (is (= 2 (count @calls)))))))
(defn second-module! [root {:keys [command]}]
  (let [source (put! root "Purelib/B.lean" "module\nimport Init\nnamespace Second\nend Second\n")
        trace (.resolve root ".lake/build/lib/lean/Purelib/B.trace")]
    (checkpoints/write! trace {"log" [{"message" (str ".> " (str/join " " (map quote-word (assoc command 1 (str source)))))}]})))
(deftest coordinator-order-and-immediate-cancellation
  (fixture
    (fn [root spec]
      (second-module! root spec)
      (let [calls (atom []) ctx (context root calls (fn [mode request]
                                                   (when (and (= mode "full") (some #(str/ends-with? % "/A.lean") (:command request))) (Thread/sleep 50))))
            result (costs/selected! ctx ["Purelib.A" "Purelib.B"] 2)]
        (is (= ["Purelib.A" "Purelib.B"] (mapv #(get % "module") result)))
        (is (= 8 (count @calls))))))
  (fixture
    (fn [root spec]
      (second-module! root spec)
      (let [calls (atom []) started (CountDownLatch. 1)
            ctx (context root calls (fn [mode request]
                                      (when (= mode "full")
                                        (if (some #(str/ends-with? % "/A.lean") (:command request))
                                          (do (.countDown started) (Thread/sleep 10000) nil)
                                          (do (.await started 2 TimeUnit/SECONDS) {"exit_code" 124 "raw_exit_code" 0 "timed_out" true})))))
            before (System/nanoTime)
            error (try (costs/selected! ctx ["Purelib.A" "Purelib.B"] 2) nil (catch Exception error error))]
        (is (true? (:timed-out (ex-data error))))
        (is (< (/ (- (System/nanoTime) before) 1e9) 3))
        (is (= ["full"] (mapv :mode @calls)))))))

(when-not (some-> (resolve (quote purelib.testing/*in-process*)) deref)
  (let [result (run-tests 'profiling-costs-test)]
    (shutdown-agents)
    (System/exit (if (zero? (+ (:fail result) (:error result))) 0 1))))
