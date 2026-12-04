(ns checkpoints-test
  (:require [clojure.test :refer [deftest is run-tests]] [clojure.string :as str]
            [purelib.artifacts.bytes :as b]
            [purelib.json :as j] [purelib.kernel.inputs :as kernel]
            [purelib.verification.inputs :as inputs] [purelib.verification.checkpoints :as checkpoints]
            [purelib.verification.stage :as stage])
  (:import [java.nio.file Files Path CopyOption StandardCopyOption] [java.io ByteArrayOutputStream]))

(defn put! [root name text]
  (let [path (.resolve ^Path root ^String name)]
    (Files/createDirectories (.getParent path) (make-array java.nio.file.attribute.FileAttribute 0))
    (spit (str path) text) path))
(defn fixture [f]
  (let [root (Files/createTempDirectory "completion-inputs-" (make-array java.nio.file.attribute.FileAttribute 0))
        store (checkpoints/store (.resolve root ".lake/cache"))
        environment (apply dissoc (into {} (System/getenv)) ["LEAN_PATH" "LEAN_SYSROOT" "CCL_CORE_PREFIX"])
        ctx (inputs/context root environment store)]
    (try
      (inputs/capture! ctx ["git" "init" "-q"])
      (put! root ".gitignore" ".lake/\nSDK/\n") (put! root "source" "original source")
      (inputs/capture! ctx ["git" "add" ".gitignore" "source"])
      (f root ctx store)
      (finally
        (with-open [paths (Files/walk root (make-array java.nio.file.FileVisitOption 0))]
          (doseq [path (reverse (sort (iterator-seq (.iterator paths))))] (Files/deleteIfExists path)))))))
(defn small-runtime [_] {"runtime" "independent protocol fixture"})
(def options {:compiled true :affinity [0 2] :limits {:timeout-ms 300000 :grace-ms 15000}})
(def command ["/bin/true"])
(defn request [ctx] (inputs/with-batch! ctx #(inputs/request! % "fixture" command options)))
(defn success [root]
  {"name" "fixture" "command" command "exit_code" 0 "raw_exit_code" 0 "timed_out" false "interrupted" false
   "errors" [] "seconds" 0.1 "log" (str (put! root ".lake/runs/original.log" "complete output\n"))})

(deftest modular-tooling-requests-bind-the-selected-checker-bytes
  (fixture
    (fn [root context _]
      (let [revision (apply str (repeat 40 "a"))
            selected (str ".external/modular-checkers/con-leche-" revision "/con-leche")
            companion (str ".external/modular-checkers/con-ron-" revision "/con-ron")
            request! (fn [modular?]
                       (inputs/with-batch! context
                         #(inputs/request! % "modular-fixture" command
                            (assoc options :compiled false :sources {"fixture" "same"} :modular modular?))))]
        (put! root "scripts/verification/modular-checkers.json"
              (j/encoded {"checkers" {"con-leche" {"revision" revision}
                                      "con-ron" {"revision" revision}}}))
        (put! root selected "original checker bytes")
        (put! root companion "original companion checker bytes")
        (with-redefs [inputs/runtime! small-runtime]
          (let [bound (request! true) unrelated (request! false)]
            (put! root ".external/modular-checkers/unselected" "different tool")
            (is (= bound (request! true)))
            (put! root selected "changed checker bytes")
            (is (not= bound (request! true)))
            (let [changed (request! true)]
              (put! root companion "changed companion checker bytes")
              (is (not= changed (request! true))))
            (is (= unrelated (request! false)))))))))

(deftest the-live-input-ledger-is-reused-without-copying-or-rehashing-it
  (fixture
    (fn [root context _]
      (let [artifact (put! root ".lake/build/lib/lean/Fixture.olean.private" "observed")
            binding (kernel/bindings)
            sha (:sha256 (kernel/observe! binding artifact "compiled-input" true))]
        (inputs/adopt! context binding)
        (with-redefs [b/file-sha (fn [_] (throw (ex-info "reattached artifact rehashed" {})))]
          (is (= sha (inputs/hash! context artifact))))
        (is (identical? binding (:adopted @(:state context))))
        (is (empty? (:hashes @(:state context))))
        (spit (str artifact) "changed after freeze")
        (is (thrown-with-msg? Exception #"shared input changed" (inputs/hash! context artifact)))
        (is (thrown-with-msg? Exception #"changed invocation input" (inputs/adopt! context binding)))))))

(deftest one-census-round-shares-the-original-records-and-manifests
  (fixture
    (fn [root ctx _store]
      (put! root ".lake/build/lib/lean/Fixture.olean.private" "private protocol fixture")
      (let [snapshot inputs/snapshot! capture inputs/capture! compiled inputs/compiled! persist checkpoints/request-key!
            calls (atom {:snapshot 0 :census 0 :compiled 0 :runtime 0 :manifest 0})]
        (with-redefs [inputs/snapshot! (fn [ctx] (swap! calls update :snapshot inc) (snapshot ctx))
                      inputs/capture! (fn [ctx command]
                                        (when (= ["git" "ls-files"] (take 2 command)) (swap! calls update :census inc))
                                        (capture ctx command))
                      inputs/compiled! (fn [ctx] (swap! calls update :compiled inc) (compiled ctx))
                      inputs/runtime! (fn [_] (swap! calls update :runtime inc) (small-runtime nil))
                      checkpoints/request-key! (fn [& args] (swap! calls update :manifest inc) (apply persist args))]
          (let [requests (inputs/with-batch! ctx #(mapv (fn [n] (inputs/request! % (str "fixture-" n) command options)) (range 8)))]
            (is (= 1 (:snapshot @calls)))
            (is (= 2 (:census @calls)))
            (is (= 1 (:compiled @calls)))
            (is (= 1 (:runtime @calls)))
            (is (= (count (set (vals (get (first requests) "bindings")))) (:manifest @calls)))
            (is (apply = (map #(get % "bindings") requests)))))))))
(deftest unchanged-and-partially-changed-inventories-share-immutable-owners
  (fixture
    (fn [root ctx _]
      (let [first (put! root ".lake/parts/First.olean" "first") second (put! root ".lake/parts/Second.ir" "second")
            roots [(.getParent first)] before (inputs/tree! ctx roots [".olean" ".ir"])
            original-second (get before (str second))]
        (is (identical? before (inputs/tree! ctx roots [".olean" ".ir"])))
        (spit (str second) "changed second")
        (let [after (inputs/tree! ctx roots [".olean" ".ir"])]
          (is (identical? (get before (str first)) (get after (str first))))
          (is (not= original-second (get after (str second)))))
        (is (= original-second (get before (str second))))))))
(deftest in-place-new-removed-and-runtime-inputs-reject-the-round
  (fixture
    (fn [root ctx _]
      (let [artifact (put! root ".lake/build/lib/lean/Fixture.olean.private" "original")
            runtime (put! root "SDK/runtime.so" "runtime")]
        (with-redefs [inputs/runtime! (fn [ctx] {"runtime" (inputs/pin! ctx runtime)})]
          (doseq [mutate [#(spit (str artifact) "changed")
                           #(put! root ".lake/build/lib/lean/New.ir" "new")
                           #(Files/delete artifact)
                           #(put! root "new-source" "new source")
                           #(spit (str runtime) "changed runtime")]]
            (spit (str artifact) "original") (spit (str runtime) "runtime")
            (Files/deleteIfExists (.resolve root ".lake/build/lib/lean/New.ir")) (Files/deleteIfExists (.resolve root "new-source"))
            (is (thrown-with-msg? Exception #"changed during.*binding batch"
                  (inputs/with-batch! ctx (fn [ctx] (inputs/request! ctx "fixture" command options) (mutate)))))
            (is (nil? (:batch @(:state ctx))))))))))
(deftest source-census-observes-ignore-changes-and-batches-clean-up-errors
  (fixture
    (fn [root ctx _]
      (with-redefs [inputs/runtime! small-runtime]
        (put! root ".git/info/exclude" "hidden\n") (put! root "hidden" "present but excluded")
        (is (thrown-with-msg? Exception #"source inventory changed"
              (inputs/with-batch! ctx (fn [ctx] (inputs/request! ctx "fixture" command options) (put! root ".git/info/exclude" "")))))
        (is (thrown? InterruptedException (inputs/with-batch! ctx (fn [_] (throw (InterruptedException.))))))
        (is (nil? (:batch @(:state ctx))))
        (is (thrown-with-msg? Exception #"must not overlap" (inputs/with-batch! ctx #(inputs/with-batch! % (fn [_])))))
        (is (map? (request ctx)))))))
(deftest a-tracked-missing-source-cannot-reappear-during-a-binding-round
  (fixture
    (fn [root ctx _]
      (Files/delete (.resolve root "source"))
      (is (thrown-with-msg? Exception #"changed during input binding batch"
            (inputs/with-batch! ctx
              (fn [ctx]
                (is (= "missing" (get (inputs/sources! ctx) "source")))
                (put! root "source" "original source")))))
      (is (nil? (:batch @(:state ctx)))))))
(deftest dangling-and-directory-source-symlinks-cannot-retarget-during-a-binding-round
  (fixture
    (fn [root ctx _]
      (let [link (.resolve root "selected") directory (.resolve root ".lake/directory")
            missing (.resolve root ".lake/missing") other-missing (.resolve root ".lake/other-missing")]
        (Files/createDirectories directory (make-array java.nio.file.attribute.FileAttribute 0))
        (doseq [[before after] [[missing other-missing] [missing directory] [directory missing]]]
          (Files/createSymbolicLink link before (make-array java.nio.file.attribute.FileAttribute 0))
          (is (thrown-with-msg? Exception #"changed during input binding batch"
                (inputs/with-batch! ctx
                  (fn [ctx]
                    (is (= (str "symlink:" before) (get (inputs/sources! ctx) "selected")))
                    (Files/delete link)
                    (Files/createSymbolicLink link after (make-array java.nio.file.attribute.FileAttribute 0))))))
          (Files/delete link))
        (is (nil? (:batch @(:state ctx))))))))
(deftest replacing-a-source-with-the-same-bytes-invalidates-the-binding-round
  (fixture
    (fn [root ctx _]
      (let [source (.resolve root "source") replacement (put! root ".lake/replacement" (b/read-text source))]
        (is (thrown-with-msg? Exception #"changed during input binding batch"
              (inputs/with-batch! ctx
                (fn [ctx]
                  (inputs/sources! ctx)
                  (Files/move replacement source (into-array CopyOption [StandardCopyOption/ATOMIC_MOVE StandardCopyOption/REPLACE_EXISTING]))))))
        (is (= "original source" (b/read-text source)))
        (is (nil? (:batch @(:state ctx))))))))
(deftest a-new-unignored-source-invalidates-the-final-name-census
  (fixture
    (fn [root ctx _]
      (is (thrown-with-msg? Exception #"source inventory changed"
            (inputs/with-batch! ctx
              (fn [ctx]
                (is (not (contains? (inputs/sources! ctx) "new-source")))
                (put! root "new-source" "new source")))))
      (is (nil? (:batch @(:state ctx)))))))
(deftest absent-parts-and-symlink-retargets-invalidate-earlier-requests
  (fixture
    (fn [root ctx store]
      (with-redefs [inputs/runtime! small-runtime]
        (let [first (put! root "SDK/first" "first") second (put! root "SDK/second" "second") link (.resolve root "SDK/selected")
              args ["/bin/true" (str link)]]
          (Files/createSymbolicLink link first (make-array java.nio.file.attribute.FileAttribute 0))
          (let [before (inputs/with-batch! ctx #(inputs/request! % "fixture" args options))]
            (checkpoints/save! store before (assoc (success root) "command" args))
            (is (thrown? Exception
                  (inputs/with-batch! ctx (fn [ctx] (inputs/request! ctx "fixture" args options)
                                           (Files/delete link) (Files/createSymbolicLink link second (make-array java.nio.file.attribute.FileAttribute 0))))))
            (is (nil? (checkpoints/lookup! store (inputs/with-batch! ctx #(inputs/request! % "fixture" args options)))))))
        (doseq [suffix [".olean" ".olean.private" ".olean.server" ".ir"]]
          (let [before (request ctx)]
            (put! root (str ".lake/core-toolchain/lib/lean/Private" suffix) (str "part " suffix))
            (is (not= before (request ctx)))))))))
(deftest shared-corruption-rejects-and-recovers-without-poisoning-caches
  (fixture
    (fn [root ctx store]
      (with-redefs [inputs/runtime! small-runtime]
        (let [before (request ctx) key (get-in before ["bindings" "compiled"])
              manifest (.resolve ^Path (:directory store) (str "inputs/" key ".json"))]
          (checkpoints/save! store before (success root))
          (is (thrown? Exception
                (inputs/with-batch! ctx (fn [ctx] (inputs/request! ctx "fixture" command options) (spit (str manifest) "{\"corrupt\":true}")))))
          (is (nil? (checkpoints/lookup! store before)))
          (is (= before (request ctx)))
          (is (true? (get (checkpoints/lookup! store before) "reused"))))))))
(deftest completed-log-is-independent-and-corrupt-or-unsuccessful-results-reject
  (fixture
    (fn [root ctx store]
      (with-redefs [inputs/runtime! small-runtime]
        (let [req (request ctx) result (success root)]
          (doseq [[field value] [["exit_code" 1] ["raw_exit_code" -9] ["timed_out" true] ["interrupted" true]
                                 ["errors" ["cleanup failure"]] ["seconds" Double/NaN]]]
            (is (thrown-with-msg? Exception #"unsuccessful or incomplete" (checkpoints/save! store req (assoc result field value)))))
          (checkpoints/save! store req result)
          (Files/delete (b/path (get result "log")))
          (let [saved (checkpoints/lookup! store req)]
            (is (true? (get saved "reused"))) (is (= "complete output\n" (b/read-text (get saved "log"))))
            (spit (get saved "log") "corrupt retained output")
            (is (nil? (checkpoints/lookup! store req)))))))))
(deftest environment-limits-and-affinity-are-bound-without-plaintext-secrets
  (fixture
    (fn [_ ctx _]
      (with-redefs [inputs/runtime! small-runtime]
        (let [ctx (assoc ctx :environment (assoc (:environment ctx) "LEAN_CC" "private-test-value")) req (request ctx)]
          (is (not (str/includes? (pr-str req) "private-test-value")))
          (doseq [updated [(assoc-in options [:limits :timeout-ms] 120000) (assoc options :affinity [0])]]
            (is (not= req (inputs/with-batch! ctx #(inputs/request! % "fixture" command updated)))))
          (is (not= req (request (assoc ctx :environment (assoc (:environment ctx) "LEAN_CC" "changed"))))))))))
(deftest actual-runtime-stage-and-independent-reload-share-the-same-inputs
  (fixture
    (fn [root ctx store]
      (let [command ["/bin/sh" "-c" "printf 'actual verified stage\\n'"]
            before (inputs/with-batch! ctx #(inputs/request! % "fixture" command options))
            result (stage/run! "fixture" command {:cwd root :environment (:environment ctx) :directory (.resolve root ".lake/actual")
                                                   :output-stream (ByteArrayOutputStream.) :grace-ms 80})
            after (inputs/with-batch! ctx #(inputs/request! % "fixture" command options))]
        (is (= 0 (get result "exit_code"))) (is (= before after))
        (checkpoints/save! store before result)
        (is (= "actual verified stage\n" (b/read-text (get (checkpoints/lookup! (checkpoints/store (:directory store)) after) "log"))))))))

(deftest agent-launcher-paths-are-removed-from-the-bound-worker-environment
  (let [paths ["/home/user/.codex-profiles/bet/tmp/arg0-linux/codex-first"
               "/home/user/.codex-profiles/bet/packages/app-server-daemon/releases/1/codex-path"
               "/home/user/node_modules/@openai/codex/vendor/linux/codex-path"]
        kept "/sdk/bin::/usr/local/bin:/usr/bin:/tools/codex-path"
        first (inputs/execution-environment {"PATH" (str (str/join ":" paths) ":" kept) "LEAN_CC" "gcc"})
        second (inputs/execution-environment {"PATH" (str "/home/user/.codex-profiles/bet/tmp/arg0-linux/codex-second:" kept)
                                              "LEAN_CC" "gcc"})]
    (is (= first second {"PATH" kept "LEAN_CC" "gcc"}))
    (is (not= first (inputs/execution-environment {"PATH" "/other-sdk/bin:/usr/bin" "LEAN_CC" "gcc"})))
    (is (= {"LEAN_CC" "gcc"}
           (inputs/execution-environment {"LEAN_CC" "gcc"
                                          "ANTIGRAVITY_AGENT" "1"
                                          "ANTIGRAVITY_SOURCE_METADATA" "{\"stepIndex\":42}"
                                          "PURELIB_JOBSERVER_FIFO" "/tmp/js/fifo"
                                          "UNLISTED_HOST_VAR" "ignored"})))
    (is (= {} (inputs/execution-environment {})))))

(when-not (some-> (resolve (quote purelib.testing/*in-process*)) deref)
  (let [result (run-tests 'checkpoints-test)]
    (shutdown-agents)
    (System/exit (if (zero? (+ (:fail result) (:error result))) 0 1))))
