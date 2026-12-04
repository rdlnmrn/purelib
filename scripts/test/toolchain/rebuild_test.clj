(ns rebuild-test
  "Synthetic source/header records test discovery and orchestration, without making proof claims."
  (:require [clojure.test :refer [deftest is run-tests]] [clojure.string :as str] [clojure.walk :as walk]
            [purelib.artifacts.bytes :as b] [purelib.json :as j] [purelib.kernel.inputs :as inputs]
            [purelib.toolchain.core-bootstrap :as core] [purelib.toolchain.epoch-job :as job]
            [purelib.toolchain.files :as f] [purelib.toolchain.preparation :as sdk]
            [purelib.toolchain.rebuild :as rebuild])
  (:import [java.nio.file Files Path FileVisitOption CopyOption]))
(defn temporary [function]
  (let [root (Files/createTempDirectory "core-rebuild-" (make-array java.nio.file.attribute.FileAttribute 0))]
    (try (function root)
      (finally (with-open [paths (Files/walk root (make-array FileVisitOption 0))]
                 (doseq [path (reverse (sort (iterator-seq (.iterator paths))))] (Files/deleteIfExists path)))))))
(defn put [root name contents]
  (let [path (f/child root name)] (sdk/mkdir! (.getParent path)) (spit (str path) contents) path))
(defn fixture [root]
  (let [base (sdk/mkdir! (f/child root "base")) compiler (put base "bin/lean" "not an executable compiler")
        original (put base "src/lean/M.lean" "original\n") _ (put base "src/lean/D.lean" "unchanged\n")
        driver (put root "controls/driver.lean" "synthetic driver")
        patch (put root "controls/M.patch" "--- a/M.lean\n+++ b/M.lean\n@@ -1 +1 @@\n-original\n+candidate\n")
        candidate (put root "candidate" "candidate\n")
        contexts (mapv (fn [module]
                         {:module module :package "fixture" :isModule true
                          :parts (into {} (for [part job/parts]
                                            [part (core/canonical-bind! (inputs/bindings)
                                                    (put base (str "lib/lean/" module part) (str "SYNTHETIC HEADER " module part)))]))
                          :headers (mapv (fn [phase] {:phase phase :ordered_imports (if (and (= module "M") (= phase ".ir")) [{:name "D" :flags [0 0 0]}] [])})
                                         job/parts)}) ["M" "D"])
        config {"schema" 1 "production_review_pending" false "upstream_compiler_sha256" (b/file-sha compiler)
                "upstream_native_tools" {"bin/lean" (b/file-sha compiler)} "project_boundary_roots" ["M"]
                "native_driver_imports" ["M"] "native_driver_source" "driver.lean" "native_driver_source_sha256" (b/file-sha driver)
                "native_bootstrap_modules" [] "native_replacements" []
                "sources" [{"module" "M" "patch" "M.patch" "original_source_sha256" (b/file-sha original)
                            "candidate_source_sha256" (b/file-sha candidate) "patch_sha256" (b/file-sha patch)}]}
        config-path (core/write-unchanged! (f/child root "controls/config.json") config)]
    {:root root :base base :config config :contexts contexts
     :options {:base base :config config-path :prefix (f/child root "prefix") :cache (f/child root ".lake/cache") :stop-after-native true}
     :counts (atom {:discovery 0 :native 0})}))
(defn invoke [fixture reader]
  (with-redefs [sdk/compiled! (fn [_ request]
                               (swap! (:counts fixture) update :discovery inc)
                               (is (= ["M"] (get request "modules"))) (is (true? (get request "contexts")))
                               {:contexts (:contexts fixture)})
                sdk/reader! (fn [& _] {"reader" reader})
                core/prepare! (fn [session base _ _config _ graph contexts sources originals]
                                (swap! (:counts fixture) update :native inc)
                                (is (= {"M" ["D"] "D" []} graph)) (is (= #{"M" "D"} (set (keys contexts))))
                                (is (= "candidate\n" (b/read-text (get-in sources ["M" "path"]))))
                                (let [originals (into {} (map (juxt #(get % "module") #(get % "immutable"))) originals)]
                                  (is (= "original\n" (b/read-text (get-in originals ["M" "path"]))))
                                  (is (= "unchanged\n" (b/read-text (get-in originals ["D" "path"])))))
                                (let [pin (core/canonical-bind! (:binding session) (f/child base "bin/lean"))
                                      workspace (inputs/bindings)
                                      _ (core/canonical-bind! workspace (put (:root fixture) "native-output" "completed output"))]
                                  {:host pin :archive {"archive" pin "objects" [] "archives" [] "object_archives" []}
                                   :workspace workspace}))]
    (rebuild/run! (:options fixture))))

(deftest cli-options-and-errors-preserve-the-driver-frontdoor
  (is (= {:jobs 2 :base "base" :config "cfg" :prefix "out" :cache "cache" :stop-after-native true}
         (rebuild/arguments ["--base=base" "--config" "cfg" "--prefix" "out" "--cache" "cache" "--jobs=2" "--stop-after-native"])))
  (doseq [args [[] ["--jobs" "2"] ["--base" "x" "--unknown" "x"] ["--stop-after-native=true"]]]
    (is (thrown? Exception (rebuild/arguments args)))))
(deftest cold-patching-and-code-or-review-changes-retain-the-semantic-workspace
  (temporary
    (fn [root]
      (let [fixture (fixture root) first-path (invoke fixture "first")
            first-record (j/read-file first-path) work (.getParent (.getParent ^Path first-path))
            source (f/child work "source/M.lean") before (b/read-text source)
            second-path (with-redefs [sdk/run! (fn [& _] (throw (ex-info "unexpected warm patch" {})))]
                          (invoke fixture "changed-reader"))]
        (is (= "COLD_BOOTSTRAP_NATIVE_RELINK_COMPLETE_PENDING_REGRESSIONS" (get first-record "status")))
        (is (not= first-path second-path))
        (is (= work (.getParent (.getParent ^Path second-path))))
        (is (= before (b/read-text source)))
        (is (= "unchanged\n" (b/read-text (f/child work "source/D.lean"))))
        (core/write-unchanged! (get-in fixture [:options :config]) (assoc (:config fixture) "production_review_pending" true))
        (let [third (with-redefs [sdk/run! (fn [& _] (throw (ex-info "review change recompiled a source" {})))] (invoke fixture "changed-reader"))]
          (is (= work (.getParent (.getParent ^Path third))))
          (is (not= second-path third)))
        (is (= {:discovery 3 :native 3} @(:counts fixture)))))))
(deftest legacy-cache-selection-validates-current-providers-and-original-sources
  (temporary
    (fn [root]
      (let [fixture (fixture root) first-path (invoke fixture "first") old-work (.getParent (.getParent ^Path first-path))
            legacy (f/child (get-in fixture [:options :cache]) "historical")
            saved (j/read-file (f/child old-work "BUILD-KEY.json"))]
        (Files/move old-work legacy (make-array CopyOption 0))
        (core/write-unchanged! (f/child legacy "BUILD-KEY.json") (dissoc saved "recipe"))
        (core/write-unchanged! (f/child legacy "CONTEXTS.json") {"rows" (walk/stringify-keys (:contexts fixture))})
        (core/write-unchanged! (f/child legacy "GRAPH.json") {"M" ["D"] "D" []})
        (core/write-unchanged! (f/child legacy "ORIGINAL.json")
                               {"rows" (vec (for [context (:contexts fixture) [part pin] (:parts context)]
                                              {"module" (:module context) "part" part "immutable" pin}))
                                "original_sources" (mapv #(hash-map "module" % "immutable"
                                                                   (core/canonical-bind! (inputs/bindings) (f/child (:base fixture) (str "src/lean/" % ".lean")))) ["M" "D"])})
        (let [path (with-redefs [sdk/run! (fn [& _] (throw (ex-info "legacy cache was unnecessarily rebuilt" {})))] (invoke fixture "current"))]
          (is (= legacy (.getParent (.getParent ^Path path))))
          (is (= "candidate\n" (b/read-text (f/child legacy "source/M.lean")))))))))
(deftest partial-patches-are-preserved-and-new-inputs-select-a-new-workspace
  (temporary
    (fn [root]
      (let [fixture (fixture root) first-path (invoke fixture "first") work (.getParent (.getParent ^Path first-path))
            source (f/child work "source/M.lean")]
        (spit (str source) "interrupted patch")
        (invoke fixture "first")
        (is (= "candidate\n" (b/read-text source)))
        (is (= ["interrupted patch"] (mapv b/read-text (filter #(str/includes? (str %) ".interrupted.") (sdk/files-in (.getParent source) false nil)))))
        (core/write-unchanged! (get-in fixture [:options :config]) (assoc (:config fixture) "source_scope" "changed mathematical recipe"))
        (is (not= work (.getParent (.getParent ^Path (invoke fixture "first")))))))))

(deftest native-only-inspection-leaves-unfinished-core-jobs-and-their-sources-alone
  (temporary
    (fn [root]
      (let [fixture (fixture root) initial (invoke fixture "first") work (.getParent (.getParent ^Path initial))
            directory (sdk/mkdir! (f/child work (str "epoch/jobs/M/" (apply str (repeat 64 "0")))))
            marker (f/child directory "STATE.json")
            state {"key" {"fixture" true} "status" "RUNNING"
                   "worker" {"namespace" -1 "pid" 999999 "start_ticks" "0" "pgid" 999999}}
            _ (core/write-unchanged! marker state) before (b/read-text marker)]
        (invoke fixture "native-only")
        (is (= before (b/read-text marker)))
        (is (= {:discovery 2 :native 2} @(:counts fixture)))
        (is (thrown-with-msg? Exception #"Cannot rule out worker"
              (invoke (assoc-in fixture [:options :stop-after-native] false) "full")))
        (is (= 2 (:native @(:counts fixture))))
        (let [source (f/child work "source/M.lean")]
          (spit (str source) "changed prior epoch input")
          (is (thrown-with-msg? Exception #"cannot repair a prior epoch source" (invoke fixture "native-only")))
          (is (= "changed prior epoch input" (b/read-text source))))
        (is (= before (b/read-text marker)))))))

(deftest existing-prefix-fast-path-rejects-an-incomplete-record-without-building
  (temporary
    (fn [root]
      (let [fixture (fixture root) target (get-in fixture [:options :prefix])
            receipt (f/child target "CORE-PREFIX.json")]
        (sdk/mkdir! target)
        (core/write-unchanged! receipt {"config" (core/canonical-bind! (inputs/bindings) (get-in fixture [:options :config]))
                                       "rows" [] "epoch_key" "not-a-complete-prefix"})
        (let [before (b/read-text receipt)]
          (is (thrown-with-msg? Exception #"incomplete existing prefix record"
                (invoke (assoc-in fixture [:options :stop-after-native] false) "first")))
          (is (= {:discovery 0 :native 0} @(:counts fixture)))
          (is (= before (b/read-text receipt))))))))

(deftest publication-refuses-input-and-native-output-mutations
  (doseq [changed ["controls/config.json" "native-output"]]
    (temporary
      (fn [root]
        (let [fixture (fixture root) original j/atomic-write!
              publish (fn [filename writer & [validate]]
                        (when (str/starts-with? (str (.getFileName (f/path filename))) "native-checkpoint.")
                          (spit (str (f/child root changed)) "changed during publication"))
                        (if validate (original filename writer validate) (original filename writer)))]
          (is (thrown? Exception (with-redefs [j/atomic-write! publish] (invoke fixture "first"))))
          (is (empty? (filter #(str/starts-with? (str (.getFileName ^Path %)) "native-checkpoint.")
                              (sdk/files-in (get-in fixture [:options :cache]) true ".json")))))))))

(let [result (run-tests 'rebuild-test)]
  (shutdown-agents)
  (System/exit (if (zero? (+ (:fail result) (:error result))) 0 1)))
