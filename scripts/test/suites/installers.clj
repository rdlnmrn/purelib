(ns purelib.test.installers
  "Native frontend and Lake installers retain checked work and their actual compiler behavior."
  (:require [clojure.test :refer [deftest is]] [clojure.string :as str] [purelib.testing :as t]
            [purelib.testing.sdk :as sdk] [purelib.jvm :as jvm]
            [purelib.toolchain.files :as tf] [purelib.toolchain.lake :as lake]
            [purelib.toolchain.preparation :as preparation] [purelib.toolchain.sdk :as toolchain-sdk]
            [purelib.artifacts.bytes :as b] [purelib.json :as j])
  (:import [java.nio.file Files]
           [java.util.concurrent Callable ExecutionException Executors Future TimeUnit]))

(defn- run-parallel! [tasks]
  (let [tasks (vec tasks)
        pool (Executors/newFixedThreadPool (max 1 (count tasks)))]
    (try
      (let [futs (mapv (fn [f] (.submit pool ^Callable (bound-fn [] (f)))) tasks)]
        (mapv (fn [^Future fut]
                (try (.get fut)
                     (catch ExecutionException e (throw (or (.getCause e) e)))))
              futs))
      (finally
        (.shutdownNow pool)
        (.awaitTermination pool 15 TimeUnit/SECONDS)))))

(def frontend-examples @(load-file "scripts/test/toolchain/frontend_sources.clj"))
(defn- select-via! [via kind prefix cache & [config timeout]]
  (if (= via :in-process)
    (let [root (t/root)
          selected (case kind
                     "lake" (lake/prepare! (preparation/session t/*environment*) prefix cache
                                           (or config (tf/child root "scripts/toolchain/lake.json")))
                     "frontend" (let [args (cond-> ["frontend" "--prefix" (str prefix) "--cache" (str cache)]
                                             config (into ["--config" (str config)]))
                                      out (java.io.StringWriter.)
                                      err (java.io.StringWriter.)
                                      code (binding [*out* out *err* err] (toolchain-sdk/main! args))]
                                  (b/require! (zero? code) (str "installer failed: " err out))
                                  (b/path (last (str/split-lines (str/trim (str out)))))))]
      (b/require! (Files/exists selected b/no-links) (str "installer did not publish its selected path: " selected))
      selected)
    (let [base (case via
                 :shell [(str (.resolve (t/root) (str "scripts/toolchain/prepare_" kind ".sh")))]
                 :jvm (jvm/command {:heap-mib 1024 :cores 8} ["-m" "purelib.toolchain.sdk" kind]))
          command (cond-> (into base ["--prefix" (str prefix) "--cache" (str cache)])
                    config (into ["--config" (str config)]))
          result (t/exec! command (cond-> {} timeout (assoc :timeout-ms timeout)))
          selected (b/path (last (str/split-lines (str/trim (:out result)))))]
      (b/require! (Files/exists selected b/no-links) (str "installer did not publish its selected path: " (:out result))) selected)))
(defn- select! [kind prefix cache & [config timeout]]
  (select-via! :in-process kind prefix cache config timeout))
(defn- files [root pattern]
  (with-open [paths (Files/walk root (make-array java.nio.file.FileVisitOption 0))]
    (vec (filter #(and (Files/isRegularFile % b/no-links) (re-find pattern (str (.relativize root %))))
                 (iterator-seq (.iterator paths))))))
(defn- stamps [paths] (into {} (map #(vector (str %) (Files/getLastModifiedTime % b/no-links)) paths)))
(defn- selection-record [cache selected]
  (.resolve cache (str (first (str/split (str (.getFileName selected)) #"\.")) ".json")))

(deftest ^{:kernel true :memory-gib 6} frontend-reuses-combined-selection-and-retains-kernel-and-visibility-controls
  (t/with-temp [root "frontend-installer-"]
    (let [core (sdk/core-prefix) cache (.resolve root "cache") prefix (select-via! :shell "frontend" core cache)
          verdicts (files cache #"^accepted-core/[0-9a-f]+[.]json$") original (stamps verdicts)
          environment (assoc t/*environment* "LEAN_SYSROOT" (str prefix) "LEAN_PATH" (str prefix "/lib/lean") "LEAN_NUM_THREADS" "8")]
      (is (= core prefix))
      (is (= 1 (count verdicts)))
      (is (= prefix (select! "frontend" core cache)))
      (is (= original (stamps verdicts)))
      (doseq [[name expected result]
              (mapv deref
                (mapv (fn [[name expected]]
                        (future
                          (let [source (t/put! root (str name ".lean") (get frontend-examples name))]
                            [name expected
                             (t/run! [(.resolve prefix "bin/lean") "-R" root "-DwarningAsError=true" "-c" (.resolve root (str name ".c")) source]
                                     {:environment environment :timeout-ms 120000})])))
                      [["SharedProof" 0] ["HiddenType" 1]]))]
        (is (= expected (:raw-exit-code result)) (:out result))
        (when (pos? expected) (is (str/includes? (:out result) "Compilation failed")))))))

(def ^:private support-aliases-script
  "
script checkNativeAliases do
  let workspace ← getWorkspace
  let some lib := workspace.findLeanLib? `Support
    | throw (IO.userError \"missing original Support library\")
  let some mod := workspace.findModule? `Support.Root
    | throw (IO.userError \"missing original Support.Root module\")
  let retained ← mkJobQueue
  let check : FetchM (Nat × Nat) := do
    let objectAlias : PartialBuildKey := `@helpers/+Support.Root:c.o.export
    let libAlias : PartialBuildKey := `@helpers/Support:shared
    discard <| (← objectAlias.fetchIn workspace.root).await
    discard <| (← mod.coExport.fetch).await
    discard <| (← libAlias.fetchIn workspace.root).await
    discard <| (← lib.shared.fetch).await
    let issued ← retained.get
    let objects := issued.filter (·.caption == \"Support.Root:c.o\")
    let libraries := issued.filter (·.caption == \"Support:shared\")
    return (objects.size, libraries.size)
  let counts ← workspace.runFetchM (.ofFn fun fetch pkg stack store ctx log =>
    check.toFn fetch pkg stack store {ctx with registeredJobs := retained} log)
  unless counts == (1, 1) do
    throw (IO.userError s!\"native aliases registered {counts.1} object and {counts.2} shared jobs\")
  IO.println \"native aliases registered exactly one object and one shared job\"
  return 0
")

(defn- packages! [root ordered?]
  (let [provider (.resolve root "provider") consumer (.resolve root "consumer")]
    (doseq [project [provider consumer]]
      (t/put! project "lean-toolchain" (Files/readAllBytes (.resolve (t/root) "lean-toolchain"))))
    (t/put! provider "lakefile.toml"
      "name = \"helpers\"\nversion = \"0.1.0\"\ndefaultTargets = [\"Support\", \"Tools\"]\n[[lean_lib]]\nname = \"Support\"\nroots = [\"Support.Root\"]\nglobs = [\"Support.+\"]\n[[lean_lib]]\nname = \"Tools\"\nroots = [\"Tools.P0\", \"Tools.P1\", \"Tools.P2\", \"Tools.P3\", \"Tools.P4\"]\nglobs = [\"Tools.+\"]\n")
    (doseq [i (range 8)]
      (t/put! provider (str "Support/N" i ".lean")
        (str "module\n" (apply str (for [j (range (max 0 (- i 3)) i)] (str "import Support.N" j "\n")))
             "/-- A diagnostic constant. -/\npublic def Support.n" i " : Nat := " i "\n")))
    (t/put! provider "Support/Root.lean" (str "module\n" (apply str (for [i (range 8)] (str "public import Support.N" i "\n")))))
    (doseq [i (range 5)] (t/put! provider (str "Tools/P" i ".lean") "module\nimport Support.Root\n"))
    (t/put! consumer "lakefile.lean"
      (str "module\nimport Lake\nopen Lake DSL\n\n"
           "package consumer where\n  dynlibs := #[`@helpers/Support:shared]\n  plugins := #["
           (str/join ", " (for [i (range 5)] (str "`@helpers/+Tools.P" i ":dynlib"))) "]\n"
           (when ordered? "  extraDepTargets := #[`orderedProviders]\n")
           "\nrequire helpers from \"../provider\"\n\n@[default_target]\nlean_lib Probe where\n  roots := #[`Probe.Root]\n"
           (when ordered?
             (str "\ntarget orderedProviders pkg : Unit := do\n"
                  "  for provider in pkg.dynlibs ++ pkg.plugins do\n"
                  "    discard <| (← provider.fetchIn pkg).await\n"
                  "  return Job.pure ()\n"))
           (when-not ordered? support-aliases-script)))
    (t/put! consumer "Probe/Root.lean" "module\n/-- A diagnostic constant. -/\npublic def Probe.value : Nat := 42\n") consumer))

(defn- exercise-canonical-fetch! [root lake environment]
  (let [fixture (.resolve root "canonical-fetch")]
    (t/put! fixture "lean-toolchain" (Files/readAllBytes (.resolve (t/root) "lean-toolchain")))
    (t/put! fixture "lakefile.lean"
      "module
import Lake
open System Lake DSL

package probe where

private def claim (first : FilePath) : IO Nat := do
  try
    IO.FS.createDir first
    pure 0
  catch error =>
    unless ← first.isDir do throw error
    pure 1

target handoff pkg : Nat := do
  let candidate ← claim (pkg.dir / \"claim\")
  IO.FS.writeFile (pkg.dir / s!\"ready-{candidate}\") \"\"
  let started ← IO.monoMsNow
  repeat
    if ← (pkg.dir / s!\"ready-{1 - candidate}\").pathExists then break
    if (← IO.monoMsNow) - started >= 3000 then
      error \"second fetch did not start concurrently\"
    IO.sleep 10
  return Job.pure candidate

script checkCanonical do
  let workspace ← getWorkspace
  discard <| workspace.runBuild (do
    let jobs ← (#[0, 1] : Array Nat).mapM fun _ => Job.async do
      (← handoff.fetch).await
    (Job.collectArray jobs).mapM fun results => do
      unless results[0]? == results[1]? do
        error s!\"concurrent fetches returned distinct jobs: {results}\"
      return ()) { failLv := .warning }
  return 0
")
    (t/exec! [lake "script" "run" "checkCanonical"]
             {:cwd fixture :environment (assoc environment "LEAN_NUM_THREADS" "8") :timeout-ms 60000})
    (doseq [claim ["ready-0" "ready-1"]]
      (is (Files/isRegularFile (.resolve fixture claim) b/no-links)))))

(defn- exercise-packages! [root lake]
  (let [consumer (packages! (.resolve root "packages") false)
          library (str (.resolve (.getParent (.getParent lake)) "lib/lean"))
          environment (-> (apply dissoc t/*environment* ["LEAN_SYSROOT" "LEAN_PATH" "LEAN_GITHASH" "LAKE_OVERRIDE_LEAN"
                                                         "LAKE" "LAKE_HOME" "LEAN" "LEAN_AR" "LEAN_SRC_PATH"
                                                         "PURELIB_NATIVE_BUILD" "PURELIB_COMPILER_THREADS"])
                          (assoc "LEAN_NUM_THREADS" "1" "LEAN_ABORT_ON_PANIC" "1" "ELAN_NO_UPDATE_CHECK" "1"
                                 "LAKE_CACHE_DIR" (str (.resolve root "lake-cache"))
                                 "LD_LIBRARY_PATH" (str/join ":" (remove str/blank? [library (get t/*environment* "LD_LIBRARY_PATH")]))))
          linked (t/exec! ["ldd" lake] {:environment environment :timeout-ms 10000})
          run (fn [cwd threads args]
                (let [result (t/exec! (into [lake] args) {:cwd cwd :environment (assoc environment "LEAN_NUM_THREADS" threads) :timeout-ms 60000})]
                  (is (not (str/includes? (:out result) "PANIC")) (:out result))
                  (:out result)))]
      (is (str/includes? (:out linked) (str library "/libLake_shared.so")))
      (run-parallel!
        [(fn [] (exercise-canonical-fetch! root lake environment))
         (fn []
           ;; Upstream Lake's `BuildStoreRef.fetchOrCreate` is non-atomic across concurrent cold
           ;; `dynlibs` + `plugins` builds of `Support:shared` (even at `LEAN_NUM_THREADS=1`,
           ;; because `Job.async` spawns dedicated tasks), so build `Support:shared` once in
           ;; `provider` before exercising `consumer` (`8`/`24`) and the cold `24`-thread
           ;; `ordered-packages` build.
           (run (.resolve root "packages/provider") "8" ["--wfail" "build" "Support:shared"])
           (run consumer "4" ["--wfail" "build" "Probe"])
           (let [aliases (run consumer "1" ["script" "run" "checkNativeAliases"])]
             (is (str/includes? aliases "native aliases registered exactly one object and one shared job") aliases))
           (doseq [threads ["8" "24"]]
             (dotimes [_ 2] (run consumer threads ["--no-build" "--wfail" "build" "Probe.Root:leanArts"]))
             (run consumer threads ["--wfail" "build" "Probe"])))
         (fn []
           (let [cold (packages! (.resolve root "ordered-packages") true)]
             (run cold "24" ["--wfail" "build" "Probe"])))])))

(deftest ^{:kernel true :memory-gib 6} lake-recovers-native-outputs-and-schedules-parallel-callers-and-plugins
  (t/with-temp [root "lake-installer-"]
    (let [core (sdk/core-prefix) cache (.resolve root "cache") lake (select-via! :shell "lake" core cache)
          library (.resolve (.getParent (.getParent lake)) "lib/lean/libLake_shared.so")
          stamp (Files/getLastModifiedTime library b/no-links)]
      (is (= lake (select! "lake" core cache)))
      (is (= stamp (Files/getLastModifiedTime library b/no-links)))
      ;; A cache restore replaces files at the same paths, including SDK inputs.
      (let [config (.resolve root "lake-config.json")
            original (.resolve (t/root) "scripts/toolchain/lake.json")
            copy! #(Files/copy original config (make-array java.nio.file.CopyOption 0))]
        (copy!)
        (let [selected (select! "lake" core cache config)]
          (Files/move config (.resolve root "old-config.json") (make-array java.nio.file.CopyOption 0))
          (copy!)
          (is (= selected (select! "lake" core cache config)))
          (spit (str config) "\n" :append true)
          (is (not= selected (select! "lake" core cache config)))))
      (spit (str library) "damaged cached native library")
      (let [repaired (select! "lake" core cache)]
        (is (not= lake repaired))
        (is (= repaired (select! "lake" core cache)))
        (Files/delete (selection-record cache (.getParent (.getParent repaired))))
        (let [tasks (mapv (fn [_] (future (select-via! :jvm "lake" core cache nil 60000))) (range 2))]
          (try
            (let [selections (mapv #(deref % 75000 ::timeout) tasks)]
              (is (not-any? #{::timeout} selections))
              (is (apply = selections)))
            (finally (doseq [task tasks] (future-cancel task)))))
        (run-parallel!
          [(fn []
             (let [config (assoc-in (j/read-file (.resolve (t/root) "scripts/toolchain/lake.json")) ["native_inputs" "bin/lake"] (apply str (repeat 64 "0")))
                   path (.resolve root "lake.json")]
               (Files/createSymbolicLink (.resolve root "frontend")
                                         (.resolve (t/root) "scripts/toolchain/frontend")
                                         (make-array java.nio.file.attribute.FileAttribute 0))
               (j/write-file! path config false)
               (is (thrown-with-msg? Exception #"unsupported upstream native input" (select! "lake" core cache path)))))
           (fn [] (exercise-packages! root repaired))])))))
