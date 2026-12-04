(ns purelib.profiling.build
  "Checked build dispatch and recoverable cold-build and compiler replay diagnostics."
  (:require [clojure.string :as str] [purelib.artifacts.bytes :as b] [purelib.cli :as cli]
            [purelib.json :as j] [purelib.kernel.inputs :as inputs] [purelib.kernel.broker :as broker]
            [purelib.runtime :as runtime] [purelib.process :as process] [purelib.resources :as resources] [purelib.files :as observed]
            [purelib.compiled-graph :as transport]
            [purelib.toolchain.files :as files] [purelib.toolchain.preparation :as preparation]
            [purelib.toolchain.build-selection :as build-selection]
            [purelib.lint.cli :as lint] [purelib.lint.request :as request] [purelib.source.catalog :as catalog]
            [purelib.lake-config :as lake-config]
            [purelib.verification.lock :as lock] [purelib.verification.driver :as driver]
            [purelib.verification.module-service :as modules] [purelib.verification.stage :as stage]
            [purelib.verification.checkpoints :as checkpoints] [purelib.verification.inputs :as execution])
  (:import [java.nio.file Files Path StandardCopyOption]
           [java.time Instant ZoneOffset] [java.time.format DateTimeFormatter]
           [java.util UUID]))

(set! *warn-on-reflection* true)

(def value-options #{"-d" "--dir" "-f" "--file" "-K" "--config" "--log-level" "--fail-level"})
(defn flags [arguments]
  (loop [remaining (seq arguments) kept [] profile false cold false threshold nil profile-jobs nil command-seen false]
    (if-not remaining {:arguments kept :profile profile :cold cold :threshold threshold :profile-jobs profile-jobs}
      (let [[arg value & tail] remaining]
        (cond
          (= arg "--") {:arguments (into kept remaining) :profile profile :cold cold :threshold threshold :profile-jobs profile-jobs}
          (= arg "--profile") (recur (next remaining) kept true cold threshold profile-jobs command-seen)
          (= arg "--cold") (recur (next remaining) kept profile true threshold profile-jobs command-seen)
          (= arg "--threshold") (do (b/require! (some? value) "--threshold requires a value")
                                    (recur tail kept profile cold value profile-jobs command-seen))
          (str/starts-with? arg "--threshold=") (recur (next remaining) kept profile cold (subs arg 12) profile-jobs command-seen)
          (= arg "--profile-jobs") (do (b/require! (some? value) "--profile-jobs requires a value")
                                       (recur tail kept profile cold threshold value command-seen))
          (str/starts-with? arg "--profile-jobs=") (recur (next remaining) kept profile cold threshold (subs arg 15) command-seen)
          (value-options arg) (recur tail (cond-> (conj kept arg) value (conj value)) profile cold threshold profile-jobs command-seen)
          (and (not command-seen) (not (str/starts-with? arg "-")))
          (if (= arg "build") (recur (next remaining) (conj kept arg) profile cold threshold profile-jobs true)
            {:arguments (into kept remaining) :profile profile :cold cold :threshold threshold :profile-jobs profile-jobs})
          :else (recur (next remaining) (conj kept arg) profile cold threshold profile-jobs command-seen))))))
(defn project-build? [arguments]
  (loop [remaining (seq arguments)]
    (if-not remaining false
      (let [arg (first remaining)]
        (cond
          (or (#{"-d" "--dir" "-f" "--file" "--no-build" "--" "--help" "-h"} arg)
              (str/starts-with? arg "--dir=") (str/starts-with? arg "--file=")) false
          (value-options arg) (recur (nnext remaining))
          (str/starts-with? arg "-") (recur (next remaining))
          :else (boolean (and (= arg "build") (not-any? #{"--help" "-h"} (rest remaining)))))))))
(defn- unscoped-build? [arguments]
  (loop [remaining (seq arguments) build false]
    (if-not remaining build
      (let [arg (first remaining)]
        (cond
          (value-options arg) (recur (nnext remaining) build)
          (= arg "--") (and build (empty? (rest remaining)))
          (str/starts-with? arg "-") (recur (next remaining) build)
          (not build) (recur (next remaining) (= arg "build"))
          :else false)))))
(defn- integer-value [text name]
  (let [text (str/trim (str text))]
    (b/require! (re-matches #"[+-]?[0-9](?:_?[0-9])*" text) (str "invalid " name))
    (try (Long/parseLong (str/replace text "_" "")) (catch Exception _ (throw (ex-info (str "invalid " name) {}))))))
(defn settings
  ([environment] (settings environment {}))
  ([environment {:keys [profile-jobs threshold]}]
   (let [jobs (integer-value (or profile-jobs "4") "--profile-jobs")
         threads (integer-value (get environment "LEAN_NUM_THREADS" "8") "LEAN_NUM_THREADS")
         text (str/trim (str (or threshold "30")))
         threshold (try (if (re-matches #"[+-]?(?:[0-9](?:_?[0-9])*(?:\.(?:[0-9](?:_?[0-9])*)?)?|\.[0-9](?:_?[0-9])*)(?:[eE][+-]?[0-9](?:_?[0-9])*)?" text)
                          (Double/parseDouble (str/replace text "_" "")) Double/NaN)
                        (catch Exception _ Double/NaN))]
     (b/require! (and (<= 1 jobs 4) (pos? threads) (Double/isFinite threshold) (<= 0 threshold))
                 "profiling requires 1..4 workers, positive threads and a nonnegative threshold")
     {:jobs jobs :threads threads :threshold threshold})))
(defn- root-project? [root cwd]
  (let [root (files/canonical root) cwd (files/canonical cwd)]
    (and (.startsWith ^Path cwd ^Path root)
         (loop [directory cwd]
           (cond (= root directory) true
                 (some #(Files/isRegularFile (.resolve ^Path directory ^String %) b/no-links) ["lakefile.toml" "lakefile.lean"]) false
                 :else (recur (.getParent ^Path directory)))))))
(defn- root-build? [root cwd arguments]
  (and (project-build? arguments) (root-project? root cwd)))
(defn- root-write? [root cwd arguments]
  (and (some? (request/build-options arguments)) (root-project? root cwd)))
(defn- hashes! [binding paths role]
  (into (sorted-map) (map (fn [path]
                            (let [row (inputs/observe! binding path role true)] [(str path) (:sha256 row)]))) paths))
(defn- sources [root modules]
  (mapv (fn [module]
          (b/require! (and (string? module) (seq module) (not (some empty? (str/split module #"\." -1)))) "invalid project module inventory")
          (let [path (.normalize (.resolve ^Path root (str (str/replace module "." "/") ".lean")))]
            (b/require! (.startsWith path ^Path root) "project source escapes repository") path)) modules))
(defn- default-configuration [root]
  (concat [(lake-config/path root)]
          (map #(.resolve ^Path root ^String %)
               ["lake-manifest.json" "lean-toolchain" "scripts/toolchain/config.json" "scripts/run-lake.sh"
                "scripts/toolchain/frontend-patches.json" "scripts/toolchain/prepare_frontend.sh"
                "scripts/clojure/src/purelib/profiling/build.clj" "scripts/clojure/src/purelib/profiling/costs.clj"])
          (preparation/files-in (.resolve ^Path root "scripts/toolchain/frontend") true ".patch")))
(defn- report-directory! ^Path [root]
  (let [stamp (.format (.withZone (DateTimeFormatter/ofPattern "yyyyMMdd'T'HHmmss'Z'") ZoneOffset/UTC) (Instant/now))
        parent (.resolve ^Path root ".lake/build-profiles") _ (preparation/mkdir! parent)
        directory (.resolve parent (str stamp "-" (UUID/randomUUID)))]
    (Files/createDirectory directory (make-array java.nio.file.attribute.FileAttribute 0)) directory))
(defn- validate-report! [report]
  (b/require! (and (map? report) (integer? (get report "exit_code")) (integer? (get report "raw_exit_code"))
                   (boolean? (get report "timed_out")) (boolean? (get report "interrupted"))
                   (sequential? (get report "errors")) (number? (get report "seconds"))
                   (Double/isFinite (double (get report "seconds"))) (<= 0 (get report "seconds")) (string? (get report "log")))
               "incomplete build execution report") report)
(defn execute!
  "Run one checked profile/cold request, retaining raw results before any validation.

  Injected boundaries retain the same source census and operational report
  contracts; ordinary production dispatch supplies the checked SDK and workers."
  [root cwd raw-arguments {:keys [environment inventory build! profile! configuration verify! command]
                         :or {verify! (fn [])} :as options}]
  (let [root (files/canonical root) {:keys [arguments profile cold] :as parsed} (flags raw-arguments)]
    (b/require! (root-build? root cwd arguments) "--profile and --cold require this repository's build command")
    (let [environment (or environment (into {} (System/getenv))) {:keys [jobs threads threshold]} (settings environment parsed)
          modules (vec (inventory)) _ (b/require! (and (seq modules) (= (count modules) (count (set modules)))) "empty or duplicate project inventory")
          binding (or (:binding options) (inputs/bindings)) source-paths (sources root modules)
          source-pins (hashes! binding source-paths "profile-source")
          source-hashes (zipmap modules (map #(get source-pins (str %)) source-paths))
          candidates (vec (or configuration (default-configuration root)))
          config-paths (filterv #(Files/isRegularFile (b/path %) b/no-links) candidates)
          config-hashes (hashes! binding config-paths "profile-configuration")
          revision (str/trim (catalog/command-output root ["git" "rev-parse" "HEAD"]))
          directory (report-directory! root)
          environment (assoc environment "LEAN_NUM_THREADS" (str threads))
          command (vec (or command (into [(str (.resolve root "scripts/run-lake.sh"))] arguments)))
          command (if (and cold (not-any? #{"--no-cache"} command)) (into [(first command) "--no-cache"] (rest command)) command)
          verify (fn []
                   (b/require! (= modules (vec (inventory))) "project inventory changed during build/profile")
                   (b/require! (= config-paths (filterv #(Files/isRegularFile (b/path %) b/no-links) candidates)) "build configuration census changed")
                   (inputs/verify-signatures! binding) (verify!))]
      (checkpoints/write! (.resolve directory "inputs.json")
                          {"revision" revision "modules" modules "source_sha256" source-hashes "command" arguments
                           "lean_num_threads" threads "profile" profile "cold" cold "configuration_sha256" config-hashes
                           "cold_scope" "Project artifacts absent; toolchain, dependency and OS caches retained."
                           "profile_threshold_seconds" threshold "profile_jobs" jobs})
      (when cold
        (let [build (.resolve root ".lake/build")]
          (when (Files/exists build b/no-links)
            (b/require! (not (Files/isSymbolicLink build)) "cold build store must not be a symlink")
            (Files/move build (.resolve directory "preserved-build") ^"[Ljava.nio.file.CopyOption;" (into-array java.nio.file.CopyOption [StandardCopyOption/ATOMIC_MOVE])))))
      (println (str "Build report: " directory)) (flush)
      (let [result (build! command environment directory)]
        (checkpoints/write! (.resolve directory "result.json") result)
        (validate-report! result)
        (if (or (not (zero? (get result "exit_code"))) (not (zero? (get result "raw_exit_code")))
                (get result "timed_out") (get result "interrupted") (seq (get result "errors")))
          (do (println (str "Build failed; diagnostics were not run. Log: " (get result "log")))
              (let [code (get result "exit_code")] (if (zero? code) 1 code)))
          (do
            (verify)
            (let [timings ((requiring-resolve 'purelib.profiling.costs/timings) (b/read-text (get result "log")) modules)
                  _ (when (and cold (unscoped-build? arguments))
                      (b/require! (= (set modules) (set (keys timings))) "unscoped cold build did not freshly time every configured project module"))
                  summary {"exit_code" 0 "wall_seconds" (get result "seconds") "module_count" (count modules) "module_seconds" timings
                           "summed_module_seconds" (reduce + 0.0 (vals timings)) "unmeasured_modules" (vec (sort (remove (set (keys timings)) modules)))
                           "at_least_five_seconds" (count (filter #(>= % 5) (vals timings))) "over_thirty_seconds" (count (filter #(> % 30) (vals timings)))}
                  ordered (vec (sort-by #(get timings %) > (keys timings))) slow (filterv #(>= (get timings %) threshold) ordered)]
              (verify)
              (checkpoints/write! (.resolve directory "summary.json") summary)
              (println (format "Build wall time: %.2fs; freshly timed modules: %d/%d" (double (get result "seconds")) (count timings) (count modules)))
              (doseq [module (take 10 ordered)] (println (format "  %7.3fs  %s" (double (get timings module)) module)))
              (let [diagnostics (if (and profile (seq slow))
                                  (do (println (str "Profiling " (count slow) " modules at or above " threshold "s, with " jobs " workers.")) (flush)
                                      (vec (profile! slow jobs environment directory))) [])]
                (when profile
                  (verify)
                  (b/require! (and (every? map? diagnostics) (= slow (mapv #(get % "module") diagnostics))
                                   (every? #(boolean? (get % "valid_quiet_runs")) diagnostics))
                              "diagnostic results do not exactly cover the selected modules in order")
                  (checkpoints/write! (.resolve directory "diagnostics.json") diagnostics)
                  (when (empty? slow) (println "No newly built project modules crossed the profiling threshold."))
                  (doseq [row diagnostics]
                    (if (get row "valid_quiet_runs")
                      (println (format "  %.2fs | %.2fs | %.2fs  %s" (double (get row "estimated_import_setup_seconds"))
                                       (double (get row "estimated_declaration_seconds")) (double (get row "estimated_emission_seconds")) (get row "module")))
                      (println (str "  Diagnostic replay failed: " (get row "module"))))
                    (when-not (zero? (get-in row ["runs" "profile" "exit_code"])) (println "    Profiler failed; inspect its log. Ordinary limits were retained."))
                    (doseq [frame (take 3 (remove #(= "Elab.step" (get % "kind")) (get-in row ["runs" "profile" "frames"])))]
                      (println (format "    %.2fs [%s] %s" (double (get frame "seconds")) (get frame "kind") (subs (get frame "label") 0 (min 160 (count (get frame "label"))))))))
                  (when (seq diagnostics) (println "Separate-run differences are estimates; nested profiler frames overlap.")))
                (println (str "Report retained in " directory))
                (if (every? #(true? (get % "valid_quiet_runs")) diagnostics) 0 1)))))))))

(defn- prepare-sdk!
  "Prepare the checked Core/frontend/Lake/guard once and retain its runtime observations."
  [^Path root environment]
  (let [config (.resolve root "scripts/toolchain/config.json")]
    (if (Files/isRegularFile config b/no-links)
      (build-selection/select! root environment)
      (let [elan (get environment "ELAN_HOME") local (.resolve root ".elan/bin/lake")
            candidate (cond (and elan (Files/isExecutable (.resolve (files/path elan) "bin/lake"))) (.resolve (files/path elan) "bin/lake")
                            (Files/isExecutable local) local
                            :else (preparation/executable! (preparation/session environment) "lake"))]
        {:lake (str candidate) :environment (cond-> (assoc environment "ELAN_NO_UPDATE_CHECK" "1") (= candidate local) (assoc "ELAN_HOME" (str (.resolve root ".elan"))))}))))
(defn select-sdk!
  "Prepare and return the checked SDK for this repository."
  [root environment]
  (prepare-sdk! root environment))
(defn- source-inventory [root]
  (let [session (catalog/session root) inventory (request/project-modules session)]
    {:inventory (constantly inventory) :verify! #(catalog/verify! session)}))
(defn- inherited-pool [environment client]
  (when (and (seq (get environment "CCL_MODULE_DIRECTORY")) (seq (get environment "CCL_MODULE_WORKERS")))
    {:client (str client) :directory (get environment "CCL_MODULE_DIRECTORY")
     :workers (Integer/parseInt (get environment "CCL_MODULE_WORKERS"))}))
(defn lake-environment!
  "Capture the selected Lake environment once without building project artifacts."
  [root selected]
  (let [registry (process/registry)]
    (try
      (binding [lint/*compiler-environment* (:environment selected)]
        (lint/checked-environment registry root (:lake selected) ["--no-build"]))
      (finally (process/stop! registry)))))
(defn with-compilers!
  "Retain an admitted compiler pool across a build and its diagnostic replays.

  Inherited pools remain shared."
  ([root selected arguments f] (with-compilers! root selected arguments (cli/invocation-path ".") f))
  ([root selected arguments cwd f]
  (let [environment (:environment selected)]
    (if-let [pool (and (:client selected) (inherited-pool environment (:client selected)))] (f pool environment)
      (if (and (:client selected) (lint/source-command? arguments) (not-any? #{"--no-build"} arguments))
        (let [budget (modules/budget environment)
              directory (.resolve ^Path root (str ".lake/module-times/service-" (UUID/randomUUID)))]
          (modules/with-workers! {:client (:client selected) :workers (:workers budget) :directory directory}
            (fn [pool] (checkpoints/write! (.resolve directory "SERVICE.json")
                           (assoc budget :worker-pids (:pids pool) :guard (str (.resolve ^Path (:guard selected) "MODULE-GUARD.json"))
                                         :cwd (str cwd) :command (into [(:lake selected)] arguments)))
              (f pool (modules/environment pool environment)))))
        (f nil environment))))))
(defn run-build!
  "Own an aggregate build in a dedicated stage JVM, retaining its native raw wait.

  Quiet callers retain console bytes and replay them on failure. The ordinary
  build front door continues forwarding live output."
  ([root command environment directory] (run-build! root command environment directory {}))
  ([root command environment ^Path directory {:keys [quiet error-stream] :or {quiet false error-stream System/err}}]
  (b/require! (and (boolean? quiet) (instance? java.io.OutputStream error-stream)) "invalid build output options")
  (let [request (Files/createTempFile directory ".build-environment-" ".private.json"
                   (into-array java.nio.file.attribute.FileAttribute [(java.nio.file.attribute.PosixFilePermissions/asFileAttribute
                                                                      (java.nio.file.attribute.PosixFilePermissions/fromString "rw-------"))]))
        result (.resolve directory "build-stage.json") registry (process/registry)
        console (.resolve directory "build-console.log") shown (volatile! false)
        show! (fn []
                (when (and quiet (not @shown) (Files/isRegularFile console b/no-links))
                  (vreset! shown true)
                  (with-open [input (Files/newInputStream console ^"[Ljava.nio.file.OpenOption;" (make-array java.nio.file.OpenOption 0))]
                    (.transferTo input ^java.io.OutputStream error-stream))
                  (.flush ^java.io.OutputStream error-stream)))]
    (checkpoints/write! request {"root" (str root) "command" command "environment" environment "directory" (str directory)})
    (try
      (let [outcome (process/run! registry (into (broker/java-command 256 "purelib.profiling.build" 2) ["--build-stage" (str request)])
                                  (cond-> {:cwd root :environment environment :aggregate true :timeout-ms nil}
                                    quiet (assoc :output console)
                                    (not quiet) (assoc :inherit-io true)))
            report (when (Files/isRegularFile result b/no-links) (j/read-file result))]
        (b/require! report "build supervisor stopped before retaining its native exit report")
        (let [report (if (and (not (:cancelled outcome)) (not (:timed-out outcome)) (= (:raw-exit-code outcome) (get report "exit_code"))) report
                       (assoc report "exit_code" (if (:cancelled outcome) 130 1) "interrupted" (boolean (:cancelled outcome))
                                     "errors" (conj (vec (get report "errors")) "build supervisor exit disagrees with its native report")))]
          (when (or (not (zero? (get report "exit_code"))) (seq (get report "errors"))) (show!)) report))
      (catch Throwable error
        (try (show!) (catch Throwable secondary (.addSuppressed error secondary))) (throw error))
      (finally (process/stop! registry) (Files/deleteIfExists request))))))
(defn native-compiler!
  "Bind a compiler guard's checked native executable and execution helpers."
  [binding compiler]
  (let [compiler (b/path compiler) record (.resolve (.getParent (.getParent compiler)) "MODULE-GUARD.json")]
    (if-not (Files/isRegularFile record b/no-links) (str compiler)
      (let [selected (transport/parse-json (b/utf8 (observed/read! binding record "profile-compiler-guard")))
            underlying (.resolve (b/path (get selected "prefix")) "bin/lean")]
        (b/require! (and (= "purelib-module-guard-v2" (get selected "schema")) (= (get selected "compiler") (:sha256 (inputs/observe! binding underlying "profile-native-compiler" true))))
                    "stale guarded compiler in Lake diagnostic trace")
        (doseq [[path expected] (get selected "helpers")]
          (b/require! (= expected (:sha256 (inputs/observe! binding path "profile-compiler-helper" true))) "stale compiler execution helper"))
        (str underlying)))))
(defn- replay-runner [root pool registry binding]
  (let [compilers (atom {})]
  (fn [{:keys [command environment directory timeout-ms]}]
    (b/require! pool "compiler replay requires the checked shared compiler service")
    (let [compiler (locking compilers
                     (or (get @compilers (first command))
                         (let [native (native-compiler! binding (first command))]
                           (swap! compilers assoc (first command) native) native)))
          native (assoc (vec command) 0 compiler)
          reports (.resolve ^Path directory "native-receipts") _ (preparation/mkdir! reports)
          environment (assoc (modules/environment pool environment) "CCL_MODULE_TIMEOUT_SECONDS" (str (/ timeout-ms 1000.0)))
          outcome (process/run! registry (modules/command pool reports native)
                                {:cwd root :environment environment :input "/dev/null" :output (.resolve ^Path directory "output.log") :timeout-ms (min 300000 (+ timeout-ms 20000))})
          paths (preparation/files-in reports false ".json")]
      (b/require! (= 1 (count paths)) "compiler service did not retain exactly one native execution receipt")
      (let [report (j/read-file (first paths))]
        (b/require! (and (= native (get report "command")) (integer? (get report "raw_exit_code"))) "native compiler receipt does not match the replay")
        (b/require! (and (not (:timed-out outcome)) (or (:cancelled outcome) (= (:raw-exit-code outcome) (get report "exit_code")))) "compiler transport exit disagrees with its native report")
        (assoc report "receipt" (str (first paths))))))))
(defn profile-modules!
  "Replay selected modules using the retained SDK observations and existing native workers."
  [root selected pool modules jobs environment _]
  (b/require! (and (:guard selected) pool (integer? (:workers pool)) (pos? (:workers pool))) "compiler replay requires the selected checked guard and shared compiler service")
  (let [binding (or (get-in selected [:session :binding]) (inputs/bindings))
        _ (if-let [session (:session selected)] @(:runtime session) (inputs/runtime! binding)) registry (process/registry)
        _ (when-let [guard (:guard selected)] (native-compiler! binding (str (.resolve ^Path guard "bin/lean"))))
        compiler-pins (into (sorted-map)
                        (for [row (inputs/rows binding) :when (some #{"profile-native-compiler" "profile-compiler-helper"} (:roles row))]
                          [(:path row) (:sha256 row)]))
        stable-environment (apply dissoc (execution/execution-environment environment true)
                                   (conj execution/volatile-environment "CCL_BUILD_LOCK_FD"))
        producer (j/digest {"runtime" (runtime/phase-key binding ['purelib.profiling.build 'purelib.profiling.costs])
                            "compiler" compiler-pins "environment" (j/digest (assoc stable-environment "CCL_MODULE_TIMEOUT_SECONDS" "120"))})
        context ((requiring-resolve 'purelib.profiling.costs/context) root (.resolve ^Path root ".lake/build-profiles/probe-cache")
                 (Long/parseLong (get environment "LEAN_NUM_THREADS")) environment (replay-runner root pool registry binding)
                 {:binding binding :producer producer :compiler (.resolve ^Path (:guard selected) "bin/lean")})]
    (try
         (inputs/verify-signatures! binding)
         (let [result ((requiring-resolve 'purelib.profiling.costs/selected!) context modules (min jobs (:workers pool)))]
           (inputs/verify-signatures! binding) result)
         (finally (process/stop! registry)))))

(defn- controller! [root cwd arguments]
  (let [{:keys [profile cold] :as parsed} (flags arguments) selected (select-sdk! root (into {} (System/getenv)))
        run! #(with-compilers! root selected (:arguments parsed) cwd
                (fn [pool environment]
                  (binding [lint/*compiler-environment* environment]
                    (if (or profile cold)
                      (execute! root cwd arguments
                                (merge (source-inventory root) {:environment environment :binding (get-in selected [:session :binding])
                                                                :command (into [(:lake selected)] (:arguments parsed))
                                                                :build! (fn [command environment directory] (run-build! root command environment directory))
                                                                :profile! (fn [modules jobs directory options] (profile-modules! root selected pool modules jobs directory options))}))
                      (lint/main! root (:lake selected) (:arguments parsed) cwd)))))]
    (if (and (not profile) (not cold) (root-build? root cwd (:arguments parsed)))
      ;; The pinned Lake exits 3 when --no-build finds an outdated target.
      ;; A current build needs neither compilers nor a second Lake traversal.
      (let [code (binding [lint/*compiler-environment* (:environment selected)]
                   (lint/main! root (:lake selected) (into ["--no-build"] (:arguments parsed)) cwd))]
        (if (= 3 code) (run!) code))
      (run!))))
(defn- build-stage! [request-path]
  (let [request (j/read-file request-path) directory (b/path (get request "directory"))]
    (try
      (let [report (stage/run! "build" (get request "command") {:cwd (get request "root") :directory directory
                                                               :environment (get request "environment") :timeout-ms nil :output-stream System/out})]
        (checkpoints/write! (.resolve directory "build-stage.json") report) (get report "exit_code"))
      (catch Throwable error
        (when-let [report (:report (ex-data error))] (checkpoints/write! (.resolve directory "build-stage.json") report))
        (throw error)))))
(defn- controller-command [cwd arguments]
  (into (into (broker/java-command 1536 "purelib.profiling.build" (min 16 (max 2 (resources/cpus)))) ["--controller" (str cwd)]) arguments))
(defn main! [raw-arguments]
  (try
    (cond
      (= "--build-stage" (first raw-arguments)) (build-stage! (second raw-arguments))
      (= "--controller" (first raw-arguments))
      (let [root (inputs/repository) cwd (cli/invocation-path (second raw-arguments)) arguments (vec (nnext raw-arguments))]
        (when (root-write? root cwd (:arguments (flags arguments)))
          (lock/verify-inherited! (.resolve root ".lake/BUILD.lock") (System/getenv "CCL_BUILD_LOCK_FD")))
        (controller! root cwd arguments))
      :else
      (let [root (inputs/repository) cwd (cli/invocation-path ".") {:keys [arguments profile cold]} (flags raw-arguments)]
        (when (or profile cold) (b/require! (root-build? root cwd arguments) "--profile and --cold require this repository's build command")
              (settings (into {} (System/getenv))))
        (when (#{["--help"] ["-h"]} arguments) (println "Repository build options: --profile (diagnostic cost breakdown), --cold (fresh project artifacts).") (flush))
        (cond (root-write? root cwd arguments)
          (if-some [fd (System/getenv "CCL_BUILD_LOCK_FD")]
            (do (lock/verify-inherited! (.resolve root ".lake/BUILD.lock") fd)
                (driver/exit-code (driver/run! (controller-command cwd raw-arguments) {:reject-orphans true})))
            (lock/with-inheritable-lock! (.resolve root ".lake/BUILD.lock")
              (fn [fd]
                (driver/exit-code (driver/run! (controller-command cwd raw-arguments)
                                              {:environment (assoc (into {} (System/getenv)) "CCL_BUILD_LOCK_FD" (str fd)) :reject-orphans true})))))
              (lint/source-command? arguments)
              (driver/exit-code (driver/run! (controller-command cwd raw-arguments)
                                            {:environment (dissoc (into {} (System/getenv)) "CCL_BUILD_LOCK_FD") :reject-orphans true}))
              :else (controller! root cwd raw-arguments))))
    (catch Throwable error
      (.println System/err (str "build profiling failed: " (.getMessage error)))
      (let [raw (:raw-exit (ex-data error)) code (when raw (driver/exit-code raw))]
        (cond (instance? InterruptedException error) 130 (:timed-out (ex-data error)) 124 (and code (not (zero? code))) code :else 1)))))
(defn -main [& arguments] (System/exit (main! (vec arguments))))
