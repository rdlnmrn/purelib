(ns purelib.profiling.costs
  "Input-bound isolated compiler replays and quiet build-cost estimates."
  (:refer-clojure :exclude [run!])
  (:require [clojure.string :as str] [purelib.artifacts.bytes :as b]
            [purelib.artifacts.setup :as setup-artifacts]
            [purelib.compiled-graph :as transport]
            [purelib.files :as files] [purelib.json :as j] [purelib.kernel.inputs :as inputs]
            [purelib.profiling.trace :as trace]
            [purelib.source.lex :as lex] [purelib.source.facts :as facts] [purelib.source.text :as text]
            [purelib.verification.checkpoints :as checkpoints])
  (:import [java.nio.file Files Path StandardCopyOption OpenOption]
           [java.util.concurrent Executors ExecutorCompletionService Callable Future TimeUnit ExecutionException]))

(set! *warn-on-reflection* true)

(def modes ["full" "header" "check" "profile"])
(def emitted ["Module.olean" "Module.olean.private" "Module.olean.server" "Module.ir.sig" "Module.ir" "Module.ilean" "Module.c"])
(def ephemeral #{"CCL_MODULE_DIRECTORY" "CCL_MODULE_WORKERS" "CCL_BUILD_LOCK_FD"})
(defn- finite? [value] (and (number? value) (Double/isFinite (double value)) (<= 0 value)))
(defn timings [log modules]
  (b/require! (and (seq modules) (= (count modules) (count (set modules)))) "empty or duplicate project inventory")
  (let [selected (set modules)]
    (reduce (fn [result line]
              (if-let [[_ module value unit] (re-matches #"(?U)^.*\] Built ([\w.]+) \((\d+(?:\.\d+)?)(ms|s)\)$" line)]
                (if-not (selected module) result
                  (let [seconds (/ (Double/parseDouble value) (if (= unit "ms") 1000.0 1.0))]
                    (b/require! (and (finite? seconds) (not (contains? result module))) (str "duplicate or invalid module timing: " module))
                    (assoc result module seconds))) result)) {} (str/split-lines log))))
(defn- names-line? [line]
  (let [source (text/source line) tokens (lex/lex source)]
    (and (seq tokens)
         (loop [offset 0 tokens tokens]
           (if-let [{:keys [kind start end text]} (first tokens)]
             (and (= kind "ident") (not (facts/header-commands text))
                  (text/blank? (text/sub source offset start)) (recur (long end) (next tokens)))
             (text/blank? (text/sub source offset)))))))
(defn import-header
  "Copy the actual raw module preamble and ordered imports, excluding body text and literal lookalikes."
  ([source] (import-header source (b/read-text source)))
  ([source content]
   (let [raw (text/source content) masked (lex/masked raw (lex/lex raw))]
     (loop [lines (text/lines masked) offset 0 last-import nil continuing nil]
       (if-let [line (first lines)]
         (let [stripped (text/strip line) stripped (if (and (zero? offset) (str/starts-with? stripped "\uFEFF")) (subs stripped 1) stripped)
               end (long (+ offset (long (text/length line))))
               indent (- (text/length line) (text/length (text/lstrip line)))
               import (re-matches #"(?U)(?:(?:public|private|meta)\s+)*import(?:\s+all)?(?:\s+(.*))?" stripped)]
           (cond
             (empty? stripped) (recur (next lines) end last-import continuing)
             (and (nil? last-import) (#{"module" "prelude"} stripped)) (recur (next lines) end last-import nil)
             import (let [tail (second import)]
                      (b/require! (or (nil? continuing) (:names? continuing)) (str "empty import command: " source))
                      (b/require! (or (empty? tail) (names-line? tail)) (str "invalid import header: " source))
                      (recur (next lines) end (when (seq tail) end) {:indent indent :names? (boolean (seq tail))}))
             (and continuing (> indent (:indent continuing)) (names-line? stripped))
             (recur (next lines) end end (assoc continuing :names? true))
             :else (do (b/require! (and last-import (or (nil? continuing) (:names? continuing))) (str "no explicit import header: " source))
                       (text/sub raw 0 last-import))))
         (do (b/require! (and last-import (or (nil? continuing) (:names? continuing))) (str "no explicit import header: " source))
             (text/sub raw 0 last-import)))))))
(defn frames [log]
  (->> (str/split-lines log)
       (keep (fn [line]
               (when-let [[_ indent kind seconds label] (re-matches #"^( *)\[([^]]+)\] \[(\d+(?:\.\d+)?)\] (.*)$" line)]
                 (let [seconds (Double/parseDouble seconds)]
                   (b/require! (finite? seconds) "invalid compiler profiler time")
                   {"indent" (count indent) "kind" kind "seconds" seconds "label" label}))))
       (sort-by #(get % "seconds") >) (take 100) vec))

(defn context
  "Create one frozen replay invocation; the injected runner owns and waits for every compiler.

  Runner requests contain :command, :environment, :directory, :timeout-ms and
  :grace-ms. It writes output.log and returns the native module report. A fresh
  context is required for a later invocation after source or artifact changes."
  [root cache threads environment runner options]
  (b/require! (and (integer? threads) (pos? threads) (map? environment) (fn? runner)
                   (string? (:producer options)) (seq (:producer options))) "invalid profiling context or producer identity")
  (let [timeout (get options :timeout-ms 120000) grace (get options :grace-ms 15000)
        binding (or (:binding options) (inputs/bindings)) root (.normalize (b/path root))
        compiler (when-let [compiler (:compiler options)] (.normalize (.resolve ^Path root ^String (str compiler))))]
    (b/require! (and (finite? timeout) (< 0 timeout) (<= timeout 120000)
                     (integer? grace) (<= 1 grace 15000)) "invalid compiler replay watchdog")
    (swap! binding #(merge {::prepared {} ::stopped false ::cause nil} %))
    {:root root :cache (.normalize (b/path cache)) :threads threads :environment environment :runner runner
     :options (assoc options :timeout-ms timeout :grace-ms grace :compiler compiler)
     :binding binding}))
(defn- active! [context]
  (when (or (::stopped @(:binding context)) (.isInterrupted (Thread/currentThread)))
    (throw (ex-info "profiling interrupted; checkpoints retained" {:interrupted true :cause (::cause @(:binding context))}))))
(defn- resolved ^Path [context filename]
  (.normalize (.resolve ^Path (:root context) ^String (str filename))))
(defn- read-text! [binding path role]
  (if (contains? (:rows @binding) (str (b/path path)))
    (do (inputs/observe! binding path role true)
        (let [text (b/read-text path)] (inputs/verify-signatures! binding [(str path)]) text))
    (b/utf8 (files/read! binding path role))))
(defn- read-json! [binding path role] (transport/parse-json (read-text! binding path role)))
(defn- shared-libraries [^Path prefix]
  (let [directory (.resolve prefix "lib/lean")]
    (if-not (Files/isDirectory directory b/no-links) []
      (with-open [paths (Files/newDirectoryStream directory "*shared*.so")]
        (mapv str (sort (iterator-seq (.iterator paths))))))))
(defn- option-index [command option required?]
  (let [positions (keep-indexed #(when (= option %2) %1) command)]
    (b/require! (and (<= (count positions) 1) (or (not required?) (= 1 (count positions)))) (str "missing or repeated compiler option: " option))
    (when-let [index (first positions)]
      (b/require! (< (inc index) (count command)) (str "missing compiler option value: " option)) index)))
(defn- prepare-module!
  ([context module] (prepare-module! context module false))
  ([{:keys [root threads binding options] :as context} module split-rotation?]
  (active! context)
  (b/require! (and (string? module) (re-matches #"[\p{L}_][\p{L}\p{N}_'.]*(?:\.[\p{L}_][\p{L}\p{N}_']*)*" module)
                   (not (str/includes? module ".."))) "invalid diagnostic module name")
  (locking binding
    (let [^Path root root
          prepared-key [(str (.toRealPath root b/no-links)) (str root) module (:producer options) threads (:timeout-ms options) (:grace-ms options) (:compiler options) split-rotation?]]
    (or (get-in @binding [::prepared prepared-key])
      (let [relative (str/replace module "." "/") source (.resolve root (str relative ".lean"))
            trace (.resolve root (str ".lake/build/lib/lean/" relative ".trace"))
            trace-data (read-json! binding trace "profile-compiler-trace")
            [recorded overrides] (trace/compiler-command trace trace-data)
            command (cond-> recorded (not-any? #{"-DwarningAsError=true"} recorded) (conj "-DwarningAsError=true"))
            compiler (resolved context (first command))
            split-rotation? (and split-rotation? (not= (:compiler options) compiler))
            _ (when-not split-rotation?
                (when-let [selected (:compiler options)]
                  (b/require! (= selected compiler) "compiler trace does not use the selected checked compiler")))
            setup (resolved context (nth command (inc (option-index command "--setup" true))))
            _ (doseq [option ["-o" "-i" "-c"]] (option-index command option false))
            source-positions (keep-indexed (fn [index arg] (when (= source (resolved context arg)) index)) command)
            _ (b/require! (= 1 (count source-positions)) (str "compiler trace does not select one exact source: " source))
            data (read-json! binding setup "profile-compiler-setup")
            split-codegen? (and (true? (get data "isModule"))
                                (true? (get-in data ["options" "compiler.postponeCompile"])))
            _ (b/require! (or (not split-rotation?) split-codegen?) "compiler trace does not use the selected checked compiler")
            source-text (read-text! binding source "profile-source")
            header (try {:text (import-header source source-text)} (catch Exception error {:error error}))
            prefix (.getParent (.getParent compiler)) libraries (shared-libraries prefix)
            arts (get data "importArts")
            _ (b/require! (map? arts) "compiler setup has no importArts map")
            import-paths (mapv #(resolved context %) (mapcat setup-artifacts/import-paths (vals arts)))
            ;; Bind absent siblings as well, so newly emitted parts invalidate the observation.
            files (reduce (fn [paths path]
                            (if (str/ends-with? (str path) ".olean")
                              (let [ir (inputs/interpreter-path path)]
                                (into paths [path (b/path (str path ".private")) (b/path (str path ".server"))
                                             ir (b/path (str ir ".sig"))]))
                              (conj paths path)))
                          #{source setup trace compiler} import-paths)
            files (into files (map #(resolved context (get % "path")) (get data "plugins" [])))
            files (into files (map #(resolved context %) (get data "dynlibs" [])))
            files (into files (map b/path libraries))
            required (set (concat [source setup trace compiler] import-paths
                                  (map #(resolved context (get % "path")) (get data "plugins" []))
                                  (map #(resolved context %) (get data "dynlibs" [])) (map b/path libraries)))
            observed (into (sorted-map) (for [path (sort files)]
                                         [(str path) (:sha256 (inputs/observe! binding path "profile-compiler-input" (contains? required path)))]))
            environment (assoc (apply dissoc overrides ephemeral) "LEAN_NUM_THREADS" (str threads))
            prepared {:module module :source source :source-index (first source-positions) :header (:text header) :header-error (:error header) :command command
                      :recorded-command recorded
                      :environment environment :files observed :prefix prefix :libraries libraries
                      :compiler compiler :trace trace :split-codegen? split-codegen?
                      :trace-data (when split-rotation? trace-data)
                      :setup-imports arts
                      :base {"module" module "command" command "environment" environment "files" observed "producer_sha256" (:producer options)
                             "timeout_ns" (long (Math/ceil (* 1000000.0 (double (:timeout-ms options))))) "grace_ms" (:grace-ms options)}}]
        (swap! binding assoc-in [::prepared prepared-key] prepared) prepared))))))
(defn- verify! [{:keys [binding]} prepared]
  (inputs/verify-signatures! binding (keys (:files prepared)))
  (b/require! (= (:libraries prepared) (shared-libraries (:prefix prepared))) "compiler runtime-library inventory changed"))
(defn- inventory [directory]
  (with-open [paths (Files/walk (b/path directory) (make-array java.nio.file.FileVisitOption 0))]
    (into (sorted-map)
      (keep (fn [^Path path]
              (b/require! (not (Files/isSymbolicLink path)) (str "nonregular diagnostic output: " path))
              (when (Files/isRegularFile path b/no-links)
                (let [before (inputs/signature path) sha (b/file-sha path)]
                  (b/require! (= before (inputs/signature path)) (str "diagnostic output changed while hashing: " path))
                  [(str (.relativize ^Path (b/path directory) path)) sha])))) (iterator-seq (.iterator paths)))))
(defn- required-outputs [mode]
  (into #{"inputs.json" "command.json" "output.log" "exit.json" "native.json"}
        (concat (when (not= mode "check") emitted) (when (= mode "header") ["Header.lean"]))))
(defn- native-valid? [report]
  (and (map? report) (integer? (get report "exit_code")) (integer? (get report "raw_exit_code"))
       (boolean? (get report "timed_out")) (boolean? (get report "interrupted"))
       (vector? (get report "errors")) (finite? (get report "seconds")) (string? (get report "receipt"))
       (= (get report "exit_code")
          (cond (get report "interrupted") 130 (get report "timed_out") 124 (seq (get report "errors")) 1
                (neg? (get report "raw_exit_code")) (- 128 (get report "raw_exit_code")) :else (get report "raw_exit_code")))))
(defn- load-complete! [context prepared mode output expected]
  (let [receipt (.resolve ^Path output "result.json") result (j/read-file receipt) actual (dissoc (inventory output) "result.json")
        native (j/read-file (.resolve ^Path output "native.json")) raw (j/read-file (.resolve ^Path output "exit.json"))]
    (b/require! (and (= expected (get result "inputs")) (= 0 (get result "exit_code") (get result "raw_exit_code"))
                     (false? (get result "timed_out")) (false? (get result "interrupted")) (= [] (get result "errors"))
                     (finite? (get result "wall_seconds")) (vector? (get result "frames"))
                     (= actual (get result "outputs")) (every? (set (keys actual)) (required-outputs mode))
                     (= expected (j/read-file (.resolve ^Path output "inputs.json")))
                     (= 0 (get native "exit_code") (get native "raw_exit_code"))
                     (= (get result "wall_seconds") (get native "seconds"))
                     (= (get result "frames") (if (= mode "profile") (frames (b/read-text (.resolve ^Path output "output.log"))) []))
                     (false? (get native "timed_out")) (false? (get native "interrupted")) (= [] (get native "errors"))
                     (= raw (select-keys native ["raw_exit_code" "timed_out" "interrupted" "errors"])))
                (str "invalid or corrupt diagnostic checkpoint: " receipt))
    (verify! context prepared)
    (assoc result "reused" true "receipt" (str receipt))))
(defn- replay-command [prepared mode pending]
  (let [command (cond-> (:command prepared) (= mode "header") (assoc (:source-index prepared) (str (.resolve ^Path pending "Header.lean"))))
        command (reduce (fn [command [option suffix]]
                          (if-let [index (option-index command option false)]
                            (if (= mode "check") (into (subvec command 0 index) (subvec command (+ index 2)))
                              (assoc command (inc index) (str (.resolve ^Path pending (str "Module" suffix))))) command))
                        command [["-o" ".olean"] ["-i" ".ilean"] ["-c" ".c"]])]
    (if (= mode "profile") (into (filterv #(not= "--json" %) command) ["-Dtrace.profiler=true" "-Dtrace.profiler.threshold=100"]) command)))

(defn- execute! [{:keys [runner environment options] :as context} prepared mode ^Path output expected]
  (let [parent (.getParent output) _ (Files/createDirectories parent (make-array java.nio.file.attribute.FileAttribute 0))
        pending (Files/createTempDirectory parent "pending-" (make-array java.nio.file.attribute.FileAttribute 0))
        command (replay-command prepared mode pending)
        result-state (volatile! nil)]
    (try
      (when (= mode "header")
        (when-let [error (:header-error prepared)] (throw error))
        (Files/writeString (.resolve pending "Header.lean") ^String (:header prepared) ^"[Ljava.nio.file.OpenOption;" (make-array OpenOption 0)))
      (checkpoints/write! (.resolve pending "inputs.json") expected)
      (checkpoints/write! (.resolve pending "command.json") command)
      (let [report (try (runner {:command command :environment (merge environment (:environment prepared)) :directory pending
                                :timeout-ms (:timeout-ms options) :grace-ms (:grace-ms options)})
                       (catch Throwable error
                         (if-let [report (:report (ex-data error))]
                           (assoc report "runner_error" (.getMessage error)) (throw error))))
            raw (select-keys report ["raw_exit_code" "timed_out" "interrupted" "errors"])]
        ;; Persist the returned owning wait before report, input or artifact I/O.
        (checkpoints/write! (.resolve pending "exit.json") raw)
        (b/require! (native-valid? report) "runner did not return a complete native module report")
        (let [receipt (b/path (get report "receipt")) saved (j/read-file receipt)]
          (b/require! (= (select-keys saved ["exit_code" "raw_exit_code" "timed_out" "interrupted" "errors" "seconds"])
                         (select-keys report ["exit_code" "raw_exit_code" "timed_out" "interrupted" "errors" "seconds"])) "native receipt differs from the returned owning wait")
          (when-not (= (.normalize receipt) (.resolve pending "native.json"))
            (Files/copy receipt (.resolve pending "native.json") ^"[Ljava.nio.file.CopyOption;" (into-array java.nio.file.CopyOption [StandardCopyOption/REPLACE_EXISTING]))))
        (let [code (cond (true? (get report "interrupted")) 130 (true? (get report "timed_out")) 124
                         (or (seq (get report "errors")) (contains? report "runner_error")) 1 :else (get report "exit_code"))
              result {"inputs" expected "exit_code" code "raw_exit_code" (get report "raw_exit_code")
                      "timed_out" (get report "timed_out") "interrupted" (get report "interrupted") "errors" (get report "errors")
                      "wall_seconds" (get report "seconds") "frames" (if (= mode "profile") (frames (b/read-text (.resolve pending "output.log"))) [])}]
          (vreset! result-state result)
          (verify! context prepared)
          (when (zero? code)
            (b/require! (= 0 (get report "raw_exit_code")) "successful diagnostic has a nonzero raw compiler exit")
            (doseq [name (required-outputs mode)] (b/require! (Files/isRegularFile (.resolve pending ^String name) b/no-links) (str "missing emitted artifact: " (.resolve pending ^String name)))))
          (let [result (assoc result "outputs" (inventory pending))]
            (vreset! result-state result)
            (if (zero? code)
              (do
                (checkpoints/write! (.resolve pending "result.json") result)
                (verify! context prepared) (active! context)
                (b/require! (not (Files/exists output b/no-links)) (str "uncommitted diagnostic cache directory: " output))
                (Files/move pending output ^"[Ljava.nio.file.CopyOption;" (into-array java.nio.file.CopyOption [StandardCopyOption/ATOMIC_MOVE]))
                (assoc result "reused" false "receipt" (str (.resolve output "result.json"))))
              (do
                (checkpoints/write! (.resolve pending "failure.json") result)
                (let [failed (assoc result "reused" false "receipt" (str (.resolve pending "failure.json")))]
                  (when (or (get report "timed_out") (get report "interrupted") (seq (get report "errors")) (contains? report "runner_error"))
                    (throw (ex-info (if (get report "timed_out") "diagnostic replay timed out; inspect preserved failure before retrying" "diagnostic replay interrupted or failed operationally")
                                    {:timed-out (get report "timed_out") :interrupted (get report "interrupted") :result failed}))) failed))))))
      (catch Throwable error
        (let [interrupted (or (Thread/interrupted) (instance? InterruptedException error) (:interrupted (ex-data error)))
              failure (assoc (or @result-state {"inputs" expected "exit_code" 1}) "failure" (.getMessage error) "interrupted" (boolean interrupted))]
          (try (checkpoints/write! (.resolve pending "failure.json") failure)
               (catch Throwable secondary (.addSuppressed error secondary)))
          (when interrupted (.interrupt (Thread/currentThread)))
          (throw (ex-info (.getMessage error) (assoc (ex-data error) :directory (str pending) :interrupted interrupted) error)))))))
(defn run!
  "Run or reuse one exact mode, retaining failures separately from complete success."
  [context module mode]
  (active! context) (b/require! (some #{mode} modes) "unknown diagnostic mode")
  (try
    (let [prepared (prepare-module! context module) expected (assoc (:base prepared) "mode" mode) ^String key (j/digest expected)
          parent (.resolve ^Path (:cache context) (str module "/" mode)) output (.resolve parent key)
          lock (.resolve ^Path (:cache context) (str "locks/" key ".lock"))]
      (files/locked lock
        (fn []
          (active! context) (verify! context prepared)
          (if (Files/isRegularFile (.resolve output "result.json") b/no-links)
            (load-complete! context prepared mode output expected)
            (execute! context prepared mode output expected)))))
    (catch Throwable error (swap! (:binding context) assoc ::stopped true ::cause (.getMessage error)) (throw error))))
(defn module!
  "Retain four independently reusable modes; ordinary profiler failure does not alter quiet validity."
  [context module]
  (let [results (reduce (fn [result mode] (assoc result mode (run! context module mode))) {} modes)
        valid (every? #(zero? (get-in results [% "exit_code"])) ["full" "header" "check"])
        full (get-in results ["full" "wall_seconds"]) header (get-in results ["header" "wall_seconds"]) checked (get-in results ["check" "wall_seconds"])]
    {"module" module "valid_quiet_runs" valid "runs" results
     "estimated_import_setup_seconds" (when valid header) "estimated_declaration_seconds" (when valid (max 0 (- checked header)))
     "estimated_emission_seconds" (when valid (max 0 (- full checked)))
     "note" "Differences between separate runs are estimates. Profiler frames overlap."}))
(defn selected!
  "Run ordered module requests with bounded coordinators; the injected runner owns native concurrency."
  [context modules jobs]
  (b/require! (and (seq modules) (= (count modules) (count (set modules))) (integer? jobs) (<= 1 jobs 4)) "invalid profiling selection or worker count")
  (doseq [module modules] (prepare-module! context module))
  (let [pool (Executors/newFixedThreadPool (min jobs (count modules))) completed (ExecutorCompletionService. pool)
        futures (mapv (fn [[index module]] (.submit completed ^Callable (bound-fn [] [index (module! context module)]))) (map-indexed vector modules))]
    (try
      (loop [remaining (count modules) results (vec (repeat (count modules) nil))]
        (if (zero? remaining) results
          (let [[index result] (try (.get ^Future (.take completed)) (catch ExecutionException error (throw (.getCause error))))]
            (recur (dec remaining) (assoc results index result)))))
      (catch Throwable error
        (swap! (:binding context) assoc ::stopped true ::cause (.getMessage error))
        (doseq [^Future future futures] (.cancel future true))
        (.shutdownNow pool)
        (when (or (instance? InterruptedException error) (:interrupted (ex-data error))) (.interrupt (Thread/currentThread)))
        (throw error))
      (finally
        (.shutdown pool)
        (let [interrupted (volatile! (Thread/interrupted))]
          (try
            (loop []
              (let [done? (try (.awaitTermination pool 100 TimeUnit/MILLISECONDS)
                               (catch InterruptedException _ (vreset! interrupted true) false))]
                (when-not done? (recur))))
            (finally (when @interrupted (.interrupt (Thread/currentThread))))))))))
