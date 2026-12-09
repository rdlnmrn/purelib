(ns purelib.axioms.workflow
  "One checked audit request with retained inputs, isolated readers and atomic pass publication."
  (:require [clojure.set :as set] [clojure.string :as str] [purelib.cli :as cli] [purelib.axioms.lake-prepared :as lake-prepared]
            [purelib.artifacts.bytes :as b] [purelib.artifacts.names :as names]
            [purelib.artifacts.execution-coverage :as execution-coverage]
            [purelib.artifacts.imports :as imports] [purelib.artifacts.inputs :as compiled]
            [purelib.artifacts.audit :as audit] [purelib.json :as j]
            [purelib.artifacts.preparation :as preparation]
            [purelib.kernel.inputs :as inputs] [purelib.source.catalog :as catalog]
            [purelib.source.audit :as source] [purelib.verification.lock :as lock]
            [purelib.nanoda.planning :as planning] [purelib.lint.cli :as lake]
            [purelib.process :as process] [purelib.resources :as resources]
            [purelib.watchdog :as watchdog] [purelib.runtime :as runtime]
            [purelib.verification.compatibility :as claims])
  (:import [java.nio.file Files Path FileVisitOption StandardOpenOption]
           [java.nio.channels FileChannel]
           [java.util.concurrent Executors Callable TimeUnit TimeoutException ExecutionException]
           [java.util.concurrent.atomic AtomicInteger]))

(set! *warn-on-reflection* true)

(def usage
  (str/join "\n"
    ["Usage: scripts/check-axioms.sh [--no-build] [--configured-scripts] [--report-ir-only] [--full | MODULE_OR_FILE ...]"
     "No targets (or --full): audit every active project module."
     "Targets: audit the named modules/files and their complete transitive axiom closures."
     "Select safe non-meta source-facing declarations and registered compiler rewrites."
     "--configured-scripts includes the harness/checkpoint roots declared to Lake."
     "Full audits including configured scripts require authoritative execution coverage."
     "--no-build requires current artifacts, including audit and regression prerequisites."
     "--report-ir-only requires AXIOM_AUDIT_REPORT_DIR; its inventory is diagnostic."
     "The canonical mathematical audit, regression-owner audit and executable replay always run."
     "AXIOM_AUDIT_REPORT_DIR retains complete reports and disables pass reuse."]))

(def schema "purelib-axiom-workflow-v1-retained-inputs")

(defn arguments [args environment]
  (let [options (cli/arguments args {:flags {"--no-build" :no-build "--configured-scripts" :configured
                                             "--report-ir-only" :ir "--full" :full
                                             "--help" :help "-h" :help}
                                     :positionals :targets :defaults {}})
        report (not-empty (get environment "AXIOM_AUDIT_REPORT_DIR"))]
    (cli/usage! (not (and (:full options) (seq (:targets options)))) "--full cannot be combined with module/file targets")
    (cli/usage! (or (not (:ir options)) report) "--report-ir-only requires AXIOM_AUDIT_REPORT_DIR")
    (assoc options :report report)))

(defn- directory! [path]
  (Files/createDirectories (b/path path) (make-array java.nio.file.attribute.FileAttribute 0)) (b/path path))

(defn- delete-tree! [path]
  (with-open [paths (Files/walk path (make-array FileVisitOption 0))]
    (doseq [file (reverse (sort (iterator-seq (.iterator paths))))] (Files/deleteIfExists file))))

(defn- text! [path value]
  (j/atomic-write! path #(.write ^java.io.Writer % ^String value)))

(defn- tsv! [path rows]
  (text! path (str/join (map #(str (str/join "\t" %) "\n") rows))))

(defn- number! [text]
  (b/require! (and (string? text) (re-matches #"[0-9]+" text)) "invalid audit declaration count")
  (try (Long/parseLong text) (catch NumberFormatException _ (throw (ex-info "audit declaration count overflow" {})))))

(defn- exit-code [result]
  (cond (:timed-out result) 124 (:cancelled result) 130
        (neg? (:raw-exit-code result)) (- 128 (:raw-exit-code result)) :else (:raw-exit-code result)))
(def ^:dynamic *capture-io* false)

(defn- command! [registry command options]
  (let [capture? (and *capture-io* (:inherit-io options))
        output (when capture? (Files/createTempFile "axiom-command-" ".log" (make-array java.nio.file.attribute.FileAttribute 0)))
        opts (if capture? (-> options (dissoc :inherit-io) (assoc :output output)) options)]
    (try
      (let [result (process/run! registry (mapv str command) opts)
            code (exit-code result)]
        (when (and capture? (Files/exists output b/no-links))
          (print (b/read-text output))
          (flush))
        (when-not (zero? code) (throw (ex-info "axiom audit command failed" {:exit-code code :command (vec command)})))
        result)
      (finally
        (when output (Files/deleteIfExists output))))))
(defn- selected! [session cwd options policy]
  (let [root (:root session) include? (boolean (:configured options))
        paths (catalog/select! session [:audit include?] #(catalog/discover-active root @(:config session) include?))
        all (mapv #(catalog/module-name (catalog/label root %)) paths)
        boundary (set all)
        targets (mapv (fn [target]
                        (let [module (if (str/ends-with? target ".lean")
                                       (let [path (.normalize (.resolve (b/path cwd) ^String target))]
                                         (cli/usage! (catalog/file? path) (str "axiom audit: source does not exist: " target))
                                         (catalog/module-name (catalog/label root (.toRealPath path b/no-links)))) target)]
                          (cli/usage! (contains? boundary module) (str "axiom audit: not an active project module: " module)) module))
                      (:targets options))
        regression (get policy "regression_module")]
    (b/require! (and (seq all) (contains? boundary regression)) "axiom audit: required regression owner is missing from the project inventory")
    {:all all :explicit targets
     :selected (vec (sort names/string-compare (conj (set (if (seq targets) targets all)) regression)))
     :scope (if (seq targets) "scoped" "full")}))

(defn- bounded-groups
  "Bound the extra imports beyond the largest individual closure in a batch."
  [records graph chunk-size additional-import-limit]
  (loop [remaining (seq records) batch [] imported #{} largest 0 batches []]
    (if-let [[surface name :as record] (first remaining)]
      (let [closure (if (= surface "project") (planning/closure graph [name]) #{})
            combined (set/union imported closure)
            next-largest (max largest (count closure))]
        (if (and (seq batch)
                 (or (>= (count batch) chunk-size)
                     (> (- (count combined) next-largest) additional-import-limit)))
          (recur (next remaining) [record] closure (count closure) (conj batches batch))
          (recur (next remaining) (conj batch record) combined next-largest batches)))
      (cond-> batches (seq batch) (conj batch)))))

(defn groups
  "Isolate standalone owners and their importers into separate reader environments."
  ([records graph config] (groups records graph config 160))
  ([records graph config chunk-size] (groups records graph config chunk-size nil))
  ([records graph config chunk-size additional-import-limit]
   (b/require! (= (count records) (count (set records))) "duplicate selected audit record")
   (let [chunk-size (max 1 (long chunk-size))
         isolated (planning/importers graph (planning/entrypoints config))
         separate? (fn [[surface module]]
                     (case surface "project" (do (b/require! (contains? graph module) (str "missing selected compiled module: " module))
                                                 (contains? isolated module))
                                   "canonical" (do (b/require! (= module "@canonical") "invalid canonical audit record") false)
                                   (throw (ex-info "invalid audit surface" {}))))
         grouped (group-by separate? records)
         standalone (get grouped true)
         ordinary (get grouped false)
         batches (if additional-import-limit
                   (bounded-groups ordinary graph chunk-size additional-import-limit)
                   (mapv vec (partition-all chunk-size ordinary)))
         result (into batches
                      (map vector) standalone)]
     (b/require! (= (frequencies records) (frequencies (mapcat identity result))) "audit plan omitted selected records")
     result)))

(defn- planned-groups [records graph config {:keys [workers cores]}]
  (let [w (max 1 (long workers))
        small? (or (<= (long cores) 4) (= w 1))
        n (count records)
        chunk-size (if (<= n (* 160 w))
                     160
                     (min 256 (max 160 (quot (+ n w -1) w))))]
    (groups records graph config chunk-size (when small? 800))))

(defn- make-progress [steps total]
  (when (and steps (pos? (long steps)))
    (let [steps (long steps)
          total (long total)
          done (AtomicInteger. 0)
          emitted (AtomicInteger. 0)
          bucket-fresh (atom false)
          last-mark (atom (System/nanoTime))
          lock (Object.)
          emit-step! (fn [id reused? elapsed-ms]
                       (let [payload (cond-> {"id" (str id) "ok" true "reused" (boolean reused?)}
                                       (and (not reused?) (pos? (long elapsed-ms)))
                                       (assoc "elapsedMs" (long elapsed-ms)))]
                         (println (str "@@PROGRESS " (j/encoded payload false)))
                         (flush)))
          emit-up-to! (fn [target]
                        (locking lock
                          (loop []
                            (let [next (inc (.get emitted))]
                              (when (<= next target)
                                (.set emitted next)
                                (let [now (System/nanoTime)
                                      prev @last-mark
                                      _ (reset! last-mark now)
                                      elapsed-ms (quot (- now prev) 1000000)
                                      reused? (not (first (reset-vals! bucket-fresh false)))]
                                  (emit-step! next reused? elapsed-ms))
                                (recur))))))]
      {:tick! (fn [n reused?]
                (when-not reused? (reset! bucket-fresh true))
                (let [cur (.addAndGet done (int n))
                      limit (max 0 (dec steps))
                      target (if (pos? total) (min limit (quot (* (long cur) steps) total)) limit)]
                  (emit-up-to! target)))
       :finish! (fn [] (emit-up-to! steps))})))

(defn controller-budget
  "Reserve a bounded audit heap within the caller's host/cgroup memory headroom."
  [_environment]
  (let [available (resources/available-memory)
        mib (* 1024 1024)
        heap (if available (min 32768 (quot (* 3 available) (* 4 mib))) 4096)]
    (b/require! (>= heap 256) "insufficient memory for the axiom audit controller")
    {:heap-mib (int heap) :processors (int (min 32 (resources/cpus)))}))

(defn jobs
  "Use CPU limits and heap/RSS reservations to admit independent decoder arenas."
  ([environment job-count]
   (jobs environment job-count (resources/cpus) (resources/available-memory) (.maxMemory (Runtime/getRuntime))))
  ([_environment job-count cpu available heap-bytes]
   (let [reserve (* 2048 1024 1024) arena (* 1280 1024 1024)
         heap (max 1 (quot (max 0 (- heap-bytes reserve)) arena))]
     {:workers (int (min (max 1 job-count) heap (resources/axiom-jobs cpu available))) :cores cpu})))

(defn census-jobs
  "Admit independent lightweight execution-coverage arenas within CPU and heap/RSS headroom."
  ([environment job-count]
   (census-jobs environment job-count (resources/cpus) (resources/available-memory) (.maxMemory (Runtime/getRuntime))))
  ([_environment job-count cpu available heap-bytes]
   (let [reserve (* 512 1024 1024) arena (* 2048 1024 1024)
         heap (max 1 (quot (max 0 (- heap-bytes reserve)) arena))
         mem (if available (max 1 (quot available (* 6 resources/gib))) 1)]
     {:workers (int (min (max 1 job-count) cpu heap mem)) :cores cpu})))

(defn- sha256? [value]
  (and (string? value) (re-matches #"[0-9a-f]{64}" value)))

(defn- read-cache [path]
  (if-not (Files/isRegularFile path b/no-links) []
    (let [rows (keep (fn [line]
                       (try
                         (let [[surface module key signature fifth sixth :as fields] (str/split line #"\t" -1)
                               legacy? (= 5 (count fields))]
                           (when (and (#{"project" "canonical"} surface) (seq module)
                                      (sha256? key) (sha256? signature)
                                      (or legacy? (and (= 6 (count fields)) (sha256? fifth))))
                             [surface module key signature (when-not legacy? fifth)
                              (number! (if legacy? fifth sixth))]))
                         (catch Exception _ nil))) (str/split-lines (b/read-text path)))]
      (vec (mapcat (fn [[_ rows]] (when (= 1 (count rows)) rows)) (group-by #(subvec % 0 4) rows))))))

(defn- cache-line [[surface module key signature root-sha256 count-checked :as row]]
  (str/join "\t" (if root-sha256 row [surface module key signature count-checked])))

(defn- prepare! [binding selected search support]
  (let [roots (vec (sort names/string-compare (into (set selected) support)))
        prepared (preparation/compiled! binding roots search) response (:compiled-response prepared)
        by-name (into {} (:keys response))
        common (compiled/frame-hash (into ["purelib-shared-audit-inputs-v1"] (mapcat #(vector % (get by-name %)) support)))
        keys (into {} (map (fn [[name key]] [name (compiled/frame-hash ["purelib-audit-worker-input-v1" key common])]) (:keys response)))]
    (assoc prepared :response (assoc response :cache_keys (mapv #(vector % (get keys %)) roots)) :keys keys
           :graph (into {} (map (fn [[name node]] [name (:imports node)]) (:graph prepared))))))

(defn- desired [selected support key signature]
  (let [key! (fn [module] (or (get key module) (throw (ex-info (str "missing compiled input key: " module) {}))))
        canonical (compiled/frame-hash (into ["purelib-canonical-audit-inputs-v2"] (mapcat #(vector % (key! %)) support)))]
    (conj (mapv #(vector "project" % (key! %) signature) selected) ["canonical" "@canonical" canonical signature])))

(defn- worker! [index records prepared all options policy directory cores]
  (let [assigned (mapv second (filter #(= "project" (first %)) records))
        canonical? (boolean (some #(= "canonical" (first %)) records))
        result (.resolve ^Path directory (str "ProjectAxiomAudit." index ".tsv"))
        request {"project" all "assigned" assigned "canonical" canonical?
                 "search" (mapv str (:search (:context prepared)))
                 "report_ir_only" (boolean (:ir options)) "result" (str result)}
        out (java.io.StringWriter.)]
    (when (:report options)
      (text! (.resolve ^Path directory (str "project-modules." index ".txt")) (str (str/join "\n" assigned) (when (seq assigned) "\n")))
      (tsv! (.resolve ^Path directory (str "assignments." index ".tsv")) records)
      (j/write-file! (.resolve ^Path directory (str "ProjectAxiomAudit." index ".json"))
                     {:assigned_manifest (str (.resolve ^Path directory (str "project-modules." index ".txt")))
                      :input_manifest (str (.resolve ^Path directory "input-modules.txt"))
                      :canonical (str canonical?) :report_ir_only (str (boolean (:ir options)))
                      :result (str result) :project_modules all :assigned_modules assigned :core_budget cores} true))
    (let [outcome (binding [*out* out *err* out]
                    (try (watchdog/within! 300000 15000
                           (fn [check!]
                             (let [context (imports/retained-context (:context prepared))
                                   value (if (:execution-coverage-only options)
                                           (assoc (audit/execution-coverage-only request policy context)
                                                  :ok true :message "checked physical IR execution coverage")
                                           (audit/check request policy context
                                             {:source-check! (:source-check! prepared)
                                              :bind-logical-roots true
                                              :write-diagnostics (boolean (:report options))
                                              :check-execution-coverage (boolean (:check-execution-coverage options))}))]
                               (check!) (println (str (when-not (:ok value) "error: ") (:message value))) value)))
                         (catch Exception error (println (str "error: " (.getMessage error))) {:ok false :message (.getMessage error)})))]
      (when (:report options) (text! (.resolve ^Path directory (str "ProjectAxiomAudit." index ".log")) (str out)))
      (assoc (select-keys outcome [:ok :execution-coverage :logical-root-bindings])
             :index index :records records :result result :log (str out)))))

(defn- workers!
  ([groups prepared all options policy directory budget]
   (workers! groups prepared all options policy directory budget nil))
  ([groups prepared all options policy directory budget on-done!]
   (let [prepared (update prepared :context imports/index-regions)
         executor (Executors/newFixedThreadPool (:workers budget))
         futures (mapv (fn [index records]
                         (let [^Callable task
                               (bound-fn []
                                 (let [outcome (worker! index records prepared all options policy directory
                                                        (max 1 (quot (:cores budget) (:workers budget))))]
                                   (when on-done! (on-done! outcome))
                                   outcome))]
                           (.submit executor task)))
                       (range) groups)]
     (try
       (mapv (fn [index future]
               (loop []
                 (let [value (try {:value (.get ^java.util.concurrent.Future future 30 TimeUnit/SECONDS)}
                                  (catch TimeoutException _ nil)
                                  (catch ExecutionException error (throw (.getCause error))))]
                   (if value (:value value)
                     (do (println (str "axiom audit: waiting for worker " index)) (flush) (recur)))))) (range) futures)
       (finally (.shutdownNow executor)
                (b/require! (.awaitTermination executor 15 TimeUnit/SECONDS) "audit readers did not stop after cancellation"))))))

(defn- checked-results [outcomes misses]
  (let [rows (vec (mapcat (fn [{:keys [result records logical-root-bindings]}]
                           (let [rows (mapv (fn [line]
                                  (let [[surface module value :as fields] (str/split line #"\t" -1)]
                                    (b/require! (= 3 (count fields)) "malformed audit worker result")
                                    [[surface module] (number! value)])) (str/split-lines (b/read-text result)))]
                             (b/require! (= (frequencies records) (frequencies (map first rows)))
                                         "audit worker returned results outside its assigned scope")
                             (b/require! (= (set records) (set (keys logical-root-bindings)))
                                         "axiom audit worker omitted its logical root identities")
                             (mapv (fn [[record count-checked]]
                                     (let [[signature count-roots :as binding] (get logical-root-bindings record)]
                                       (b/require! (and (= 2 (count binding)) (= count-checked count-roots)
                                                        (sha256? signature))
                                                   "axiom audit worker returned inconsistent logical root identities")
                                       [record binding]))
                                   rows))) outcomes))
        bindings (into {} rows) expected (set (map #(subvec % 0 2) misses))]
    (b/require! (and (= (count rows) (count bindings)) (= expected (set (keys bindings))))
                "axiom audit worker returned inconsistent cache results")
    (mapv #(into % (get bindings (subvec % 0 2))) misses)))

(defn- json-safe-value [v]
  (cond
    (keyword? v) (name v)
    (map? v) (into {} (map (fn [[k val]] [k (json-safe-value val)])) v)
    (sequential? v) (mapv json-safe-value v)
    (set? v) (mapv json-safe-value (sort-by str v))
    :else v))

(defn- authoritative-execution-summary [runtime-pins outcomes]
  (let [coverages (keep :execution-coverage outcomes)
        all-present? (and (seq outcomes) (= (count outcomes) (count coverages)))
        worker-violations (into [] (mapcat :violations) coverages)
        pin-violations (if (true? (:verified runtime-pins))
                         []
                         [{:kind "runtime-pin-mismatch"
                           :rule execution-coverage/rule-standard-runtime
                           :reason (or (:reason runtime-pins) "unverified-runtime-pins")
                           :mismatches (:mismatches runtime-pins)}])
        violations (->> (into pin-violations worker-violations)
                        (map json-safe-value)
                        distinct
                        (sort-by (fn [v]
                                   [(str (:kind v)) (str (:rule v)) (str (:module v))
                                    (str (:owner v)) (str (:name v)) (str (:source v))
                                    (str (:target v)) (str (:reason v))]))
                        vec)
        complete? (and all-present?
                       (true? (:verified runtime-pins))
                       (every? #(true? (:ok %)) coverages)
                       (empty? violations))
        merge-counts (fn [k]
                       (into (sorted-map)
                             (reduce (fn [acc m] (merge-with + acc m)) {} (map k coverages))))]
    {:complete? complete?
     :rules [execution-coverage/rule-standard-runtime
             execution-coverage/rule-project-implemented-by
             execution-coverage/rule-physical-ir-closure]
     :runtime_pins (json-safe-value runtime-pins)
     :visited_ir_nodes (reduce + 0 (map :visited_ir_nodes coverages))
     :verified_ctor_idx_registrations (reduce + 0 (map :verified_ctor_idx_registrations coverages))
     :verified_ctor_idx_reached (reduce + 0 (map :verified_ctor_idx_reached coverages))
     :checked_csimp_edges (reduce + 0 (map :checked_csimp_edges coverages))
     :admitted_externs (merge-counts :admitted_externs)
     :admitted_core_unsafes (merge-counts :admitted_core_unsafes)
     :violation_count (count violations)
     :violations (vec (take 100 violations))}))

(def ^:private execution-cache-schema "purelib-execution-coverage-cache-v1")

(defn- execution-cache-key [surface module input-key]
  (str surface "\t" module "\t" input-key))

(defn- normalize-cached-coverage [raw]
  (when (and (map? raw) (true? (get raw "ok")) (empty? (get raw "violations")))
    (let [as-long-map (fn [m]
                        (when (map? m)
                          (into (sorted-map)
                                (map (fn [[k v]] [(str k) (long v)]))
                                m)))
          externs (as-long-map (get raw "admitted_externs"))
          unsafes (as-long-map (get raw "admitted_core_unsafes"))]
      (when (and (integer? (get raw "visited_ir_nodes"))
                 (integer? (get raw "verified_ctor_idx_registrations"))
                 (integer? (get raw "verified_ctor_idx_reached"))
                 (integer? (get raw "checked_csimp_edges"))
                 externs unsafes)
        {:ok true
         :visited_ir_nodes (long (get raw "visited_ir_nodes"))
         :verified_ctor_idx_registrations (long (get raw "verified_ctor_idx_registrations"))
         :verified_ctor_idx_reached (long (get raw "verified_ctor_idx_reached"))
         :checked_csimp_edges (long (get raw "checked_csimp_edges"))
         :admitted_externs externs
         :admitted_core_unsafes unsafes
         :violations []}))))

(defn- read-execution-cache [^Path path expected-signature]
  (if-not (Files/isRegularFile path b/no-links)
    {:passes {} :summaries {}}
    (try
      (let [data (j/read-file path)]
        (if (and (= execution-cache-schema (get data "schema"))
                 (= expected-signature (get data "exec_signature"))
                 (map? (get data "passes"))
                 (map? (get data "summaries")))
          (let [summaries (into {} (keep (fn [[sid raw]]
                                           (when-let [norm (normalize-cached-coverage raw)]
                                             [(str sid) norm])))
                                (get data "summaries"))
                passes (into {} (keep (fn [[k sid]]
                                        (when (contains? summaries (str sid))
                                          [(str k) (str sid)])))
                             (get data "passes"))]
            {:passes passes :summaries summaries})
          {:passes {} :summaries {}}))
      (catch Exception _ {:passes {} :summaries {}}))))

(defn- compact-coverage-summary [cov]
  {:ok true
   :visited_ir_nodes (long (:visited_ir_nodes cov))
   :verified_ctor_idx_registrations (long (:verified_ctor_idx_registrations cov))
   :verified_ctor_idx_reached (long (:verified_ctor_idx_reached cov))
   :checked_csimp_edges (long (:checked_csimp_edges cov))
   :admitted_externs (into (sorted-map) (:admitted_externs cov))
   :admitted_core_unsafes (into (sorted-map) (:admitted_core_unsafes cov))
   :violations []})

(defn- write-execution-cache! [^Path path exec-signature old-cache fresh-outcomes wanted verify!]
  (let [key-by-record (into {} (map (fn [[surface module key _]] [[surface module] key])) wanted)
        updated (reduce
                  (fn [acc {:keys [ok records execution-coverage]}]
                    (if (and ok (true? (:ok execution-coverage)) (empty? (:violations execution-coverage)))
                      (let [summary (compact-coverage-summary execution-coverage)
                            sid (j/digest summary)]
                        (-> acc
                            (assoc-in [:summaries sid] summary)
                            (update :passes
                                    (fn [p]
                                      (reduce (fn [m [surface module :as rec]]
                                                (if-let [k (get key-by-record rec)]
                                                  (assoc m (execution-cache-key surface module k) sid)
                                                  m))
                                              p records)))))
                      acc))
                  old-cache
                  fresh-outcomes)
        used-sids (set (vals (:passes updated)))
        pruned-summaries (into (sorted-map) (filter (fn [[sid _]] (contains? used-sids sid))) (:summaries updated))
        payload {:schema execution-cache-schema
                 :exec_signature exec-signature
                 :passes (into (sorted-map) (:passes updated))
                 :summaries pruned-summaries}]
    (j/atomic-write! path #(j/write! % payload false) verify!)))

(defn- execution-coverage [current outcomes policy prepared & [runtime-pins]]
  (let [runtime-pins (or runtime-pins (:runtime-pins prepared))
        expected (into {} (map #(vector (subvec % 0 2) %)) current)
        covered (mapcat :records outcomes)]
    (b/require! (and (every? :ok outcomes)
                     (seq expected) (= (count current) (count expected))
                     (= (frequencies (keys expected)) (frequencies covered)))
                "execution coverage workers did not cover the exact logical assignments")
    (let [scopes (mapv (fn [[_ [surface module input logical-signature logical-roots-sha256 count-checked]]]
                         {:surface surface :module module
                          :scanned_modules (if (= module "@canonical")
                                             (vec (sort (get policy "canonical"))) [module])
                          :input_key input :logical_signature logical-signature
                          :logical_roots_sha256 logical-roots-sha256
                          :root_count count-checked})
                       (sort-by key expected))
          roots (reduce + 0 (map :root_count scopes))
          _ (b/require! (pos? roots) "execution coverage has no mathematical roots")
          authoritative (authoritative-execution-summary runtime-pins outcomes)
          complete? (boolean (:complete? authoritative))]
      {:schema (claims/revision :axiom-execution)
       :status (if complete? "verified" "incomplete")
       :diagnostic_only (not complete?)
       :logical_revision (claims/revision :axioms)
       :selected_root_assignments roots
       :scopes (mapv #(assoc % :physical_coverage (if complete? "complete" "incomplete")) scopes)
       :authoritative_execution_coverage (dissoc authoritative :complete?)})))

(defn- incomplete-execution! [report cache verify!]
  (let [path (.resolve ^Path cache (str "execution-obligations/" (j/digest report) ".json"))
        violations (get-in report [:authoritative_execution_coverage :violations])
        detail (when (seq violations)
                 (str " (" (count violations) " execution violations, e.g. "
                      (str/join ", " (map #(str (name (:kind %)) ":" (or (:name %) (:module %) (:reason %)))
                                          (take 5 violations))) ")"))]
    (j/atomic-write! path #(j/write! % report false) verify!)
    (throw (ex-info (str "combined axiom audit incomplete: authoritative execution coverage failed for "
                         (:selected_root_assignments report) " selected root assignments" detail "; obligations: " path)
                    {:execution-coverage :incomplete :report (str path)}))))

(defn- compact-verified-receipt [report binding handoff]
  (cond-> (assoc report
                 :runtime_phase_key (runtime/phase-key binding ['purelib.axioms.workflow
                                                                'purelib.artifacts.execution-coverage]))
    handoff (assoc :request_sha (:request-sha handoff)
                   :executable_pins (:executable-pins handoff))))

(defn- publish-verified-execution! [report cache binding handoff verify!]
  (let [receipt (compact-verified-receipt report binding handoff)
        archive (.resolve ^Path cache (str "execution-verified/" (j/digest receipt) ".json"))
        summary (:authoritative_execution_coverage receipt)]
    (j/atomic-write! archive #(j/write! % receipt false) verify!)
    (when-let [output (:output handoff)]
      (j/atomic-write! output #(j/write! % receipt false) verify!))
    (println (str "axiom audit execution coverage: verified ("
                  (:visited_ir_nodes summary) " IR nodes, "
                  (:verified_ctor_idx_registrations summary) " ctorIdx registrations, "
                  (count (:admitted_externs summary)) " admitted standard-runtime externs); receipt: "
                  (or (:output handoff) archive)))
    (flush)))

(defn- reports! [_root directory options wanted prepared groups outcomes]
  (when-let [target (:report options)]
    (let [destination (Files/createTempDirectory (directory! target) "run." (make-array java.nio.file.attribute.FileAttribute 0))
          response (:response prepared)]
      (tsv! (.resolve destination "inputs.tsv") wanted)
      (j/write-file! (.resolve destination "module-inputs.json") (:inventory response) true)
      (tsv! (.resolve destination "metadata-fingerprints.tsv") (:metadata_keys response))
      (tsv! (.resolve destination "host-input-fingerprints.tsv") (:cache_keys response))
      (tsv! (.resolve destination "worker-plan.tsv") (mapcat (fn [i group] (map #(into [i] %) group)) (range) groups))
      (doseq [{:keys [index]} outcomes
              [^String from ^String to] [[(str "ProjectAxiomAudit." index ".tsv.closures.jsonl") (str "closures." index ".jsonl")]
                                         [(str "ProjectAxiomAudit." index ".tsv.constructions.jsonl") (str "constructions." index ".jsonl")]
                                         [(str "ProjectAxiomAudit." index ".json") (str "worker." index ".json")]
                                         [(str "assignments." index ".tsv") (str "assignments." index ".tsv")]
                                         [(str "ProjectAxiomAudit." index ".log") (str "worker." index ".log")]]]
        (let [source (.resolve ^Path directory from)]
          (when (Files/isRegularFile source b/no-links) (Files/copy source (.resolve destination to) ^"[Ljava.nio.file.CopyOption;" (make-array java.nio.file.CopyOption 0)))))
      (when (:ir options)
        (doseq [{:keys [index]} outcomes :let [source (.resolve ^Path directory (str "ProjectAxiomAudit." index ".tsv.ir-only.jsonl"))]
                :when (Files/isRegularFile source b/no-links)]
          (Files/copy source (.resolve destination (str "ir-only." index ".jsonl")) ^"[Ljava.nio.file.CopyOption;" (make-array java.nio.file.CopyOption 0))))
      (with-open [files (Files/walk (.resolve (inputs/repository) "scripts/clojure/src") (make-array FileVisitOption 0))]
        (doseq [^Path file (iterator-seq (.iterator files)) :when (Files/isRegularFile file b/no-links)]
          (let [relative (.relativize (.resolve (inputs/repository) "scripts/clojure/src") file)
                target (.resolve (.resolve destination "checker-clojure") relative)]
            (directory! (.getParent target)) (Files/copy file target ^"[Ljava.nio.file.CopyOption;" (make-array java.nio.file.CopyOption 0)))))
      (println (str "axiom audit diagnostic records: " destination))
      destination)))

(defn- check-bound!
  [root cwd options environment handoff]
  (let [session (or (:session handoff) (catalog/session root)) binding (:binding session) ^Path root (:root session)
        policy audit/policy {:keys [all selected scope]} (selected! session cwd options policy)
        combined? (and (:configured options) (= "full" scope))
        options (cond-> options combined? (assoc :check-execution-coverage true))
        support (vec (get policy "support")) support-project (vec (sort names/string-compare (remove #(str/starts-with? % "Lean.") support)))
        registry (process/registry) directory (Files/createTempDirectory "ccl-project-axioms-" (make-array java.nio.file.attribute.FileAttribute 0))
        runner (str (.resolve root (if (= root (inputs/repository))
                                     "scripts/axioms/diagnostic-lake.sh" "scripts/run-lake.sh")))
        build-options (cond-> ["--quiet" "--wfail"] (:no-build options) (conj "--no-build"))
        cache-option (get environment "AXIOM_AUDIT_CACHE" "1")
        cache? (and (= "1" cache-option) (not (:report options)))
        cache (b/path (get environment "AXIOM_AUDIT_CACHE_DIR" (str (.resolve root ".lake/axiom-audit"))))
        manifest (.resolve cache "passes-v1.tsv")]
    (try
      (b/require! (#{"0" "1"} cache-option) "AXIOM_AUDIT_CACHE must be 0 or 1")
      (directory! cache)
      (b/require! (and (seq support) (= (count support) (count (set support)))) "empty or duplicate audit support inventory")
      (jobs environment 1)
      (inputs/runtime! binding)
      (doseq [file (cond-> [(.resolve root "lean-toolchain")
                            (.resolve (inputs/repository) "scripts/check-axioms.sh")
                            (.resolve (inputs/repository) "scripts/clojure/src/purelib/axioms/cli.clj")]
                     (not handoff) (conj runner))]
        (inputs/observe! binding file "axiom-workflow-tool" true))
      (let [signature (j/digest {:schema schema :project all :policy policy
                                 :verifier (claims/revision :axioms)})]
        (let [source-paths (mapv (fn [module] (.resolve root (str (str/replace module "." "/") ".lean")))
                                 (distinct (concat selected support-project)))
              existing-rows (:rows @binding)
              uncached-sources (filterv #(not (contains? existing-rows (str (.normalize ^Path %)))) source-paths)]
          (when (>= (count uncached-sources) 64)
            (let [pool (Executors/newFixedThreadPool (int (min 32 (max 1 (resources/cpus)))))
                  chunk-size (max 16 (quot (+ (count uncached-sources) 63) 64))]
              (try
                (let [futs (mapv (fn [chunk]
                                   (.submit pool ^Callable
                                     (fn []
                                       (mapv (fn [^Path p]
                                               (let [p (.normalize p)
                                                     before (inputs/signature p)
                                                     sha (when before (b/file-sha p))
                                                     after (inputs/signature p)]
                                                 (b/require! (and before sha (= before after)) (str "changed while binding: " p))
                                                 [{:path (str p) :sha256 sha :bytes (nth (second after) 2) :roles ["selected-audit-source"]} before]))
                                             chunk))))
                                 (partition-all chunk-size uncached-sources))
                      entries (into [] (mapcat (fn [^java.util.concurrent.Future f] (.get f))) futs)]
                  (inputs/retain-many! binding entries))
                (finally (.shutdownNow pool)))))
          (doseq [source source-paths]
            (inputs/observe! binding source "selected-audit-source" true)))
        (println (str "axiom audit: " scope " scope, " (count selected) " project modules")) (flush)
        (when-not handoff
          (try (command! registry (into [runner] (concat build-options ["build"]
                                                         (map #(str "+" %) (distinct (concat selected support-project)))
                                                         ["fraction_regression"]))
                         {:cwd root :environment environment :output (.resolve directory "build.log") :aggregate true :timeout-ms nil})
               (catch Exception error
                 (clojure.core/binding [*out* *err*] (when (Files/isRegularFile (.resolve directory "build.log") b/no-links) (print (b/read-text (.resolve directory "build.log")))))
                 (throw (ex-info "axiom audit: build/currentness gate failed; no axiom audit was run." (ex-data error) error)))))
        (let [audit!
              (fn []
                (try
                  (let [checked (or (:checked handoff)
                                    (clojure.core/binding [lake/*compiler-environment* environment]
                                      (lake/checked-environment registry root runner [])))
                        _ (b/require! (seq (get checked "LEAN_SYSROOT")) "checked Lake environment omitted LEAN_SYSROOT")
                        search (or (:search handoff)
                                   (mapv #(str (.normalize (b/path %)))
                                         (concat (if-some [path (get checked "LEAN_PATH")] (str/split path #":" -1) [])
                                                 [(str (.resolve (b/path (get checked "LEAN_SYSROOT")) "lib/lean"))])))]
                    (with-open [channel (FileChannel/open (.resolve cache "lock") (into-array java.nio.file.OpenOption [StandardOpenOption/CREATE StandardOpenOption/WRITE]))
                                _lock (.lock channel)]
                      (let [prepared (watchdog/within! 300000 15000 (fn [check!] (let [value (prepare! binding selected search support)] (check!) value)))
                            _ (when handoff ((:verify! handoff) prepared))
                            sources (source/scan! session all (:graph prepared))
                            sdk (get checked "LEAN_SYSROOT")
                            prepared (cond-> prepared
                                       (seq sources) (assoc :source-check! #(source/check! session checked prepared sources %))
                                       combined? (assoc :runtime-pins (execution-coverage/observe-runtime-pins! binding sdk)))
                            cache? (and cache? (empty? sources))
                            wanted (desired selected support (:keys prepared) signature)
                            tracker (make-progress (:progress options) (count wanted))
                            old (if cache? (read-cache manifest) [])
                            indexed (into {} (keep (fn [row]
                                                     (when (or (not combined?) (nth row 4))
                                                       [(subvec row 0 4) row]))) old)
                            hits (mapv indexed (filter indexed wanted)) misses (vec (remove indexed wanted))
                            miss-records (mapv #(subvec % 0 2) misses)
                            worker-groups (planned-groups miss-records (:graph prepared) @(:config session)
                                                          (jobs environment (max 1 (count miss-records))))
                            budget (jobs environment (count worker-groups))
                            _ (when (:report options) (text! (.resolve directory "input-modules.txt") (str (str/join "\n" (get-in prepared [:response :inventory :roots])) "\n")))
                            _ (println (str "axiom audit: " (count worker-groups) " environments, " (:workers budget) " reader workers"))
                            _ (when (and tracker (not combined?) (seq hits))
                                ((:tick! tracker) (count hits) true))
                            outcomes (workers! worker-groups prepared all options policy directory budget
                                               (when tracker
                                                 (fn [outcome] ((:tick! tracker) (count (:records outcome)) false))))]
                        (doseq [outcome outcomes] (print (:log outcome))) (flush)
                        (reports! root directory options wanted prepared worker-groups outcomes)
                        (b/require! (every? :ok outcomes) "axiom audit worker failed")
                        (let [fresh (checked-results outcomes misses) current (into hits fresh)
                              project (filter #(= "project" (first %)) current)
                              canonical (filter #(= "canonical" (first %)) current)]
                          (b/require! (and (= (count selected) (count project)) (= 1 (count canonical)) (pos? (last (first canonical))))
                                      "axiom audit cache did not cover the complete audit surface")
                          (when-not handoff
                            (let [executable (.resolve root ".lake/build/bin/fraction_regression")]
                              (inputs/observe! binding executable "audit-regression-executable" true)
                              (command! registry [(str executable)] {:cwd root :environment checked :inherit-io true :timeout-ms 300000})))
                          (let [verify! #(if handoff
                                           ((:verify! handoff) prepared)
                                           (do (catalog/verify-scopes! session) (inputs/verify-signatures! binding)
                                               (preparation/verify-packages! prepared)))
                                exec-cache-path (.resolve cache "execution-passes-v1.json")
                                exec-signature (when combined?
                                                 (j/digest {:schema execution-cache-schema
                                                            :logical_signature signature
                                                            :execution_schema (claims/revision :axiom-execution)
                                                            :runtime_phase (runtime/phase-key binding
                                                                             ['purelib.artifacts.execution-coverage
                                                                              'purelib.artifacts.ir-calls.core
                                                                              'purelib.artifacts.audit])}))
                                old-exec-cache (if (and combined? cache?)
                                                 (read-execution-cache exec-cache-path exec-signature)
                                                 {:passes {} :summaries {}})
                                {:keys [execution-report fresh-census]}
                                (if combined?
                                  (let [exec-passes (:passes old-exec-cache)
                                        exec-summaries (:summaries old-exec-cache)
                                        hit-exec-pairs (mapv (fn [[surface module key _ :as row]]
                                                               (let [sid (get exec-passes (execution-cache-key surface module key))]
                                                                 [row (when sid (get exec-summaries sid)) sid]))
                                                             hits)
                                        exec-hits (filterv second hit-exec-pairs)
                                        exec-misses (mapv first (remove second hit-exec-pairs))
                                        _ (when (and tracker (seq exec-hits))
                                            ((:tick! tracker) (count exec-hits) true))
                                        cached-outcomes
                                        (mapv (fn [[sid entries]]
                                                {:ok true
                                                 :records (mapv #(subvec (first %) 0 2) entries)
                                                 :execution-coverage (get exec-summaries sid)})
                                              (group-by #(nth % 2) exec-hits))
                                        hit-miss-records (mapv #(subvec % 0 2) exec-misses)
                                        cached-groups (planned-groups hit-miss-records (:graph prepared)
                                                                                      @(:config session)
                                                                                      (census-jobs environment (max 1 (count hit-miss-records))))
                                        fresh-census (when (seq cached-groups)
                                                       (workers! cached-groups prepared all
                                                                 (assoc options :execution-coverage-only true :report nil :ir false)
                                                                 policy directory (census-jobs environment (count cached-groups))
                                                                 (when tracker
                                                                   (fn [outcome] ((:tick! tracker) (count (:records outcome)) false)))))
                                        workers (into (into outcomes cached-outcomes) fresh-census)]
                                    {:execution-report (execution-coverage current workers policy prepared)
                                     :fresh-census fresh-census})
                                  {:execution-report nil :fresh-census nil})]
                            (let [provenance {"runtime" (runtime/phase-key binding ['purelib.axioms.workflow])
                                              "classpath" (System/getProperty "java.class.path")
                                              "settings" budget
                                              "checked" fresh "reused" hits}]
                              (j/atomic-write! (.resolve cache (str "provenance/" (j/digest provenance) ".json"))
                                               #(j/write! % provenance true) verify!))
                            (if cache?
                              (let [selected-keys (set (map #(subvec % 0 2) wanted))
                                    rows (sort-by cache-line (into current (remove #(contains? selected-keys (subvec % 0 2)) old)))]
                                (j/atomic-write! manifest (fn [out] (doseq [row rows] (.write ^java.io.Writer out (str (cache-line row) "\n")))) verify!))
                              (verify!))
                            (println (str "axiom audit cache: " (count hits) " hits, " (count misses) " checked; audited "
                                          (reduce + (map last project)) " project declarations and " (last (first canonical))
                                          " canonical mathematical declarations; allowed axioms: []."
                                          " Implemented retained logical construction exclusions checked."))
                            (when execution-report
                              (if (and (= "verified" (:status execution-report))
                                       (false? (:diagnostic_only execution-report)))
                                (do
                                  (when cache?
                                    (write-execution-cache! exec-cache-path exec-signature old-exec-cache
                                                            (concat outcomes fresh-census) wanted verify!))
                                  (publish-verified-execution! execution-report cache binding handoff verify!))
                                (incomplete-execution! execution-report cache verify!)))
                            (when tracker ((:finish! tracker)))
                            0)))))
                  (finally (process/stop! registry))))]
          (if handoff
            (audit!)
            (lock/with-shared-lock! (.resolve root ".lake/BUILD.lock") audit!))))
      (finally (process/stop! registry) (delete-tree! directory)))))

(defn check!
  "Build the complete selected scope, bind inputs once, replay and publish exact checked counts."
  [root cwd options environment]
  (check-bound! root cwd options environment nil))

(defn- verify-reusable-prepared-receipt! [handoff]
  (let [^Path output (:output handoff)
        binding (:binding (:session handoff))
        sdk (get (:checked handoff) "LEAN_SYSROOT")]
    (b/require! (and (Files/isRegularFile output b/no-links) (not (Files/isSymbolicLink output)))
                (str "missing verified combined axiom receipt for --no-build: " output))
    (let [receipt (j/read-file output)
          runtime-pins (execution-coverage/observe-runtime-pins! binding sdk)
          expected-phase (runtime/phase-key binding ['purelib.axioms.workflow
                                                     'purelib.artifacts.execution-coverage])
          observed-pins (mapv (fn [{:keys [file sha256]}] {"file" file "sha256" sha256}) (:inputs runtime-pins))
          recorded-pins (mapv #(select-keys % ["file" "sha256"])
                              (get-in receipt ["authoritative_execution_coverage" "runtime_pins" "inputs"]))]
      (b/require! (and (= "verified" (get receipt "status"))
                       (false? (get receipt "diagnostic_only"))
                       (= (claims/revision :axiom-execution) (get receipt "schema"))
                       (= (claims/revision :axioms) (get receipt "logical_revision"))
                       (= (:request-sha handoff) (get receipt "request_sha"))
                       (= expected-phase (get receipt "runtime_phase_key"))
                       (true? (:verified runtime-pins))
                       (= observed-pins recorded-pins))
                  "combined axiom receipt is stale or does not match the current prepared handoff")
      ((:verify-current! handoff))
      0)))

(defn check-prepared!
  "Check Lake's full configured scope against its live build jobs."
  ([root request request-sha environment]
   (check-prepared! root request request-sha environment nil))
  ([root request request-sha environment progress-steps]
   (let [handoff (lake-prepared/read! root request request-sha audit/policy environment)]
     (if (:reuse-only handoff)
       (verify-reusable-prepared-receipt! handoff)
       (let [code (check-bound! root root (cond-> {:configured true} progress-steps (assoc :progress progress-steps))
                                environment handoff)
             ^Path output (:output handoff)]
         (b/require! (and (zero? code) (Files/isRegularFile output b/no-links))
                     "full axiom check returned without a verified execution receipt")
         0)))))
