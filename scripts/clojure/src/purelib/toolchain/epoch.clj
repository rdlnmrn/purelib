(ns purelib.toolchain.epoch
  "Durable private Core epochs with immutable dependency snapshots and reusable JVM workers."
  (:refer-clojure :exclude [run!])
  (:require [clojure.string :as str] [purelib.artifacts.bytes :as b] [purelib.artifacts.names :as names]
            [purelib.compiled-graph :as graph] [purelib.json :as j] [purelib.kernel.inputs :as inputs]
            [purelib.resources :as resources]
            [purelib.toolchain.files :as f] [purelib.toolchain.epoch-job :as job]
            [purelib.toolchain.preparation :as sdk] [purelib.toolchain.core-bootstrap :as core] [purelib.verification.lock :as lock]
            [purelib.verification.checkpoints :as checkpoints] [purelib.verification.pool :as pool])
  (:import [java.lang ProcessHandle]))

(set! *warn-on-reflection* true)

(defn- ledger [rows]
  (reduce (fn [state row] (assoc-in state [(get row "module") (get row "part")] (get row "immutable"))) {} rows))
(defn- module-import-parts-json [module parts]
  (str/join "," (map (fn [part] (f/record-text (assoc (get parts part) "module" module "part" part) true)) job/parts)))
(defn- module-import-arts-json [module parts]
  (str (f/record-text module true) ":" (f/record-text (job/import-artifacts #(get-in parts [% "path"])) true)))
(defn- cache-ledger [m]
  {:parts-json (into {} (map (fn [[module parts]] [module (module-import-parts-json module parts)])) m)
   :arts-json (into {} (map (fn [[module parts]] [module (module-import-arts-json module parts)])) m)})
(defn- reverse-heights [order edges-of]
  (let [rev (reduce (fn [acc module]
                      (reduce (fn [m dep] (update m dep (fnil conj []) module)) acc (edges-of module)))
                    {} order)]
    (reduce (fn [heights module]
              (let [children (get rev module)]
                (assoc heights module (if (seq children) (inc (long (apply max (map #(get heights % 0) children)))) 1))))
            {} (rseq (vec order)))))
(defn- read-checked-receipt [path ^String expected-key-json expected-key-fn]
  (let [^String text (b/read-text path)]
    (if (and expected-key-json
             (.startsWith text "{\"key\":")
             (> (.length text) (+ 7 (.length expected-key-json)))
             (.regionMatches text 7 expected-key-json 0 (.length expected-key-json))
             (= \, (.charAt text (+ 7 (.length expected-key-json)))))
      (graph/parse-json (str "{\"key\":null" (.substring text (+ 7 (.length expected-key-json)))))
      (let [record (graph/parse-json text)]
        (b/require! (= (expected-key-fn) (get record "key")) "completed epoch key changed")
        record))))
(defn- completed! [state binding resolver module receipt record reused?]
  (b/require! (and (= 0 (get record "exit_code")) (= job/pass (get record "status")) (= [] (get record "live_handles"))
                   (= (set job/emitted-parts) (set (keys (get record "parts"))))) "epoch operation did not produce complete checked emission")
  (doseq [reference (concat [receipt (get record "source") (get record "setup")] (vals (get record "parts")))]
    (f/verify! binding reference))
  (let [parts (select-keys (get record "parts") job/parts)
        parts-json (module-import-parts-json module parts)
        arts-json (module-import-arts-json module parts)]
    (core/install! binding resolver module parts)
    (swap! state #(-> % (assoc-in [:ledger module] parts)
                       (assoc-in [:parts-json module] parts-json)
                       (assoc-in [:arts-json module] arts-json)
                       (update :done conj module) (update :jobs dissoc module)
                       (update :peak-group-rss max (get record "whole_owned_PGID_peak_rss_kib" 0))
                       (update :peak-worker-rss max (get record "sampled_whole_worker_peak_rss_kib" 0))
                       (update :results conj {"module" module "receipt" receipt "source" (get record "source")
                                             "setup" (get record "setup") "parts" (get record "parts")}))))
  (if reused? (println "REUSE" module)
    (println "EMITTED" module (get record "exit_code") (get record "seconds") (get record "whole_owned_PGID_peak_rss_kib")))
  (flush))
(defn default-jobs
  "Select a CPU- and memory-bounded default worker count for Core epoch compilation."
  []
  (let [cpus (long (max 1 (resources/cpus)))
        budget (long (or (resources/available-memory) (* 24 resources/gib)))
        per-worker (+ (* 2 resources/gib) pool/worker-overhead)]
    (long (max 1 (min cpus (quot budget per-worker))))))

(defn run!
  "Rebuild selected producers in dependency order, retaining complete historical byte-checked receipts."
  ([request-path output jobs] (run! request-path output jobs {}))
  ([request-path output jobs {:keys [timeout-ms grace-ms environment session] :or {timeout-ms 120000 grace-ms 15000 environment (into {} (System/getenv))}}]
   (let [session (or session (sdk/session environment)) binding (:binding session) request (f/read! binding request-path) out (f/canonical output)
         _ (b/require! (pos-int? jobs) "epoch requires a positive worker count")
         _ (b/require! (and (number? timeout-ms) (< 0 timeout-ms) (<= timeout-ms 120000)
                            (integer? grace-ms) (<= 1 grace-ms 15000)) "invalid epoch compiler watchdog")
         _ (b/require! (true? (get request "root_private_compilation_authorized")) "private Core compilation is not authorized")
         _ (b/require! (some #{".lake"} (map str (iterator-seq (.iterator out)))) "epoch output must be within .lake")
         pins (into [(f/bind! binding request-path) (get request "host") (get request "recovery")
                     (get request "contexts") (get request "full_import_graph")]
                    (get request "inputs" []))
         _ (doseq [reference pins] (f/verify! binding reference))
         recovery (f/read! binding (get-in request ["recovery" "path"]))
         contexts (f/read! binding (get-in request ["contexts" "path"]))
         graph (f/read! binding (get-in request ["full_import_graph" "path"]))
         _ (b/require! (and (vector? (get recovery "rows")) (vector? (get recovery "original_sources"))
                            (vector? (get contexts "rows")) (map? graph) (every? vector? (vals graph))) "invalid epoch graph or inventories")
         context (into {} (map #(vector (get % "module") %)) (concat (get contexts "rows") (get request "extra_contexts" [])))
         sources (merge (into {} (map #(vector (get % "module") (get % "immutable"))) (get recovery "original_sources"))
                        (get request "candidate_sources" {}))
         order (get request "topological_order") selected (when (vector? order) (set order))
         _ (b/require! (and (vector? order) (seq order) (= (count order) (count selected))
                            (every? #(and (contains? graph %) (contains? context %) (contains? sources %)) order)) "empty, duplicate or missing epoch source/context")
         compiler-environment (get request "compiler_environment")
         _ (when (get request "regenerate_all_core")
             (let [owners (get request "installed_core_owners")]
               (b/require! (and (= selected (set (keys graph)) (set (keys context)) (set (keys sources)))
                                (vector? owners) (= (count owners) (count (set owners))) (every? selected owners)
                                (every? (set owners) ["Init" "Lean" "Std"])
                                (= core/compiler-environment compiler-environment))
                           "incomplete combined Core epoch request")))
         _ (doseq [module order] (job/module-path module))
         producer (sdk/reader! session 'purelib.toolchain.epoch)
         dependencies (into {} (map #(vector % (vec (sort names/string-compare (core/closure graph (get graph %)))))) order)
         _ (b/require! (every? #(not (some #{%} (get dependencies %))) order) "Core import cycle")
         _ (sdk/mkdir! out) resolver (sdk/mkdir! (f/child out "resolver"))
         initial-ledger (ledger (concat (get recovery "rows") (get request "extra_parts" [])))
         {:keys [parts-json arts-json]} (cache-ledger initial-ledger)
         state (atom {:ledger initial-ledger :parts-json parts-json :arts-json arts-json
                      :done #{} :results [] :jobs {} :peak-group-rss 0 :peak-worker-rss 0})
         begin (System/nanoTime)]
     (lock/with-lock! (f/child out "WRITER.lock")
       (fn []
         (doseq [[module selected] (:ledger @state)] (core/install! binding resolver module selected))
         (doseq [[module required] dependencies]
           (b/require! (every? #(or (contains? (:ledger @state) %) (contains? selected %)) required)
                       (str "missing compiled dependency in epoch: " module)))
         ;; Historical jobs are validated before allocating even one worker JVM.
         (loop []
           (let [progress
                 (reduce
                   (fn [changed module]
                     (if (or ((:done @state) module)
                             (some #(and (selected %) (not ((:done @state) %))) (get dependencies module))) changed
                       (let [s @state
                             description (job/description out module (get sources module) (get request "host") (get context module)
                                                          (:ledger s) (get dependencies module) compiler-environment
                                                          {:sorted? true :parts-json (:parts-json s) :arts-json (:arts-json s)})]
                         (if-let [record (job/cached! binding description)]
                           (do (completed! state binding resolver module
                                           (f/bind! binding (f/child (:directory description) "COMPILE.json")) record true) true)
                           changed)))) false order)]
             (when progress (recur))))
         (let [remaining (filterv #(not ((:done @state) %)) order) remaining-names (set remaining)
               full-graph? (= selected (set (keys graph)))
               dep-edges (into {} (map (fn [module]
                                         [module (vec (distinct (filter remaining-names
                                                                        (if full-graph? (get graph module) (get dependencies module)))))])
                                       remaining))
               heights (reverse-heights remaining dep-edges)
               budget (long (or (resources/available-memory) (* 24 resources/gib)))
               prior (sdk/read-cache (f/child out "EPOCH.json"))
               ;; Native Core workers have exceeded 1.5 GiB in the retained
               ;; measurements; reserve 2 GiB plus the pool's JVM allowance.
               cost (max (* 2 resources/gib) (* 1024 (get prior "measured_max_whole_worker_rss_kib" 0)))
               _ (when (seq remaining)
                   (b/require! (>= budget (+ cost pool/worker-overhead))
                               "insufficient memory for one measured Core compiler and its worker JVM"))
               supervisor (job/process-identity (.pid (ProcessHandle/current)))
               report (when (seq remaining)
                        (pool/run!
                          (mapv (fn [module] {:name module :cost cost :depends (get dep-edges module)
                                              :expected-seconds (double (get heights module 1))
                                              :timeout-ms timeout-ms :stage-name "compile"}) remaining)
                          (f/child out "workers")
                          {:root (System/getProperty "user.dir") :workers jobs :memory budget :grace-ms grace-ms :environment environment
                           :environment-for (fn [_] (merge environment {"LEAN_PATH" (str resolver) "LEAN_NUM_THREADS" "1"} compiler-environment))
                           :prepare-job
                           (fn [task owner]
                             (let [module (:name task)
                                   s @state
                                   description (job/description out module (get sources module) (get request "host") (get context module)
                                                                (:ledger s) (get dependencies module) compiler-environment
                                                                {:sorted? true :parts-json (:parts-json s) :arts-json (:arts-json s)})
                                   descriptor (job/prepare! description supervisor (job/process-identity (:pid owner)))
                                   command (job/command descriptor (get request "source_in_place" false))]
                               (swap! state assoc-in [:jobs module] descriptor)
                               (assoc task :directory (:directory descriptor) :command command :function "purelib.toolchain.epoch-job/execute!"
                                           :arguments {"state" (:state descriptor) "digest" (:digest descriptor)
                                                       "source_in_place" (get request "source_in_place" false)})))
                           :on-result
                           (fn [result]
                             (when-let [receipt (get result "epoch_receipt")]
                               (let [module (get result "name")
                                     job-desc (get-in @state [:jobs module])
                                     receipt-path (f/verify! binding receipt)]
                                 (if (= 0 (get result "exit_code"))
                                   (let [record (read-checked-receipt receipt-path (:key-json job-desc) #(job/description-key job-desc))]
                                     (completed! state binding resolver module receipt record (get result "reused")))
                                   (do (println "EMITTED" module (get result "exit_code") (get result "seconds")) (flush))))))}))]
           (b/require! (or (nil? report) (= "passed" (get report "status"))) (str "epoch workers failed: " (get report "error") "; " (f/child out "workers/summary.json")))
           (b/require! (= selected (:done @state)) "incomplete epoch inventory")
           (inputs/verify-signatures! binding)
           (let [{:keys [results ledger peak-group-rss peak-worker-rss]} @state
                 rows (vec (for [[module selected] (sort-by key names/string-compare ledger) [part reference] selected]
                             {"module" module "part" part "immutable" reference}))
                 receipt {"status" "PASS_COMPLETE_COHERENT_PRIVATE_CORE_EMISSIONS_PENDING_FINAL_ROOT_ACCEPTANCE"
                          "request" (f/bind! binding request-path) "rows" rows "compiled_rows" results
                          "seconds" (/ (- (System/nanoTime) begin) 1e9) "live_handles" []
                          "measured_aggregate_owned_worker_rss_kib" (quot (get report "sampled_peak_combined_rss_bytes" 0) 1024)
                          "measured_max_whole_worker_rss_kib" peak-group-rss
                          "sampled_max_worker_jvm_and_descendants_rss_kib" peak-worker-rss
                          "aggregate_rss_includes_worker_jvms" true
                          "worker_jvm_starts" (get report "worker_jvm_starts" 0) "producer" producer}]
             (j/atomic-write! (f/child out "EPOCH.json")
                              #(do (checkpoints/write-json! % receipt) (.write ^java.io.Writer % "\n"))
                              #(inputs/verify-signatures! binding))
             (println "EPOCH_PASS" (count results) (f/record-text (f/bind! (inputs/bindings) (f/child out "EPOCH.json")))) (flush) receipt)))))))

(def usage "Usage: epoch_worker --request REQUEST --out OUTPUT_WITHIN_LAKE [--jobs N]")
(defn main! [arguments]
  (if (some #{"--help" "-h"} arguments) (do (println usage) 0)
    (let [parsed (try
                   (let [pairs (mapcat #(if (str/starts-with? % "--") (str/split % #"=" 2) [%]) arguments)
                         _ (b/require! (even? (count pairs)) usage) options (apply hash-map pairs)]
                     (b/require! (and (get options "--request") (get options "--out")
                                      (every? #{"--request" "--out" "--jobs"} (keys options))) usage)
                     (assoc options :jobs (if-let [text (get options "--jobs")]
                                            (Long/parseLong text)
                                            (default-jobs))))
                   (catch Exception error error))]
      (if (instance? Throwable parsed) (do (binding [*out* *err*] (println (.getMessage ^Throwable parsed))) 2)
        (try (run! (get parsed "--request") (get parsed "--out") (:jobs parsed)) 0
          (catch Throwable error (binding [*out* *err*] (println (str "Core epoch error: " (.getMessage error)))) 1))))))
(defn -main [& arguments] (System/exit (main! arguments)))
