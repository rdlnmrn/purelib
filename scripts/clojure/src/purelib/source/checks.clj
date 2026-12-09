(ns purelib.source.checks
  "Whole source-check commands over one selected, byte-bound source scan."
  (:refer-clojure :exclude [run!])
  (:require [clojure.string :as str] [purelib.cli :as cli] [purelib.json :as j]
            [purelib.kernel.inputs :as inputs] [purelib.source.catalog :as catalog]
            [purelib.source.policy :as policy] [purelib.source.authored-names :as authored]
            [purelib.source.namespace-prefixes :as prefixes] [purelib.source.surfaces :as surfaces]
            [purelib.source.structure-limits :as limits]
            [purelib.source.facts :as facts] [purelib.source.scan :as scan]
            [purelib.artifacts.names :as names]))

(set! *warn-on-reflection* true)

(def descriptions
  {"policy" "Lexical source diagnostics: [--engineering-only] [FILE ...]. Defaults to active sources and configured scripts. The checked Lake build enforces compiled source policy."
   "authored-names" "Authored Lean names: [--survey] [--json] [FILE ...]. Defaults to rg-visible sources."
   "namespace-prefixes" (str "Namespace repetition: [--check] [--json] [--limit N] [FILE ...]. Defaults to Git-visible sources.\n"
                             "Thresholds: --min-uses 6 --min-components 3 --min-prefix-chars 24 --min-lines 3.")
   "surfaces" "Current Lake ownership, publication boundaries and facade/executable coverage. No arguments."
   "modules" "Authoritative project inventory: [--configured-scripts] [--kind active|inactive|all] [--format module|path]."})
(defn options [command arguments]
  (let [spec (case command
               "policy" {:flags {"--engineering-only" :engineering}}
               "surfaces" {}
               "modules" {:flags {"--configured-scripts" :scripts} :values {"--kind" :kind "--format" :format}}
               "authored-names" {:flags {"--survey" :survey "--json" :json}}
               "namespace-prefixes" {:flags {"--check" :check "--json" :json}
                                     :values {"--limit" :limit "--min-uses" :min_uses "--min-components" :min_components
                                              "--min-prefix-chars" :min_prefix_chars "--min-lines" :min_lines}}
               (throw (ex-info "select a valid source check" {:usage true})))
        opts (cli/arguments arguments (assoc spec :positionals :files :defaults {}))]
    (when (#{"surfaces" "modules"} command) (cli/usage! (empty? (:files opts)) "inventory check takes no files"))
    opts))
(defn integer-option [value option]
  (let [n (try (Long/parseLong value) (catch NumberFormatException _ nil))]
    (cli/usage! (some? n) (str option " must be an integer")) n))
(defn authored-report [session paths]
  (let [rows (catalog/reduce-sources session paths
               #(conj %1 (authored/inspect-source (catalog/label (:root session) %2) %3)) [])]
    {:schema 1 :sources rows
     :summary {:files (count rows) :declarations (reduce + (map :declarations rows))
               :owner_sites (reduce + (map #(count (:owners %)) rows)) :reference_sites (reduce + (map #(count (:references %)) rows))}}))
(defn print-authored [report]
  (let [{:keys [summary sources]} report sites (+ (:owner_sites summary) (:reference_sites summary))]
    (println (str "Authored Lean names: " (str/join ", " (map #(str (name %) "=" (get summary %)) [:files :declarations :owner_sites :reference_sites]))))
    (doseq [[row entry] (take 20 (for [row sources entry (into (:owners row) (:references row))] [row entry]))]
      (println (str (:path row) ":" (:line entry) ": " (:name entry))))
    (when (> sites 20) (println (str "... " (- sites 20) " further sites; use --json for the complete survey")))))
(defn- prefix-summary [rows count-paths thresholds]
  (let [rows (vec (sort (fn [a b] (let [score (compare (:repeated_chars b) (:repeated_chars a))]
                                   (if (zero? score) (names/string-compare (:path a) (:path b)) score))) rows))]
    {:schema 1 :thresholds thresholds :scanned_files count-paths :flagged_files (count rows) :files rows}))
(defn- policy-lines [label diagnostics]
  (mapv (fn [[line message]] (str label ":" line ": " message)) diagnostics))
(defn- inspect-surfaces [session]
  (let [paths (catalog/scope! session :active []) root (:root session)
        active (set (map #(catalog/module-name (catalog/label root %)) paths))
        {:keys [graph public-graph size-violations ratchets]}
        (catalog/reduce-sources session paths
          (fn [acc path analysis]
            (let [label (catalog/label root path)
                  name (catalog/module-name label)
                  imports (facts/imports analysis)
                  parsed (limits/analyze-file analysis)
                  findings (mapv (fn [{:keys [line message]}] (str label ":" line ": " message))
                                 (limits/violations-from-analysis label parsed))]
              (-> acc
                  (update :graph assoc name (surfaces/dependencies active imports))
                  (update :public-graph assoc name (surfaces/public-dependencies active imports))
                  (update :size-violations into findings)
                  (update :ratchets limits/observe-analysis label parsed))))
          {:graph {} :public-graph {} :size-violations [] :ratchets limits/empty-observations})]
    (surfaces/check @(:config session) graph public-graph root)
    (limits/check-all! size-violations)
    (limits/check-ratchets! ratchets)
    graph))

(defn scan!
  "Compute policy, import coverage and namespace findings in one streaming source pass."
  [session]
  (let [root (:root session) active-paths (catalog/scope! session :active []) active-paths-set (set active-paths)
        paths (vec (sort (into active-paths-set (catalog/scope! session :git []))))
        active (set (map #(catalog/module-name (catalog/label root %)) active-paths))
        result (catalog/reduce-sources session paths
                 (fn [result path analysis]
                   (let [label (catalog/label root path)
                         active? (active-paths-set path)
                         {:keys [imports candidates namespace]} (when active? (scan/analyze label analysis))
                         prefix (or namespace (prefixes/inspect-source label analysis prefixes/defaults))]
                     (cond-> result
                       (seq (:prefixes prefix)) (update :prefixes conj prefix)
                       active? (update :policy into (policy-lines label (policy/diagnostics candidates)))
                       active? (update :engineering into (policy-lines label (policy/engineering-diagnostics candidates)))
                       (seq candidates) (update :candidate_sources conj [(str path) candidates])
                       active? (update :graph assoc (catalog/module-name label) (surfaces/dependencies active imports))
                       active? (update :public-graph assoc (catalog/module-name label) (surfaces/public-dependencies active imports)))))
                 {:policy [] :engineering [] :candidate_sources [] :prefixes [] :graph {} :public-graph {}})
        surface-error (try (surfaces/check @(:config session) (:graph result) (:public-graph result) root) nil (catch Exception error (.getMessage error)))]
    (catalog/verify! session)
    {:paths (mapv str paths) :active_files (count active-paths) :policy (:policy result)
     :engineering (:engineering result) :candidate_sources (:candidate_sources result)
     :surface_modules (count (:graph result)) :surface_error surface-error :prefixes (:prefixes result)}))

(defn candidate-sources!
  "Scan the scoped files once for policy candidates."
  [session paths]
  (catalog/reduce-sources session paths
    (fn [result path analysis]
      (let [candidates (policy/candidates analysis)]
        (cond-> result (seq candidates) (assoc (str path) candidates))))
    {}))
(defn prefix-report [session paths thresholds]
  (let [rows (catalog/reduce-sources session paths
               (fn [rows path analysis]
                 (let [row (prefixes/inspect-source (catalog/label (:root session) path) analysis thresholds)]
                   (if (seq (:prefixes row)) (conj rows row) rows))) [])]
    (prefix-summary rows (count paths) thresholds)))
(defn print-prefixes [report limit]
  (let [thresholds (:thresholds report)]
    (println (str "Namespace repetition: " (:flagged_files report) " of " (:scanned_files report) " files flagged (uses >= " (:min_uses thresholds)
                  ", components >= " (:min_components thresholds) ", prefix chars >= " (:min_prefix_chars thresholds) ", lines >= " (:min_lines thresholds) ")."))
    (doseq [row (if (zero? limit) (:files report) (take limit (:files report)))]
      (println (str "\n" (:path row) " (" (:repeated_chars row) " repeated prefix characters)"))
      (doseq [prefix (:prefixes row)]
        (println (str "  :" (:line (first (:examples prefix))) "  " (:uses prefix) " uses on " (count (:lines prefix)) " lines: " (:prefix prefix)))
        (println (str "    e.g. " (:name (first (:examples prefix)))))))
    (when (and (pos? limit) (> (:flagged_files report) limit))
      (println (str "\n" (- (:flagged_files report) limit) " further files; use --limit 0 or --json for all.")))
    (println "\nReview candidates only: check namespace ownership, collisions and retained syntax before editing.")))
(defn run! [root command args]
  (if (some #{"--help" "-h"} args)
    (do (cli/usage! (contains? descriptions command) "select a valid source check") (println (get descriptions command)) 0)
    (let [opts (options command args) session (catalog/session root)
          kind (case command "authored-names" :rg "namespace-prefixes" :git :active)
          explicit (mapv cli/invocation-path (:files opts))]
      (case command
        "modules" (let [kind (get opts :kind "active") format (get opts :format "module")
                        _ (cli/usage! (#{"active" "inactive" "all"} kind) "kind must be active, inactive or all")
                        _ (cli/usage! (#{"module" "path"} format) "format must be module or path")
                        paths (catalog/select! session [:modules (boolean (:scripts opts))]
                                #(catalog/discover-active root (if (:scripts opts) @(:config session) {}) (:scripts opts)))]
                    (catalog/verify! session)
                    (doseq [path (when-not (= kind "inactive") paths)]
                      (let [path (catalog/label root path)] (println (if (= format "module") (catalog/module-name path) path)))) 0)
        "surfaces" (let [count-modules (count (inspect-surfaces session))]
                     (catalog/verify! session)
                     (println (str "Current Purelib surfaces cover " count-modules " active modules and all declared targets")) 0)
        "policy" (let [paths (catalog/scope! session kind explicit) engineering? (:engineering opts)
                       scope (str (count paths) " current " (if (= 1 (count paths)) "source" "sources"))
                       diagnostics (if engineering? policy/engineering-diagnostics policy/diagnostics)
                       failures (catalog/reduce-sources session paths
                                  (fn [failures path analysis]
                                    (into failures (policy-lines (if (seq explicit) path (catalog/label root path))
                                                                  (diagnostics (policy/candidates analysis))))) [])]
                   (catalog/verify! session)
                   (if (seq failures) (do (binding [*out* *err*] (doseq [failure failures] (println failure))) 1)
                     (do (println (if engineering?
                                    (str "Source engineering checks passed for " scope ". Mathematical policy is deferred to the compiled audit.")
                                    (str "No lexical policy candidates in " scope))) 0)))
        "authored-names" (let [paths (catalog/scope! session kind explicit) report (authored-report session paths)
                               summary (:summary report)]
                           (catalog/verify! session)
                           (if (:json opts) (println (j/encoded report)) (print-authored report))
                           (if (or (:survey opts) (zero? (+ (:owner_sites summary) (:reference_sites summary)))) 0 1))
        "namespace-prefixes" (let [thresholds (prefixes/thresholds (into {} (for [key (keys prefixes/defaults) :when (contains? opts key)]
                                                                              [key (integer-option (get opts key) (name key))])))
                                   limit (integer-option (get opts :limit "20") "limit")
                                   _ (cli/usage! (not (neg? limit)) "limit must be nonnegative")
                                   paths (catalog/scope! session kind explicit) report (prefix-report session paths thresholds)]
                               (catalog/verify! session)
                               (if (:json opts) (print (j/encoded report true)) (print-prefixes report limit))
                               (if (and (:check opts) (pos? (:flagged_files report))) 1 0))))))
(defn main! [root command args]
  (try (let [code (run! root command args)] (flush) code)
       (catch Exception error
         (binding [*out* *err*] (println (str (case command "policy" "source policy failed" "surfaces" "Purelib surface check failed" "modules" "project module discovery failed"
                                                  "authored-names" "authored-name check failed" "namespace-prefix analysis failed") ": " (.getMessage error))))
         (if (and (= command "modules") (:usage (ex-data error))) 2 (if (#{"policy" "surfaces" "modules"} command) 1 2)))))
(defn -main [command & args] (System/exit (main! (inputs/repository) command args)))
