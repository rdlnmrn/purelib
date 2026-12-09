(ns purelib.artifacts.audit
  "Authoritative compiled axiom auditing, logical construction exclusions and IR execution coverage."
  (:require [clojure.data.json :as json] [clojure.java.io :as io] [clojure.string :as str]
            [purelib.artifacts.bytes :as b] [purelib.artifacts.names :as names]
            [purelib.artifacts.typed] [purelib.artifacts.imports :as imports]
            [purelib.artifacts.observations :as obs] [purelib.artifacts.graph :as queries]
            [purelib.artifacts.constructions :as constructions]
            [purelib.artifacts.execution-coverage :as execution-coverage]
            [purelib.artifacts.natural-measure :as natural-measure]
            [purelib.artifacts.recursive-children :as recursive-children]
            [purelib.compiled-graph :as graph])
  (:import [java.util ArrayList HashMap HashSet LinkedHashMap]))

(set! *warn-on-reflection* true)

(def policy (json/read-str (slurp (io/resource "purelib/artifacts/policy.json"))))

(defn module-list? [values empty?]
  (and (vector? values) (or empty? (seq values)) (= (count values) (count (set values)))
       (every? #(and (string? %)
                     (let [parts (names/parse %)]
                       (and (seq parts) (every? (fn [[tag _]] (= tag 1)) parts)))) values)))

(defn select-requests [env metadata request policy]
  (let [assigned (get request "assigned") project (set assigned) canonical (set (get policy "canonical"))
        include-canonical? (get request "canonical")
        modules (into assigned (when include-canonical? (remove project (get policy "canonical"))))]
    (reduce (fn [out module]
              (let [values (obs/inventory env module) own? (contains? project module)
                    canonical? (and include-canonical? (contains? canonical module))
                    selected (obs/mathematical-roots env metadata module values)
                    project-count (if own? (count selected) 0)
                    ir-only (when (get request "report_ir_only")
                              (remove #(.containsKey ^LinkedHashMap (:by-name env) %) values))]
                (-> out (update :requests into (map (fn [name] {:module module :name name :canonical canonical?})) selected)
                    (update :project-count + project-count)
                    (update :canonical-count + (if canonical? (count selected) 0))
                    (update :lines into (when own? [(str "project\t" module "\t" project-count)]))
                    (update :ir into (map (fn [name] {:scanned_module module :name (names/render name)
                                                    :kernel_ConstantInfo false}) ir-only)))))
            {:requests [] :project-count 0 :canonical-count 0 :lines [] :ir []} modules)))

(defn shortest-axiom-path
  "Find the lexicographically first shortest retained dependency path from `root` to `axiom`."
  [service root axiom]
  (let [^HashMap projections (:projections service)
        ^HashMap answers (:answers service)
        parents (HashMap.)]
    (.put parents root nil)
    (loop [queue (conj clojure.lang.PersistentQueue/EMPTY root)]
      (when (seq queue)
        (let [current (peek queue)
              queue (pop queue)]
          (if (= current axiom)
            (loop [node current path ()]
              (if node
                (recur (.get parents node) (conj path node))
                (vec path)))
            (let [deps (->> (.get projections current)
                            distinct
                            (remove #(.containsKey parents %))
                            (filter (fn [dep]
                                      (or (= dep axiom)
                                          (some #{axiom} (.get answers dep)))))
                            (sort names/compare))]
              (doseq [dep deps]
                (.put parents dep current))
              (recur (into queue deps)))))))))

(defn- format-axiom-failure [service [r axioms]]
  (let [root (:name r)
        header (str "\n  " (:module r) ": " (names/render root) ": ["
                    (str/join ", " (map names/render axioms)) "]")
        paths (keep (fn [axiom]
                      (when-some [path (shortest-axiom-path service root axiom)]
                        (str "\n    path: " (str/join " -> " (map names/render path)))))
                    axioms)]
    (apply str header paths)))

(defn dirty-records
  "Follow the already observed dependencies of dirty roots and retain external edges."
  [env service project roots]
  (let [pending (ArrayList. ^java.util.Collection roots) visited (HashSet.) ^HashMap projections (:projections service)]
    (loop [index 0 rows []]
      (if (= index (.size pending)) rows
        (let [name (.get pending index) ref (.get ^LinkedHashMap (:by-name env) name)]
          (if (or (not (.add visited name)) (nil? ref)) (recur (inc index) rows)
            (let [deps (vec (sort names/compare (distinct (.get projections name))))
                  answers (queries/closures service deps)
                  dirty (mapv first (filter #(seq (second %)) (map vector deps answers)))]
              (doseq [dep dirty :when (contains? project (.get ^HashMap (:owners env) dep))] (.add pending dep))
              (recur (inc index) (conj rows {:kind "dirty" :name (names/render name)
                                           :owner (.get ^HashMap (:owners env) name)
                                           :dependencies (mapv names/render dirty)
                                           :external (mapv names/render (remove #(contains? project (.get ^HashMap (:owners env) %)) dirty))})))))))))

(defn- open-scope [request policy context]
  (let [project (get request "project") assigned (get request "assigned")
        selected-imports (get request "imports") search (get request "search")]
    (b/require! (and (every? #{"project" "assigned" "imports" "canonical" "report_ir_only" "search" "result"} (keys request))
                     (module-list? project false) (module-list? assigned (get request "canonical"))
                     (or (nil? selected-imports) (module-list? selected-imports false))
                     (module-list? (get policy "canonical") false) (module-list? (get policy "support") false)
                     (every? (set project) assigned) (vector? search) (seq search) (every? string? search)
                     (every? #(boolean? (get request %)) ["canonical" "report_ir_only"])
                     (string? (get request "result"))) "invalid audit request or policy")
    (binding [*out* *err*] (println "axiom audit: direct Clojure import and root selection"))
    (let [context (or context (imports/context search))
          _ (b/require! (= (mapv #(str (b/path %)) search) (mapv str (:search context))) "audit context has a different search path")
          env (imports/environment context (into (or selected-imports assigned) (get policy "support")) true)]
      (doseq [module (concat (get policy "canonical") assigned)]
        (b/require! (contains? (:state env) module) (str "audit did not import required owner: " module)))
      (let [metadata (obs/root-metadata env) selected (select-requests env metadata request policy)
            _ (b/require! (or (not (get request "canonical")) (pos? (:canonical-count selected)))
                          "canonical audit has no mathematical roots")]
        {:env env :metadata metadata :context context :selected selected}))))

(defn logical-roots-sha256
  "Hash the exact selected assignments independently of observation and report order."
  [roots]
  (obs/logical-roots-sha256 roots))

(defn- selection-scopes [selected request policy observe-root]
  (let [by-module (update-vals (group-by :module (:requests selected))
                               #(mapv observe-root (sort-by :name names/compare %)))]
    (cond-> (mapv (fn [module]
                    {:surface "project" :module module :scanned_modules [module]
                     :roots (get by-module module [])})
                  (get request "assigned"))
      (get request "canonical")
      (conj (let [modules (vec (sort (get policy "canonical")))]
              {:surface "canonical" :module "@canonical" :scanned_modules modules
               :roots (into [] (mapcat by-module) modules)})))))

(defn- selected-root [env {:keys [name module]}]
  (let [owner (.get ^HashMap (:owners env) name)]
    (b/require! (and (string? owner) (not-empty owner)) "selected mathematical root has no defining owner")
    {:scanned_module module :owner owner :name (names/render name) :name_parts (names/parts name)}))

(defn- logical-root-bindings [env selected request policy]
  (into {}
        (map (fn [{:keys [surface module roots]}]
               [[surface module] [(logical-roots-sha256 roots) (count roots)]]))
        (selection-scopes selected request policy (partial selected-root env))))

(defn- run-execution-coverage [env metadata selected request policy]
  (let [coverage (execution-coverage/check-scope! env metadata (:requests selected)
                   (get request "assigned")
                   (when (get request "canonical") (get policy "canonical"))
                   (set (get request "project")))]
    (imports/verify! (:context env))
    {:execution-coverage coverage}))

(defn execution-coverage-only
  "Run authoritative physical IR execution coverage for cached logical scopes."
  ([request policy context] (execution-coverage-only request policy context nil))
  ([request policy context _options]
   (let [{:keys [env metadata selected]} (open-scope request policy context)]
     (run-execution-coverage env metadata selected request policy))))

(defn check
  "Check axiom closure, retained logical construction exclusions, and optional IR execution coverage."
  ([request policy] (check request policy nil))
  ([request policy context] (check request policy context nil))
  ([request policy context {:keys [source-check! check-execution-coverage bind-logical-roots write-diagnostics]
                            :or {write-diagnostics true}}]
   (let [project (get request "project") assigned (get request "assigned")
         {:keys [env metadata context selected]} (open-scope request policy context)
         _ (obs/release-import-arena! env)
           service (queries/service env nil)
           requests (:requests selected)
           _ (binding [*out* *err*] (println "axiom audit: Clojure closures for" (count requests) "roots"))
           answers (queries/closures service (mapv :name requests))
           failures (filterv #(seq (second %)) (map vector requests answers))
           construction-findings (constructions/findings env requests
                                        [constructions/quotient-violations
                                         (recursive-children/reader env)
                                         (constructions/accessibility-obligations env)
                                         (constructions/large-eliminating-recursive-prop-obligations env)
                                         (constructions/infinity-namespace-exclusions env)
                                         (natural-measure/reader env)]
                                        (fn [ref]
                                          (let [dependencies (.get ^HashMap (:projections service) (:key ref))]
                                            (b/require! (some? dependencies) "missing retained audit graph dependencies")
                                            dependencies)))
           construction-failures (remove #(= "conditional_construction" (:kind %)) construction-findings)
           failed? (or (seq failures) (seq construction-failures))
           _ (imports/verify! context)
           result (get request "result")
           _ (when (or write-diagnostics failed?)
               (let [roots (mapv (fn [[r axioms]] {:kind "root" :owner (.get ^HashMap (:owners env) (:name r))
                                                   :scanned_module (:module r) :name (names/render (:name r))
                                                   :canonical (:canonical r) :axioms (mapv names/render axioms)})
                                 (map vector requests answers))
                     dirty (dirty-records env service (set project) (mapv #(get-in % [0 :name]) failures))]
                 (graph/write-lines! (str result ".closures.jsonl") (map json/write-str (into roots dirty)))
                 (graph/write-lines! (str result ".constructions.jsonl") (map json/write-str construction-findings))))
           _ (when (get request "report_ir_only")
               (graph/write-lines! (str result ".ir-only.jsonl") (map json/write-str (:ir selected))))]
       (if failed?
         {:ok false :message
          (str/join "\n"
                    (cond-> []
                      (seq failures)
                      (conj (str "unexpected project axiom closures: " (count failures) " declarations"
                                 (str/join (map #(format-axiom-failure service %)
                                                (take 30 (sort (fn [[a _] [c _]] (names/compare (:name a) (:name c))) failures))))
                                 "\ncomplete roots and dirty dependency edges: " result ".closures.jsonl"))
                      (seq construction-failures)
                      (conj (str "retained logical construction failures: " (count construction-failures)
                                 (str/join (map (fn [{:keys [scanned_module dependency_path reason]}]
                                                  (str "\n  " scanned_module ": " (str/join " -> " dependency_path) ": " reason))
                                                (take 30 construction-failures)))
                                 "\ncomplete construction findings: " result ".constructions.jsonl"))))}
         (do
           (when source-check!
             (source-check! {:env env :metadata metadata :requests requests
                             :modules (into assigned (when (get request "canonical") (get policy "canonical")))})
             (imports/verify! context))
           (graph/write-lines! result (cond-> (:lines selected) (get request "canonical")
                                        (conj (str "canonical\t@canonical\t" (:canonical-count selected)))))
           (cond-> {:ok true :message (str "audited " (:project-count selected) " project declarations from " (count assigned)
                                           " assigned modules and " (:canonical-count selected)
                                           " canonical mathematical declarations; allowed axioms: []."
                                           " Implemented retained logical construction exclusions checked.")}
             bind-logical-roots (assoc :logical-root-bindings (logical-root-bindings env selected request policy))
             check-execution-coverage (merge (run-execution-coverage env metadata selected request policy))))))))

(defn -main [& arguments]
  (try
    (b/require! (= 2 (count arguments)) "expected audit request and response paths")
    (graph/write-result (second arguments) (check (json/read-str (slurp (first arguments))) policy))
    (catch Throwable error
      (binding [*out* *err*] (println (.getMessage error))) (System/exit 1))))
