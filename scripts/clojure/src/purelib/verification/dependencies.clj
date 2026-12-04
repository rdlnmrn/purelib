(ns purelib.verification.dependencies
  "Literal Clojure namespace and resource closures shared across test input bindings."
  (:require [clojure.string :as str] [purelib.artifacts.bytes :as b]
            [purelib.verification.test-runner :as runner]
            [purelib.runtime :as runtime] [purelib.json :as j] [purelib.toml :as toml])
  (:import [java.io PushbackReader StringReader]))

(set! *warn-on-reflection* true)

(defn- unquote-form [form]
  (if (and (seq? form) (= 'quote (first form)) (= 2 (count form))) (second form) form))
(defn- clojure-references [text]
  (try
    (with-open [reader (PushbackReader. (StringReader. text))]
      (binding [*read-eval* false *data-readers* {}]
        (loop [imports #{} literals #{} build-readers #{'purelib.toml/build-configuration}]
          (let [form (read {:eof ::end :read-cond :allow :features #{:clj}} reader)]
            (if (= ::end form) {:imports imports :literals literals}
              (let [nodes (tree-seq coll? seq form)
                    build-readers (if (and (seq? form) (= 'ns (first form)))
                                    (into build-readers
                                      (for [clause (rest form) :when (and (seq? clause) (#{:require :use} (first clause)))
                                            spec (rest clause) :when (and (vector? spec) (= 'purelib.toml (first spec)))
                                            :let [alias (:as (apply hash-map (rest spec)))] :when alias]
                                        (symbol (str alias) "build-configuration"))) build-readers)
                    build-read? #(and (seq? %) (build-readers (first %)))
                    data-nodes (tree-seq #(and (coll? %) (not (build-read? %))) seq form)
                    data-literals (concat (filter string? data-nodes)
                                          (mapcat #(remove #{"lakefile.toml"} (filter string? (tree-seq coll? seq %)))
                                                  (filter build-read? nodes)))
                    calls (filter seq? nodes)]
                (b/require! (not-any? #(and (symbol? (first %))
                                            (or (#{"eval" "load" "load-reader" "load-string"} (name (first %)))
                                                (and (= "load-file" (name (first %))) (not (string? (second %)))))) calls)
                            "dynamic Clojure loading")
                (recur
                  (into imports
                    (concat
                      (when (and (seq? form) (= 'ns (first form))) (runtime/required text))
                      (for [node nodes :when (and (symbol? node) (namespace node))] (symbol (namespace node)))
                      (mapcat (fn [call]
                                (when (and (symbol? (first call)) (#{"require" "use" "requiring-resolve"} (name (first call))))
                                  (if (= "requiring-resolve" (name (first call)))
                                    (let [target (unquote-form (second call))]
                                      (b/require! (and (symbol? target) (namespace target)) "dynamic namespace resolution")
                                      [(symbol (namespace target))])
                                    (mapcat #(runtime/libraries nil (unquote-form %)) (remove keyword? (rest call)))))) calls)))
                  (into literals data-literals) build-readers)))))))
    ;; Unknown syntax or loading retains the complete source binding.
    (catch Exception _ {:dynamic true})))

(defn- namespace-path [snapshot namespace]
  (let [stem (str "scripts/clojure/src/" (-> (str namespace) (str/replace "." "/") (str/replace "-" "_")))]
    (some #(when (contains? snapshot %) %) [(str stem ".clj") (str stem ".cljc")])))

(defn- clojure-resources [context snapshot]
  (let [cached (:clojure-resources @(:state context))]
    (if (identical? snapshot (:snapshot cached))
      (:value cached)
      (let [value (into {} (filter (fn [[k _]] (and (str/starts-with? k "scripts/clojure/")
                                                    (not (re-find #"\.cljc?$" k))))) snapshot)]
        (swap! (:state context) assoc :clojure-resources {:snapshot snapshot :value value})
        value))))

(defn clojure-sources!
  "Bind static namespace closures and resources; unknown loading retains the full source snapshot."
  ([context snapshot selected]
   (clojure-sources! context snapshot selected (filterv #(re-find #"\.cljc?$" %) (keys selected))))
  ([context snapshot selected seeds]
  (let [resources (clojure-resources context snapshot)
        namespace-path (partial namespace-path snapshot)
        conservative #(merge % snapshot)
        seeds (vec seeds)]
    (if (empty? seeds) (conservative selected)
      (loop [pending seeds seen #{} rows (into selected resources)]
        (if (empty? pending) rows
          (let [path (peek pending) pending (pop pending)]
            (if (contains? seen path) (recur pending seen rows)
              (let [key [path (get snapshot path)]
                    refs (or (get-in @(:state context) [:clojure-references key])
                             (let [text (b/read-text (.resolve ^java.nio.file.Path (:root context) ^String path))
                                   value (if (= path "scripts/clojure/src/purelib/verification/test_runner.clj")
                                           {:imports (runtime/required text)} (clojure-references text))]
                               (swap! (:state context) assoc-in [:clojure-references key] value) value))
                    imports (:imports refs) paths (concat (keep namespace-path imports)
                                                         (filter #(and (re-find #"\.cljc?$" %) (contains? snapshot %)) (:literals refs)))
                    rows (into rows (select-keys snapshot (:literals refs)))]
                (if (or (:dynamic refs)
                        (some #(and (str/starts-with? (str %) "purelib.") (nil? (namespace-path %))) imports))
                  (conservative rows)
                  (recur (into pending paths) (conj seen path) (assoc rows path (get snapshot path)))))))))))))

(defn state [context]
  {:context context :state (atom {:snapshot nil :inventory nil :common nil :selected {}})})

(defn- common-sources [^java.nio.file.Path root snapshot]
  (into {} (for [[path value] snapshot
                 :when (or (str/ends-with? path ".lean") (str/starts-with? path "test/fixtures/")
                           (#{"lean-toolchain" "lake-manifest.json" "lakefile.toml" "scripts/run-clojure.sh"} path))]
             [path (if (and (= path "lakefile.toml") (not= value "missing"))
                     (str "build-config:" (j/digest (toml/build-configuration (b/read-text (.resolve root ^String path))))) value)])))

(defn sources!
  "Resolve a discovered test's literal owners; retain every input when loading is unknown.

  The runner dispatches only to the selected discovered file. Its own static
  namespace closure is bound alongside that file, without making every test
  depend on every other test through the dispatcher's load-file operation."
  [{:keys [context state]} snapshot name]
  (when-not (identical? snapshot (:snapshot @state))
    (swap! state assoc :snapshot snapshot :inventory (runner/discover (:root context))
           :common (common-sources (:root context) snapshot)))
  (let [{:keys [inventory common selected]} @state
        prior (get selected name)]
  (if (identical? snapshot (:snapshot prior)) (:value prior)
    (let [file (get-in inventory [name :file])
          value (if-not (and file (contains? snapshot file)) snapshot
                  (clojure-sources! context snapshot common
                    [file "scripts/clojure/src/purelib/verification/test_runner.clj"]))
          value (if (= value (:value prior)) (:value prior) value)]
      (swap! state assoc-in [:selected name] {:snapshot snapshot :value value}) value))))
