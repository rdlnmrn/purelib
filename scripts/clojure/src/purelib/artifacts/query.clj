(ns purelib.artifacts.query
  "Dependency owners, persisted namespace observations and complete diagnostic traces."
  (:require [clojure.data.json :as json] [clojure.string :as str]
            [purelib.artifacts.bytes :as b] [purelib.artifacts.names :as names]
            [purelib.artifacts.typed :as t] [purelib.artifacts.imports :as imports]
            [purelib.artifacts.observations :as obs] [purelib.artifacts.graph :as graph]
            [purelib.artifacts.contracts :as contracts] [purelib.artifacts.render :as render]
            [purelib.compiled-graph :as output])
  (:import [java.util HashMap HashSet LinkedHashMap]))

(set! *warn-on-reflection* true)

(defn local-reference
  "Decode one declaration in a temporary arena while sharing original name identities."
  [env ref]
  (let [decoder (t/decoder (.-parts ^purelib.artifacts.typed.Decoder (:decoder ref))
                           (t/store (.-names ^purelib.artifacts.typed.Store (:store (:context env)))))]
    (assoc ref :decoder decoder :name (t/decode decoder "Name" (first (:base ref))))))

(def namespace-tag "_private.Lean.Namespace.0.Lean.namespacesExt")
(defn query-name [pool text]
  (names/query pool (try (names/parse text) (catch clojure.lang.ExceptionInfo _ []))))
(defn namespaces [env]
  (into #{} (mapcat (fn [owner]
                     (when-some [^purelib.artifacts.imports.Module module (:module (get (:state env) owner))]
                       (let [^purelib.artifacts.typed.Decoder decoder (.-decoder module)]
                         (map #(t/observe-name (.-store decoder) (t/decode decoder "Name" %))
                              (obs/extension-entries module namespace-tag nil))))) (:order env))))

(defn dependencies [env module-text queries]
  (let [module-name (names/render-parts (names/parse module-text))
        ^purelib.artifacts.imports.Module module (imports/load! (:context env) module-name false)
        ^purelib.artifacts.typed.Store store (:store (:context env)) public (HashMap.)
        _ (doseq [[key ref _] (imports/entries module false)] (.putIfAbsent public key ref))
        rows (mapv (fn [[key _ id]]
                     {:key key :name (render/name-string store id) :private (boolean (contracts/private-name? store id))
                      :internal (boolean (some (fn [[tag atom]] (and (= 1 tag) (.startsWith ^String atom "_"))) (names/parts key)))})
                   (imports/typed-entries module true))
        registered (when (seq queries) (namespaces env))
        _ (obs/release-import-arena! env)]
    {:module module-text :module_system (.-modern module)
     :namespace_queries (mapv (fn [query] {:namespace query :registered (contains? registered (query-name (.-names store) query))}) queries)
     :declarations
     (mapv (fn [{:keys [key name private internal]}]
             (let [original (.get ^LinkedHashMap (:constants env) key)
                   _ (b/require! original (str "missing declaration: " name))
                   ref (local-reference env original) store (contracts/store ref) body (contracts/body-id ref)
                   visible (.containsKey public key)
                   exposed (when-some [ref (.get public key)] (some? (contracts/body-id (local-reference env ref))))]
               {:name name :exported visible :private_name private :internal internal
                :parts (vec (keep (fn [[role expr]]
                                    (when expr {:role role :dependencies
                                                (mapv (fn [name] {:constant (names/render name) :owner (.get ^HashMap (:owners env) name)})
                                                      (sort names/quick-compare (obs/expression-names store expr true)))}))
                                  [[(if visible "public_signature" "private_signature") (imports/type-id ref)]
                                   [(cond (= 2 (:kind ref)) "proof" exposed "exposed_body" :else "private_body") body]]))})) rows)}))

(defn expression-children [^purelib.artifacts.typed.Node node]
  (let [children (vec (.-children node))]
    (case (.-tag node) 5 children (6 7 8 10) (subvec children 1) 11 (subvec children 2) [])))

(defn applications
  "Visit every occurrence, including shared subterms and partial applications."
  [store root target]
  (letfn [(step [tasks]
            (lazy-seq
              (loop [tasks tasks]
                (when (seq tasks)
                (let [id (peek tasks) tasks (pop tasks) node (t/node store id)
                      tasks (into tasks (rseq (expression-children node)))
                      args (when (= 5 (.-tag node))
                             (loop [id id args ()]
                               (let [head (t/node store id)]
                                 (if (= 5 (.-tag head)) (recur (t/child head 0) (conj args (t/child head 1)))
                                   (when (and (= 4 (.-tag head)) (= (t/observe-name store (t/child head 0)) target)) args)))))]
                  (if args (cons args (step tasks)) (recur tasks)))))))]
    (step [root])))

(defn use-trace [ref target name target-name]
  (let [store (contracts/store ref) body (contracts/body-id ref) renderer (render/renderer store)]
    (b/require! body (str "declaration " name " has no inspectable value"))
    (mapcat (fn [[location expr]]
              (let [occurrences (applications store expr target)]
                (if (seq occurrences)
                  (mapcat (fn [index args]
                            (cons (str name " " location " directly applies " target-name " at occurrence " index " with " (count args) " arguments")
                                  (map-indexed (fn [i arg] (str "  argument " (inc i) ": " (render/repr renderer arg {:max-chars 600}))) args)))
                          (iterate inc 1) occurrences)
                  [(str name " " location " contains no direct application of " target-name)])))
            [["type" (imports/type-id ref)] ["proof" body]])))

(defn used [service ^HashMap cache name]
  (if (.containsKey cache name) (.get cache name)
    (let [env (:env service) ref (.get ^LinkedHashMap (:by-name env) name)
          projected (when ref (obs/project ref (.-names ^purelib.artifacts.typed.Store (:store (:context env))) true))]
      (when ref (.put ^HashMap (:projections service) name (:dependencies projected)))
      (.put cache name (:used projected)) (:used projected))))
(defn carrying [service target candidates]
  (graph/closures service (vec (remove #(= target %) candidates)))
  (filterv #(or (= target %) (some #{target} (.get ^HashMap (:answers service) %))) candidates))
(defn shortest-path [service cache declaration target]
  (let [parents (HashMap.)]
    (.put parents declaration nil)
    (loop [queue (conj clojure.lang.PersistentQueue/EMPTY declaration)]
      (when (seq queue)
        (let [name (peek queue) queue (pop queue)]
          (if (= name target)
            (loop [name name path ()] (if name (recur (.get parents name) (conj path name)) path))
            (let [candidates (sort names/compare (remove #(.containsKey parents %) (used service cache name)))
                  chosen (carrying service target candidates)]
              (doseq [child chosen] (.put parents child name))
              (recur (into queue chosen)))))))))
(defn name-list [values] (str "[" (str/join ", " (map names/render values)) "]"))

(defn axiom-trace [service cache ref declaration target name target-name]
  (let [env (:env service) store (contracts/store ref)]
    (b/require! (.containsKey ^LinkedHashMap (:by-name env) target) (str "unknown target axiom or declaration " target-name))
    (cons (str name " type (serialized Expr Repr; preview): " (render/repr (render/renderer store) (imports/type-id ref) {:max-chars 6000}))
          (lazy-seq
            (let [closure (first (graph/closures service [declaration]))]
              (cons (str name " closure axioms: " (name-list (sort names/compare closure)))
                    (lazy-seq
                      (if-not (some #{target} closure) [(str "does not depend on " target-name)]
                        (let [immediate (carrying service target (sort names/compare (used service cache declaration)))
                              types (set (obs/expression-names store (imports/type-id ref) false))]
                          [(str "immediate dependencies carrying " target-name ": " (name-list immediate))
                           (str "type dependencies carrying " target-name ": " (name-list (filter types immediate)))
                           (str "shortest path: " (if-some [path (shortest-path service cache declaration target)]
                                                   (str/join " -> " (map names/render path)) "<no path found despite closure result>"))])))))))))

(defn reported-lines [thunk failed]
  (lazy-seq
    (try (when-some [rows (seq (thunk))] (cons (first rows) (reported-lines #(next rows) failed)))
         (catch Exception error (vreset! failed true) [(str "error: " (.getMessage error))]))))

(defn pins-for-order [order state]
  (let [seen (HashSet.)]
    (vec (for [owner order ^purelib.artifacts.imports.Module module [(:module (get state owner)) (:ir (get state owner))]
               :when module ^purelib.artifacts.bytes.Region region (seq (.-roots module))
               :let [path (str (.-path region))] :when (.add seen path)]
           {:path path :sha256 (.-sha region) :bytes (.-size region)}))))

(defn pins [context modules]
  (let [[order state] (imports/import-order context modules true)] (pins-for-order order state)))

(defn execute [request]
  (let [context (imports/context (get request "search")) mode (get request "mode")
        module-text (get request "module") module (when module-text (names/render-parts (names/parse module-text)))
        failed (volatile! false)
        lines (case mode
                "pins" [(contracts/compress (pins context [module]))]
                "dependencies" [(contracts/compress (dependencies (imports/environment context [module] true) module-text (get request "namespaces" [])))]
                "trace"
                (let [env (imports/environment context [module] true)
                      tables (HashMap.) _ (obs/seal! env tables) service (graph/service env tables) cache (HashMap.)
                      pool (.-names ^purelib.artifacts.typed.Store (:store context)) target (query-name pool (get request "target"))
                      target-name (names/render target) trace-mode (get request "trace_mode")
                      _ (b/require! (#{"axiom" "use"} trace-mode) "invalid trace mode")]
                  (mapcat (fn [text]
                            (reported-lines
                              #(let [declaration (query-name pool text) name (names/render declaration)
                                     ref (.get ^LinkedHashMap (:by-name env) declaration)]
                                 (b/require! ref (str "unknown declaration " name))
                                 (let [ref (local-reference env ref)]
                                   (if (= trace-mode "use") (use-trace ref target name target-name)
                                     (axiom-trace service cache ref declaration target name target-name)))) failed))
                          (get request "declarations")))
                (throw (ex-info "invalid compiled query mode" {})))]
    (output/write-lines! (get request "output") lines)
    (imports/verify! context)
    {:schema "purelib-query-v1" :mode mode :ok (not @failed)}))

(defn -main [& arguments]
  (try
    (b/require! (= 2 (count arguments)) "expected query request and response paths")
    (output/write-result (second arguments) (execute (json/read-str (slurp (first arguments)))))
    (catch Throwable error
      (output/write-result (second arguments) {:schema "purelib-query-error-v1" :message (.getMessage error)
                                              :missing_prefix (:missing-module-prefix (ex-data error))
                                              :missing_file (when (instance? java.nio.file.NoSuchFileException error) (.getFile ^java.nio.file.NoSuchFileException error))})
      (binding [*out* *err*] (println (.getMessage error))) (System/exit 1))))
