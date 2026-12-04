(ns purelib.artifacts.identity
  "Complete selected declaration and referenced-binding comparison over independent compiled inputs."
  (:require [purelib.artifacts.bytes :as b] [purelib.artifacts.declaration-graph :as graph]
            [purelib.artifacts.imports :as imports] [purelib.artifacts.names :as names]
            [purelib.artifacts.observations :as observations] [purelib.artifacts.preparation :as preparation]
            [purelib.artifacts.query :as query] [purelib.artifacts.typed :as typed]
            [purelib.kernel.inputs :as inputs])
  (:import [java.nio.file Path] [java.util HashMap LinkedHashMap]))

(set! *warn-on-reflection* true)

(defn- computed-word? [^purelib.artifacts.typed.Node node]
  ;; The pinned decoder puts Name.hash and Expr/Level.data in scalar.
  ;; The ninth byte of lam, forallE and letE is kept in extra.
  (#{"Name" "Level" "Expr"} (.-kind node)))

(defn- field-difference [^purelib.artifacts.typed.Node left ^purelib.artifacts.typed.Node right]
  (cond
    (not= (.-kind left) (.-kind right)) :type
    (not= (.-tag left) (.-tag right)) :constructor
    (or (not= (.-size left) (.-size right))
        (not= (.-extra left) (.-extra right))
        (and (not (computed-word? left)) (not= (.-scalar left) (.-scalar right)))) :scalar
    (not= (.-atom left) (.-atom right)) :atom
    (not= (alength ^ints (.-children left)) (alength ^ints (.-children right))) :field-count))

(defn- compare-records [[left-store left-root] [right-store right-root]]
  (loop [pending [[left-root right-root []]] visited #{} cache nil]
    (if-let [[left-id right-id path] (peek pending)]
      (let [pending (pop pending) pair [left-id right-id]]
        (if (visited pair)
          (recur pending visited cache)
          (let [^purelib.artifacts.typed.Node left (typed/node left-store left-id)
                ^purelib.artifacts.typed.Node right (typed/node right-store right-id)
                kind (.-kind left)]
            (if-let [field (field-difference left right)]
              {:difference {:field field :kind kind :path path}}
              (let [indices (range (dec (alength ^ints (.-children left))) -1 -1)
                    tasks (map (fn [i] [(typed/child left i) (typed/child right i) (conj path i)]) indices)
                    cache (or cache (when (and (computed-word? left) (not= (.-scalar left) (.-scalar right)))
                                      {:reason :cache-word :kind kind :path path}))]
                (recur (into pending tasks) (conj visited pair) cache))))))
      (when cache {:unresolved cache}))))

(def ^:private quotient-family (mapv names/parse ["Eq" "Quot" "Quot.mk" "Quot.lift" "Quot.ind"]))

(defn- referenced-names [[store root]]
  (let [name #(names/parts (typed/observe-name store %))
        name-field (fn [node i] (name (typed/child node i)))
        names-field (fn [node i] (map name (typed/list-items store (typed/child node i))))]
    (loop [pending [root] visited #{} dependencies #{}]
      (if-some [id (peek pending)]
        (let [pending (pop pending)]
          (if (visited id)
            (recur pending visited dependencies)
            (let [^purelib.artifacts.typed.Node node (typed/node store id)
                  found (case (.-kind node)
                          "Expr" (when (#{4 11} (.-tag node)) [(name-field node 0)])
                          "ConstructorVal" [(name-field node 1)]
                          "RecursorRule" [(name-field node 0)]
                          "DefinitionVal" (names-field node 3)
                          ("TheoremVal" "OpaqueVal") (names-field node 2)
                          "InductiveVal" (into (vec (names-field node 3)) (names-field node 4))
                          "RecursorVal" (names-field node 1)
                          "QuotVal" quotient-family
                          nil)]
              (recur (into pending (seq (.-children node))) (conj visited id) (into dependencies found)))))
        dependencies))))

(defn- selected-names [declarations]
  (let [selected (mapv names/parse declarations)]
    (b/require! (and (seq selected) (every? seq selected) (= (count selected) (count (set selected))))
                "expected nonempty, unique selected declaration names")
    selected))

(defn- prepare! [{:keys [modules search]}]
  (b/require! (and (seq modules) (seq search)) "each side requires explicit roots and a search path")
  (let [prepared (preparation/compiled! (inputs/bindings) modules search)
        env (imports/environment (:context prepared) (:roots prepared) true)
        recursors (graph/recursors env)]
    (observations/release-import-arena! env)
    (assoc prepared :environment (select-keys env [:context :by-name :owners]) :recursors recursors)))

(defn- part [^Path path]
  (let [file (str (.getFileName path))]
    (some #(when (.endsWith file %) %) [".olean.private" ".olean.server" ".olean" ".ir.sig" ".ir"])))

(defn- binding-at [{:keys [environment recursors]} components]
  (let [pool (.-names ^purelib.artifacts.typed.Store (get-in environment [:context :store]))
        key (names/query pool components)]
    (when-some [original (.get ^LinkedHashMap (:by-name environment) key)]
      (let [ref (query/local-reference environment original)
            ^purelib.artifacts.typed.Decoder decoder (:decoder ref)
            ^purelib.artifacts.bytes.Region region (first (b/locate (.-parts decoder) (:pointer ref)))
            module (.-name ^purelib.artifacts.imports.Module (:module ref))
            owner (.get ^HashMap (:owners environment) key)
            part-name (part (.-path region))
            _ (b/require! (and owner part-name) "missing declaration owner or retained artifact part")
            record [(.-store decoder) (typed/decode decoder "ConstantInfo" (:pointer ref))]
            references (into (referenced-names record) (map names/parts) (get recursors key))]
        {:record record :references references
         :route {:owner owner :module module :part part-name :path (str (.-path region))}}))))

(defn- compare-binding [left right]
  (let [fields [:owner :module :part]]
    (if-let [field (some #(when (not= (get-in left [:route %]) (get-in right [:route %])) %) fields)]
      {:difference {:field field :left (get-in left [:route field]) :right (get-in right [:route field])}}
      (compare-records (:record left) (:record right)))))

(defn- compare-closure [left right selected]
  (loop [pending (into clojure.lang.PersistentQueue/EMPTY selected) seen #{} bindings [] difference nil unresolved []]
    (if-some [name (peek pending)]
      (let [pending (pop pending)]
        (if (seen name)
          (recur pending seen bindings difference unresolved)
          (let [left-binding (binding-at left name) right-binding (binding-at right name)
                declaration (names/render-parts name)
                routes {:declaration declaration :left (:route left-binding) :right (:route right-binding)}
                outcome (if (and left-binding right-binding)
                          (compare-binding left-binding right-binding)
                          {:unresolved {:reason :missing-binding
                                        :sides (cond-> [] (nil? left-binding) (conj :left) (nil? right-binding) (conj :right))}})
                dependencies (into (set (:references left-binding)) (:references right-binding))]
            (recur (into pending (sort-by names/render-parts names/string-compare (remove seen dependencies)))
                   (conj seen name) (conj bindings routes)
                   (or difference (some-> (:difference outcome) (assoc :declaration declaration)))
                   (cond-> unresolved (:unresolved outcome) (conj (assoc (:unresolved outcome) :declaration declaration)))))))
      {:status (cond (seq unresolved) :inconclusive difference :different :else :equal)
       :bindings bindings :first_difference difference :unresolved unresolved})))

(defn compare!
  "Compare selected complete ConstantInfo records and the union of their retained binding closures.

  Each side supplies its own module roots and ordered search paths. Bytes and
  resolutions are checked again before return. Callers hold the shared build
  leases for live inputs. Equal content assumes separately checked producer
  provenance. A missing binding or unreconciled computed cache is inconclusive."
  [left right declarations]
  (let [selected (selected-names declarations)
        left (prepare! left) right (prepare! right)
        compared (compare-closure left right selected)
        evidence (fn [side] {:search (mapv str (:search side)) :artifacts (:artifact-inputs side)})]
    (doseq [side [left right]] (preparation/verify! side))
    (doseq [side [left right]] (preparation/verify-resolutions! side))
    (doseq [side [left right]] (inputs/verify-signatures! (:binding side)))
    (assoc compared :schema "purelib-selected-compiled-identity-v1"
           :selected (mapv names/render-parts selected) :left (evidence left) :right (evidence right))))
