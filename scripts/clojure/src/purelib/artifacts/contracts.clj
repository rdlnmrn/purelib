(ns purelib.artifacts.contracts
  "Original declaration contracts with exact Repr and shared expression observations."
  (:require [clojure.data.json :as json]
            [purelib.artifacts.bytes :as b] [purelib.artifacts.names :as names]
            [purelib.artifacts.typed :as t] [purelib.artifacts.imports :as imports]
            [purelib.artifacts.render :as r] [purelib.compiled-graph :as output])
  (:import [java.util HashMap]))

(set! *warn-on-reflection* true)

(def kinds ["axiom" "def" "theorem" "opaque" "quot" "inductive" "constructor" "recursor"])
(defn store [ref] (.-store ^purelib.artifacts.typed.Decoder (:decoder ref)))
(defn body-id [ref] (when (#{1 2 3} (:kind ref)) (t/decode (:decoder ref) "Expr" (nth (:fields ref) 1))))
(defn private-name? [store id]
  (loop [id id]
    (let [^purelib.artifacts.typed.Node node (t/node store id)]
      (when (pos? (.-tag node))
        (or (= (t/observe-name store id) (names/query (.-names ^purelib.artifacts.typed.Store store) [[1 "_private"]]))
            (recur (t/child node 0)))))))

(defn extra [renderer ref]
  (let [store (store ref) d (:decoder ref) fields (:fields ref)
        natural #(str (.-atom (t/node store (t/decode d "Nat" (nth fields %)))))
        repr #(r/repr renderer (t/decode d %1 (nth fields %2)))]
    (case (int (:kind ref))
      1 (str "safety=" (nth r/safety (first (:scalar ref))))
      5 (str "ctors=" (repr "List:Name" 4) ";numParams=" (natural 1) ";numIndices=" (natural 2))
      6 (str "induct=" (r/name-string store (t/decode d "Name" (nth fields 1)))
             ";cidx=" (natural 2) ";numParams=" (natural 3) ";numFields=" (natural 4))
      7 (str "all=" (repr "List:Name" 1) ";params=" (natural 2) ";indices=" (natural 3)
             ";motives=" (natural 4) ";minors=" (natural 5)
             ";ruleCount=" (count (t/list-items store (t/decode d "List:RecursorRule" (nth fields 6))))
             ";k=" (if (zero? (first (:scalar ref))) "false" "true")) "")))

(defn expression
  "Emit one postorder expression DAG under Lean's retained equality relation."
  [renderer root]
  (let [store (:store renderer) seen (HashMap.)]
    (loop [tasks [[root false]] nodes []]
      (if (empty? tasks) {:root (.get seen (.-equality (t/node store root))) :nodes nodes}
        (let [[id finish?] (peek tasks) tasks (pop tasks) ^purelib.artifacts.typed.Node node (t/node store id)
              eq (.-equality node) tag (.-tag node) c (vec (.-children node))
              children (case tag 5 c (6 7 8 10) (subvec c 1) 11 (subvec c 2) [])]
          (cond (.containsKey seen eq) (recur tasks nodes)
                (not finish?) (recur (into (conj tasks [id true]) (map #(vector % false) (rseq children))) nodes)
                :else
                (let [repr #(r/repr renderer (nth c %))
                      child #(.get seen (.-equality (t/node store (nth c %))))
                      natural #(.-atom (t/node store (nth c %)))
                      value (case tag
                              0 ["bvar" (natural 0)] 1 ["fvar" (repr 0)] 2 ["mvar" (repr 0)]
                              3 ["sort" (repr 0)] 4 ["const" (repr 0) (repr 1)]
                              5 ["app" (child 0) (child 1)]
                              (6 7) [(if (= tag 6) "lam" "forallE") (repr 0) (child 1) (child 2) (nth r/binders (t/scalar-byte node 8))]
                              8 ["letE" (repr 0) (child 1) (child 2) (child 3) (not (zero? (t/scalar-byte node 8)))]
                              9 ["lit" (repr 0)] 10 ["mdata" (repr 0) (child 1)]
                              11 ["proj" (repr 0) (natural 1) (child 2)])]
                  (.put seen eq (count nodes)) (recur tasks (conj nodes value)))))))))

(defn declaration [renderer ref name-module name-id schema exported exposed]
  (let [_ (t/decode (:decoder ref) "ConstantInfo" (:pointer ref))
        own-store (.-store ^purelib.artifacts.typed.Decoder (.-decoder ^purelib.artifacts.imports.Module name-module))
        name (t/observe-name own-store name-id) body (body-id ref)
        observe (if (= schema 1) #(r/repr renderer %) #(expression renderer %))]
    {:name (names/render name) :kind (nth kinds (:kind ref)) :private (boolean (private-name? own-store name-id))
     :internal (boolean (some (fn [[tag atom]] (and (= 1 tag) (.startsWith ^String atom "_"))) (names/parts name)))
     :type (observe (imports/type-id ref)) :body (when body (observe body))
     :levels (r/repr renderer (imports/levels-id ref)) :extra (extra renderer ref)
     :exported exported :exposed exposed}))

(defn validate-part! [^purelib.artifacts.imports.Module module private?]
  (let [^purelib.artifacts.typed.Decoder decoder (.-decoder module)
        ^purelib.artifacts.bytes.Region region (.get ^java.util.ArrayList (.-roots module) (if private? (dec (.size ^java.util.ArrayList (.-roots module))) 0))
        [r scalar fields] (b/module-data (.-parts decoder) region) flag (b/u8 r scalar)]
    (b/require! (#{0 1} flag) "invalid ModuleData.isModule")
    (t/decode decoder "Array:Name" (nth fields 1))
    (t/decode decoder "Array:ConstantInfo" (nth fields 2))
    (= flag 1)))

(defn schema-two [context module-name]
  (let [^purelib.artifacts.imports.Module module (imports/load! context module-name false)
        _ (validate-part! module false) modern (validate-part! module true)
        store (.-store ^purelib.artifacts.typed.Decoder (.-decoder module)) renderer (r/renderer store)
        rows (imports/typed-entries module true) by-name (HashMap.)
        public (when (.-modern module) (imports/typed-entries module false))
        exported (when public (set (map #(nth % 2) public))) exposed (HashMap.)]
    ;; Schema 2 observes exact own-module storage, rather than an import merge.
    (doseq [[_ ref _] rows] (.putIfAbsent by-name (:name ref) ref))
    (doseq [[_ ref _] public] (.putIfAbsent exposed (:name ref) (some? (body-id ref))))
    (cons {:module module-name :module_system modern :declaration_count (count rows)}
          (map (fn [[_ _ id]]
                 (let [ref (.get by-name id)]
                   (b/require! ref "missing declaration")
                   {:module module-name :module_system modern
                    :declaration (declaration renderer ref module id 2 (when public (contains? exported id))
                                              (when public (boolean (.get exposed id))))})) rows))))

(defn schema-one [context modules]
  (let [env (imports/environment context modules true) renderer (r/renderer (:store context))]
    (mapcat
      (fn [module-name]
        (let [^purelib.artifacts.imports.Module module (imports/load! context module-name false)
              public (when (.-modern module) (:constants (imports/environment context [module-name] false)))
              rows (imports/typed-entries module true)]
          (cons {:module module-name :module_system (.-modern module) :declaration_count (count rows)}
                (map (fn [[key _ id]]
                       (let [ref (.get ^HashMap (:constants env) key) exposed (when public (.get ^HashMap public key))]
                         {:module module-name :module_system (.-modern module)
                          :declaration (declaration renderer ref module id 1 (when public (some? exposed))
                                                    (when public (boolean (and exposed (#{1 2 3} (:kind exposed))))))})) rows)))) modules)))

(defrecord Raw [value])
(defn json-quote [^String value]
  (let [out (doto (StringBuilder.) (.append \"))]
    (loop [at 0]
      (when (< at (.length value))
        (let [c (.codePointAt value at)]
          (case c 34 (.append out "\\\"") 92 (.append out "\\\\") 10 (.append out "\\n") 13 (.append out "\\r")
            (if (< c 32) (.append out ^String (clojure.core/format "\\u%04x" c)) (.appendCodePoint out c)))
          (recur (+ at (Character/charCount c))))))
    (.append out \") (.toString out)))
(defn compress
  "Core Json.compress ordering and control escapes, without recursive expansion."
  [value]
  (let [out (StringBuilder.)]
    (loop [tasks [value]]
      (when (seq tasks)
        (let [v (peek tasks) tasks (pop tasks)]
          (cond
            (instance? Raw v) (do (.append out ^String (:value v)) (recur tasks))
            (nil? v) (do (.append out "null") (recur tasks))
            (boolean? v) (do (.append out (if v "true" "false")) (recur tasks))
            (integer? v) (do (.append out ^String (str v)) (recur tasks))
            (or (string? v) (keyword? v)) (do (.append out ^String (json-quote (if (keyword? v) (name v) v))) (recur tasks))
            (map? v) (let [entries (sort-by (fn [[k _]] (if (keyword? k) (name k) k)) names/string-compare v)
                           body (mapcat identity (interpose [(->Raw ",")] (map (fn [[k v]] [k (->Raw ":") v]) entries)))]
                       (recur (into (conj tasks (->Raw "}")) (reverse (into [(->Raw "{")] body)))))
            (sequential? v) (recur (into (conj tasks (->Raw "]")) (reverse (into [(->Raw "[")] (interpose (->Raw ",") v)))))
            :else (throw (ex-info "unsupported contract JSON value" {:value v}))))))
    (.toString out)))

(defn execute [request]
  (let [schema (get request "schema" 2) modules (get request "modules") context (imports/context (get request "search"))
        _ (b/require! (and (#{1 2} schema) (seq modules)) "invalid contract capture request")
        modules (if (= schema 1) (mapv #(names/render-parts (names/parse %)) modules) modules)
        records (if (= schema 1) (schema-one context modules) (mapcat #(schema-two context %) modules))
        count (volatile! 0)]
    (output/write-lines! (get request "output") (map #(do (vswap! count inc) (compress %)) records))
    (imports/verify! context)
    {:schema "purelib-contracts-v1" :records @count}))
(defn -main [& arguments]
  (try
    (b/require! (= 2 (count arguments)) "expected contract request and response paths")
    (output/write-result (second arguments) (execute (json/read-str (slurp (first arguments)))))
    (catch Throwable error (binding [*out* *err*] (println (.getMessage error))) (System/exit 1))))
