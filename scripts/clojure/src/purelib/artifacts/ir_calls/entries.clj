(ns purelib.artifacts.ir-calls.entries
  "Retained entry-family validation and kernel proof/type-former/constructor erasure observers."
  (:require [purelib.artifacts.bytes :as b]
            [purelib.artifacts.expression-shapes :as shapes]
            [purelib.artifacts.imports :as imports]
            [purelib.artifacts.ir-calls.core :as core]
            [purelib.artifacts.names :as names]
            [purelib.artifacts.observations :as obs]
            [purelib.artifacts.typed :as typed]))

(set! *warn-on-reflection* true)

(def proof-erasure-rule "lean-kernel-theorem-erasure-v1")

(def bound-proposition-erasure-rule "lean-437-kernel-bound-proposition-entry-erasure-v1")

(def type-former-erasure-rule "lean-kernel-type-former-entry-erasure-v1")

(def proof-constructor-erasure-rule "lean-kernel-proof-constructor-entry-erasure-v1")

(defn- entry-lookup-tables [{:keys [context state]} owner]
  (let [{:keys [data all irphase]
         ^purelib.artifacts.imports.Module module :module
         ^purelib.artifacts.imports.Module ir :ir} (get state owner)]
    (when (and data all (= :all irphase) module ir
               (.-modern module) (.-modern ir)
               (= owner (.-name module) (.-name ir))
               (identical? module (imports/load! context owner false))
               (identical? ir (imports/load! context owner true)))
      (let [kernel-regions (vec (.-roots module))
            kernel-parts (mapv core/part-identity kernel-regions)
            ir-regions (vec (.-roots ir))
            ir-parts (mapv core/part-identity ir-regions)
            ^purelib.artifacts.bytes.Region body (peek ir-regions)
            ^String path (.-path module)
            ir-path (str (subs path 0 (- (count path) 6)) ".ir")
            format (.-format body)]
        (b/require! (and (.endsWith path ".olean")
                         (= (mapv :path kernel-parts) [path (str path ".server") (str path ".private")])
                         (= format (.-format ^purelib.artifacts.bytes.Region (first kernel-regions)))
                         (= (mapv :path ir-parts)
                            (case format 2 [ir-path] 4 [(str ir-path ".sig") ir-path])))
                    (str "unbound retained interpreter lookup for " owner))
        ;; Normal interpretation selects the full body table first, then the
        ;; private kernel part. The signature is a compact storage dependency.
        {:interpreter (core/entries ir (dec (count ir-regions)) true true)
         :fallback (core/entries module 2 true false)
         :evidence {:table core/declaration-extension
                    :compiler-revision (b/compiler-revision format)
                    :interpreter (assoc (peek ir-parts) :artifacts ir-parts)
                    :fallback {:part :private :artifacts kernel-parts}}}))))

(defn- telescope-tail
  ([ref] (telescope-tail (:decoder ref) (nth (:base ref) 2) nil))
  ([decoder type-pointer domains]
   (loop [pointer type-pointer binders 0 domains domains seen #{}]
     (b/require! (not (contains? seen pointer)) "cyclic retained type telescope")
     (let [[tag fields] (typed/descriptor decoder "Expr" pointer)]
       (if (= 7 tag)
         (recur (second (peek fields)) (inc binders)
                (when domains (conj domains (second (nth fields 1)))) (conj seen pointer))
         (cond-> {:binders binders :type-pointer type-pointer :tail-pointer pointer
                  :tail-tag tag :tail-fields fields}
           domains (assoc :domains domains)))))))

(defn- bound-proposition-spine [ref]
  ;; For a fully applied original local predicate, its domain ends in Prop.
  ;; Lean's impredicative forall then keeps the whole declaration type in Prop.
  (when (or (= [1 [1]] ((juxt :kind :scalar) ref))
            (and (= 7 (:kind ref)) (not (obs/unsafe? ref))))
    (let [decoder (:decoder ref)
          {:keys [binders domains type-pointer tail-pointer]} (telescope-tail decoder (nth (:base ref) 2) [])
          [head-pointer depth arguments]
          (loop [pointer tail-pointer arguments 0 seen #{}]
            (b/require! (not (contains? seen pointer)) "cyclic retained type application")
            (let [[tag fields] (typed/descriptor decoder "Expr" pointer)]
              (case (int tag)
                5 (recur (second (first fields)) (inc arguments) (conj seen pointer))
                0 [pointer (typed/integer-value decoder (second (first fields)) false) arguments]
                nil)))]
      (when (and head-pointer (< depth binders))
        (let [index (- binders 1 depth)
              domain (telescope-tail decoder (nth domains index) nil)]
          (when (and (= arguments (:binders domain)) (= 3 (:tail-tag domain))
                     (zero? (first (typed/descriptor decoder "Level" (second (first (:tail-fields domain)))))))
            {:kind (:kind ref) :type-pointer type-pointer :result-pointer tail-pointer :head-pointer head-pointer
             :binders binders :binder-index index :head-depth depth :arguments arguments
             :binder-type-pointer (:type-pointer domain) :binder-sort-pointer (:tail-pointer domain)
             :binder-arity (:binders domain)}))))))

(defn- type-former-spine [ref]
  ;; This is the nonreducing fast path of Lean.Meta.isTypeFormerType.
  (when (or (= [1 [1]] ((juxt :kind :scalar) ref))
            (and (= 5 (:kind ref)) (not (obs/unsafe? ref))))
    (let [{:keys [binders type-pointer tail-pointer tail-tag tail-fields]} (telescope-tail ref)]
      (when (= 3 tail-tag)
        (typed/decode (:decoder ref) "Level" (second (first tail-fields)))
        {:binders binders :type-pointer type-pointer :sort-pointer tail-pointer}))))

(defn- proof-constructor-spine [{:keys [by-name owners]} ref]
  (when (and (= 6 (:kind ref)) (not (obs/unsafe? ref)))
    (let [^purelib.artifacts.typed.Decoder decoder (:decoder ref)
          store (.-store decoder)
          [_ parent index params fields] (:fields ref)
          family-name (typed/observe-name store (typed/decode decoder "Name" parent))
          family (get by-name family-name)]
      (when (and (= 5 (:kind family)) (not (obs/unsafe? family))
                 (= family-name (:key family))
                 (identical? (:module ref) (:module family))
                 (= (get owners (:key ref)) (get owners family-name)))
        (let [{:keys [tail-tag tail-fields] :as family-spine} (telescope-tail family)
              family-decoder (:decoder family)]
          (when (and (= 3 tail-tag)
                     (zero? (first (typed/descriptor family-decoder "Level" (second (first tail-fields))))))
            (let [[_ family-params family-indices _ constructor-list] (:fields family)
                  [index params fields] (mapv #(typed/integer-value decoder % false) [index params fields])
                  [family-params indices] (mapv #(typed/integer-value family-decoder % false) [family-params family-indices])
                  constructors (typed/list-items store (typed/decode family-decoder "List:Name" constructor-list))
                  arity (+ params indices)]
              (when (and (= params family-params) (= arity (:binders family-spine))
                         (< index (count constructors))
                         (= (:key ref) (typed/observe-name store (nth constructors index))))
                (let [{:keys [type-pointer tail-pointer binders]} (telescope-tail ref)
                      [head arguments] (shapes/application store (typed/decode decoder "Expr" tail-pointer))
                      levels (typed/list-items store (imports/levels-id ref))]
                  (when (and (= binders (+ params fields))
                             (= arity (count arguments))
                             (= 4 (.-tag ^purelib.artifacts.typed.Node head))
                             (= family-name (typed/observe-name store (typed/child head 0)))
                             (= levels (typed/list-items store (imports/levels-id family)))
                             (= levels (mapv (fn [id]
                                              (let [level (typed/node store id)]
                                                (when (= 4 (.-tag level)) (typed/child level 0))))
                                            (typed/list-items store (typed/child head 1)))))
                    {:binders binders :type-pointer type-pointer :result-pointer tail-pointer
                     :constructor-index index :constructor-count (count constructors)
                     :parameter-count params :index-count indices :field-count fields
                     :family (assoc (core/declaration-identity family)
                                    :name family-name :type-pointer (:type-pointer family-spine)
                                    :sort-pointer (:tail-pointer family-spine))}))))))))))

(def entry-family-rule "lean-original-retained-entry-family-v1")

(def ^:private family-obligations
  ["native-symbol-and-adapter-coverage" "physical-target-and-callback-contracts" "effective-compiler-registrations"])

(defn- family-suffix [root parts]
  (when (and (<= (count root) (count parts)) (= root (subvec parts 0 (count root))))
    (subvec parts (count root))))

(defn- family-role [suffix]
  (case suffix
    [] "original"
    [[1 "_redArg"]] "reduced"
    [[1 "_boxed"]] "boxed"
    [[1 "_redArg"] [1 "_boxed"]] "reduced-boxed"
    "unclassified-descendant"))

(defn- family-type [type]
  (if (keyword? type) (name type)
    (cond-> (update type :kind name)
      (:name type) (update :name names/parts))))

(defn- family-argument [argument]
  (update argument :kind name))

(defn- family-site [site]
  (mapv (fn [part]
          (cond-> (update part :kind name)
            (:arm part) (update :arm name)
            (:part part) (update :part name))) site))

(defn- family-record [env family module [tag fields pointer]]
  (let [decoder (.-decoder ^purelib.artifacts.imports.Module module)
        parts (.-parts ^purelib.artifacts.typed.Decoder decoder)
        owner (.-name ^purelib.artifacts.imports.Module module)
        params (mapv #(update (core/parameter decoder %) :type family-type) (b/array-pointers parts (nth fields 1)))
        result (family-type (core/ir-type decoder (nth fields 2)))
        artifact (assoc (core/part-identity (core/declaration-region module pointer)) :pointer pointer)
        {:keys [calls straight-line-return]} (when (= tag 0) (core/body-calls decoder (nth fields 3) true))]
    (cond-> {:kind (if (= tag 0) "function" "extern") :artifact artifact :parameters params :result_type result
             :calls (mapv (fn [{:keys [target kind result-type] :as call}]
                            (let [target-owner (get (:owners env) target)]
                              (cond-> (-> call (dissoc :pointer :target :result-type)
                                          (update :arguments #(mapv family-argument %))
                                          (update :site family-site)
                                          (assoc :kind (name kind) :result_type (family-type result-type)
                                                 :target_role (cond
                                                                (= kind :indirect) "indirect"
                                                                (family target) (if (= target-owner owner)
                                                                                  "family-member" "conflicting-owner")
                                                                target-owner "outside-family"
                                                                :else "unresolved-owner")))
                                target (assoc :target_name_parts (names/parts target) :target_owner target-owner))))
                          calls)}
      straight-line-return (assoc :straight_line_return (update straight-line-return :argument family-argument)))))

(defn- original-to-reduced [family]
  (let [original (some #(when (= "original" (:role %)) (get-in % [:tables :interpreter])) family)
        reduced (some #(when (= "reduced" (:role %)) %) family)
        worker (get-in reduced [:tables :interpreter])
        call (first (:calls original))
        retained (filterv #(not= "erased" (:type %)) (:parameters original))]
    (when (and (= "function" (:kind original) (:kind worker))
               (= 1 (count (:calls original)))
               (= ["direct" 0 [] "family-member" (:name_parts reduced)]
                  ((juxt :kind :instruction :site :target_role :target_name_parts) call))
               (= (mapv (fn [param] (family-argument (core/variable-argument (:variable param)))) retained) (:arguments call))
               (= (mapv (juxt :type :borrowed?) retained) (mapv (juxt :type :borrowed?) (:parameters worker)))
               (= (:result_type original) (:result_type worker) (:result_type call))
               (= {:instruction 1 :argument (family-argument (core/variable-argument (:result-variable call)))}
                  (:straight_line_return original)))
      {:kind "straight-line-erased-argument-forwarding" :target (:name_parts reduced)
       :retained_parameters (mapv :variable retained) :instruction 0})))

(defn entry-family-observer
  "Observe every original owner-table name under one exact retained definition, in both lookup tables.
  The four standard entry spellings are distinguished; other descendants remain unclassified.
  This is an original retained census, leaving native ingress, callbacks and replacements open."
  [{:keys [by-name owners state] :as env}]
  (let [owner-tables (memoize (partial entry-lookup-tables env))]
    (fn [name]
      (let [owner (get owners name) ref (get by-name name) module (get-in state [owner :module]) ir (get-in state [owner :ir])]
        (when (and owner (= name (:key ref)) (= 1 (:kind ref)) (not (obs/unsafe? ref))
                   (identical? module (:module ref)))
          (when-let [{:keys [interpreter fallback evidence]} (owner-tables owner)]
            (when (= 0 (first (get interpreter name)))
              (let [root (names/parts name)
                    table-names (fn [table]
                                  (->> (keys table) (filter #(some? (family-suffix root (names/parts %))))
                                       (sort names/compare) vec))
                    interpreter-names (table-names interpreter)
                    fallback-names (table-names fallback)
                    family (into (set interpreter-names) fallback-names)
                    members (mapv (fn [member]
                                    (let [parts (names/parts member)
                                          tables (cond-> {}
                                                   (contains? interpreter member)
                                                   (assoc :interpreter (family-record env family ir (get interpreter member)))
                                                   (contains? fallback member)
                                                   (assoc :private_fallback (family-record env family module (get fallback member))))]
                                      {:name_parts parts :role (family-role (family-suffix root parts))
                                       :selected_table (if (:interpreter tables) "interpreter" "private-fallback")
                                       :tables tables})) (sort names/compare family))
                    forwarding (original-to-reduced members)]
                (cond-> {:rule entry-family-rule :owner owner :name_parts root :kernel (core/declaration-identity ref)
                         :lookups (update-in evidence [:fallback :part] clojure.core/name)
                         :members members :pending_obligations family-obligations
                         :table_members {:interpreter (mapv names/parts interpreter-names)
                                         :private_fallback (mapv names/parts fallback-names)}}
                  forwarding (assoc :original_forwarding forwarding))))))))))

(defn- family-pin? [{:keys [path sha256]}]
  (and (string? path) (seq path) (string? sha256) (boolean (re-matches #"[0-9a-f]{64}" sha256))))

(defn- family-name? [parts]
  (and (vector? parts) (seq parts)
       (every? (fn [component]
                 (and (vector? component) (= 2 (count component))
                      (let [[tag value] component]
                        (condp = tag 1 (string? value) 2 (nat-int? value) false)))) parts)))

(defn- bound-family-pointer? [pins {:keys [pointer] :as value}]
  (and (= #{:path :sha256 :pointer} (set (keys value))) (pos-int? pointer)
       (contains? pins (dissoc value :pointer))))

(defn- family-call? [owner member-names {:keys [kind instruction site target_name_parts target_owner target_role
                                        function-variable arguments result-variable]}]
  (and (nat-int? instruction) (vector? site) (pos-int? result-variable) (vector? arguments)
       (every? (fn [arg]
                 (or (= {:kind "erased"} arg)
                     (and (= #{:kind :variable} (set (keys arg))) (= "variable" (:kind arg))
                          (pos-int? (:variable arg))))) arguments)
       (case kind
         "indirect" (and (= "indirect" target_role) (pos-int? function-variable)
                          (nil? target_name_parts) (nil? target_owner))
         ("direct" "partial")
         (and (nil? function-variable) (family-name? target_name_parts)
              (= target_role (cond (member-names target_name_parts) (if (= owner target_owner)
                                                                     "family-member" "conflicting-owner")
                                   (and (string? target_owner) (seq target_owner)) "outside-family"
                                   (nil? target_owner) "unresolved-owner")))
         false)))

(defn valid-entry-family?
  "Validate the compact original census before joining it to a checked logical assignment."
  [{:keys [rule owner name_parts kernel lookups members table_members pending_obligations original_forwarding] :as family}
   expected-owner expected-root]
  (let [interpreter (get-in lookups [:interpreter :artifacts])
        fallback (get-in lookups [:fallback :artifacts])
        pins {:interpreter (set interpreter) :private_fallback (set fallback)}
        names (set (map :name_parts members))
        revision (:compiler-revision lookups)
        primary (some #(when (= expected-root (:name_parts %)) %) members)]
    (and (= (cond-> #{:rule :owner :name_parts :kernel :lookups :members :table_members :pending_obligations}
              original_forwarding (conj :original_forwarding)) (set (keys family)))
         (= [entry-family-rule expected-owner expected-root family-obligations]
            [rule owner name_parts pending_obligations])
         (family-name? name_parts)
         (= core/declaration-extension (:table lookups))
         (= 3 (count fallback)) (= "private" (get-in lookups [:fallback :part]))
         (= (count interpreter) (cond (= revision (b/compiler-revision 2)) 1
                                     (= revision (b/compiler-revision 4)) 2 :else nil))
         (every? family-pin? (concat interpreter fallback))
         (= (peek interpreter) (select-keys (:interpreter lookups) [:path :sha256]))
         (bound-family-pointer? (:private_fallback pins) kernel)
         (vector? members) (= (count names) (count members))
         (= table_members (into {} (map (fn [table]
                                         [table (into [] (comp (filter #(contains? (:tables %) table))
                                                               (map :name_parts)) members)])) (keys pins)))
         (= "function" (get-in primary [:tables :interpreter :kind]))
         (every? (fn [{:keys [name_parts role selected_table tables]}]
                   (and (family-name? name_parts)
                        (some? (family-suffix expected-root name_parts))
                        (= role (family-role (family-suffix expected-root name_parts)))
                        (= selected_table (if (:interpreter tables) "interpreter" "private-fallback"))
                        (map? tables) (seq tables)
                        (every? (fn [[table {:keys [kind artifact parameters calls]}]]
                                  (and ((set (keys pins)) table)
                                       (bound-family-pointer? (pins table) artifact)
                                       (#{"function" "extern"} kind) (vector? parameters) (vector? calls)
                                       (or (= "function" kind) (empty? calls))
                                       (every? (partial family-call? owner names) calls))) tables))) members)
         (= original_forwarding (original-to-reduced members)))))

(defn- erased-entry-observer [{:keys [by-name owners] :as env} type-entries?]
  (let [owner-tables (memoize (partial entry-lookup-tables env))]
    (fn [name]
      (let [ref (get by-name name) owner (get owners name)]
        (when (and owner (= name (:key ref))
                   (identical? (:module ref) (get-in env [:state owner :module])))
          (let [proof? (= 2 (:kind ref))
                spine (when type-entries? (type-former-spine ref))
                constructor (when type-entries? (proof-constructor-spine env ref))
                bound (when (and type-entries? (not spine)) (bound-proposition-spine ref))]
            (when (or proof? spine constructor bound)
              (when-let [{:keys [interpreter fallback evidence]} (owner-tables owner)]
                (let [bound (when (= (b/compiler-revision 4) (:compiler-revision evidence)) bound)
                      pool (.-pool ^purelib.artifacts.names.Value name)
                      boxed (names/query pool (conj (names/parts name) [1 "_boxed"]))
                      lookups [name boxed]]
                  (when (and (or proof? spine constructor bound)
                             (not-any? #(or (contains? interpreter %) (contains? fallback %)) lookups))
                    (let [declaration (core/declaration-identity ref)]
                      (cond-> (assoc evidence :owner owner :name name :name-parts (names/parts name)
                                             :lookups lookups)
                        proof? (assoc :theorem declaration :type-premise :kernel-theorem-proposition)
                        bound (assoc :bound-proposition (merge declaration bound)
                                     :type-premise :kernel-bound-proposition)
                        spine (assoc :type-former (merge declaration spine {:kind (:kind ref)})
                                     :type-premise :syntactic-sort-result)
                        constructor (assoc :proof-constructor (merge declaration constructor)
                                           :type-premise :kernel-constructor-proposition)))))))))))))

(defn proof-erasure-observer
  "Observe the original and boxed interpreter entry misses of a retained kernel theorem."
  [env]
  (erased-entry-observer env false))

(defn entry-erasure-observer
  "Observe checked proof, syntactic type-former, or proof-constructor misses.

  Read the original modern owner .ir and selected private fallback.
  Verify the original context before publication."
  [env]
  (erased-entry-observer env true))
