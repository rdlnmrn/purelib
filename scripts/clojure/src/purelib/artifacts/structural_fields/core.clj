(ns purelib.artifacts.structural-fields.core
  "Core schema, recursor, and indexed-family verification for structural-field rules."
  (:require [purelib.artifacts.contracts :as contracts]
            [purelib.artifacts.expression-shapes :as shapes]
            [purelib.artifacts.imports :as imports]
            [purelib.artifacts.names :as names]
            [purelib.artifacts.observations :as obs]
            [purelib.artifacts.query :as query]
            [purelib.artifacts.typed :as t])
  (:import [java.util HashMap LinkedHashMap]))

(set! *warn-on-reflection* true)

(def ^:private rule "structural-direct-family-v1")

(def indexed-data-rule "structural-indexed-stored-family-v1")

(def indexed-proof-rule "structural-indexed-stored-proof-family-v1")

(def pending-contracts
  ["admitted original parameter and nonrecursive field instances"
   "admitted motive, constructor callbacks and result types"
   "actual callback, proof and execution dependencies"])


(defn require-shape! [condition classification reason]
  (when-not condition (throw (ex-info reason {::classification classification}))))


(defn read-reference [env ref]
  (let [ref (query/local-reference env ref)
        store (contracts/store ref)
        decoder (:decoder ref)]
    (require-shape! (= (:key ref) (t/observe-name store (:name ref)))
                    "unmatched_evidence" "retained declaration key differs from its stored name")
    {:ref ref :store store :decoder decoder :binder-domain (::binder-domain env)
     :levels (mapv #(t/observe-name store %) (t/list-items store (imports/levels-id ref)))
     :natural #(t/integer-value decoder % false)
     :name #(t/observe-name store (t/decode decoder "Name" %))
     :names #(mapv (partial t/observe-name store) (t/list-items store (t/decode decoder "List:Name" %)))}))


(defn- original-opt-param? [env key]
  (let [ref (get (:by-name env) key)
        owner "Init.Prelude"]
    (and (= 1 (:kind ref)) (= [1] (:scalar ref))
         (= owner (get (:owners env) key))
         (identical? (:module ref) (get-in env [:state owner :module]))
         (let [{:keys [ref store levels names]} (read-reference env ref)
               sort [:sort [:parameter 0]]
               argument [:variable :type]]
           (and (= 1 (count levels))
                (= [key] (names (nth (:fields ref) 3)))
                (shapes/matches? store (imports/type-id ref) levels
                                 [:forall :type sort [:forall :default argument sort]])
                (shapes/matches? store (contracts/body-id ref) levels
                                 [:lambda :type sort [:lambda :default argument argument]]))))))


(defn binder-domain-reader [env]
  (let [pool (.-names ^purelib.artifacts.typed.Store (get-in env [:context :store]))
        key (names/query pool (names/parse "optParam"))
        original? (delay (original-opt-param? env key))]
    (fn [store original remaining]
      ;; Lean's kernel consumes the outer annotation when making its local
      ;; binder. The constructor's raw type still retains the default term.
      (loop [expr original]
        (let [outer (shapes/strip-metadata store expr)
              inner (when (= 5 (.-tag outer)) (shapes/strip-metadata store (t/child outer 0)))
              head (when (and inner (= 5 (.-tag ^purelib.artifacts.typed.Node inner)))
                     (shapes/strip-metadata store (t/child inner 0)))]
          (if (and head (= 4 (.-tag ^purelib.artifacts.typed.Node head))
                   (= key (t/observe-name store (t/child head 0))))
            (do (require-shape! (and @original?
                                     (= 1 (count (t/list-items store (t/child head 1)))))
                                "unmatched_evidence" "optional binder has no checked original optParam projection")
                (require-shape! (pos? (vswap! remaining dec))
                                "unsupported_scope" "original binder annotation observation budget exhausted")
                (recur (t/child inner 1)))
            expr))))))

;; Recursor levels are [elimination level, original data levels...]. Constructor
;; domains are observed in that coordinate system before constructing the expected
;; recursor. Lean's pinned get_rec_lparams and mk_rec_rules emit these orders.

(defn- type-schema [{:keys [store levels indexed-data? universe-offset] :or {universe-offset 1}}
                    expr bindings remaining]
  (let [universe-slots (zipmap levels (map #(vector :parameter %) (iterate inc universe-offset)))
        memo (HashMap.)]
    (letfn [(level [id depth]
              (take-node! depth)
              (let [node (t/node store id)]
                (case (.-tag node)
                  0 [:zero]
                  1 [:successor (level (t/child node 0) (inc depth))]
                  2 [:max (level (t/child node 0) (inc depth)) (level (t/child node 1) (inc depth))]
                  3 [:imax (level (t/child node 0) (inc depth)) (level (t/child node 1) (inc depth))]
                  4 (or (get universe-slots (t/observe-name store (t/child node 0)))
                        (throw (ex-info "unbound data universe parameter" {::classification "unmatched_evidence"})))
                  (throw (ex-info "unsupported data universe expression" {::classification "unsupported_scope"})))))
            (take-node! [depth]
              (require-shape! (and (< depth 1024) (pos? (vswap! remaining dec)))
                              "unsupported_scope" "original field observation budget exhausted"))
            (term [expr bindings depth]
              (let [k [expr (count bindings)]]
                (if-some [cached (.get memo k)]
                  cached
                  (do
                    (take-node! depth)
                    (let [node (shapes/strip-metadata store expr)
                          child #(t/child node %)
                          deeper (inc depth)
                          result
                          (case (.-tag node)
                            0 (let [index (.-atom (t/node store (child 0)))
                                    binder (nth bindings index nil)]
                                (require-shape! binder "unmatched_evidence" "unbound original data binder")
                                [:variable binder])
                            3 [:sort (level (child 0) deeper)]
                            4 [:app (t/observe-name store (child 0))
                               (mapv #(level % deeper) (t/list-items store (child 1))) []]
                            5 [:apply (term (child 0) bindings deeper) (term (child 1) bindings deeper)]
                            6 (let [binder [:local (count bindings)]]
                                [:lambda binder
                                 (term (child 1) bindings deeper)
                                 (term (child 2) (cons binder bindings) deeper)])
                            7 (if indexed-data?
                                (let [binder [:local (count bindings)]]
                                  [:forall binder
                                   (term (child 1) bindings deeper)
                                   (term (child 2) (cons binder bindings) deeper)])
                                (throw (ex-info "unsupported original parameter or field expression"
                                                {::classification "unsupported_scope"})))
                            8 (let [binder [:local (count bindings)]]
                                [:let binder
                                 (term (child 1) bindings deeper)
                                 (term (child 2) bindings deeper)
                                 (term (child 3) (cons binder bindings) deeper)])
                            11 [:projection (names/render (t/observe-name store (child 0)))
                                (.-atom (t/node store (child 1))) (term (child 2) bindings deeper)]
                            9 (let [literal (t/node store (child 0))]
                                (require-shape! (zero? (.-tag literal)) "unsupported_scope" "unsupported original field literal")
                                [:nat-literal (.-atom (t/node store (t/child literal 0)))])
                            (throw (ex-info "unsupported original parameter or field expression"
                                            {::classification "unsupported_scope"})))]
                      (.put memo k result)
                      result)))))]
      (term expr bindings 0))))


(defn telescope [{:keys [store ref binder-domain] :as view} slots remaining]
  (loop [expr (imports/type-id ref) bindings () slots (seq slots) binders [] expressions []]
    (if-let [slot (first slots)]
      (let [node (shapes/strip-metadata store expr)]
        (require-shape! (= 7 (.-tag node)) "unmatched_evidence" "original data telescope is incomplete")
        (let [domain (t/child node 1)
              consumed (binder-domain store domain remaining)]
          (recur (t/child node 2) (cons slot bindings) (next slots)
                 (conj binders [slot (type-schema view consumed bindings remaining)]) (conj expressions domain))))
      {:binders binders :expressions expressions :result (type-schema view expr bindings remaining)})))


(defn apply-schema [head arguments]
  (reduce #(vector :apply %1 %2) head arguments))


(defn bind-schema [tag binders body]
  (reduce (fn [body [name domain]] [tag name domain body]) body (rseq binders)))


(defn data-sort? [[form level]]
  (letfn [(positive? [[form left right]]
            (case form
              :successor true
              :max (or (positive? left) (positive? right))
              :imax (positive? right)
              false))]
    (and (= :sort form) (positive? level))))


(defn original-ref [env family name kind]
  (let [^HashMap owners (:owners env)
        owner (.get owners (:key family))
        ref (.get ^LinkedHashMap (:by-name env) name)]
    (require-shape! (and owner (= kind (:kind ref)) (= owner (.get owners name))
                         (identical? (:module family) (:module ref))
                         (identical? (:module ref) (get-in env [:state owner :module])))
                    "unmatched_evidence" (str "missing original declaration " (names/render name)))
    ref))


(defn constructor [env carrier data-levels parameters application ordinal key remaining allow-nested?]
  (let [ref (original-ref env carrier key 6)
        {:keys [store levels natural name] :as view} (read-reference env ref)
        [_ owner cidx nparams nfields] (:fields ref)
        count-fields (natural nfields)
        count-parameters (count parameters)]
    (require-shape! (and (= [0] (:scalar ref)) (= (:key carrier) (name owner))
                         (= [ordinal count-parameters] (mapv natural [cidx nparams])) (= data-levels levels))
                    "unmatched_evidence" "constructor metadata differs from the original family")
    (require-shape! (<= count-fields 256) "unsupported_scope" "original constructor field count exceeds observation budget")
    (let [slots (mapv #(vector :field %) (range count-fields))
          {:keys [binders expressions result]} (telescope view (into (mapv first parameters) slots) remaining)
          fields (subvec binders count-parameters)
          domains (subvec expressions count-parameters)
          recursive (into [] (keep-indexed (fn [i [_ domain]] (when (= application domain) i))) fields)]
      (require-shape! (and (= parameters (subvec binders 0 count-parameters)) (= application result))
                      "unmatched_evidence" "constructor changes the original parameters or carrier")
      (doseq [i (range count-fields) :when (and (not allow-nested?) (not (some #{i} recursive)))]
        (require-shape! (not (some #{(:key carrier)} (obs/expression-names store (nth domains i) true)))
                        "unsupported_scope" "recursive occurrence is outside the exact uniform stored field"))
      {:name key :fields fields :recursive recursive})))


(defn recursor! [env carrier data-levels parameters application constructors]
  (let [pool (.-names ^purelib.artifacts.typed.Store (get-in env [:context :store]))
        key (names/query pool (conj (names/parts (:key carrier)) [1 "rec"]))
        ref (original-ref env carrier key 7)
        {:keys [ref store decoder levels natural names]} (read-reference env ref)
        [_ group nparams nindices nmotives nminors rules] (:fields ref)
        parameters-count (count parameters)
        data-schema (mapv #(vector :parameter %) (range 1 (inc (count data-levels))))
        rec-levels (into [[:parameter 0]] data-schema)
        parameter-values (mapv #(vector :variable (first %)) parameters)
        motive [:variable :motive]
        apply-motive #(apply-schema motive [%])
        motive-binder [:motive [:forall :motive-input application [:sort [:parameter 0]]]]
        minor-binder (fn [i {:keys [name fields recursive]}]
                       (let [values (mapv #(vector :variable (first %)) fields)
                             hypotheses (mapv #(vector [:ih %] (apply-motive (nth values %))) recursive)
                             value (apply-schema [:app name data-schema []] (into parameter-values values))]
                         [[:minor i] (bind-schema :forall (into fields hypotheses) (apply-motive value))]))
        minors (mapv minor-binder (range) constructors)
        prefix (into (conj parameters motive-binder) minors)
        prefix-values (mapv #(vector :variable (first %)) prefix)
        type (bind-schema :forall (conj prefix [:major application]) (apply-motive [:variable :major]))
        actual-rules (t/list-items store (t/decode decoder "List:RecursorRule" rules))]
    (require-shape! (and (= [0 0] (:scalar ref)) (= [(:key carrier)] (names group))
                         (= [parameters-count 0 1 (count constructors)] (mapv natural [nparams nindices nmotives nminors]))
                         (= (count levels) (count rec-levels)) (= data-levels (subvec levels 1))
                         (= (count levels) (count (set levels))))
                    "unmatched_evidence" "recursor metadata differs from the original family")
    (require-shape! (shapes/matches? store (imports/type-id ref) levels type)
                    "unmatched_evidence" "recursor does not retain the original parameters, motive and minor telescopes")
    (require-shape! (= (count constructors) (count actual-rules))
                    "unmatched_evidence" "recursor computation rules do not cover the original constructors")
    (doseq [[index {:keys [name fields recursive]} id] (map vector (range) constructors actual-rules)]
      (let [actual (t/node store id)
            child #(t/child actual %)
            values (mapv #(vector :variable (first %)) fields)
            calls (mapv #(apply-schema [:app key rec-levels []] (conj prefix-values (nth values %))) recursive)
            rhs (bind-schema :lambda (into prefix fields)
                             (apply-schema [:variable [:minor index]] (into values calls)))]
        (require-shape! (and (= name (t/observe-name store (child 0)))
                             (= (count fields) (.-atom (t/node store (child 1)))))
                        "unmatched_evidence" "recursor rule constructor or field count differs")
        (require-shape! (shapes/matches? store (child 2) levels rhs)
                        "unmatched_evidence" "recursor computation does not use the exact original child fields in order")))
    (names/render key)))


(defn inspect [env {:keys [ref levels natural names] :as view} nparams ctor-names]
  (try
    (let [params (natural nparams)
          ctor-names (names ctor-names)
          remaining (volatile! 100000)]
      (require-shape! (and (<= params 256) (<= (count ctor-names) 256))
                      "unsupported_scope" "original constructor or parameter count exceeds observation budget")
      (require-shape! (and (= (count levels) (count (set levels)))
                           (= (count ctor-names) (count (set ctor-names))))
                      "unmatched_evidence" "duplicate original universe parameters or constructors")
      (let [slots (mapv #(vector :data-parameter %) (range params))
            {:keys [binders expressions result]} (telescope view slots remaining)
            key (:key ref)
            data-levels (mapv #(vector :parameter %) (range 1 (inc (count levels))))
            application (apply-schema [:app key data-levels []] (mapv #(vector :variable %) slots))]
        (require-shape! (data-sort? result)
                        "unsupported_scope" "original family result is outside the supported Type universe shape")
        (require-shape! (not-any? #(some #{key} (obs/expression-names (:store view) % true)) expressions)
                        "unmatched_evidence" "recursive occurrence in a family parameter")
        (let [constructors (mapv #(constructor env ref levels binders application %1 %2 remaining false) (range) ctor-names)]
          (require-shape! (some (comp seq :recursive) constructors)
                          "unmatched_evidence" "recursive family metadata has no exact recursive field")
          {:kind "conditional_construction" :rule rule
           :recursor (recursor! env ref levels binders application constructors)
           :constructor_fields (mapv (fn [{:keys [name fields recursive]}]
                                       {:constructor (names/render name) :field_count (count fields) :recursive_fields recursive}) constructors)
           :pending_contracts pending-contracts})))
    (catch clojure.lang.ExceptionInfo error
      (if-let [classification (::classification (ex-data error))]
        {:kind "construction_obligation" :rule rule :classification classification :reason (.getMessage error)}
        (throw error)))))


(def original-container-layouts
  {"List" {:levels 1 :scalar [1 0 0] :fields [["List.nil" []] ["List.cons" [:first :self]]]}
   "Array" {:levels 1 :scalar [0 0 0] :fields [["Array.mk" [:list]]]}
   "Prod" {:levels 2 :scalar [0 0 0] :fields [["Prod.mk" [:first :second]]]}})


(defn named-key [env text]
  (let [pool (.-names ^purelib.artifacts.typed.Store (get-in env [:context :store]))]
    (names/query pool (names/parse text))))


(defn schema-head [schema]
  (loop [schema schema args ()]
    (case (first schema)
      :apply (recur (second schema) (conj args (nth schema 2)))
      :app {:name (second schema) :levels (nth schema 2) :args (vec args)}
      nil)))


(defn parameter-schema [n] [:parameter (inc n)])

(defn slot [n] [:data-parameter n])

(defn type-sort [level] [:sort [:successor level]])

(defn constant-schema [name levels] [:app name levels []])

(defn datum [name levels args]
  (apply-schema (constant-schema name levels) args))


(defn binder-values [binders]
  (mapv #(vector :variable (first %)) binders))


(defn indexed-recursor!
  [env family {:keys [description universe original-levels elimination parameters indices carrier cases k?]}]
  (let [recursor (named-key env (str (names/render (:key family)) ".rec"))
        {:keys [ref store decoder levels natural names]} (read-reference env (original-ref env family recursor 7))
        [_ group nparams nindices nmotives nminors computation] (:fields ref)
        elimination-level (if (= "Prop" elimination) [:zero] [:parameter 0])
        recursor-universe (cond->> universe (not= "Prop" elimination) (into [elimination-level]))
        parameter-values (binder-values parameters)
        index-values (binder-values indices)
        major (conj indices [:major (apply carrier index-values)])
        motive #(apply-schema [:variable :motive] (conj %1 %2))
        motive-type (bind-schema :forall major [:sort elimination-level])
        cases (mapv (fn [{:keys [constructor fields result children] :as c}]
                      (let [values (binder-values fields)
                            argument (datum constructor universe (into parameter-values values))
                            ;; Pass each original child index and stored field in constructor order.
                            recursion (mapv (fn [{:keys [indices field]}] (conj indices (nth values field))) children)
                            minor-fields (into fields
                                               (map (fn [{:keys [indices field]}]
                                                      [[:ih field] (motive indices (nth values field))]))
                                               children)]
                        (assoc c :values values :recursion recursion
                                 :minor-type (bind-schema :forall minor-fields (motive result argument)))))
                    cases)
        prefix (into (conj parameters [:motive motive-type])
                     (map-indexed (fn [position c] [[:minor position] (:minor-type c)]) cases))
        rec-type (bind-schema :forall (into prefix major) (motive index-values [:variable :major]))
        prefix-values (binder-values prefix)
        rules (t/list-items store (t/decode decoder "List:RecursorRule" computation))]
    (require-shape! (and (= [(if k? 1 0) 0] (:scalar ref)) (= [(:key family)] (names group))
                         (= (count recursor-universe) (count levels) (count (set levels)))
                         (or (nil? original-levels)
                             (= original-levels (if (= "Prop" elimination) levels (subvec levels 1))))
                         (= [(count parameters) (count indices) 1 (count cases)] (mapv natural [nparams nindices nmotives nminors]))
                         (shapes/matches? store (imports/type-id ref) levels rec-type))
                    "unmatched_evidence" (str description " recursor changes its original motive, minors or major input"))
    (require-shape! (= (count cases) (count rules))
                    "unmatched_evidence" (str description " computation rules do not cover the original constructors"))
    (doseq [[position {:keys [constructor fields values recursion]} rule-id] (map vector (range) cases rules)]
      (let [node (t/node store rule-id)
            args (into values (map #(datum recursor recursor-universe (into prefix-values %))) recursion)
            rhs (bind-schema :lambda (into prefix fields) (apply-schema [:variable [:minor position]] args))]
        (require-shape! (and (= constructor (t/observe-name store (t/child node 0)))
                             (= (count fields) (.-atom (t/node store (t/child node 1))))
                             (shapes/matches? store (t/child node 2) levels rhs))
                        "unmatched_evidence" (str description " computation changes a constructor case, stored index or immediate child"))))
    {:recursor (names/render recursor) :index_count (count indices) :elimination elimination
     :constructor_fields (mapv (fn [{:keys [constructor fields children]}]
                                 {:constructor (names/render constructor) :field_count (count fields)
                                  :recursive_fields (mapv :field children)}) cases)}))


(defn inspect-indexed [rule evidence]
  (try
    (assoc (evidence) :kind "conditional_construction" :rule rule)
    (catch clojure.lang.ExceptionInfo error
      (if-let [classification (::classification (ex-data error))]
        {:kind "construction_obligation" :rule rule :classification classification :reason (.getMessage error)}
        (throw error)))))


(defn original-family-recursors [env family members]
  (into []
        (keep (fn [[name candidate]]
                (when (= 7 (:kind candidate))
                  (let [{:keys [names]} (read-reference env candidate)]
                    (when (some members (names (nth (:fields candidate) 1))) name)))))
        (imports/entries (:module family) true)))


(defn- indexed-arguments [family universe parameters index-count application]
  (let [{:keys [name levels args]} (schema-head application)
        count-parameters (count parameters)]
    (when (and (= family name) (= universe levels)
               (= (+ count-parameters index-count) (count args))
               (= (binder-values parameters) (subvec args 0 count-parameters)))
      (subvec args count-parameters))))


(defn- indexed-family-case
  [env family data-levels universe parameters index-count ordinal constructor remaining universe-offset]
  (let [owner (:key family)
        {:keys [ref store levels natural name] :as view} (read-reference env (original-ref env family constructor 6))
        [_ parent cidx nparams nfields] (:fields ref)
        count-fields (natural nfields)
        count-parameters (count parameters)
        indices (partial indexed-arguments owner universe parameters index-count)
        self-occurs? (fn [schema]
                       (some (fn [[form name]]
                               (or (and (= :app form) (= name owner))
                                   (and (= :projection form) (= name (names/render owner)))))
                             (filter vector? (tree-seq vector? seq schema))))]
    (require-shape! (and (= [0] (:scalar ref)) (= owner (name parent)) (= data-levels levels)
                         (= [ordinal count-parameters] (mapv natural [cidx nparams])))
                    "unmatched_evidence" "indexed data constructor changes its original family, parameters or order")
    (require-shape! (<= count-fields 1024) "unsupported_scope" "original indexed constructor exceeds observation budget")
    (let [slots (into (mapv first parameters) (map #(vector :field %) (range count-fields)))
          shape (assoc view :indexed-data? true :universe-offset universe-offset)
          {:keys [binders expressions result]} (telescope shape slots remaining)
          fields (subvec binders count-parameters)
          domains (subvec expressions count-parameters)
          result-indices (indices result)]
      (require-shape! (and (= parameters (subvec binders 0 count-parameters))
                           result-indices (not-any? self-occurs? result-indices))
                      "unmatched_evidence" "indexed data constructor changes its original parameters or result indices")
      {:constructor constructor :fields fields :result result-indices
       :children (into []
                       (keep-indexed
                        (fn [position [_ domain]]
                          (if-let [child-indices (indices domain)]
                            (let [[^purelib.artifacts.typed.Node head] (shapes/application store (nth domains position))]
                              (require-shape! (and (= 4 (.-tag head))
                                                   (= owner (t/observe-name store (t/child head 0))))
                                              "unsupported_scope"
                                              "indexed data requires the original unaliased recursive field")
                              (require-shape! (not-any? self-occurs? child-indices) "unsupported_scope"
                                              "recursive occurrence inside an original child index")
                              {:field position :indices child-indices})
                            (require-shape! (not (some #{owner}
                                                      (obs/expression-names store (nth domains position) true)))
                                            "unsupported_scope"
                                            "recursive occurrence is outside an exact original stored indexed field"))))
                       fields)})))


(defn indexed-family-evidence
  ([env family observation-limit] (indexed-family-evidence env family observation-limit "Sort"))
  ([env family observation-limit elimination]
   (let [owner (:key family)
         {:keys [ref store levels natural names] :as view} (read-reference env (original-ref env family owner 5))
         [_ nparams nindices group constructors nested] (:fields ref)
         count-parameters (natural nparams)
         count-indices (natural nindices)
         ctor-keys (names constructors)
         remaining (volatile! observation-limit)
         prop? (= "Prop" elimination)
         description (if prop? "indexed proof" "indexed data")
         universe-offset (if prop? 0 1)
         universe (mapv #(vector :parameter %) (range universe-offset (+ universe-offset (count levels))))]
     (require-shape! (and (some #{owner} (names group)) (= (count levels) (count (set levels)))
                          (= (count ctor-keys) (count (set ctor-keys))))
                     "unmatched_evidence" (str description " family changes its original carrier or constructors"))
     (require-shape! (and (= [1 0 0] (:scalar ref)) (= [owner] (names group))
                          (zero? (natural nested)) (pos? count-indices)
                          (<= (+ count-parameters count-indices) 256) (<= (count ctor-keys) 256)
                          (or (not prop?) (<= 2 (count ctor-keys))))
                     "unsupported_scope"
                     (str description " needs a safe non-reflexive singleton and a bounded, non-nested telescope"))
     (let [slots (into (mapv slot (range count-parameters)) (map #(vector :data-index %) (range count-indices)))
           shape (assoc view :indexed-data? true :universe-offset universe-offset)
           {:keys [binders expressions result]} (telescope shape slots remaining)
           parameters (subvec binders 0 count-parameters)
           indices (subvec binders count-parameters)
           carrier (fn [& indices] (datum owner universe (into (binder-values parameters) indices)))
           cases (mapv #(indexed-family-case env family levels universe parameters count-indices
                          %1 %2 remaining universe-offset)
                       (range) ctor-keys)]
       (require-shape! (and (if prop? (= [:sort [:zero]] result) (data-sort? result))
                            (some (comp seq :children) cases)
                            (not-any? #(some #{owner} (obs/expression-names store % true)) expressions))
                       "unsupported_scope"
                       (if prop?
                         "indexed proof needs its original Prop result and an exact stored recursive field"
                         "indexed data needs original Type data and an exact stored recursive field"))
       (require-shape! (= [(named-key env (str (names/render owner) ".rec"))]
                          (original-family-recursors env ref #{owner}))
                       "unmatched_evidence" (str description " changes its original recursor inventory"))
       (assoc (indexed-recursor! env family {:description description :universe universe :original-levels levels
                                            :elimination elimination :parameters parameters :indices indices
                                            :carrier carrier :cases cases})
              :pending_contracts (if prop?
                                   ["admitted original parameters, indices and stored nonrecursive premises"
                                    "complete original motive and constructor-case proof dependencies"]
                                   pending-contracts))))))


(defn original-list-membership-instance? [env]
  (let [key (partial named-key env)
        membership (get (:by-name env) (key "List.Mem"))
        {:keys [ref store levels]} (read-reference env (original-ref env membership (key "List.instMembership") 1))
        level [:parameter 0]
        element [:variable :element]
        list-type (datum "List" [level] [element])
        parameters [[:element (type-sort level)]]
        predicate (bind-schema :lambda [[:values list-type] [:item element]]
                               (datum "List.Mem" [level] [element [:variable :item] [:variable :values]]))]
    (and (= [1] (:scalar ref)) (= 1 (count levels))
         (shapes/matches? store (imports/type-id ref) levels
                          (bind-schema :forall parameters (datum "Membership" [level level] [element list-type])))
         (shapes/matches? store (contracts/body-id ref) levels
                          (bind-schema :lambda parameters
                                       (datum "Membership.mk" [level level] [element list-type predicate]))))))


(defn original-indexed-inputs? [env inputs]
  (every? (fn [[name owner kind]]
            (let [key (named-key env name)
                  original (get (:by-name env) key)]
              (and (= owner (get (:owners env) key)) (= kind (:kind original))
                   (identical? (:module original) (get-in env [:state owner :module])))))
          inputs))


(defn indexed-proposition? [{:keys [store ref]} binders]
  ;; Keep existing proof-family rules independent of the Type-only fallback.
  (when (<= binders 128)
    (loop [expr (imports/type-id ref) remaining binders]
      (let [node (shapes/strip-metadata store expr)]
        (if (pos? remaining)
          (when (= 7 (.-tag node)) (recur (t/child node 2) (dec remaining)))
          (and (= 3 (.-tag node)) (= 0 (.-tag (t/node store (t/child node 0))))))))))

