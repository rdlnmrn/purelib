(ns purelib.artifacts.recursive-children
  "Original recursive child positions, checked domain evidence and remaining obligations."
  (:require [purelib.artifacts.bytes :as b]
            [purelib.artifacts.child-enumeration :as enumeration]
            [purelib.artifacts.contracts :as contracts]
            [purelib.artifacts.expression-shapes :as shapes]
            [purelib.artifacts.names :as names]
            [purelib.artifacts.observations :as obs]
            [purelib.artifacts.render :as render]
            [purelib.artifacts.structural-fields :as structural]
            [purelib.artifacts.typed :as t])
  (:import [java.util HashMap LinkedHashMap]))

(set! *warn-on-reflection* true)

(defn- constant [store ^purelib.artifacts.typed.Node node]
  (when (= 4 (.-tag node))
    (t/observe-name store (t/child node 0))))

(defn- head-constant [store expr]
  (let [node (shapes/strip-metadata store expr)]
    (if (= 5 (.-tag node))
      (recur store (t/child node 0))
      (constant store node))))

(defn- named-field [decoder ptr]
  (t/observe-name (.-store ^purelib.artifacts.typed.Decoder decoder) (t/decode decoder "Name" ptr)))

(defn- retained-decoder ^purelib.artifacts.typed.Decoder [pool ref]
  (t/decoder (.-parts ^purelib.artifacts.typed.Decoder (:decoder ref)) (t/store pool)))

(defn- constructor-fields [store type params fields owner]
  (loop [position (- params) expr type domains []]
    (if (= position fields)
      (do (b/require! (= owner (head-constant store expr))
                      "constructor telescope does not end at its inductive owner")
          domains)
      (let [binder (shapes/strip-metadata store expr)]
        (b/require! (= 7 (.-tag binder)) "incomplete retained constructor telescope")
        (recur (inc position) (t/child binder 2)
               (cond-> domains (<= 0 position) (conj (t/child binder 1))))))))

(defn- child-telescope [store field]
  (loop [expr field domains []]
    (let [node (shapes/strip-metadata store expr)]
      (if (= 7 (.-tag node))
        (recur (t/child node 2) (conj domains (t/child node 1)))
        {:domains domains :result (head-constant store expr)}))))

(defn- alias-reader [^LinkedHashMap declarations pool]
  (let [^HashMap aliases (HashMap.)]
    (fn [name]
      (when-not (.containsKey aliases name)
        (let [ref (.get declarations name)]
          (if (and (= 1 (:kind ref)) (= [1] (:scalar ref)))
            (let [decoder (retained-decoder pool ref)
                  store (.-store decoder)]
              (.put aliases name [store (t/decode decoder "Expr" (nth (:fields ref) 1)) ()]))
            (.put aliases name (when (#{1 3} (:kind ref)) :opaque)))))
      (.get aliases name))))

;; An expression view carries its original decoder store and captured binders.
;; An unknown local binder occupies its original slot with no replacement.
(defn- expression-view [[store _ bindings] expr]
  [store expr bindings])

(defn- bind-view [[store _ bindings] body value]
  [store body (cons value bindings)])

(defn- view-node ^purelib.artifacts.typed.Node [[store expr]]
  (shapes/strip-metadata store expr))

(defn- bound-value [[store _ bindings] ^purelib.artifacts.typed.Node node]
  (nth bindings (.-atom (t/node store (t/child node 0))) nil))

(defn- captured-view [start]
  (loop [view start]
    (let [node (view-node view)]
      (if-some [value (when (zero? (.-tag node)) (bound-value view node))]
        (recur value)
        view))))

(defn- observe-head [start alias! tick!]
  (loop [view start args () aliases [] reduced? false]
    (if-not (tick!)
      {:unresolved "recursive child type observation budget exhausted"}
      (let [view (captured-view view) node (view-node view) tag (.-tag node)
            name (constant (first view) node)
            alias (when name (alias! name))]
        (cond
          (= tag 5) (recur (expression-view view (t/child node 0))
                           (conj args (expression-view view (t/child node 1))) aliases reduced?)
          (and (= tag 6) (seq args)) (recur (bind-view view (t/child node 2) (first args))
                                           (next args) aliases true)
          (= tag 8) (recur (bind-view view (t/child node 3) (expression-view view (t/child node 2)))
                           args aliases true)
          (= :opaque alias) {:unresolved "opaque or unsafe recursive child type needs admission" :aliases (conj aliases name)}
          alias (recur alias args (conj aliases name) true)
          :else {:view view :node node :args (vec args) :name name :aliases aliases :reduced? reduced?})))))

(defn- mentions-member? [members view]
  ;; The nominal group is new to its constructor. An earlier container can
  ;; receive any of these types only through its instantiated parameter views.
  (loop [pending [view] seen #{}]
    (when-some [next (peek pending)]
      (let [view (captured-view next) node (view-node view) name (constant (first view) node)
            child #(expression-view view (t/child node %))]
        (cond
          (contains? members name) true
          (contains? seen view) (recur (pop pending) seen)
          :else (recur (into (pop pending)
                             (case (.-tag node)
                               5 [(child 0) (child 1)]
                               (6 7) [(child 1) (bind-view view (t/child node 2) nil)]
                               8 [(bind-view view (t/child node 3) (child 2))]
                               11 [(child 2)]
                               []))
                       (conj seen view)))))))

(defn- list-names [^purelib.artifacts.typed.Decoder decoder ptr]
  (let [store (.-store decoder)]
    (mapv #(t/observe-name store %) (t/list-items store (t/decode decoder "List:Name" ptr)))))

(defn- container-fields [^LinkedHashMap declarations pool container parameters constructors]
  (mapcat
   (fn [constructor]
     (let [ref (.get declarations constructor)]
       (b/require! (= 6 (:kind ref)) "missing original nested container constructor")
       (let [decoder (retained-decoder pool ref)
             store (.-store decoder)
             [_ owner _ params fields] (:fields ref)
             params (t/integer-value decoder params false)
             fields (t/integer-value decoder fields false)
             type (t/decode decoder "Expr" (nth (:base ref) 2))]
         (b/require! (and (= container (named-field decoder owner)) (= params (count parameters)))
                     "nested container constructor parameter mismatch")
         (mapv (fn [position domain]
                 {:field position :constructor constructor
                  :view [store domain (into (reverse parameters) (repeat position nil))]})
               (range fields) (constructor-fields store type params fields container)))))
   constructors))

(defn- container-children
  [^LinkedHashMap declarations pool members name args]
  (let [ref (.get declarations name)]
    (when (= 5 (:kind ref))
      (let [decoder (retained-decoder pool ref)
            [_ param-count index-count _ constructors] (:fields ref)
            params (t/integer-value decoder param-count false)
            indices (t/integer-value decoder index-count false)
            parameters (mapv captured-view (take params args))]
        (when (and (= (+ params indices) (count args))
                   (some (partial mentions-member? members) parameters))
          (if (zero? indices)
            {:instance [name parameters]
             :fields (container-fields declarations pool name parameters (list-names decoder constructors))}
            {:indexed-container {:carrier (names/render name) :index_count indices}}))))))

(defn- viewed-nat-aliases [{:keys [name args aliases]} nat]
  (when (and nat (= nat name) (empty? args))
    (mapv names/render (conj aliases name))))

(defn- observation-budget []
  (let [remaining (volatile! 4096)]
    #(pos? (vswap! remaining dec))))

(defn- path-findings
  [store field position owner members nested? declarations pool nat alias!]
  (let [tick! (observation-budget)
        root [store field ()]
        source {:field position :inductive (names/render owner)}]
    (when (some members (obs/expression-names store field false))
      (loop [pending [{:view root :domains [] :aliases [] :path [] :instances #{}}]
             out []]
        (if-let [{:keys [view domains aliases path instances reduced?]} (peek pending)]
          (let [pending (pop pending)
                observed (observe-head view alias! tick!)
                {:keys [name args node unresolved]} observed
                aliases (into aliases (:aliases observed))
                reduced? (or reduced? (:reduced? observed))
                source (cond-> (assoc source :dimensions (count domains))
                         reduced? (assoc :result_reduced true)
                         (seq aliases) (assoc :result_aliases (mapv names/render aliases))
                         (seq path) (assoc :nested_path path))
                unknown (fn [reason] (assoc source :kind "construction_obligation"
                                             :rule "recursive-child-shape-v1" :reason reason
                                             :retained_original_coverage false))]
            (cond
              unresolved
              (if (tick!)
                (recur pending (conj out (unknown unresolved)))
                (conj out (unknown unresolved)))

              (contains? members name)
              (if (or reduced? (seq path))
                (let [source (assoc source :child (names/render name))
                      nat-aliases (when (= 1 (count domains))
                                    (viewed-nat-aliases (observe-head (first domains) alias! tick!) nat))
                      finding (cond
                                nat-aliases
                                (assoc source :rule (if (seq path) "nested-nat-recursive-child-exclusion-v1"
                                                       "direct-nat-recursive-child-exclusion-v1")
                                       :reason "recursive constructor field has an unrestricted natural index"
                                       :domain_aliases nat-aliases)

                                (seq path)
                                (assoc source :kind "construction_obligation"
                                       :rule "nested-recursive-child-whole-construction-v1"
                                       :reason "stored nested recursive child needs an admitted finite whole construction"
                                       :retained_original_coverage false)

                                :else
                                (assoc source :kind "construction_obligation"
                                       :rule "aliased-recursive-child-whole-construction-v1"
                                       :reason "reduced recursive child type needs checked original coverage and whole-construction evidence"
                                       :retained_original_coverage false))]
                  (recur pending (conj out finding)))
                (recur pending out))

              (= 7 (.-tag ^purelib.artifacts.typed.Node node))
              (let [view (:view observed)]
                (recur (conj pending {:view (bind-view view (t/child node 2) nil)
                                      :domains (conj domains (expression-view view (t/child node 1)))
                                      :aliases aliases :reduced? reduced? :path path :instances instances})
                       out))

              :else
              (if-let [{:keys [instance fields indexed-container]}
                       (when (and nested? name (seq args))
                         (container-children declarations pool members name args))]
                (cond
                  indexed-container
                  (recur pending (conj out (assoc source :kind "construction_obligation"
                                                  :rule "indexed-nested-recursive-child-v1"
                                                  :reason "indexed nested carrier requires matching original result indices"
                                                  :retained_original_coverage false
                                                  :indexed_container indexed-container)))

                  (contains? instances instance)
                  (recur pending out)

                  :else
                  (recur (into pending
                               (comp (filter #(mentions-member? members (:view %)))
                                     (map (fn [{:keys [view constructor field]}]
                                            {:view view :domains domains :aliases aliases :reduced? reduced?
                                             :path (conj path {:carrier (names/render name)
                                                               :constructor (names/render constructor) :field field})
                                             :instances (conj instances instance)})))
                               fields)
                         out))
                (recur pending
                       (cond-> out
                         (or (= 11 (.-tag ^purelib.artifacts.typed.Node node))
                             (some (partial mentions-member? members) args))
                         (conj (unknown "retained recursive type occurrence needs a checked result or stored-field shape")))))))
          (distinct out))))))

(def ^:private nat-shape [:app "Nat" [] []])
(def ^:private fin-shape [:forall nil nat-shape [:sort [:successor [:zero]]]])
(def ^:private fin-constructor-shape
  (let [lt [:app "LT.lt" [[:zero]]
            [nat-shape [:app "instLTNat" [] []] [:bound 0] [:bound 1]]]]
    [:forall nil nat-shape
     [:forall nil nat-shape
      [:forall nil lt [:app "Fin" [] [[:bound 2]]]]]]))

(defn- original-fin-record [env pool text kind scalar shape]
  (let [name (names/query pool (names/parse text))
        ref (.get ^LinkedHashMap (:by-name env) name)]
    (when (and (= kind (:kind ref)) (= scalar (:scalar ref))
               (= "Init.Prelude" (.get ^HashMap (:owners env) name))
               (identical? (:module ref) (get-in env [:state "Init.Prelude" :module])))
      (let [store (t/store pool)
            parts (.-parts ^purelib.artifacts.typed.Decoder (:decoder ref))
            decoder (t/decoder parts store)
            [_ parameters type] (:base ref)]
        (when (and (empty? (t/list-items store (t/decode decoder "List:Name" parameters)))
                   (shapes/matches? store (t/decode decoder "Expr" type) [] shape))
          {:decoder decoder :store store :fields (:fields ref)})))))

(defn- original-fin? [env pool fin]
  (when-let [{:keys [decoder store fields]}
             (original-fin-record env pool "Fin" 5 [0 0 0] fin-shape)]
    (let [[_ params indices members ctors nested] fields
          name-list #(mapv (partial t/observe-name store)
                           (t/list-items store (t/decode decoder "List:Name" %)))
          constructors (name-list ctors)
          name-mk (names/query pool (names/parse "Fin.mk"))]
      (and (= [1 0 0] (mapv #(t/integer-value decoder % false) [params indices nested]))
           (= [fin] (name-list members)) (= [name-mk] constructors)
           (when-let [{:keys [decoder fields]}
                      (original-fin-record env pool "Fin.mk" 6 [0] fin-constructor-shape)]
             (let [[_ parent ordinal params stored] fields]
               (and (= fin (named-field decoder parent))
                    (= [0 1 2]
                       (mapv #(t/integer-value decoder % false) [ordinal params stored])))))))))

(defn- fin-coverage-reader [env pool]
  (let [fin (names/query pool (names/parse "Fin"))
        checked (delay (original-fin? env pool fin))]
    (fn [store original-domain original-depth]
      (let [[^purelib.artifacts.typed.Node head args] (shapes/application store original-domain)]
        (when (and (some? fin) (= fin (constant store head)) (= 1 (count args))
                   (empty? (t/list-items store (t/child head 1))) @checked)
          {:domain "Fin"
           :constructor_prefix_binders original-depth
           :bound_expression (contracts/expression (render/renderer store) (first args))})))))

(defn- retained-data-sort? [store expr]
  (let [node (shapes/strip-metadata store expr)]
    (case (.-tag node)
      7 (recur store (t/child node 2))
      3 (= 1 (.-tag (t/node store (t/child node 0))))
      false)))

(defn- child-finding
  [store telescope params position owner members nat alias! checked-fin checked-enumeration data-sort?]
  (let [{:keys [domains result]} (child-telescope store (nth telescope position))]
    (when (and (seq domains) (contains? members result))
      (let [direct? (= 1 (count domains))
            domain (first domains)
            aliases (when direct?
                      (viewed-nat-aliases (observe-head [store domain ()] alias! (observation-budget)) nat))
            fin-coverage (when-not aliases
                           (into [] (keep-indexed (fn [dimension domain]
                                                   (when-let [matched (checked-fin store domain (+ params position dimension))]
                                                     (assoc matched :dimension dimension))))
                                 domains))
            source {:field position :inductive (names/render owner) :child (names/render result)
                    :dimensions (count domains)}]
        (cond
          aliases
          (assoc source :rule "direct-nat-recursive-child-exclusion-v1"
                 :reason "recursive constructor field has an unrestricted natural index"
                 :domain_aliases aliases)

          (and direct? (seq fin-coverage))
          (assoc source :kind "construction_obligation" :rule "fin-recursive-child-whole-construction-v1"
                 :reason "checked original Fin bound requires finite whole-construction evidence"
                 :retained_original_coverage true :fin_domains fin-coverage)

          direct?
          (let [evidence (when @data-sort? (checked-enumeration store telescope params position domain))]
            (if (:retained_original_coverage evidence)
              (merge source evidence
                     {:kind "construction_obligation" :rule "enumerated-recursive-child-whole-construction-v1"
                      :reason "checked original index coverage requires finite whole-construction evidence"})
              (merge source {:kind "construction_obligation" :rule "direct-recursive-child-enumeration-v1"
                             :reason "recursive child domain lacks a checked original index enumeration and exhaustive coverage"
                             :retained_original_coverage false}
                     evidence)))

          :else
          (cond-> (assoc source :kind "construction_obligation" :rule "curried-recursive-child-enumeration-v1"
                         :reason "curried recursive child domains require joint or iterated original index coverage"
                         :retained_original_coverage false)
            (seq fin-coverage) (assoc :fin_domains fin-coverage)))))))

(defn- nested-stored-field? [{:keys [rule dimensions result_reduced]}]
  (and (= "nested-recursive-child-whole-construction-v1" rule)
       (zero? dimensions) (not result_reduced)))

(defn- with-whole-construction [assessment constructor finding]
  (if-not (and assessment (nested-stored-field? finding))
    finding
    (if (= "conditional_construction" (:kind assessment))
      (when-not (some (fn [{:keys [constructor_id recursive_fields]}]
                        (and (= constructor constructor_id) (some #{(:field finding)} recursive_fields)))
                      (:constructor_fields assessment))
        finding)
      (assoc finding :whole_construction (select-keys assessment [:classification :reason])))))

(defn reader
  "Read original direct, aliased and nested recursive constructor positions.

  Direct Fin bounds and checked lists retain original coverage. Transparent
  reduction and instantiated stored fields locate additional recursive
  positions. Checked stored-field recursors establish whole-construction
  evidence for the corresponding positions. Recursive fields with one
  unrestricted Nat domain are excluded."
  [env]
  (let [^LinkedHashMap declarations (:by-name env)
        pool (.-names ^purelib.artifacts.typed.Store (get-in env [:context :store]))
        nat (names/query pool (names/parse "Nat"))
        alias! (alias-reader declarations pool)
        checked-fin (fin-coverage-reader env pool)
        checked-enumeration (enumeration/reader env pool)
        structural-reader (structural/reader env)
        ^HashMap constructors (HashMap.)
        ^HashMap assessments (HashMap.)]
    (letfn [(whole-construction [ref]
              (let [name (:key ref)]
                (when-not (.containsKey assessments name)
                  (.put assessments name
                        (when-not (and (= nat name) (= "Init.Prelude" (get (:owners env) name)))
                          (first (structural-reader ref)))))
                (.get assessments name)))
            (read-constructor [ref]
              (let [decoder (retained-decoder pool ref)
                    store (.-store decoder)
                    [_ owner _ num-params num-fields] (:fields ref)
                    parent-name (named-field decoder owner)
                    parent (.get declarations parent-name)]
                (b/require! (= 5 (:kind parent)) (str "missing inductive owner: " (names/render parent-name)))
                (when (= 1 (first (:scalar parent)))
                  (let [group-decoder (t/decoder (.-parts ^purelib.artifacts.typed.Decoder (:decoder parent)) store)
                        members (set (list-names group-decoder (nth (:fields parent) 3)))
                        nested? (pos? (t/integer-value group-decoder (nth (:fields parent) 5) false))
                        params (t/integer-value decoder num-params false)
                        fields (t/integer-value decoder num-fields false)
                        type (t/decode decoder "Expr" (nth (:base ref) 2))
                        data-sort? (delay (retained-data-sort? store (t/decode group-decoder "Expr" (nth (:base parent) 2))))]
                    (b/require! (contains? members parent-name) "mutual group is missing the constructor owner")
                    (let [telescope (constructor-fields store type params fields parent-name)
                          observed (into []
                                         (mapcat (fn [position]
                                                   (if-let [direct (child-finding store telescope params position parent-name members nat alias!
                                                                                  checked-fin checked-enumeration data-sort?)]
                                                     [direct]
                                                     (path-findings store (nth telescope position) position parent-name members nested? declarations pool nat alias!))))
                                         (range fields))]
                      (if (some nested-stored-field? observed)
                        (let [assessment (whole-construction parent)
                              constructor (names/encode (:key ref))]
                          (into [] (keep #(with-whole-construction assessment constructor %)) observed))
                        observed))))))
            (constructor-findings [ref]
              (let [name (:key ref)]
                (when-not (.containsKey constructors name)
                  (.put constructors name (read-constructor ref)))
                (.get constructors name)))
            (unattributed-nested [ref]
              (let [decoder (retained-decoder pool ref)
                    [_ _ _ group _ nested] (:fields ref)
                    auxiliaries (t/integer-value decoder nested false)]
                (when (pos? auxiliaries)
                  (let [members (list-names decoder group)]
                    (when (and (= (:key ref) (first members))
                               (not-any? (fn [name]
                                           (let [member (.get declarations name)]
                                             (b/require! (= 5 (:kind member)) "missing original mutual inductive member")
                                             (some (fn [name]
                                                     (let [constructor (.get declarations name)]
                                                       (b/require! (= 6 (:kind constructor)) "missing original nested inductive constructor")
                                                       (some #(or (:nested_path %) (:indexed_container %))
                                                             (constructor-findings constructor))))
                                                   (list-names (retained-decoder pool member) (nth (:fields member) 4)))))
                                         members))
                      [{:kind "construction_obligation" :rule "nested-recursive-carrier-v1"
                        :inductive (names/render (:key ref)) :mutual_group (mapv names/render members)
                        :nested_auxiliaries auxiliaries
                        :reason "kernel nested auxiliaries need a checked finite whole-construction rule"}])))))]
      (fn [ref]
        (case (int (:kind ref))
          5 (let [{:keys [kind rule] :as assessment} (whole-construction ref)]
              (cond
                (= "conditional_construction" kind) [assessment]
                (#{"structural-direct-family-v1" "structural-indexed-stored-family-v1"
                   "structural-indexed-stored-proof-family-v1"
                   "structural-indexed-natural-order-proof-v1"
                   "structural-indexed-list-membership-proof-v1" "structural-indexed-list-permutation-proof-v1"
                   "structural-indexed-list-pairwise-proof-v1" "structural-indexed-permutation-obstruction-v1"
                   "structural-indexed-vector-spine-v1"
                   "structural-indexed-dependent-vector-spine-v1" "structural-indexed-list-path-v1"
                   "structural-indexed-interval-chain-proof-v1" "structural-indexed-polynomial-scan-receipt-v1"
                   "structural-indexed-rational-box-tree-v1"
                   "structural-indexed-integral-cut-tree-v1" "structural-indexed-conforming-cut-tree-v1"
                   "structural-indexed-corner-refinement-v1" "structural-indexed-dual-face-walk-v1"
                   "structural-indexed-sewing-history-v1" "structural-indexed-recovery-iteration-v1"
                   "structural-indexed-recovery-bank-iteration-v1"
                   "structural-indexed-recovery-sequence-v1" "structural-indexed-recovery-bank-sequence-v1"
                   "structural-indexed-pair-vertex-join-proof-v1"
                   "structural-indexed-hermitian-gap-homotopy-v1"
                   "structural-indexed-invalid-dual-replay-v1"
                   "structural-indexed-word-cancellation-v1" "structural-indexed-query-history-chain-v1"
                   "structural-indexed-recursive-dense-polynomial-v1" "structural-stored-machine-syntax-v1"} rule) [assessment]
                :else (unattributed-nested ref)))
          6 (constructor-findings ref)
          nil)))))
