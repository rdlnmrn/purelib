(ns purelib.artifacts.structural-fields.data
  "Logical admission for core data, list, vector, polynomial, query, and machine structural-field families."
  (:require [purelib.artifacts.child-enumeration :as enumeration]
            [purelib.artifacts.contracts :as contracts]
            [purelib.artifacts.expression-shapes :as shapes]
            [purelib.artifacts.imports :as imports]
            [purelib.artifacts.names :as names]
            [purelib.artifacts.structural-fields.core :as core]
            [purelib.artifacts.structural-fields.nested :as nested]
            [purelib.artifacts.typed :as t]))

(set! *warn-on-reflection* true)

(def natural-order-rule "structural-indexed-natural-order-proof-v1")

(def list-membership-rule "structural-indexed-list-membership-proof-v1")

(def list-pairwise-rule "structural-indexed-list-pairwise-proof-v1")

(def list-permutation-rule "structural-indexed-list-permutation-proof-v1")

(def permutation-obstruction-module "Purelib.Data.List.Permutation")

(def permutation-obstruction-rule "structural-indexed-permutation-obstruction-v1")


(def polynomial-module "Purelib.Polynomial.RecursiveDense.Rational.Basic")

(def mutual-polynomial-rule "structural-indexed-recursive-dense-polynomial-v1")


(def ^:private machine-module "Purelib.Computation.Machine.Syntax")

(def machine-rule "structural-stored-machine-syntax-v1")


(def vector-rule "structural-indexed-vector-spine-v1")

(def dependent-vector-rule "structural-indexed-dependent-vector-spine-v1")

(def list-path-rule "structural-indexed-list-path-v1")

(def interval-family "Purelib.Integration.Partition.Interval")

(def interval-module "Purelib.Data.Rat.Interval.Partition")

(def interval-chain-rule "structural-indexed-interval-chain-proof-v1")

(def polynomial-scan-module "Purelib.Polynomial.Dense.Rational.Nonzero.Search.List")

(def polynomial-scan-rule "structural-indexed-polynomial-scan-receipt-v1")

(def word-cancellation-module "Purelib.Topology.Surface.Word.ZeroReduction")

(def word-cancellation-rule "structural-indexed-word-cancellation-v1")

(def query-history-module "Purelib.Computation.Query.History")

(def query-chain-rule "structural-indexed-query-history-chain-v1")


(defn natural-order-evidence [env family]
  (let [owner (:key family)
        ref-key (partial core/named-key env)
        {:keys [ref store levels natural names]} (core/read-reference env (core/original-ref env family owner 5))
        [_ nparams nindices group constructors nested] (:fields ref)
        refl (ref-key "Nat.le.refl")
        step (ref-key "Nat.le.step")
        nat (core/constant-schema (:key (core/original-ref env family (ref-key "Nat") 5)) [])
        succ (:key (core/original-ref env family (ref-key "Nat.succ") 6))
        src [:variable :source]
        pred [:variable :predecessor]
        params [[:source nat]]
        carrier #(core/datum owner [] [src %])
        cases [{:constructor refl :fields [] :result [src]}
               {:constructor step :fields [[:predecessor nat] [:subproof (carrier pred)]]
                :result [(core/datum succ [] [pred])] :children [{:indices [pred] :field 1}]}]]
    (core/require-shape! (and (= "Init.Prelude" (get (:owners env) owner)) (= [1 0 0] (:scalar ref))
                         (empty? levels) (= [1 1 0] (mapv natural [nparams nindices nested]))
                         (= [owner] (names group)) (= [refl step] (names constructors))
                         (shapes/matches? store (imports/type-id ref) levels
                                          (core/bind-schema :forall (conj params [:index nat]) [:sort [:zero]])))
                    "unmatched_evidence" "natural order changes its original indexed Prop family")
    (doseq [[ordinal {:keys [constructor fields result]}] (map-indexed vector cases)]
      (let [{:keys [ref store levels natural name]} (core/read-reference env (core/original-ref env family constructor 6))
            [_ parent index nparams nfields] (:fields ref)]
        (core/require-shape! (and (= [0] (:scalar ref)) (= owner (name parent)) (empty? levels)
                             (= [ordinal 1 (count fields)] (mapv natural [index nparams nfields]))
                             (shapes/matches? store (imports/type-id ref) levels
                                              (core/bind-schema :forall (into params fields) (apply carrier result))))
                        "unmatched_evidence" "natural order constructor changes the original fields or result index")))
    (assoc (core/indexed-recursor! env family {:description "natural order" :universe [] :elimination "Prop"
                                       :parameters params :indices [[:index nat]] :carrier carrier :cases cases})
           :pending_contracts ["admitted original natural inputs and motive instances"
                               "complete actual constructor-case proof dependencies"])))


(defn equality-evidence [env family]
  (let [key (:key family)
        hetero? (= key (core/named-key env "HEq"))
        ctor (core/named-key env (if hetero? "HEq.refl" "Eq.refl"))
        {:keys [ref store levels natural names]} (core/read-reference env (core/original-ref env family key 5))
        [_ params indices group constructors nested] (:fields ref)
        shape (fn [level]
                (let [source [:variable :source-type]
                      left [:variable :left]
                      type [:sort level]
                      parameters [[:source-type type] [:left source]]
                      targets (if hetero?
                                [[:target-type type] [:right [:variable :target-type]]]
                                [[:right source]])]
                  {:parameters parameters :indices targets
                   :carrier (fn [& suffix] (core/datum key [level] (into [source left] suffix)))
                   :refl-indices (if hetero? [source left] [left])}))
        data (shape [:parameter 0])
        rec (shape [:parameter 1])
        refl (core/read-reference env (core/original-ref env family ctor 6))
        [_ parent ordinal cparams fields] (:fields (:ref refl))]
    (core/require-shape! (and (= "Init.Prelude" (get (:owners env) key))
                         (= [0 0 0] (:scalar ref)) (= 1 (count levels))
                         (= [2 (count (:indices data)) 0] (mapv natural [params indices nested]))
                         (= [key] (names group)) (= [ctor] (names constructors))
                         (shapes/matches? store (imports/type-id ref) levels
                                          (core/bind-schema :forall (into (:parameters data) (:indices data)) [:sort [:zero]])))
                    "unmatched_evidence" "equality changes the original endpoint indices or reflexive family")
    (core/require-shape! (and (= [0] (:scalar (:ref refl))) (= key ((:name refl) parent)) (= levels (:levels refl))
                         (= [0 2 0] (mapv (:natural refl) [ordinal cparams fields]))
                         (shapes/matches? (:store refl) (imports/type-id (:ref refl)) (:levels refl)
                                          (core/bind-schema :forall (:parameters data)
                                                       (apply (:carrier data) (:refl-indices data)))))
                    "unmatched_evidence" "equality constructor changes the original reflexive indices")
    (assoc (core/indexed-recursor! env family {:description "original equality" :universe [[:parameter 1]]
                                         :original-levels levels :elimination "Sort" :k? true
                                         :parameters (:parameters rec) :indices (:indices rec) :carrier (:carrier rec)
                                         :cases [{:constructor ctor :fields [] :result (:refl-indices rec)}]})
           :kernel_k_reduction true
           :pending_contracts ["admitted original endpoint types, proof and supplied motive instance"])))


(defn list-membership-evidence [env family]
  (let [pool (.-names ^purelib.artifacts.typed.Store (get-in env [:context :store]))
        owner (:key (core/original-ref env family (:key family) 5))]
    (core/require-shape! (enumeration/original-membership? env pool)
                    "unmatched_evidence" "list membership changes its original Prop family or constructor indices")
    (let [ref-key (partial core/named-key env)
          level [:parameter 0]
          universe [level]
          element [:variable :element]
          member [:variable :member]
          tail [:variable :tail]
          index-type (core/datum (ref-key "List") universe [element])
          carrier #(core/datum owner universe [element member %])
          cons #(core/datum (ref-key "List.cons") universe [element %1 tail])
          head-ctor (:key (core/original-ref env family (ref-key "List.Mem.head") 6))
          tail-ctor (:key (core/original-ref env family (ref-key "List.Mem.tail") 6))
          params [[:element (core/type-sort level)] [:member element]]
          cases [{:constructor head-ctor :fields [[:tail index-type]] :result [(cons member)]}
                 {:constructor tail-ctor :fields [[:head element] [:tail index-type] [:subproof (carrier tail)]]
                  :result [(cons [:variable :head])] :children [{:indices [tail] :field 2}]}]]
      (assoc (core/indexed-recursor! env family {:description "list membership" :universe universe :elimination "Prop"
                                       :parameters params :indices [[:index index-type]] :carrier carrier :cases cases})
             :pending_contracts ["admitted original list and element instances"
                                 "complete actual motive and constructor-case proof dependencies"]))))


(defn list-permutation-evidence [env family]
  (let [owner (:key family)
        {:keys [ref store levels natural names]} (core/read-reference env (core/original-ref env family owner 5))
        [_ nparams nindices group constructors nested] (:fields ref)
        pool (.-names ^purelib.artifacts.typed.Store (get-in env [:context :store]))
        source-levels levels
        universe [[:parameter 0]]
        element [:variable :element]
        list-type (core/datum "List" universe [element])
        nil-list (core/datum "List.nil" universe [element])
        cons (fn [head tail] (core/datum "List.cons" universe [element head tail]))
        carrier (fn [left right] (core/datum owner universe [element left right]))
        parameters [[:element (core/type-sort (first universe))]]
        indices [[:source list-type] [:target list-type]]
        left [:variable :left]
        middle [:variable :middle]
        right [:variable :right]
        head [:variable :head]
        next [:variable :next]
        tail [:variable :tail]
        [nil-ctor cons-ctor swap-ctor trans-ctor :as constructor-keys]
        (mapv #(core/named-key env (str "List.Perm." %)) ["nil" "cons" "swap" "trans"])
        cases [{:constructor nil-ctor :fields [] :result [nil-list nil-list]}
               {:constructor cons-ctor
                :fields [[:head element] [:left list-type] [:right list-type] [:subproof (carrier left right)]]
                :result [(cons head left) (cons head right)]
                :children [{:indices [left right] :field 3}]}
               {:constructor swap-ctor :fields [[:head element] [:next element] [:tail list-type]]
                :result [(cons next (cons head tail)) (cons head (cons next tail))]}
               {:constructor trans-ctor
                :fields [[:left list-type] [:middle list-type] [:right list-type]
                         [:first-proof (carrier left middle)] [:second-proof (carrier middle right)]]
                :result [left right]
                :children [{:indices [left middle] :field 3} {:indices [middle right] :field 4}]}]]
    (core/require-shape! (and (= "Init.Data.List.Basic" (get (:owners env) owner))
                         (enumeration/original-list? env pool)
                         (= [1 0 0] (:scalar ref)) (= 1 (count levels))
                         (= [1 2 0] (mapv natural [nparams nindices nested]))
                         (= [owner] (names group)) (= constructor-keys (names constructors))
                         (shapes/matches? store (imports/type-id ref) levels
                                          (core/bind-schema :forall (into parameters indices) [:sort [:zero]])))
                    "unmatched_evidence" "list permutation changes its original indexed Prop family")
    (doseq [[ordinal {:keys [constructor fields result]}] (map-indexed vector cases)]
      (let [{:keys [ref store levels natural name]} (core/read-reference env (core/original-ref env family constructor 6))
            [_ parent index nparams nfields] (:fields ref)]
        (core/require-shape! (and (= [0] (:scalar ref)) (= owner (name parent)) (= source-levels levels)
                             (= [ordinal 1 (count fields)] (mapv natural [index nparams nfields]))
                             (shapes/matches? store (imports/type-id ref) levels
                                              (core/bind-schema :forall (into parameters fields) (apply carrier result))))
                        "unmatched_evidence" "list permutation constructor changes its original endpoints or stored proof")))
    (core/require-shape! (= [(core/named-key env "List.Perm.rec")] (core/original-family-recursors env ref #{owner}))
                    "unmatched_evidence" "list permutation changes its original recursor inventory")
    (assoc (core/indexed-recursor! env family {:description "list permutation" :universe universe
                                       :original-levels source-levels :elimination "Prop"
                                       :parameters parameters :indices indices :carrier carrier :cases cases})
           :pending_contracts ["admitted original list and element instances"
                               "complete actual motive and constructor-case proof dependencies"])))


(defn interval-chain-evidence [env family]
  (let [owner (:key family)
        key (partial core/named-key env)
        member #(key (str (names/render owner) "." %))
        {:keys [ref store levels natural names]} (core/read-reference env (core/original-ref env family owner 5))
        [_ nparams nindices group constructors nested] (:fields ref)
        pool (.-names ^purelib.artifacts.typed.Store (get-in env [:context :store]))
        interval (core/constant-schema (:key (core/original-ref env family (key interval-family) 5)) [])
        interval-mk (:key (core/original-ref env family (key (str interval-family ".mk")) 6))
        rational (core/constant-schema "Purelib.Data.Rat.Fraction.Rational" [])
        intervals (core/datum "List" [[:zero]] [interval])
        carrier (fn [start finish cells] (core/datum owner [] [start finish cells]))
        indices [[:start rational] [:finish rational] [:intervals intervals]]
        point [:variable :point]
        start [:variable :start]
        middle [:variable :middle]
        finish [:variable :finish]
        tail [:variable :tail]
        nil-ctor (member "nil")
        cons-ctor (member "cons")
        cases [{:constructor nil-ctor :fields [[:point rational]]
                :result [point point (core/datum "List.nil" [[:zero]] [interval])]}
               {:constructor cons-ctor
                :fields [[:start rational] [:middle rational] [:finish rational] [:tail intervals]
                         [:rest (carrier middle finish tail)]]
                :result [start finish (core/datum "List.cons" [[:zero]]
                                         [interval (core/datum interval-mk [] [start middle]) tail])]
                :children [{:indices [middle finish tail] :field 4}]}]]
    (core/require-shape! (and (= interval-module (get (:owners env) owner))
                         (enumeration/original-list? env pool)
                         (= [1 0 0] (:scalar ref)) (empty? levels)
                         (= [0 3 0] (mapv natural [nparams nindices nested]))
                         (= [owner] (names group)) (= [nil-ctor cons-ctor] (names constructors))
                         (shapes/matches? store (imports/type-id ref) levels
                                          (core/bind-schema :forall indices [:sort [:zero]])))
                    "unmatched_evidence" "interval chain changes its original endpoints, list or Prop result")
    (doseq [[ordinal {:keys [constructor fields result]}] (map-indexed vector cases)]
      (let [{:keys [ref store levels natural name]} (core/read-reference env (core/original-ref env family constructor 6))
            [_ parent index nparams nfields] (:fields ref)]
        (core/require-shape! (and (= [0] (:scalar ref)) (= owner (name parent)) (empty? levels)
                             (= [ordinal 0 (count fields)] (mapv natural [index nparams nfields]))
                             (shapes/matches? store (imports/type-id ref) levels
                                              (core/bind-schema :forall fields (apply carrier result))))
                        "unmatched_evidence" "interval chain constructor changes an original endpoint, interval or stored proof")))
    (core/require-shape! (= [(member "rec")] (core/original-family-recursors env ref #{owner}))
                    "unmatched_evidence" "interval chain changes its original recursor inventory")
    (assoc (core/indexed-recursor! env family {:description "interval chain" :universe [] :original-levels []
                                       :elimination "Prop" :parameters [] :indices indices
                                       :carrier carrier :cases cases})
           :pending_contracts ["admitted original rational endpoints and interval instances"
                               "complete actual motive and constructor-case proof dependencies"])))


(defn polynomial-scan-evidence [env family]
  (let [owner (:key family)
        member #(core/named-key env (str (names/render owner) "." %))
        {:keys [ref store levels natural names]} (core/read-reference env (core/original-ref env family owner 5))
        [_ nparams nindices group constructors nested] (:fields ref)
        pool (.-names ^purelib.artifacts.typed.Store (get-in env [:context :store]))
        rational (core/constant-schema "Purelib.Data.Rat.Fraction.Rational" [])
        polynomial (core/constant-schema "Purelib.Polynomial.Dense.Rational.Basic.CoordinatePolynomial" [])
        zero [:zero]
        evaluation-type (core/datum "Prod" [zero zero] [rational rational])
        list-type #(core/datum "List" [zero] [%])
        nil-list #(core/datum "List.nil" [zero] [%])
        prepend #(core/datum "List.cons" [zero] [%1 %2 %3])
        result-type (core/datum "Option" [zero] [rational])
        no-result (core/datum "Option.none" [zero] [rational])
        parameters [[:polynomial polynomial]]
        p [:variable :polynomial]
        point [:variable :point]
        value [:variable :value]
        remaining [:variable :remaining]
        evaluations [:variable :evaluations]
        result [:variable :result]
        indices [[:points (list-type rational)] [:evaluations (list-type evaluation-type)] [:result result-type]]
        carrier (fn [points evaluations result] (core/datum owner [] [p points evaluations result]))
        rational-zero (core/datum "OfNat.ofNat" [zero]
                             [rational [:nat-literal 0] (core/datum "Zero.toOfNat0" [zero]
                                    [rational (core/constant-schema "Purelib.Data.Rat.Fraction.instZeroRational" [])])])
        evaluates (core/datum "Eq" [[:successor zero]]
                         [rational value (core/datum "Purelib.Polynomial.Dense.Basic.DensePolynomial.eval" [zero]
                                         [rational (core/constant-schema "Purelib.Data.Rat.Fraction.instCommRing" []) p point])])
        equal-zero (core/datum "Eq" [[:successor zero]] [rational value rational-zero])
        nonzero (core/datum "Ne" [[:successor zero]] [rational value rational-zero])
        evaluated (core/datum "Prod.mk" [zero zero] [rational rational point value])
        tested (prepend rational point remaining)
        common [[:point rational] [:value rational] [:remaining (list-type rational)] [:value-eq evaluates]]
        exhausted (member "exhausted")
        found (member "found")
        missed (member "missed")
        cases [{:constructor exhausted :fields []
                :result [(nil-list rational) (nil-list evaluation-type) no-result]}
               {:constructor found :fields (conj common [:nonzero nonzero])
                :result [tested (prepend evaluation-type evaluated (nil-list evaluation-type))
                         (core/datum "Option.some" [zero] [rational point])]}
               {:constructor missed
                :fields (into common [[:zero equal-zero] [:evaluations (list-type evaluation-type)]
                                      [:result result-type] [:tail (carrier remaining evaluations result)]])
                :result [tested (prepend evaluation-type evaluated evaluations) result]
                :children [{:indices [remaining evaluations result] :field 7}]}]]
    (core/require-shape! (and (= polynomial-scan-module (get (:owners env) owner))
                         (enumeration/original-list? env pool)
                         (= [1 0 0] (:scalar ref)) (empty? levels)
                         (= [1 3 0] (mapv natural [nparams nindices nested]))
                         (= [owner] (names group)) (= [exhausted found missed] (names constructors))
                         (shapes/matches? store (imports/type-id ref) levels
                                          (core/bind-schema :forall (into parameters indices) [:sort zero])))
                    "unmatched_evidence" "polynomial scan receipt changes its polynomial, ordered lists, result or Prop")
    (doseq [[ordinal {:keys [constructor fields result]}] (map-indexed vector cases)]
      (let [{:keys [ref store levels natural name]} (core/read-reference env (core/original-ref env family constructor 6))
            [_ parent index nparams nfields] (:fields ref)]
        (core/require-shape! (and (= [0] (:scalar ref)) (= owner (name parent)) (empty? levels)
                             (= [ordinal 1 (count fields)] (mapv natural [index nparams nfields]))
                             (shapes/matches? store (imports/type-id ref) levels
                                              (core/bind-schema :forall (into parameters fields) (apply carrier result))))
                        "unmatched_evidence" "polynomial scan constructor changes the original evaluation or retained indices")))
    (core/require-shape! (= [(member "rec")] (core/original-family-recursors env ref #{owner}))
                    "unmatched_evidence" "polynomial scan receipt changes its original recursor inventory")
    (assoc (core/indexed-recursor! env family {:description "polynomial scan receipt" :universe [] :original-levels []
                                       :elimination "Prop" :parameters parameters :indices indices
                                       :carrier carrier :cases cases})
           :pending_contracts ["admitted original polynomial evaluation and rational instances"
                               "complete actual motive and constructor-case proof dependencies"])))


(defn list-pairwise-evidence [env family]
  (let [owner (:key family)
        key (partial core/named-key env)
        {:keys [ref store levels natural names]} (core/read-reference env (core/original-ref env family owner 5))
        [_ nparams nindices group constructors nested] (:fields ref)
        pool (.-names ^purelib.artifacts.typed.Store (get-in env [:context :store]))
        original-levels levels
        level [:parameter 0]
        universe [level]
        element [:variable :element]
        relation [:variable :relation]
        head [:variable :head]
        tail [:variable :tail]
        list-type (core/datum "List" universe [element])
        item [:variable :item]
        member (core/datum "Membership.mem" [level level]
                      [element list-type (core/datum "List.instMembership" universe [element]) tail item])
        prop [:sort [:zero]]
        carrier #(core/datum owner universe [element relation %])
        parameters [[:element (core/type-sort level)]
                    [:relation (core/bind-schema :forall [[:left element] [:right element]] prop)]]
        indices [[:values list-type]]
        cons (core/datum "List.cons" universe [element head tail])
        [nil-ctor cons-ctor :as expected] (mapv #(key (str "List.Pairwise." %)) ["nil" "cons"])
        cases [{:constructor nil-ctor :fields [] :result [(core/datum "List.nil" universe [element])]}
               {:constructor cons-ctor
                :fields [[:head element] [:tail list-type]
                         [:related (core/bind-schema :forall [[:item element] [:member member]]
                                                (core/apply-schema relation [head item]))]
                         [:subproof (carrier tail)]]
                :result [cons] :children [{:indices [tail] :field 3}]}]]
    (core/require-shape! (and (= "Init.Data.List.Basic" (get (:owners env) owner))
                         (= "Init.Prelude" (get (:owners env) (key "Membership.mem")))
                         (enumeration/original-list? env pool)
                         (enumeration/original-membership? env pool)
                         (core/original-list-membership-instance? env)
                         (= [1 0 0] (:scalar ref)) (= 1 (count levels))
                         (= [2 1 0] (mapv natural [nparams nindices nested]))
                         (= [owner] (names group)) (= expected (names constructors))
                         (shapes/matches? store (imports/type-id ref) levels
                                          (core/bind-schema :forall (into parameters indices) prop)))
                    "unmatched_evidence" "list pairwise relation changes its original list or relation")
    (doseq [[ordinal {:keys [constructor fields result]}] (map-indexed vector cases)]
      (let [{:keys [ref store levels natural name]} (core/read-reference env (core/original-ref env family constructor 6))
            [_ parent index nparams nfields] (:fields ref)]
        (core/require-shape! (and (= [0] (:scalar ref)) (= owner (name parent)) (= original-levels levels)
                             (= [ordinal 2 (count fields)] (mapv natural [index nparams nfields]))
                             (shapes/matches? store (imports/type-id ref) levels
                                              (core/bind-schema :forall (into parameters fields) (apply carrier result))))
                        "unmatched_evidence" "list pairwise constructor changes its original relation, list or subproof")))
    (core/require-shape! (= [(key "List.Pairwise.rec")] (core/original-family-recursors env ref #{owner}))
                    "unmatched_evidence" "list pairwise relation changes its original recursor inventory")
    (assoc (core/indexed-recursor! env family {:description "list pairwise relation" :universe universe
                                         :original-levels original-levels :elimination "Prop"
                                         :parameters parameters :indices indices :carrier carrier :cases cases})
           :pending_contracts ["admitted original list, element and relation instances"
                               "complete actual motive and constructor-case proof dependencies"])))


(defn permutation-obstruction-evidence [env family]
  (let [owner (:key family)
        key (partial core/named-key env)
        {:keys [ref store levels natural names]} (core/read-reference env (core/original-ref env family owner 5))
        [_ nparams nindices group constructors nested] (:fields ref)
        pool (.-names ^purelib.artifacts.typed.Store (get-in env [:context :store]))
        expected (mapv #(key (str (names/render owner) "." %)) ["excess" "missing" "matched"])
        layout (fn [[u :as universe]]
                 (let [element [:variable :element]
                       list-type (core/datum "List" universe [element])
                       head [:variable :head]
                       tail [:variable :tail]
                       right [:variable :right]
                       remaining [:variable :remaining]
                       cons #(core/datum "List.cons" universe [element head %])
                       nil-list (core/datum "List.nil" universe [element])
                       carrier #(core/datum owner universe [element %1 %2])
                       member (core/datum "Membership.mem" [u u]
                                     [element list-type (core/datum "List.instMembership" universe [element]) right head])
                       ordering (core/datum "List.Perm" universe [element right (cons remaining)])
                       fields [[:head element] [:tail list-type]]]
                   {:parameters [[:element (core/type-sort u)]]
                    :indices [[:left-index list-type] [:right-index list-type]]
                    :carrier carrier :sort (core/type-sort u)
                    :cases [{:constructor (expected 0) :fields fields :result [nil-list (cons tail)]}
                            {:constructor (expected 1)
                             :fields (into fields [[:right list-type] [:absent (core/datum "Not" [] [member])]])
                             :result [(cons tail) right]}
                            {:constructor (expected 2)
                             :fields (into fields [[:right list-type] [:remaining list-type]
                                                   [:ordering ordering] [:invalid (carrier tail remaining)]])
                             :result [(cons tail) right]
                             :children [{:indices [tail remaining] :field 5}]}]}))
        {:keys [parameters indices carrier sort cases]} (layout [[:parameter 0]])
        source-levels levels]
    (core/require-shape! (and (= permutation-obstruction-module (get (:owners env) owner))
                         (enumeration/original-membership? env pool)
                         (= "Init.Data.List.Basic" (get (:owners env) (key "List.Perm")))
                         (= "Init.Prelude" (get (:owners env) (key "Membership.mem"))
                                           (get (:owners env) (key "Not")))
                         (= [1 0 0] (:scalar ref)) (= 1 (count levels))
                         (= [1 2 0] (mapv natural [nparams nindices nested]))
                         (= [owner] (names group)) (= expected (names constructors))
                         (shapes/matches? store (imports/type-id ref) levels
                                          (core/bind-schema :forall (into parameters indices) sort)))
                    "unmatched_evidence" "permutation obstruction changes its original indexed family")
    (core/require-shape! (core/original-list-membership-instance? env)
                    "unmatched_evidence" "permutation obstruction changes its original list membership instance")
    (doseq [[ordinal {:keys [constructor fields result]}] (map-indexed vector cases)]
      (let [{:keys [ref store levels natural name]} (core/read-reference env (core/original-ref env family constructor 6))
            [_ parent index nparams nfields] (:fields ref)]
        (core/require-shape! (and (= [0] (:scalar ref)) (= owner (name parent)) (= source-levels levels)
                             (= [ordinal 1 (count fields)] (mapv natural [index nparams nfields]))
                             (shapes/matches? store (imports/type-id ref) levels
                                              (core/bind-schema :forall (into parameters fields) (apply carrier result))))
                        "unmatched_evidence" "permutation obstruction constructor changes the original list or extraction witness")))
    (core/require-shape! (= [(key (str (names/render owner) ".rec"))] (core/original-family-recursors env ref #{owner}))
                    "unmatched_evidence" "permutation obstruction changes its original recursor inventory")
    (let [universe [[:parameter 1]]]
      (assoc (core/indexed-recursor! env family
                                (assoc (layout universe) :description "permutation obstruction" :universe universe
                                       :original-levels source-levels :elimination "Sort"))
             :pending_contracts ["admitted original list instances and extraction witnesses"
                                 "complete actual motive, constructor cases and execution dependencies"]))))


(defn vector-evidence [env family]
  (let [owner (:key family)
        module "Purelib.Data.Vector.Basic"
        key (partial core/named-key env)
        {:keys [ref store levels natural names]} (core/read-reference env (core/original-ref env family owner 5))
        [_ nparams nindices group constructors nested] (:fields ref)
        ctor-names [(key "Purelib.Data.Vector.nil") (key "Purelib.Data.Vector.cons")]
        nat-key (key "Nat")
        nat (core/constant-schema nat-key [])
        element [:variable :element]
        pred [:variable :length]
        data-level [:parameter 0]
        recursor-data-level [:parameter 1]
        parameters (fn [level] [[:element (core/type-sort level)]])
        carrier (fn [level index] (core/datum owner [level] [element index]))
        cases (fn [level]
                [{:constructor (first ctor-names) :fields [] :result [(shapes/nat-numeral 0)]}
                 {:constructor (second ctor-names)
                  :fields [[:length nat] [:head element] [:tail (carrier level pred)]]
                  :result [(shapes/nat-add-one pred)] :children [{:indices [pred] :field 2}]}])
        source-levels levels]
    (core/require-shape!
     (and (= module (get (:owners env) owner)) (= "Init.Prelude" (get (:owners env) nat-key))
          (= 5 (get-in env [:by-name nat-key :kind])) (= [1 0 0] (:scalar ref))
          (= 1 (count levels)) (= [1 1 0] (mapv natural [nparams nindices nested]))
          (= [owner] (names group)) (= ctor-names (names constructors))
          (shapes/matches? store (imports/type-id ref) levels
                           (core/bind-schema :forall (conj (parameters data-level) [:index nat]) (core/type-sort data-level))))
     "unmatched_evidence" "vector changes its original element, length or carrier")
    (doseq [[ordinal {:keys [constructor fields result]}] (map-indexed vector (cases data-level))]
      (let [{:keys [ref store levels natural name]} (core/read-reference env (core/original-ref env family constructor 6))
            [_ parent index nparams nfields] (:fields ref)]
        (core/require-shape!
         (and (= [0] (:scalar ref)) (= owner (name parent)) (= source-levels levels)
              (= [ordinal 1 (count fields)] (mapv natural [index nparams nfields]))
              (shapes/matches? store (imports/type-id ref) levels
                               (core/bind-schema :forall (into (parameters data-level) fields) (apply carrier data-level result))))
         "unmatched_evidence" "vector constructor changes its original fields or result length")))
    (core/require-shape! (= [(key "Purelib.Data.Vector.rec")] (core/original-family-recursors env ref #{owner}))
                    "unmatched_evidence" "vector changes its original recursor inventory")
    (assoc (core/indexed-recursor! env family
             {:description "vector" :universe [recursor-data-level] :original-levels source-levels
              :elimination "Sort" :parameters (parameters recursor-data-level)
              :indices [[:index nat]] :carrier (partial carrier recursor-data-level) :cases (cases recursor-data-level)})
           :pending_contracts core/pending-contracts)))


(defn dependent-vector-evidence [env family]
  (let [owner (:key family)
        module "Purelib.Data.Vector.Dependent"
        key (partial core/named-key env)
        member #(key (str (names/render owner) "." %))
        {:keys [ref store levels natural names]} (core/read-reference env (core/original-ref env family owner 5))
        [_ nparams nindices group constructors nested] (:fields ref)
        expected-constructors [(member "nil") (member "cons")]
        nat (core/constant-schema "Nat" [])
        bounded #(core/datum "Fin" [] [%])
        family-type (fn [level bound] [:forall :position (bounded bound) (core/type-sort level)])
        carrier (fn [level size entries] (core/datum owner [level] [size entries]))
        indices (fn [level] [[:size nat] [:family (family-type level [:variable :size])]])
        size [:variable :size]
        entries [:variable :family]
        zero (shapes/nat-numeral 0)
        successor (shapes/nat-add-one size)
        zero-literal [:nat-literal 0]
        head-index (core/datum "OfNat.ofNat" [[:zero]]
                          [(bounded successor) zero-literal
                           (core/datum "Fin.instOfNat" []
                                  [successor (core/datum "Purelib.Data.Nat.successorNeZero" [] [size]) zero-literal])])
        shifted [:lambda :position (bounded size)
                 [:apply entries (core/datum "Fin.succ" [] [size [:variable :position]])]]
        cases (fn [level]
                [{:constructor (first expected-constructors)
                  :fields [[:family (family-type level zero)]] :result [zero entries]}
                 {:constructor (second expected-constructors)
                  :fields [[:size nat] [:family (family-type level successor)]
                           [:head [:apply entries head-index]] [:tail (carrier level size shifted)]]
                  :result [successor entries] :children [{:indices [size shifted] :field 3}]}])
        data-level [:parameter 0]
        recursor-data-level [:parameter 1]
        source-levels levels
        inputs [["Nat" "Init.Prelude" 5] ["Fin" "Init.Prelude" 5]
                ["Fin.instOfNat" "Init.Data.Fin.Basic" 1] ["Fin.succ" "Init.Data.Fin.Basic" 1]
                ["Purelib.Data.Nat.successorNeZero" "Purelib.Data.Nat.Order" 2]]]
    (core/require-shape! (and (= module (get (:owners env) owner))
                         (every? (fn [[name original-module kind]]
                                   (let [name (key name)]
                                     (and (= original-module (get (:owners env) name))
                                          (= kind (get-in env [:by-name name :kind])))))
                                 inputs)
                         (= [1 0 0] (:scalar ref)) (= 1 (count levels))
                         (= [0 2 0] (mapv natural [nparams nindices nested]))
                         (= [owner] (names group)) (= expected-constructors (names constructors))
                         (shapes/matches? store (imports/type-id ref) levels
                                          (core/bind-schema :forall (indices data-level) (core/type-sort [:successor data-level]))))
                    "unmatched_evidence" "dependent vector changes its original length, family or carrier")
    (doseq [[ordinal {:keys [constructor fields result]}] (map-indexed vector (cases data-level))]
      (let [{:keys [ref store levels natural name]} (core/read-reference env (core/original-ref env family constructor 6))
            [_ parent index nparams nfields] (:fields ref)]
        (core/require-shape! (and (= [0] (:scalar ref)) (= owner (name parent)) (= source-levels levels)
                             (= [ordinal 0 (count fields)] (mapv natural [index nparams nfields]))
                             (shapes/matches? store (imports/type-id ref) levels
                                              (core/bind-schema :forall fields (apply carrier data-level result))))
                        "unmatched_evidence" "dependent vector constructor changes its original field or family index")))
    (core/require-shape! (= [(member "rec")] (core/original-family-recursors env ref #{owner}))
                    "unmatched_evidence" "dependent vector changes its original recursor inventory")
    (assoc (core/indexed-recursor! env family
                              {:description "dependent vector" :universe [recursor-data-level]
                               :original-levels source-levels :elimination "Sort" :parameters []
                               :indices (indices recursor-data-level) :carrier (partial carrier recursor-data-level)
                               :cases (cases recursor-data-level)})
           :pending_contracts (into ["admitted entry family at each original finite index"] core/pending-contracts))))


(defn list-path-evidence [env family]
  (let [owner (:key family)
        expected-constructors (mapv #(core/named-key env (str "Purelib.Data.List.Path." %)) ["nil" "cons"])
        {:keys [ref store levels natural names]} (core/read-reference env (core/original-ref env family owner 5))
        [_ nparams nindices group constructors nested] (:fields ref)
        pool (.-names ^purelib.artifacts.typed.Store (get-in env [:context :store]))
        layout
        (fn [[u v :as universe]]
          (let [vertex [:variable :vertex]
                step [:variable :step]
                included [:variable :included]
                start [:variable :start]
                finish [:variable :finish]
                remaining [:variable :remaining]
                vertex-list (core/datum "List" [u] [vertex])
                parameters [[:vertex (core/type-sort u)]
                            [:step (core/bind-schema :forall [[:source vertex] [:target vertex]] (core/type-sort v))]
                            [:included [:forall :source vertex [:sort [:zero]]]]]
                carrier (fn [source word] (core/datum owner universe [vertex step included source word]))]
            {:parameters parameters
             :indices [[:source vertex] [:word vertex-list]]
             :carrier carrier
             :sort (core/type-sort [:max u v])
             :cases [{:constructor (first expected-constructors)
                      :fields [[:start vertex] [:inclusion [:apply included start]]]
                      :result [start (core/datum "List.nil" [u] [vertex])]}
                     {:constructor (second expected-constructors)
                      :fields [[:start vertex] [:finish vertex] [:remaining vertex-list]
                               [:retained-step (core/apply-schema step [start finish])]
                               [:tail (carrier finish remaining)]]
                      :result [start (core/datum "List.cons" [u] [vertex finish remaining])]
                      :children [{:indices [finish remaining] :field 4}]}]}))
        {:keys [parameters indices carrier sort cases]} (layout [[:parameter 0] [:parameter 1]])
        source-levels levels]
    (core/require-shape! (and (= "Purelib.Data.List.Path" (get (:owners env) owner))
                         (enumeration/original-list? env pool)
                         (= [1 0 0] (:scalar ref)) (= 2 (count levels) (count (set levels)))
                         (= [3 2 0] (mapv natural [nparams nindices nested]))
                         (= [owner] (names group)) (= expected-constructors (names constructors))
                         (shapes/matches? store (imports/type-id ref) levels
                                          (core/bind-schema :forall (into parameters indices) sort)))
                    "unmatched_evidence" "list path changes its original parameters or ordered indices")
    (doseq [[ordinal {:keys [constructor fields result]}] (map-indexed vector cases)]
      (let [{:keys [ref store levels natural name]} (core/read-reference env (core/original-ref env family constructor 6))
            [_ parent index nparams nfields] (:fields ref)]
        (core/require-shape! (and (= [0] (:scalar ref)) (= owner (name parent)) (= source-levels levels)
                             (= [ordinal 3 (count fields)] (mapv natural [index nparams nfields]))
                             (shapes/matches? store (imports/type-id ref) levels
                                              (core/bind-schema :forall (into parameters fields) (apply carrier result))))
                        "unmatched_evidence" "list path constructor changes its original endpoints, word or stored step")))
    (core/require-shape! (= [(core/named-key env "Purelib.Data.List.Path.rec")] (core/original-family-recursors env ref #{owner}))
                    "unmatched_evidence" "list path changes its original recursor inventory")
    (let [universe [[:parameter 1] [:parameter 2]]]
      (assoc (core/indexed-recursor! env family
                                (assoc (layout universe) :description "list path" :universe universe
                                       :original-levels source-levels :elimination "Sort"))
             :pending_contracts ["admitted original vertex type and step family"
                                 "admitted terminal inclusion proof, motive and constructor cases"
                                 "complete actual proof and execution dependencies"]))))


(defn word-cancellation-evidence [env family]
  (let [owner (:key family)
        key (partial core/named-key env)
        ctor #(key (str (names/render owner) "." %))
        [nil-ctor pair-ctor :as expected] (mapv ctor ["nil" "pair"])
        {:keys [ref store levels natural names]} (core/read-reference env (core/original-ref env family owner 5))
        [_ nparams nindices group constructors nested] (:fields ref)
        pool (.-names ^purelib.artifacts.typed.Store (get-in env [:context :store]))
        zero [:zero]
        nat (core/constant-schema "Nat" [])
        generator-count [:variable :count]
        word [:variable :word]
        index [:variable :index]
        selected [:variable :selected]
        generator "Purelib.Topology.Surface.Word.SignedWord.SignedGenerator"
        generator-type (core/datum generator [] [generator-count])
        word-type (core/datum "List" [zero] [generator-type])
        nil-word (core/datum "List.nil" [zero] [generator-type])
        selection "Purelib.Topology.Surface.Word.Selection"
        chord-at (str selection ".ChordAt")
        chord-word (str selection ".ChordWord")
        chord (core/datum (str chord-at ".chord") [] [generator-count word index selected])
        inside (core/datum (str chord-word ".inside") [] [generator-count chord])
        outside (core/datum (str chord-word ".outside") [] [generator-count chord])
        parameters [[:count nat]]
        indices [[:word word-type]]
        carrier #(core/datum owner [] [generator-count %])
        cases [{:constructor nil-ctor :fields [] :result [nil-word]}
               {:constructor pair-ctor
                :fields [[:index (core/datum "Fin" [] [generator-count])] [:word word-type]
                         [:selected (core/datum chord-at [] [generator-count word index])]
                         [:inside (carrier inside)] [:outside (carrier outside)]]
                :result [word] :children [{:indices [inside] :field 3} {:indices [outside] :field 4}]}]
        inputs [["Nat" "Init.Prelude" 5] ["Fin" "Init.Prelude" 5]
                [generator "Purelib.Topology.Surface.Word.SignedWord" 5]
                [chord-at selection 5] [(str chord-at ".chord") selection 1]
                [chord-word selection 5]
                [(str chord-word ".inside") selection 1] [(str chord-word ".outside") selection 1]]]
    (core/require-shape! (and (= word-cancellation-module (get (:owners env) owner))
                         (core/original-indexed-inputs? env inputs)
                         (enumeration/original-list? env pool)
                         (= [1 0 0] (:scalar ref)) (empty? levels)
                         (= [1 1 0] (mapv natural [nparams nindices nested]))
                         (= [owner] (names group)) (= expected (names constructors))
                         (shapes/matches? store (imports/type-id ref) levels
                                          (core/bind-schema :forall (into parameters indices) (core/type-sort zero))))
                    "unmatched_evidence" "word cancellation changes its original signed word or generator bound")
    (doseq [[ordinal {:keys [constructor fields result]}] (map-indexed vector cases)]
      (let [{:keys [ref store levels natural name]} (core/read-reference env (core/original-ref env family constructor 6))
            [_ parent index nparams nfields] (:fields ref)]
        (core/require-shape! (and (= [0] (:scalar ref)) (empty? levels) (= owner (name parent))
                             (= [ordinal 1 (count fields)] (mapv natural [index nparams nfields]))
                             (shapes/matches? store (imports/type-id ref) levels
                                              (core/bind-schema :forall (into parameters fields) (apply carrier result))))
                        "unmatched_evidence" "word cancellation constructor changes its stored chord or segment")))
    (core/require-shape! (= [(ctor "rec")] (core/original-family-recursors env ref #{owner}))
                    "unmatched_evidence" "word cancellation changes its original recursor inventory")
    (assoc (core/indexed-recursor! env family {:description "word cancellation" :universe [] :original-levels []
                                         :elimination "Sort" :parameters parameters :indices indices
                                         :carrier carrier :cases cases})
           :pending_contracts ["admitted original signed words and selected chord witnesses"
                               "admitted motive, constructor cases and result types"
                               "actual constructor applications, proof and execution dependencies"])))


(defn- query-step-evidence! [env family]
  (let [key (partial core/named-key env)
        step (key (str query-history-module ".Step"))
        mk (key (str query-history-module ".Step.mk"))
        next (key (str query-history-module ".Step.next"))
        [u v :as universe] [[:parameter 0] [:parameter 1]]
        request [:variable :request-type]
        code [:variable :code-type]
        params [[:request-type (core/type-sort u)] [:code-type (core/type-sort v)]]
        carrier (core/datum step universe [request code])
        projection-params (conj params [:step carrier])
        {:keys [ref store levels natural names]} (core/read-reference env (core/original-ref env family step 5))
        [_ nparams nindices group constructors nested] (:fields ref)
        source-levels levels]
    (core/require-shape! (and (= [0 0 0] (:scalar ref)) (= 2 (count levels) (count (set levels)))
                         (= [2 0 0] (mapv natural [nparams nindices nested]))
                         (= [step] (names group)) (= [mk] (names constructors))
                         (shapes/matches? store (imports/type-id ref) levels
                                          (core/bind-schema :forall params [:sort [:max [:successor u] [:successor v]]])))
                    "unmatched_evidence" "query history step changes its original request and code carrier")
    (let [{:keys [ref store levels natural name]} (core/read-reference env (core/original-ref env family mk 6))
          [_ parent ordinal nparams nfields] (:fields ref)]
      (core/require-shape! (and (= [0] (:scalar ref)) (= step (name parent)) (= source-levels levels)
                           (= [0 2 2] (mapv natural [ordinal nparams nfields]))
                           (shapes/matches? store (imports/type-id ref) levels
                                            (core/bind-schema :forall (into params [[:request request] [:next code]]) carrier)))
                      "unmatched_evidence" "query history step changes its original stored request or next code"))
    (let [{:keys [ref store levels]} (core/read-reference env (core/original-ref env family next 1))]
      (core/require-shape! (and (= [1] (:scalar ref)) (= source-levels levels)
                           (shapes/matches? store (imports/type-id ref) levels
                                            (core/bind-schema :forall projection-params code))
                           (shapes/matches? store (contracts/body-id ref) levels
                                            (core/bind-schema :lambda projection-params
                                                         [:projection (names/render step) 1 [:variable :step]])))
                      "unmatched_evidence" "query history continuation does not read the original next-code field"))))


(defn query-chain-evidence [env family failure?]
  (let [owner (:key family)
        key (partial core/named-key env)
        expected-constructors (mapv #(key (str (names/render owner) "." %)) (if failure? ["head" "tail"] ["nil" "cons"]))
        {:keys [ref store levels natural names]} (core/read-reference env (core/original-ref env family owner 5))
        [_ nparams nindices group constructors nested] (:fields ref)
        pool (.-names ^purelib.artifacts.typed.Store (get-in env [:context :store]))
        layout
        (fn [[u v w :as universe]]
          (let [request [:variable :request-type]
                code [:variable :code-type]
                predicate [:variable :predicate]
                earlier [:variable :earlier]
                step [:variable :step]
                remaining [:variable :remaining]
                step-type (core/datum (key (str query-history-module ".Step")) [u v] [request code])
                next-code (core/datum (key (str query-history-module ".Step.next")) [u v] [request code step])
                steps (core/datum "List" [[:max v u]] [step-type])
                fields [[:earlier code] [:step step-type] [:remaining steps]]
                predicate-sort (if failure? (core/type-sort w) [:sort [:zero]])
                parameters [[:request-type (core/type-sort u)] [:code-type (core/type-sort v)]
                            [:predicate (core/bind-schema :forall [[:state code] [:transition step-type]] predicate-sort)]]
                carrier (fn [state word] (core/datum owner universe [request code predicate state word]))
                original-word (core/datum "List.cons" [[:max u v]] [step-type step remaining])
                result [earlier original-word]
                checked-head [:transition (core/apply-schema predicate [earlier step])]
                tail [:tail (carrier next-code remaining)]]
            {:parameters parameters
             :indices [[:state code] [:word steps]]
             :carrier carrier
             :sort (if failure? (core/type-sort [:max u [:max v w]]) [:sort [:zero]])
             :cases (if failure?
                      [{:constructor (first expected-constructors) :fields (conj fields checked-head) :result result}
                       {:constructor (second expected-constructors) :fields (conj fields tail)
                        :result result :children [{:indices [next-code remaining] :field 3}]}]
                      [{:constructor (first expected-constructors) :fields [[:earlier code]]
                        :result [earlier (core/datum "List.nil" [[:max u v]] [step-type])]}
                       {:constructor (second expected-constructors) :fields (conj fields checked-head tail)
                        :result result :children [{:indices [next-code remaining] :field 4}]}])}))
        source-levels levels
        universe (mapv #(vector :parameter %) (range (if failure? 3 2)))
        {:keys [parameters indices carrier sort cases]} (layout universe)
        description (if failure? "query history defect chain" "query history chain")]
    (core/require-shape! (and (= query-history-module (get (:owners env) owner))
                         (enumeration/original-list? env pool)
                         (= [1 0 0] (:scalar ref)) (= (count universe) (count levels) (count (set levels)))
                         (= [3 2 0] (mapv natural [nparams nindices nested]))
                         (= [owner] (names group)) (= expected-constructors (names constructors))
                         (shapes/matches? store (imports/type-id ref) levels
                                          (core/bind-schema :forall (into parameters indices) sort)))
                    "unmatched_evidence" (str description " changes its original parameters or ordered indices"))
    (query-step-evidence! env family)
    (doseq [[ordinal {:keys [constructor fields result]}] (map-indexed vector cases)]
      (let [{:keys [ref store levels natural name]} (core/read-reference env (core/original-ref env family constructor 6))
            [_ parent index nparams nfields] (:fields ref)]
        (core/require-shape! (and (= [0] (:scalar ref)) (= owner (name parent)) (= source-levels levels)
                             (= [ordinal 3 (count fields)] (mapv natural [index nparams nfields]))
                             (shapes/matches? store (imports/type-id ref) levels
                                              (core/bind-schema :forall (into parameters fields) (apply carrier result))))
                        "unmatched_evidence" (str description " constructor changes the original state, word or stored continuation"))))
    (core/require-shape! (= [(key (str (names/render owner) ".rec"))] (core/original-family-recursors env ref #{owner}))
                    "unmatched_evidence" (str description " changes its original recursor inventory"))
    (let [recursor-universe (if failure? (mapv #(vector :parameter %) [1 2 3]) universe)]
      (assoc (core/indexed-recursor! env family
                                (assoc (layout recursor-universe) :description description :universe recursor-universe
                                       :original-levels source-levels :elimination (if failure? "Sort" "Prop")))
             :pending_contracts ["admitted original request, code, and transition instances"
                                 "admitted motive and constructor cases"
                                 "complete actual proof and execution dependencies"]))))


(defn polynomial-evidence [env members]
  (let [[expression coefficients] members
        family (get (:by-name env) expression)
        key (partial core/named-key env)
        polynomial-key #(key (str polynomial-module "." %))
        recursors (mapv #(polynomial-key (str % ".rec")) ["Expression" "Coefficients"])
        nat-key (key "Nat")
        rational-key (key "Purelib.Data.Rat.Fraction.Rational")
        nat (core/constant-schema nat-key [])
        rational (core/constant-schema rational-key [])
        arity [:variable :arity]
        elimination [:parameter 0]
        carrier (fn [member index] (core/datum member [] [index]))
        motive (fn [member index value]
                 (core/apply-schema [:variable [:motive member]] [index value]))
        cases [{:name (polynomial-key "Expression.constant") :member expression :ordinal 0
                :fields [[:constant rational]] :index (shapes/nat-numeral 0)}
               {:name (polynomial-key "Expression.next") :member expression :ordinal 1
                :fields [[:arity nat] [:coefficients (carrier coefficients arity)]]
                :index (shapes/nat-add-one arity) :children [[coefficients 1]]}
               {:name (polynomial-key "Coefficients.nil") :member coefficients :ordinal 0
                :fields [[:arity nat]] :index arity}
               {:name (polynomial-key "Coefficients.cons") :member coefficients :ordinal 1
                :fields [[:arity nat] [:head (carrier expression arity)] [:tail (carrier coefficients arity)]]
                :index arity :children [[expression 1] [coefficients 2]]}]
        major (fn [member] [[:arity nat] [:major (carrier member arity)]])
        motives (mapv #(vector [:motive %] (core/bind-schema :forall (major %) [:sort elimination])) members)
        minors (mapv (fn [{:keys [name fields member index children]}]
                       (let [values (core/binder-values fields)
                             hypotheses (mapv (fn [[target position]]
                                                [[:ih position] (motive target arity (nth values position))])
                                              children)]
                         [[:minor name] (core/bind-schema :forall (into fields hypotheses)
                                                      (motive member index (core/datum name [] values)))]))
                     cases)
        prefix (into motives minors)
        prefix-values (core/binder-values prefix)
        callee (zipmap members recursors)]
    (core/require-shape! (and (= polynomial-module (get (:owners env) expression))
                         (= "Init.Prelude" (get (:owners env) nat-key))
                         (= "Purelib.Data.Rat.Fraction" (get (:owners env) rational-key))
                         (= 5 (get-in env [:by-name nat-key :kind]) (get-in env [:by-name rational-key :kind])))
                    "unmatched_evidence" "polynomial changes its original natural or rational inputs")
    (doseq [member members]
      (let [{:keys [ref store levels natural names]} (core/read-reference env (core/original-ref env family member 5))
            [_ nparams nindices group constructors nested] (:fields ref)
            members-cases (filterv #(= member (:member %)) cases)]
        (core/require-shape! (and (= [1 0 0] (:scalar ref)) (empty? levels) (= members (names group))
                             (= [0 1 0] (mapv natural [nparams nindices nested]))
                             (= (mapv :name members-cases) (names constructors))
                             (shapes/matches? store (imports/type-id ref) levels
                                              (core/bind-schema :forall [[:arity nat]] (core/type-sort [:zero]))))
                        "unmatched_evidence" "polynomial changes its original mutual carrier, arity or constructors")))
    (doseq [{:keys [name member ordinal fields index]} cases]
      (let [{:keys [ref store levels natural] read-name :name}
            (core/read-reference env (core/original-ref env family name 6))
            [_ parent cidx nparams nfields] (:fields ref)]
        (core/require-shape! (and (= [0] (:scalar ref)) (= member (read-name parent)) (empty? levels)
                             (= [ordinal 0 (count fields)] (mapv natural [cidx nparams nfields]))
                             (shapes/matches? store (imports/type-id ref) levels
                                              (core/bind-schema :forall fields (carrier member index))))
                        "unmatched_evidence" (str "polynomial constructor changes its original fields or arity: "
                                                  (names/render name)))))
    (let [retained (core/original-family-recursors env family (set members))]
      (core/require-shape! (and (= (count recursors) (count retained)) (= (set recursors) (set retained)))
                      "unmatched_evidence" "polynomial changes its original mutual recursor inventory"))
    (let [equations
          (into []
                (mapcat
                 (fn [member]
                   (let [recursor (callee member)
                         {:keys [ref store decoder levels natural names]}
                         (core/read-reference env (core/original-ref env family recursor 7))
                         [_ group nparams nindices nmotives nminors computation] (:fields ref)
                         rules (t/list-items store (t/decode decoder "List:RecursorRule" computation))
                         members-cases (filterv #(= member (:member %)) cases)]
                     (core/require-shape!
                      (and (= [0 0] (:scalar ref)) (= members (names group)) (= 1 (count levels))
                           (= [0 1 2 4] (mapv natural [nparams nindices nmotives nminors]))
                           (= (count members-cases) (count rules))
                           (shapes/matches? store (imports/type-id ref) levels
                                            (core/bind-schema :forall (into prefix (major member))
                                                         (motive member arity [:variable :major]))))
                      "unmatched_evidence" (str "polynomial changes the original mutual recursor: " (names/render recursor)))
                     (mapv
                      (fn [{:keys [name fields children]} rule-id]
                        (let [node (t/node store rule-id)
                              values (core/binder-values fields)
                              calls (mapv (fn [[target position]]
                                            (core/datum (callee target) [elimination]
                                                   (into prefix-values [arity (nth values position)])))
                                          children)
                              rhs (core/bind-schema :lambda (into prefix fields)
                                               (core/apply-schema [:variable [:minor name]] (into values calls)))]
                          (core/require-shape!
                           (and (= name (t/observe-name store (t/child node 0)))
                                (= (count fields) (.-atom (t/node store (t/child node 1))))
                                (shapes/matches? store (t/child node 2) levels rhs))
                           "unmatched_evidence"
                           (str "polynomial computation changes its original constructor, arity or recursive field: "
                                (names/render name)))
                          {:recursor (names/render recursor) :constructor (names/render name)
                           :field_count (count fields) :recursive_fields (mapv second children)
                           :recursive_callees (mapv (comp names/render callee first) children)}))
                      members-cases rules)))
                 members))]
      {:mutual_group (mapv names/render members)
       :recursors (mapv names/render recursors)
       :index_count 1 :elimination "Sort" :equations equations
       :pending_contracts core/pending-contracts})))


(defn machine-evidence [env members]
  (let [[value-key instruction-key] members
        family (get (:by-name env) value-key)
        remaining (volatile! 10000)
        key (partial core/named-key env)
        nat-key (key "Nat")
        nat (core/datum nat-key [] [])
        list-key (key "List")
        value (core/datum value-key [] [])
        instruction (core/datum instruction-key [] [])
        program (core/datum list-key [[:zero]] [instruction])
        value-fields [["number" [nat]] ["pair" [value value]] ["program" [program]]]
        instruction-fields
        [["halt" []] ["tick" []] ["constant" [nat value]] ["copy" [nat nat]]
         ["successor" [nat nat]] ["predecessor" [nat nat]] ["jump" [nat]]
         ["jumpZero" [nat nat nat]] ["pair" [nat nat nat]] ["first" [nat nat]]
         ["second" [nat nat]] ["call" [nat nat]]]]
    (core/require-shape! (and (= machine-module (get (:owners env) value-key))
                         (= "Init.Prelude" (get (:owners env) nat-key))
                         (= 5 (get-in env [:by-name nat-key :kind])))
                    "unmatched_evidence" "machine syntax changes its original owners or natural field")
    (let [originals
          (mapv
           (fn [member fields]
             (let [ref (core/original-ref env family member 5)
                   observed (nested/observe-carrier env ref members remaining true)
                   expected (mapv (fn [[suffix types]] [(key (str (names/render member) "." suffix)) types]) fields)]
               (core/require-shape! (and (= [1 0 0] (:scalar ref)) (= 1 (:nested observed))
                                    (empty? (:param-binders observed)) (empty? (:raw-levels observed))
                                    (= (core/type-sort [:zero]) (:sort observed))
                                    (= expected (mapv (fn [{:keys [name fields]}] [name (mapv second fields)])
                                                       (:constructors observed))))
                               "unmatched_evidence" (str "machine syntax changes its original constructor fields for "
                                                         (names/render member)))
               observed))
           members [value-fields instruction-fields])
          root (first originals)
          list-carrier (nested/specialize-container (nested/check-container env list-key remaining) program)
          carriers (zipmap [value instruction program] (conj originals list-carrier))
          order [value instruction program]
          recursors (nested/nested-recursors env root members {:carriers carriers :order order})
          equations (nested/check-nested-equations root carriers recursors)
          original-recursors (into #{} (map #(str (names/render %) ".rec")) members)]
      {:mutual_group (mapv names/render members)
       :recursors (mapv #(names/render (get-in recursors [:by-major % :ref :key])) order)
       :equations equations
       :constructor_fields (into [] (comp (filter (comp original-recursors :recursor))
                                          (map #(dissoc % :recursor :recursor_id))) equations)
       :pending_contracts core/pending-contracts})))

