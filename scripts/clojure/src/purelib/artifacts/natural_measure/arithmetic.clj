(ns purelib.artifacts.natural-measure.arithmetic
  "Logical admission for Nat fuel arithmetic: gcd, bitwise AND, log2, comparison, subtraction, division, and list length."
  (:require [purelib.artifacts.bytes :as b]
            [purelib.artifacts.expression-shapes :as shapes]
            [purelib.artifacts.natural-measure.core :as core]))

(set! *warn-on-reflection* true)

(defn- nat-pair-cases [motive request callback]
  (core/app "PSigma.casesOn" [core/one core/one core/one] core/nat core/nat-pair-second-type motive request callback))


(def ^:private nat-pair-motive (core/bind :lambda [[nil core/nat-pair-type]] core/nat))

(def ^:private gcd-operands [[:m core/nat] [:n core/nat]])

(def ^:private nat-pair-first
  (core/bind :lambda [[:pair core/nat-pair-type]]
        (nat-pair-cases nat-pair-motive (core/variable :pair) (core/bind :lambda gcd-operands (core/variable :m)))))


(defn remainder [dividend divisor]
  (core/app "HMod.hMod" [core/zero core/zero core/zero] core/nat core/nat core/nat
       (core/app "instHMod" [core/zero] core/nat (core/constant "Nat.instMod")) dividend divisor))


(defn- nat-pair-recursive-type [request]
  (core/bind :forall [[:next core/nat-pair-type]
                 [nil (core/measured-less core/one core/nat-pair-type nat-pair-first (core/variable :next) request)]] core/nat))


(defn- gcd-decrease-body [m n]
  (core/app "Nat.mod_lt" [] n m (core/app "Nat.zero_lt_of_ne_zero" [] m (core/variable :nonzero))))


(defn- gcd-step [separate-decrease?]
  (let [input (core/variable :input)
        m (core/variable :m) n (core/variable :n)
        test (core/eq core/nat m (shapes/nat-numeral 0))
        decision (core/app "instDecidableEqNat" [] m (shapes/nat-numeral 0))
        split-result (core/bind :lambda [[:split core/nat-pair-type]] (core/arrow (nat-pair-recursive-type (core/variable :split)) core/nat))
        zero-branch (core/bind :lambda [[nil test]] n)
        nonzero-branch (core/bind :lambda [[:nonzero (core/app "Not" [] test)]]
                             (core/call :recurse (core/nat-pair (remainder n m) m)
                                   (if separate-decrease?
                                     (core/app core/gcd-decrease [] m n (core/variable :nonzero))
                                     (gcd-decrease-body m n))))
        callback (core/bind :lambda (conj gcd-operands [:recurse (nat-pair-recursive-type (core/nat-pair m n))])
                       (core/app "dite" [core/one] core/nat test decision zero-branch nonzero-branch))]
    (core/bind :lambda [[:input core/nat-pair-type] [:recurse (nat-pair-recursive-type input)]]
          [:apply (nat-pair-cases split-result input callback) (core/variable :recurse)])))


(defn- gcd-records [reflected? separate-decrease?]
  (let [m (core/variable :m) n (core/variable :n)
        test (core/eq core/nat m (shapes/nat-numeral 0))
        proof-args (conj gcd-operands [:nonzero (core/app "Not" [] test)])
        decrease-type (core/measured-less core/one core/nat-pair-type nat-pair-first (core/nat-pair (remainder n m) m) (core/nat-pair m n))
        decreased (gcd-decrease-body m n)]
    (cond-> [[core/gcd 1 [1] 0 (core/bind :forall gcd-operands core/nat)
              (core/bind :lambda gcd-operands (core/app core/gcd-unary [] (core/nat-pair m n)))]
             [core/gcd-unary 1 [1] 0 (core/arrow core/nat-pair-type core/nat)
              (core/app core/fix [core/one core/one] core/nat-pair-type nat-pair-motive nat-pair-first (gcd-step separate-decrease?))]]
      separate-decrease?
      (conj [core/gcd-decrease 2 [] 0 (core/bind :forall proof-args (if reflected? (core/lt (remainder n m) m) decrease-type))
             (core/bind :lambda proof-args (if reflected? decreased (core/app "id" [core/zero] decrease-type decreased)))]))))


(defn- log2-record []
  (let [zero-value [:nat-literal 0]
        two [:nat-literal 2]
        nat-function (core/arrow core/nat core/nat)
        input (core/variable :input)
        original (core/variable :original)
        test (core/app "Nat.ble" [] two input)
        halve (core/app "Nat.div" [] input two)
        step (core/bind :lambda [[nil core/nat] [:previous nat-function] [:input core/nat]]
                   (core/app "Bool.rec" [core/one] (core/bind :lambda [[nil core/bool-type]] core/nat)
                        zero-value (core/succ (core/call :previous halve)) test))]
    [core/log2 1 [1] 0 nat-function
     (core/bind :lambda [[:original core/nat]]
           (core/app "Nat.rec" [core/one] (core/bind :lambda [[nil core/nat]] nat-function)
                (core/bind :lambda [[nil core/nat]] zero-value) step original original))]))


(defn- sigma-cases-record []
  (let [{:keys [pair parameters fields motive minor]} (core/sigma-shape core/v core/w core/u)
        args (into parameters [motive [:major pair] minor])
        result (core/call :motive (core/variable :major))]
    ["PSigma.casesOn" 1 [1] 3 (core/bind :forall args result)
     (core/bind :lambda args (core/app "PSigma.rec" [core/u core/v core/w] (core/variable :alpha) (core/variable :beta) (core/variable :motive)
                            (core/bind :lambda fields (core/call :minor (core/variable :first) (core/variable :second)))
                            (core/variable :major)))]))


(defn- inverse-image-record []
  (let [a (core/variable :alpha) b (core/variable :beta) prop [:sort core/zero]
        args [[:alpha [:sort core/u]] [:beta [:sort core/v]] [:relation (core/arrow b (core/arrow b prop))]
              [:measure (core/arrow a b)] [:next a] [:current a]]]
    ["InvImage" 1 [1] 2 (core/bind :forall args prop)
     (core/bind :lambda args (core/call :relation (core/call :measure (core/variable :next)) (core/call :measure (core/variable :current))))]))


(defn mod-records []
  (let [a (core/variable :alpha) b (core/variable :beta) c (core/variable :result)
        type-at #(vector :sort [:successor %])
        a-binder [:alpha (type-at core/u)]
        mod-class (core/app "Mod" [core/u] a)
        hom-mod-args [a-binder [:instance mod-class]]
        hetero-mod-args [a-binder [:beta (type-at core/v)]
                         [:result (core/app "outParam" [[:successor [:successor core/w]]] (type-at core/w))]
                         [:instance (core/app "HMod" [core/u core/v core/w] a b c)]]
        mod-type (core/arrow a (core/arrow a a))]
    [["HMod.hMod" 1 [1] 3 (core/bind :forall hetero-mod-args (core/arrow a (core/arrow b c)))
      (core/bind :lambda hetero-mod-args [:projection "HMod" 0 (core/variable :instance)])]
     ["Mod.mod" 1 [1] 1 (core/bind :forall hom-mod-args mod-type)
      (core/bind :lambda hom-mod-args [:projection "Mod" 0 (core/variable :instance)])]
     ["instHMod" 1 [1] 1 (core/bind :forall hom-mod-args (core/app "HMod" [core/u core/u core/u] a a a))
      (core/bind :lambda hom-mod-args (core/app "HMod.mk" [core/u core/u core/u] a a a
                                      (core/bind :lambda [[:left a] [:right a]]
                                            (core/app "Mod.mod" [core/u] a (core/variable :instance)
                                                 (core/variable :left) (core/variable :right)))))]
     ["Nat.instMod" 1 [1] 0 (core/app "Mod" [core/zero] core/nat)
      (core/app "Mod.mk" [core/zero] core/nat (core/constant "Nat.mod"))]]))


(defn- gcd-support-records [reflected?]
  (let [value (core/variable :value) m (core/variable :m) n (core/variable :n)
        identity [[:alpha [:sort core/u]] [:value (core/variable :alpha)]]
        positive (core/lt (shapes/nat-numeral 0) m)
        prelude [(core/dependent-if-record reflected?)
                 ["instDecidableEqNat" 1 [1] 0 (core/app "DecidableEq" [core/one] core/nat) (core/constant "Nat.decEq")]]
        modulo-bound ["Nat.mod_lt" 2 [] 0
                      (core/bind :forall [[:n core/nat] [:m core/nat] [nil positive]] (core/lt (remainder n m) m))]
        branch-records (if reflected?
                         (core/reflected-decision-records)
                         [["id" 1 [1] 1 (core/bind :forall identity (core/variable :alpha)) (core/bind :lambda identity value)]])]
    [["Init.Core" [(sigma-cases-record) (inverse-image-record)]]
     ["Init.Prelude" (into prelude (concat branch-records [modulo-bound] (mod-records)))]
     ["Init.Data.Nat.Basic" [["Nat.zero_lt_of_ne_zero" 2 [] 0
                              (core/bind :forall [[:m core/nat] [nil (core/app "Ne" [core/one] core/nat m (shapes/nat-numeral 0))]] positive)]]]]))


(defn gcd-finding [env pool fuel]
  ;; Select the paired decrease proof and branch implementation from the original Prelude family.
  (let [reflected? (some? (core/declaration env pool "Init.Prelude" "Bool.Reflects"))
        separate-decrease? (or (not reflected?) (some? (core/declaration env pool core/gcd-owner core/gcd-decrease)))
        records (cons [core/gcd-owner (gcd-records reflected? separate-decrease?)] (gcd-support-records reflected?))
        prelude (cond-> (core/mod-kernel-records) reflected? (into (core/reflected-decision-kernel-records)))
        kernel [["Init.Core" (core/sigma-kernel-records)] ["Init.Prelude" prelude]]
        observed (into []
                       (concat (for [[owner specs] records spec specs] [owner core/record-matches? spec])
                               (for [[owner specs] kernel [match spec] specs] [owner match spec])))
        failures (into (vec (:unmatched_declarations fuel))
                       (keep (fn [[owner match record]] (when-not (match env pool owner record) (first record))))
                       observed)]
    (if (seq failures)
      {:kind "construction_obligation" :rule core/gcd-rule
       :reason "the retained Euclidean recursion or its logical dependencies have unmatched evidence"
       :unmatched_declarations failures}
      {:kind "conditional_construction" :rule core/gcd-rule
       :operator core/fix :application core/gcd-unary :wrapper core/gcd
       :checked_declarations (into (:checked_declarations fuel) (map (comp first peek)) observed)
       :initial_request ["m" "n"] :measure "first field of the original PSigma request"
       :initial_fuel (:initial_fuel fuel)
       :zero_branch "return the second original request field when m = 0"
       :recursive_request ["n % m" "m"] :maximum_recursive_requests_per_step 1
       :decrease_proof (into (if separate-decrease? [core/gcd-decrease] []) ["Nat.mod_lt" "Nat.zero_lt_of_ne_zero"])
       :pending_contracts ["retained remainder, decision and supporting proof constructions"
                           "actual execution dependencies, including the native GCD route"]})))


(def bitwise-owner "Init.Data.Nat.Bitwise.Basic")

(def ^:private bitwise-name "Nat.bitwise")

(def ^:private bitwise-unary "Nat.bitwise._unary")

(def land-name "Nat.land")

(def ^:private land-rule "natural-measure-bitwise-and-logical-v1")

(def ^:private bitwise-decrease "Nat.bitwise_rec_lemma")


(defn- bitwise-records []
  (let [zero-value (shapes/nat-numeral 0)
        one-value (shapes/nat-numeral 1)
        two-value (shapes/nat-numeral 2)
        truth (core/constant "Bool.true")
        falsehood (core/constant "Bool.false")
        bool-and (core/constant "Bool.and")
        binary-bool (core/arrow core/bool-type (core/arrow core/bool-type core/bool-type))
        n (core/variable :n) m (core/variable :m)
        pair (core/variable :pair)
        inputs [[:n core/nat] [:m core/nat]]
        callback [:combine binary-bool]
        prove-neq (fn [x] (core/app "Ne" [core/one] core/nat x zero-value))
        nonzero [:n-nonzero (prove-neq n)]
        half (fn [x] (core/app "HDiv.hDiv" [core/zero core/zero core/zero] core/nat core/nat core/nat
                          (core/app "instHDiv" [core/zero] core/nat (core/constant "Nat.instDiv")) x two-value))
        parity (fn [x] (core/eq core/nat (remainder x two-value) one-value))
        decide-parity (fn [test x]
                        (core/app "Decidable.decide" [] (core/variable test)
                             (core/app "instDecidableEqNat" [] (remainder x two-value) one-value)))
        combine (fn [x y] (core/call :combine x y))
        decide-if
        (fn [type decision left right negative yes no]
          (let [test (core/eq type left right)]
            (core/app "dite" [core/one] core/nat test (core/app decision [] left right)
                 (core/bind :lambda [[nil test]] yes)
                 (core/bind :lambda [negative] no))))
        if-combine (fn [x y yes no]
                     (let [choice (combine x y)]
                       (decide-if core/bool-type "instDecidableEqBool" choice truth
                                  [nil (core/app "Not" [] (core/eq core/bool-type choice truth))] yes no)))
        if-zero (fn [x binder yes no]
                  (decide-if core/nat "instDecidableEqNat" x zero-value
                             [binder (core/app "Not" [] (core/eq core/nat x zero-value))] yes no))
        halve-request (core/nat-pair (core/variable :half-n) (core/variable :half-m))
        recursive-result (core/call :recurse halve-request (core/app bitwise-decrease [] n (core/variable :n-nonzero)))
        doubled (let [r (core/variable :result)]
                  (core/app "HAdd.hAdd" [core/zero core/zero core/zero] core/nat core/nat core/nat
                       (core/app "instHAdd" [core/zero] core/nat (core/constant "instAddNat")) r r))
        unpack (core/bind :lambda [[:pair core/nat-pair-type]] (core/arrow (nat-pair-recursive-type pair) core/nat))
        step (core/bind :lambda (conj inputs [:recurse (nat-pair-recursive-type (core/nat-pair n m))])
                   (if-zero n :n-nonzero (if-combine falsehood truth m zero-value)
                            (if-zero m nil (if-combine truth falsehood n zero-value)
                                     [:let :half-n core/nat (half n)
                                      [:let :half-m core/nat (half m)
                                       [:let :parity-n [:sort core/zero] (parity n)
                                        [:let :parity-m [:sort core/zero] (parity m)
                                         [:let :result core/nat recursive-result
                                          (if-combine (decide-parity :parity-n n) (decide-parity :parity-m m)
                                                      (shapes/nat-add-one doubled) doubled)]]]]])))
        decrease-args [[:n core/nat] nonzero]]
    [[land-name 1 [1] 0 (core/bind :forall inputs core/nat) (core/app bitwise-name [] bool-and)]
     [bitwise-name 1 [1] 0 (core/bind :forall (into [callback] inputs) core/nat)
      (core/bind :lambda (into [callback] inputs) (core/app bitwise-unary [] (core/variable :combine) (core/nat-pair n m)))]
     [bitwise-unary 1 [1] 0 (core/bind :forall [callback] (core/arrow core/nat-pair-type core/nat))
      (core/bind :lambda [callback]
            (core/app core/fix [core/one core/one] core/nat-pair-type nat-pair-motive nat-pair-first
                 (core/bind :lambda [[:pair core/nat-pair-type] [:recurse (nat-pair-recursive-type pair)]]
                       [:apply (nat-pair-cases unpack pair step) (core/variable :recurse)])))]
     [bitwise-decrease 2 [] 0 (core/bind :forall decrease-args (core/lt (half n) n))
      (core/bind :lambda decrease-args
            (core/app "Nat.div_lt_self" [] n two-value
                 (core/app "Nat.zero_lt_of_ne_zero" [] n (core/variable :n-nonzero))
                 (core/app "Nat.lt_succ_self" [] one-value)))]]))


(defn land-finding [env pool fuel]
  (let [args [[:left core/bool-type] [:right core/bool-type]]
        and-record ["Bool.and" 1 [1] 0 (core/bind :forall args core/bool-type)
                    (core/bind :lambda args
                          (core/app "Bool.rec" [core/one] (core/bind :lambda [[nil core/bool-type]] core/bool-type)
                               (core/constant "Bool.false") (core/variable :right) (core/variable :left)))]
        records (concat (map #(vector bitwise-owner core/record-matches? %) (bitwise-records))
                        (map #(into ["Init.Core"] %) (core/sigma-kernel-records))
                        (map #(into ["Init.Prelude"] %) (core/reflected-decision-kernel-records))
                        (map #(vector "Init.Prelude" core/record-matches? %) (core/reflected-decision-records))
                        [["Init.Core" core/record-matches? (sigma-cases-record)]
                         ["Init.Core" core/record-matches? (inverse-image-record)]
                         ["Init.Prelude" core/record-matches? (core/dependent-if-record true)]
                         ["Init.Prelude" core/record-matches? and-record]])
        failures (into (vec (:unmatched_declarations fuel))
                       (keep (fn [[owner match record]]
                               (when-not (match env pool owner record) (first record))))
                       records)]
    (if (seq failures)
      {:kind "construction_obligation" :rule land-rule
       :reason "the original bitwise AND application or its measured recursion has an unmatched declaration"
       :unmatched_declarations failures}
      {:kind "conditional_construction" :rule land-rule
       :operator core/fix :application bitwise-unary :wrapper land-name :callback "Bool.and"
       :checked_declarations (into (:checked_declarations fuel) (map (comp first peek)) records)
       :initial_request ["n" "m"] :measure "first field of the original PSigma request"
       :zero_guards ["n = 0" "m = 0"]
       :recursive_request ["n / 2" "m / 2"] :maximum_recursive_requests_per_step 1
       :decrease_proof [bitwise-decrease "Nat.div_lt_self" "Nat.zero_lt_of_ne_zero" "Nat.lt_succ_self"]
       :pending_contracts ["retained branch decisions, division, remainder and supporting proof constructions"
                           "actual physical bitwise callback and native execution, including lean_nat_land"]})))


(defn log2-finding [env pool unmatched]
  (let [records (into (core/bool-kernel-records)
                      [[core/record-matches? ["Nat.ble" 1 [1] 0 (core/arrow core/nat (core/arrow core/nat core/bool-type))]]
                       [core/record-matches? ["Nat.div" 1 [1] 0 (core/arrow core/nat (core/arrow core/nat core/nat))]]])
        failures (into (cond-> unmatched
                        (not (core/record-matches? env pool "Init.Data.Nat.Log2" (log2-record))) (conj core/log2))
                       (keep (fn [[match record]] (when-not (match env pool "Init.Prelude" record) (first record))))
                       records)]
    (if (seq failures)
      {:kind "construction_obligation" :rule core/log2-rule
       :reason "the retained binary logarithm fuel application or its supporting declarations have unmatched evidence"
       :unmatched_declarations failures}
      {:kind "conditional_construction" :rule core/log2-rule
       :recursor "Nat.rec" :initial_fuel "original input" :initial_request "original input"
       :guard ["Nat.ble" 2 "current input"] :false_result 0 :zero_fuel_result 0
       :halving_call ["Nat.div" "current input" 2] :halving_divisor_positive true
       :recursive_result "successor of the predecessor hypothesis at the halved input"
       :maximum_recursive_requests_per_step 1
       :checked_declarations (into (conj core/family-declarations core/log2) (map (comp first second)) records)
       :pending_contracts ["complete retained Boolean comparison and division constructions"
                           "actual execution dependencies, including the native binary logarithm route"]})))



(defn- comparison-records []
  (let [left (core/variable :left) right (core/variable :right)
        pred-left (core/variable :pred-left) pred-right (core/variable :pred-right)
        motive-at (fn [a b] (core/call :motive a b))
        comparison-type (core/arrow core/nat (core/arrow core/nat core/bool-type))
        comparison-motive (core/bind :lambda [[nil core/nat]] (core/arrow core/nat core/bool-type))
        below (fn [at] (core/app "Nat.below" [core/one] comparison-motive at))
        worker-args [[:left core/nat] [:below (below left)] [:right core/nat]]
        args [[:left core/nat] [:right core/nat]]
        matcher-args
        (into [[:motive (core/arrow core/nat (core/arrow core/nat [:sort core/u]))]] (conj args
          [:left-zero (core/bind :forall [[:right core/nat]] (motive-at core/nat-zero right))]
          [:right-zero (core/bind :forall [[:pred-left core/nat]] (motive-at (core/succ pred-left) core/nat-zero))]
          [:both-successors (core/bind :forall [[:pred-left core/nat] [:pred-right core/nat]]
                                  (motive-at (core/succ pred-left) (core/succ pred-right)))]))]
    [["Nat.ble" 1 [1] 0 comparison-type
      (core/bind :lambda args (core/app "Nat.brecOn" [core/one] comparison-motive left
                              (core/constant "Nat.ble._f") right))]
     ["Nat.ble._f" 1 [1] 0 (core/bind :forall worker-args core/bool-type)
      (core/bind :lambda worker-args
            (core/app "Nat.ble.match_1" [core/one]
                 (core/bind :lambda args (core/arrow (below left) core/bool-type)) left right
                 (core/bind :lambda [[nil core/nat] [nil (below core/nat-zero)]] (core/constant "Bool.true"))
                 (core/bind :lambda [[:pred-left core/nat] [nil (below (core/succ pred-left))]] (core/constant "Bool.false"))
                 (core/bind :lambda [[:pred-left core/nat] [:pred-right core/nat] [:predecessors (below (core/succ pred-left))]]
                       [:apply [:projection "PProd" 0 (core/variable :predecessors)] pred-right])
                 (core/variable :below)))]
     ["Nat.ble.match_1" 1 [1] 1 (core/bind :forall matcher-args (motive-at left right))
      (core/bind :lambda matcher-args
            (core/app "Nat.casesOn" [core/u] (core/bind :lambda [[:left core/nat]] (motive-at left right)) left
                 (core/call :left-zero right)
                 (core/bind :lambda [[:pred-left core/nat]]
                       (core/app "Nat.casesOn" [core/u]
                            (core/bind :lambda [[:right core/nat]] (motive-at (core/succ pred-left) right)) right
                            (core/call :right-zero pred-left)
                            (core/bind :lambda [[:pred-right core/nat]] (core/call :both-successors pred-left pred-right))))))]]))


(defn- reflected-order-matcher-record []
  (let [bit (core/variable :bit) test (core/variable :test)
        yes (core/constant "Bool.true") no (core/constant "Bool.false")
        branch (fn [flag] (core/arrow (core/eq core/bool-type bit flag) (core/call :motive flag)))
        args [[:motive (core/arrow core/bool-type [:sort core/zero])] [:bit core/bool-type]
              [:yes (branch yes)] [:no (branch no)]]]
    ["Nat.decEq.match_1" 1 [1] 0 (core/bind :forall args (core/call :motive bit))
     (core/bind :lambda args
           [:apply
            [:apply
             (core/bind :lambda [[:test core/bool-type]]
                   (core/app "Bool.casesOn" [core/zero]
                        (core/bind :lambda [[:selected core/bool-type]] (branch (core/variable :selected)))
                        test (core/variable :no) (core/variable :yes)))
             bit]
            (core/app "Eq.refl" [core/one] core/bool-type bit)])]))


(defn- order-decision-records []
  (let [left (core/variable :left) right (core/variable :right)
        yes (core/constant "Bool.true") no (core/constant "Bool.false")
        ordered (core/app "LE.le" [core/zero] core/nat (core/constant "instLENat") left right)
        bit (core/app "Nat.ble" [] left right)
        reflects-order (fn [flag] (core/reflects flag ordered))
        bit-equals (fn [flag] (core/eq core/bool-type bit flag))
        args [[:left core/nat] [:right core/nat]]
        disproved (core/app "Nat.not_le_of_not_ble_eq_true" [] left right
          (core/bind :lambda [[:true-proof (bit-equals yes)]]
                (core/app "Bool.noConfusion" [core/zero] (core/constant "False") yes no
                     (core/app "Eq.rec" [core/zero core/one] core/bool-type bit
                          (core/bind :lambda [[:flag core/bool-type] [nil (bit-equals (core/variable :flag))]]
                                (core/eq core/bool-type (core/variable :flag) no))
                          (core/variable :false-proof) yes (core/variable :true-proof)))))]
    [["Nat.decLe" 1 [1] 0 (core/bind :forall args (core/app "Decidable" [] ordered))
      (core/bind :lambda args (core/app "Decidable.intro" [] ordered bit (core/app "Nat.decLe._proof_1" [] left right)))]
     ["Nat.decLe._proof_1" 2 [] 0 (core/bind :forall args (reflects-order bit))
      (core/bind :lambda args
            (core/app "Nat.decEq.match_1" []
                 (core/bind :lambda [[:flag core/bool-type]] (reflects-order (core/variable :flag))) bit
                 (core/bind :lambda [[:true-proof (bit-equals yes)]]
                       (core/app "Nat.le_of_ble_eq_true" [] left right (core/variable :true-proof)))
                 (core/bind :lambda [[:false-proof (bit-equals no)]] disproved)))]
     (reflected-order-matcher-record)
     (core/natural-lt-decision-record)]))


(defn comparison-finding [env pool unmatched product]
  (let [records (into (into (core/bool-kernel-records) (map #(vector core/record-matches? %) (core/spine-records "Nat")))
                      (map #(vector core/record-matches? %) (comparison-records)))
        failures (into (into (vec unmatched) product)
                       (keep (fn [[match record]] (when-not (match env pool "Init.Prelude" record) (first record))))
                       records)
        rule "natural-structural-order-comparison-v1"]
    (if (seq failures)
      {:kind "construction_obligation" :rule rule
       :reason "the retained natural comparison branch or recursor is unmatched"
       :unmatched_declarations failures}
      {:kind "conditional_construction" :rule rule :recursor "Nat.rec"
       :initial_request ["original left" "original right"]
       :zero_branches [{:when "left is zero" :result true}
                       {:when "left is a successor and right is zero" :result false}]
       :recursive_request ["predecessor of current left" "predecessor of current right"]
       :maximum_recursive_requests_per_step 1
       :checked_declarations (into (into core/family-declarations ["PProd" "PProd.mk" "PUnit" "PUnit.unit"])
                                   (map (comp first second)) records)
       :pending_contracts ["actual execution, including the selected lean_nat_dec_le provider"]})))


(defn order-decision-finding [env pool comparison]
  (let [records (into (core/reflected-decision-kernel-records)
                      (map #(vector core/record-matches? %) (into (core/reflected-decision-records) (order-decision-records))))
        failures (into (vec (:unmatched_declarations comparison))
                       (keep (fn [[match record]] (when-not (match env pool "Init.Prelude" record) (first record))))
                       records)
        rule "natural-reflected-order-decision-v1"]
    (if (seq failures)
      {:kind "construction_obligation" :rule rule
       :reason "the retained comparison or reflected order decision has unmatched evidence"
       :unmatched_declarations failures}
      {:kind "conditional_construction" :rule rule
       :comparison (:rule comparison)
       :weak_order ["Nat.ble" "original left" "original right"]
       :strict_order ["Nat.decLe" "successor of original left" "original right"]
       :reflection_proof "Nat.decLe._proof_1"
       :checked_declarations (into [] (distinct) (concat (:checked_declarations comparison) (map (comp first second) records)))
       :pending_contracts ["admitted reflected proof instances and actual native decision execution"]})))

(defn- subtraction-dispatch-records []
  (core/natural-binary-dispatch-records "Sub" "sub" "hSub" "instSubNat" "Nat.sub"))


(defn- nat-subtraction-records []
  ;; Subtraction uses the original shared multiplication matcher.
  (core/natural-binary-spine-records "Nat.sub" "Nat.mul.match_1" (shapes/nat-numeral 0) identity (fn [result _] (core/app "Nat.pred" [] result))))


(defn subtraction-finding [env pool unmatched product]
  (let [records (concat (core/spine-records "Nat") (nat-subtraction-records) (core/natural-predecessor-records))
        exact (into (core/unit-kernel-records) (core/natural-numeral-records))
        failures (into (into (into (vec unmatched) product)
                             (comp (remove #(core/record-matches? env pool "Init.Prelude" %)) (map first))
                             records)
                       (keep (fn [[match record]] (when-not (match env pool "Init.Prelude" record) (first record))))
                       exact)
        rule "natural-subtraction-structural-fuel-logical-v1"]
    (if (seq failures)
      {:kind "construction_obligation" :rule rule
       :reason "the original natural subtraction has an unmatched retained declaration"
       :unmatched_declarations failures}
      {:kind "conditional_construction" :rule rule
       :recursor "Nat.rec" :structural_input "original subtrahend" :unchanged_input "original minuend"
       :zero_subtrahend_result "original minuend"
       :successor_subtrahend_result ["Nat.pred" "predecessor result at the same minuend"]
       :predecessor_zero_result 0 :predecessor_successor_result "original predecessor field"
       :checked_declarations (into (into (into core/family-declarations ["PProd" "PProd.mk" "PUnit" "PUnit.unit"])
                                        (map first) records)
                                   (map (comp first second)) exact)
       :pending_contracts ["actual selection, operands and execution of lean_nat_sub and lean_nat_pred"]})))


(defn order-zero-contradiction [lower zero-bound zero-proof]
  (let [domain (fn [amount] (core/app "Nat.le" [] lower amount))
        upper (core/variable :order-upper) proof (core/variable :order-proof)
        from-zero (fn [amount] (core/eq core/nat core/nat-zero amount))
        contradiction (fn [amount witness]
                        (core/arrow (core/app "HEq" [core/zero] zero-bound zero-proof (domain amount) witness)
                               (core/constant "False")))
        no-confusion (fn [amount]
                       (core/app "noConfusion_of_Nat" [core/one] core/nat (core/constant "Nat.ctorIdx")
                            core/nat-zero amount (core/variable :order-equality)))]
    (core/app "Nat.le.casesOn" [] lower
         (core/bind :lambda [[:order-upper core/nat] [:order-proof (domain upper)]]
               (core/arrow (from-zero upper) (contradiction upper proof)))
         core/nat-zero zero-proof
         (core/bind :lambda [[:order-equality (from-zero lower)]]
               (core/app "False.elim" [core/zero] (contradiction lower (core/app "Nat.le.refl" [] lower)) (no-confusion lower)))
         (core/bind :lambda [[:order-upper core/nat] [:order-proof (domain upper)] [:order-equality (from-zero (core/succ upper))]]
               (core/app "False.elim" [core/zero]
                    (contradiction (core/succ upper) (core/app "Nat.le.step" [] lower upper proof))
                    (no-confusion (core/succ upper))))
         (core/app "Eq.refl" [core/one] core/nat core/nat-zero) (core/app "HEq.refl" [core/zero] zero-bound zero-proof))))


(defn division-records [entry remainder?]
  (let [worker-name (str entry ".go")
        minor-name (str worker-name "._f")
        dividend (core/variable :dividend) divisor (core/variable :divisor) fuel (core/variable :fuel)
        previous (core/variable :previous) bound (core/variable :bound) positive (core/variable :positive)
        available (core/variable :available) below-value (core/variable :below)
        zero-value (shapes/nat-numeral 0)
        fallback (if remainder? dividend zero-value)
        lt-divisor (core/lt zero-value divisor)
        enough (core/app "LE.le" [core/zero] core/nat (core/constant "instLENat") divisor dividend)
        less (fn [amount] (core/lt dividend amount))
        smaller (core/app "HSub.hSub" [core/zero core/zero core/zero] core/nat core/nat core/nat
                     (core/app "instHSub" [core/zero] core/nat (core/constant "instSubNat")) dividend divisor)
        decide (fn [predicate decision on-true]
                 (core/app "dite" [core/one] core/nat predicate decision on-true
                      (core/bind :lambda [[nil (core/app "Not" [] predicate)]] fallback)))
        inputs [[:dividend core/nat] [:divisor core/nat]]
        prefix [[:divisor core/nat] [:positive lt-divisor]]
        worker (conj prefix [:fuel core/nat] [:dividend core/nat] [:bound (less fuel)])
        result (fn [amount] (core/bind :forall [[:motive-dividend core/nat] [nil (core/lt (core/variable :motive-dividend) amount)]] core/nat))
        motive (core/bind :lambda [[:motive-fuel core/nat]] (result (core/variable :motive-fuel)))
        below (fn [amount] (core/app "Nat.below" [core/one] motive amount))
        minor-prefix (conj prefix [:fuel core/nat] [:below (below fuel)])
        minor (conj minor-prefix [:dividend core/nat] [:bound (less fuel)])
        successor-proof (fn [amount] (less (core/succ amount)))
        request (->> [smaller (core/app "Nat.div_rec_fuel_lemma" [] dividend divisor previous positive available
                                       (core/variable :successor-bound))]
                     (reduce (fn [term arg] [:apply term arg]) [:projection "PProd" 0 (core/variable :successor-below)]))
        step (core/bind :lambda [[:previous core/nat] [:successor-bound (successor-proof previous)]
                            [:successor-below (below (core/succ previous))]]
                   (decide enough (core/app "Nat.decLe" [] divisor dividend)
                     (core/bind :lambda [[:available enough]]
                           (if remainder? request (shapes/nat-add-one request)))))
        motive-at (fn [amount proof] (core/call :motive amount proof))
        matcher-minor (core/bind :forall [[:previous core/nat] [:minor-bound (successor-proof previous)]]
                            (motive-at (core/succ previous) (core/variable :minor-bound)))
        case-fuel (core/variable :case-fuel)
        case-bound (core/variable :case-bound)
        matcher [[:dividend core/nat] [:motive (core/bind :forall [[:case-fuel core/nat] [nil (less case-fuel)]] [:sort core/u])]
                 [:fuel core/nat] [:bound (less fuel)] [:step matcher-minor]]
        zero-bound (less core/nat-zero)
        zero-proof (core/variable :zero-bound)
        impossible (order-zero-contradiction (core/succ dividend) zero-bound zero-proof)
        decrease (conj inputs [:fuel core/nat] [:positive lt-divisor] [:available enough]
                       [:bound (less (shapes/nat-add-one fuel))])]
    [[entry 1 [1] 0 (core/bind :forall inputs core/nat)
      (core/bind :lambda inputs
            (decide lt-divisor (core/app "Nat.decLt" [] zero-value divisor)
              (core/bind :lambda [[:positive lt-divisor]]
                    (core/app worker-name [] divisor positive (core/succ dividend) dividend
                         (core/app "Nat.lt_succ_self" [] dividend)))))]
     [worker-name 1 [1] 0 (core/bind :forall worker core/nat)
      (core/bind :lambda worker
            (core/app "Nat.brecOn" [core/one] motive fuel (core/app minor-name [] divisor positive) dividend bound))]
     [minor-name 1 [1] 0 (core/bind :forall minor core/nat)
      (core/bind :lambda minor
            (core/app "Nat.div.go.match_1" [core/one] dividend
                 (core/bind :lambda [[:case-fuel core/nat] [nil (less case-fuel)]] (core/arrow (below case-fuel) core/nat))
                 fuel bound step below-value))]
     ["Nat.div.go.match_1" 1 [1] 1 (core/bind :forall matcher (motive-at fuel bound))
      (core/bind :lambda matcher
            (core/app "Nat.casesOn" [core/u]
                 (core/bind :lambda [[:case-fuel core/nat]]
                       (core/bind :forall [[:case-bound (less case-fuel)]] (motive-at case-fuel case-bound)))
                 fuel
                 (core/bind :lambda [[:zero-bound zero-bound]]
                       (core/app "False.elim" [core/u] (motive-at core/nat-zero zero-proof) impossible))
                 (core/bind :lambda [[:previous core/nat] [:minor-bound (successor-proof previous)]]
                       (core/call :step previous (core/variable :minor-bound)))
                 bound))]
     ["Nat.div_rec_fuel_lemma" 2 [] 0 (core/bind :forall decrease (core/lt smaller fuel))
      (core/bind :lambda decrease
            (core/app "Nat.lt_of_lt_of_le" [] smaller dividend fuel
                 (core/app "Nat.div_rec_lemma" [] dividend divisor
                      (core/app "And.intro" [] lt-divisor enough positive available))
                 (core/app "Nat.le_of_lt_succ" [] dividend fuel bound)))]]))


(defn division-finding [env pool unmatched product]
  (let [records (into (core/spine-records "Nat") (division-records "Nat.div" false))
        dispatch (subtraction-dispatch-records)
        local-failures (into (into (vec unmatched) product)
                             (comp (remove #(core/record-matches? env pool "Init.Prelude" %)) (map first))
                             records)
        failures (into local-failures
                       (keep (fn [[match record]] (when-not (match env pool "Init.Prelude" record) (first record))))
                       dispatch)
        rule "natural-fuel-division-logical-v1"]
    (if (seq failures)
      {:kind "construction_obligation" :rule rule
       :reason "the original division fuel family has an unmatched retained declaration"
       :unmatched_declarations (vec failures)}
      {:kind "conditional_construction" :rule rule
       :recursor "Nat.rec" :worker "Nat.div.go" :initial_fuel "successor of the original dividend"
       :positive_divisor_guard ["Nat.decLt" 0 "original divisor"]
       :subtraction_guard ["Nat.decLe" "unchanged divisor" "current dividend"]
       :zero_divisor_result 0 :small_dividend_result 0
       :recursive_request ["predecessor fuel" "current dividend minus unchanged divisor" "unchanged divisor"]
       :recursive_result "successor of the predecessor result" :maximum_recursive_requests_per_step 1
       :decrease_proof "Nat.div_rec_fuel_lemma"
       :subtraction_dispatch ["HSub.hSub" "instHSub" "Sub.sub" "instSubNat" "Nat.sub"]
       :checked_declarations (into (into (into core/family-declarations ["PProd" "PProd.mk" "PUnit" "PUnit.unit"])
                                        (map first) records)
                                   (map (comp first second)) dispatch)
       :pending_contracts ["admitted original order, arithmetic and proof inputs"
                           "actual selected execution, including lean_nat_div"]})))


(defn- list-length-records []
  (let [alpha (core/variable :alpha) input (core/variable :input) n (core/variable :accumulator)
        head (core/variable :head) tail (core/variable :tail)
        list-type (core/app "List" [core/u] alpha)
        nil-list (core/app "List.nil" [core/u] alpha)
        cons-list (core/app "List.cons" [core/u] alpha head tail)
        fields [[:head alpha] [:tail list-type]]
        prefix [[:alpha [:sort [:successor core/u]]] [:input list-type]]
        accumulator [:accumulator core/nat]
        result (core/arrow core/nat core/nat)
        motive (core/bind :lambda [[nil list-type]] result)
        below #(core/app "List.below" [core/one core/u] alpha motive %)
        spine [:spine (below input)]
        match-motive (core/bind :lambda [[:at list-type] [nil core/nat]] (core/arrow (below (core/variable :at)) core/nat))
        nil-case (core/bind :lambda [accumulator [nil (below nil-list)]] n)
        cons-case (core/bind :lambda (into fields [accumulator [:spine (below cons-list)]])
                        [:apply [:projection "PProd" 0 (core/variable :spine)] (core/succ n)])
        matcher "List.lengthTRAux.match_1"
        matched (fn [xs] (core/call :motive xs n))
        args [[:alpha [:sort [:successor core/u]]] [:motive (core/arrow list-type (core/arrow core/nat [:sort core/v]))]
              [:input list-type] accumulator
              [:nil (core/bind :forall [accumulator] (matched nil-list))]
              [:cons (core/bind :forall (conj fields accumulator) (matched cons-list))]]]
    [["List.lengthTR" 1 [1] 1 (core/bind :forall prefix core/nat)
      (core/bind :lambda prefix (core/app "List.lengthTRAux" [core/u] alpha input (shapes/nat-numeral 0)))]
     ["List.lengthTRAux" 1 [1] 1 (core/bind :forall prefix result)
      (core/bind :lambda (conj prefix accumulator)
            (core/app "List.brecOn" [core/one core/u] alpha motive input (core/app "List.lengthTRAux._f" [core/u] alpha) n))]
     ["List.lengthTRAux._f" 1 [1] 1 (core/bind :forall (conj prefix spine) result)
      (core/bind :lambda (into prefix [spine accumulator])
            (core/app matcher [core/u [:successor core/u]] alpha match-motive input n nil-case cons-case (core/variable :spine)))]
     [matcher 1 [1] 2 (core/bind :forall args (matched input))
      (core/bind :lambda args
            (core/app "List.casesOn" [core/v core/u] alpha (core/bind :lambda [[:at list-type]] (matched (core/variable :at)))
                 input (core/call :nil n) (core/bind :lambda fields (core/call :cons head tail n))))]]))


(defn- list-length-contract [local operators]
  {:owner "Init.Prelude" :entry "List.lengthTR" :accumulator "List.lengthTRAux"
   :recursor "List.rec" :initial 0 :nil "return the current accumulator"
   :cons {:recursive-field 1 :successor "Nat.succ"}
   :checked-declarations (into ["List" "List.nil" "List.cons" "List.rec" "Nat.succ"
                                "PProd" "PProd.mk" "PUnit" "PUnit.unit"]
                               (map first) (concat local operators))})


(defn retained-list-length
  "Check the original Prelude list length from zero and its immediate-tail successor recurrence."
  [env pool]
  (let [local (list-length-records)
        operators (core/spine-records "List")]
    (when (and (empty? (core/unmatched-list env pool)) (empty? (core/unmatched-spine-product env pool))
               (core/constructor-matches? env pool "Init.Prelude" ["Nat.succ" "Nat" 0 1 0 1 (core/arrow core/nat core/nat)])
               (every? #(core/record-matches? env pool "Init.Prelude" %) (concat local operators)))
      (list-length-contract local operators))))


(defn retained-list-length?
  "Check the transport of the original Prelude list length construction contract."
  [record]
  (= record (list-length-contract (list-length-records) (core/spine-records "List"))))


(def sub-two-pow-owner "Purelib.Data.Nat.Multiplication")


(defn retained-sub-two-pow
  "Match the original dyadic subtraction, its predecessor callback, and its pointwise law."
  [env pool]
  (let [entry (str sub-two-pow-owner ".subTwoPow")
        loop-name (str entry ".loop")
        worker (str loop-name "._f")
        matcher (str loop-name ".match_1")
        law (str sub-two-pow-owner ".subTwoPow_eq")
        exponent (core/variable :exponent) request (core/variable :request) width (core/variable :width)
        previous (core/variable :previous) spine (core/variable :spine)
        zero-nat (shapes/nat-numeral 0)
        one-nat (shapes/nat-numeral 1)
        binary (core/arrow core/nat (core/arrow core/nat core/nat))
        motive (core/bind :lambda [[nil core/nat]] binary)
        below #(core/app "Nat.below" [core/one] motive %)
        natural-op (fn [heterogeneous instance operator left right]
                     (core/app heterogeneous [core/zero core/zero core/zero] core/nat core/nat core/nat
                          (core/app instance [core/zero] core/nat (core/constant operator)) left right))
        subtraction #(natural-op "HSub.hSub" "instHSub" "instSubNat" %1 %2)
        double-width (natural-op "HAdd.hAdd" "instHAdd" "instAddNat" width width)
        saturated (core/app "LE.le" [core/zero] core/nat (core/constant "instLENat") request width)
        base (core/bind :lambda [[:request core/nat] [:width core/nat] [nil (below zero-nat)]]
                   (subtraction request width))
        step (core/bind :lambda [[:previous core/nat] [:request core/nat] [:width core/nat] [:spine (below (core/succ previous))]]
                   (core/app "ite" [core/one] core/nat saturated (core/app "Nat.decLe" [] request width) zero-nat
                        [:apply [:apply [:projection "PProd" 0 spine] request] double-width]))
        args [[:request core/nat] [:exponent core/nat]]
        loop-args [[:exponent core/nat] [:request core/nat] [:width core/nat]]
        callback [[:exponent core/nat] [:spine (below exponent)] [:request core/nat] [:width core/nat]]
        match-motive (core/bind :lambda loop-args (core/arrow (below exponent) core/nat))
        branch-type (fn [value] (core/call :motive value request width))
        case-binders (into [[:motive (core/arrow core/nat (core/arrow core/nat (core/arrow core/nat [:sort core/u])))]] loop-args)
        case-binders (into case-binders
                           [[:empty (core/bind :forall [[:request core/nat] [:width core/nat]] (branch-type zero-nat))]
                            [:next (core/bind :forall [[:previous core/nat] [:request core/nat] [:width core/nat]]
                                         (branch-type (core/succ previous)))]])
        case-body (core/app "Nat.casesOn" [core/u] (core/bind :lambda [[:exponent core/nat]] (branch-type exponent))
                       exponent (core/call :empty request width)
                       (core/bind :lambda [[:previous core/nat]] (core/call :next previous request width)))
        reference (core/app entry [] request exponent)
        records [[entry 1 [1] 0 binary (core/bind :lambda args (core/app loop-name [] exponent request one-nat))]
                 [loop-name 1 [1] 0 (core/bind :forall loop-args core/nat)
                  (core/bind :lambda loop-args (core/app "Nat.brecOn" [core/one] motive exponent (core/constant worker) request width))]
                 [worker 1 [1] 0 (core/bind :forall callback core/nat)
                  (core/bind :lambda callback (core/app matcher [core/one] match-motive exponent request width base step spine))]
                 [matcher 1 [1] 1 (core/bind :forall case-binders (branch-type exponent))
                  (core/bind :lambda case-binders case-body)]
                 [law 2 [] 0 (core/bind :forall args
                                   (core/eq core/nat reference
                                       (subtraction request (core/app "Nat.pow" [] (shapes/nat-numeral 2) exponent))))
                  nil]]
        core (core/spine-records "Nat")]
    (when (and (every? #(core/record-matches? env pool sub-two-pow-owner %) records)
               (empty? (core/unmatched-family env pool))
               (empty? (core/unmatched-spine-product env pool))
               (every? #(core/record-matches? env pool "Init.Prelude" %) core))
      {:owner sub-two-pow-owner :pointwise-law law :recursor "Nat.brecOn"
       :kernel-recursor "Nat.rec" :recursive-projection ["PProd" 0]
       :kernel-parts (mapv (fn [owner]
                             (let [^purelib.artifacts.imports.Module module (get-in env [:state owner :module])]
                               {:owner owner
                                :artifacts (mapv (fn [^purelib.artifacts.bytes.Region part]
                                                   (b/verify! part)
                                                   {:path (str (.-path part)) :sha256 (.-sha part)})
                                                 (.-roots module))}))
                           [sub-two-pow-owner "Init.Prelude"])
       :declarations (into (into core/family-declarations ["PProd" "PProd.mk" "PUnit" "PUnit.unit"])
                           (map first) (concat core records))})))

