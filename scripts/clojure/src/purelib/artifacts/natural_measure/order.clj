(ns purelib.artifacts.natural-measure.order
  "Logical admission for Nat order, equality, disjointness, addition, reflection, and conditional-equation proofs."
  (:require [purelib.artifacts.expression-shapes :as shapes]
            [purelib.artifacts.natural-measure.arithmetic :as arithmetic]
            [purelib.artifacts.natural-measure.core :as core]
            [purelib.artifacts.structural-fields :as structural]))

(set! *warn-on-reflection* true)

(defn- division-decrease-records [positive le minus]
  (let [dividend (core/variable :dividend) divisor (core/variable :divisor) fuel (core/variable :fuel)
        start (core/variable :start) middle (core/variable :middle) end (core/variable :end)
        matcher "_private.Init.Prelude.0.Nat.div_rec_lemma.match_1_1"
        first-claim (positive divisor)
        second-claim (le divisor dividend)
        premise (core/app "And" [] first-claim second-claim)
        input [[:dividend core/nat] [:divisor core/nat]]
        fields [[:positive first-claim] [:available second-claim]]
        positive-proof (core/variable :positive) available-proof (core/variable :available)
        proof (core/variable :proof)
        reduced (core/lt (minus dividend divisor) dividend)
        transitive "Nat.lt_of_lt_of_le"
        nat0 (shapes/nat-numeral 0)
        minor (core/bind :forall fields (core/call :motive (core/app "And.intro" [] first-claim second-claim
                                                       positive-proof available-proof)))
        match-args (into input [[:motive (core/arrow premise [:sort core/zero])] [:proof premise] [:branch minor]])
        transitive-args [[:start core/nat] [:middle core/nat] [:end core/nat]]
        predecessor-args [[:dividend core/nat] [:fuel core/nat]]]
    [["Nat.div_rec_lemma" 2 [] 0 (core/bind :forall (conj input [:proof premise]) reduced)
      (core/bind :lambda (conj input [:proof premise])
            (core/app matcher [] dividend divisor (core/bind :lambda [[nil premise]] reduced) proof
                 (core/bind :lambda fields
                       (core/app "Nat.sub_lt" [] dividend divisor
                            (core/app transitive [] nat0 divisor dividend positive-proof available-proof)
                            positive-proof))))]
     [matcher 1 [1] 0 (core/bind :forall match-args (core/call :motive proof))
      (core/bind :lambda match-args
            (core/app "And.casesOn" [core/zero] first-claim second-claim
                 (core/bind :lambda [[:case premise]] (core/call :motive (core/variable :case))) proof
                 (core/bind :lambda fields (core/call :branch positive-proof available-proof))))]
     [transitive 2 [] 0 (core/bind :forall transitive-args (core/arrow (core/lt start middle) (core/arrow (le middle end) (core/lt start end))))
      (core/bind :lambda transitive-args (core/app "Nat.le_trans" [] (core/succ start) middle end))]
     ["Nat.le_of_lt_succ" 2 [] 0 (core/bind :forall predecessor-args (core/arrow (core/lt dividend (core/succ fuel)) (le dividend fuel)))
      (core/bind :lambda predecessor-args (core/app "Nat.le_of_succ_le_succ" [] dividend fuel))]]))


(defn- sub-lt-records [positive _le minus]
  (let [minuend (core/variable :minuend) subtrahend (core/variable :subtrahend)
        left (core/variable :left) right (core/variable :right)
        pl (core/variable :positive-left) pr (core/variable :positive-right)
        ql (core/variable :case-left) qr (core/variable :case-right)
        zero-value (shapes/nat-numeral 0)
        smaller #(core/lt (minus %1 %2) %1)
        inputs [[:minuend core/nat] [:subtrahend core/nat] [:positive-left (positive minuend)] [:positive-right (positive subtrahend)]]
        left-zero [[:right core/nat] [:case-left (positive zero-value)] [:case-right (positive right)]]
        right-zero [[:left core/nat] [:case-left (positive (core/succ left))] [:case-right (positive zero-value)]]
        both-succ [[:left core/nat] [:right core/nat] [:case-left (positive (core/succ left))] [:case-right (positive (core/succ right))]]
        matcher "_private.Init.Prelude.0.Nat.sub_lt.match_1_1"
        motive [:motive (core/bind :forall inputs [:sort core/zero])]
        match-args (into [motive] (concat inputs
                     [[:left-zero (core/bind :forall left-zero (core/call :motive zero-value right ql qr))]
                      [:right-zero (core/bind :forall right-zero (core/call :motive (core/succ left) zero-value ql qr))]
                      [:both-succ (core/bind :forall both-succ (core/call :motive (core/succ left) (core/succ right) ql qr))]]))
        irreflexive #(core/app "Nat.lt_irrefl" [] %)
        contradiction #(core/app "absurd" [core/zero] (positive zero-value) (smaller %1 %2) %3 (irreflexive zero-value))
        earlier (minus left right)
        current (minus (core/succ left) (core/succ right))
        below-successor (core/lt earlier (core/succ left))
        rewritten (core/variable :rewritten)
        transport (core/app "Eq.rec" [core/zero core/one] core/nat earlier
                       (core/bind :lambda [[:rewritten core/nat] [nil (core/eq core/nat earlier rewritten)]] (core/lt rewritten (core/succ left)))
                       [:let :below below-successor
                        (core/app "Nat.lt_succ_of_le" [] earlier left (core/app "Nat.sub_le" [] left right))
                        (core/variable :below)]
                       current
                       (core/app "Eq.symm" [core/one] core/nat current earlier (core/app "Nat.succ_sub_succ_eq_sub" [] left right)))
        cases (fn [major result base step] (core/app "Nat.casesOn" [core/zero] result major base step))
        left-match (core/bind :lambda [[:left core/nat]]
                         (core/bind :forall [[:case-left (positive left)]]
                               (core/call :motive left subtrahend ql pr)))
        right-match (core/bind :lambda [[:right core/nat]]
                          (core/bind :forall [[:case-right (positive right)]]
                                (core/call :motive (core/succ left) right ql qr)))
        step (core/bind :lambda [[:left core/nat] [:case-left (positive (core/succ left))]]
                   [:apply (cases subtrahend right-match
                                  (core/bind :lambda [[:case-right (positive core/nat-zero)]] (core/call :right-zero left ql qr))
                                  (core/bind :lambda [[:right core/nat] [:case-right (positive (core/succ right))]]
                                        (core/call :both-succ left right ql qr)))
                    pr])]
    [["Nat.sub_lt" 2 [] 0 (core/bind :forall inputs (smaller minuend subtrahend))
      (core/bind :lambda inputs
            (core/app matcher [] (core/bind :lambda inputs (smaller minuend subtrahend)) minuend subtrahend pl pr
                 (core/bind :lambda left-zero (contradiction zero-value right ql))
                 (core/bind :lambda right-zero (contradiction (core/succ left) zero-value qr))
                 (core/bind :lambda both-succ transport)))]
     [matcher 1 [1] 0 (core/bind :forall match-args (core/call :motive minuend subtrahend pl pr))
      (core/bind :lambda match-args
            [:apply (cases minuend left-match
                           (core/bind :lambda [[:case-left (positive core/nat-zero)]] (core/call :left-zero subtrahend ql pr))
                           step)
             pl])]]))


(defn- sub-lt-support-records [le minus]
  (let [minuend (core/variable :minuend) subtrahend (core/variable :subtrahend)
        pred (core/variable :pred) earlier (core/variable :earlier)
        inputs [[:minuend core/nat] [:subtrahend core/nat]]
        shift-eq #(core/eq core/nat (minus (core/succ minuend) (core/succ %)) (minus minuend %))
        bound #(le (minus minuend %) minuend)
        pred-form (core/app "Nat.sub" [] minuend pred)]
    [["Nat.succ_sub_succ_eq_sub" 2 [] 0 (core/bind :forall inputs (shift-eq subtrahend))
      (core/bind :lambda inputs
            (core/app "Nat.rec" [core/zero] (core/bind :lambda [[:pred core/nat]] (shift-eq pred))
                 (core/app "rfl" [core/one] core/nat (minus (core/succ minuend) (core/succ core/nat-zero)))
                 (core/bind :lambda [[:pred core/nat] [:earlier (shift-eq pred)]]
                       (core/app "congrArg" [core/one core/one] core/nat core/nat
                            (core/app "Nat.sub" [] (core/succ minuend) (shapes/nat-add-one pred))
                            pred-form (core/constant "Nat.pred") earlier))
                 subtrahend))]
     ["Nat.sub_le" 2 [] 0 (core/bind :forall inputs (bound subtrahend))
      (core/bind :lambda inputs
            (core/app "Nat.rec" [core/zero] (core/bind :lambda [[:pred core/nat]] (bound pred))
                 (core/app "Nat.le_refl" [] (minus minuend core/nat-zero))
                 (core/bind :lambda [[:pred core/nat] [:earlier (bound pred)]]
                       (core/app "Nat.le_trans" [] (minus minuend (core/succ pred)) pred-form minuend
                            (core/app "Nat.pred_le" [] pred-form) earlier))
                 subtrahend))]
     ["Nat.lt_succ_of_le" 2 [] 0 (core/bind :forall inputs (core/arrow (le minuend subtrahend) (core/lt minuend (core/succ subtrahend))))
      (core/bind :lambda inputs (core/app "Nat.succ_le_succ" [] minuend subtrahend))]
     (core/natural-strict-irreflexivity-record)]))


(defn division-decrease-finding [env pool unmatched]
  (let [le #(core/app "LE.le" [core/zero] core/nat (core/constant "instLENat") %1 %2)
        positive #(core/lt (shapes/nat-numeral 0) %)
        minus #(core/app "HSub.hSub" [core/zero core/zero core/zero] core/nat core/nat core/nat
                     (core/app "instHSub" [core/zero] core/nat (core/constant "instSubNat")) %1 %2)
        records (concat (core/conjunction-records)
                        (map #(vector core/record-matches? %)
                             (concat [(peek (core/spine-records "Nat"))]
                                     (division-decrease-records positive le minus)
                                     (sub-lt-records positive le minus)
                                     (sub-lt-support-records le minus))))
        failures (into (vec unmatched)
                       (core/unmatched-records env pool (map #(into ["Init.Prelude"] %) records)))
        rule "natural-division-subtraction-decrease-logical-v1"]
    (if (seq failures)
      {:kind "construction_obligation" :rule rule
       :reason "the original positive-subtraction decrease proof has unmatched retained declarations"
       :unmatched_declarations failures}
      {:kind "conditional_construction" :rule rule
       :premises ["zero below divisor" "divisor at most dividend"]
       :premise_elimination ["And.casesOn" 0 1]
       :strict_bound ["Nat.sub_lt" "dividend minus divisor" "dividend"]
       :order_bridges ["Nat.lt_of_lt_of_le" "Nat.le_of_lt_succ"]
       :subtraction_cases ["zero minuend" "successor minuend and zero subtrahend" "both successors"]
       :positive_case ["Nat.sub_le" "Nat.lt_succ_of_le" "Eq.rec" "Nat.succ_sub_succ_eq_sub"]
       :subtraction_support_recursor "Nat.rec"
       :checked_declarations (into core/family-declarations (map (comp first second)) records)
       :pending_contracts ["admitted original order, arithmetic and proposition instances"
                           "actual selected operations where used computationally"]})))


(defn- natural-order-dictionary-records [name projection relation-name]
  (let [carrier (core/variable :carrier)
        parameters [[:carrier (core/type-at core/u)]]
        relation (core/arrow carrier (core/arrow carrier [:sort core/zero]))
        constructor (str name ".mk")
        instance (str "inst" name "Nat")
        class (core/app name [core/u] carrier)
        fields (conj parameters [:self class])]
    [[core/data-matches? [name [0 0 0] 1 1 [constructor] (core/bind :forall parameters (core/type-at core/u))]]
     [core/constructor-matches? [constructor name 1 0 1 1 (core/bind :forall (conj parameters [nil relation]) class)]]
     [core/record-matches? [(str name "." projection) 1 [1] 1 (core/bind :forall fields relation)
                       (core/bind :lambda fields [:projection name 0 (core/variable :self)])]]
     [core/record-matches? [instance 1 [1] 0 (core/app name [core/zero] core/nat)
                       (core/app constructor [core/zero] core/nat (core/constant relation-name))]]]))


(defn- natural-le-dictionary-records []
  (natural-order-dictionary-records "LE" "le" "Nat.le"))


(defn- natural-le-succ-record [le]
  (let [value (core/variable :value)
        input [[:value core/nat]]]
    ["Nat.le_succ" 2 [] 0 (core/bind :forall input (le value (core/succ value)))
     (core/bind :lambda input
           (core/app "Nat.le.step" [] value value (core/app "Nat.le.refl" [] value)))]))


(defn- predecessor-bound-records []
  (let [value (core/variable :value)
        predecessor (core/variable :predecessor)
        input [[:value core/nat]]
        matcher "_private.Init.Prelude.0.Nat.pred_le.match_1_1"
        pred #(core/app "Nat.pred" [] %)
        le #(core/app "LE.le" [core/zero] core/nat (core/constant "instLENat") %1 %2)]
    [["Nat.pred_le" 2 [] 0 (core/bind :forall input (le (pred value) value))
      (core/bind :lambda input
            (core/app matcher [] (core/bind :lambda input (le (pred value) value)) value
                 (core/bind :lambda [[nil (core/constant "Unit")]] (core/app "Nat.le.refl" [] (pred core/nat-zero)))
                 (core/bind :lambda [[:predecessor core/nat]] (core/app "Nat.le_succ" [] (pred (core/succ predecessor))))))]
     (natural-le-succ-record le)
     (core/natural-zero-successor-matcher matcher 0 core/zero core/nat-zero)]))


(defn- indexed-proof-checked? [env pool observe name rule recursor]
  (let [ref (core/declaration env pool "Init.Prelude" name)
        indexed (when ref (first (observe ref)))]
    (= [rule "conditional_construction" recursor] ((juxt :rule :kind :recursor) indexed))))


(defn- natural-order-predecessor-support-records []
  (concat (filter (comp #{"PUnit" "PUnit.unit"} first second) (core/product-kernel-records))
          (core/unit-kernel-records) (core/natural-numeral-records) (natural-le-dictionary-records)
          (map #(vector core/record-matches? %)
               (cons (peek (core/spine-records "Nat")) (core/natural-predecessor-records)))))


(defn predecessor-bound-finding [env pool unmatched]
  (let [indexed-checked? (indexed-proof-checked? env pool (structural/reader env) "Nat.le"
                                                 "structural-indexed-natural-order-proof-v1" "Nat.le.rec")
        records (concat (natural-order-predecessor-support-records)
                        (map #(vector core/record-matches? %) (predecessor-bound-records)))
        failures (into (cond-> (vec unmatched) (not indexed-checked?) (conj "Nat.le"))
                       (core/unmatched-records env pool (map #(into ["Init.Prelude"] %) records)))
        rule "natural-predecessor-bound-logical-v1"]
    (if (seq failures)
      {:kind "construction_obligation" :rule rule
       :reason "the original predecessor order proof has unmatched retained declarations"
       :unmatched_declarations failures}
      {:kind "conditional_construction" :rule rule
       :recursor "Nat.rec" :major "original Nat.pred argument"
       :order_dispatch ["LE.le" "instLENat" "Nat.le"]
       :zero_case ["Nat.le.refl" "Nat.pred Nat.zero"]
       :successor_case ["Nat.le_succ" "Nat.pred of the original successor"]
       :checked_declarations (into (into core/family-declarations ["Nat.le" "Nat.le.refl" "Nat.le.step" "Nat.le.rec"])
                                   (map (comp first second)) records)
       :pending_contracts ["actual selected predecessor execution where used by computational callers"]})))


(defn- natural-order-below-records []
  (let [lower (core/variable :lower) index (core/variable :index) proof (core/variable :proof)
        previous (core/variable :previous) child (core/variable :child)
        motive (core/variable :motive) stored (core/variable :stored) claim (core/variable :claim)
        order #(core/app "Nat.le" [] lower %)
        direct #(core/call :motive %1 %2)
        below #(core/app "Nat.le.below" [] lower motive %1 %2)
        at [[:index core/nat] [:proof (order index)]]
        fields [[:previous core/nat] [:child (order previous)]]
        prefix [[:lower core/nat] [:motive (core/bind :forall at [:sort core/zero])]]
        start-proof (core/app "Nat.le.refl" [] lower)
        start (core/app "Nat.le.below.refl" [] lower motive)
        branch-proof (core/app "Nat.le.step" [] lower previous child)
        stored-fields (conj fields [:stored (below previous child)] [:claim (direct previous child)])
        next-proof (core/app "Nat.le.below.step" [] lower motive previous child stored claim)
        branch-index (core/variable :branch-index) branch-input (core/variable :branch-input)
        minor (core/bind :forall [[:branch-index core/nat] [:branch-input (order branch-index)]
                             [nil (below branch-index branch-input)]]
                    (direct branch-index branch-input))
        entry (into prefix (conj at [:branch minor]))
        proof-spine (core/app "Nat.le.rec" [] lower (core/app "Nat.le.below" [] lower motive) start
                         (core/bind :lambda (conj fields [:stored (below previous child)])
                               (core/app "Nat.le.below.step" [] lower motive previous child stored
                                    (core/call :branch previous child stored)))
                         index proof)
        cases-result #(core/call :cases-motive %1 %2 %3)
        cases (into (conj prefix [:cases-motive (core/bind :forall (conj at [nil (below index proof)]) [:sort core/zero])])
                    (conj at [:packed (below index proof)]
                          [:base (cases-result lower start-proof start)]
                          [:step (core/bind :forall stored-fields
                                      (cases-result (core/succ previous) branch-proof next-proof))]))
        packed (core/variable :packed)]
    [[core/record-matches? ["Nat.le.below" 5 [1 0 0] 0 (core/bind :forall (into prefix at) [:sort core/zero])]]
     [core/constructor-matches? ["Nat.le.below.refl" "Nat.le.below" 0 0 2 0
                            (core/bind :forall prefix (below lower start-proof))]]
     [core/constructor-matches? ["Nat.le.below.step" "Nat.le.below" 0 1 2 4
                            (core/bind :forall (into prefix stored-fields) (below (core/succ previous) branch-proof))]]
     [core/record-matches? ["Nat.le.brecOn" 2 [] 0 (core/bind :forall entry (direct index proof))
                       (core/bind :lambda entry (core/call :branch index proof proof-spine))]]
     [core/record-matches? ["Nat.le.below.casesOn" 1 [1] 0 (core/bind :forall cases (cases-result index proof packed))
                       (core/bind :lambda cases
                             (core/app "Nat.le.below.rec" [] lower motive (core/variable :cases-motive) (core/variable :base)
                                  (core/bind :lambda (conj stored-fields [nil (cases-result previous child stored)])
                                        (core/call :step previous child stored claim))
                                  index proof packed))]]]))


(def ^:private natural-transitivity-matcher "_private.Init.Prelude.0.Nat.le_trans.match_1_10")


(defn- reverse-proof-equality [type before after equality]
  (core/app "Eq.symm" [core/zero] type before after
       (core/app "eq_of_heq" [core/zero] type before after equality)))


(defn- indexed-order-below-transport
  [order raw-order below result [original-index original-proof original-pack] [index proof packed] answer]
  ;; Each constructor case transports its index, order proof, and packed result.
  (let [heq #(core/app "HEq" [core/zero] %1 %2 %3 %4)
        proof-domain (order index)
        pack-domain (below index proof)
        proof-equivalence (fn [index-at witness]
                            (heq (order index-at) witness (raw-order index) proof))
        pack-equivalence (fn [index-at witness carrier]
                            (heq (below index-at witness) carrier pack-domain packed))
        target (core/variable :target) target-proof (core/variable :target-proof) target-pack (core/variable :target-pack)
        index-motive (core/bind :lambda [[:target core/nat]]
                           (core/bind :forall [[:target-proof (order target)] [:target-pack (below target target-proof)]
                                          [nil (proof-equivalence target target-proof)]
                                          [nil (pack-equivalence target target-proof target-pack)]]
                                 (result target target-proof target-pack)))
        target-proof-motive (core/bind :lambda [[:target-proof proof-domain]]
                                  (core/bind :forall [[:target-pack (below index target-proof)]
                                                 [nil (pack-equivalence index target-proof target-pack)]]
                                        (result index target-proof target-pack)))
        pack-motive (core/bind :lambda [[:target-pack pack-domain]] (result index proof target-pack))
        proof-at (core/variable :proof-at) pack-at (core/variable :pack-at) pack-on-original (core/variable :pack-on-original)
        pack-cast (core/app "Eq.ndrec" [core/zero core/zero] pack-domain packed pack-motive answer pack-on-original
                       (reverse-proof-equality pack-domain pack-on-original packed (core/variable :pack-eq)))
        proof-cast (core/app "Eq.ndrec" [core/zero core/zero] proof-domain proof target-proof-motive
                        (core/bind :lambda [[:pack-on-original pack-domain]
                                       [:pack-eq (pack-equivalence index proof pack-on-original)]]
                              pack-cast)
                        proof-at (reverse-proof-equality proof-domain proof-at proof (core/variable :proof-eq)) pack-at)]
    (core/bind :lambda [[:upper-eq (core/eq core/nat original-index index)]]
          (core/app "Eq.ndrec" [core/zero core/one] core/nat index index-motive
               (core/bind :lambda [[:proof-at proof-domain] [:pack-at (below index proof-at)]
                              [:proof-eq (proof-equivalence index proof-at)]]
                     proof-cast)
               original-index (core/app "Eq.symm" [core/one] core/nat original-index index (core/variable :upper-eq))
               original-proof original-pack))))


(defn- indexed-order-below-match
  [lower below-motive order raw-order below result [index proof packed] base step]
  (let [case-index (core/variable :case-index) case-proof (core/variable :case-proof) case-pack (core/variable :case-pack)
        case-motive (core/bind :lambda [[:case-index core/nat] [:case-proof (raw-order case-index)]
                                  [:case-pack (below case-index case-proof)]]
                          (core/bind :forall [[nil (core/eq core/nat index case-index)]
                                        [nil (core/app "HEq" [core/zero] (order index) proof
                                                  (raw-order case-index) case-proof)]
                                        [nil (core/app "HEq" [core/zero] (below index proof) packed
                                                  (below case-index case-proof) case-pack)]]
                                (result index proof packed)))
        apply-evidence (fn [term argument] [:apply term argument])]
    (reduce apply-evidence
            (core/app "Nat.le.below.casesOn" [] lower below-motive case-motive index proof packed base step)
            [(core/app "Eq.refl" [core/one] core/nat index)
             (core/app "HEq.refl" [core/zero] (order index) proof)
             (core/app "HEq.refl" [core/zero] (below index proof) packed)])))


(defn- natural-transitivity-records []
  (let [start (core/variable :start) middle (core/variable :middle)
        index (core/variable :index) first-proof (core/variable :first-proof)
        second-proof (core/variable :second-proof) packed (core/variable :packed)
        previous (core/variable :previous) child (core/variable :child)
        induction (core/variable :induction)
        le #(core/app "LE.le" [core/zero] core/nat (core/constant "instLENat") %1 %2)
        order (partial le middle)
        raw-order #(core/app "Nat.le" [] middle %)
        first-domain (le start middle)
        result (fn [at] (le start at))
        arguments [[:start core/nat] [:middle core/nat]]
        proof-inputs (fn [index-slot first-slot second-slot]
                       [[index-slot core/nat] [first-slot first-domain] [second-slot (order (core/variable index-slot))]])
        input-tail (proof-inputs :index :first-proof :second-proof)
        result-inputs (proof-inputs :result-index :result-first :result-second)
        result-fn (core/bind :forall result-inputs [:sort core/zero])
        result-body (core/bind :lambda result-inputs (result (core/variable :result-index)))
        below-motive (core/bind :lambda [[:below-index core/nat] [:below-proof (order (core/variable :below-index))]]
                           (core/bind :forall [[:below-first first-domain]]
                                 (core/call :result-type (core/variable :below-index) (core/variable :below-first) (core/variable :below-proof))))
        below #(core/app "Nat.le.below" [] middle below-motive %1 %2)
        inputs (into arguments input-tail)
        step-binders [[:step-first first-domain] [:previous core/nat] [:child (raw-order previous)]
                      [:tail (below previous child)]
                      [:induction (core/bind :forall [[:induction-first first-domain]]
                                        (core/call :result-type previous (core/variable :induction-first) child))]]
        on-refl (core/bind :lambda [[:refl-first first-domain]] (core/variable :refl-first))
        on-step (core/bind :lambda step-binders
                      (core/app "Nat.le.step" [] start previous (core/call :induction (core/variable :step-first))))
        match-inputs (proof-inputs :match-index :match-first :match-second)
        match-index (core/variable :match-index) match-second (core/variable :match-second)
        match-tail (conj match-inputs [:match-pack (below match-index match-second)])
        match-motive (core/bind :lambda match-tail (result match-index))
        minor-index (core/variable :minor-index) minor-second (core/variable :minor-second)
        body [:let :result-type result-fn result-body
              [:apply (core/app "Nat.le.brecOn" [] middle below-motive index second-proof
                           (core/bind :lambda [[:minor-index core/nat] [:minor-second (order minor-index)]
                                          [:minor-pack (below minor-index minor-second)] [:minor-first first-domain]]
                                 (core/app natural-transitivity-matcher [] start middle (core/variable :result-type)
                                      match-motive minor-index (core/variable :minor-first) minor-second (core/variable :minor-pack)
                                      on-refl on-step)))
               first-proof]]
        motive-result #(core/call :motive %1 first-proof %2 %3)
        match-step (core/succ previous)
        refl-proof (core/app "Nat.le.refl" [] middle)
        refl-pack (core/app "Nat.le.below.refl" [] middle below-motive)
        step-proof (core/app "Nat.le.step" [] middle previous child)
        step-pack (core/app "Nat.le.below.step" [] middle below-motive previous child (core/variable :tail) induction)
        minor-base (core/bind :forall [[:refl-first first-domain]]
                         (core/call :motive middle (core/variable :refl-first) refl-proof refl-pack))
        minor-step (core/bind :forall step-binders
                         (core/call :motive match-step (core/variable :step-first) step-proof step-pack))
        match-prefix (into (conj arguments [:result-type result-fn]
                                 [:motive (core/bind :forall match-tail [:sort core/zero])])
                           (conj input-tail [:packed (below index second-proof)] [:refl minor-base] [:step minor-step]))
        known-result (motive-result index second-proof packed)
        transport (partial indexed-order-below-transport order raw-order below motive-result
                           [index second-proof packed])
        refl (transport [middle refl-proof refl-pack] (core/call :refl first-proof))
        step (core/bind :lambda (subvec step-binders 1)
                   (transport [match-step step-proof step-pack]
                              (core/call :step first-proof previous child (core/variable :tail) induction)))
        match-body (indexed-order-below-match middle below-motive order raw-order below motive-result
                                             [index second-proof packed] refl step)]
    [["Nat.le_trans" 2 [] 0 (core/bind :forall inputs (result index)) (core/bind :lambda inputs body)]
     [natural-transitivity-matcher 1 [1] 0 (core/bind :forall match-prefix known-result)
      (core/bind :lambda match-prefix match-body)]]))


(defn- unmatched-indexed-order-families [env pool]
  (let [reader (structural/reader env)]
    (keep (fn [[name rule recursor]]
            (when-not (indexed-proof-checked? env pool reader name rule recursor) name))
          [["Nat.le" "structural-indexed-natural-order-proof-v1" "Nat.le.rec"]
           ["Nat.le.below" "structural-indexed-stored-proof-family-v1" "Nat.le.below.rec"]])))


(defn natural-transitivity-finding [env pool unmatched]
  (let [failed-families (unmatched-indexed-order-families env pool)
        records (concat (natural-le-dictionary-records) (natural-order-below-records)
                        (map #(vector core/record-matches? %) (natural-transitivity-records)))
        failures (into (into (vec unmatched) failed-families)
                       (core/unmatched-records env pool (map #(into ["Init.Prelude"] %) records)))
        rule "natural-order-transitivity-logical-v1"]
    (if (seq failures)
      {:kind "construction_obligation" :rule rule
       :reason "the original natural transitivity induction or dependent transport has unmatched retained declarations"
       :unmatched_declarations (vec (distinct failures))}
      {:kind "conditional_construction" :rule rule
       :recursor "Nat.le.rec" :major "original second order proof"
       :below_recursor "Nat.le.below.rec"
       :reflexive_branch "return the unchanged first proof"
       :successor_branch ["Nat.le.step" "predecessor result at the unchanged first proof"]
       :transport_order ["upper natural index" "second order proof at that index" "packed result at that proof"]
       :checked_declarations (into (into core/family-declarations ["Nat.le" "Nat.le.refl" "Nat.le.step" "Nat.le.rec" "Nat.le.below.rec"])
                                   (map (comp first second)) records)
       :pending_contracts ["admitted original transport motives, endpoints and equality instances"]})))


(defn- natural-order-cases-record []
  (let [lower (core/variable :lower) upper (core/variable :upper) proof (core/variable :proof)
        previous (core/variable :previous) child (core/variable :child)
        order #(core/app "Nat.le" [] lower %)
        at [[:upper core/nat] [:proof (order upper)]]
        fields [[:previous core/nat] [:child (order previous)]]
        prefix [[:lower core/nat] [:motive (core/bind :forall at [:sort core/zero])]]
        base (core/call :motive lower (core/app "Nat.le.refl" [] lower))
        step (core/bind :forall fields (core/call :motive (core/succ previous)
                                        (core/app "Nat.le.step" [] lower previous child)))
        args (into prefix (conj at [:base base] [:step step]))
        result (core/call :motive upper proof)]
    ["Nat.le.casesOn" 1 [1] 0 (core/bind :forall args result)
     (core/bind :lambda args
           (core/app "Nat.le.rec" [] lower (core/variable :motive) (core/variable :base)
                (core/bind :lambda (conj fields [nil (core/call :motive previous child)])
                      (core/call :step previous child))
                upper proof))]))


(defn- dependent-order-transport
  [order raw-order result [original-upper original-proof] [branch-upper branch-proof] answer extra-fields extra-values]
  (let [domain (order branch-upper)
        at (core/variable :transport-upper)
        witness (core/variable :transport-witness)
        witness-equality #(core/app "HEq" [core/zero] (order %1) %2 (raw-order branch-upper) branch-proof)
        index-motive (core/bind :lambda [[:transport-upper core/nat]]
                           (core/bind :forall (into [[:transport-witness (order at)]]
                                               (conj (extra-fields at) [nil (witness-equality at witness)]))
                                 (result at witness)))
        witness-motive (core/bind :lambda [[:witness-target domain]]
                             (result branch-upper (core/variable :witness-target)))
        cast-witness (core/bind :lambda (into [[:transport-witness domain]]
                                          (conj (extra-fields branch-upper)
                                                [:transport-equality (witness-equality branch-upper witness)]))
                           (core/app "Eq.ndrec" [core/zero core/zero] domain branch-proof witness-motive
                                answer witness
                                (reverse-proof-equality domain witness branch-proof (core/variable :transport-equality))))]
    (core/bind :lambda [[:index-equality (core/eq core/nat original-upper branch-upper)]]
          (apply core/app "Eq.ndrec" [core/zero core/one] core/nat branch-upper index-motive cast-witness original-upper
                 (core/app "Eq.symm" [core/one] core/nat original-upper branch-upper (core/variable :index-equality))
                 original-proof extra-values))))


(def ^:private natural-predecessor-order-matcher "_private.Init.Prelude.0.Nat.pred_le_pred.match_1_1")


(defn- natural-cancellation-records []
  (let [lower (core/variable :lower) upper (core/variable :upper) proof (core/variable :proof)
        prior-lower (core/variable :prior-lower) prior-upper (core/variable :prior-upper)
        child (core/variable :child)
        le #(core/app "LE.le" [core/zero] core/nat (core/constant "instLENat") %1 %2)
        raw-le #(core/app "Nat.le" [] %1 %2)
        order (partial le lower)
        raw-order (partial raw-le lower)
        pred #(core/app "Nat.pred" [] %)
        numeral-zero (shapes/nat-numeral 0)
        bounds [[:lower core/nat] [:upper core/nat]]
        inputs (conj bounds [:proof (order upper)])
        raw-step #(core/app "Nat.le.step" [] %1 %2 %3)
        reflexive #(core/app "Nat.le.refl" [] %)
        motive-lower (core/variable :motive-lower) motive-upper (core/variable :motive-upper)
        motive-args [[:motive-lower core/nat] [:motive-upper core/nat] [:motive-proof (le motive-lower motive-upper)]]
        on-refl [[:same core/nat]]
        same (core/variable :same)
        on-zero [[:prior-upper core/nat] [:child (raw-le numeral-zero prior-upper)]]
        next-lower (core/succ prior-lower)
        next-upper (core/succ prior-upper)
        on-succ [[:prior-lower core/nat] [:prior-upper core/nat] [:child (raw-le next-lower prior-upper)]]
        ordered-result #(core/call :motive %1 %2 %3)
        result (partial ordered-result lower)
        min-type #(le (pred %1) (pred %2))
        two-successors (core/app "Nat.le_trans" [] (pred next-lower) (core/succ (pred next-lower)) (pred next-upper)
                            (core/app "Nat.le_succ" [] (pred next-lower)) child)
        alias "Nat.le_of_succ_le_succ"
        lower-reflexive (reflexive lower)
        matcher natural-predecessor-order-matcher
        matcher-inputs (into [[:motive (core/bind :forall motive-args [:sort core/zero])]]
                             (into inputs
                                   [[:refl (core/bind :forall on-refl (ordered-result same same (reflexive same)))]
                                    [:zero (core/bind :forall on-zero
                                                 (ordered-result numeral-zero next-upper
                                                                 (raw-step numeral-zero prior-upper child)))]
                                    [:succ (core/bind :forall on-succ
                                                 (ordered-result next-lower next-upper
                                                                 (raw-step next-lower prior-upper child)))]]))
        case-upper (core/variable :case-upper) case-proof (core/variable :case-proof)
        case-motive (core/bind :lambda [[:case-upper core/nat] [:case-proof (raw-order case-upper)]]
                          (core/bind :forall [[nil (core/eq core/nat upper case-upper)]
                                         [nil (core/app "HEq" [core/zero] (order upper) proof
                                                   (raw-order case-upper) case-proof)]]
                                (result upper proof)))
        transport (fn [branch answer]
                    (dependent-order-transport order raw-order result [upper proof] branch answer (constantly []) []))
        decr-lower (core/variable :decr-lower) decr-child (core/variable :decr-child)
        step-result (fn [target evidence]
                      (ordered-result target next-upper (raw-step target prior-upper evidence)))
        lower-case (core/app "Nat.casesOn" [core/zero]
                        (core/bind :lambda [[:decr-lower core/nat]]
                              (core/bind :forall [[:decr-child (raw-le decr-lower prior-upper)]]
                                    (step-result decr-lower decr-child)))
                        lower
                        (core/bind :lambda [[:decr-child (raw-le core/nat-zero prior-upper)]]
                              (core/call :zero prior-upper decr-child))
                        (core/bind :lambda [[:decr-lower core/nat] [:decr-child (raw-le (core/succ decr-lower) prior-upper)]]
                              (core/call :succ decr-lower prior-upper decr-child)))
        on-step (core/bind :lambda [[:prior-upper core/nat] [:child (raw-order prior-upper)]]
                      (transport [next-upper (raw-step lower prior-upper child)] [:apply lower-case child]))
        match-body [:apply
                    [:apply (core/app "Nat.le.casesOn" [] lower case-motive upper proof
                                 (transport [lower lower-reflexive] (core/call :refl lower)) on-step)
                     (core/app "Eq.refl" [core/one] core/nat upper)]
                    (core/app "HEq.refl" [core/zero] (order upper) proof)]]
    [[alias 2 [] 0 (core/bind :forall bounds (core/arrow (le (core/succ lower) (core/succ upper)) (order upper)))
      (core/bind :lambda bounds (core/app "Nat.pred_le_pred" [] (core/succ lower) (core/succ upper)))]
     ["Nat.pred_le_pred" 2 [] 0 (core/bind :forall inputs (min-type lower upper))
      (core/bind :lambda inputs
            (core/app matcher []
                 (core/bind :lambda motive-args (min-type motive-lower motive-upper))
                 lower upper proof
                 (core/bind :lambda on-refl (reflexive (pred same)))
                 (core/bind :lambda on-zero child)
                 (core/bind :lambda on-succ two-successors)))]
     [matcher 1 [1] 0 (core/bind :forall matcher-inputs (result upper proof))
      (core/bind :lambda matcher-inputs match-body)]
     (natural-order-cases-record)
     (natural-le-succ-record le)]))


(defn natural-cancellation-finding [env pool unmatched]
  (let [indexed (structural/reader env)
        order-checked? (indexed-proof-checked? env pool indexed "Nat.le"
                                               "structural-indexed-natural-order-proof-v1" "Nat.le.rec")
        records (concat (natural-order-predecessor-support-records)
                        (map #(vector core/record-matches? %) (natural-cancellation-records)))
        failures (into (cond-> (vec unmatched) (not order-checked?) (conj "Nat.le"))
                       (core/unmatched-records env pool (map #(into ["Init.Prelude"] %) records)))
        rule "natural-order-successor-cancellation-logical-v1"]
    (if (seq failures)
      {:kind "construction_obligation" :rule rule
       :reason "the original predecessor order matcher or successor cancellation has unmatched retained declarations"
       :unmatched_declarations failures}
      {:kind "conditional_construction" :rule rule
       :worker "Nat.pred_le_pred"
       :recursor "Nat.le.rec" :step_recursor "Nat.rec"
       :major "original order witness between the two successors"
       :reflexive_branch ["Nat.le.refl" "predecessor of the shared index"]
       :zero_lower_branch "return the original Nat.le.step child proof"
       :successor_lower_branch ["Nat.le_trans" "original predecessor successor bound" "original child proof"]
       :transport_order ["upper natural index" "order proof at that index"]
       :checked_declarations (into (into core/family-declarations ["Nat.le" "Nat.le.refl" "Nat.le.step" "Nat.le.rec"])
                                   (map (comp first second)) records)
       :pending_contracts ["admitted original transport motives, endpoints and equality instances"
                           "actual selected predecessor execution where used by computational callers"]})))


(def ^:private natural-successor-lift-matcher "_private.Init.Prelude.0.Nat.succ_le_succ.match_1_7")


(defn- indexed-order-induction-records [name matcher result-for base-for step-for]
  (let [lower (core/variable :lower) index (core/variable :index) proof (core/variable :proof)
        packed (core/variable :packed) previous (core/variable :previous) child (core/variable :child)
        inductive-result (core/variable :inductive-result) prior-pack (core/variable :prior-pack)
        le #(core/app "LE.le" [core/zero] core/nat (core/constant "instLENat") %1 %2)
        order (partial le lower)
        raw-order #(core/app "Nat.le" [] lower %)
        result (partial result-for lower)
        requested (fn [slot witness] [[slot core/nat] [witness (order (core/variable slot))]])
        entry (into [[:lower core/nat]] (requested :index :proof))
        result-args (requested :result-index :result-proof)
        result-type (core/bind :forall result-args [:sort core/zero])
        result-body (core/bind :lambda result-args (result (core/variable :result-index)))
        below-args (requested :below-index :below-proof)
        below-motive (core/bind :lambda below-args (core/call :result-type (core/variable :below-index) (core/variable :below-proof)))
        below #(core/app "Nat.le.below" [] lower below-motive %1 %2)
        step-fields [[:previous core/nat] [:child (raw-order previous)]
                     [:prior-pack (below previous child)] [:inductive-result (core/call :result-type previous child)]]
        unit (core/constant "Unit")
        refl-proof (core/app "Nat.le.refl" [] lower)
        refl-pack (core/app "Nat.le.below.refl" [] lower below-motive)
        step-proof (core/app "Nat.le.step" [] lower previous child)
        step-pack (core/app "Nat.le.below.step" [] lower below-motive previous child prior-pack inductive-result)
        body-refl (core/bind :lambda [[nil unit]] (base-for lower))
        body-step (core/bind :lambda step-fields (step-for lower previous inductive-result))
        match-index (core/variable :match-index) match-proof (core/variable :match-proof)
        match-telescope (conj (requested :match-index :match-proof) [nil (below match-index match-proof)])
        match-motive (core/bind :lambda match-telescope (result match-index))
        minor-index (core/variable :minor-index) minor-proof (core/variable :minor-proof)
        body [:let :result-type result-type result-body
              (core/app "Nat.le.brecOn" [] lower below-motive index proof
                   (core/bind :lambda (conj (requested :minor-index :minor-proof) [:minor-pack (below minor-index minor-proof)])
                         (core/app matcher [] lower (core/variable :result-type) match-motive
                              minor-index minor-proof (core/variable :minor-pack) body-refl body-step)))]
        motive-result #(core/call :motive %1 %2 %3)
        matcher-prefix (into [[:lower core/nat] [:result-type result-type]
                              [:motive (core/bind :forall match-telescope [:sort core/zero])]]
                             (conj (requested :index :proof) [:packed (below index proof)]
                                   [:refl (core/arrow unit (motive-result lower refl-proof refl-pack))]
                                   [:step (core/bind :forall step-fields
                                                (motive-result (core/succ previous) step-proof step-pack))]))
        major [index proof packed]
        transport (partial indexed-order-below-transport order raw-order below motive-result major)
        base (transport [lower refl-proof refl-pack] (core/call :refl (core/constant "Unit.unit")))
        step (core/bind :lambda step-fields
                   (transport [(core/succ previous) step-proof step-pack]
                              (core/call :step previous child prior-pack inductive-result)))]
    [[name 2 [] 0 (core/bind :forall entry (result index)) (core/bind :lambda entry body)]
     [matcher 1 [1] 0 (core/bind :forall matcher-prefix (motive-result index proof packed))
      (core/bind :lambda matcher-prefix
            (indexed-order-below-match lower below-motive order raw-order below motive-result major base step))]]))


(defn- natural-successor-lift-records []
  (indexed-order-induction-records
   "Nat.succ_le_succ" natural-successor-lift-matcher
   #(core/app "LE.le" [core/zero] core/nat (core/constant "instLENat") (core/succ %1) (core/succ %2))
   #(core/app "Nat.le.refl" [] (core/succ %))
   #(core/app "Nat.le.step" [] (core/succ %1) (shapes/nat-add-one %2) %3)))


(defn natural-successor-lift-finding [env pool unmatched]
  (let [records (concat (natural-order-below-records) (natural-le-dictionary-records)
                        (filter (comp #{"PUnit" "PUnit.unit"} first second) (core/product-kernel-records))
                        (core/unit-kernel-records) (core/natural-numeral-records)
                        (map #(vector core/record-matches? %) (natural-successor-lift-records)))
        failures (into (into (vec unmatched) (unmatched-indexed-order-families env pool))
                       (core/unmatched-records env pool (map #(into ["Init.Prelude"] %) records)))
        rule "natural-order-successor-lift-logical-v1"]
    (if (seq failures)
      {:kind "construction_obligation" :rule rule
       :reason "the original successor order induction or dependent transport has unmatched declarations"
       :unmatched_declarations (vec (distinct failures))}
      {:kind "conditional_construction" :rule rule
       :recursor "Nat.le.rec" :below_recursor "Nat.le.below.rec"
       :major "original order proof"
       :reflexive_case ["Nat.le.refl" "successor of the original fixed lower index"]
       :step_case ["Nat.le.step" "successor of the original fixed lower index" "predecessor upper index plus one"
                   "original predecessor result"]
       :transport_order ["upper natural index" "order proof at that index" "packed result at that proof"]
       :checked_declarations (into (into core/family-declarations ["Nat.le" "Nat.le.refl" "Nat.le.step" "Nat.le.rec" "Nat.le.below.rec"])
                                   (map (comp first second)) records)
       :pending_contracts ["admitted original transport motives, endpoints and equality instances"
                           "selected execution of original addition by one where used computationally"]})))


(defn natural-zero-order-record [le]
  (let [value (core/variable :value) upper (core/variable :upper) proof (core/variable :proof)
        candidate (core/variable :candidate) previous (core/variable :previous)
        zero-value (shapes/nat-numeral 0)
        false-type (core/constant "False")
        lower (core/succ value)
        inputs [[:value core/nat]]
        to-zero #(core/eq core/nat % zero-value)
        order #(le lower %)
        raw-order #(core/app "Nat.le" [] lower %)
        apart #(core/app "Nat.noConfusion" [core/zero] false-type % zero-value (core/variable :impossible))
        target #(core/arrow (to-zero %) false-type)
        test-inputs [[:upper core/nat] [:equality (to-zero upper)] [:proof (order upper)]]
        contradiction (core/app "Nat.le.casesOn" [] lower
                           (core/bind :lambda [[:candidate core/nat] [nil (raw-order candidate)]] (target candidate))
                           upper proof
                           (core/bind :lambda [[:impossible (to-zero lower)]] (apart lower))
                           (core/bind :lambda [[:previous core/nat] [:child (raw-order previous)]
                                          [:impossible (to-zero (core/succ previous))]]
                                 (apart (core/succ previous))))]
    ["Nat.not_succ_le_zero" 2 [] 0 (core/bind :forall inputs (core/arrow (order zero-value) false-type))
     (core/bind :lambda inputs
           [:let :exclude-zero (core/bind :forall test-inputs false-type)
            (core/bind :lambda test-inputs [:apply contradiction (core/variable :equality)])
            (core/call :exclude-zero zero-value (core/app "rfl" [core/one] core/nat zero-value))])]))


(defn- natural-not-successor-below-self-records []
  (let [value (core/variable :value) previous (core/variable :previous) proof (core/variable :proof)
        le #(core/app "LE.le" [core/zero] core/nat (core/constant "instLENat") %1 %2)
        not-below #(core/app "Not" [] (le (core/succ %) %))
        motive (core/bind :lambda [[:at core/nat]] (not-below (core/variable :at)))
        below #(core/app "Nat.below" [core/zero] motive %)
        zero-value (shapes/nat-numeral 0)
        input [[:value core/nat]]
        minor (conj input [:packed (below value)])
        matcher "_private.Init.Prelude.0.Nat.not_succ_le_self.match_1_1"
        contradictory-bound (le (shapes/nat-add-one previous) previous)
        cancel (core/app "Nat.le_of_succ_le_succ" [] (shapes/nat-add-one previous) previous proof)]
    [["Nat.not_succ_le_self" 2 [] 0 (core/bind :forall input (not-below value))
      (core/bind :lambda input (core/app "Nat.brecOn" [core/zero] motive value (core/constant "Nat.not_succ_le_self._f")))]
     ["Nat.not_succ_le_self._f" 1 [1] 0 (core/bind :forall minor (not-below value))
      (core/bind :lambda minor
            (core/app matcher []
                 (core/bind :lambda [[:minor-index core/nat]]
                       (core/arrow (below (core/variable :minor-index)) (not-below (core/variable :minor-index))))
                 value
                 (core/bind :lambda [[nil (core/constant "Unit")] [nil (below zero-value)]]
                       (core/app "Nat.not_succ_le_zero" [] zero-value))
                 (core/bind :lambda [[:previous core/nat] [:step-pack (below (core/succ previous))]
                                [:proof (le (core/succ (core/succ previous)) (core/succ previous))]]
                       (core/app "absurd" [core/zero] contradictory-bound (core/constant "False") cancel
                            [:projection "PProd" 0 (core/variable :step-pack)]))
                 (core/variable :packed)))]
     (core/natural-zero-successor-matcher matcher 0 core/zero zero-value)
     (natural-zero-order-record le)
     (natural-order-cases-record)]))


(defn natural-not-successor-below-self-finding [env pool unmatched product]
  (let [indexed (structural/reader env)
        order-checked? (indexed-proof-checked? env pool indexed "Nat.le"
                                               "structural-indexed-natural-order-proof-v1" "Nat.le.rec")
        records (concat (natural-le-dictionary-records) (core/unit-kernel-records) (core/natural-numeral-records)
                        (map #(vector core/record-matches? %)
                             (concat (core/spine-records "Nat") (natural-not-successor-below-self-records))))
        failures (into (cond-> (into (vec unmatched) product) (not order-checked?) (conj "Nat.le"))
                       (core/unmatched-records env pool (map #(into ["Init.Prelude"] %) records)))
        rule "natural-order-no-successor-below-self-logical-v1"]
    (if (seq failures)
      {:kind "construction_obligation" :rule rule
       :reason "the original strict irreflexivity induction or zero contradiction has unmatched declarations"
       :unmatched_declarations failures}
      {:kind "conditional_construction" :rule rule
       :recursor "Nat.rec" :major "original natural index"
       :zero_case ["Nat.not_succ_le_zero" "Nat.le.casesOn" "Nat.noConfusion at successor versus zero"]
       :successor_case ["Nat.le_of_succ_le_succ" "original successor bound" "apply the packed predecessor contradiction"]
       :checked_declarations (into (into core/family-declarations ["PProd" "PProd.mk" "PUnit" "PUnit.unit"
                                                               "Nat.le" "Nat.le.refl" "Nat.le.step" "Nat.le.rec"])
                                   (map (comp first second)) records)
       :pending_contracts ["admitted original proof inputs and equality witnesses"
                           "selected execution of original addition by one where used computationally"]})))


(defn- equality-refl-alias-record []
  (let [carrier (core/variable :carrier) value (core/variable :value)
        inputs [[:carrier [:sort core/u]] [:value carrier]]]
    ["rfl" 1 [1] 1 (core/bind :forall inputs (core/app "Eq" [core/u] carrier value value))
     (core/bind :lambda inputs (core/app "Eq.refl" [core/u] carrier value))]))


(defn- equality-ndrec-record []
  (let [carrier (core/variable :carrier) source (core/variable :source) target (core/variable :target)
        at (core/variable :at)
        witness #(core/app "Eq" [core/v] carrier source %)
        inputs [[:carrier [:sort core/v]] [:source carrier] [:motive (core/arrow carrier [:sort core/u])]
                [:original (core/call :motive source)] [:target carrier] [:witness (witness target)]]
        motive (core/bind :lambda [[:at carrier] [nil (witness at)]] (core/call :motive at))]
    ["Eq.ndrec" 1 [1] 2 (core/bind :forall inputs (core/call :motive target))
     (core/bind :lambda inputs
           (core/app "Eq.rec" [core/u core/v] carrier source motive (core/variable :original) target (core/variable :witness)))]))


(defn- equality-symm-record []
  (let [carrier (core/variable :carrier) source (core/variable :source) target (core/variable :target)
        at (core/variable :at)
        equality #(core/app "Eq" [core/u] carrier %1 %2)
        inputs [[:carrier [:sort core/u]] [:source carrier] [:target carrier] [:witness (equality source target)]]
        motive (core/bind :lambda [[:at carrier] [nil (equality source at)]] (equality at source))]
    ["Eq.symm" 2 [] 1 (core/bind :forall inputs (equality target source))
     (core/bind :lambda inputs
           (core/app "Eq.rec" [core/zero core/u] carrier source motive (core/app "rfl" [core/u] carrier source) target (core/variable :witness)))]))


(defn- equality-cast-record []
  (let [source (core/variable :source) target (core/variable :target) at (core/variable :at)
        carrier [:sort core/u]
        types-equal #(core/app "Eq" [[:successor core/u]] carrier source %)
        inputs [[:source carrier] [:target carrier] [:witness (types-equal target)] [:value source]]
        motive (core/bind :lambda [[:at carrier] [nil (types-equal at)]] at)]
    ["cast" 1 [1] 1 (core/bind :forall inputs target)
     (core/bind :lambda inputs
           (core/app "Eq.rec" [core/u [:successor core/u]] carrier source motive (core/variable :value) target (core/variable :witness)))]))


(defn- heterogeneous-to-equality-record []
  (let [carrier [:sort core/u]
        source (core/variable :source)
        left (core/variable :left) right (core/variable :right)
        src (core/variable :src) dst (core/variable :dst)
        old (core/variable :old) new-value (core/variable :new)
        at (core/variable :at) at-value (core/variable :at-value)
        equality #(core/app "Eq" [core/u] %1 %2 %3)
        heq #(core/app "HEq" [core/u] %1 %2 %3 %4)
        type-eq #(core/app "Eq" [[:successor core/u]] carrier %1 %2)
        cast #(core/app "cast" [core/u] %1 %2 %3 %4)
        result (fn [from value to compare witness] (equality to (cast from to witness value) compare))
        entry [[:source carrier] [:left source] [:right source] [:proof (heq source left source right)]]
        helper [[:src carrier] [:dst carrier] [:old src] [:new dst] [:heq (heq src old dst new-value)]]
        helper-type (core/bind :forall (conj helper [:witness (type-eq src dst)])
                          (result src old dst new-value (core/variable :witness)))
        motive (core/bind :lambda [[:at carrier] [:at-value at] [nil (heq src old at at-value)]]
                     (core/bind :forall [[:witness (type-eq src at)]]
                           (result src old at at-value (core/variable :witness))))
        body (core/bind :lambda helper
                   (core/app "HEq.rec" [core/zero core/u] src old motive
                        (core/bind :lambda [[:witness (type-eq src src)]]
                              (core/app "rfl" [core/u] src (cast src src (core/variable :witness) old)))
                        dst new-value (core/variable :heq)))]
    ["eq_of_heq" 2 [] 1 (core/bind :forall entry (equality source left right))
     (core/bind :lambda entry
           [:let :helper helper-type body
            (core/call :helper source source left right (core/variable :proof) (core/app "rfl" [[:successor core/u]] carrier source))])]))


(defn- equality-congruence-record []
  (let [source (core/variable :source) target (core/variable :target)
        left (core/variable :left) right (core/variable :right) at (core/variable :at)
        original #(core/app "Eq" [core/u] source left %)
        image #(core/app "Eq" [core/v] target (core/call :map left) (core/call :map %))
        inputs [[:source [:sort core/u]] [:target [:sort core/v]] [:left source] [:right source]
                [:map (core/arrow source target)] [:witness (original right)]]
        motive (core/bind :lambda [[:at source] [nil (original at)]] (image at))]
    ["congrArg" 2 [] 2 (core/bind :forall inputs (image right))
     (core/bind :lambda inputs
           (core/app "Eq.rec" [core/zero core/u] source left motive (core/app "rfl" [core/v] target (core/call :map left))
                right (core/variable :witness)))]))


(defn equality-provider-finding [env pool provider]
  (let [reader (structural/reader env)
        hetero? (= "eq_of_heq" provider)
        families (cond-> ["Eq"] hetero? (conj "HEq"))
        failures (remove #(indexed-proof-checked? env pool reader % "structural-indexed-equality-proof-v1" (str % ".rec"))
                         families)
        records (case provider
                  "Eq.ndrec" [(equality-ndrec-record)]
                  "Eq.symm" [(equality-refl-alias-record) (equality-symm-record)]
                  "congrArg" [(equality-refl-alias-record) (equality-congruence-record)]
                  "eq_of_heq" [(equality-refl-alias-record) (equality-cast-record) (heterogeneous-to-equality-record)])
        failed (into (vec failures)
                     (comp (remove #(core/record-matches? env pool "Init.Prelude" %)) (map first))
                     records)
        rule "original-equality-transport-logical-v1"]
    (if (seq failed)
      {:kind "construction_obligation" :rule rule
       :reason "original equality endpoints, sole constructor rule or transport have unmatched declarations"
       :unmatched_declarations failed}
      {:kind "conditional_construction" :rule rule
       :recursors (mapv #(str % ".rec") families)
       :reflexive_case (case provider
                         "Eq.ndrec" "original motive result at the source"
                         "Eq.symm" "reflexive equality at the original source"
                         "congrArg" "reflexive equality at the original mapped source"
                         "eq_of_heq" "reflexive equality after the original type cast")
       :checked_declarations (into (into [] (mapcat #(vector % (str % ".refl") (str % ".rec"))) families)
                                   (map first) records)
       :pending_contracts ["admitted original endpoint types, proofs and motive instances"
                           "application execution and supplied computations where retained"]})))


(defn- natural-disjointness-records []
  (let [out (core/variable :out) left (core/variable :left) right (core/variable :right)
        left-pred (core/variable :left-pred) right-pred (core/variable :right-pred)
        at (core/variable :at)
        result #(core/app "Nat.noConfusionType" [core/u] out %1 %2)
        result-sort [:sort core/u]
        inputs [[:out result-sort] [:left core/nat] [:right core/nat]]
        cases (fn [index base step]
                (core/app "Nat.casesOn" [[:successor core/u]] (core/bind :lambda [[nil core/nat]] result-sort) index base step))
        on-zero (cases right (core/arrow out out) (core/bind :lambda [[nil core/nat]] out))
        on-succ (core/bind :lambda [[:left-pred core/nat]]
                      (cases right out (core/bind :lambda [[:right-pred core/nat]]
                                              (core/arrow (core/arrow (core/eq core/nat left-pred right-pred) out) out))))
        at-refl (core/app "Nat.casesOn" [core/u] (core/bind :lambda [[:at core/nat]] (result at at)) left
                     (core/bind :lambda [[:answer out]] (core/variable :answer))
                     (core/bind :lambda [[:left-pred core/nat] [:follow (core/arrow (core/eq core/nat left-pred left-pred) out)]]
                           (core/call :follow (core/app "Eq.refl" [core/one] core/nat left-pred))))
        proof-inputs (conj inputs [:equal (core/eq core/nat left right)])]
    [["Nat.noConfusionType" 1 [1] 1 (core/bind :forall inputs result-sort)
      (core/bind :lambda inputs (cases left on-zero on-succ))]
     ["Nat.noConfusion" 1 [1] 1 (core/bind :forall proof-inputs (result left right))
      (core/bind :lambda proof-inputs
            (core/app "Eq.ndrec" [core/u core/one] core/nat left (core/bind :lambda [[:at core/nat]] (result left at))
                 at-refl right (core/variable :equal)))]]))


(defn natural-disjointness-finding [env pool unmatched transport]
  (let [records (cons (peek (core/spine-records "Nat")) (natural-disjointness-records))
        failures (into (into (vec unmatched) (:unmatched_declarations transport))
                       (comp (remove #(core/record-matches? env pool "Init.Prelude" %)) (map first))
                       records)
        rule "natural-constructor-disjointness-logical-v1"]
    (if (seq failures)
      {:kind "construction_obligation" :rule rule
       :reason "the original natural constructor pair cases or equality transport have unmatched declarations"
       :unmatched_declarations failures}
      {:kind "conditional_construction" :rule rule
       :recursor "Nat.rec" :transport "Eq.ndrec"
       :constructor_pairs [{:left "Nat.zero" :right "Nat.zero" :motive "identity on the supplied result type"}
                           {:left "Nat.zero" :right "Nat.succ" :motive "supplied result type"}
                           {:left "Nat.succ" :right "Nat.zero" :motive "supplied result type"}
                           {:left "Nat.succ" :right "Nat.succ" :motive "continuation on the original predecessor equality"}]
       :checked_declarations (into (into core/family-declarations (:checked_declarations transport)) (map first) records)
       :pending_contracts ["supplied result type and original equality witness at each application"]})))


(defn- natural-boolean-equality-records []
  (let [left (core/variable :left) right (core/variable :right)
        left-prev (core/variable :left-prev) right-prev (core/variable :right-prev)
        inputs [[:left core/nat] [:right core/nat]]
        motive (core/bind :lambda [[nil core/nat]] (core/arrow core/nat core/bool-type))
        below #(core/app "Nat.below" [core/one] motive %)
        minor [[:left core/nat] [:packed (below left)] [:right core/nat]]
        unit (core/constant "Unit")
        match-left (core/variable :match-left)
        zero-zero (core/bind :lambda [[nil unit] [nil (below core/nat-zero)]] (core/constant "Bool.true"))
        zero-succ (core/bind :lambda [[nil core/nat] [nil (below core/nat-zero)]] (core/constant "Bool.false"))
        succ-zero (core/bind :lambda [[:left-prev core/nat] [nil (below (core/succ left-prev))]] (core/constant "Bool.false"))
        succ-succ (core/bind :lambda [[:left-prev core/nat] [:right-prev core/nat] [:branch-pack (below (core/succ left-prev))]]
                        [:apply [:projection "PProd" 0 (core/variable :branch-pack)] right-prev])
        result #(core/call :motive %1 %2)
        matcher [[:motive (core/arrow core/nat (core/arrow core/nat [:sort core/u]))] [:left core/nat] [:right core/nat]
                 [:zero-zero (core/arrow unit (result core/nat-zero core/nat-zero))]
                 [:zero-succ (core/bind :forall [[:right-prev core/nat]] (result core/nat-zero (core/succ right-prev)))]
                 [:succ-zero (core/bind :forall [[:left-prev core/nat]] (result (core/succ left-prev) core/nat-zero))]
                 [:succ-succ (core/bind :forall [[:left-prev core/nat] [:right-prev core/nat]]
                                   (result (core/succ left-prev) (core/succ right-prev)))]]
        at (core/variable :at)
        right-cases (fn [left-value first-case next-case]
                      (core/app "Nat.casesOn" [core/u] (core/bind :lambda [[:at core/nat]] (result left-value at)) right
                           first-case (core/bind :lambda [[:right-prev core/nat]] next-case)))]
    [["Nat.beq" 1 [1] 0 (core/bind :forall inputs core/bool-type)
      (core/bind :lambda inputs (core/app "Nat.brecOn" [core/one] motive left (core/constant "Nat.beq._f") right))]
     ["Nat.beq._f" 1 [1] 0 (core/bind :forall minor core/bool-type)
      (core/bind :lambda minor
            (core/app "Nat.beq.match_1" [core/one]
                 (core/bind :lambda [[:match-left core/nat] [nil core/nat]] (core/arrow (below match-left) core/bool-type))
                 left right zero-zero zero-succ succ-zero succ-succ (core/variable :packed)))]
     ["Nat.beq.match_1" 1 [1] 1 (core/bind :forall matcher (result left right))
      (core/bind :lambda matcher
            (core/app "Nat.casesOn" [core/u] (core/bind :lambda [[:at core/nat]] (result at right)) left
                 (right-cases core/nat-zero (core/call :zero-zero (core/constant "Unit.unit")) (core/call :zero-succ right-prev))
                 (core/bind :lambda [[:left-prev core/nat]]
                       (right-cases (core/succ left-prev) (core/call :succ-zero left-prev) (core/call :succ-succ left-prev right-prev)))))]]))


(defn- tag-equality-proposition [left right]
  (core/app "Bool.rec" [core/one] (core/bind :lambda [[nil core/bool-type]] [:sort core/zero])
       (core/constant "False") (core/constant "True") (core/app "Nat.beq" [] left right)))


(defn- natural-tag-disjointness-records []
  (let [carrier (core/variable :carrier) left (core/variable :left) right (core/variable :right)
        image-left (core/call :tag left) image-right (core/call :tag right)
        auxiliary "_private.Init.Prelude.0.noConfusion_of_Nat.aux"
        witness (core/variable :witness)
        inputs [[:carrier [:sort core/u]] [:tag (core/arrow carrier core/nat)]
                [:left carrier] [:right carrier] [:witness (core/app "Eq" [core/u] carrier left right)]]
        at (core/variable :at)
        congruence (core/app "congrArg" [core/u core/one] carrier core/nat left right (core/variable :tag) witness)
        transported (core/app "Eq.rec" [core/zero core/one] core/nat image-left
                         (core/bind :lambda [[:at core/nat] [nil (core/eq core/nat image-left at)]] (tag-equality-proposition image-left at))
                         (core/app auxiliary [] image-left) image-right congruence)]
    (into [["noConfusion_of_Nat" 2 [] 1 (core/bind :forall inputs (tag-equality-proposition image-left image-right))
            (core/bind :lambda inputs transported)]]
          (core/proof-spine-records auxiliary (str auxiliary ".match_1_1") core/nat-zero #(tag-equality-proposition % %)
                               (core/constant "True.intro") (fn [_ proof] proof)))))


(defn natural-tag-disjointness-finding [env pool unmatched product congruence]
  (let [records (concat (core/bool-kernel-records) (core/unit-kernel-records)
                        [[core/data-matches? ["False" [0 0 0] 0 0 [] [:sort core/zero]]]
                         [core/data-matches? ["True" [0 0 0] 0 0 ["True.intro"] [:sort core/zero]]]
                         [core/constructor-matches? ["True.intro" "True" 0 0 0 0 (core/constant "True")]]]
                        (map #(vector core/record-matches? %)
                             (concat (core/spine-records "Nat") (natural-boolean-equality-records)
                                     (natural-tag-disjointness-records))))
        failures (into (into (into (vec unmatched) product) (:unmatched_declarations congruence))
                       (core/unmatched-records env pool (map #(into ["Init.Prelude"] %) records)))
        rule "natural-tag-disjointness-logical-v1"]
    (if (seq failures)
      {:kind "construction_obligation" :rule rule
       :reason "the original tag comparison, diagonal proof or equality image has unmatched declarations"
       :unmatched_declarations (vec (distinct failures))}
      {:kind "conditional_construction" :rule rule
       :recursors ["Eq.rec" "Nat.rec" "Bool.rec"]
       :original_tag_arguments ["the left equality endpoint" "the right equality endpoint"]
       :diagonal_proof ["True.intro at zero" "original predecessor proof at successor"]
       :comparison_cases ["zero/zero true" "zero/successor false" "successor/zero false"
                          "successor/successor compare the original predecessors"]
       :checked_declarations (into (into (into core/family-declarations ["PProd" "PProd.mk" "PUnit" "PUnit.unit"])
                                         (:checked_declarations congruence))
                                   (map (comp first second)) records)
       :pending_contracts ["actual supplied tag callback and equality instance at each application"
                           "selected execution including lean_nat_dec_eq where used computationally"]})))


(defn- natural-constructor-index-record []
  (let [input [[:value core/nat]]]
    ["Nat.ctorIdx" 1 [1] 0 (core/arrow core/nat core/nat)
     (core/bind :lambda input
           (core/app "Nat.casesOn" [core/one] (core/bind :lambda [[nil core/nat]] core/nat) (core/variable :value)
                [:nat-literal 0] (core/bind :lambda [[nil core/nat]] [:nat-literal 1])))]))


(defn- natural-strict-order-records []
  (let [left (core/variable :left) right (core/variable :right)
        inputs [[:left core/nat] [:right core/nat]]]
    (conj (natural-order-dictionary-records "LT" "lt" "Nat.lt")
          [core/record-matches? ["Nat.lt" 1 [1] 0 (core/bind :forall inputs [:sort core/zero])
                            (core/bind :lambda inputs (core/app "Nat.le" [] (core/succ left) right))]])))


(defn impossible-fuel-finding [env pool tag-proof]
  (let [reader (structural/reader env)
        families [["Nat.le" "structural-indexed-natural-order-proof-v1" "Nat.le.rec"]
                  ["HEq" "structural-indexed-equality-proof-v1" "HEq.rec"]]
        failed-families (keep (fn [[name rule recursor]]
                                (when-not (indexed-proof-checked? env pool reader name rule recursor) name))
                              families)
        records (concat (natural-strict-order-records) (core/false-elimination-records)
                        (map #(vector core/record-matches? %)
                             (concat [(natural-order-cases-record) (natural-constructor-index-record)]
                                     (butlast (arithmetic/division-records "Nat.div" false))
                                     (take 3 (arithmetic/division-records "Nat.modCore" true)))))
        failed (into (into (vec failed-families) (:unmatched_declarations tag-proof))
                     (core/unmatched-records env pool (map #(into ["Init.Prelude"] %) records)))
        rule "natural-division-impossible-fuel-logical-v1"]
    (if (seq failed)
      {:kind "construction_obligation" :rule rule
       :reason "the original impossible fuel branch, its callers or original tag provider have unmatched declarations"
       :unmatched_declarations (vec (distinct failed))}
      {:kind "conditional_construction" :rule rule
       :original_callers ["Nat.div.go._f" "Nat.modCore.go._f"]
       :zero_fuel_bound ["Nat.le" "successor of the original dividend" 0]
       :order_cases ["Nat.le.refl" "Nat.le.step"]
       :constructor_indices {"Nat.zero" 0 "Nat.succ" 1}
       :contradiction ["noConfusion_of_Nat" "Nat.ctorIdx" "Nat.beq" 0 1 "False"]
       :checked_declarations (into (into (:checked_declarations tag-proof)
                                        ["Nat.le" "Nat.le.refl" "Nat.le.step" "Nat.le.rec" "HEq" "HEq.refl" "HEq.rec"])
                                   (map (comp first second)) records)
       :pending_contracts ["original supplied motive and admitted inputs at each use"
                           "other arithmetic branches and actual native selection and execution"]})))


(defn natural-addition-finding [env pool unmatched product]
  (let [value (core/variable :value)
        output-sort [:sort core/u]
        input [[:value output-sort]]
        out-param [core/record-matches? ["outParam" 1 [1] 1 (core/arrow output-sort output-sort)
                                    (core/bind :lambda input value)]]
        records (concat [out-param] (core/natural-binary-dispatch-records "Add" "add" "hAdd" "instAddNat" "Nat.add")
                        (core/natural-numeral-records)
                        (map #(vector core/record-matches? %)
                             (concat (core/spine-records "Nat")
                                     (core/natural-binary-spine-records "Nat.add" "Nat.add.match_1" core/nat-zero identity (fn [result _] (core/succ result))))))
        failures (into (into (vec unmatched) product)
                       (core/unmatched-records env pool (map #(into ["Init.Prelude"] %) records)))
        rule "natural-addition-structural-fuel-logical-v1"]
    (if (seq failures)
      {:kind "construction_obligation" :rule rule
       :reason "original natural addition, its dictionary or its predecessor request has unmatched declarations"
       :unmatched_declarations failures}
      {:kind "conditional_construction" :rule rule :recursor "Nat.rec"
       :structural_input "original second operand" :unchanged_input "original first operand"
       :zero_result "original first operand"
       :successor_result ["Nat.succ" "predecessor result at the original first operand"]
       :original_dispatch ["HAdd.hAdd" "instHAdd" "Add.add" "instAddNat" "Nat.add"]
       :addition_by_one_result "successor of the original first operand"
       :checked_declarations (into (into core/family-declarations ["PProd" "PProd.mk" "PUnit" "PUnit.unit"])
                                   (map (comp first second)) records)
       :pending_contracts ["actual native selection, operands and execution of lean_nat_add"]})))


(defn- successor-bound-records []
  (let [value (core/variable :value)
        input [[:value core/nat]]
        reflexive (core/app "LE.le" [core/zero] core/nat (core/constant "instLENat") value value)]
    [["Nat.lt_succ_self" 2 [] 0 (core/bind :forall input (core/lt value (core/succ value)))
      (core/bind :lambda input (core/app "Nat.lt_add_one" [] value))]
     ["Nat.lt_add_one" 2 [] 0 (core/bind :forall input (core/lt value (shapes/nat-add-one value)))
      (core/bind :lambda input (core/app "Nat.le_refl" [] (core/succ value)))]
     ["Nat.le_refl" 2 [] 0 (core/bind :forall input reflexive)
      (core/bind :lambda input (core/app "Nat.le.refl" [] value))]]))


(defn natural-successor-bound-finding [env pool addition]
  (let [order-checked? (indexed-proof-checked? env pool (structural/reader env) "Nat.le"
                                               "structural-indexed-natural-order-proof-v1" "Nat.le.rec")
        records (concat (natural-le-dictionary-records) (natural-strict-order-records)
                        (map #(vector core/record-matches? %) (successor-bound-records)))
        failures (into (cond-> (vec (:unmatched_declarations addition)) (not order-checked?) (conj "Nat.le"))
                       (core/unmatched-records env pool (map #(into ["Init.Prelude"] %) records)))
        rule "natural-successor-initial-bound-logical-v1"]
    (if (seq failures)
      {:kind "construction_obligation" :rule rule
       :reason "the original successor bound or its order and addition dependencies have unmatched declarations"
       :unmatched_declarations failures}
      {:kind "conditional_construction" :rule rule
       :proof_chain ["Nat.lt_succ_self" "Nat.lt_add_one" "Nat.le_refl" "Nat.le.refl"]
       :normalized_bound "Nat.le at two copies of the successor of the original natural"
       :addition "original addition by one at the original natural"
       :checked_declarations (into (into (:checked_declarations addition) ["Nat.le" "Nat.le.refl" "Nat.le.step" "Nat.le.rec"])
                                   (map (comp first second)) records)
       :pending_contracts ["actual caller input and selected execution where used computationally"]})))


(defn contradiction-finding [env pool]
  (let [false-type (core/constant "False")
        claim (core/variable :claim) result (core/variable :result) proof (core/variable :proof)
        proposition [:sort core/zero]
        inputs [[:claim proposition] [:result [:sort core/u]] [:proof claim] [:refutation (core/app "Not" [] claim)]]
        records [[core/data-matches? ["False" [0 0 0] 0 0 [] proposition]]
                 [core/recursor-matches? (core/false-rec-record)]
                 [core/record-matches? ["Not" 1 [1] 0 (core/arrow proposition proposition)
                                   (core/bind :lambda [[:claim proposition]] (core/arrow claim false-type))]]
                 [core/record-matches? ["absurd" 1 [1] 1 (core/bind :forall inputs result)
                                   (core/bind :lambda inputs
                                         (core/app "False.rec" [core/u] (core/bind :lambda [[nil false-type]] result)
                                              (core/call :refutation proof)))]]]
        failures (core/unmatched-records env pool (map #(into ["Init.Prelude"] %) records))
        rule "original-contradiction-logical-v1"]
    (if (seq failures)
      {:kind "construction_obligation" :rule rule
       :reason "the original refutation application or empty eliminator has unmatched declarations"
       :unmatched_declarations failures}
      {:kind "conditional_construction" :rule rule :recursor "False.rec"
       :empty_witness "apply the original refutation to the original proof"
       :checked_declarations (mapv (comp first second) records)
       :pending_contracts ["admitted supplied proposition, motive and original witnesses"]})))


(defn- ble-true [left right]
  (core/eq core/bool-type (core/app "Nat.ble" [] left right) (core/constant "Bool.true")))


(defn- eq-cases-record []
  (let [carrier (core/variable :carrier) left (core/variable :left) right (core/variable :right)
        at (core/variable :at) proof (core/variable :proof)
        equality #(core/app "Eq" [core/v] carrier left %)
        inputs [[:carrier [:sort core/v]] [:left carrier]
                [:motive (core/bind :forall [[:at carrier] [nil (equality at)]] [:sort core/u])]
                [:right carrier] [:proof (equality right)]
                [:refl (core/call :motive left (core/app "Eq.refl" [core/v] carrier left))]]]
    ["Eq.casesOn" 1 [1] 2 (core/bind :forall inputs (core/call :motive right proof))
     (core/bind :lambda inputs
           (core/app "Eq.rec" [core/u core/v] carrier left (core/variable :motive) (core/variable :refl) right proof))]))


(defn- boolean-reflection-providers []
  (let [value (core/variable :value) out (core/variable :out) left (core/variable :left) right (core/variable :right)
        low (core/constant "Bool.false") high (core/constant "Bool.true") at (core/variable :at)
        cases-args [[:motive (core/arrow core/bool-type [:sort core/u])] [:value core/bool-type]
                    [:base (core/call :motive low)] [:step (core/call :motive high)]]
        sort [:sort core/u] inputs [[:out sort] [:left core/bool-type] [:right core/bool-type]]
        case-sort (fn [index low-case high-case]
                    (core/app "Bool.casesOn" [[:successor core/u]] (core/bind :lambda [[nil core/bool-type]] sort)
                         index low-case high-case))
        type-result #(core/app "Bool.noConfusionType" [core/u] out %1 %2)
        identity-case (core/bind :lambda [[:answer out]] (core/variable :answer))
        original (core/app "Bool.casesOn" [core/u] (core/bind :lambda [[:at core/bool-type]] (type-result at at))
                      left identity-case identity-case)
        proof-inputs (conj inputs [:proof (core/eq core/bool-type left right)])
        keep-type (core/arrow out out)]
    [["Bool.casesOn" 1 [1] 1 (core/bind :forall cases-args (core/call :motive value))
      (core/bind :lambda cases-args
            (core/app "Bool.rec" [core/u] (core/variable :motive) (core/variable :base) (core/variable :step) value))]
     ["Bool.ctorIdx" 1 [1] 0 (core/arrow core/bool-type core/nat)
      (core/bind :lambda [[:value core/bool-type]]
            (core/app "Bool.casesOn" [core/one] (core/bind :lambda [[nil core/bool-type]] core/nat)
                 value [:nat-literal 0] [:nat-literal 1]))]
     ["Bool.noConfusionType" 1 [1] 1 (core/bind :forall inputs sort)
      (core/bind :lambda inputs
            (case-sort left (case-sort right keep-type out) (case-sort right out keep-type)))]
     ["Bool.noConfusion" 1 [1] 1 (core/bind :forall proof-inputs (type-result left right))
      (core/bind :lambda proof-inputs
            (core/app "Eq.ndrec" [core/u core/one] core/bool-type left (core/bind :lambda [[:at core/bool-type]] (type-result left at))
                 original right (core/variable :proof)))]]))


(defn- reflection-successor-zero-impossible [left witness result]
  (let [low (core/constant "Bool.false") high (core/constant "Bool.true") bottom (core/constant "False")
        comparison (core/app "Nat.ble" [] left core/nat-zero)
        original (core/eq core/bool-type comparison high)
        at (core/variable :tag) eq-proof (core/variable :tag-proof)
        heq #(core/app "HEq" [core/zero] original witness %1 %2)
        proof-domain (fn [tag] (core/eq core/bool-type comparison tag))
        motive (core/bind :lambda [[:tag core/bool-type] [:tag-proof (proof-domain at)]]
                     (core/bind :forall [[nil (core/eq core/bool-type high at)] [nil (heq (proof-domain at) eq-proof)]] bottom))
        refl (core/app "Eq.refl" [core/one] core/bool-type comparison)
        incompatible (core/bind :lambda [[:opposite (core/eq core/bool-type high comparison)]]
                           (core/app "False.elim" [core/zero] (core/arrow (heq (proof-domain comparison) refl) bottom)
                                (core/app "noConfusion_of_Nat" [core/one] core/bool-type (core/constant "Bool.ctorIdx") high low
                                     (core/variable :opposite))))]
    (core/app "False.elim" [core/zero] result
         (core/app "Eq.casesOn" [core/zero core/one] core/bool-type comparison motive high witness incompatible
              (core/app "Eq.refl" [core/one] core/bool-type high) (core/app "HEq.refl" [core/zero] original witness)))))


(defn- reflect-true-induction-records [name matcher result base step]
  (let [minor-name (str name "._f")
        left (core/variable :left) right (core/variable :right) proof (core/variable :proof)
        left-prev (core/variable :left-prev) right-prev (core/variable :right-prev)
        zero-value (shapes/nat-numeral 0)
        inputs (fn [l r p] [[l core/nat] [r core/nat] [p (ble-true (core/variable l) (core/variable r))]])
        arguments (inputs :left :right :proof)
        at (core/variable :at) upper (core/variable :upper)
        motive-upper (core/variable :motive-upper)
        rest-type #(core/bind :forall [[:motive-upper core/nat] [nil (ble-true % motive-upper)]]
                         (result % motive-upper))
        motive (core/bind :lambda [[:at core/nat]] (rest-type at))
        below #(core/app "Nat.below" [core/zero] motive %)
        below-value (core/variable :below)
        minor (into [[:left core/nat] [:below (below left)]] (subvec arguments 1))
        case-left (core/variable :case-left) case-right (core/variable :case-right)
        case-args (inputs :case-left :case-right :case-proof)
        match-motive (core/bind :lambda case-args (core/arrow (below case-left) (result case-left case-right)))
        zero-fields [[:upper core/nat] [:zero-proof (ble-true zero-value upper)]]
        step-fields [[:left-prev core/nat] [:right-prev core/nat] [:step-proof (ble-true (core/succ left-prev) (core/succ right-prev))]]
        induction [:apply [:apply [:projection "PProd" 0 (core/variable :step-below)] right-prev] (core/variable :step-proof)]
        branch-zero (core/bind :lambda (conj zero-fields [nil (below zero-value)]) (base upper))
        branch-step (core/bind :lambda (conj step-fields [:step-below (below (core/succ left-prev))])
                          (step left-prev right-prev induction))
        case-result #(core/call :motive %1 %2 %3)
        match-inputs (into [[:motive (core/bind :forall case-args [:sort core/zero])]]
                           (conj arguments
                                 [:base (core/bind :forall zero-fields (case-result zero-value upper (core/variable :zero-proof)))]
                                 [:step (core/bind :forall step-fields
                                              (case-result (core/succ left-prev) (core/succ right-prev) (core/variable :step-proof)))]))
        given (core/variable :given)
        from-left (core/bind :lambda [[:at core/nat]]
                        (core/bind :forall [[:given (ble-true at right)]] (case-result at right given)))
        from-right (core/bind :lambda [[:at core/nat]]
                         (core/bind :forall [[:given (ble-true (core/succ left-prev) at)]]
                               (case-result (core/succ left-prev) at given)))
        zero-right (core/variable :zero-right)
        next-case (core/bind :lambda [[:left-prev core/nat] [:left-bound (ble-true (core/succ left-prev) right)]]
                        (core/app "Nat.casesOn" [core/zero] from-right right
                             (core/bind :lambda [[:zero-right (ble-true (core/succ left-prev) core/nat-zero)]]
                                   (reflection-successor-zero-impossible
                                    (core/succ left-prev) zero-right (case-result (core/succ left-prev) core/nat-zero zero-right)))
                             (core/bind :lambda [[:right-prev core/nat] [:step-proof (ble-true (core/succ left-prev) (core/succ right-prev))]]
                                   (core/call :step left-prev right-prev (core/variable :step-proof)))
                             (core/variable :left-bound)))]
    [[name 2 [] 0 (core/bind :forall arguments (result left right))
      (core/bind :lambda arguments (core/app "Nat.brecOn" [core/zero] motive left (core/constant minor-name) right proof))]
     [minor-name 1 [1] 0 (core/bind :forall minor (result left right))
      (core/bind :lambda minor (core/app matcher [] match-motive left right proof branch-zero branch-step below-value))]
     [matcher 1 [1] 0 (core/bind :forall match-inputs (case-result left right proof))
      (core/bind :lambda match-inputs
            (core/app "Nat.casesOn" [core/zero] from-left left
                 (core/bind :lambda [[:given (ble-true core/nat-zero right)]] (core/call :base right given))
                 next-case proof))]]))


(defn- natural-zero-le-records []
  (let [zero-value (shapes/nat-numeral 0)]
    (core/proof-spine-records "Nat.zero_le" "_private.Init.Prelude.0.Nat.zero_le.match_1_1"
                         core/nat-zero (partial core/natural-le-claim zero-value) (core/app "Nat.le.refl" [] zero-value)
                         #(core/app "Nat.le.step" [] zero-value %1 %2))))


(defn- reflected-order-proof-records []
  (let [zero-value (shapes/nat-numeral 0)
        from-reflexive #(core/app "rfl" [core/one] core/bool-type (core/app "Nat.ble" [] %1 %2))
        left (core/variable :left) right (core/variable :right) witness (core/variable :witness)
        comparison (ble-true left right)
        order (core/natural-le-claim left right)
        not-comparison (core/app "Not" [] comparison)
        inputs [[:left core/nat] [:right core/nat] [:refutation not-comparison]]]
    (concat
     (natural-zero-le-records)
     (core/proof-spine-records "Nat.ble_self_eq_true" "_private.Init.Prelude.0.Nat.ble_self_eq_true.match_1_1"
                         zero-value #(ble-true % %) (from-reflexive zero-value zero-value) (fn [_ proof] proof))
     (reflect-true-induction-records "Nat.le_of_ble_eq_true" "_private.Init.Prelude.0.Nat.le_of_ble_eq_true.match_1_1"
                                   core/natural-le-claim #(core/app "Nat.zero_le" [] %)
                                   #(core/app "Nat.succ_le_succ" [] %1 %2 %3))
     (reflect-true-induction-records "Nat.ble_succ_eq_true" "_private.Init.Prelude.0.Nat.ble_succ_eq_true.match_1_1"
                                   #(ble-true %1 (core/succ %2))
                                   #(from-reflexive zero-value (core/succ %)) (fn [_ _ proof] proof))
     (indexed-order-induction-records "Nat.ble_eq_true_of_le" "_private.Init.Prelude.0.Nat.ble_eq_true_of_le.match_1_7"
                                     ble-true #(core/app "Nat.ble_self_eq_true" [] %)
                                     #(core/app "Nat.ble_succ_eq_true" [] %1 %2 %3))
     [["Nat.not_le_of_not_ble_eq_true" 2 [] 0 (core/bind :forall inputs (core/app "Not" [] order))
       (core/bind :lambda (conj inputs [:witness order])
             (core/app "absurd" [core/zero] comparison (core/constant "False")
                  (core/app "Nat.ble_eq_true_of_le" [] left right witness) (core/variable :refutation)))]])))


(defn reflected-order-proof-finding [env pool dependencies]
  (let [records (concat (natural-order-below-records) (natural-le-dictionary-records) (core/natural-numeral-records)
                        (core/false-elimination-records)
                        (map #(vector core/record-matches? %)
                             (concat [(eq-cases-record) (equality-refl-alias-record)]
                                     (boolean-reflection-providers) (reflected-order-proof-records))))
        failures (vec (distinct (concat (mapcat :unmatched_declarations dependencies)
                                        (unmatched-indexed-order-families env pool)
                                        (core/unmatched-records env pool (map #(into ["Init.Prelude"] %) records)))))
        rule "natural-order-reflection-proofs-logical-v1"]
    (if (seq failures)
      {:kind "construction_obligation" :rule rule
       :reason "original reflected-order witnesses, their indices or selected supporting proofs have unmatched declarations"
       :unmatched_declarations failures}
      {:kind "conditional_construction" :rule rule
       :true_witness ["Nat.le_of_ble_eq_true" "original comparison equality" "original order proof"]
       :false_witness ["Nat.not_le_of_not_ble_eq_true" "Nat.ble_eq_true_of_le" "original order witness" "absurd"]
       :true_induction ["Nat.rec" "original lower operand"]
       :false_induction ["Nat.le.rec" "original order proof"]
       :impossible_branch ["strictly positive lower operand" 0 "original Bool.ctorIdx" "False"]
       :checked_declarations (into [] (distinct)
                                   (concat (mapcat :checked_declarations dependencies)
                                           ["Nat.le" "Nat.le.refl" "Nat.le.step" "Nat.le.rec" "Nat.le.below.rec"]
                                           (map (comp first second) records)))
       :pending_contracts ["admitted original operand and witness instances"
                           "selected native decision and caller execution"]})))


(defn- natural-antisymmetry-records []
  (let [entry "Nat.le_antisymm"
        matcher "_private.Init.Prelude.0.Nat.le_antisymm.match_1_1"
        lower (core/variable :lower) upper (core/variable :upper) proof (core/variable :proof)
        back (core/variable :back) prior (core/variable :prior) child (core/variable :child)
        transport-back (core/variable :transport-back)
        le core/natural-le-claim
        order (partial le lower)
        raw-order #(core/app "Nat.le" [] lower %)
        reverse-fields #(vector [:transport-back (le % lower)])
        args [[:lower core/nat] [:upper core/nat] [:proof (order upper)] [:back (le upper lower)]]
        result #(core/eq core/nat lower %)
        motive (core/bind :lambda (subvec args 1) (result upper))
        reflexive (core/app "Nat.le.refl" [] lower)
        step-proof (core/app "Nat.le.step" [] lower prior child)
        base-fields [[:back (le lower lower)]]
        step-fields [[:prior core/nat] [:child (raw-order prior)] [:back (le (core/succ prior) lower)]]
        zero-case (core/bind :lambda base-fields (core/app "rfl" [core/one] core/nat lower))
        successor-case (core/bind :lambda step-fields
                             (core/app "absurd" [core/zero] (core/lt lower lower) (result (core/succ prior))
                                  (core/app "Nat.lt_of_le_of_lt" [] lower prior lower child back)
                                  (core/app "Nat.lt_irrefl" [] lower)))
        match-args (into [[:lower core/nat] [:motive (core/bind :forall (subvec args 1) [:sort core/zero])]]
                         (conj (subvec args 1)
                               [:refl (core/bind :forall base-fields (core/call :motive lower reflexive back))]
                               [:step (core/bind :forall step-fields (core/call :motive (core/succ prior) step-proof back))]))
        case-upper (core/variable :case-upper) case-proof (core/variable :case-proof)
        match-result (core/call :motive upper proof back)
        case-motive (core/bind :lambda [[:case-upper core/nat] [:case-proof (raw-order case-upper)]]
                          (core/bind :forall [[nil (core/eq core/nat upper case-upper)]
                                         [nil (core/app "HEq" [core/zero] (order upper) proof
                                                   (raw-order case-upper) case-proof)]]
                                match-result))
        transport (fn [branch answer]
                    (dependent-order-transport order raw-order #(core/call :motive %1 %2 transport-back)
                                               [upper proof] branch answer reverse-fields [back]))]
    [[entry 2 [] 0 (core/bind :forall args (result upper))
      (core/bind :lambda args (core/app matcher [] lower motive upper proof back zero-case successor-case))]
     [matcher 1 [1] 0 (core/bind :forall match-args match-result)
      (core/bind :lambda match-args
            (core/app "Nat.le.casesOn" [] lower case-motive upper proof
                 (transport [lower reflexive] (core/call :refl transport-back))
                 (core/bind :lambda [[:prior core/nat] [:child (raw-order prior)]]
                       (transport [(core/succ prior) step-proof] (core/call :step prior child transport-back)))
                 (core/app "Eq.refl" [core/one] core/nat upper)
                 (core/app "HEq.refl" [core/zero] (order upper) proof)))]]))


(defn- natural-weak-strict-transitivity-record []
  (let [left (core/variable :left) mid (core/variable :mid) right (core/variable :right)
        weak (core/variable :weak) strict (core/variable :strict)
        args [[:left core/nat] [:mid core/nat] [:right core/nat] [:weak (core/natural-le-claim left mid)] [:strict (core/lt mid right)]]]
    ["Nat.lt_of_le_of_lt" 2 [] 0 (core/bind :forall args (core/lt left right))
     (core/bind :lambda args
           (core/app "Nat.le_trans" [] (core/succ left) (core/succ mid) right
                (core/app "Nat.succ_le_succ" [] left mid weak) strict))]))


(defn- natural-zero-from-order-record []
  (let [value (core/variable :value)
        zero-value (shapes/nat-numeral 0)
        args [[:value core/nat] [:bound (core/natural-le-claim value zero-value)]]
        result (core/eq core/nat value zero-value)]
    ["Nat.eq_zero_of_le_zero" 2 [] 0 (core/bind :forall args result)
     (core/bind :lambda args (core/app "Nat.le_antisymm" [] value zero-value (core/variable :bound)
                             (core/app "Nat.zero_le" [] value)))]))


(defn natural-zero-from-order-finding [env pool dependencies]
  (let [prelude (concat (natural-le-dictionary-records) (natural-strict-order-records) (core/natural-numeral-records)
                        (map #(vector core/record-matches? %)
                             (concat (natural-zero-le-records) (natural-antisymmetry-records)
                                     [(natural-order-cases-record) (core/natural-strict-irreflexivity-record)
                                      (natural-weak-strict-transitivity-record)])))
        records (cons ["Init.Data.Nat.Basic" core/record-matches? (natural-zero-from-order-record)]
                      (map #(into ["Init.Prelude"] %) prelude))
        failures (vec (distinct (concat (mapcat :unmatched_declarations dependencies)
                                        (core/unmatched-records env pool records))))
        rule "natural-zero-from-order-logical-v1"]
    (if (seq failures)
      {:kind "construction_obligation" :rule rule
       :reason "the original zero bound, antisymmetry branch or dependent transport has an unmatched declaration"
       :unmatched_declarations failures}
      {:kind "conditional_construction" :rule rule
       :endpoint_order ["original natural" 0]
       :opposing_witnesses ["original upper bound by zero" "Nat.zero_le at the original natural"]
       :eliminator ["Nat.le.casesOn" "original forward proof"]
       :reflexive_case "reflexive equality at the original lower natural"
       :successor_case ["Nat.lt_of_le_of_lt" "original predecessor proof and reverse bound" "Nat.lt_irrefl" "absurd"]
       :transport_order ["upper natural index" "original forward proof with indexed reverse bound"]
       :checked_declarations (into [] (distinct)
                                   (concat (mapcat :checked_declarations dependencies)
                                           (map (comp first peek) records)))
       :pending_contracts ["admitted original natural and supplied upper-bound proof"]})))


(defn reflected-selection-records []
  (let [prop [:sort core/zero] p (core/variable :p) bit (core/variable :bit) proof (core/variable :proof)
        decision (core/app "Decidable" [] p) input (core/variable :input)
        intro (core/app "Decidable.intro" [] p bit proof)
        fields [[:bit core/bool-type] [:proof (core/reflects bit p)]]
        prefix [[:p prop] [:motive (core/arrow decision [:sort core/u])]]
        minor [:branch (core/bind :forall fields (core/call :motive intro))]
        args (conj prefix [:input decision] minor)
        rec-prefix (conj prefix minor)
        carrier (core/variable :carrier)
        yes (core/variable :yes) no (core/variable :no)
        if-args [[:carrier [:sort core/u]] [:p prop] [:input decision] [:yes carrier] [:no carrier]]]
    [[core/recursor-matches? ["Decidable.rec" "Decidable" 1 1
                         (core/bind :forall (conj rec-prefix [:input decision]) (core/call :motive input))
                         [["Decidable.intro" 2 (core/bind :lambda (into rec-prefix fields) (core/call :branch bit proof))]]]]
     [core/record-matches? ["Decidable.casesOn" 1 [1] 1 (core/bind :forall args (core/call :motive input))
                       (core/bind :lambda args
                             (core/app "Decidable.rec" [core/u] p (core/variable :motive)
                                  (core/bind :lambda fields (core/call :branch bit proof)) input))]]
     [core/record-matches? ["Decidable.isTrue" 1 [1] 0 (core/bind :forall [[:p prop] [nil p]] decision)
                       (core/bind :lambda [[:p prop] [:proof p]]
                             (core/app "Decidable.intro" [] p (core/constant "Bool.true") proof))]]
     [core/record-matches? ["Decidable.isFalse" 1 [1] 0 (core/bind :forall [[:p prop] [nil (core/app "Not" [] p)]] decision)
                       (core/bind :lambda [[:p prop] [:proof (core/app "Not" [] p)]]
                             (core/app "Decidable.intro" [] p (core/constant "Bool.false") proof))]]
     [core/record-matches? ["ite" 1 [1] 1 (core/bind :forall if-args carrier)
                       (core/bind :lambda if-args
                             (core/app "dite" [core/u] carrier p input
                                  (core/bind :lambda [[nil p]] yes) (core/bind :lambda [[nil (core/app "Not" [] p)]] no)))]]]))


(defn reflected-decision-cases [condition input result branch-witness on-false on-true]
  (let [declared (core/app "Decidable" [] condition)
        bit (core/variable :bit) witness (core/variable :witness)
        branch-bit (core/variable :branch-bit) branch-proof (core/variable :branch-proof)
        high (core/constant "Bool.true") low (core/constant "Bool.false")
        choice (core/bind :lambda [[:bit core/bool-type] [:witness (core/reflects bit condition)]]
                     (core/app "Bool.casesOn" [core/zero]
                          (core/bind :lambda [[:branch-bit core/bool-type]]
                                (core/bind :forall [[:branch-proof (core/reflects branch-bit condition)]]
                                      (result (core/app "Decidable.intro" [] condition branch-bit branch-proof))))
                          bit
                          (core/bind :lambda [[branch-witness (core/reflects low condition)]] on-false)
                          (core/bind :lambda [[branch-witness (core/reflects high condition)]] on-true)
                          witness))]
    (core/app "Decidable.casesOn" [core/zero] condition
         (core/bind :lambda [[:case declared]] (result (core/variable :case))) input choice)))


(defn reflected-branch-matcher-record [name parameters condition]
  (let [declared (core/app "Decidable" [] condition)
        input (core/variable :input)
        proof (core/variable :branch-proof)
        result #(core/call :motive %)
        branch (fn [callback tag type]
                 [callback (core/bind :forall [[:branch-proof type]]
                                 (result (core/app "Decidable.intro" [] condition (core/constant tag) proof)))])
        args (into parameters
                   [[:motive (core/arrow declared [:sort core/zero])] [:input declared]
                    (branch :on-true "Bool.true" condition)
                    (branch :on-false "Bool.false" (core/app "Not" [] condition))])]
    [name 1 [1] 0 (core/bind :forall args (result input))
     (core/bind :lambda args
           (reflected-decision-cases condition input result :branch-proof
                                     (core/call :on-false proof) (core/call :on-true proof)))]))


(def conditional-equations
  [["dite_eq_left" "dite" true] ["dite_eq_right" "dite" false]
   ["ite_eq_left" "ite" true] ["ite_eq_right" "ite" false]])


(defn- conditional-equation-record [[name operation positive?]]
  (let [p (core/variable :condition) carrier (core/variable :carrier)
        decision (core/app "Decidable" [] p)
        negative (core/app "Not" [] p)
        evidence (core/variable :evidence) input (core/variable :input)
        yes (core/variable :yes) no (core/variable :no)
        dependent? (= "dite" operation)
        chosen (if positive? :yes :no)
        chosen-evidence (if positive? p negative)
        chosen-value (if dependent? (core/call chosen evidence) (core/variable chosen))
        branch-type (fn [witness] (if dependent? (core/arrow witness carrier) carrier))
        args [[:condition [:sort core/zero]] [:input decision] [:evidence chosen-evidence]
              [:carrier [:sort core/u]] [:yes (branch-type p)] [:no (branch-type negative)]]
        conditional #(core/app operation [core/u] carrier p % yes no)
        result #(core/app "Eq" [core/u] carrier (conditional %) chosen-value)
        at (core/variable :branch-evidence)
        with-true (core/app "Decidable.isTrue" [] p at)
        with-false (core/app "Decidable.isFalse" [] p at)
        reflexive #(core/app "rfl" [core/u] carrier (conditional %))
        on-true (if positive?
                  (reflexive with-true)
                  (core/app "absurd" [core/zero] p (result with-true) at evidence))
        on-false (if positive?
                   (core/app "absurd" [core/zero] p (result with-false) evidence at)
                   (reflexive with-false))]
    [name 2 [] 1 (core/bind :forall args (result input))
     (core/bind :lambda args
           (core/app "decidable_of_decidable_of_iff.match_1" [] p
                (core/bind :lambda [[:at decision]] (result (core/variable :at))) input
                (core/bind :lambda [[:branch-evidence p]] on-true)
                (core/bind :lambda [[:branch-evidence negative]] on-false)))]))


(defn conditional-equation-finding [env pool dependencies]
  (let [records
        (concat (map #(into ["Init.Prelude"] %)
                     (concat (core/reflected-decision-kernel-records) (reflected-selection-records)
                             (map #(vector core/record-matches? %)
                                  (concat (core/reflected-decision-records)
                                          [(core/dependent-if-record true) (equality-refl-alias-record)]))))
                (map #(vector "Init.Core" core/record-matches? %)
                     (conj (mapv conditional-equation-record conditional-equations)
                           (reflected-branch-matcher-record "decidable_of_decidable_of_iff.match_1"
                                                           [[:condition [:sort core/zero]]] (core/variable :condition)))))
        failures (vec (distinct (concat (mapcat :unmatched_declarations dependencies)
                                        (core/unmatched-records env pool records))))
        rule "original-conditional-equations-logical-v1"]
    (if (seq failures)
      {:kind "construction_obligation" :rule rule
       :reason "the original conditionals, reflected decision or branch equality has an unmatched declaration"
       :unmatched_declarations failures}
      {:kind "conditional_construction" :rule rule
       :selection ["original Decidable value" "original Bool tag" "retained reflected witness"]
       :equations {:dependent ["dite_eq_left" "dite_eq_right"]
                   :ordinary ["ite_eq_left" "ite_eq_right"]}
       :matching_case "reflexivity of the selected original result at the supplied proof"
       :opposite_case "apply the original refutation to the original positive proof"
       :checked_declarations (into [] (distinct)
                                   (concat (mapcat :checked_declarations dependencies)
                                           (map (comp first peek) records)))
       :pending_contracts ["admitted original condition, decision, branches and supplied witness"
                           "actual selected execution where the conditional is used computationally"]})))

