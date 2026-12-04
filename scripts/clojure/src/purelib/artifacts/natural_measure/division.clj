(ns purelib.artifacts.natural-measure.division
  "Logical admission for Nat remainder bounds, fuel congruence, bounded subtraction, and joint division proofs."
  (:require [purelib.artifacts.expression-shapes :as shapes]
            [purelib.artifacts.natural-measure.arithmetic :as arithmetic]
            [purelib.artifacts.natural-measure.core :as core]
            [purelib.artifacts.natural-measure.order :as order]))

(set! *warn-on-reflection* true)

(defn- remainder-proof-by-decision [matcher args condition decision result yes no]
  (let [motive (core/bind :lambda [[:case-decision (core/app "Decidable" [] condition)]]
                     (result (core/variable :case-decision)))
        body (apply core/app matcher [] (into args [motive decision
                                               (core/bind :lambda [[:yes condition]] yes)
                                               (core/bind :lambda [[:no (core/app "Not" [] condition)]] no)]))]
    [:let :answer (result decision) body (core/variable :answer)]))


(defn- remainder-core-bound-records []
  (let [fuel (core/variable :fuel) divisor (core/variable :divisor) positive (core/variable :positive)
        dividend (core/variable :dividend) bound (core/variable :bound)
        remaining (core/variable :remaining) selected (core/variable :selected)
        zero-value (shapes/nat-numeral 0)
        positive-type (core/lt zero-value divisor)
        le (core/natural-le-claim divisor dividend)
        decrease (fn [witness] (core/app "Nat.div_rec_fuel_lemma" [] dividend divisor remaining positive witness bound))
        smaller (core/app "HSub.hSub" [core/zero core/zero core/zero] core/nat core/nat core/nat
                     (core/app "instHSub" [core/zero] core/nat (core/constant "instSubNat")) dividend divisor)
        worker #(core/app "Nat.modCore.go" [] divisor %1 %2 %3 %4)
        worker-bound (fn [amount]
                       (core/bind :forall [[:at core/nat] [:at-bound (core/lt (core/variable :at) amount)]]
                             (core/lt (worker positive amount (core/variable :at) (core/variable :at-bound)) divisor)))
        result #(core/lt (worker positive % dividend bound) divisor)
        inputs [[:fuel core/nat] [:divisor core/nat] [:positive positive-type]]
        zero-case (core/bind :lambda [[:dividend core/nat] [:bound (core/lt dividend core/nat-zero)]]
                        (core/app "absurd" [core/zero] (core/lt dividend core/nat-zero) (result core/nat-zero) bound (core/app "Nat.not_lt_zero" [] dividend)))
        on-true (core/bind :lambda [[:selected le]] (worker positive remaining smaller (decrease selected)))
        on-false (core/bind :lambda [[nil (core/app "Not" [] le)]] dividend)
        successor-value (fn [decision] (core/app "dite" [core/one] core/nat le decision on-true on-false))
        successor-result #(core/lt (successor-value %) divisor)
        is-false #(core/app "Decidable.isFalse" [] % (core/variable :no))
        worker-matcher "_private.Init.Prelude.0.Nat.modCoreGo_lt.match_1_1"
        worker-step (core/bind :lambda [[:remaining core/nat] [:previous-proof (worker-bound remaining)]
                                   [:dividend core/nat] [:bound (core/lt dividend (core/succ remaining))]]
                          (remainder-proof-by-decision
                           worker-matcher [divisor dividend] le (core/app "Nat.decLe" [] divisor dividend) successor-result
                           (core/call :previous-proof smaller
                                 (decrease (core/app "Decidable.reflects_decide" [] le
                                                (core/app "Decidable.isTrue" [] le (core/variable :yes)))))
                           (core/app "Nat.lt_of_not_le" [] divisor (successor-value (is-false le))
                                (core/variable :no))))
        entry [[:dividend core/nat] [:divisor core/nat] [:positive positive-type]]
        initial-bound (core/app "Nat.lt_succ_self" [] dividend)
        initial (core/bind :lambda [[:selected positive-type]] (worker selected (core/succ dividend) dividend initial-bound))
        retain (core/bind :lambda [[nil (core/app "Not" [] positive-type)]] dividend)
        core-value (fn [decision] (core/app "dite" [core/one] core/nat positive-type decision initial retain))
        core-result #(core/lt (core-value %) divisor)
        core-matcher "_private.Init.Prelude.0.Nat.modCore_lt.match_1_1"]
    [["Nat.modCoreGo_lt" 2 [] 0 (core/bind :forall inputs (worker-bound fuel))
      (core/bind :lambda inputs
            (core/app "Nat.rec" [core/zero] (core/bind :lambda [[:at-fuel core/nat]] (worker-bound (core/variable :at-fuel)))
                 zero-case worker-step fuel))]
     ["Nat.modCore_lt" 2 [] 0 (core/bind :forall entry (core/lt (core/app "Nat.modCore" [] dividend divisor) divisor))
      (core/bind :lambda entry
            (remainder-proof-by-decision
             core-matcher [divisor] positive-type (core/app "Nat.decLt" [] zero-value divisor) core-result
             (core/app "Nat.modCoreGo_lt" [] (core/succ dividend) divisor positive dividend initial-bound)
             (core/app "absurd" [core/zero] positive-type (core-result (is-false positive-type)) positive (core/variable :no))))]
     (order/reflected-branch-matcher-record worker-matcher [[:divisor core/nat] [:dividend core/nat]] le)
     (order/reflected-branch-matcher-record core-matcher [[:divisor core/nat]] positive-type)]))


(defn- mod-entry-records []
  (let [zero-value (shapes/nat-numeral 0)
        left (core/variable :left) right (core/variable :right) previous (core/variable :previous)
        index (core/variable :index)
        args [[:left core/nat] [:right core/nat]]
        fields [[:index core/nat] [:previous core/nat] [:same (core/eq core/nat index (core/succ previous))] [:step-right core/nat]]
        pattern (core/app "namedPattern" [core/one] core/nat index (core/succ previous) (core/variable :same))
        match-args (into [[:motive (core/arrow core/nat (core/arrow core/nat [:sort core/u]))]]
                         (conj args [:zero (core/bind :forall [[:step-right core/nat]] (core/call :motive zero-value (core/variable :step-right)))]
                               [:step (core/bind :forall fields (core/call :motive pattern (core/variable :step-right)))]))
        carrier (core/variable :carrier) named-left (core/variable :named-left) named-right (core/variable :named-right)
        named-args [[:carrier [:sort core/u]] [:named-left carrier] [:named-right carrier]
                    [nil (core/app "Eq" [core/u] carrier named-left named-right)]]]
    [["namedPattern" 1 [1] 1 (core/bind :forall named-args carrier) (core/bind :lambda named-args named-right)]
     ["Nat.mod" 1 [1] 0 (core/bind :forall args core/nat)
      (core/bind :lambda args
            (core/app "Nat.mod.match_1" [core/one] (core/bind :lambda [[nil core/nat] [nil core/nat]] core/nat) left right
                 (core/bind :lambda [[nil core/nat]] zero-value)
                 (core/bind :lambda [[:index core/nat] [:previous core/nat] [nil (core/eq core/nat index (core/succ previous))] [:right-arg core/nat]]
                       (core/app "ite" [core/one] core/nat (core/natural-le-claim (core/variable :right-arg) index)
                            (core/app "Nat.decLe" [] (core/variable :right-arg) index)
                            (core/app "Nat.modCore" [] index (core/variable :right-arg)) index))))]
     ["Nat.mod.match_1" 1 [1] 1 (core/bind :forall match-args (core/call :motive left right))
      (core/bind :lambda match-args
            (core/app "Nat.casesOn" [core/u] (core/bind :lambda [[:index core/nat]] (core/call :motive index right)) left
                 (core/call :zero right)
                 (core/bind :lambda [[:previous core/nat]]
                       (core/call :step (core/succ previous) previous (core/app "Eq.refl" [core/one] core/nat (core/succ previous)) right))))]]))


(defn- remainder-bound-records []
  (let [zero-value (shapes/nat-numeral 0)
        left (core/variable :left) right (core/variable :right) proof (core/variable :proof)
        positive #(core/lt zero-value %)
        result #(core/lt (arithmetic/remainder %1 %2) %2)
        motive-result #(core/call :motive %1 %2 %3)
        arguments (fn [l r p] [[l core/nat] [r core/nat] [p (positive (core/variable r))]])
        inputs (arguments :left :right :proof)
        motive (core/bind :lambda (arguments :case-left :case-right :case-proof)
                     (result (core/variable :case-left) (core/variable :case-right)))
        pred-left (core/variable :pred-left) pred-right (core/variable :pred-right)
        base-fields [[:pred-right core/nat] [:base-proof (positive (core/succ pred-right))]]
        step-fields [[:pred-left core/nat] [:step-right core/nat] [:step-positive (positive (core/variable :step-right))]]
        step-right (core/variable :step-right)
        step-le (core/natural-le-claim step-right (core/succ pred-left))
        step-value (fn [decision]
                     (core/app "ite" [core/one] core/nat step-le decision (core/app "Nat.modCore" [] (core/succ pred-left) step-right) (core/succ pred-left)))
        step-result #(core/lt (step-value %) step-right)
        reflected "_private.Init.Prelude.0.Nat.mod_lt.match_1_1"
        base (core/bind :lambda base-fields (core/app "Nat.zero_lt_succ" [] pred-right))
        step (core/bind :lambda step-fields
                   (remainder-proof-by-decision
                    reflected [pred-left step-right] step-le (core/app "Nat.decLe" [] step-right (core/succ pred-left)) step-result
                    (core/app "Nat.modCore_lt" [] (core/succ pred-left) step-right (core/variable :step-positive))
                    (core/app "Nat.lt_of_not_le" [] step-right (step-value (core/app "Decidable.isFalse" [] step-le (core/variable :no)))
                         (core/variable :no))))
        matcher "_private.Init.Prelude.0.Nat.mod_lt.match_1_3"
        match-args (into [[:motive (core/bind :forall (arguments :case-left :case-right :case-proof) [:sort core/zero])]]
                         (conj inputs [:base (core/bind :forall base-fields
                                                  (motive-result zero-value (core/succ pred-right) (core/variable :base-proof)))]
                               [:step (core/bind :forall step-fields
                                            (motive-result (core/succ pred-left) step-right (core/variable :step-positive)))]))
        supp-zero (positive core/nat-zero)
        zero-proof (core/variable :zero-proof)
        zero-branch (core/app "Nat.casesOn" [core/zero]
                         (core/bind :lambda [[:right-case core/nat]]
                               (core/bind :forall [[:bound-case (positive (core/variable :right-case))]]
                                     (motive-result core/nat-zero (core/variable :right-case) (core/variable :bound-case))))
                         right
                         (core/bind :lambda [[:zero-proof supp-zero]]
                               (core/app "False.elim" [core/zero] (motive-result core/nat-zero core/nat-zero zero-proof)
                                    (arithmetic/order-zero-contradiction (core/succ zero-value) supp-zero zero-proof)))
                         (core/bind :lambda [[:pred-right core/nat] [:base-proof (positive (core/succ pred-right))]]
                               (core/call :base pred-right (core/variable :base-proof)))
                         proof)]
    (into [["Nat.mod_lt" 2 [] 0 (core/bind :forall inputs (result left right))
            (core/bind :lambda inputs (core/app matcher [] motive left right proof base step))]
           [matcher 1 [1] 0 (core/bind :forall match-args (motive-result left right proof))
            (core/bind :lambda match-args
                  (core/app "Nat.casesOn" [core/zero] (core/bind :lambda [[:at core/nat]] (motive-result (core/variable :at) right proof)) left
                       zero-branch
                       (core/bind :lambda [[:pred-left core/nat]] (core/call :step pred-left right proof))))]
           (order/reflected-branch-matcher-record reflected [[:pred-left core/nat] [:step-right core/nat]] step-le)]
          (concat (remainder-core-bound-records) (mod-entry-records)))))


(defn- disjunction-match-record [name parameters left right]
  (let [disjunction (core/app "Or" [] left right)
        witness (core/variable :witness)
        value (core/variable :value)
        [left-minor right-minor]
        (map (fn [[minor tag type]]
               [minor (core/bind :forall [[:witness type]] (core/call :motive (core/app tag [] left right witness)))])
             [[:on-left "Or.inl" left] [:on-right "Or.inr" right]])
        args (into parameters [[:motive (core/arrow disjunction [:sort core/zero])] [:value disjunction]
                               left-minor right-minor])]
    [name 1 [1] 0 (core/bind :forall args (core/call :motive value))
     (core/bind :lambda args
           (core/app "Or.casesOn" [] left right
                (core/bind :lambda [[:at disjunction]] (core/call :motive (core/variable :at))) value
                (core/bind :lambda [[:witness left]] (core/call :on-left witness))
                (core/bind :lambda [[:witness right]] (core/call :on-right witness))))]))


(defn- natural-ge-claim [left right]
  (core/app "GE.ge" [core/zero] core/nat (core/constant "instLENat") left right))


(defn- order-disjunction [first second left right]
  (core/app "Or" [] (first left right) (second left right)))


(defn- order-disjunction-intro [tag first second left right proof]
  (core/app tag [] (first left right) (second left right) proof))


(defn- nat-equality [left right]
  (core/eq core/nat left right))


(defn- equality-or-strict-order-matcher [name]
  (let [left (core/variable :left) right (core/variable :right)
        previous-left (core/variable :previous-left) previous-right (core/variable :previous-right)
        proof (core/variable :proof) at (core/variable :at) major (core/variable :major)
        le core/natural-le-claim
        witness (fn [lower upper] [:proof (le lower upper)])
        inputs [[:left core/nat] [:right core/nat] (witness left right)]
        target #(core/call :motive %1 %2 %3)
        minors (mapv (fn [[name args a b]]
                       [name (core/bind :forall (conj args (witness a b)) (target a b proof))])
                     [[:zero-zero [] core/nat-zero core/nat-zero]
                      [:zero-succ [[:previous-right core/nat]] core/nat-zero (core/succ previous-right)]
                      [:succ-zero [[:previous-left core/nat]] (core/succ previous-left) core/nat-zero]
                      [:succ-succ [[:previous-left core/nat] [:previous-right core/nat]] (core/succ previous-left) (core/succ previous-right)]])
        args (into (into [[:motive (core/bind :forall inputs [:sort core/zero])]] inputs) minors)
        split-right (fn [a zero-case successor-case]
                      (core/app "Nat.casesOn" [core/zero]
                           (core/bind :lambda [[:at core/nat]]
                                 (core/bind :forall [[:major (le a at)]] (target a at major))) right
                           (core/bind :lambda [[:proof (le a core/nat-zero)]] zero-case)
                           (core/bind :lambda [[:previous-right core/nat] (witness a (core/succ previous-right))] successor-case)
                           major))]
    [name 1 [1] 0 (core/bind :forall args (target left right proof))
     (core/bind :lambda args
           (core/app "Nat.casesOn" [core/zero]
                (core/bind :lambda [[:at core/nat]]
                      (core/bind :forall [[:major (le at right)]] (target at right major))) left
                (core/bind :lambda [[:major (le core/nat-zero right)]]
                      (split-right core/nat-zero (core/call :zero-zero proof) (core/call :zero-succ previous-right proof)))
                (core/bind :lambda [[:previous-left core/nat] [:major (le (core/succ previous-left) right)]]
                      (split-right (core/succ previous-left) (core/call :succ-zero previous-left proof)
                                   (core/call :succ-succ previous-left previous-right proof)))
                proof))]))


(defn- equality-or-strict-order-records []
  (let [entry "Nat.eq_or_lt_of_le" minor (str entry "._f")
        matcher "_private.Init.Prelude.0.Nat.eq_or_lt_of_le.match_1_3"
        cases "_private.Init.Prelude.0.Nat.eq_or_lt_of_le.match_1_1"
        result (partial order-disjunction nat-equality core/lt)
        intro #(order-disjunction-intro %1 nat-equality core/lt %2 %3 %4)
        left (core/variable :left) right (core/variable :right)
        previous-left (core/variable :previous-left) previous-right (core/variable :previous-right)
        proof (core/variable :proof) premise (core/variable :premise) child (core/variable :child)
        equality (core/variable :equality) strict (core/variable :strict) at (core/variable :at)
        le core/natural-le-claim
        arguments (fn [a b] [[a core/nat] [b core/nat] [:proof (le (core/variable a) (core/variable b))]])
        inputs (arguments :left :right)
        motive (core/bind :lambda [[:at core/nat]]
                     (core/bind :forall [[:upper core/nat] [nil (le at (core/variable :upper))]] (result at (core/variable :upper))))
        below #(core/app "Nat.below" [core/zero] motive %)
        packed [:packed (below left)]
        minor-args (into [[:left core/nat] packed] (subvec inputs 1))
        match-motive (core/bind :lambda inputs (core/arrow (below left) (result left right)))
        predecessor-bound (le previous-left previous-right)
        successor-left (core/succ previous-left) successor-right (core/succ previous-right)
        successor-result (result successor-left successor-right)
        lift-equality (core/app "Eq.rec" [core/zero core/one] core/nat previous-left
                           (core/bind :lambda [[:at core/nat] [nil (nat-equality previous-left at)]]
                                 (nat-equality successor-left (core/succ at)))
                           (core/app "rfl" [core/one] core/nat successor-left) previous-right equality)
        zero-limit (le successor-left core/nat-zero)
        recurse [:apply [:apply [:projection "PProd" 0 child] previous-right] premise]
        zero-zero (core/bind :lambda [[nil (le core/nat-zero core/nat-zero)] [nil (below core/nat-zero)]]
                        (intro "Or.inl" core/nat-zero core/nat-zero (core/app "rfl" [core/one] core/nat core/nat-zero)))
        zero-succ (core/bind :lambda [[:previous-right core/nat] [nil (le core/nat-zero successor-right)] [nil (below core/nat-zero)]]
                        (intro "Or.inr" core/nat-zero successor-right
                               (core/app "Nat.succ_le_succ" [] core/nat-zero previous-right (core/app "Nat.zero_le" [] previous-right))))
        succ-zero (core/bind :lambda [[:previous-left core/nat] [:proof zero-limit] [nil (below successor-left)]]
                        (core/app "absurd" [core/zero] zero-limit (result successor-left core/nat-zero) proof
                             (core/app "Nat.not_succ_le_zero" [] previous-left)))
        succ-succ (core/bind :lambda [[:previous-left core/nat] [:previous-right core/nat]
                                 [:proof (le successor-left successor-right)] [:child (below successor-left)]]
                        [:let :premise predecessor-bound (core/app "Nat.le_of_succ_le_succ" [] previous-left previous-right proof)
                         (core/app cases [] previous-left previous-right
                              (core/bind :lambda [[nil (result previous-left previous-right)]] successor-result) recurse
                              (core/bind :lambda [[:equality (nat-equality previous-left previous-right)]]
                                    (intro "Or.inl" successor-left successor-right lift-equality))
                              (core/bind :lambda [[:strict (core/lt previous-left previous-right)]]
                                    (intro "Or.inr" successor-left successor-right
                                           (core/app "Nat.succ_le_succ" [] (shapes/nat-add-one previous-left) previous-right strict))))])]
    [[entry 2 [] 0 (core/bind :forall inputs (result left right))
      (core/bind :lambda inputs (core/app "Nat.brecOn" [core/zero] motive left (core/constant minor) right proof))]
     [minor 1 [1] 0 (core/bind :forall minor-args (result left right))
      (core/bind :lambda minor-args
            (core/app matcher [] match-motive left right proof zero-zero zero-succ succ-zero succ-succ (core/variable :packed)))]
     (equality-or-strict-order-matcher matcher)
     (disjunction-match-record cases (subvec inputs 0 2) (nat-equality left right) (core/lt left right))]))


(defn- natural-order-complement-records []
  (let [entry "Nat.lt_or_ge" minor (str entry "._f")
        matcher "_private.Init.Prelude.0.Nat.lt_or_ge.match_1_5"
        predecessor-case "_private.Init.Prelude.0.Nat.lt_or_ge.match_1_3"
        split-order "_private.Init.Prelude.0.Nat.lt_or_ge.match_1_1"
        result (partial order-disjunction core/lt natural-ge-claim)
        intro #(order-disjunction-intro %1 core/lt natural-ge-claim %2 %3 %4)
        both (partial order-disjunction nat-equality core/lt)
        left (core/variable :left) right (core/variable :right) at (core/variable :at) pred (core/variable :pred)
        equality (core/variable :equality) strict (core/variable :strict) greater (core/variable :greater)
        prior-result (core/variable :prior-result)
        inputs [[:left core/nat] [:right core/nat]]
        motive (core/bind :lambda [[:at core/nat]] (result left at))
        below #(core/app "Nat.below" [core/zero] motive %)
        minor-args (conj inputs [:packed (below right)])
        successor-result (result left (core/succ pred))
        constant-result (fn [proof] (core/bind :lambda [[nil proof]] successor-result))
        lift-equality (core/app "Eq.rec" [core/zero core/one] core/nat pred
                           (core/bind :lambda [[:at core/nat] [nil (nat-equality pred at)]] (core/lt at (core/succ pred)))
                           (core/app "Nat.le_refl" [] (core/succ pred)) left equality)
        step (core/bind :lambda [[:pred core/nat] [:prior-result (below (core/succ pred))]]
                   (core/app predecessor-case [] left pred (constant-result (result left pred))
                        [:projection "PProd" 0 prior-result]
                        (core/bind :lambda [[:strict (core/lt left pred)]]
                              (intro "Or.inl" left (core/succ pred)
                                     (core/app "Nat.le_succ_of_le" [] (core/succ left) pred strict)))
                        (core/bind :lambda [[:greater (natural-ge-claim left pred)]]
                              (core/app split-order [] left pred (constant-result (both pred left))
                                   (core/app "Nat.eq_or_lt_of_le" [] pred left greater)
                                   (core/bind :lambda [[:equality (nat-equality pred left)]]
                                         (intro "Or.inl" left (core/succ pred) lift-equality))
                                   (core/bind :lambda [[:strict (core/lt pred left)]]
                                         (intro "Or.inr" left (core/succ pred) strict))))))
        le core/natural-le-claim
        proof (core/variable :proof)
        widen (conj inputs [:proof (le left right)])]
    (into [[entry 2 [] 0 (core/bind :forall inputs (result left right))
            (core/bind :lambda inputs (core/app "Nat.brecOn" [core/zero] motive right (core/app minor [] left)))]
           [minor 1 [1] 0 (core/bind :forall minor-args (result left right))
            (core/bind :lambda minor-args
                  (core/app matcher [] (core/bind :lambda [[:at core/nat]] (core/arrow (below at) (result left at))) right
                       (core/bind :lambda [[nil (core/constant "Unit")] [nil (below core/nat-zero)]]
                             (intro "Or.inr" left core/nat-zero (core/app "Nat.zero_le" [] left)))
                       step (core/variable :packed)))]
           (core/natural-zero-successor-matcher matcher 0 core/zero core/nat-zero)
           (disjunction-match-record predecessor-case inputs (core/lt left right) (natural-ge-claim left right))
           (disjunction-match-record split-order inputs (nat-equality right left) (core/lt right left))
           ["Nat.le_succ_of_le" 2 [] 0 (core/bind :forall widen (le left (core/succ right)))
            (core/bind :lambda widen (core/app "Nat.le.step" [] left right proof))]]
          (equality-or-strict-order-records))))


(defn- natural-not-less-than-zero-record []
  (let [n (core/variable :n)
        inputs [[:n core/nat]]]
    ["Nat.not_lt_zero" 2 [] 0
     (core/bind :forall inputs (core/app "Not" [] (core/lt n (shapes/nat-numeral 0))))
     (core/bind :lambda inputs (core/app "Nat.not_succ_le_zero" [] n))]))


(defn- identity-record []
  (let [carrier (core/variable :carrier) value (core/variable :value)
        args [[:carrier [:sort core/u]] [:value carrier]]]
    ["id" 1 [1] 1 (core/bind :forall args carrier) (core/bind :lambda args value)]))


(defn- remainder-order-support-records []
  (let [prop [:sort core/zero]
        zero-value (shapes/nat-numeral 0)
        n (core/variable :n) left (core/variable :left) right (core/variable :right)
        inputs [[:n core/nat]]
        weak (core/natural-le-claim left right)
        weak-not (core/app "Not" [] weak)
        strict (core/lt right left)
        opposite (natural-ge-claim right left)
        order-args [[:left core/nat] [:right core/nat] [:refutation weak-not]]
        carrier (core/variable :carrier) instance (core/variable :instance)
        reversed-args [[:carrier [:sort [:successor core/u]]] [:instance (core/app "LE" [core/u] carrier)]
                       [:left carrier] [:right carrier]]
        a (core/variable :a) b (core/variable :b) result (core/variable :result)
        disjunction (core/app "Or" [] a b)
        proposition-args [[:a prop] [:b prop]]
        value (core/variable :value)
        fields [[:value disjunction] [:refutation (core/app "Not" [] b)]]
        resolve-args (into proposition-args fields)
        witness (core/variable :witness)
        fold-args (into proposition-args [[:result prop] [:value disjunction]
                                           [:on-left (core/arrow a result)] [:on-right (core/arrow b result)]])
        motive [:motive (core/arrow disjunction prop)]
        arms (mapv (fn [[name constructor type]]
                     [name (core/bind :forall [[:witness type]] (core/call :motive (core/app constructor [] a b witness)))])
                   [[:on-left "Or.inl" a] [:on-right "Or.inr" b]])
        rec-prefix (into (conj proposition-args motive) arms)
        case-args (into (conj proposition-args motive [:value disjunction]) arms)
        proof-at (core/call :motive value)
        callback #(core/bind :lambda [[:witness %1]] (core/call %2 witness))
        left-case (callback a :on-left) right-case (callback b :on-right)
        case-result (core/bind :forall case-args proof-at)
        matcher "_private.Init.Prelude.0.Or.elim.match_1_1"]
    [[core/data-matches? ["Or" [0 0 0] 0 2 ["Or.inl" "Or.inr"] (core/bind :forall proposition-args prop)]]
     [core/constructor-matches? ["Or.inl" "Or" 0 0 2 1 (core/bind :forall (conj proposition-args [nil a]) disjunction)]]
     [core/constructor-matches? ["Or.inr" "Or" 0 1 2 1 (core/bind :forall (conj proposition-args [nil b]) disjunction)]]
     [core/recursor-matches? ["Or.rec" "Or" 0 2
                         (core/bind :forall (conj rec-prefix [:value disjunction]) proof-at)
                         [["Or.inl" 1 (core/bind :lambda (conj rec-prefix [:witness a]) (core/call :on-left witness))]
                          ["Or.inr" 1 (core/bind :lambda (conj rec-prefix [:witness b]) (core/call :on-right witness))]]]]
     [core/record-matches? ["Or.casesOn" 1 [1] 0 case-result
                       (core/bind :lambda case-args
                             (core/app "Or.rec" [] a b (core/variable :motive) left-case right-case value))]]
     [core/record-matches? (disjunction-match-record matcher proposition-args a b)]
     [core/record-matches? ["Or.elim" 2 [] 0 (core/bind :forall fold-args result)
                       (core/bind :lambda fold-args
                             (core/app matcher [] a b (core/bind :lambda [[nil disjunction]] result) value left-case right-case))]]
     [core/record-matches? ["Or.resolve_right" 2 [] 0 (core/bind :forall resolve-args a)
                       (core/bind :lambda resolve-args
                             (core/app "Or.elim" [] a b a value (core/app "id" [core/zero] a)
                                  (core/bind :lambda [[:witness b]] (core/app "absurd" [core/zero] b a witness (core/variable :refutation)))))]]
     [core/record-matches? (identity-record)]
     [core/record-matches? ["GE.ge" 1 [1] 1 (core/bind :forall reversed-args prop)
                       (core/bind :lambda reversed-args (core/app "LE.le" [core/u] carrier instance right left))]]
     [core/record-matches? ["Nat.lt_of_not_le" 2 [] 0 (core/bind :forall order-args strict)
                       (core/bind :lambda order-args
                             (core/app "Or.resolve_right" [] strict opposite (core/app "Nat.lt_or_ge" [] right left)
                                  (core/variable :refutation)))]]
     [core/record-matches? (natural-not-less-than-zero-record)]
     [core/record-matches? ["Nat.zero_lt_succ" 2 [] 0 (core/bind :forall inputs (core/lt zero-value (core/succ n)))
                       (core/bind :lambda inputs
                             (core/app "Nat.succ_le_succ" [] zero-value n (core/app "Nat.zero_le" [] n)))]]]))


(defn remainder-bound-finding [env pool dependencies]
  (let [records (concat (order/reflected-selection-records) (remainder-order-support-records) (core/mod-kernel-records)
                        (map #(vector core/record-matches? %)
                             (concat (remainder-bound-records) (natural-order-complement-records)
                                     (arithmetic/mod-records) (arithmetic/division-records "Nat.modCore" true)
                                     [(core/dependent-if-record true) (order/natural-zero-order-record core/natural-le-claim)])))
        failures (vec (distinct (concat (mapcat :unmatched_declarations dependencies)
                                        (core/unmatched-records env pool (map #(into ["Init.Prelude"] %) records)))))
        rule "natural-remainder-bound-logical-v1"]
    (if (seq failures)
      {:kind "construction_obligation" :rule rule
       :reason "the original remainder bound, guarded result or supporting proof has an unmatched declaration"
       :unmatched_declarations failures}
      {:kind "conditional_construction" :rule rule
       :remainder_dispatch ["HMod.hMod" "instHMod" "Mod.mod" "Nat.instMod" "Nat.mod"]
       :divisor_premise "original zero < divisor witness"
       :outer_zero_case ["Nat.zero_lt_succ" "original successor divisor"]
       :initial_fuel ["Nat.modCore_lt" "successor of original dividend" "Nat.lt_succ_self"]
       :worker ["Nat.modCoreGo_lt" "Nat.rec" "original fuel"]
       :zero_fuel_case ["Nat.not_lt_zero" "original dividend" "absurd"]
       :recursive_case ["Nat.decLe" "original divisor and current dividend"
                        "Nat.div_rec_fuel_lemma" "current dividend minus original divisor"
                        "predecessor fuel"]
       :small_dividend_case ["Nat.lt_of_not_le" "original selected result and order refutation"]
       :checked_declarations (into [] (distinct)
                                   (concat (mapcat :checked_declarations dependencies)
                                           (map (comp first second) records)))
       :order_complement ["Nat.lt_or_ge" "selected result and original divisor"
                          "Nat.eq_or_lt_of_le" "original predecessor order" "Eq.rec"]
       :pending_contracts ["actual caller inputs and selected native execution, including lean_nat_mod"]})))


(def remainder-owner "Purelib.Data.Nat.Remainder")

(def remainder-fuel-congruence
  "_private.Purelib.Data.Nat.Remainder.0.Purelib.Data.Nat.Remainder.fuel_congr")


(defn- fuel-bound-fields [value left right]
  [[:first-bound (core/lt value left)] [:second-bound (core/lt value right)]])


(defn- remainder-fuel-match-record [matcher]
  (let [value (core/variable :value) left (core/variable :first-fuel) right (core/variable :second-fuel)
        left-prev (core/variable :first-prev) right-prev (core/variable :second-prev)
        left-bound (core/variable :first-bound) right-bound (core/variable :second-bound)
        args [[:first-fuel core/nat] [:second-fuel core/nat]]
        inputs (into args (fuel-bound-fields value left right))
        left-fields (into [[:second-fuel core/nat]] (fuel-bound-fields value core/nat-zero right))
        right-fields (into [[:first-fuel core/nat]] (fuel-bound-fields value left core/nat-zero))
        step-fields (into [[:first-prev core/nat] [:second-prev core/nat]]
                          (fuel-bound-fields value (core/succ left-prev) (core/succ right-prev)))
        target #(core/call :motive %1 %2 %3 %4)
        input-type (core/bind :forall inputs [:sort core/zero])
        full (into [[:value core/nat] [:motive input-type]]
                   (conj inputs
                         [:left-zero (core/bind :forall left-fields (target core/nat-zero right left-bound right-bound))]
                         [:right-zero (core/bind :forall right-fields (target left core/nat-zero left-bound right-bound))]
                         [:step (core/bind :forall step-fields (target (core/succ left-prev) (core/succ right-prev) left-bound right-bound))]))
        at (core/variable :at) at-bound (core/variable :at-bound)
        motive (core/bind :lambda [[:at core/nat]]
                     (core/bind :forall [[:at-bound (core/lt value at)]] (target at right at-bound right-bound)))
        right-motive (core/bind :lambda [[:at core/nat]]
                           (core/bind :forall [[:at-bound (core/lt value at)]] (target (core/succ left-prev) at left-bound at-bound)))
        step (core/bind :lambda [[:first-prev core/nat] [:first-bound (core/lt value (core/succ left-prev))]]
                   (core/app "Nat.casesOn" [core/zero] right-motive right
                        (core/bind :lambda [[:second-bound (core/lt value core/nat-zero)]]
                              (core/call :right-zero (core/succ left-prev) left-bound right-bound))
                        (core/bind :lambda [[:second-prev core/nat] [:second-bound (core/lt value (core/succ right-prev))]]
                              (core/call :step left-prev right-prev left-bound right-bound))
                        right-bound))
        result (target left right left-bound right-bound)]
    [matcher 1 [1] 0 (core/bind :forall full result)
     (core/bind :lambda full
           (core/app "Nat.casesOn" [core/zero] motive left
                (core/bind :lambda [[:first-bound (core/lt value core/nat-zero)]]
                      (core/call :left-zero right left-bound right-bound))
                step left-bound))]))


(defn- remainder-fuel-transition [divisor positive value first-prev second-prev first-bound second-bound packed]
  (let [guard (core/natural-le-claim divisor value)
        decision (core/app "Nat.decLe" [] divisor value)
        checked (core/variable :guard-witness)
        less-value (core/app "HSub.hSub" [core/zero core/zero core/zero] core/nat core/nat core/nat
                        (core/app "instHSub" [core/zero] core/nat (core/constant "instSubNat")) value divisor)
        run #(core/app "Nat.modCore.go" [] divisor positive %1 %2 %3)
        decrease #(core/app "Nat.div_rec_fuel_lemma" [] value divisor %1 positive %2 %3)
        advance #(run %1 less-value (decrease %1 %2 %3))
        step-fuel (core/variable :step-fuel) step-bound (core/variable :step-bound)
        step-inputs [[:step-fuel core/nat] [:step-bound (core/lt value (core/succ step-fuel))]]
        step-run (run (core/succ step-fuel) value step-bound)
        negate (core/app "Not" [] guard)
        on-true (core/bind :lambda [[:branch-witness guard]]
                      (advance step-fuel (core/variable :branch-witness) step-bound))
        on-false (core/bind :lambda [[nil negate]] value)
        left (run (core/succ first-prev) value first-bound)
        right (run (core/succ second-prev) value second-bound)
        left-next (advance first-prev checked first-bound)
        right-next (advance second-prev checked second-bound)
        chain #(core/app "Eq.trans" [core/one] core/nat %1 %2 %3 %4 %5)
        equality #(core/app "Eq.symm" [core/one] core/nat %1 %2 %3)
        step-left (core/call :readback first-prev first-bound)
        step-right (core/call :readback second-prev second-bound)
        recursive
        (reduce (fn [term argument] [:apply term argument])
                [:projection "PProd" 0 packed]
                [less-value second-prev (decrease first-prev checked first-bound)
                 (decrease second-prev checked second-bound)])
        step-proof (fn [equation result composed]
                     [:let :readback (core/bind :forall step-inputs (core/eq core/nat step-run result))
                      (core/bind :lambda step-inputs (core/app equation [core/one] guard decision checked core/nat on-true on-false))
                      composed])]
    (core/app "dite" [core/zero] (core/eq core/nat left right) guard decision
         (core/bind :lambda [[:guard-witness guard]]
               (step-proof "dite_eq_left" (advance step-fuel checked step-bound)
                           (chain left left-next right step-left
                                  (chain left-next right-next right recursive (equality right right-next step-right)))))
         (core/bind :lambda [[:guard-witness negate]]
               (step-proof "dite_eq_right" value
                           (chain left value right step-left (equality right value step-right)))))))


(defn- remainder-fuel-congruence-records []
  (let [entry remainder-fuel-congruence minor (str entry "._f")
        matcher (str entry ".match_1_1")
        value (core/variable :value) divisor (core/variable :divisor) positive (core/variable :positive)
        first-fuel (core/variable :first-fuel) second-fuel (core/variable :second-fuel)
        first-prev (core/variable :first-prev) second-prev (core/variable :second-prev)
        first-bound (core/variable :first-bound) second-bound (core/variable :second-bound)
        prefix [[:divisor core/nat] [:positive (core/lt (shapes/nat-numeral 0) divisor)]]
        fuel-args [[:first-fuel core/nat] [:second-fuel core/nat]]
        bounds (partial fuel-bound-fields value)
        inputs (into [[:value core/nat] [:divisor core/nat] [:first-fuel core/nat] [:second-fuel core/nat] (second prefix)]
                     (bounds first-fuel second-fuel))
        result (fn [l r]
                 (core/eq core/nat (core/app "Nat.modCore.go" [] divisor positive l value first-bound)
                     (core/app "Nat.modCore.go" [] divisor positive r value second-bound)))
        motive (core/bind :lambda [[:first-fuel core/nat]]
                     (core/bind :forall (into [[:value core/nat] [:second-fuel core/nat]] (bounds first-fuel second-fuel))
                           (result first-fuel second-fuel)))
        below #(core/app "Nat.below" [core/zero] motive %)
        minor-args (into (conj prefix [:first-fuel core/nat] [:packed (below first-fuel)]
                               [:value core/nat] [:second-fuel core/nat])
                         (bounds first-fuel second-fuel))
        minor-motive (core/bind :lambda (into fuel-args (bounds first-fuel second-fuel))
                           (core/arrow (below first-fuel) (result first-fuel second-fuel)))
        impossible #(core/app "False.elim" [core/zero] (result %1 %2) (core/app "Nat.not_lt_zero" [] value %3))
        left-zero (core/bind :lambda (into [[:second-fuel core/nat]]
                                     (conj (bounds core/nat-zero second-fuel) [nil (below core/nat-zero)]))
                        (impossible core/nat-zero second-fuel first-bound))
        right-zero (core/bind :lambda (into [[:first-fuel core/nat]]
                                      (conj (bounds first-fuel core/nat-zero) [nil (below first-fuel)]))
                         (impossible first-fuel core/nat-zero second-bound))
        step (core/bind :lambda (into [[:first-prev core/nat] [:second-prev core/nat]]
                                (conj (bounds (core/succ first-prev) (core/succ second-prev)) [:packed (below (core/succ first-prev))]))
                   (remainder-fuel-transition divisor positive value first-prev second-prev
                                              first-bound second-bound (core/variable :packed)))]
    [[entry 2 [] 0 (core/bind :forall inputs (result first-fuel second-fuel))
      (core/bind :lambda inputs
            (core/app "Nat.brecOn" [core/zero] motive first-fuel (core/app minor [] divisor positive)
                 value second-fuel first-bound second-bound))]
     [minor 1 [1] 0 (core/bind :forall minor-args (result first-fuel second-fuel))
      (core/bind :lambda minor-args
            (core/app matcher [] value minor-motive first-fuel second-fuel first-bound second-bound
                 left-zero right-zero step (core/variable :packed)))]
     (remainder-fuel-match-record matcher)]))


(defn- equality-transitivity-record []
  (let [carrier (core/variable :carrier)
        left (core/variable :left) middle (core/variable :middle) right (core/variable :right)
        relation #(core/app "Eq" [core/u] carrier %1 %2)
        args [[:carrier [:sort core/u]] [:left carrier] [:middle carrier] [:right carrier]
              [:first (relation left middle)] [:second (relation middle right)]]
        at (core/variable :at)]
    ["Eq.trans" 2 [] 1 (core/bind :forall args (relation left right))
     (core/bind :lambda args
           (core/app "Eq.rec" [core/zero core/u] carrier middle
                (core/bind :lambda [[:at carrier] [nil (relation middle at)]] (relation left at))
                (core/variable :first) right (core/variable :second)))]))


(defn remainder-fuel-congruence-finding [env pool dependencies]
  (let [prelude [(equality-transitivity-record) (natural-not-less-than-zero-record)
                 (order/natural-zero-order-record core/natural-le-claim)
                 (peek (arithmetic/division-records "Nat.modCore" true))]
        records (into (mapv #(vector "Init.Prelude" core/record-matches? %) prelude)
                      (map #(vector remainder-owner core/record-matches? %))
                      (remainder-fuel-congruence-records))
        failures (vec (distinct (concat (mapcat :unmatched_declarations dependencies)
                                        (core/unmatched-records env pool records))))
        rule "original-remainder-fuel-congruence-logical-v1"]
    (if (seq failures)
      {:kind "construction_obligation" :rule rule
       :reason "the original fuel equality, guarded predecessor request or proof transport has an unmatched declaration"
       :unmatched_declarations failures}
      {:kind "conditional_construction" :rule rule
       :recursor ["Nat.brecOn" "original first fuel"]
       :unchanged_inputs ["original divisor" "original positivity witness"]
       :zero_cases ["first supplied bound" "second supplied bound"]
       :selected_request ["current dividend minus original divisor" "both original predecessor fuels"
                          "independent original decrease proofs"]
       :small_dividend_result ["first original result equals current dividend" "second original result equals current dividend"]
       :checked_declarations (into [] (distinct)
                                   (concat (mapcat :checked_declarations dependencies)
                                           (map (comp first peek) records)))
       :pending_contracts ["admitted actual operands and supplied strict fuel bounds"
                           "actual native execution of the original remainder operations"]})))


(defn- conjunction-decision-records []
  (let [prop [:sort core/zero]
        p (core/variable :left) q (core/variable :right)
        dp (core/variable :left-decision) dq (core/variable :right-decision)
        proof (core/variable :proof)
        pair (core/app "And" [] p q)
        parameters [[:left prop] [:right prop]]
        fields (conj parameters [:proof pair])
        dp-domain (core/app "Decidable" [] p) dq-domain (core/app "Decidable" [] q)
        inputs (conj parameters [:left-decision dp-domain] [:right-decision dq-domain])
        tag (fn [a b] (core/app "Bool.and" [] (core/app "Decidable.decide" [] p a) (core/app "Decidable.decide" [] q b)))
        reflected (fn [a b] (core/reflects (tag a b) pair))
        fields-of (fn [name idx target]
                    [name 2 [] 0 (core/bind :forall fields target)
                     (core/bind :lambda fields [:projection "And" idx proof])])
        matcher "instDecidableAnd.match_1"
        left-value (core/variable :left-witness)
        right-value (core/variable :right-witness)
        not-p (core/app "Not" [] p) not-q (core/app "Not" [] q)
        yes (core/constant "Bool.true") no (core/constant "Bool.false")
        decision #(core/app "Decidable.intro" [] %1 %2 %3)
        select #(core/call :motive %1 %2)
        left-true (decision p yes left-value)
        when-both [[:left-witness p] [:right-witness q]]
        when-right-false [[:left-witness p] [:right-witness not-q]]
        when-left-false [[:left-witness not-p] [:right-decision dq-domain]]
        decide-args (into parameters
                          [[:motive (core/arrow dp-domain (core/arrow dq-domain prop))]
                           [:left-decision dp-domain] [:right-decision dq-domain]
                           [:both (core/bind :forall when-both (select left-true (decision q yes right-value)))]
                           [:right-false (core/bind :forall when-right-false (select left-true (decision q no right-value)))]
                           [:left-false (core/bind :forall when-left-false (select (decision p no left-value) dq))]])
        right-split (order/reflected-decision-cases q dq (partial select left-true) :right-witness
                                             (core/call :right-false left-value right-value)
                                             (core/call :both left-value right-value))
        bool-left (core/variable :bool-left) bool-right (core/variable :bool-right)
        bool-inputs [[:bool-left core/bool-type] [:bool-right core/bool-type]]]
    [(fields-of "And.left" 0 p)
     (fields-of "And.right" 1 q)
     ["Bool.and" 1 [1] 0 (core/bind :forall bool-inputs core/bool-type)
      (core/bind :lambda bool-inputs
            (core/app "Bool.rec" [core/one] (core/bind :lambda [[nil core/bool-type]] core/bool-type)
                 no bool-right bool-left))]
     ["instDecidableAnd" 1 [1] 0 (core/bind :forall inputs (core/app "Decidable" [] pair))
      (core/bind :lambda inputs
            (core/app "Decidable.intro" [] pair (tag dp dq)
                 (core/app "instDecidableAnd._proof_1" [] p q dp dq)))]
     ["instDecidableAnd._proof_1" 2 [] 0 (core/bind :forall inputs (reflected dp dq))
      (core/bind :lambda inputs
            (core/app matcher [] p q (core/bind :lambda (subvec inputs 2) (reflected dp dq)) dp dq
                 (core/bind :lambda when-both (core/app "And.intro" [] p q left-value right-value))
                 (core/bind :lambda when-right-false
                       (core/bind :lambda [[:proof pair]] (core/call :right-witness (core/app "And.right" [] p q proof))))
                 (core/bind :lambda when-left-false
                       (core/bind :lambda [[:proof pair]] (core/call :left-witness (core/app "And.left" [] p q proof))))))]
     [matcher 1 [1] 0 (core/bind :forall decide-args (select dp dq))
      (core/bind :lambda decide-args
            (order/reflected-decision-cases p dp #(select % dq) :left-witness
                                      (core/call :left-false left-value dq) right-split))]]))


(defn- natural-subtract [value divisor]
  (core/app "HSub.hSub" [core/zero core/zero core/zero] core/nat core/nat core/nat (core/app "instHSub" [core/zero] core/nat (core/constant "instSubNat")) value divisor))


(defn- remainder-core [value divisor]
  (core/app "Nat.modCore" [] value divisor))


(defn- remainder-guards [value divisor]
  (let [positive (core/lt (shapes/nat-numeral 0) divisor)
        fits (core/natural-le-claim divisor value)
        positive-decision (core/app "Nat.decLt" [] (shapes/nat-numeral 0) divisor)
        fits-decision (core/app "Nat.decLe" [] divisor value)
        both (core/app "And" [] positive fits)
        both-decision (core/app "instDecidableAnd" [] positive fits positive-decision fits-decision)]
    {:positive positive :fits fits :both both
     :positive-decision positive-decision :fits-decision fits-decision :both-decision both-decision}))


(defn- remainder-step-result [value divisor]
  (let [{:keys [both both-decision]} (remainder-guards value divisor)]
    (core/app "ite" [core/one] core/nat both both-decision (remainder-core (natural-subtract value divisor) divisor) value)))


(defn- natural-eq-trans [left middle right first-proof second-proof]
  (core/app "Eq.trans" [core/one] core/nat left middle right first-proof second-proof))


(defn- natural-eq-symm [left right proof]
  (core/app "Eq.symm" [core/one] core/nat left right proof))


(defn- witnessed-remainder-step-record [name]
  (let [value (core/variable :value) divisor (core/variable :divisor) at (core/variable :at)
        positive-proof (core/variable :positive-proof) fits-proof (core/variable :fits-proof)
        {:keys [positive fits both positive-decision fits-decision both-decision]} (remainder-guards value divisor)
        positive-no (core/app "Not" [] positive) fits-no (core/app "Not" [] fits)
        smaller (natural-subtract value divisor)
        small-core (remainder-core smaller divisor)
        core (remainder-core value divisor)
        target (remainder-step-result value divisor)
        claim (core/eq core/nat core target)
        args [[:value core/nat] [:divisor core/nat]]
        bound #(core/app "Nat.lt_succ_self" [] %)
        run (fn [witness fuel x hf] (core/app "Nat.modCore.go" [] divisor witness fuel x hf))
        initial (fn [witness x] (run witness (core/succ x) x (bound x)))
        initial-result (initial positive-proof value)
        initial-claim (fn [x] (core/eq core/nat (remainder-core x divisor) (initial positive-proof x)))
        initialize (fn [equation x]
                     (core/app equation [core/one] positive positive-decision positive-proof core/nat
                          (core/bind :lambda [[:evidence positive]] (initial (core/variable :evidence) x))
                          (core/bind :lambda [[nil positive-no]] x)))
        decrease #(core/app "Nat.div_rec_fuel_lemma" [] value divisor value positive-proof % (bound value))
        advance #(run positive-proof value smaller (decrease %))
        take-result (advance fits-proof)
        small-initial (initial positive-proof smaller)
        step-equality (fn [theorem]
                        (core/app theorem [core/one] fits fits-decision fits-proof core/nat
                             (core/bind :lambda [[:evidence fits]] (advance (core/variable :evidence)))
                             (core/bind :lambda [[nil fits-no]] value)))
        branch-result #(core/app %1 [core/one] both both-decision %2 core/nat small-core value)
        refined-claim (fn [witness side]
                        (core/bind :lambda [[:condition both]]
                              (core/call witness (core/app side [] positive fits (core/variable :condition)))))
        start-value (core/call :start value)
        step-branch
        (core/bind :lambda [[:fits-proof fits]]
              [:let :take (core/eq core/nat initial-result take-result) (step-equality "dite_eq_left")
               (natural-eq-trans
                core initial-result target start-value
                (natural-eq-trans
                 initial-result take-result target (core/variable :take)
                 (natural-eq-trans
                  take-result small-initial target
                  (core/app remainder-fuel-congruence [] smaller divisor value (core/succ smaller) positive-proof
                       (decrease fits-proof) (bound smaller))
                  (natural-eq-trans
                   small-initial small-core target (natural-eq-symm small-core small-initial (core/call :start smaller))
                   (natural-eq-symm target small-core
                                    (branch-result "ite_eq_left" (core/app "And.intro" [] positive fits positive-proof fits-proof)))))))])
        small-branch
        (core/bind :lambda [[:fits-proof fits-no]]
              [:let :keep (core/eq core/nat initial-result value) (step-equality "dite_eq_right")
               (natural-eq-trans
                core initial-result target start-value
                (natural-eq-trans initial-result value target (core/variable :keep)
                                  (natural-eq-symm target value
                                                   (branch-result "ite_eq_right" (refined-claim :fits-proof "And.right")))))])
        positive-branch
        (core/bind :lambda [[:positive-proof positive]]
              [:let :start (core/bind :forall [[:at core/nat]] (initial-claim at))
               (core/bind :lambda [[:at core/nat]] (core/app "id" [core/zero] (initial-claim at) (initialize "dite_eq_left" at)))
               (core/app "dite" [core/zero] claim fits fits-decision step-branch small-branch)])
        zero-branch
        (core/bind :lambda [[:positive-proof positive-no]]
              [:let :keep (core/eq core/nat core value)
               (core/app "id" [core/zero] (core/eq core/nat core value) (initialize "dite_eq_right" value))
               (natural-eq-trans
                core value target (core/variable :keep)
                (natural-eq-symm target value
                                 (branch-result "ite_eq_right" (refined-claim :positive-proof "And.left"))))])]
    [name 2 [] 0 (core/bind :forall args claim)
     (core/bind :lambda args (core/app "dite" [core/zero] claim positive positive-decision positive-branch zero-branch))]))


(defn- remainder-bridge-records []
  (let [name (str remainder-owner ".core_eq")
        private-prefix (str "_private." remainder-owner ".0." remainder-owner ".")
        step (str private-prefix "core_step")
        matcher (str private-prefix "core_eq.match_1_1")
        value (core/variable :value) divisor (core/variable :divisor)
        previous (core/variable :previous)
        claim #(core/eq core/nat (remainder-core % divisor) (arithmetic/remainder % divisor))
        args [[:value core/nat] [:divisor core/nat]]
        motive (core/bind :lambda [[:value core/nat]] (claim value))
        zero-value (shapes/nat-numeral 0)
        zero-guards (remainder-guards zero-value divisor)
        zero-case (core/bind :lambda [[nil (core/constant "Unit")]]
                        (natural-eq-trans
                         (remainder-core zero-value divisor) (remainder-step-result zero-value divisor)
                         (arithmetic/remainder core/nat-zero divisor)
                         (core/app step [] zero-value divisor)
                         (core/app "ite_eq_right" [core/one] (:both zero-guards) (:both-decision zero-guards)
                              (core/bind :lambda [[:condition (:both zero-guards)]]
                                    (core/app "Nat.lt_irrefl" [] zero-value
                                         (core/app "Nat.lt_of_lt_of_le" [] zero-value divisor zero-value
                                              (core/app "And.left" [] (:positive zero-guards) (:fits zero-guards) (core/variable :condition))
                                              (core/app "And.right" [] (:positive zero-guards) (:fits zero-guards) (core/variable :condition)))))
                              core/nat (remainder-core (natural-subtract zero-value divisor) divisor) zero-value)))
        next (core/succ previous)
        {:keys [fits fits-decision positive both both-decision]} (remainder-guards next divisor)
        core (remainder-core next divisor)
        chosen (core/app "ite" [core/one] core/nat fits fits-decision core next)
        proof (core/variable :retained)
        successor-case
        (core/bind :lambda [[:previous core/nat]]
              (core/app "dite" [core/zero] (claim next) fits fits-decision
                   (core/bind :lambda [[:retained fits]]
                         (natural-eq-symm chosen core (core/app "ite_eq_left" [core/one] fits fits-decision proof core/nat core next)))
                   (core/bind :lambda [[:retained (core/app "Not" [] fits)]]
                         (natural-eq-trans
                          core next (arithmetic/remainder next divisor)
                          (natural-eq-trans
                           core (remainder-step-result next divisor) next (core/app step [] next divisor)
                           (core/app "ite_eq_right" [core/one] both both-decision
                                (core/bind :lambda [[:condition both]]
                                      (core/call :retained (core/app "And.right" [] positive fits (core/variable :condition))))
                                core/nat (remainder-core (natural-subtract next divisor) divisor) next))
                          (natural-eq-symm chosen next (core/app "ite_eq_right" [core/one] fits fits-decision proof core/nat core next))))))]
    [[name 2 [] 0 (core/bind :forall args (claim value))
      (core/bind :lambda args (core/app matcher [] motive value zero-case successor-case))]
     (core/natural-zero-successor-matcher matcher 0 core/zero core/nat-zero)
     (witnessed-remainder-step-record step)]))


(defn remainder-bridge-finding [env pool dependencies]
  (let [prelude (concat (core/conjunction-records) (core/mod-kernel-records) (core/unit-kernel-records)
                        (map #(vector core/record-matches? %)
                             (concat (conjunction-decision-records) (arithmetic/mod-records) (mod-entry-records)
                                     [(identity-record)])))
        records (concat (map #(into ["Init.Prelude"] %) prelude)
                        (map #(vector remainder-owner core/record-matches? %) (remainder-bridge-records)))
        failures (vec (distinct (concat (mapcat :unmatched_declarations dependencies)
                                        (core/unmatched-records env pool records))))
        rule "original-remainder-core-equation-logical-v1"]
    (if (seq failures)
      {:kind "construction_obligation" :rule rule
       :reason "the original remainder equation, guard branches or checked fuel request has an unmatched declaration"
       :unmatched_declarations failures}
      {:kind "conditional_construction" :rule rule
       :original_entry ["Nat.modCore" "Nat.mod" "original dividend and divisor"]
       :outer_cases ["zero dividend" "successor dividend"]
       :core_step_guards ["positive divisor" "divisor fits the dividend"]
       :successor_wrapper_guard ["Nat.decLe" "original divisor" "successor dividend"]
       :subtract_case ["original dividend minus divisor" "same original positive divisor"
                       remainder-fuel-congruence "successor fuel of the subtracted dividend"]
       :retain_cases ["nonpositive divisor" "divisor exceeds dividend"]
       :checked_declarations (into [] (distinct)
                                   (concat (mapcat :checked_declarations dependencies)
                                           (map (comp first peek) records)))
       :pending_contracts ["admitted original caller operands and supplied proof instances"
                           "actual native selection and execution, including lean_nat_mod"]})))


(def division-owner "Purelib.Data.Nat.Division")

(def ^:private joint-division-proof
  "_private.Purelib.Data.Nat.Division.0.Purelib.Data.Nat.Division.core_mod_add_div")


(defn- natural-multiply [left right]
  (core/app "HMul.hMul" [core/zero core/zero core/zero] core/nat core/nat core/nat
       (core/app "instHMul" [core/zero] core/nat (core/constant "instMulNat")) left right))


(defn- natural-divide [left right]
  (core/app "HDiv.hDiv" [core/zero core/zero core/zero] core/nat core/nat core/nat
       (core/app "instHDiv" [core/zero] core/nat (core/constant "Nat.instDiv")) left right))


(defn- quotient-remainder-sum [residue divisor quotient]
  (core/natural-add residue (natural-multiply divisor quotient)))


(defn- natural-congruence [from to result proof]
  (core/app "congrArg" [core/one core/one] core/nat core/nat from to (core/bind :lambda [[:operand core/nat]] (result (core/variable :operand))) proof))


(defn- lifted-remainder-and-quotient
  [divisor value original-rem selected-rem original-quot selected-quot rem-proof quot-proof rest]
  (let [sum #(quotient-remainder-sum %1 divisor %2)
        middle (sum selected-rem original-quot)]
    (natural-eq-trans
     (sum original-rem original-quot) middle value
     (natural-congruence original-rem selected-rem #(sum % original-quot) rem-proof)
     (natural-eq-trans
      middle (sum selected-rem selected-quot) value
      (natural-congruence original-quot selected-quot #(sum selected-rem %) quot-proof) rest))))


(defn- zero-product-sum [divisor value]
  (let [zero-value (shapes/nat-numeral 0)
        product (natural-multiply divisor zero-value)]
    (natural-eq-trans
     (core/natural-add value product) (core/natural-add value zero-value) value
     (natural-congruence product zero-value (partial core/natural-add value) (core/app "Nat.mul_zero" [] divisor))
     (core/app "Nat.add_zero" [] value))))


(defn- joint-division-successor [divisor positive fuel value bound packed]
  (let [zero-value (shapes/nat-numeral 0)
        fits (core/natural-le-claim divisor value) skips (core/app "Not" [] fits)
        decision (core/app "Nat.decLe" [] divisor value)
        checked (core/variable :fits-proof)
        rest (core/variable :residual)
        small (core/variable :smaller)
        r (core/variable :residue) q (core/variable :quotient)
        rem-proof (core/variable :remainder-equation) quot-proof (core/variable :quotient-equation)
        smaller (natural-subtract value divisor)
        decrease #(core/app "Nat.div_rec_fuel_lemma" [] value divisor fuel positive % bound)
        residue #(core/app "Nat.modCore.go" [] divisor positive %1 %2 %3)
        quotient #(core/app "Nat.div.go" [] divisor positive %1 %2 %3)
        current-rem (residue (core/succ fuel) value bound)
        current-quot (quotient (core/succ fuel) value bound)
        prior-rem (residue fuel rest small)
        prior-quot (quotient fuel rest small)
        prove (fn [equation yes no]
                (core/app equation [core/one] fits decision checked core/nat
                     (core/bind :lambda [[:witness fits]] (yes (core/variable :witness)))
                     (core/bind :lambda [[nil skips]] no)))
        prove-rem #(prove % (fn [witness] (residue fuel smaller (decrease witness))) value)
        prove-quot #(prove % (fn [witness] (shapes/nat-add-one (quotient fuel smaller (decrease witness)))) zero-value)
        factored (natural-multiply divisor q)
        one-more (natural-multiply divisor (core/succ q))
        distributed (core/natural-add factored divisor)
        traced-sum (quotient-remainder-sum prior-rem divisor prior-quot)
        recursively [:apply [:apply [:projection "PProd" 0 packed] rest] small]
        combine (natural-eq-trans
                 (core/natural-add r one-more) (core/natural-add r distributed) value
                 (natural-congruence one-more distributed (partial core/natural-add r) (core/app "Nat.mul_succ" [] divisor q))
                 (natural-eq-trans
                  (core/natural-add r distributed) (core/natural-add (core/natural-add r factored) divisor) value
                  (natural-eq-symm (core/natural-add (core/natural-add r factored) divisor) (core/natural-add r distributed)
                                   (core/app "Nat.add_assoc" [] r factored divisor))
                  (natural-eq-trans
                   (core/natural-add traced-sum divisor) (core/natural-add rest divisor) value
                   (natural-congruence traced-sum rest #(core/natural-add % divisor) recursively)
                   (natural-eq-trans
                    (core/natural-add rest divisor) (core/natural-add divisor rest) value
                    (core/app "Nat.add_comm" [] rest divisor)
                    (core/app "Purelib.Data.Nat.Subtraction.add_sub_of_le" [] divisor value checked)))))]
    (core/app "dite" [core/zero] (core/eq core/nat (quotient-remainder-sum current-rem divisor current-quot) value) fits decision
         (core/bind :lambda [[:fits-proof fits]]
               [:let :residual core/nat smaller
                [:let :smaller (core/lt smaller fuel) (decrease checked)
                 [:let :residue core/nat prior-rem
                  [:let :quotient core/nat prior-quot
                   [:let :remainder-equation (core/eq core/nat current-rem r) (prove-rem "dite_eq_left")
                    [:let :quotient-equation (core/eq core/nat current-quot (shapes/nat-add-one q)) (prove-quot "dite_eq_left")
                     (lifted-remainder-and-quotient divisor value current-rem r current-quot (shapes/nat-add-one q)
                                                    rem-proof quot-proof combine)]]]]]])
         (core/bind :lambda [[:fits-proof skips]]
               [:let :remainder-equation (core/eq core/nat current-rem value) (prove-rem "dite_eq_right")
                [:let :quotient-equation (core/eq core/nat current-quot zero-value) (prove-quot "dite_eq_right")
                 (lifted-remainder-and-quotient divisor value current-rem value current-quot zero-value
                                                rem-proof quot-proof (zero-product-sum divisor value))]]))))


(defn- joint-division-matcher-record [name]
  (let [fuel (core/variable :fuel) value (core/variable :value) bound (core/variable :bound)
        prev (core/variable :previous)
        pattern (fn [f] [[:value core/nat] [:bound (core/lt value f)]])
        inputs (into [[:fuel core/nat]] (pattern fuel))
        result #(core/call :motive % value bound)
        args (into [[:motive (core/bind :forall inputs [:sort core/zero])]]
                   (conj inputs
                         [:empty (core/bind :forall (pattern core/nat-zero) (result core/nat-zero))]
                         [:step (core/bind :forall (into [[:previous core/nat]] (pattern (core/succ prev))) (result (core/succ prev)))]))
        at (core/variable :at)
        part #(core/bind :lambda [[:bound (core/lt value %1)]] %2)]
    [name 1 [1] 0 (core/bind :forall args (result fuel))
     (core/bind :lambda args
           (core/app "Nat.casesOn" [core/zero]
                (core/bind :lambda [[:at core/nat]] (core/bind :forall [[:bound (core/lt value at)]] (result at))) fuel
                (part core/nat-zero (core/call :empty value bound))
                (core/bind :lambda [[:previous core/nat]] (part (core/succ prev) (core/call :step prev value bound)))
                bound))]))


(defn- joint-division-core-records []
  (let [helper (str joint-division-proof "._f")
        matcher (str joint-division-proof ".match_1_1")
        divisor (core/variable :divisor) positive (core/variable :positive)
        value (core/variable :value) bound (core/variable :bound)
        fuel (core/variable :fuel) prev (core/variable :previous)
        inputs (fn [f] [[:value core/nat] [:bound (core/lt value f)]])
        operation (fn [name f] (core/app name [] divisor positive f value bound))
        result #(core/eq core/nat (quotient-remainder-sum (operation "Nat.modCore.go" %) divisor (operation "Nat.div.go" %)) value)
        motion (core/bind :lambda [[:fuel core/nat]] (core/bind :forall (inputs fuel) (result fuel)))
        below #(core/app "Nat.below" [core/zero] motion %)
        prefix [[:divisor core/nat] [:positive (core/lt (shapes/nat-numeral 0) divisor)] [:fuel core/nat]]
        main-args (into prefix (inputs fuel))
        helper-args (into (conj prefix [:packed (below fuel)]) (inputs fuel))
        match-motive (core/bind :lambda (into [[:fuel core/nat]] (inputs fuel)) (core/arrow (below fuel) (result fuel)))
        base (core/bind :lambda (conj (inputs core/nat-zero) [nil (below core/nat-zero)])
                   (core/app "False.elim" [core/zero] (result core/nat-zero) (core/app "Nat.not_lt_zero" [] value bound)))
        successor (core/bind :lambda (into [[:previous core/nat]] (conj (inputs (core/succ prev)) [:next (below (core/succ prev))]))
                        (joint-division-successor divisor positive prev value bound (core/variable :next)))]
    [[joint-division-proof 2 [] 0 (core/bind :forall main-args (result fuel))
      (core/bind :lambda main-args (core/app "Nat.brecOn" [core/zero] motion fuel (core/app helper [] divisor positive) value bound))]
     [helper 1 [1] 0 (core/bind :forall helper-args (result fuel))
      (core/bind :lambda helper-args
            (core/app matcher [] match-motive fuel value bound base successor (core/variable :packed)))]
     (joint-division-matcher-record matcher)]))


(defn- joint-division-public-record []
  (let [name (str division-owner ".mod_add_div")
        zero-value (shapes/nat-numeral 0)
        value (core/variable :value) divisor (core/variable :divisor)
        ordinary-rem (arithmetic/remainder value divisor)
        ordinary-quot (natural-divide value divisor)
        core-rem (remainder-core value divisor)
        core-quot (core/app "Nat.div" [] value divisor)
        result #(quotient-remainder-sum % divisor ordinary-quot)
        args [[:value core/nat] [:divisor core/nat]]
        actual (result ordinary-rem)
        replaced (result core-rem)
        positivity (core/lt zero-value divisor) refutation (core/app "Not" [] positivity)
        decision (core/app "Nat.decLt" [] zero-value divisor)
        witness (core/variable :positive)
        initial (core/succ value)
        bound (core/app "Nat.lt_succ_self" [] value)
        run #(core/app %1 [] divisor %2 initial value bound)
        mod-run (run "Nat.modCore.go" witness)
        div-run (run "Nat.div.go" witness)
        construct (fn [lemma worker fallback]
                    (core/app lemma [core/one] positivity decision witness core/nat
                         (core/bind :lambda [[:witness positivity]] (run worker (core/variable :witness)))
                         (core/bind :lambda [[nil refutation]] fallback)))
        remainder-eq (core/variable :remainder-equation)
        quotient-eq (core/variable :quotient-equation)
        branch (fn [lemma rem-result quot-result continue]
                 [:let :remainder-equation (core/eq core/nat core-rem rem-result)
                  (core/app "id" [core/zero] (core/eq core/nat core-rem rem-result) (construct lemma "Nat.modCore.go" value))
                  [:let :quotient-equation (core/eq core/nat ordinary-quot quot-result)
                   (core/app "id" [core/zero] (core/eq core/nat ordinary-quot quot-result)
                        (core/app "id" [core/zero] (core/eq core/nat core-quot quot-result) (construct lemma "Nat.div.go" zero-value)))
                   (lifted-remainder-and-quotient divisor value core-rem rem-result ordinary-quot quot-result
                                                  remainder-eq quotient-eq continue)]])
        select (core/app "dite" [core/zero] (core/eq core/nat replaced value) positivity decision
                    (core/bind :lambda [[:positive positivity]]
                          (branch "dite_eq_left" mod-run div-run
                                  (core/app joint-division-proof [] divisor witness initial value bound)))
                    (core/bind :lambda [[:positive refutation]]
                          (branch "dite_eq_right" value zero-value (zero-product-sum divisor value))))
        bridge (natural-eq-symm core-rem ordinary-rem (core/app (str remainder-owner ".core_eq") [] value divisor))]
    [name 2 [] 0 (core/bind :forall args (core/eq core/nat actual value))
     (core/bind :lambda args
           (natural-eq-trans actual replaced value (natural-congruence ordinary-rem core-rem result bridge) select))]))


(def addition-proof-names ["Nat.add_assoc" "Nat.add_comm" "Nat.succ_add" "Nat.zero_add"])

(def ^:private addition-proof-owner "Init.Data.Nat.Basic")


(defn- fixed-operand-proof-spine [name fixed result base step]
  (let [matcher (str "_private." addition-proof-owner ".0." name ".match_1_1")
        minor (str name "._f")
        fixed-values (mapv (comp core/variable first) fixed)
        index (core/variable :index) prev (core/variable :previous) at (core/variable :at)
        zero-value (shapes/nat-numeral 0)
        args (conj fixed [:index core/nat])
        motive (core/bind :lambda [[:index core/nat]] (core/bind :forall fixed (result index)))
        below #(core/app "Nat.below" [core/zero] motive %)
        packed (core/variable :packed)
        minor-args (into [[:index core/nat] [:packed (below index)]] fixed)
        predecessor (reduce (fn [function argument] [:apply function argument]) [:projection "PProd" 0 packed] fixed-values)
        selection #(apply core/call :motive (conj fixed-values %))
        selected-args (into [[:motive (core/bind :forall args [:sort core/zero])]]
                            (conj args
                                  [:base (core/bind :forall fixed (selection zero-value))]
                                  [:step (core/bind :forall (conj fixed [:previous core/nat]) (selection (core/succ prev)))]))]
    [[name 2 [] 0 (core/bind :forall args (result index))
      (core/bind :lambda args (apply core/app "Nat.brecOn" [core/zero] motive index (core/constant minor) fixed-values))]
     [minor 1 [1] 0 (core/bind :forall minor-args (result index))
      (core/bind :lambda minor-args
            (apply core/app matcher []
                   (into [(core/bind :lambda args (core/arrow (below index) (result index)))]
                         (into fixed-values
                               [index
                                (core/bind :lambda (conj fixed [nil (below zero-value)]) base)
                                (core/bind :lambda (conj fixed [:previous core/nat] [:packed (below (core/succ prev))])
                                      (step prev predecessor))
                                packed]))))]
     [matcher 1 [1] 0 (core/bind :forall selected-args (selection index))
      (core/bind :lambda selected-args
            (core/app "Nat.casesOn" [core/zero] (core/bind :lambda [[:at core/nat]] (selection at)) index
                 (apply core/call :base fixed-values)
                 (core/bind :lambda [[:previous core/nat]] (apply core/call :step (conj fixed-values prev)))))]]))


(defn- equality-backward-transport-record []
  (let [carrier [:sort core/u] level [:successor core/u]
        left (core/variable :left) right (core/variable :right) proof (core/variable :proof)
        target (core/variable :target) result (core/variable :result)
        equality #(core/app "Eq" [level] carrier %1 %2)
        args [[:left carrier] [:right carrier] [:proof (equality left right)] [:result right]]]
    ["Eq.mpr" 1 [1] 1 (core/bind :forall args left)
     (core/bind :lambda args
           (core/app "Eq.rec" [core/u level] carrier right
                (core/bind :lambda [[:target carrier] [nil (equality right target)]] target)
                result left (core/app "Eq.symm" [level] carrier left right proof)))]))


(defn- addition-proof-records []
  (let [zero-value (shapes/nat-numeral 0)
        x (core/variable :left) y (core/variable :middle)
        fixed [[:left core/nat]]
        add core/natural-add
        reflexive #(core/app "rfl" [core/one] core/nat %)
        lift #(core/app "congrArg" [core/one core/one] core/nat core/nat %1 %2 (core/constant "Nat.succ") %3)
        associativity (fn [z] (core/eq core/nat (add (add x y) z) (add x (add y z))))
        succ-left (fn [z] (core/eq core/nat (add (core/succ x) z) (core/succ (add x z))))
        commutativity (fn [z] (core/eq core/nat (add x z) (add z x)))
        commute-step
        (fn [prev earlier]
          (let [source (add x prev)
                reversed (add prev x)
                successor (shapes/nat-add-one prev)
                left (add x successor)
                desired (core/eq core/nat left (add successor x))
                transported (core/eq core/nat left (core/succ reversed))
                motive #(core/eq core/nat left %)
                eq-prop (core/app "Eq" [core/one] [:sort core/zero] desired transported)
                move (core/app "congrArg" [core/one core/one] core/nat [:sort core/zero]
                          (add (core/succ prev) x) (core/succ reversed)
                          (core/bind :lambda [[:at core/nat]] (motive (core/variable :at)))
                          (core/app "Nat.succ_add" [] prev x))]
            [:let :lifted (core/eq core/nat (core/succ source) (core/succ reversed)) (lift source reversed earlier)
             (core/app "Eq.mpr" [core/zero] desired transported (core/app "id" [core/zero] eq-prop move) (core/variable :lifted))]))]
    (concat
     (core/proof-spine-records "Nat.zero_add" "_private.Init.Data.Nat.Basic.0.Nat.zero_add.match_1_1"
                          zero-value #(core/eq core/nat (add zero-value %) %) (reflexive (add zero-value zero-value))
                          #(lift (core/app "Nat.add" [] zero-value %1) %1 %2))
     (fixed-operand-proof-spine
      "Nat.succ_add" fixed succ-left (reflexive (add (core/succ x) zero-value))
      #(lift (core/app "Nat.add" [] (core/succ x) %1) (add x (shapes/nat-add-one %1)) %2))
     (fixed-operand-proof-spine
      "Nat.add_assoc" (conj fixed [:middle core/nat]) associativity (reflexive (add (add x y) zero-value))
      #(lift (core/app "Nat.add" [] (add x y) %1) (core/app "Nat.add" [] x (core/app "Nat.add" [] y %1)) %2))
     (fixed-operand-proof-spine
      "Nat.add_comm" fixed commutativity
      (natural-eq-symm (add zero-value x) (add x zero-value) (core/app "Nat.zero_add" [] x))
      commute-step))))


(defn addition-proof-finding [env pool dependencies]
  (let [records (into [["Init.Core" core/record-matches? (equality-backward-transport-record)]
                      ["Init.Prelude" core/record-matches? (identity-record)]]
                      (map #(vector addition-proof-owner core/record-matches? %))
                      (addition-proof-records))
        failures (vec (distinct (concat (mapcat :unmatched_declarations dependencies)
                                        (core/unmatched-records env pool records))))
        rule "original-natural-addition-proofs-logical-v1"]
    (if (seq failures)
      {:kind "construction_obligation" :rule rule
       :reason "the original addition induction, operand order or proof transport has an unmatched declaration"
       :unmatched_declarations failures}
      {:kind "conditional_construction" :rule rule
       :induction ["Nat.brecOn" "original final operand" "immediate predecessor proof only"]
       :fixed_operands {"Nat.zero_add" [] "Nat.succ_add" ["original first operand"]
                        "Nat.add_assoc" ["original first operand" "original second operand"]
                        "Nat.add_comm" ["original first operand"]}
       :successor_congruence ["congrArg" "Nat.succ"]
       :commutativity_transport ["original right-side successor addition" "Nat.succ_add" "Eq.mpr"]
       :checked_declarations (into [] (distinct)
                                   (concat (mapcat :checked_declarations dependencies)
                                           (map (comp first peek) records)))
       :pending_contracts ["admitted original caller operands"
                           "actual selected addition execution where used computationally"]})))


(def ^:private bounded-subtraction-owner "Purelib.Data.Nat.Subtraction")

(def bounded-subtraction-name (str bounded-subtraction-owner ".add_sub_of_le"))


(defn- bounded-subtraction-matcher-record [name]
  (let [left (core/variable :left) right (core/variable :right)
        bound (core/variable :bound)
        smaller (core/variable :smaller-left) remaining (core/variable :smaller-right)
        at (core/variable :at)
        le core/natural-le-claim
        args [[:left core/nat] [:right core/nat] [:bound (le left right)]]
        left-zero [[:right core/nat] [:bound (le core/nat-zero right)]]
        right-zero [[:smaller-left core/nat] [:bound (le (core/succ smaller) core/nat-zero)]]
        next [[:smaller-left core/nat] [:smaller-right core/nat] [:bound (le (core/succ smaller) (core/succ remaining))]]
        target #(core/call :motive %1 %2 bound)
        inputs (into [[:motive (core/bind :forall args [:sort core/zero])]]
                     (conj args
                           [:left-zero (core/bind :forall left-zero (target core/nat-zero right))]
                           [:right-zero (core/bind :forall right-zero (target (core/succ smaller) core/nat-zero))]
                           [:step (core/bind :forall next (target (core/succ smaller) (core/succ remaining)))]))
        split-left (core/bind :lambda [[:at core/nat]] (core/bind :forall [[:bound (le at right)]] (target at right)))
        split-right (core/bind :lambda [[:at core/nat]]
                          (core/bind :forall [[:bound (le (core/succ smaller) at)]] (target (core/succ smaller) at)))
        first-arm (core/bind :lambda [[:bound (le core/nat-zero right)]] (core/call :left-zero right bound))
        successor (core/bind :lambda [[:smaller-left core/nat] [:bound (le (core/succ smaller) right)]]
                        (core/app "Nat.casesOn" [core/zero] split-right right
                             (core/bind :lambda [[:bound (le (core/succ smaller) core/nat-zero)]]
                                   (core/call :right-zero smaller bound))
                             (core/bind :lambda [[:smaller-right core/nat] [:bound (le (core/succ smaller) (core/succ remaining))]]
                                   (core/call :step smaller remaining bound))
                             bound))]
    [name 1 [1] 0 (core/bind :forall inputs (target left right))
     (core/bind :lambda inputs (core/app "Nat.casesOn" [core/zero] split-left left first-arm successor bound))]))


(defn- bounded-subtraction-records []
  (let [helper (str bounded-subtraction-name "._f")
        matcher (str "_private." bounded-subtraction-owner ".0." bounded-subtraction-name ".match_1_1")
        zero-value (shapes/nat-numeral 0)
        left (core/variable :left) right (core/variable :right) bound (core/variable :bound)
        prev-left (core/variable :smaller-left) prev-right (core/variable :smaller-right)
        next-left (core/succ prev-left) next-right (core/succ prev-right)
        le core/natural-le-claim sub natural-subtract add core/natural-add
        fields (fn [l r] [[:bound (le l r)]])
        inputs (fn [l] (into [[:right core/nat]] (fields l right)))
        args (into [[:left core/nat]] (inputs left))
        result #(core/eq core/nat (add %1 (sub %2 %1)) %2)
        motive (core/bind :lambda [[:left core/nat]] (core/bind :forall (inputs left) (result left right)))
        below #(core/app "Nat.below" [core/zero] motive %)
        minor-args (into [[:left core/nat] [:packed (below left)]] (inputs left))
        left-zero
        (core/bind :lambda (conj (inputs core/nat-zero) [nil (below core/nat-zero)])
              (natural-eq-trans (add zero-value (sub right zero-value)) (add zero-value right) right
                                (natural-congruence (sub right zero-value) right
                                                    (partial add zero-value) (core/app "Nat.sub_zero" [] right))
                                (core/app "Nat.zero_add" [] right)))
        right-zero
        (core/bind :lambda (into [[:smaller-left core/nat]]
                            (conj (fields next-left core/nat-zero) [nil (below next-left)]))
              (core/app "False.elim" [core/zero] (result next-left core/nat-zero) (core/app "Nat.not_succ_le_zero" [] prev-left bound)))
        new-subtraction (sub prev-right prev-left)
        old-subtraction (sub next-right next-left)
        new-sum (add prev-left new-subtraction)
        recursive [:apply [:apply [:projection "PProd" 0 (core/variable :next-pack)] prev-right]
                   (core/app "Nat.le_of_succ_le_succ" [] prev-left prev-right bound)]
        next
        (core/bind :lambda (into [[:smaller-left core/nat] [:smaller-right core/nat]]
                            (conj (fields next-left next-right) [:next-pack (below next-left)]))
              (natural-eq-trans
               (add next-left old-subtraction) (add next-left new-subtraction) next-right
               (natural-congruence old-subtraction new-subtraction (partial add next-left)
                                   (core/app "Nat.succ_sub_succ" [] prev-right prev-left))
               (natural-eq-trans
                (add next-left new-subtraction) (core/succ new-sum) next-right
                (core/app "Nat.succ_add" [] prev-left new-subtraction)
                (core/app "congrArg" [core/one core/one] core/nat core/nat new-sum prev-right (core/constant "Nat.succ") recursive))))]
    [[bounded-subtraction-name 2 [] 0 (core/bind :forall args (result left right))
      (core/bind :lambda args (core/app "Nat.brecOn" [core/zero] motive left (core/constant helper) right bound))]
     [helper 1 [1] 0 (core/bind :forall minor-args (result left right))
      (core/bind :lambda minor-args
            (core/app matcher [] (core/bind :lambda args (core/arrow (below left) (result left right)))
                 left right bound left-zero right-zero next (core/variable :packed)))]
     (bounded-subtraction-matcher-record matcher)]))


(defn- bounded-subtraction-leaves []
  (let [left (core/variable :left) right (core/variable :right)
        input [[:left core/nat]]
        zero-sub (natural-subtract left (shapes/nat-numeral 0))
        args (conj input [:right core/nat])]
    [["Nat.sub_zero" 2 [] 0 (core/bind :forall input (core/eq core/nat zero-sub left))
      (core/bind :lambda input (core/app "rfl" [core/one] core/nat zero-sub))]
     ["Nat.succ_sub_succ" 2 [] 0
      (core/bind :forall args (core/eq core/nat (natural-subtract (core/succ left) (core/succ right)) (natural-subtract left right)))
      (core/bind :lambda args (core/app "Nat.succ_sub_succ_eq_sub" [] left right))]]))


(defn bounded-subtraction-finding [env pool dependencies]
  (let [records (concat (map #(vector bounded-subtraction-owner core/record-matches? %) (bounded-subtraction-records))
                        (map #(vector "Init.Data.Nat.Basic" core/record-matches? %) (bounded-subtraction-leaves))
                        (map #(into ["Init.Prelude"] %) (core/false-elimination-records))
                        [["Init.Prelude" core/record-matches? (equality-transitivity-record)]
                         ["Init.Prelude" core/record-matches? (order/natural-zero-order-record core/natural-le-claim)]])
        failures (vec (distinct (concat (mapcat :unmatched_declarations dependencies)
                                        (core/unmatched-records env pool records))))
        rule "original-bounded-subtraction-reconstruction-logical-v1"]
    (if (seq failures)
      {:kind "construction_obligation" :rule rule
       :reason "the original bounded subtraction induction, order witness or reconstructed equality has an unmatched declaration"
       :unmatched_declarations failures}
      {:kind "conditional_construction" :rule rule
       :induction ["Nat.brecOn" "original left subtrahend"]
       :zero_subtrahend ["Nat.sub_zero" "Nat.zero_add" "original right operand"]
       :zero_minuend ["Nat.not_succ_le_zero" "original impossible order proof"]
       :successor_request ["both original predecessors" "Nat.le_of_succ_le_succ" "immediate predecessor proof"]
       :successor_reconstruction ["Nat.succ_sub_succ" "Nat.succ_add" "congrArg Nat.succ"]
       :checked_declarations (into [] (distinct)
                                   (concat (mapcat :checked_declarations dependencies)
                                           (map (comp first peek) records)))
       :pending_contracts ["admitted original operands and supplied order witness"
                           "actual selected arithmetic execution where used computationally"]})))


(defn- quotient-remainder-arithmetic-records []
  (let [zero-value (shapes/nat-numeral 0)
        x (core/variable :x) y (core/variable :y)
        args [[:x core/nat] [:y core/nat]]
        mul-succ (natural-multiply x (core/succ y))
        mul-zero (natural-multiply x zero-value)
        add-zero (core/natural-add x zero-value)
        reduction (fn [name fields left right]
                    [name 2 [] 0 (core/bind :forall fields (core/eq core/nat left right))
                     (core/bind :lambda fields (core/app "rfl" [core/one] core/nat left))])]
    [["Init.Data.Nat.Basic" core/record-matches?
       (reduction "Nat.mul_succ" args mul-succ (core/natural-add (natural-multiply x y) x))]
      ["Init.Data.Nat.Basic" core/record-matches? (reduction "Nat.mul_zero" [[:x core/nat]] mul-zero zero-value)]
      ["Init.Core" core/record-matches? (reduction "Nat.add_zero" [[:x core/nat]] add-zero x)]]))


(defn joint-division-finding [env pool dependencies]
  (let [prelude (concat (core/natural-binary-dispatch-records "Mul" "mul" "hMul" "instMulNat" "Nat.mul")
                        (core/natural-binary-dispatch-records "Div" "div" "hDiv" "Nat.instDiv" "Nat.div")
                        (map #(vector core/record-matches? %)
                             (core/natural-binary-spine-records "Nat.mul" "Nat.mul.match_1" (shapes/nat-numeral 0)
                                                          (constantly (shapes/nat-numeral 0))
                                                          #(core/app "Nat.add" [] %1 %2))))
        records (concat (map #(into ["Init.Prelude"] %) prelude)
                        (quotient-remainder-arithmetic-records)
                        (map #(vector division-owner core/record-matches? %)
                             (conj (joint-division-core-records) (joint-division-public-record))))
        failures (vec (distinct (concat (mapcat :unmatched_declarations dependencies)
                                        (core/unmatched-records env pool records))))
        rule "original-quotient-remainder-reconstruction-logical-v1"]
    (if (seq failures)
      {:kind "construction_obligation" :rule rule
       :reason "the joint original recursion, guarded quotient and remainder equations or reconstruction inputs have an unmatched declaration"
       :unmatched_declarations failures}
      {:kind "conditional_construction" :rule rule
       :original_bridge (str remainder-owner ".core_eq")
       :common_worker_inputs ["original divisor" "original positivity witness" "same fuel" "same dividend" "same fuel bound"]
       :initial_fuel "successor of the original dividend"
       :worker_recursor ["Nat.brecOn" "original shared fuel"]
       :fitting_request ["predecessor of the shared fuel" "original dividend minus divisor" "shared decrease proof"]
       :fitting_reconstruction ["Nat.mul_succ" "Nat.add_assoc" "original predecessor result"
                                "Nat.add_comm" "Purelib.Data.Nat.Subtraction.add_sub_of_le"]
       :zero_quotient_cases ["divisor is zero" "divisor exceeds dividend"]
       :checked_declarations (into [] (distinct)
                                   (concat (mapcat :checked_declarations dependencies)
                                           (map (comp first peek) records)))
       :pending_contracts ["admitted original caller operands and proof instances"
                           "actual native selection and execution of division, remainder and arithmetic"]})))

