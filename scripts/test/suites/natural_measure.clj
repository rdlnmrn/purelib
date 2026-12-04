(ns purelib.test.natural-measure
  "Retained positive evidence and rejection for the original natural number family."
  (:require [clojure.test :refer [deftest is]]
            [purelib.artifacts.bytes :as b]
            [purelib.artifacts.constructions :as constructions]
            [purelib.artifacts.contracts :as contracts]
            [purelib.artifacts.expression-shapes :as shapes]
            [purelib.artifacts.imports :as imports]
            [purelib.artifacts.names :as names]
            [purelib.artifacts.natural-measure :as measure]
            [purelib.artifacts.natural-measure.core :as measure-core]
            [purelib.artifacts.query :as query]
            [purelib.artifacts.structural-fields :as structural]
            [purelib.artifacts.typed :as t]
            [purelib.testing :as testing]
            [purelib.testing.compiled-audit :as fixture]
            [purelib.verification.lock :as lock])
  (:import [java.io RandomAccessFile]
           [java.nio.file CopyOption Files Path]
           [java.util LinkedHashMap]))

(defn- reference [env text]
  (let [pool (.-names ^purelib.artifacts.typed.Store (get-in env [:context :store]))]
    (get (:by-name env) (names/query pool (names/parse text)))))

(defn- with-changed-region! [^Path root search label ^purelib.artifacts.bytes.Region region offset replacement check]
  (let [original (.-path region)
        copy (.resolve root (str label ".olean"))]
    (Files/copy original copy (make-array CopyOption 0))
    (with-open [file (RandomAccessFile. (.toFile copy) "rw")]
      (.seek file offset)
      (.writeLong file (Long/reverseBytes replacement)))
    (let [base-open (or imports/*default-open-region* b/open-region)
          context (assoc (imports/context search) :open-region
                         (fn [cache path]
                           (if (= original (b/path path))
                             (b/open-region cache copy)
                             (base-open cache path))))]
      (check context)
      (imports/verify! context))))

(deftest ^{:kernel true :memory-gib 4 :heap-mib 1536} original-natural-family-requires-both-computation-rules
  (fixture/with-compiler!
    (fn [{:keys [search]}]
      (let [context (imports/context search)
            owner "Init.Prelude"
            env (imports/environment context [owner] true)
            pool (.-names ^purelib.artifacts.typed.Store (:store context))
            recursor-key (names/query pool (names/parse "Nat.rec"))
            requests [{:module owner :name recursor-key}]
            findings #(constructions/findings % requests [(measure/reader %)])
            [family :as valid] (findings env)
            declarations (LinkedHashMap. ^LinkedHashMap (:by-name env))
            recursor (.get declarations recursor-key)
            parts (.-parts ^purelib.artifacts.typed.Decoder (:decoder recursor))
            [_ _ [_ remaining-rules]] (b/ctor parts (nth (:fields recursor) 6) 1 2 0)]
        (is (= 1 (count valid)))
        (is (= "conditional_construction" (:kind family)))
        (is (= "natural-structural-family-v1" (:rule family)))
        (is (= ["Nat.rec" "Nat"] (:dependency_path family)))
        (is (= ["Nat" "Nat.zero" "Nat.succ" "Nat.rec"] (:checked_declarations family)))
        (is (= [{:constructor "Nat.zero" :recursive_fields []}
                {:constructor "Nat.succ" :recursive_fields [0]}]
               (:constructor_fields family)))
        (is (false? (:combined_certification family)))
        (.put declarations recursor-key (assoc-in recursor [:fields 6] remaining-rules))
        (let [[issue :as invalid] (findings (assoc env :by-name declarations))]
          (is (= 1 (count invalid)))
          (is (= "construction_obligation" (:kind issue)))
          (is (= "natural-structural-family-v1" (:rule issue)))
          (is (= ["Nat.rec"] (:unmatched_declarations issue))))
        (imports/verify! context)))))

(defn- gcd-mutations [unary proof reflected?]
  (let [parts (.-parts ^purelib.artifacts.typed.Decoder (:decoder unary))
        app-args #(nth (b/ctor parts % 5 2 8) 2)
        peel #(reduce (fn [term _] (get-in (b/ctor parts term 6 3 9) [2 2])) %1 (range %2))
        [with-measure step] (app-args (nth (:fields unary) 1))
        [_ measure] (app-args with-measure)
        [measured-request measure-case] (app-args (peel measure 1))
        [_ wrong-measure] (app-args measured-request)
        [measure-region measure-offset _] (b/ctor parts (peel measure-case 1) 6 3 9)
        [split _] (app-args (peel step 2))
        [_ cases] (app-args split)
        [before-nonzero nonzero-branch] (app-args (peel cases 3))
        [_ zero-branch] (app-args before-nonzero)
        [zero-region zero-offset [_ _ n]] (b/ctor parts zero-branch 6 3 9)
        [request-call retained-decrease] (app-args (peel nonzero-branch 1))
        [_ request] (app-args request-call)
        [request-region request-offset [_ m]] (b/ctor parts request 5 2 8)
        proof-body (if proof (peel (nth (:fields proof) 1) 3) retained-decrease)
        mod-proof (if reflected? proof-body (second (app-args proof-body)))
        [before-positive _] (app-args mod-proof)
        [proof-region proof-offset [with-dividend _]] (b/ctor parts before-positive 5 2 8)
        [_ dividend] (app-args with-dividend)]
    ;; The older proof's inverse-image type physically shares the measure expression.
    [["different-measure" measure-region (- measure-offset 8) wrong-measure
      (cond-> ["Nat.gcd._unary"] (not reflected?) (conj (names/render (:key proof))))]
     ["different-zero-result" zero-region (- zero-offset 8) m ["Nat.gcd._unary"]]
     ["different-request" request-region (- request-offset 8) n ["Nat.gcd._unary"]]
     ["different-decrease" proof-region (- proof-offset 8) dividend
      [(if proof (names/render (:key proof)) "Nat.gcd._unary")]]]))

(defn- reflected-gcd-mutations [env]
  (let [dite (reference env "dite")
        decide (reference env "Decidable.decide")
        reflect (reference env "Decidable.reflects_decide")
        parts (.-parts ^purelib.artifacts.typed.Decoder (:decoder dite))
        app-args #(nth (b/ctor parts % 5 2 8) 2)
        peel #(reduce (fn [term _] (get-in (b/ctor parts term 6 3 9) [2 2])) (nth (:fields %1) 1) (range %2))
        [branches _] (app-args (peel dite 5))
        [dite-region dite-offset [before-yes _]] (b/ctor parts branches 5 2 8)
        [_ no] (app-args before-yes)
        [decide-region projection-offset _] (b/ctor parts (peel decide 2) 11 3 8)
        [_ _ [_ reflection-field _]] (b/ctor parts (peel reflect 2) 11 3 8)]
    [["different-dite-true-branch" dite-region (- dite-offset 8) no ["dite"]]
     ["different-decision-field" decide-region (- projection-offset 16) reflection-field ["Decidable.decide"]]]))

(deftest ^{:kernel true :memory-gib 4 :heap-mib 1536} original-gcd-retains-the-first-field-measure-and-the-exact-decreasing-request
  (fixture/with-compiler!
    (fn [{:keys [root search]}]
      (let [module "Init.Data.Nat.Gcd"
            context (imports/context search)
            env (imports/environment context [module] true)
            unary (reference env "Nat.gcd._unary")
            proof-name "_private.Init.Data.Nat.Gcd.0.Nat.gcd._unary._proof_1"
            proof (reference env proof-name)
            findings (fn [env]
                       (into {} (map (juxt :rule identity))
                             (constructions/findings env [{:module module :name (:key (reference env "Nat.gcd"))}]
                                                     [(measure/reader env)])))
            valid (findings env)
            gcd-rule "natural-measure-gcd-logical-v1"
            fuel-rule "natural-measure-fuel-logical-v1"
            admitted (valid gcd-rule)
            fuel (valid fuel-rule)
            reflected? (some? (reference env "Bool.Reflects"))
            mutations (cond-> (gcd-mutations unary proof reflected?)
                        reflected? (into (reflected-gcd-mutations env)))]
        (is (= "conditional_construction" (:kind admitted)))
        (is (= ["Nat.gcd" "Nat.gcd._unary"] (:dependency_path admitted)))
        (is (= "WellFounded.Nat.fix" (:operator admitted)))
        (is (= ["m" "n"] (:initial_request admitted)))
        (is (= ["n % m" "m"] (:recursive_request admitted)))
        (is (= 1 (:maximum_recursive_requests_per_step admitted)))
        (is (= (into (if proof [proof-name] []) ["Nat.mod_lt" "Nat.zero_lt_of_ne_zero"])
               (:decrease_proof admitted)))
        (is (= (some? proof) (contains? (set (:checked_declarations admitted)) proof-name)))
        (is (false? (:combined_certification admitted)))
        (is (some #{"terminating measure and finite-request step"} (:pending_contracts fuel)))
        (is (some #{"actual execution dependencies, including the native GCD route"} (:pending_contracts admitted)))
        (when reflected?
          (is (every? (set (:checked_declarations admitted))
                      ["Decidable" "Decidable.intro" "Decidable.decide" "Decidable.reflects_decide"
                       "Bool.casesOn" "Bool.rec" "Bool.Reflects" "Bool.Reflects.match_1"])))
        (doseq [[changed region offset replacement expected] mutations]
          (with-changed-region! root search changed region offset replacement
            (fn [mutated]
              (let [invalid (findings (imports/environment mutated [module] true))]
                (is (= "construction_obligation" (:kind (invalid gcd-rule))) changed)
                (is (= expected (:unmatched_declarations (invalid gcd-rule))) changed)
                (is (= (:pending_contracts fuel) (:pending_contracts (invalid fuel-rule))) changed)))))
        (imports/verify! context)))))

(defn- reflected-order-proof-mutations [env]
  (let [reference (partial reference env)
        parts (.-parts ^purelib.artifacts.typed.Decoder (:decoder (reference "Nat.le_of_ble_eq_true")))
        app #(b/ctor parts % 5 2 8)
        args #(nth (app %) 2)
        before (comp first args)
        peel #(nth (iterate (fn [term] (get-in (b/ctor parts term 6 3 9) [2 2])) %1) %2)
        body #(peel (nth (:fields (reference %1)) 1) %2)
        application-at #(nth (iterate before %1) %2)
        [_ step] (args (before (body "Nat.le_of_ble_eq_true._f" 4)))
        [before-rec _] (args (peel step 4))
        [_ left-predecessor] (args (before before-rec))
        [forward-region forward-offset _] (app before-rec)
        [_ _ [_ _ _ reverse-entry]] (b/ctor parts (body "Nat.ble_eq_true_of_le" 3) 8 4 9)
        [reverse-region reverse-offset _] (app (application-at reverse-entry 2))
        [_ original-lower] (args (application-at reverse-entry 4))
        reverse-matcher "_private.Init.Prelude.0.Nat.ble_eq_true_of_le.match_1_7"
        [_ reverse-refl] (args (application-at (body reverse-matcher 8) 4))
        transport (peel reverse-refl 1)
        [transport-region transport-offset _] (app (application-at transport 3))
        [_ source-index] (args (application-at transport 6))
        [_ reversed-order] (args (before (body "Nat.not_le_of_not_ble_eq_true" 4)))
        [with-negative-left negative-right] (args (before reversed-order))
        [negative-region negative-offset _] (app with-negative-left)
        [_ true-branch] (args (before (body "Nat.decLe._proof_1" 2)))
        [with-true-left true-right] (args (before (peel true-branch 1)))
        [adapter-region adapter-offset _] (app with-true-left)
        [tag-region tag-offset _] (app (body "Bool.ctorIdx" 1))
        [_ false-tag] (args (before (body "Bool.ctorIdx" 1)))
        weaken (body "Nat.ble_succ_eq_true" 3)
        [weaken-region weaken-offset _] (app (application-at weaken 3))
        [_ weaken-right] (args (before weaken))]
    [["reflection-forward-original-predecessor" [forward-region (- forward-offset 8) left-predecessor]
      "Nat.le_of_ble_eq_true._f"]
     ["reflection-reverse-original-major" [reverse-region (- reverse-offset 8) original-lower]
      "Nat.ble_eq_true_of_le"]
     ["reflection-reverse-original-transport" [transport-region (- transport-offset 8) source-index] reverse-matcher]
     ["reflection-false-original-endpoints" [negative-region (- negative-offset 8) negative-right]
      "Nat.not_le_of_not_ble_eq_true"]
     ["reflection-adapter-original-true-direction" [adapter-region (- adapter-offset 8) true-right] "Nat.decLe._proof_1"]
     ["reflection-impossible-original-tag" [tag-region (- tag-offset 8) false-tag] "Bool.ctorIdx"]
     ["reflection-upper-extension-original-lower" [weaken-region (- weaken-offset 8) weaken-right]
      "Nat.ble_succ_eq_true"]]))

(deftest ^{:kernel true :memory-gib 4 :heap-mib 1536} original-reflected-order-proofs-retain-both-directions-and-witnesses
  (fixture/with-compiler!
    (fn [{:keys [root search]}]
      (let [owner "Init.Prelude"
            context (imports/context search)
            env (imports/environment context [owner] true)
            adapter "natural-reflected-order-decision-v1"
            proof "natural-order-reflection-proofs-logical-v1"
            rules #{adapter proof}
            findings (fn [env root]
                       (into {} (comp (filter #(rules (:rule %))) (map (juxt :rule identity)))
                             (constructions/findings env [{:module owner :name (:key (reference env root))}]
                                                     [(measure/reader env)])))
            division (findings env "Nat.div")
            remainder (findings env "Nat.modCore")
            observed (get division proof)]
        (is (every? #(= "conditional_construction" (:kind %)) (concat (vals division) (vals remainder))))
        (is (= ["Nat.div" "Nat.decLt" "Nat.decLe" "Nat.decLe._proof_1"] (:dependency_path observed)))
        (is (= ["Nat.modCore" "Nat.decLt" "Nat.decLe" "Nat.decLe._proof_1"] (get-in remainder [proof :dependency_path])))
        (is (= ["Nat.le_of_ble_eq_true" "original comparison equality" "original order proof"] (:true_witness observed)))
        (is (= ["Nat.not_le_of_not_ble_eq_true" "Nat.ble_eq_true_of_le" "original order witness" "absurd"]
               (:false_witness observed)))
        (is (= ["Nat.rec" "original lower operand"] (:true_induction observed)))
        (is (= ["Nat.le.rec" "original order proof"] (:false_induction observed)))
        (is (= ["strictly positive lower operand" 0 "original Bool.ctorIdx" "False"] (:impossible_branch observed)))
        (is (every? (set (:checked_declarations observed))
                    ["Eq.casesOn" "Bool.noConfusion" "Nat.zero_le" "Nat.ble_self_eq_true"
                     "Nat.ble_succ_eq_true" "_private.Init.Prelude.0.Nat.ble_eq_true_of_le.match_1_7"]))
        (is (false? (:combined_certification observed)))
        (doseq [[label [region offset replacement] failure] (reflected-order-proof-mutations env)]
          (with-changed-region! root search label region offset replacement
            (fn [mutated]
              (let [mutated (imports/environment mutated [owner] true)]
                (doseq [root ["Nat.div" "Nat.modCore"]]
                  (let [invalid (findings mutated root)]
                    (is (= "construction_obligation" (get-in invalid [proof :kind])) [label root])
                    (is (= [failure] (get-in invalid [proof :unmatched_declarations])) [label root])
                    (is (= (if (= failure "Nat.decLe._proof_1") "construction_obligation" "conditional_construction")
                           (get-in invalid [adapter :kind])) [label root])))))))
        (imports/verify! context)))))

(defn- division-arithmetic-mutations [env]
  (let [reference (partial reference env)
        parts (.-parts ^purelib.artifacts.typed.Decoder (:decoder (reference "Nat.add")))
        app #(b/ctor parts % 5 2 8)
        args #(nth (app %) 2)
        before (comp first args)
        lambda #(b/ctor parts % 6 3 9)
        peel #(nth (iterate (fn [term] (get-in (lambda term) [2 2])) %1) %2)
        body #(peel (nth (:fields (reference %1)) 1) %2)
        addition (body "Nat.add" 2)
        [index-region index-offset _] (app (nth (iterate before addition) 2))
        [_ left] (args addition)
        [_ step] (args (before (body "Nat.add._f" 3)))
        [step-region step-offset [_ _ successor-call]] (lambda (peel step 2))
        [_ predecessor-result] (args successor-call)
        [instance-region instance-offset _] (app (body "instAddNat" 0))
        [_ subtraction] (args (body "instSubNat" 0))
        [bound-region bound-offset [_ successor]] (app (body "Nat.lt_add_one" 1))
        [_ input] (args successor)
        [absurd-region absurd-offset [_ empty-proof]] (app (body "absurd" 4))
        [_ original-proof] (args empty-proof)
        [_ _ [_ _ diagonal-proposition]] (b/ctor parts (nth (:base (reference "_private.Init.Prelude.0.noConfusion_of_Nat.aux")) 2)
                                                   7 3 9)
        [_ true-type] (args (before diagonal-proposition))
        [not-region not-offset _] (b/ctor parts (body "Not" 1) 7 3 9)]
    [["division-addition-original-index" [index-region (- index-offset 8) left]
      {:addition ["Nat.add"] :bound ["Nat.add"]}]
     ["division-addition-original-successor" [step-region (- step-offset 8) predecessor-result]
      {:addition ["Nat.add._f"] :bound ["Nat.add._f"]}]
     ["division-addition-original-dictionary" [instance-region (- instance-offset 8) subtraction]
      {:addition ["instAddNat"] :bound ["instAddNat"]}]
     ["division-initial-bound-original-successor" [bound-region (- bound-offset 8) input]
      {:bound ["Nat.lt_add_one"]}]
     ["division-contradiction-original-refutation" [absurd-region (- absurd-offset 8) original-proof]
      {:contradiction ["absurd"]}]
     ["division-contradiction-original-empty-type" [not-region (- not-offset 8) true-type]
      {:contradiction ["Not"]}]]))

(deftest ^{:kernel true :memory-gib 4 :heap-mib 1536} original-division-arithmetic-retains-addition-and-initial-bound
  (fixture/with-compiler!
    (fn [{:keys [root search]}]
      (let [owner "Init.Prelude"
            context (imports/context search)
            env (imports/environment context [owner] true)
            rules {"natural-addition-structural-fuel-logical-v1" :addition
                   "natural-successor-initial-bound-logical-v1" :bound
                   "original-contradiction-logical-v1" :contradiction}
            findings (fn [env roots]
                       (into {} (keep (fn [finding]
                                        (when-let [key (rules (:rule finding))] [key finding])))
                             (constructions/findings env
                                                     (mapv #(hash-map :module owner :name (:key (reference env %))) roots)
                                                     [(measure/reader env)])))
            {:keys [addition bound] :as division} (findings env ["Nat.div"])
            remainder (findings env ["Nat.modCore"])
            contradiction (get (findings env ["Nat.sub_lt"]) :contradiction)
            checked (concat (vals division) (vals remainder) [contradiction])]
        (is (= #{:addition :bound :contradiction} (set (keys division)) (set (keys remainder))))
        (is (every? #(= "conditional_construction" (:kind %)) checked))
        (is (every? #(false? (:combined_certification %)) checked))
        (is (= ["Nat.div" "Nat.div.go" "Nat.div.go._f" "instAddNat" "Nat.add"] (:dependency_path addition)))
        (is (= "original second operand" (:structural_input addition)))
        (is (= ["Nat.succ" "predecessor result at the original first operand"] (:successor_result addition)))
        (is (= ["HAdd.hAdd" "instHAdd" "Add.add" "instAddNat" "Nat.add"] (:original_dispatch addition)))
        (is (= ["Nat.lt_succ_self" "Nat.lt_add_one" "Nat.le_refl" "Nat.le.refl"] (:proof_chain bound)))
        (is (= ["Nat.div" "Nat.lt_succ_self"] (:dependency_path bound)))
        (is (= ["Nat.modCore" "Nat.lt_succ_self"] (get-in remainder [:bound :dependency_path])))
        (is (= ["Nat.sub_lt" "absurd"] (:dependency_path contradiction)))
        (is (= "False.rec" (:recursor contradiction)))
        (doseq [[label [region offset replacement] expected] (division-arithmetic-mutations env)]
          (with-changed-region! root search label region offset replacement
            (fn [mutated]
              (let [env (imports/environment mutated [owner] true)]
                (doseq [root ["Nat.div" "Nat.modCore"]]
                  (let [invalid (findings env [root "Nat.add"])
                        failures (into {} (keep (fn [[key finding]]
                                                   (when (= "construction_obligation" (:kind finding))
                                                     [key (:unmatched_declarations finding)])))
                                       invalid)]
                    (is (= expected failures) [label root])))))))
        (imports/verify! context)))))

(defn- impossible-fuel-mutations [env]
  (let [reference (partial reference env)
        parts (.-parts ^purelib.artifacts.typed.Decoder (:decoder (reference "Nat.ctorIdx")))
        application #(b/ctor parts % 5 2 8)
        args #(nth (application %) 2)
        before (comp first args)
        lambda #(b/ctor parts % 6 3 9)
        peel #(nth (iterate (fn [term] (get-in (lambda term) [2 2])) %1) %2)
        body #(peel (nth (:fields (reference %1)) 1) %2)
        application-at #(nth (iterate before %1) %2)
        [_ successor-tag] (args (body "Nat.ctorIdx" 1))
        [_ zero-tag] (args (before (body "Nat.ctorIdx" 1)))
        [tag-region tag-offset _] (lambda successor-tag)
        [first-case mixed-case] (args (application-at (body "Nat.beq._f" 3) 3))
        [_ equal-zero-case] (args first-case)
        [beq-region beq-offset _] (lambda (peel mixed-case 1))
        transport-target (fn [name depth]
                           (let [transport (body name depth)
                                 [region offset _] (application (before transport))
                                 [_ source] (args (application-at transport 4))]
                             [region (- offset 8) source]))
        [before-diagonal-step diagonal-step] (args (before (body "_private.Init.Prelude.0.noConfusion_of_Nat.aux._f" 2)))
        [_ diagonal-zero] (args before-diagonal-step)
        [diagonal-region diagonal-offset _] (lambda (peel diagonal-step 1))
        [_ zero-branch] (args (application-at (body "Nat.div.go.match_1" 5) 2))
        [_ order-cases] (args (peel zero-branch 1))
        [_ reflexive-branch] (args (application-at order-cases 3))
        [_ proof] (args (peel reflexive-branch 1))
        [matcher-region matcher-offset [with-zero _]] (application (before proof))
        [_ zero-endpoint] (args with-zero)
        remainder-minor (body "Nat.modCore.go._f" 6)
        [remainder-region remainder-offset _] (application (application-at remainder-minor 3))
        [_ remainder-dividend] (args (application-at remainder-minor 5))
        [strict-region strict-offset _] (application (nth (:fields (reference "instLTNat")) 1))
        [_ weak-relation] (args (nth (:fields (reference "instLENat")) 1))]
    [["impossible-fuel-original-successor-tag" [tag-region (- tag-offset 8) zero-tag]
      {:branch ["Nat.ctorIdx"]}]
     ["impossible-fuel-mixed-tag-comparison" [beq-region (- beq-offset 8) (peel equal-zero-case 2)]
      {:tag ["Nat.beq._f"] :branch ["Nat.beq._f"]}]
     ["impossible-fuel-equality-congruence" (transport-target "congrArg" 6)
      {:congruence ["congrArg"] :tag ["congrArg"] :branch ["congrArg"]}]
     ["impossible-fuel-tag-right-endpoint" (transport-target "noConfusion_of_Nat" 5)
      {:tag ["noConfusion_of_Nat"] :branch ["noConfusion_of_Nat"]}]
     ["impossible-fuel-original-predecessor-proof" [diagonal-region (- diagonal-offset 8) (peel diagonal-zero 2)]
      {:tag ["_private.Init.Prelude.0.noConfusion_of_Nat.aux._f"]
       :branch ["_private.Init.Prelude.0.noConfusion_of_Nat.aux._f"]}]
     ["impossible-fuel-original-successor-endpoint" [matcher-region (- matcher-offset 8) zero-endpoint]
      {:branch ["Nat.div.go.match_1"]}]
     ["impossible-fuel-original-remainder-fuel" [remainder-region (- remainder-offset 8) remainder-dividend]
      {:branch ["Nat.modCore.go._f"]}]
     ["impossible-fuel-original-strict-order" [strict-region (- strict-offset 8) weak-relation]
      {:branch ["instLTNat"]}]]))

(deftest ^{:kernel true :memory-gib 4 :heap-mib 1536} original-impossible-fuel-uses-the-shared-match-and-tag-proof
  (fixture/with-compiler!
    (fn [{:keys [root search]}]
      (let [owner "Init.Prelude"
            rules {"Nat.div.go.match_1" :branch "noConfusion_of_Nat" :tag "congrArg" :congruence}
            context (imports/context search)
            env (imports/environment context [owner] true)
            findings (fn [env root]
                       (into {} (keep (fn [finding]
                                        (when-let [key (rules (:name finding))] [key finding])))
                             (constructions/findings env [{:module owner :name (:key (reference env root))}]
                                                     [(measure/reader env)])))
            div-root "Nat.div"
            remainder-root "Nat.modCore"
            {:keys [branch tag congruence] :as valid} (findings env div-root)
            remainder (findings env remainder-root)
            public-remainder (findings env "Nat.mod")]
        (is (= #{:branch :tag :congruence} (set (keys valid)) (set (keys remainder))))
        (is (every? #(= "conditional_construction" (:kind %)) (concat (vals valid) (vals remainder))))
        (is (every? #(false? (:combined_certification %)) (concat (vals valid) (vals remainder))))
        (is (= ["Nat.div" "Nat.div.go" "Nat.div.go._f" "Nat.div.go.match_1"] (:dependency_path branch)))
        (is (= ["Nat.modCore" "Nat.modCore.go" "Nat.modCore.go._f" "Nat.div.go.match_1"]
               (get-in remainder [:branch :dependency_path])))
        (is (= ["Nat.mod" "Nat.modCore" "Nat.modCore.go" "Nat.modCore.go._f" "Nat.div.go.match_1"]
               (get-in public-remainder [:branch :dependency_path])))
        (is (= ["Nat.div.go._f" "Nat.modCore.go._f"] (:original_callers branch)))
        (is (= ["Nat.le" "successor of the original dividend" 0] (:zero_fuel_bound branch)))
        (is (= {"Nat.zero" 0 "Nat.succ" 1} (:constructor_indices branch)))
        (is (= ["noConfusion_of_Nat" "Nat.ctorIdx" "Nat.beq" 0 1 "False"] (:contradiction branch)))
        (is (= ["Nat.div.go.match_1" "noConfusion_of_Nat"] (take-last 2 (:dependency_path tag))))
        (is (= ["Eq.rec" "Nat.rec" "Bool.rec"] (:recursors tag)))
        (is (= ["True.intro at zero" "original predecessor proof at successor"] (:diagonal_proof tag)))
        (is (= ["noConfusion_of_Nat" "congrArg"] (take-last 2 (:dependency_path congruence))))
        (doseq [[label [region offset replacement] expected] (impossible-fuel-mutations env)]
          (with-changed-region! root search label region offset replacement
            (fn [mutated]
              (let [env (imports/environment mutated [owner] true)]
                (doseq [root [div-root remainder-root]]
                  (let [invalid (findings env root)
                        failures (into {} (keep (fn [[key finding]]
                                                   (when (= "construction_obligation" (:kind finding))
                                                     [key (:unmatched_declarations finding)])))
                                       invalid)]
                    (is (= expected failures) [label root])))))))
        (imports/verify! context)))))

(defn- constructor-disjointness-mutations [env]
  (let [reference (partial reference env)
        parts (.-parts ^purelib.artifacts.typed.Decoder (:decoder (reference "Nat.noConfusion")))
        application #(b/ctor parts % 5 2 8)
        args #(nth (application %) 2)
        before (comp first args)
        peel #(nth (iterate (fn [term] (get-in (b/ctor parts term 6 3 9) [2 2])) %1) %2)
        body #(peel (nth (:fields (reference %1)) 1) %2)
        transport-target (fn [name depth]
                           (let [transport (body name depth)
                                 [region offset _] (application (before transport))
                                 [_ source] (args (nth (iterate before transport) 4))]
                             [region (- offset 8) source]))
        [_ first-zero-case] (args (before (body "Nat.noConfusionType" 3)))
        [_ first-major] (args (nth (iterate before (body "Nat.noConfusionType" 3)) 2))
        [pair-region pair-offset _] (application (nth (iterate before first-zero-case) 2))
        [_ _ _ helper-call] (nth (b/ctor parts (body "eq_of_heq" 4) 8 4 9) 2)
        [heq-region heq-offset [with-left _]] (application (nth (iterate before helper-call) 2))
        [_ left] (args with-left)
        rule (fn [name]
               (let [[_ _ [first-rule _]] (b/ctor parts (nth (:fields (reference name)) 6) 1 2 0)]
                 (b/ctor parts first-rule 0 3 0)))
        [eq-rule-region eq-rule-offset [eq-refl _ _]] (rule "Eq.rec")
        [heq-rule-region heq-rule-offset [heq-refl _ _]] (rule "HEq.rec")]
    [["disjointness-second-index" [pair-region (- pair-offset 8) first-major]
      {"Nat.noConfusion" ["Nat.noConfusionType"]}]
     ["disjointness-equality-target" (transport-target "Nat.noConfusion" 4)
      {"Nat.noConfusion" ["Nat.noConfusion"]}]
     ["equality-ndrec-original-target" (transport-target "Eq.ndrec" 6)
      {"Eq.ndrec" ["Eq.ndrec"] "Nat.noConfusion" ["Eq.ndrec"]}]
     ["equality-symm-original-target" (transport-target "Eq.symm" 4)
      {"Eq.symm" ["Eq.symm"]}]
     ["equality-conversion-original-right" [heq-region (- heq-offset 8) left]
      {"eq_of_heq" ["eq_of_heq"]}]
     ["equality-sole-constructor-rule" [eq-rule-region (- eq-rule-offset 24) heq-refl]
      {"Eq" nil "Eq.ndrec" ["Eq"] "Eq.symm" ["Eq"] "congrArg" ["Eq"] "eq_of_heq" ["Eq"]
       "Nat.noConfusion" ["Eq"]}]
     ["heterogeneous-sole-constructor-rule" [heq-rule-region (- heq-rule-offset 24) eq-refl]
      {"HEq" nil "eq_of_heq" ["HEq"]}]]))

(deftest ^{:kernel true :memory-gib 4 :heap-mib 1536} original-natural-disjointness-retains-constructor-pairs-and-equality-providers
  (fixture/with-compiler!
    (fn [{:keys [root search]}]
      (let [owner "Init.Prelude"
            context (imports/context search)
            env (imports/environment context [owner] true)
            names #{"Eq" "HEq" "Eq.ndrec" "Eq.symm" "congrArg" "eq_of_heq" "Nat.noConfusion"}
            rules #{"structural-indexed-equality-proof-v1" "original-equality-transport-logical-v1"
                    "natural-constructor-disjointness-logical-v1"}
            observed (fn [env]
                       (into {} (comp (filter #(rules (:rule %))) (map (juxt :name identity)))
                             (constructions/findings env [{:module owner :name (:key (reference env "Nat.div"))}]
                                                     [(structural/reader env) (measure/reader env)])))
            valid (observed env)
            eq-proof (get valid "Eq")
            heq-proof (get valid "HEq")
            disjoint (get valid "Nat.noConfusion")]
        (is (= names (set (keys valid))))
        (is (every? #(= "conditional_construction" (:kind %)) (vals valid)))
        (is (every? #(false? (:combined_certification %)) (vals valid)))
        (is (= ["Eq.rec" 1 "Sort" true] ((juxt :recursor :index_count :elimination :kernel_k_reduction) eq-proof)))
        (is (= ["HEq.rec" 2 "Sort" true] ((juxt :recursor :index_count :elimination :kernel_k_reduction) heq-proof)))
        (is (= ["Eq.rec" "HEq.rec"] (:recursors (get valid "eq_of_heq"))))
        (is (every? (set (:checked_declarations (get valid "eq_of_heq"))) ["cast" "rfl"]))
        (is (= ["Nat.not_succ_le_zero" "Nat.noConfusion"] (take-last 2 (:dependency_path disjoint))))
        (is (= [["Nat.zero" "Nat.zero"] ["Nat.zero" "Nat.succ"] ["Nat.succ" "Nat.zero"] ["Nat.succ" "Nat.succ"]]
               (mapv (juxt :left :right) (:constructor_pairs disjoint))))
        (is (= ["Nat.rec" "Eq.ndrec"] ((juxt :recursor :transport) disjoint)))
        (doseq [[label [region offset replacement] failures] (constructor-disjointness-mutations env)]
          (with-changed-region! root search label region offset replacement
            (fn [mutated]
              (let [invalid (observed (imports/environment mutated [owner] true))
                    obligations (into {} (keep (fn [[name finding]]
                                                 (when (= "construction_obligation" (:kind finding))
                                                   [name (:unmatched_declarations finding)])))
                                      invalid)]
                (is (= failures obligations) label)
                (is (= names (set (keys invalid))) label)))))
        (imports/verify! context)))))

(defn- successor-order-mutations [lift lift-matcher irreflexivity minor zero-proof]
  (let [parts (.-parts ^purelib.artifacts.typed.Decoder (:decoder lift))
        application #(b/ctor parts % 5 2 8)
        args #(nth (application %) 2)
        before (comp first args)
        peel #(nth (iterate (fn [term] (get-in (b/ctor parts term 6 3 9) [2 2])) %1) %2)
        body #(peel (nth (:fields %1) 1) %2)
        let-fields #(nth (b/ctor parts % 8 4 9) 2)
        lift-call (nth (let-fields (body lift 3)) 3)
        [lift-region lift-offset _] (application (nth (iterate before lift-call) 4))
        [_ original-upper] (args (nth (iterate before lift-call) 2))
        [_ lift-minor] (args lift-call)
        [_ lift-step] (args (peel lift-minor 3))
        [step-region step-offset [_ plus-one]] (application (before (peel lift-step 4)))
        [_ predecessor] (args (before plus-one))
        [_ lift-refl] (args (nth (iterate before (body lift-matcher 8)) 4))
        transport (peel lift-refl 1)
        [transport-region transport-offset _] (application (nth (iterate before transport) 3))
        [_ transport-source] (args (nth (iterate before transport) 6))
        [irr-region irr-offset _] (application (before (body irreflexivity 1)))
        [with-step _] (args (body minor 2))
        [_ irr-step] (args with-step)
        [_ projection] (args (peel irr-step 3))
        [proj-region proj-offset [_ old-field _]] (b/ctor parts projection 11 3 8)
        [_ _ zero-local] (let-fields (body zero-proof 1))
        [_ zero-step] (args (before (peel zero-local 3)))
        no-confusion (peel zero-step 3)
        [zero-region zero-offset _] (application (nth (iterate before no-confusion) 2))
        [_ actual-zero] (args (before no-confusion))]
    (assert (= 0 (t/integer-value (:decoder lift) old-field false)))
    [["lift-original-lower-index" lift-region (- lift-offset 8) original-upper :lift ["Nat.succ_le_succ"]]
     ["lift-successor-index" step-region (- step-offset 8) predecessor :lift ["Nat.succ_le_succ"]]
     ["lift-original-transport-index" transport-region (- transport-offset 8) transport-source :lift
      ["_private.Init.Prelude.0.Nat.succ_le_succ.match_1_7"]]
     ["irreflexivity-original-natural" irr-region (- irr-offset 8) actual-zero :irreflexivity ["Nat.not_succ_le_self"]]
     ["irreflexivity-predecessor-result" proj-region (- proj-offset 16) (+ old-field 2) :irreflexivity
      ["Nat.not_succ_le_self._f"]]
     ["irreflexivity-zero-contradiction" zero-region (- zero-offset 8) actual-zero :irreflexivity ["Nat.not_succ_le_zero"]]]))

(deftest ^{:kernel true :memory-gib 4 :heap-mib 1536} original-successor-order-proofs-retain-indices-and-contradiction
  (fixture/with-compiler!
    (fn [{:keys [root search]}]
      (let [owner "Init.Prelude"
            rules {"natural-order-successor-lift-logical-v1" :lift
                   "natural-order-no-successor-below-self-logical-v1" :irreflexivity}
            context (imports/context search)
            env (imports/environment context [owner] true)
            matcher "_private.Init.Prelude.0.Nat.succ_le_succ.match_1_7"
            findings (fn [env]
                       (into {} (keep (fn [finding]
                                        (when-let [key (rules (:rule finding))] [key finding])))
                             (constructions/findings env [{:module owner :name (:key (reference env "Nat.div"))}]
                                                     [(measure/reader env)])))
            {:keys [lift irreflexivity]} (findings env)]
        (is (every? #(= "conditional_construction" (:kind %)) [lift irreflexivity]))
        (is (every? #(= owner (:owner %)) [lift irreflexivity]))
        (is (= ["Nat.div" "Nat.decLt" "Nat.decLe" "Nat.decLe._proof_1" "Nat.le_of_ble_eq_true"
                "Nat.le_of_ble_eq_true._f" "Nat.succ_le_succ"] (:dependency_path lift)))
        (is (= ["Nat.le.rec" "Nat.le.below.rec"] ((juxt :recursor :below_recursor) lift)))
        (is (= ["Nat.le.step" "successor of the original fixed lower index" "predecessor upper index plus one"
                "original predecessor result"] (:step_case lift)))
        (is (some #{matcher} (:checked_declarations lift)))
        (is (= ["Nat.div" "Nat.div.go" "Nat.div.go._f" "Nat.div_rec_fuel_lemma" "Nat.div_rec_lemma"
                "Nat.sub_lt" "Nat.lt_irrefl" "Nat.not_succ_le_self"] (:dependency_path irreflexivity)))
        (is (= "Nat.rec" (:recursor irreflexivity)))
        (is (= ["Nat.not_succ_le_zero" "Nat.le.casesOn" "Nat.noConfusion at successor versus zero"]
               (:zero_case irreflexivity)))
        (is (= ["Nat.le_of_succ_le_succ" "original successor bound" "apply the packed predecessor contradiction"]
               (:successor_case irreflexivity)))
        (is (every? #(false? (:combined_certification %)) [lift irreflexivity]))
        (doseq [[label region offset replacement rule declarations]
                (successor-order-mutations (reference env "Nat.succ_le_succ") (reference env matcher)
                                           (reference env "Nat.not_succ_le_self")
                                           (reference env "Nat.not_succ_le_self._f")
                                           (reference env "Nat.not_succ_le_zero"))]
          (with-changed-region! root search label region offset replacement
            (fn [mutated]
              (let [failure (rule (findings (imports/environment mutated [owner] true)))]
                (is (= "construction_obligation" (:kind failure)) label)
                (is (= declarations (:unmatched_declarations failure)) label)))))
        (imports/verify! context)))))

(defn- successor-cancellation-mutations [cancellation worker cases matcher matcher-name]
  (let [parts (.-parts ^purelib.artifacts.typed.Decoder (:decoder cancellation))
        application #(b/ctor parts % 5 2 8)
        args #(nth (application %) 2)
        before (comp first args)
        peel #(nth (iterate (fn [term] (get-in (b/ctor parts term 6 3 9) [2 2])) %1) %2)
        body #(peel (nth (:fields %1) 1) %2)
        [entry-region entry-offset [with-lower _]] (application (body cancellation 2))
        [_ lower-successor] (args with-lower)
        [_ worker-step] (args (body worker 3))
        transitive (peel worker-step 3)
        [worker-region worker-offset [with-middle _]] (application (nth (iterate before transitive) 2))
        [_ lower-predecessor] (args (before with-middle))
        proof-rec (body cases 6)
        [cases-region cases-offset _] (application (before proof-rec))
        [_ original-lower] (args (nth (iterate before proof-rec) 5))
        [_ matcher-step] (args (nth (iterate before (body matcher 7)) 2))
        index-transport (peel matcher-step 3)
        [transport-region transport-offset [with-cast _]] (application (nth (iterate before index-transport) 2))
        [_ source-index] (args (nth (iterate before index-transport) 5))
        [_ cast] (args with-cast)
        proof-transport (peel cast 2)
        [_ constructed-proof] (args (nth (iterate before proof-transport) 4))
        [_ child-upper] (args (before constructed-proof))
        [_ lower-cases] (args (nth (iterate before proof-transport) 2))
        [step-region step-offset _] (application (nth (iterate before lower-cases) 3))]
    [["cancellation-original-succ-upper" entry-region (- entry-offset 8) lower-successor "Nat.le_of_succ_le_succ"]
     ["cancellation-transitive-upper" worker-region (- worker-offset 8) lower-predecessor "Nat.pred_le_pred"]
     ["cancellation-proof-rec-index" cases-region (- cases-offset 8) original-lower "Nat.le.casesOn"]
     ["cancellation-upper-transport" transport-region (- transport-offset 8) source-index matcher-name]
     ["cancellation-original-lower-case" step-region (- step-offset 8) child-upper matcher-name]]))

(deftest ^{:kernel true :memory-gib 4 :heap-mib 1536} original-successor-cancellation-retains-both-proof-indices
  (fixture/with-compiler!
    (fn [{:keys [root search]}]
      (let [owner "Init.Prelude"
            rule "natural-order-successor-cancellation-logical-v1"
            context (imports/context search)
            env (imports/environment context [owner] true)
            alias "Nat.le_of_succ_le_succ"
            matcher "_private.Init.Prelude.0.Nat.pred_le_pred.match_1_1"
            finding (fn [env]
                      (->> (constructions/findings env [{:module owner :name (:key (reference env "Nat.div"))}]
                                                   [(measure/reader env)])
                           (filter #(= rule (:rule %)))
                           first))
            observed (finding env)]
        (is (= "conditional_construction" (:kind observed)))
        (is (= owner (:owner observed)))
        (is (= ["Nat.div" "Nat.div.go" "Nat.div.go._f" "Nat.div_rec_fuel_lemma" "Nat.le_of_lt_succ" alias]
               (:dependency_path observed)))
        (is (= "Nat.pred_le_pred" (:worker observed)))
        (is (= ["Nat.le.rec" "Nat.rec"] ((juxt :recursor :step_recursor) observed)))
        (is (= ["Nat.le.refl" "predecessor of the shared index"] (:reflexive_branch observed)))
        (is (= "return the original Nat.le.step child proof" (:zero_lower_branch observed)))
        (is (= ["Nat.le_trans" "original predecessor successor bound" "original child proof"]
               (:successor_lower_branch observed)))
        (is (= ["upper natural index" "order proof at that index"] (:transport_order observed)))
        (is (every? (set (:checked_declarations observed))
                    ["Nat.le.casesOn" "Nat.casesOn" "Nat.le_succ" "Nat.pow.match_1" matcher]))
        (is (false? (:combined_certification observed)))
        (doseq [[label region offset replacement failed]
                (successor-cancellation-mutations (reference env alias) (reference env "Nat.pred_le_pred")
                                                  (reference env "Nat.le.casesOn") (reference env matcher) matcher)]
          (with-changed-region! root search label region offset replacement
            (fn [mutated]
              (let [failure (finding (imports/environment mutated [owner] true))]
                (is (= "construction_obligation" (:kind failure)) label)
                (is (= [failed] (:unmatched_declarations failure)) label)))))
        (imports/verify! context)))))

(defn- transitivity-mutations [trans brec below matcher recursor]
  (let [parts (.-parts ^purelib.artifacts.typed.Decoder (:decoder trans))
        application #(b/ctor parts % 5 2 8)
        args #(nth (application %) 2)
        before (comp first args)
        peel #(nth (iterate (fn [term] (get-in (b/ctor parts term 6 3 9) [2 2])) %1) %2)
        body #(peel (nth (:fields %1) 1) %2)
        trans-applied (get-in (b/ctor parts (body trans 5) 8 4 9) [2 3])
        [trans-region trans-offset [to-second _]] (application trans-applied)
        [_ second-proof] (args (before to-second))
        [_ proof-rec] (args (body brec 5))
        with-index (before proof-rec)
        [index-region index-offset _] (application with-index)
        [_ lower] (args (nth (iterate before proof-rec) 5))
        [_ below-step] (args (nth (iterate before (body below 8)) 3))
        [below-region below-offset [with-pack _]] (application (peel below-step 5))
        [_ pack] (args with-pack)
        [_ on-refl] (args (nth (iterate before (body matcher 10)) 4))
        index-transport (peel on-refl 1)
        [transport-region transport-offset _] (application (nth (iterate before index-transport) 3))
        [_ source-index] (args (nth (iterate before index-transport) 6))
        [rules-region rules-offset [_ tail]] (b/ctor parts (nth (:fields recursor) 6) 1 2 0)
        [_ _ [step-rule _]] (b/ctor parts tail 1 2 0)]
    [["transitivity-original-first-proof" trans-region (- trans-offset 8) second-proof "Nat.le_trans"]
     ["transitivity-rec-upper-index" index-region (- index-offset 8) lower "Nat.le.brecOn"]
     ["transitivity-case-stored-result" below-region (- below-offset 8) pack "Nat.le.below.casesOn"]
     ["transitivity-original-transport-index" transport-region (- transport-offset 8) source-index
      "_private.Init.Prelude.0.Nat.le_trans.match_1_10"]
     ["transitivity-below-recursor-equations" rules-region (- rules-offset 16) step-rule "Nat.le.below"]]))

(deftest ^{:kernel true :memory-gib 4 :heap-mib 1536} original-natural-transitivity-retains-both-indexed-recursors-and-transports
  (fixture/with-compiler!
    (fn [{:keys [root search]}]
      (let [owner "Init.Prelude"
            rule "natural-order-transitivity-logical-v1"
            context (imports/context search)
            env (imports/environment context [owner] true)
            matcher "_private.Init.Prelude.0.Nat.le_trans.match_1_10"
            finding (fn [env]
                      (->> (constructions/findings env [{:module owner :name (:key (reference env "Nat.div"))}]
                                                   [(measure/reader env)])
                           (filter #(= rule (:rule %)))
                           first))
            observed (finding env)]
        (is (= "conditional_construction" (:kind observed)))
        (is (= owner (:owner observed)))
        (is (= ["Nat.div" "Nat.div.go" "Nat.div.go._f" "Nat.div_rec_fuel_lemma" "Nat.lt_of_lt_of_le" "Nat.le_trans"]
               (:dependency_path observed)))
        (is (= ["Nat.le.rec" "Nat.le.below.rec"] ((juxt :recursor :below_recursor) observed)))
        (is (= "original second order proof" (:major observed)))
        (is (= "return the unchanged first proof" (:reflexive_branch observed)))
        (is (= ["Nat.le.step" "predecessor result at the unchanged first proof"] (:successor_branch observed)))
        (is (= ["upper natural index" "second order proof at that index" "packed result at that proof"]
               (:transport_order observed)))
        (is (every? (set (:checked_declarations observed))
                    ["Nat.le.brecOn" "Nat.le.below.casesOn" "Nat.le.below.step" matcher]))
        (is (false? (:combined_certification observed)))
        (doseq [[label region offset replacement failed]
                (transitivity-mutations (reference env "Nat.le_trans") (reference env "Nat.le.brecOn")
                                        (reference env "Nat.le.below.casesOn") (reference env matcher)
                                        (reference env "Nat.le.below.rec"))]
          (with-changed-region! root search label region offset replacement
            (fn [mutated]
              (let [failure (finding (imports/environment mutated [owner] true))]
                (is (= "construction_obligation" (:kind failure)) label)
                (is (= [failed] (:unmatched_declarations failure)) label)))))
        (imports/verify! context)))))

(defn- predecessor-bound-mutations [proof order strict recursor]
  (let [parts (.-parts ^purelib.artifacts.typed.Decoder (:decoder proof))
        application #(b/ctor parts % 5 2 8)
        args #(nth (application %) 2)
        body #(nth (:fields %) 1)
        lambda-body #(get-in (b/ctor parts % 6 3 9) [2 2])
        [_ on-successor] (args (lambda-body (body proof)))
        [_ pred-call] (args (lambda-body on-successor))
        [pred-region pred-offset [_ constructor]] (application pred-call)
        [_ predecessor] (args constructor)
        [order-region order-offset _] (application (body order))
        [_ strict-relation] (args (body strict))
        [rule-region rule-offset [_ remaining]] (b/ctor parts (nth (:fields recursor) 6) 1 2 0)
        [_ _ [step-rule _]] (b/ctor parts remaining 1 2 0)]
    [["predecessor-bound-original-successor" pred-region (- pred-offset 8) predecessor "Nat.pred_le"]
     ["predecessor-bound-order-dictionary" order-region (- order-offset 8) strict-relation "instLENat"]
     ["predecessor-bound-order-recursor" rule-region (- rule-offset 16) step-rule "Nat.le"]]))

(deftest ^{:kernel true :memory-gib 4 :heap-mib 1536} original-predecessor-bound-retains-constructor-cases-and-order-dictionary
  (fixture/with-compiler!
    (fn [{:keys [root search]}]
      (let [owner "Init.Prelude"
            rule "natural-predecessor-bound-logical-v1"
            context (imports/context search)
            env (imports/environment context [owner] true)
            finding (fn [env]
                      (->> (constructions/findings env [{:module owner :name (:key (reference env "Nat.div"))}]
                                                   [(measure/reader env)])
                           (filter #(= rule (:rule %)))
                           first))
            observed (finding env)]
        (is (= "conditional_construction" (:kind observed)))
        (is (= owner (:owner observed)))
        (is (= ["Nat.div" "Nat.div.go" "Nat.div.go._f" "Nat.div_rec_fuel_lemma" "Nat.div_rec_lemma"
                "Nat.sub_lt" "Nat.sub_le" "Nat.pred_le"]
               (:dependency_path observed)))
        (is (= "Nat.rec" (:recursor observed)))
        (is (= ["LE.le" "instLENat" "Nat.le"] (:order_dispatch observed)))
        (is (= ["Nat.le.refl" "Nat.pred Nat.zero"] (:zero_case observed)))
        (is (= ["Nat.le_succ" "Nat.pred of the original successor"] (:successor_case observed)))
        (is (every? (set (:checked_declarations observed))
                    ["Nat.le.step" "Nat.le.rec" "Nat.pow.match_1" "_private.Init.Prelude.0.Nat.pred_le.match_1_1"]))
        (is (false? (:combined_certification observed)))
        (doseq [[label region offset replacement failed]
                (predecessor-bound-mutations (reference env "Nat.pred_le") (reference env "instLENat")
                                             (reference env "instLTNat") (reference env "Nat.le.rec"))]
          (with-changed-region! root search label region offset replacement
            (fn [mutated]
              (let [failure (finding (imports/environment mutated [owner] true))]
                (is (= "construction_obligation" (:kind failure)) label)
                (is (= [failed] (:unmatched_declarations failure)) label)))))
        (imports/verify! context)))))

(defn- division-decrease-mutations [div-rec subtraction-lt subtraction-le conjunction]
  (let [parts (.-parts ^purelib.artifacts.typed.Decoder (:decoder div-rec))
        app #(b/ctor parts % 5 2 8)
        args #(nth (app %) 2)
        peel #(reduce (fn [term _] (get-in (b/ctor parts term 6 3 9) [2 2])) %1 (range %2))
        body #(peel (nth (:fields %1) 1) %2)
        [_ div-case] (args (body div-rec 3))
        [without-positive _] (args (peel div-case 2))
        [with-operands _] (args without-positive)
        [with-dividend divisor] (args with-operands)
        [div-region div-offset _] (app with-dividend)
        [_ successor] (args (body subtraction-lt 4))
        [with-target _] (args (peel successor 4))
        [transport-region transport-offset [with-witness _]] (app with-target)
        [with-motive _] (args with-witness)
        [with-source _] (args with-motive)
        [_ source] (args with-source)
        [rec-region rec-offset [with-step _]] (app (body subtraction-le 2))
        [with-base _] (args with-step)
        [_ base] (args with-base)
        [_ original-subtraction] (args base)
        [before-subtrahend _] (args original-subtraction)
        [_ minuend] (args before-subtrahend)
        [conj-region conj-offset [with-first _]] (app (body conjunction 5))
        [_ first-field] (args with-first)]
    [["division-decrease-original-dividend" div-region (- div-offset 8) divisor "Nat.div_rec_lemma"]
     ["division-decrease-transport-target" transport-region (- transport-offset 8) source "Nat.sub_lt"]
     ["division-decrease-subtrahend-recursion" rec-region (- rec-offset 8) minuend "Nat.sub_le"]
     ["division-decrease-conjunction-fields" conj-region (- conj-offset 8) first-field "And.casesOn"]]))

(deftest ^{:kernel true :memory-gib 4 :heap-mib 1536} original-division-decrease-retains-both-premises-and-subtraction-induction
  (fixture/with-compiler!
    (fn [{:keys [root search]}]
      (let [owner "Init.Prelude"
            context (imports/context search)
            env (imports/environment context [owner] true)
            rule "natural-division-subtraction-decrease-logical-v1"
            finding (fn [env]
                      (->> (constructions/findings env [{:module owner :name (:key (reference env "Nat.div"))}]
                                                   [(measure/reader env)])
                           (filter #(= rule (:rule %)))
                           first))
            admitted (finding env)]
        (is (= "conditional_construction" (:kind admitted)))
        (is (= owner (:owner admitted)))
        (is (= ["Nat.div" "Nat.div.go" "Nat.div.go._f" "Nat.div_rec_fuel_lemma" "Nat.div_rec_lemma"]
               (:dependency_path admitted)))
        (is (= ["And.casesOn" 0 1] (:premise_elimination admitted)))
        (is (= ["Nat.sub_lt" "dividend minus divisor" "dividend"] (:strict_bound admitted)))
        (is (= ["Nat.sub_le" "Nat.lt_succ_of_le" "Eq.rec" "Nat.succ_sub_succ_eq_sub"] (:positive_case admitted)))
        (is (= ["Nat.lt_of_lt_of_le" "Nat.le_of_lt_succ"] (:order_bridges admitted)))
        (is (= "Nat.rec" (:subtraction_support_recursor admitted)))
        (is (every? (set (:checked_declarations admitted))
                    ["Nat.casesOn" "Nat.lt_irrefl" "_private.Init.Prelude.0.Nat.div_rec_lemma.match_1_1"
                     "_private.Init.Prelude.0.Nat.sub_lt.match_1_1"]))
        (is (false? (:combined_certification admitted)))
        (doseq [[label region offset replacement failed]
                (division-decrease-mutations (reference env "Nat.div_rec_lemma") (reference env "Nat.sub_lt")
                                             (reference env "Nat.sub_le") (reference env "And.casesOn"))]
          (with-changed-region! root search label region offset replacement
            (fn [mutated]
              (let [failure (finding (imports/environment mutated [owner] true))]
                (is (= "construction_obligation" (:kind failure)) label)
                (is (= [failed] (:unmatched_declarations failure)) label)))))
        (imports/verify! context)))))

(defn- division-mutations [entry minor]
  (let [parts (.-parts ^purelib.artifacts.typed.Decoder (:decoder entry))
        app #(b/ctor parts % 5 2 8)
        args #(nth (app %) 2)
        peel #(reduce (fn [term _] (get-in (b/ctor parts term 6 3 9) [2 2])) %1 (range %2))
        [before-zero _] (args (peel (nth (:fields entry) 1) 2))
        [_ positive] (args before-zero)
        [before-initial-proof _] (args (peel positive 1))
        [before-dividend dividend] (args before-initial-proof)
        [initial-region initial-offset _] (app before-dividend)
        [before-below _] (args (peel (nth (:fields minor) 1) 6))
        [_ step] (args before-below)
        [before-small _] (args (peel step 3))
        [_ large] (args before-small)
        [before-increment _] (args (peel large 1))
        [_ recursive-result] (args before-increment)
        [request _] (args recursive-result)
        [request-region request-offset [_ subtraction]] (app request)
        [before-divisor _] (args subtraction)
        [_ original-dividend] (args before-divisor)]
    [["division-original-fuel" initial-region (- initial-offset 8) dividend "Nat.div"]
     ["division-original-subtraction" request-region (- request-offset 8) original-dividend "Nat.div.go._f"]]))

(deftest ^{:kernel true :memory-gib 4 :heap-mib 1536} original-division-retains-the-fuel-predecessor-and-original-subtraction
  (fixture/with-compiler!
    (fn [{:keys [root search]}]
      (let [module "Init.Data.Nat.Log2"
            context (imports/context search)
            env (imports/environment context [module] true)
            rule "natural-fuel-division-logical-v1"
            findings (fn [env]
                       (->> (constructions/findings env [{:module module :name (:key (reference env "Nat.log2"))}]
                                                    [(measure/reader env)])
                            (filter #(= rule (:rule %)))
                            first))
            admitted (findings env)]
        (is (= "conditional_construction" (:kind admitted)))
        (is (= ["Nat.log2" "Nat.div"] (:dependency_path admitted)))
        (is (= "Init.Prelude" (:owner admitted)))
        (is (= "Nat.rec" (:recursor admitted)))
        (is (= "successor of the original dividend" (:initial_fuel admitted)))
        (is (= ["predecessor fuel" "current dividend minus unchanged divisor" "unchanged divisor"]
               (:recursive_request admitted)))
        (is (= "Nat.div_rec_fuel_lemma" (:decrease_proof admitted)))
        (is (false? (:combined_certification admitted)))
        (doseq [[label region offset replacement failed]
                (division-mutations (reference env "Nat.div") (reference env "Nat.div.go._f"))]
          (with-changed-region! root search label region offset replacement
            (fn [mutated]
              (let [failure (findings (imports/environment mutated [module] true))]
                (is (= "construction_obligation" (:kind failure)) label)
                (is (= [failed] (:unmatched_declarations failure)) label)))))
        (imports/verify! context)))))

(defn- zero-from-order-mutations [entry antisymmetry matcher]
  (let [parts #(.-parts ^purelib.artifacts.typed.Decoder (:decoder %))
        app #(b/ctor (parts %1) %2 5 2 8)
        args #(nth (app %1 %2) 2)
        before #(first (args %1 %2))
        peel #(reduce (fn [term _] (get-in (b/ctor (parts %1) term 6 3 9) [2 2])) %2 (range %3))
        body #(peel %1 (nth (:fields %1) 1) %2)
        [before-zero-proof _] (args entry (body entry 2))
        [with-zero _] (args entry before-zero-proof)
        [zero-region zero-offset [with-value _]] (app entry with-zero)
        [_ original-value] (args entry with-value)
        [_ case-step] (args antisymmetry (body antisymmetry 4))
        [_ contradiction] (args antisymmetry (before antisymmetry (peel antisymmetry case-step 3)))
        with-target (nth (iterate (partial before antisymmetry) contradiction) 2)
        [strict-region strict-offset [with-middle _]] (app antisymmetry with-target)
        [_ original-middle] (args antisymmetry with-middle)
        [_ matcher-step] (args matcher (nth (iterate (partial before matcher) (body matcher 7)) 2))
        [transport-region transport-offset [with-forward _]] (app matcher (peel matcher matcher-step 3))
        [_ original-forward] (args matcher with-forward)]
    [["zero-from-order-original-zero" zero-region (- zero-offset 8) original-value "Nat.eq_zero_of_le_zero"]
     ["antisymmetry-self-contradiction" strict-region (- strict-offset 8) original-middle "Nat.le_antisymm"]
     ["antisymmetry-transported-reverse-order" transport-region (- transport-offset 8) original-forward
      "_private.Init.Prelude.0.Nat.le_antisymm.match_1_1"]]))

(deftest ^{:kernel true :memory-gib 4 :heap-mib 1536} natural-zero-bound-retains-antisymmetry-witnesses-and-transport
  (fixture/with-compiler!
    (fn [{:keys [root search]}]
      (let [owner "Init.Data.Nat.Basic"
            name "Nat.eq_zero_of_le_zero"
            matcher "_private.Init.Prelude.0.Nat.le_antisymm.match_1_1"
            context (imports/context search)
            env (imports/environment context [owner] true)
            rule "natural-zero-from-order-logical-v1"
            finding (fn [env]
                      (->> (constructions/findings env [{:module owner :name (:key (reference env name))}]
                                                   [(measure/reader env)])
                           (filter #(= rule (:rule %)))
                           first))
            admitted (finding env)]
        (is (= "conditional_construction" (:kind admitted)))
        (is (= owner (:owner admitted)))
        (is (= ["original natural" 0] (:endpoint_order admitted)))
        (is (= ["original upper bound by zero" "Nat.zero_le at the original natural"]
               (:opposing_witnesses admitted)))
        (is (= ["Nat.le.casesOn" "original forward proof"] (:eliminator admitted)))
        (is (= ["Nat.lt_of_le_of_lt" "original predecessor proof and reverse bound" "Nat.lt_irrefl" "absurd"]
               (:successor_case admitted)))
        (is (= ["upper natural index" "original forward proof with indexed reverse bound"]
               (:transport_order admitted)))
        (is (every? (set (:checked_declarations admitted))
                    [name "Nat.le_antisymm" matcher "Nat.zero_le" "Nat.le_trans" "Nat.succ_le_succ"
                     "Nat.not_succ_le_self" "Eq.ndrec" "HEq.rec" "eq_of_heq" "Eq.symm" "False.rec"]))
        (is (false? (:combined_certification admitted)))
        (doseq [[label region offset replacement failed]
                (zero-from-order-mutations (reference env name) (reference env "Nat.le_antisymm") (reference env matcher))]
          (with-changed-region! root search label region offset replacement
            (fn [mutated]
              (let [failure (finding (imports/environment mutated [owner] true))]
                (is (= "construction_obligation" (:kind failure)) label)
                (is (= [failed] (:unmatched_declarations failure)) label)))))
        (imports/verify! context)))))

(defn- conditional-equation-mutations [dependent-right ordinary-left matcher]
  (let [parts #(.-parts ^purelib.artifacts.typed.Decoder (:decoder %))
        app #(b/ctor (parts %1) %2 5 2 8)
        args #(nth (app %1 %2) 2)
        peel #(reduce (fn [term _] (get-in (b/ctor (parts %1) term 6 3 9) [2 2])) %2 (range %3))
        body #(peel %1 (nth (:fields %1) 1) %2)
        [before-false false-branch] (args dependent-right (body dependent-right 6))
        [_ true-branch] (args dependent-right before-false)
        [_ supplied-refutation] (args dependent-right (peel dependent-right true-branch 1))
        [_ original-result] (args dependent-right (peel dependent-right false-branch 1))
        [with-true _] (args dependent-right original-result)
        [_ original-decision] (args dependent-right (first (args dependent-right with-true)))
        [witness-region witness-offset _] (app dependent-right original-decision)
        [before-no _] (args ordinary-left (body ordinary-left 6))
        [_ yes-branch] (args ordinary-left before-no)
        [_ selected-ite] (args ordinary-left (peel ordinary-left yes-branch 1))
        [with-yes other-result] (args ordinary-left selected-ite)
        [result-region result-offset _] (app ordinary-left with-yes)
        [_ choose] (args matcher (body matcher 5))
        [with-branches _] (args matcher (peel matcher choose 2))
        [before-true on-true] (args matcher with-branches)
        [dispatch-region dispatch-offset _] (app matcher before-true)]
    ;; The reflected constructor application is shared by all four proofs.
    [["dependent-branch-original-reflection" witness-region (- witness-offset 8) supplied-refutation
      ["dite_eq_left" "dite_eq_right" "ite_eq_left" "ite_eq_right"]]
     ["ordinary-branch-original-result" result-region (- result-offset 8) other-result ["ite_eq_left" "ite_eq_right"]]
     ["conditional-original-false-arm" dispatch-region (- dispatch-offset 8) on-true ["decidable_of_decidable_of_iff.match_1"]]]))

(deftest ^{:kernel true :memory-gib 4 :heap-mib 1536} original-conditional-equations-retain-the-selected-branch-and-witness
  (fixture/with-compiler!
    (fn [{:keys [root search]}]
      (let [owner "Init.Core"
            context (imports/context search)
            equations {:dependent ["dite_eq_left" "dite_eq_right"] :ordinary ["ite_eq_left" "ite_eq_right"]}
            names (vec (mapcat val equations))
            env (imports/environment context [owner] true)
            rule "original-conditional-equations-logical-v1"
            findings (fn [env]
                       (->> (constructions/findings env (mapv #(hash-map :module owner :name (:key (reference env %))) names)
                                                    [(measure/reader env)])
                            (filterv #(= rule (:rule %)))))
            admitted (findings env)]
        (is (= (set names) (set (map :name admitted))))
        (is (every? #(= "conditional_construction" (:kind %)) admitted))
        (is (every? #(= owner (:owner %)) admitted))
        (is (every? #(= equations (:equations %)) admitted))
        (is (every? #(= ["original Decidable value" "original Bool tag" "retained reflected witness"] (:selection %)) admitted))
        (is (every? #(every? (set (:checked_declarations %))
                              ["dite" "ite" "Decidable.rec" "Bool.rec" "Eq.rec" "False.rec"
                               "decidable_of_decidable_of_iff.match_1"]) admitted))
        (is (every? #(false? (:combined_certification %)) admitted))
        (doseq [[label region offset replacement failed]
                (conditional-equation-mutations (reference env "dite_eq_right") (reference env "ite_eq_left")
                                                (reference env "decidable_of_decidable_of_iff.match_1"))]
          (with-changed-region! root search label region offset replacement
            (fn [mutated]
              (let [rejections (findings (imports/environment mutated [owner] true))]
                (is (= (count names) (count rejections)) label)
                (is (every? #(= "construction_obligation" (:kind %)) rejections) label)
                (is (every? #(= failed (:unmatched_declarations %)) rejections) label)))))
        (imports/verify! context)))))

(defn- addition-proof-mutations [association assoc-minor commute-minor]
  (let [parts (.-parts ^purelib.artifacts.typed.Decoder (:decoder association))
        app #(b/ctor parts % 5 2 8)
        args #(nth (app %) 2)
        before #(first (args %))
        peel #(reduce (fn [term _] (get-in (b/ctor parts term 6 3 9) [2 2])) %1 (range %2))
        body #(peel (nth (:fields %1) 1) %2)
        associativity (body association 3)
        [recursor-region recursor-offset _] (app (nth (iterate before associativity) 3))
        [_ first-operand] (args (before associativity))
        [_ assoc-step] (args (before (body assoc-minor 4)))
        [_ apply-predecessor] (args (peel assoc-step 4))
        [operand-region operand-offset [with-first-fixed _]] (app apply-predecessor)
        [_ first-fixed] (args with-first-fixed)
        [_ commute-step] (args (before (body commute-minor 3)))
        [_ _ [_ _ _ move]] (b/ctor parts (peel commute-step 3) 8 4 9)
        [_ wrap-transport] (args (before move))
        [_ transport] (args wrap-transport)
        [_ call-succ-add] (args transport)
        [with-predecessor retained-first] (args call-succ-add)
        [transport-region transport-offset _] (app with-predecessor)]
    [["addition-association-original-induction" recursor-region (- recursor-offset 8) first-operand "Nat.add_assoc"]
     ["addition-association-original-second-operand" operand-region (- operand-offset 8) first-fixed "Nat.add_assoc._f"]
     ["addition-commutativity-original-successor-operand" transport-region (- transport-offset 8) retained-first
      "Nat.add_comm._f"]]))

(deftest ^{:kernel true :memory-gib 4 :heap-mib 1536} original-addition-proofs-retain-their-fixed-operands-and-successor-transport
  (fixture/with-compiler!
    (fn [{:keys [root search]}]
      (let [owner "Init.Data.Nat.Basic"
            declarations ["Nat.add_assoc" "Nat.add_comm" "Nat.succ_add" "Nat.zero_add"]
            context (imports/context search)
            env (imports/environment context [owner] true)
            rule "original-natural-addition-proofs-logical-v1"
            findings (fn [env]
                       (->> (constructions/findings env (mapv #(hash-map :module owner :name (:key (reference env %))) declarations)
                                                    [(measure/reader env)])
                            (filterv #(= rule (:rule %)))))
            admitted (findings env)
            fixed {"Nat.add_assoc" ["original first operand" "original second operand"]
                   "Nat.add_comm" ["original first operand"] "Nat.succ_add" ["original first operand"] "Nat.zero_add" []}]
        (is (= (set declarations) (set (map :name admitted))))
        (is (every? #(= owner (:owner %)) admitted))
        (is (every? #(= "conditional_construction" (:kind %)) admitted))
        (is (every? #(= ["Nat.brecOn" "original final operand" "immediate predecessor proof only"] (:induction %)) admitted))
        (is (every? #(= fixed (:fixed_operands %)) admitted))
        (is (every? #(= ["original right-side successor addition" "Nat.succ_add" "Eq.mpr"] (:commutativity_transport %))
                    admitted))
        (is (every? #(every? (set (:checked_declarations %))
                              ["Eq.mpr" "Eq.rec" "Eq.symm" "Nat.add" "Nat.add_assoc._f" "Nat.add_comm._f"
                               "Nat.succ_add._f" "Nat.zero_add._f" "_private.Init.Data.Nat.Basic.0.Nat.add_assoc.match_1_1"])
                    admitted))
        (is (every? #(false? (:combined_certification %)) admitted))
        (doseq [[label region offset replacement failed]
                (addition-proof-mutations (reference env "Nat.add_assoc") (reference env "Nat.add_assoc._f")
                                          (reference env "Nat.add_comm._f"))]
          (with-changed-region! root search label region offset replacement
            (fn [mutated]
              (let [rejections (findings (imports/environment mutated [owner] true))]
                (is (= (count declarations) (count rejections)) label)
                (is (every? #(= "construction_obligation" (:kind %)) rejections) label)
                (is (every? #(= [failed] (:unmatched_declarations %)) rejections) label)))))
        (imports/verify! context)))))

(defn- bounded-subtraction-mutations [entry minor matcher]
  (let [parts (.-parts ^purelib.artifacts.typed.Decoder (:decoder minor))
        app #(b/ctor parts % 5 2 8)
        args #(nth (app %) 2)
        before #(first (args %))
        peel #(reduce (fn [term _] (get-in (b/ctor parts term 6 3 9) [2 2])) %1 (range %2))
        body #(peel (nth (:fields %1) 1) %2)
        entry-body (body entry 3)
        [index-region index-offset _] (app (nth (iterate before entry-body) 3))
        [_ upper] (args (before entry-body))
        [_ step] (args (before (body minor 4)))
        [_ reconstruct] (args (peel step 4))
        [_ lift] (args reconstruct)
        [_ recurse] (args lift)
        [_ cancel] (args recurse)
        [cancel-region cancel-offset [after-left _]] (app (before cancel))
        [_ lower-predecessor] (args after-left)
        [_ left-successor] (args (before (body matcher 7)))
        [_ both-successors] (args (before (peel left-successor 2)))
        [case-region case-offset [with-left _]] (app (before (peel both-successors 2)))
        [_ first-case-predecessor] (args with-left)]
    [["bounded-subtraction-original-left-recursion" index-region (- index-offset 8) upper (names/render (:key entry))]
     ["bounded-subtraction-original-decreased-upper" cancel-region (- cancel-offset 8) lower-predecessor
      (names/render (:key minor))]
     ["bounded-subtraction-original-successor-fields" case-region (- case-offset 8) first-case-predecessor
      (names/render (:key matcher))]]))

(defn- check-bounded-subtraction! [{:keys [root search]}]
  (let [owner "Purelib.Data.Nat.Subtraction"
        name (str owner ".add_sub_of_le")
        matcher (str "_private." owner ".0." name ".match_1_1")
        minor (str name "._f")
        context (imports/context search)
        env (imports/environment context [owner] true)
        rule "original-bounded-subtraction-reconstruction-logical-v1"
        finding (fn [env]
                  (->> (constructions/findings env [{:module owner :name (:key (reference env name))}]
                                               [(measure/reader env)])
                       (filter #(= rule (:rule %))) first))
        admitted (finding env)]
    (is (= "conditional_construction" (:kind admitted)))
    (is (= owner (:owner admitted)))
    (is (= ["Nat.brecOn" "original left subtrahend"] (:induction admitted)))
    (is (= ["Nat.sub_zero" "Nat.zero_add" "original right operand"] (:zero_subtrahend admitted)))
    (is (= ["Nat.not_succ_le_zero" "original impossible order proof"] (:zero_minuend admitted)))
    (is (= ["both original predecessors" "Nat.le_of_succ_le_succ" "immediate predecessor proof"] (:successor_request admitted)))
    (is (= ["Nat.succ_sub_succ" "Nat.succ_add" "congrArg Nat.succ"] (:successor_reconstruction admitted)))
    (is (every? (set (:checked_declarations admitted))
                [name minor matcher "Nat.succ_sub_succ_eq_sub" "Nat.sub" "Nat.succ_add" "Nat.not_succ_le_zero"
                 "Nat.pred_le_pred" "Nat.le_of_succ_le_succ" "Eq.trans" "False.elim"]))
    (is (false? (:combined_certification admitted)))
    (doseq [[label region offset replacement failed]
            (bounded-subtraction-mutations (reference env name) (reference env minor) (reference env matcher))]
      (with-changed-region! root search label region offset replacement
        (fn [mutated]
          (let [issue (finding (imports/environment mutated [owner] true))]
            (is (= "construction_obligation" (:kind issue)) label)
            (is (= [failed] (:unmatched_declarations issue)) label)))))
    (imports/verify! context)))

(deftest ^{:memory-gib 4 :heap-mib 1536} original-bounded-subtraction-retains-the-order-witness-and-both-predecessors
  (lock/with-ancestor-or-shared-lock! (.resolve (testing/root) ".lake/BUILD.lock")
    #(fixture/with-compiler! check-bounded-subtraction!)))

(defn- joint-division-mutations [entry minor]
  (let [parts (.-parts ^purelib.artifacts.typed.Decoder (:decoder minor))
        app #(b/ctor parts % 5 2 8)
        args #(nth (app %) 2)
        before #(first (args %))
        peel #(reduce (fn [term _] (get-in (b/ctor parts term 6 3 9) [2 2])) %1 (range %2))
        body #(peel (nth (:fields %1) 1) %2)
        let-parts #(nth (b/ctor parts % 8 4 9) 2)
        after-let #(nth (let-parts %) 3)
        [_ choose] (args (body entry 2))
        [_ positive] (args (before choose))
        [_ joined] (args (after-let (after-let (peel positive 1))))
        [_ joint] (args joined)
        [_ original-value] (args (before joint))
        [start-region start-offset _] (app (nth (iterate before joint) 2))
        [_ bridge] (args (before (body entry 2)))
        [bridge-region bridge-offset [before-bridge-target _]] (app (nth (iterate before bridge) 2))
        [_ original-remainder] (args before-bridge-target)
        [_ step] (args (before (body minor 6)))
        [_ fitting] (args (before (peel step 4)))
        [_ _ quotient _] (let-parts (nth (iterate after-let (peel fitting 1)) 3))
        [_ residual] (args (before quotient))
        [shared-region shared-offset _] (app (nth (iterate before quotient) 2))]
    [["joint-original-successor-fuel" start-region (- start-offset 8) original-value (names/render (:key entry))]
     ["joint-original-remainder-bridge-result" bridge-region (- bridge-offset 8) original-remainder (names/render (:key entry))]
     ["joint-original-shared-predecessor" shared-region (- shared-offset 8) residual (names/render (:key minor))]]))

(defn- check-joint-division! [{:keys [root search]}]
  (let [owner "Purelib.Data.Nat.Division"
        caller (str owner ".mod_add_div")
        prefix (str "_private." owner ".0." owner ".core_mod_add_div")
        context (imports/context search)
        env (imports/environment context [owner] true)
        rule "original-quotient-remainder-reconstruction-logical-v1"
        finding (fn [env]
                  (->> (constructions/findings env [{:module owner :name (:key (reference env caller))}]
                                               [(measure/reader env)])
                       (filter #(= rule (:rule %))) first))
        admitted (finding env)]
    (is (= "conditional_construction" (:kind admitted)))
    (is (= owner (:owner admitted)))
    (is (= [caller] (:dependency_path admitted)))
    (is (= "Purelib.Data.Nat.Remainder.core_eq" (:original_bridge admitted)))
    (is (= ["original divisor" "original positivity witness" "same fuel" "same dividend" "same fuel bound"]
           (:common_worker_inputs admitted)))
    (is (= "successor of the original dividend" (:initial_fuel admitted)))
    (is (= ["Nat.brecOn" "original shared fuel"] (:worker_recursor admitted)))
    (is (= ["predecessor of the shared fuel" "original dividend minus divisor" "shared decrease proof"]
           (:fitting_request admitted)))
    (is (= ["Nat.mul_succ" "Nat.add_assoc" "original predecessor result"
            "Nat.add_comm" "Purelib.Data.Nat.Subtraction.add_sub_of_le"]
           (:fitting_reconstruction admitted)))
    (is (= ["divisor is zero" "divisor exceeds dividend"] (:zero_quotient_cases admitted)))
    (is (every? (set (:checked_declarations admitted))
                [prefix (str prefix "._f") (str prefix ".match_1_1") caller "Nat.div.go" "Nat.modCore.go"
                 "Nat.mul" "Nat.mul_succ" "Nat.mul_zero" "Nat.add_zero" "HDiv.hDiv" "HMul.hMul"]))
    (is (every? (set (:checked_declarations admitted))
                ["Nat.add_assoc" "Nat.add_comm" "Nat.succ_add" "Nat.zero_add" "Purelib.Data.Nat.Subtraction.add_sub_of_le"]))
    (is (= ["admitted original caller operands and proof instances"
            "actual native selection and execution of division, remainder and arithmetic"]
           (:pending_contracts admitted)))
    (is (false? (:combined_certification admitted)))
    (doseq [[label region offset replacement failed]
            (joint-division-mutations (reference env caller) (reference env (str prefix "._f")))]
      (with-changed-region! root search label region offset replacement
        (fn [mutated]
          (let [issue (finding (imports/environment mutated [owner] true))]
            (is (= "construction_obligation" (:kind issue)) label)
            (is (= [failed] (:unmatched_declarations issue)) label)))))
    (imports/verify! context)))

(deftest ^{:memory-gib 4 :heap-mib 1536} original-joint-division-retains-shared-fuel-and-ordered-reconstruction
  (lock/with-ancestor-or-shared-lock! (.resolve (testing/root) ".lake/BUILD.lock")
    #(fixture/with-compiler! check-joint-division!)))

(defn- remainder-bridge-mutations [entry step conjunction]
  (let [parts #(.-parts ^purelib.artifacts.typed.Decoder (:decoder %))
        app #(b/ctor (parts %1) %2 5 2 8)
        args #(nth (app %1 %2) 2)
        before #(first (args %1 %2))
        peel #(reduce (fn [term _] (get-in (b/ctor (parts %1) term 6 3 9) [2 2])) %2 (range %3))
        body #(peel %1 (nth (:fields %1) 1) %2)
        after-let #(get-in (b/ctor (parts %1) %2 8 4 9) [2 3])
        [_ successor] (args entry (body entry 2))
        [_ comparison] (args entry (nth (iterate (partial before entry) (peel entry successor 1)) 2))
        [compare-region compare-offset [after-divisor _]] (app entry comparison)
        [_ divisor] (args entry after-divisor)
        [_ positive] (args step (before step (body step 2)))
        [_ fits] (args step (before step (after-let step (peel step positive 1))))
        [_ second] (args step (after-let step (peel step fits 1)))
        [_ third] (args step second)
        [_ congruence] (args step (before step third))
        [fuel-region fuel-offset [after-first-fuel _]] (app step (nth (iterate (partial before step) congruence) 3))
        [_ initial-fuel] (args step after-first-fuel)
        [_ tags] (args conjunction (before conjunction (body conjunction 4)))
        [tag-region tag-offset [with-first _]] (app conjunction tags)
        [_ first-tag] (args conjunction with-first)]
    [["remainder-bridge-successor-comparison" compare-region (- compare-offset 8) divisor [(names/render (:key entry))]]
     ["remainder-bridge-original-rescaled-fuel" fuel-region (- fuel-offset 8) initial-fuel [(names/render (:key step))]]
     ;; The Boolean expression is shared by the instance and its reflection proof.
     ["remainder-bridge-original-second-guard" tag-region (- tag-offset 8) first-tag
      ["instDecidableAnd" "instDecidableAnd._proof_1"]]]))

(defn- check-remainder-bridge! [{:keys [root search]}]
  (let [owner "Purelib.Data.Nat.Remainder"
        caller (str owner ".core_eq")
        prefix (str "_private." owner ".0." owner ".")
        step (str prefix "core_step")
        context (imports/context search)
        env (imports/environment context [owner] true)
        rule "original-remainder-core-equation-logical-v1"
        finding (fn [env]
                  (->> (constructions/findings env [{:module owner :name (:key (reference env caller))}]
                                               [(measure/reader env)])
                       (filter #(= rule (:rule %))) first))
        admitted (finding env)]
    (is (= "conditional_construction" (:kind admitted)))
    (is (= owner (:owner admitted)))
    (is (= [caller] (:dependency_path admitted)))
    (is (= ["Nat.modCore" "Nat.mod" "original dividend and divisor"] (:original_entry admitted)))
    (is (= ["zero dividend" "successor dividend"] (:outer_cases admitted)))
    (is (= ["positive divisor" "divisor fits the dividend"] (:core_step_guards admitted)))
    (is (= ["Nat.decLe" "original divisor" "successor dividend"] (:successor_wrapper_guard admitted)))
    (is (= ["nonpositive divisor" "divisor exceeds dividend"] (:retain_cases admitted)))
    (is (= ["original dividend minus divisor" "same original positive divisor"
            (str prefix "fuel_congr") "successor fuel of the subtracted dividend"]
           (:subtract_case admitted)))
    (is (every? (set (:checked_declarations admitted))
                [caller step (str prefix "core_eq.match_1_1") (str prefix "fuel_congr")
                 "Nat.mod" "Nat.modCore" "And.left" "And.right" "Bool.and"
                 "instDecidableAnd" "instDecidableAnd._proof_1" "instDecidableAnd.match_1"]))
    (is (false? (:combined_certification admitted)))
    (doseq [[label region offset replacement failed]
            (remainder-bridge-mutations (reference env caller) (reference env step) (reference env "instDecidableAnd"))]
      (with-changed-region! root search label region offset replacement
        (fn [mutated]
          (let [issue (finding (imports/environment mutated [owner] true))]
            (is (= "construction_obligation" (:kind issue)) label)
            (is (= failed (:unmatched_declarations issue)) label)))))
    (imports/verify! context)))

(deftest ^{:memory-gib 4 :heap-mib 1536} original-remainder-equation-retains-both-guards-and-rescaled-fuel
  (lock/with-ancestor-or-shared-lock! (.resolve (testing/root) ".lake/BUILD.lock")
    #(fixture/with-compiler! check-remainder-bridge!)))

(defn- remainder-fuel-congruence-mutations [entry minor matcher]
  (let [parts (.-parts ^purelib.artifacts.typed.Decoder (:decoder minor))
        app #(b/ctor parts % 5 2 8)
        args #(nth (app %) 2)
        before #(first (args %))
        peel #(reduce (fn [term _] (get-in (b/ctor parts term 6 3 9) [2 2])) %1 (range %2))
        body #(peel (nth (:fields %1) 1) %2)
        entry-body (body entry 7)
        [index-region index-offset _] (app (nth (iterate before entry-body) 5))
        [_ second-fuel] (args (nth (iterate before entry-body) 2))
        [_ step] (args (before (body minor 8)))
        [_ positive] (args (before (peel step 5)))
        [_ _ [_ _ _ composed]] (b/ctor parts (peel positive 1) 8 4 9)
        [with-first-readback join] (args composed)
        [_ first-readback] (args with-first-readback)
        [_ first-predecessor] (args (before first-readback))
        [_ recursive] (args (before join))
        [request-region request-offset _] (app (nth (iterate before recursive) 2))
        [before-first-fuel-bound _] (args (body matcher 9))
        [_ first-successor] (args before-first-fuel-bound)
        [_ second-successor] (args (before (peel first-successor 2)))
        [forward-region forward-offset [with-first-predecessor _]] (app (nth (iterate before (peel second-successor 2)) 2))
        [_ left-predecessor] (args with-first-predecessor)]
    [["remainder-fuel-original-induction" index-region (- index-offset 8) second-fuel (names/render (:key entry))]
     ["remainder-fuel-original-second-request" request-region (- request-offset 8) first-predecessor (names/render (:key minor))]
     ["remainder-fuel-original-second-case" forward-region (- forward-offset 8) left-predecessor (names/render (:key matcher))]]))

(defn- check-remainder-fuel-congruence! [{:keys [root search]}]
  (let [owner "Purelib.Data.Nat.Remainder"
        caller (str owner ".core_eq")
        entry (str "_private." owner ".0." owner ".fuel_congr")
        minor (str entry "._f")
        matcher (str entry ".match_1_1")
        context (imports/context search)
        env (imports/environment context [owner] true)
        rule "original-remainder-fuel-congruence-logical-v1"
        finding (fn [env]
                  (->> (constructions/findings env [{:module owner :name (:key (reference env caller))}]
                                               [(measure/reader env)])
                       (filter #(= rule (:rule %))) first))
        admitted (finding env)]
    (is (= "conditional_construction" (:kind admitted)))
    (is (= owner (:owner admitted)))
    (is (= [caller (str "_private." owner ".0." owner ".core_step") entry] (:dependency_path admitted)))
    (is (= ["Nat.brecOn" "original first fuel"] (:recursor admitted)))
    (is (= ["original divisor" "original positivity witness"] (:unchanged_inputs admitted)))
    (is (= ["first supplied bound" "second supplied bound"] (:zero_cases admitted)))
    (is (= ["current dividend minus original divisor" "both original predecessor fuels" "independent original decrease proofs"]
           (:selected_request admitted)))
    (is (every? (set (:checked_declarations admitted))
                [entry minor matcher "Nat.modCore.go" "Nat.div_rec_fuel_lemma"
                 "dite_eq_left" "dite_eq_right" "Eq.trans" "Eq.symm"]))
    (is (false? (:combined_certification admitted)))
    (doseq [[label region offset replacement failed]
            (remainder-fuel-congruence-mutations (reference env entry) (reference env minor) (reference env matcher))]
      (with-changed-region! root search label region offset replacement
        (fn [mutated]
          (let [issue (finding (imports/environment mutated [owner] true))]
            (is (= "construction_obligation" (:kind issue)) label)
            (is (= [failed] (:unmatched_declarations issue)) label)))))
    (imports/verify! context)))

(deftest ^{:memory-gib 4 :heap-mib 1536} original-remainder-fuel-equality-retains-both-predecessors-and-bounds
  (lock/with-ancestor-or-shared-lock! (.resolve (testing/root) ".lake/BUILD.lock")
    #(fixture/with-compiler! check-remainder-fuel-congruence!)))

(defn- remainder-bound-mutations [entry core worker complement]
  (let [parts (.-parts ^purelib.artifacts.typed.Decoder (:decoder worker))
        app #(b/ctor parts % 5 2 8)
        args #(nth (app %) 2)
        before #(first (args %))
        peel #(reduce (fn [term _] (get-in (b/ctor parts term 6 3 9) [2 2])) %1 (range %2))
        body #(peel (nth (:fields %1) 1) %2)
        let-value #(get-in (b/ctor parts % 8 4 9) [2 2])
        [_ mod-successor] (args (body entry 2))
        [_ take-core] (args (before (peel mod-successor 4)))
        [core-with-left core-right] (args take-core)
        [entry-region entry-offset _] (app core-with-left)
        [_ core-yes] (args (before (let-value (body core 3))))
        [with-core-dividend _] (args (peel core-yes 1))
        [_ original-dividend] (args with-core-dividend)
        [initial-region initial-offset _] (app (nth (iterate before with-core-dividend) 3))
        [_ step] (args (before (body worker 3)))
        [before-worker-no worker-no] (args (let-value (peel step 4)))
        [_ worker-yes] (args before-worker-no)
        [with-smaller _] (args (peel worker-yes 1))
        [smaller-region smaller-offset [_ subtraction]] (app with-smaller)
        [_ current-dividend] (args (before subtraction))
        [before-order-proof _] (args (peel worker-no 1))
        [false-region false-offset [with-divisor _]] (app before-order-proof)
        [_ original-divisor] (args with-divisor)
        [complement-target _] (args (body complement 3))
        [before-disjunction _] (args complement-target)
        [opposite-region opposite-offset [before-opposite _]] (app before-disjunction)
        [_ strict] (args before-opposite)]
    [["remainder-wrapper-original-dividend" entry-region (- entry-offset 8) core-right "Nat.mod"]
     ["remainder-original-initial-fuel" initial-region (- initial-offset 8) original-dividend "Nat.modCore_lt"]
     ["remainder-proof-original-subtraction" smaller-region (- smaller-offset 8) current-dividend "Nat.modCoreGo_lt"]
     ["remainder-proof-original-small-result" false-region (- false-offset 8) original-divisor "Nat.modCoreGo_lt"]
     ["remainder-complement-original-order" opposite-region (- opposite-offset 8) strict "Nat.lt_of_not_le"]]))

(defn- remainder-order-complement-mutations [entry minor strict-order strict-order-matcher]
  (let [parts (.-parts ^purelib.artifacts.typed.Decoder (:decoder minor))
        app #(b/ctor parts % 5 2 8)
        args #(nth (app %) 2)
        before #(first (args %))
        peel #(reduce (fn [term _] (get-in (b/ctor parts term 6 3 9) [2 2])) %1 (range %2))
        body #(peel (nth (:fields %1) 1) %2)
        [before-worker worker] (args (body entry 2))
        [operand-region operand-offset _] (app before-worker)
        [_ original-left] (args worker)
        [_ step] (args (before (body minor 3)))
        [before-split _] (args (peel step 2))
        [_ lift-strict] (args before-split)
        [_ widen] (args (peel lift-strict 1))
        [with-predecessor _] (args widen)
        [widen-region widen-offset [with-lower _]] (app with-predecessor)
        [_ successor-of-left] (args with-lower)
        [_ compare-successors] (args (before (body strict-order 4)))
        [_ _ [_ _ cancel-successor _]] (b/ctor parts (peel compare-successors 4) 8 4 9)
        [before-witness _] (args cancel-successor)
        [cancel-region cancel-offset [with-left _]] (app before-witness)
        [_ predecessor-left] (args with-left)
        [_ left-successor] (args (before (body strict-order-matcher 8)))
        [_ both-successors] (args (before (peel left-successor 2)))
        [with-both-predecessors _] (args (peel both-successors 2))
        [split-region split-offset [before-right _]] (app with-both-predecessors)
        [_ at-left] (args before-right)]
    [["complement-recursion-original-right" operand-region (- operand-offset 8) original-left "Nat.lt_or_ge"]
     ["complement-widen-original-predecessor" widen-region (- widen-offset 8) successor-of-left "Nat.lt_or_ge._f"]
     ["complement-cancel-original-right" cancel-region (- cancel-offset 8) predecessor-left "Nat.eq_or_lt_of_le._f"]
     ;; The emitted application is shared by the exact same scoped binder positions.
     ["complement-split-original-order-index" split-region (- split-offset 8) at-left
      "_private.Init.Prelude.0.Nat.eq_or_lt_of_le.match_1_3"
      ["_private.Init.Prelude.0.Nat.le_of_ble_eq_true.match_1_1"
       "_private.Init.Prelude.0.Nat.ble_succ_eq_true.match_1_1"
       "_private.Init.Prelude.0.Nat.sub_lt.match_1_1"]]]))

(deftest ^{:kernel true :memory-gib 4 :heap-mib 1536} original-remainder-bound-retains-fuel-and-original-decision-witness
  (fixture/with-compiler!
    (fn [{:keys [root search]}]
      (let [owner "Init.Prelude"
            module "Init.Data.Nat.Gcd"
            context (imports/context search)
            env (imports/environment context [module] true)
            rule "natural-remainder-bound-logical-v1"
            finding (fn [env]
                      (->> (constructions/findings env [{:module module :name (:key (reference env "Nat.gcd"))}]
                                                   [(measure/reader env)])
                           (filter #(= rule (:rule %)))
                           first))
            admitted (finding env)]
        (is (= "conditional_construction" (:kind admitted)))
        (is (= owner (:owner admitted)))
        (is (= "Nat.gcd" (:root admitted)))
        (is (= "Nat.mod_lt" (peek (:dependency_path admitted))))
        (is (= ["Nat.modCoreGo_lt" "Nat.rec" "original fuel"] (:worker admitted)))
        (is (= ["Nat.modCore_lt" "successor of original dividend" "Nat.lt_succ_self"] (:initial_fuel admitted)))
        (is (= ["Nat.decLe" "original divisor and current dividend" "Nat.div_rec_fuel_lemma"
                "current dividend minus original divisor" "predecessor fuel"]
               (:recursive_case admitted)))
        (is (= ["Nat.lt_of_not_le" "original selected result and order refutation"] (:small_dividend_case admitted)))
        (is (every? (set (:checked_declarations admitted))
                    ["Nat.mod" "Nat.modCore.go._f" "Nat.div_rec_lemma" "Nat.le_of_ble_eq_true"
                     "Decidable.rec" "Or.rec" "Or.resolve_right" "GE.ge" "Nat.lt_or_ge" "Nat.eq_or_lt_of_le"
                     "Nat.le_succ_of_le" "Nat.le_of_succ_le_succ" "Eq.rec"]))
        (is (= ["Nat.lt_or_ge" "selected result and original divisor"
                "Nat.eq_or_lt_of_le" "original predecessor order" "Eq.rec"]
               (:order_complement admitted)))
        (is (= ["actual caller inputs and selected native execution, including lean_nat_mod"]
               (:pending_contracts admitted)))
        (is (false? (:combined_certification admitted)))
        (doseq [[label region offset replacement failed shared]
                (concat (remainder-bound-mutations (reference env "Nat.mod") (reference env "Nat.modCore_lt")
                                                   (reference env "Nat.modCoreGo_lt") (reference env "Nat.lt_of_not_le"))
                        (remainder-order-complement-mutations
                         (reference env "Nat.lt_or_ge") (reference env "Nat.lt_or_ge._f")
                         (reference env "Nat.eq_or_lt_of_le._f")
                         (reference env "_private.Init.Prelude.0.Nat.eq_or_lt_of_le.match_1_3")))]
          (with-changed-region! root search label region offset replacement
            (fn [mutated]
              (let [failure (finding (imports/environment mutated [module] true))]
                (is (= "construction_obligation" (:kind failure)) label)
                (is (= (conj (vec shared) failed) (:unmatched_declarations failure)) label)))))
        (imports/verify! context)))))

(defn- changed-order-branches [worker strict]
  (let [parts (.-parts ^purelib.artifacts.typed.Decoder (:decoder worker))
        args #(nth (b/ctor parts % 5 2 8) 2)
        peel #(reduce (fn [term _] (get-in (b/ctor parts term 6 3 9) [2 2])) %1 (range %2))
        [without-below _] (args (peel (nth (:fields worker) 1) 3))
        [without-successors _] (args without-below)
        [without-right-zero right-zero] (args without-successors)
        [_ left-zero] (args without-right-zero)
        true-branch (peel left-zero 2)
        [false-region false-offset _] (b/ctor parts (peel right-zero 1) 6 3 9)
        [right-application _] (args (peel (nth (:fields strict) 1) 2))
        [strict-region strict-offset [_ step]] (b/ctor parts right-application 5 2 8)
        [_ original-left] (args step)]
    [["order-right-zero" false-region (- false-offset 8) true-branch "Nat.ble._f"]
     ["order-strict-left" strict-region (- strict-offset 8) original-left "Nat.decLt"]]))

(deftest ^{:kernel true :memory-gib 4 :heap-mib 1536} original-natural-order-checks-zero-branches-and-strict-successor
  (fixture/with-compiler!
    (fn [{:keys [root search]}]
      (let [module "Init.Data.Nat.Log2"
            context (imports/context search)
            env (imports/environment context [module] true)
            comparison "natural-structural-order-comparison-v1"
            decision "natural-reflected-order-decision-v1"
            rules #{comparison decision}
            findings (fn [env]
                       (->> (constructions/findings env [{:module module :name (:key (reference env "Nat.div"))}]
                                                    [(measure/reader env)])
                            (filter #(rules (:rule %)))
                            (map (juxt :rule identity))
                            (into {})))
            observed (findings env)
            compared (get observed comparison)
            decided (get observed decision)]
        (is (= rules (set (keys observed))))
        (is (every? #(= "conditional_construction" (:kind %)) (vals observed)))
        (is (= [{:when "left is zero" :result true}
                {:when "left is a successor and right is zero" :result false}]
               (:zero_branches compared)))
        (is (= ["predecessor of current left" "predecessor of current right"] (:recursive_request compared)))
        (is (= ["Nat.div" "Nat.decLt" "Nat.decLe" "Nat.ble"] (:dependency_path compared)))
        (is (= ["Nat.ble" "original left" "original right"] (:weak_order decided)))
        (is (= ["Nat.decLe" "successor of original left" "original right"] (:strict_order decided)))
        (is (= "Nat.decLe._proof_1" (:reflection_proof decided)))
        (is (some #{"Nat.decEq.match_1"} (:checked_declarations decided)))
        (is (every? #(false? (:combined_certification %)) (vals observed)))
        (doseq [[label region offset replacement failed]
                (changed-order-branches (reference env "Nat.ble._f") (reference env "Nat.decLt"))]
          (with-changed-region! root search label region offset replacement
            (fn [mutated]
              (let [scope (findings (imports/environment mutated [module] true))
                    expected (if (= "Nat.decLt" failed) decision comparison)
                    failure (get scope expected)]
                (is (= "construction_obligation" (:kind failure)) label)
                (is (= [failed] (:unmatched_declarations failure)) label)))))
        (imports/verify! context)))))

(defn- subtraction-mutations [entry minor sub-instance add-instance]
  (let [parts (.-parts ^purelib.artifacts.typed.Decoder (:decoder entry))
        app #(b/ctor parts % 5 2 8)
        args #(nth (app %) 2)
        lambda #(b/ctor parts % 6 3 9)
        peel #(reduce (fn [term _] (get-in (lambda term) [2 2])) %1 (range %2))
        [before-minuend minuend] (args (peel (nth (:fields entry) 1) 2))
        [before-minor _] (args before-minuend)
        [index-region index-offset _] (app before-minor)
        [before-below _] (args (peel (nth (:fields minor) 1) 3))
        [_ step] (args before-below)
        [step-region step-offset [_ _ predecessor-call]] (lambda (peel step 2))
        [_ predecessor-result] (args predecessor-call)
        [instance-region instance-offset _] (app (nth (:fields sub-instance) 1))
        [_ addition] (args (nth (:fields add-instance) 1))]
    [["subtraction-original-index" index-region (- index-offset 8) minuend :subtraction "Nat.sub"]
     ["subtraction-original-predecessor" step-region (- step-offset 8) predecessor-result :subtraction "Nat.sub._f"]
     ["subtraction-division-dictionary" instance-region (- instance-offset 8) addition :division "instSubNat"]]))

(deftest ^{:kernel true :memory-gib 4 :heap-mib 1536} original-subtraction-retains-its-argument-and-division-dictionary
  (fixture/with-compiler!
    (fn [{:keys [root search]}]
      (let [owner "Init.Prelude"
            context (imports/context search)
            env (imports/environment context [owner] true)
            rules {"natural-fuel-division-logical-v1" :division
                   "natural-subtraction-structural-fuel-logical-v1" :subtraction}
            findings (fn [env]
                       (into {} (keep (fn [finding]
                                        (when-let [key (get rules (:rule finding))]
                                          [key finding])))
                             (constructions/findings env [{:module owner :name (:key (reference env "Nat.div"))}]
                                                     [(measure/reader env)])))
            {:keys [division subtraction]} (findings env)]
        (is (= "conditional_construction" (:kind subtraction)))
        (is (= ["Nat.div" "Nat.div.go" "Nat.div.go._f" "instSubNat" "Nat.sub"]
               (:dependency_path subtraction)))
        (is (= owner (:owner subtraction)))
        (is (= "original subtrahend" (:structural_input subtraction)))
        (is (= "original minuend" (:zero_subtrahend_result subtraction)))
        (is (= ["Nat.pred" "predecessor result at the same minuend"] (:successor_subtrahend_result subtraction)))
        (is (= 0 (:predecessor_zero_result subtraction)))
        (is (every? (set (:checked_declarations subtraction))
                    ["Nat.rec" "Nat.mul.match_1" "Nat.pow.match_1" "OfNat.ofNat" "instOfNatNat"]))
        (is (false? (:combined_certification subtraction)))
        (is (= "conditional_construction" (:kind division)))
        (is (= ["HSub.hSub" "instHSub" "Sub.sub" "instSubNat" "Nat.sub"] (:subtraction_dispatch division)))
        (doseq [[label region offset replacement rule declaration]
                (subtraction-mutations (reference env "Nat.sub") (reference env "Nat.sub._f")
                                       (reference env "instSubNat") (reference env "instAddNat"))]
          (with-changed-region! root search label region offset replacement
            (fn [mutated]
              (let [failure (rule (findings (imports/environment mutated [owner] true)))]
                (is (= "construction_obligation" (:kind failure)) label)
                (is (= [declaration] (:unmatched_declarations failure)) label)))))
        (imports/verify! context)))))

(defn- log2-mutations [ref]
  (let [parts (.-parts ^purelib.artifacts.typed.Decoder (:decoder ref))
        app-args #(nth (b/ctor parts % 5 2 8) 2)
        peel #(reduce (fn [term _] (get-in (b/ctor parts term 6 3 9) [2 2])) %1 (range %2))
        [with-fuel _] (app-args (peel (nth (:fields ref) 1) 1))
        [fuel-region fuel-offset [with-step _]] (b/ctor parts with-fuel 5 2 8)
        [with-base step] (app-args with-step)
        [_ base] (app-args with-base)
        zero (peel base 1)
        [with-true guard] (app-args (peel step 3))
        [ble input] (app-args guard)
        [guard-region guard-offset _] (b/ctor parts ble 5 2 8)
        [_ yes] (app-args with-true)
        [_ recurse] (app-args yes)
        [recurse-region recurse-offset [_ halve]] (b/ctor parts recurse 5 2 8)
        [divisor-region divisor-offset _] (b/ctor parts halve 5 2 8)]
    [["different-fuel" fuel-region (- fuel-offset 8) zero]
     ["different-guard" guard-region (- guard-offset 8) input]
     ["zero-halving-divisor" divisor-region (- divisor-offset 8) zero]
     ["different-recursive-input" recurse-region (- recurse-offset 8) input]]))

(deftest ^{:kernel true :memory-gib 4 :heap-mib 1536} original-log2-retains-its-guarded-predecessor-halving
  (fixture/with-compiler!
    (fn [{:keys [root search]}]
      (let [module "Init.Data.Nat.Log2"
            context (imports/context search)
            env (imports/environment context [module] true)
            ref (reference env "Nat.log2")
            findings (fn [env]
                       (constructions/findings env [{:module module :name (:key (reference env "Nat.log2"))}]
                                               [(measure/reader env)]))
            selected #(first (filter (fn [row] (= "natural-fuel-log2-logical-v1" (:rule row))) %))
            valid (findings env)
            finding (selected valid)]
        (is (= "conditional_construction" (:kind finding)))
        (is (= ["Nat.log2"] (:dependency_path finding)))
        (is (= ["Nat.rec" "original input" "original input"]
               ((juxt :recursor :initial_fuel :initial_request) finding)))
        (is (= ["Nat.ble" 2 "current input"] (:guard finding)))
        (is (= [0 0 1] ((juxt :false_result :zero_fuel_result :maximum_recursive_requests_per_step) finding)))
        (is (= ["Nat.div" "current input" 2] (:halving_call finding)))
        (is (true? (:halving_divisor_positive finding)))
        (is (some #{"Bool.rec"} (:checked_declarations finding)))
        (is (false? (:combined_certification finding)))
        (is (some #{"actual execution dependencies, including the native binary logarithm route"}
                  (:pending_contracts finding)))
        (doseq [[changed region offset replacement] (log2-mutations ref)]
          (with-changed-region! root search changed region offset replacement
            (fn [mutated]
              (let [invalid (selected (findings (imports/environment mutated [module] true)))]
                (is (= "construction_obligation" (:kind invalid)) changed)
                (is (= ["Nat.log2"] (:unmatched_declarations invalid)) changed)))))
        (imports/verify! context)))))

(deftest ^{:kernel true :memory-gib 4 :heap-mib 1536} original-mod-projections-require-the-dictionary-owner-field-and-operand
  (fixture/with-compiler!
    (fn [{:keys [search]}]
      (let [context (imports/context search)
            env (imports/environment context ["Init.Prelude"] true)]
        (doseq [[name owner depth other-owner] [["HMod.hMod" "HMod" 4 "Mod"] ["Mod.mod" "Mod" 2 "HMod"]]]
          (let [ref (query/local-reference env (reference env name))
                store (contracts/store ref)
                target (reduce (fn [term _] (t/child (shapes/strip-metadata store term) 2))
                               (contracts/body-id ref) (range depth))
                matches? #(shapes/matches? store target [] %)]
            (is (matches? [:projection owner 0 [:bound 0]]))
            (is (not (matches? [:projection other-owner 0 [:bound 0]])))
            (is (not (matches? [:projection owner 1 [:bound 0]])))
            (is (not (matches? [:projection owner 0 [:bound 1]])))))
        (imports/verify! context)))))

(defn- spine-projection [reference binder-count]
  (let [parts (.-parts ^purelib.artifacts.typed.Decoder (:decoder reference))
        body (reduce (fn [term _] (get-in (b/ctor parts term 6 3 9) [2 2]))
                     (nth (:fields reference) 1) (range binder-count))
        [region offset [_ field _]] (b/ctor parts body 11 3 8)]
    (is (= 1 field))
    [region (- offset 16)]))

(deftest ^{:kernel true :memory-gib 4 :heap-mib 1536} original-course-of-values-spines-retain-the-first-result-field
  (fixture/with-compiler!
    (fn [{:keys [root search]}]
      (let [module "Init.Prelude"
            context (imports/context search)
            env (imports/environment context [module] true)
            pool #(.-names ^purelib.artifacts.typed.Store (get-in % [:context :store]))
            match-record? (fn [env record] (measure-core/record-matches? env (pool env) module record))]
        (doseq [[match record] (measure-core/product-kernel-records)]
          (is (match env (pool env) module record) (first record)))
        (doseq [[family binders] [["Nat" 3] ["List" 4]]]
          (let [records (measure-core/spine-records family)
                brec (str family ".brecOn")
                [region offset] (spine-projection (reference env brec) binders)]
            (is (every? #(match-record? env %) records) family)
            (with-changed-region! root search family region offset 3
              (fn [mutated]
                (let [altered (imports/environment mutated [module] true)]
                  (is (= [brec] (into [] (comp (remove #(match-record? altered %)) (map first)) records)) family))))))
        (imports/verify! context)))))

(defn- parser-predecessor-projection [env ref]
  (let [ref (query/local-reference env ref)
        decoder ^purelib.artifacts.typed.Decoder (:decoder ref)
        store (contracts/store ref)
        body (contracts/body-id ref)
        expected [:projection "PProd" 0 [:projection "PProd" 0 [:bound 0]]]
        pointers (sort (for [[[kind pointer] term] (.-cache decoder)
                             :when (and (= "Expr" kind) (shapes/matches? store term [] expected))]
                         pointer))
        parts (.-parts decoder)]
    (is (some? body))
    (is (seq pointers))
    (let [[region offset [_ field _]] (b/ctor parts (first pointers) 11 3 8)]
      (is (= 1 field))
      [region (- offset 16)])))

(defn- check-json-grammar! [{:keys [root search]}]
  (let [module "Purelib.Data.Json.Parser"
        context (imports/context search)
        ;; This unit tests the grammar shapes against their two original owners.
        ;; The authoritative audit separately checks the complete import closure.
        observe (fn [context]
                  (let [owners ["Init.Prelude" module]
                        state (into {} (map (fn [owner]
                                             [owner {:module (imports/load! context owner false)
                                                     :ir (imports/load! context owner true)
                                                     :all true :data true}])) owners)]
                    (imports/environment-from-order context [owners state] true)))
        env (observe context)
        private-name #(str "_private." module ".0.Purelib.Data.Json." %)
        value (private-name "value")
        array-callback (private-name "arrayContents._f")
        finding (fn [env]
                  (first ((measure/reader env) (reference env value))))
        hit (finding env)]
    (is (= "conditional_construction" (:kind hit)))
    (is (= "json-parser-structural-fuel-v1" (:rule hit)))
    (is (= ["Nat.brecOn" "Nat.rec"] ((juxt :recursor :kernel_recursor) hit)))
    (is (= ["value" "objectContents" "arrayContents"] (:packed_motive hit)))
    (is (= "only projections of the immediately preceding fuel result" (:recursive_calls hit)))
    (is (some #{"sufficient initial fuel at the original remaining byte cursor in each grammar phase"}
              (:pending_contracts hit)))
    (is (some #{"actual physical recursion, cursor progress and selected native execution"}
              (:pending_contracts hit)))
    (doseq [[label changed [region offset]]
            [["entry" value (spine-projection (reference env value) 1)]
             ["predecessor" array-callback (parser-predecessor-projection env (reference env array-callback))]
             ["Core-operator" "Nat.brecOn" (spine-projection (reference env "Nat.brecOn") 3)]]]
      (with-changed-region! root search label region offset 3
        (fn [mutated]
          (let [issue (finding (observe mutated))]
            (is (= "construction_obligation" (:kind issue)) label)
            (is (= [changed] (:unmatched_declarations issue)) label)))))
    (imports/verify! context)))

(deftest ^{:memory-gib 4 :heap-mib 1536} original-json-grammar-uses-one-packed-predecessor
  (lock/with-ancestor-or-shared-lock! (.resolve (testing/root) ".lake/BUILD.lock")
    #(fixture/with-compiler! check-json-grammar!)))

(defn- check-bounded-fin! [{:keys [search]}]
  (let [context (imports/context search)
        check-owner "Purelib.Data.Fin.Check"
        ;; This unit tests the bounded Fin scan against its two original owners.
        ;; The authoritative audit separately checks the complete import closure.
        owners ["Init.Prelude" check-owner]
        state (into {} (map (fn [owner]
                              [owner {:module (imports/load! context owner false)
                                      :ir (imports/load! context owner true)
                                      :all true :data true}])) owners)
        env (imports/environment-from-order context [owners state] true)
        original (measure/fin-check-evidence env)
        generated (str check-owner ".check._f")
        helper (reference env generated)
        decls (LinkedHashMap. ^LinkedHashMap (:by-name env))]
    (is (= "conditional_construction" (:kind original)))
    (is (= ["Nat.brecOn" "Nat.rec" ["PProd" 0]]
           ((juxt :recursor :kernel_recursor :recursive_projection) original)))
    (is (every? (set (:checked_declarations original))
                (map #(str check-owner %) [".check._f" ".check.match_1" ".check.match_3" ".rec"])))
    ;; An existing expression pointer keeps the altered reference readable, but
    ;; no longer supplies the original check worker body.
    (.put decls (:key helper) (assoc-in helper [:fields 1] (nth (:base helper) 2)))
    (let [changed (measure/fin-check-evidence (assoc env :by-name decls))]
      (is (= "construction_obligation" (:kind changed)))
      (is (= [generated] (:unmatched_declarations changed))))
    (imports/verify! context)))

(deftest ^{:memory-gib 4 :heap-mib 1536} original-fin-check-retains-its-bound-and-supplied-successor-dictionary
  (lock/with-ancestor-or-shared-lock! (.resolve (testing/root) ".lake/BUILD.lock")
    #(fixture/with-compiler! check-bounded-fin!)))

(defn- decoder-tail-projection [env ref fields]
  (let [ref (query/local-reference env ref)
        decoder ^purelib.artifacts.typed.Decoder (:decoder ref)
        store (contracts/store ref)
        tail (reduce (fn [term field] [:projection "PProd" field term]) [:bound 1] fields)
        _ (contracts/body-id ref)
        pointers (sort (for [[[kind pointer] term] (.-cache decoder)
                             :when (and (= "Expr" kind) (shapes/matches? store term [] tail))]
                         pointer))
        parts (.-parts decoder)
        [region offset [_ field _]] (b/ctor parts (first pointers) 11 3 8)]
    (is (= 1 field))
    [region (- offset 16)]))

(deftest ^{:kernel true :memory-gib 4 :heap-mib 1536} original-utf8-decoder-uses-four-original-list-tails
  (fixture/with-compiler!
    (fn [{:keys [root search]}]
      (let [module "Init.Data.String.Basic"
            decoder "String.Internal.utf8DecodeList"
            minor (str decoder "._f")
            context (imports/context search)
            env (imports/environment context [module] true)
            findings (fn [env name]
                       (constructions/findings env [{:module module :name (:key (reference env name))}]
                                               [(measure/reader env)]))
            by-rule (fn [rule findings] (some #(when (= rule (:rule %)) %) findings))
            spine (partial by-rule "string-utf8-list-structural-spine-v1")
            storage (partial by-rule "string-utf8-original-byte-list-v1")
            fuel (partial by-rule "natural-measure-fuel-logical-v1")
            rows (findings env "String.Pos.Raw.get")
            hit (spine rows)]
        (is (= "conditional_construction" (:kind hit)))
        (is (= ["String.Pos.Raw.get" "String.toList" decoder] (:dependency_path hit)))
        (is (= ["List.brecOn" "List.rec"] ((juxt :recursor :kernel_recursor) hit)))
        (is (= [[0] [1 0] [1 1 0] [1 1 1 0]] (:recursive_tail_projections hit)))
        (is (= ["String.toByteArray" "ByteArray.data" "Array.toList"]
               (:retained_input (storage rows))))
        (is (= "WellFounded.Nat.fix" (:name (fuel rows))))
        (is (some #{"Nat.bitwise._unary"} (:dependency_path (fuel rows))))
        (is (false? (:combined_certification hit)))
        (let [decoder-env (imports/environment (imports/context search) ["Init.Data.String.Decode"] true)]
          (is (= "conditional_construction" (:kind (spine (findings decoder-env decoder)))))
          (imports/verify! (:context decoder-env)))
        (let [[region offset] (decoder-tail-projection env (reference env minor) [1 1 1 0])]
          (with-changed-region! root search "utf8-tail-projection" region offset 3
            (fn [mutated]
              (let [invalid (findings (imports/environment mutated [module] true) "String.Pos.Raw.get")
                    issue (spine invalid)]
                (is (= "construction_obligation" (:kind issue)))
                (is (= [minor] (:unmatched_declarations issue)))
                (is (= (storage rows) (storage invalid)))
                (is (= (fuel rows) (fuel invalid)))))))
        (imports/verify! context)))))

(defn- bitwise-callback-change [env]
  (let [land (reference env "Nat.land")
        lor (reference env "Nat.lor")
        parts (.-parts ^purelib.artifacts.typed.Decoder (:decoder land))
        application #(b/ctor parts (nth (:fields %) 1) 5 2 8)
        [region offset _] (application land)
        [_ _ [_ or-callback]] (application lor)]
    [region (- offset 8) or-callback]))

(defn- bitwise-halving-change [env]
  (let [ref (query/local-reference env (reference env "Nat.bitwise._unary"))
        decoder ^purelib.artifacts.typed.Decoder (:decoder ref)
        store (contracts/store ref)
        _ (contracts/body-id ref)
        natural [:app "Nat" [] []]
        zero [:zero]
        half [:app "HDiv.hDiv" [zero zero zero]
              [natural natural natural [:app "instHDiv" [zero] [natural [:app "Nat.instDiv" [] []]]]
               [:bound 4] (shapes/nat-numeral 2)]]
        pointer (fn [schema]
                  (first (sort (for [[[kind ptr] term] (.-cache decoder)
                                     :when (and (= "Expr" kind) (shapes/matches? store term [] schema))]
                                 ptr))))
        parts (.-parts decoder)
        [region offset _] (b/ctor parts (pointer half) 5 2 8)]
    [region (- offset 8) (pointer (shapes/nat-numeral 1))]))

(deftest ^{:kernel true :memory-gib 4 :heap-mib 1536} original-land-uses-the-guarded-two-halves-and-bool-and
  (fixture/with-compiler!
    (fn [{:keys [root search]}]
      (let [module "Init.Data.Nat.Bitwise.Basic"
            context (imports/context search)
            env (imports/environment context [module] true)
            findings (fn [env name]
                       (constructions/findings env [{:module module :name (:key (reference env name))}]
                                               [(measure/reader env)]))
            by-rule (fn [rule findings] (some #(when (= rule (:rule %)) %) findings))
            land (partial by-rule "natural-measure-bitwise-and-logical-v1")
            fuel (partial by-rule "natural-measure-fuel-logical-v1")
            rows (findings env "Nat.land")
            hit (land rows)
            generic (findings env "Nat.bitwise")]
        (is (= "conditional_construction" (:kind hit)))
        (is (= ["Nat.land"] (:dependency_path hit)))
        (is (= ["n = 0" "m = 0"] (:zero_guards hit)))
        (is (= ["n / 2" "m / 2"] (:recursive_request hit)))
        (is (= 1 (:maximum_recursive_requests_per_step hit)))
        (is (= "Bool.and" (:callback hit)))
        (is (= ["Nat.bitwise_rec_lemma" "Nat.div_lt_self" "Nat.zero_lt_of_ne_zero" "Nat.lt_succ_self"]
               (:decrease_proof hit)))
        (is (false? (:combined_certification hit)))
        (is (nil? (land generic)))
        (is (= ["Nat.bitwise" "Nat.bitwise._unary" "WellFounded.Nat.fix"] (:dependency_path (fuel generic))))
        (is (some #{"terminating measure and finite-request step"} (:pending_contracts (fuel generic))))
        (doseq [[label changed [region offset replacement]]
                [["land-callback" "Nat.land" (bitwise-callback-change env)]
                 ["bitwise-divisor" "Nat.bitwise._unary" (bitwise-halving-change env)]]]
          (with-changed-region! root search label region offset replacement
            (fn [mutated]
              (let [invalid (findings (imports/environment mutated [module] true) "Nat.land")
                    issue (land invalid)]
                (is (= "construction_obligation" (:kind issue)) label)
                (is (= [changed] (:unmatched_declarations issue)) label)
                (is (= (fuel rows) (fuel invalid)) label)))))
        (imports/verify! context)))))

(defn- utf8-continuation-order-change [env]
  (let [ref (query/local-reference env (reference env "String.Internal.utf8DecodeList.match_8"))
        decoder ^purelib.artifacts.typed.Decoder (:decoder ref)
        store (contracts/store ref)
        _ (contracts/body-id ref)
        branch (reduce (fn [callee index] [:apply callee [:bound index]]) [:bound 7] [5 3 1 0])
        pointers (sort (for [[[kind pointer] term] (.-cache decoder)
                             :when (and (= "Expr" kind) (shapes/matches? store term [] branch))]
                         pointer))
        parts (.-parts decoder)
        application #(b/ctor parts % 5 2 8)
        [_ _ [with-third _]] (application (first pointers))
        [_ _ [with-second _]] (application with-third)
        [_ _ [with-first second-byte]] (application with-second)
        [region offset _] (application with-first)]
    [region (- offset 8) second-byte]))

(defn- utf8-empty-list-tag-change [env]
  (let [ref (reference env "List.ctorIdx")
        parts (.-parts ^purelib.artifacts.typed.Decoder (:decoder ref))
        peel #(get-in (b/ctor parts % 6 3 9) [2 2])
        application #(b/ctor parts % 5 2 8)
        [_ _ [with-nil other]] (application (peel (peel (nth (:fields ref) 1))))
        [region offset _] (application with-nil)]
    [region (- offset 8) (peel (peel other))]))

(deftest ^{:kernel true :memory-gib 4 :heap-mib 1536} original-utf8-continuation-dispatch-keeps-byte-order-and-partial-suffix
  (fixture/with-compiler!
    (fn [{:keys [root search]}]
      (let [module "Init.Data.String.Decode"
            decoder "String.Internal.utf8DecodeList"
            context (imports/context search)
            env (imports/environment context [module] true)
            findings (fn [env]
                       (constructions/findings env [{:module module :name (:key (reference env decoder))}]
                                               [(measure/reader env)]))
            by-rule (fn [rule rows] (some #(when (= rule (:rule %)) %) rows))
            dispatch (partial by-rule "string-utf8-continuation-dispatch-v1")
            spine (partial by-rule "string-utf8-list-structural-spine-v1")
            land (partial by-rule "natural-measure-bitwise-and-logical-v1")
            rows (findings env)
            observed (dispatch rows)]
        (is (= "conditional_construction" (:kind observed)))
        (is (= [decoder] (:dependency_path observed)))
        (is (= "List.rec" (:recursor observed)))
        (is (= [1 2 3] (:matched_continuation_lengths observed)))
        (is (= ["Nat.ne_of_beq_eq_false" "Nat.land" "Nat.shiftRight"] (:empty_list_mask_proof observed)))
        (is (false? (:combined_certification observed)))
        (doseq [[label altered [region offset replacement]]
                [["continuation-order" (str decoder ".match_8") (utf8-continuation-order-change env)]
                 ["empty-list-tag" "List.ctorIdx" (utf8-empty-list-tag-change env)]]]
          (with-changed-region! root search label region offset replacement
            (fn [mutated]
              (let [invalid (findings (imports/environment mutated [module] true))
                    issue (dispatch invalid)]
                (is (= "construction_obligation" (:kind issue)) label)
                (is (= [altered] (:unmatched_declarations issue)) label)
                (is (= (spine rows) (spine invalid)) label)
                (is (= (land rows) (land invalid)) label)))))
        (imports/verify! context)))))

(defn- utf8-first-byte-constructor-change [env]
  (let [ref (reference env "ByteArray.utf8DecodeChar?.FirstByte")
        parts (.-parts ^purelib.artifacts.typed.Decoder (:decoder ref))
        [region offset [_ tail]] (b/ctor parts (nth (:fields ref) 4) 1 2 0)
        [_ _ [second-tag _]] (b/ctor parts tail 1 2 0)]
    [region (- offset 16) second-tag]))

(defn- utf8-first-byte-handler-change [env]
  (let [ref (reference env "ByteArray.utf8DecodeChar?.FirstByte.casesOn")
        parts (.-parts ^purelib.artifacts.typed.Decoder (:decoder ref))
        peel #(get-in (b/ctor parts % 6 3 9) [2 2])
        application #(b/ctor parts % 5 2 8)
        body (nth (iterate peel (nth (:fields ref) 1)) 7)
        [_ _ [recursor-with-handlers _]] (application body)
        [region offset [recursor-with-prefix _]] (application recursor-with-handlers)
        [_ _ [_ previous-handler]] (application recursor-with-prefix)]
    [region (- offset 8) previous-handler]))

(defn- utf8-option-major-change [env]
  (let [ref (reference env "Option.casesOn")
        parts (.-parts ^purelib.artifacts.typed.Decoder (:decoder ref))
        peel #(get-in (b/ctor parts % 6 3 9) [2 2])
        application #(b/ctor parts % 5 2 8)
        body (nth (iterate peel (nth (:fields ref) 1)) 5)
        [region offset [with-some _]] (application body)
        [_ _ [with-none _]] (application with-some)
        [_ _ [_ none-branch]] (application with-none)]
    [region (- offset 8) none-branch]))

(deftest ^{:kernel true :memory-gib 4 :heap-mib 1536} original-utf8-dispatch-uses-the-original-tag-and-assembled-scalar
  (fixture/with-compiler!
    (fn [{:keys [root search]}]
      (let [module "Init.Data.String.Basic"
            decoder "String.Internal.utf8DecodeList"
            first-byte "ByteArray.utf8DecodeChar?.FirstByte"
            context (imports/context search)
            env (imports/environment context [module] true)
            findings (fn [env]
                       (constructions/findings env [{:module module :name (:key (reference env "String.toList"))}]
                                               [(measure/reader env)]))
            by-rule (fn [rule rows] (some #(when (= rule (:rule %)) %) rows))
            dispatch (partial by-rule "string-utf8-entry-tag-and-scalar-dispatch-v1")
            continuation (partial by-rule "string-utf8-continuation-dispatch-v1")
            rows (findings env)
            observed (dispatch rows)]
        (is (= "conditional_construction" (:kind observed)))
        (is (= ["String.toList" decoder] (:dependency_path observed)))
        (is (= ["invalid" "done" "oneMore" "twoMore" "threeMore"] (:first_byte_tags observed)))
        (is (every? (set (:checked_declarations observed))
                    [(str decoder ".match_10") (str decoder ".match_1") (str first-byte ".rec") "Option.rec"]))
        (is (false? (:combined_certification observed)))
        (doseq [[label altered [region offset replacement]]
                [["first-byte-constructor" first-byte (utf8-first-byte-constructor-change env)]
                 ["first-byte-handler" (str first-byte ".casesOn") (utf8-first-byte-handler-change env)]
                 ["option-major" "Option.casesOn" (utf8-option-major-change env)]]]
          (with-changed-region! root search label region offset replacement
            (fn [mutated]
              (let [invalid (findings (imports/environment mutated [module] true))
                    issue (dispatch invalid)]
                (is (= "construction_obligation" (:kind issue)) label)
                (is (= [altered] (:unmatched_declarations issue)) label)
                (is (= (continuation rows) (continuation invalid)) label)))))
        (imports/verify! context)))))

(defn- utf8-widened-payload-change [env]
  (let [ref (reference env "UInt8.toUInt32")
        parts (.-parts ^purelib.artifacts.typed.Decoder (:decoder ref))
        peel #(get-in (b/ctor parts % 6 3 9) [2 2])
        application #(b/ctor parts % 5 2 8)
        [_ _ [_ bits]] (application (peel (nth (:fields ref) 1)))
        [_ _ [_ bounded]] (application bits)
        [_ _ [with-payload _]] (application bounded)
        [region offset [with-capacity _]] (application with-payload)
        [_ _ [_ capacity]] (application with-capacity)]
    [region (- offset 8) capacity]))

(defn- utf8-validity-limit-change [env]
  (let [ref (reference env "Nat.isValidChar")
        parts (.-parts ^purelib.artifacts.typed.Decoder (:decoder ref))
        peel #(get-in (b/ctor parts % 6 3 9) [2 2])
        application #(b/ctor parts % 5 2 8)
        [_ _ [with-below above]] (application (peel (nth (:fields ref) 1)))
        [_ _ [_ below]] (application with-below)
        [region offset _] (application below)
        [_ _ [with-lower-bound _]] (application above)
        [_ _ [_ lower-bound]] (application with-lower-bound)
        [_ _ [threshold-comparison _]] (application lower-bound)
        [_ _ [_ threshold]] (application threshold-comparison)]
    [region (- offset 8) threshold]))

(deftest ^{:kernel true :memory-gib 4 :heap-mib 1536} original-utf8-one-byte-scalar-retains-payload-and-validity
  (fixture/with-compiler!
    (fn [{:keys [root search]}]
      (let [module "Init.Data.String.Basic"
            assembler "ByteArray.utf8DecodeChar?.assemble₁"
            context (imports/context search)
            env (imports/environment context [module] true)
            findings (fn [env]
                       (constructions/findings env [{:module module :name (:key (reference env "String.toList"))}]
                                               [(measure/reader env)]))
            by-rule (fn [rule rows] (some #(when (= rule (:rule %)) %) rows))
            scalar (partial by-rule "string-utf8-one-byte-scalar-v1")
            dispatch (partial by-rule "string-utf8-entry-tag-and-scalar-dispatch-v1")
            rows (findings env)
            observed (scalar rows)]
        (is (= "conditional_construction" (:kind observed)))
        (is (= ["String.toList" "String.Internal.utf8DecodeList" "String.Internal.utf8DecodeList._f" assembler]
               (:dependency_path observed)))
        (is (= "UInt8.toNat_toUInt32" (:payload_preservation observed)))
        (is (= (str assembler "._proof_1") (:validity_proof observed)))
        (is (every? (set (:checked_declarations observed)) ["Char.mk" "Char.valid" "BitVec.toNat" "Fin.isLt"]))
        (is (false? (:combined_certification observed)))
        (doseq [[label altered [region offset replacement]]
                [["widened-payload" "UInt8.toUInt32" (utf8-widened-payload-change env)]
                 ["scalar-validity-limit" "Nat.isValidChar" (utf8-validity-limit-change env)]]]
          (with-changed-region! root search label region offset replacement
            (fn [mutated]
              (let [invalid (findings (imports/environment mutated [module] true))
                    issue (scalar invalid)]
                (is (= "construction_obligation" (:kind issue)) label)
                (is (= [altered] (:unmatched_declarations issue)) label)
                (is (= (dispatch rows) (dispatch invalid)) label)))))
        (imports/verify! context)))))

(defn- utf8-two-byte-mask-change [env assembler]
  (let [ref (reference env (str assembler "Unchecked"))
        parts (.-parts ^purelib.artifacts.typed.Decoder (:decoder ref))
        peel #(get-in (b/ctor parts % 6 3 9) [2 2])
        [_ _ [_ _ leading rest]] (b/ctor parts (peel (peel (nth (:fields ref) 1))) 8 4 9)
        [_ _ [_ _ continuation _]] (b/ctor parts rest 8 4 9)
        [region offset _] (b/ctor parts leading 5 2 8)
        [_ _ [_ replacement]] (b/ctor parts continuation 5 2 8)]
    [region (- offset 8) replacement]))

(defn- utf8-two-byte-guard-change [env assembler]
  (let [ref (reference env assembler)
        parts (.-parts ^purelib.artifacts.typed.Decoder (:decoder ref))
        peel #(get-in (b/ctor parts % 6 3 9) [2 2])
        application #(b/ctor parts % 5 2 8)
        [_ _ [_ accepted]] (application (peel (peel (nth (:fields ref) 1))))
        [_ _ [_ _ _ guarded]] (b/ctor parts accepted 8 4 9)
        [_ _ [checked _]] (application guarded)
        [_ _ [decided _]] (application checked)
        [_ _ [predicate _]] (application decided)
        [_ _ [_ less]] (application predicate)
        [region offset [compared _]] (application less)
        [_ _ [_ replacement]] (application compared)]
    [region (- offset 8) replacement]))

(defn- utf8-two-byte-dispatch-change [env step assembler]
  (let [ref (query/local-reference env (reference env step))
        decoder ^purelib.artifacts.typed.Decoder (:decoder ref)
        store (contracts/store ref)
        _ (contracts/body-id ref)
        call [:app assembler [] [[:bound 6] [:bound 2]]]
        pointers (sort (for [[[kind pointer] term] (.-cache decoder)
                             :when (and (= "Expr" kind) (shapes/matches? store term [] call))]
                         pointer))
        parts (.-parts decoder)
        [region offset [leading _]] (b/ctor parts (first pointers) 5 2 8)
        [_ _ [_ replacement]] (b/ctor parts leading 5 2 8)]
    [region (- offset 8) replacement]))

(deftest ^{:kernel true :memory-gib 4 :heap-mib 1536} original-utf8-two-byte-scalar-keeps-its-original-bytes-and-guards
  (fixture/with-compiler!
    (fn [{:keys [root search]}]
      (let [module "Init.Data.String.Basic"
            assembler "ByteArray.utf8DecodeChar?.assemble₂"
            step "String.Internal.utf8DecodeList._f"
            context (imports/context search)
            env (imports/environment context [module] true)
            findings (fn [env]
                       (constructions/findings env [{:module module :name (:key (reference env "String.toList"))}]
                                               [(measure/reader env)]))
            for-rule (fn [rule rows] (some #(when (= rule (:rule %)) %) rows))
            two-bytes (partial for-rule "string-utf8-two-byte-scalar-v1")
            ascii (partial for-rule "string-utf8-one-byte-scalar-v1")
            rows (findings env)
            observed (two-bytes rows)]
        (is (= "conditional_construction" (:kind observed)))
        (is (= ["String.toList" "String.Internal.utf8DecodeList"] (:dependency_path observed)))
        (is (= assembler (:assembler observed)))
        (is (= "(second & 192) = 128" (:continuation_test observed)))
        (is (= 128 (:overlong_limit observed)))
        (is (= ["String.Internal.utf8DecodeList" step "String.Internal.utf8DecodeList.match_3"
                "String.Internal.utf8DecodeList.match_1"] (:dispatch observed)))
        (is (= (str assembler "._proof_1") (:validity_proof observed)))
        (is (every? (set (:checked_declarations observed))
                    [(str assembler "Unchecked") "UInt8.isUTF8ContinuationByte" "Char.valid" "UInt8.toNat_toUInt32"]))
        (is (false? (:combined_certification observed)))
        (doseq [[label altered [region offset replacement]]
                [["two-byte-leading-mask" (str assembler "Unchecked") (utf8-two-byte-mask-change env assembler)]
                 ["two-byte-overlong-guard" assembler (utf8-two-byte-guard-change env assembler)]
                 ["two-byte-original-continuation" step (utf8-two-byte-dispatch-change env step assembler)]]]
          (with-changed-region! root search label region offset replacement
            (fn [mutated]
              (let [invalid (findings (imports/environment mutated [module] true))
                    issue (two-bytes invalid)]
                (is (= "construction_obligation" (:kind issue)) label)
                (is (= [altered] (:unmatched_declarations issue)) label)
                (is (= (ascii rows) (ascii invalid)) label)))))
        (imports/verify! context)))))

(defn- utf8-application-arguments [application term arity]
  (loop [term term remaining arity collected ()]
    (if (zero? remaining) (vec collected)
      (let [[_ _ [before arg]] (application term)]
        (recur before (dec remaining) (conj collected arg))))))

(defn- utf8-indexed-dispatch-mutations [env decoder]
  (let [ref (reference env decoder)
        parts (.-parts ^purelib.artifacts.typed.Decoder (:decoder ref))
        peel #(get-in (b/ctor parts % 6 3 9) [2 2])
        application #(b/ctor parts % 5 2 8)
        arguments (partial utf8-application-arguments application)
        [_ entry-check _ entry-yes _] (arguments (peel (peel (nth (:fields ref) 1))) 5)
        [_ _ _ _ one-more _ _] (arguments (peel entry-yes) 7)
        [_ second-check _ second-yes _] (arguments (peel one-more) 5)
        [value-region value-offset [with-leading _]] (application (peel second-yes))
        [_ _ [_ original-leading]] (application with-leading)
        [_ _ [guard-prefix _]] (application second-check)
        [guard-region guard-offset _] (application guard-prefix)
        [_ _ original-index _] (arguments entry-check 4)]
    [["indexed-repeated-leading-byte" decoder [value-region (- value-offset 8) original-leading]]
     ["indexed-weaker-continuation-guard" decoder [guard-region (- guard-offset 8) original-index]]]))

(defn- utf8-indexed-storage-change [env]
  (let [ref (reference env "Array.getInternal")
        parts (.-parts ^purelib.artifacts.typed.Decoder (:decoder ref))
        peel #(get-in (b/ctor parts % 6 3 9) [2 2])
        application #(b/ctor parts % 5 2 8)
        [_ _ [_ position]] (application (nth (iterate peel (nth (:fields ref) 1)) 4))
        [_ _ [with-index _]] (application position)
        [region offset [with-length _]] (application with-index)
        [_ _ [_ length]] (application with-length)]
    [region (- offset 8) length]))

(deftest ^{:kernel true :memory-gib 4 :heap-mib 1536} original-utf8-indexed-two-byte-dispatch-keeps-its-bounds-and-operands
  (fixture/with-compiler!
    (fn [{:keys [root search]}]
      (let [module "Init.Data.String.Basic"
            decoder "ByteArray.utf8DecodeChar?"
            assembler "ByteArray.utf8DecodeChar?.assemble₂"
            context (imports/context search)
            env (imports/environment context [module] true)
            findings (fn [env root]
                       (constructions/findings env [{:module module :name (:key (reference env root))}]
                                               [(measure/reader env)]))
            by-rule (fn [rule rows] (some #(when (= rule (:rule %)) %) rows))
            indexed (partial by-rule "byte-array-utf8-two-byte-indexed-dispatch-v1")
            char-list (partial by-rule "string-utf8-two-byte-scalar-v1")
            indexed-rows (findings env decoder)
            list-rows (findings env "String.toList")
            observed (indexed indexed-rows)]
        (is (= "conditional_construction" (:kind observed)))
        (is (= [decoder] (:dependency_path observed)))
        (is (= [{:index "i" :bound "i < bytes.size"} {:index "i + 1" :bound "i + 1 < bytes.size"}]
               (:reads observed)))
        (is (= (str assembler "._proof_1") (:validity_proof observed)))
        (is (= "Option Char" (:result_carrier observed)))
        (is (= 2 (:encoding_width observed)))
        (is (every? (set (:checked_declarations observed))
                    ["ByteArray.get" "ByteArray.size" "GetElem.getElem" "Array.getInternal"]))
        (is (false? (:combined_certification observed)))
        (is (nil? (char-list indexed-rows)))
        (is (nil? (indexed list-rows)))
        (doseq [[label altered [region offset replacement]]
                (conj (utf8-indexed-dispatch-mutations env decoder)
                      ["indexed-original-storage" "Array.getInternal" (utf8-indexed-storage-change env)])]
          (with-changed-region! root search label region offset replacement
            (fn [mutated]
              (let [candidate (imports/environment mutated [module] true)
                    issue (indexed (findings candidate decoder))]
                (is (= "construction_obligation" (:kind issue)) label)
                (is (= [altered] (:unmatched_declarations issue)) label)
                (is (= (char-list list-rows) (char-list (findings candidate "String.toList"))) label)))))
        (let [step "String.Internal.utf8DecodeList._f"
              [region offset original-leading] (utf8-two-byte-dispatch-change env step assembler)]
          (with-changed-region! root search "indexed-independent-list-dispatch" region offset original-leading
            (fn [mutated]
              (let [candidate (imports/environment mutated [module] true)]
                (is (= observed (indexed (findings candidate decoder))))
                (is (= [step] (:unmatched_declarations (char-list (findings candidate "String.toList")))))))))
        (imports/verify! context)))))

(defn- utf8-three-byte-guard-mutations [env assembler]
  (let [ref (reference env assembler)
        parts (.-parts ^purelib.artifacts.typed.Decoder (:decoder ref))
        peel #(get-in (b/ctor parts % 6 3 9) [2 2])
        application #(b/ctor parts % 5 2 8)
        arguments (partial utf8-application-arguments application)
        [_ continuation _ _ accepted] (arguments (nth (iterate peel (nth (:fields ref) 1)) 3) 5)
        [_ invalid _] (arguments continuation 3)
        [third-region third-offset [_ _]] (application invalid)
        [wrong-continuation _] (arguments invalid 2)
        [_ _ [_ _ _ guarded]] (b/ctor parts accepted 8 4 9)
        [_ shortest _ _ long-enough] (arguments guarded 5)
        [shortest-region shortest-offset _] (application shortest)
        [_ surrogate _ _ _] (arguments long-enough 5)
        [lower upper] (arguments surrogate 2)
        [_ _ lower-limit _] (arguments lower 4)
        [upper-region upper-offset _] (application upper)]
    [["repeat-second-continuation-test" third-region (- third-offset 8) wrong-continuation]
     ["alter-three-byte-shortest-guard" shortest-region (- shortest-offset 8) lower-limit]
     ["narrow-three-byte-surrogate-interval" upper-region (- upper-offset 8) lower-limit]]))

(deftest ^{:kernel true :memory-gib 4 :heap-mib 1536} original-utf8-three-byte-checks-continuations-and-surrogates
  (fixture/with-compiler!
    (fn [{:keys [root search]}]
      (let [module "Init.Data.String.Basic"
            assembler "ByteArray.utf8DecodeChar?.assemble₃"
            decoder "String.Internal.utf8DecodeList"
            step (str decoder "._f")
            context (imports/context search)
            env (imports/environment context [module] true)
            findings (fn [env]
                       (constructions/findings env [{:module module :name (:key (reference env "String.toList"))}]
                                               [(measure/reader env)]))
            by-rule (fn [rule rows] (some #(when (= rule (:rule %)) %) rows))
            three (partial by-rule "string-utf8-three-byte-scalar-v1")
            two (partial by-rule "string-utf8-two-byte-scalar-v1")
            rows (findings env)
            observed (three rows)]
        (is (= "conditional_construction" (:kind observed)))
        (is (= ["String.toList" decoder] (:dependency_path observed)))
        (is (= ["(second & 192) = 128" "(third & 192) = 128"] (:continuation_tests observed)))
        (is (= 2048 (:overlong_limit observed)))
        (is (= [55296 57343] (:surrogate_range observed)))
        (is (= assembler (:assembler observed)))
        (is (= [decoder step (str decoder ".match_6") (str decoder ".match_1")] (:dispatch observed)))
        (is (= (str assembler "._proof_1") (:validity_proof observed)))
        (is (every? (set (:checked_declarations observed))
                    [(str assembler "Unchecked") "Char.valid" "UInt32.decLe" "instDecidableAnd"]))
        (is (false? (:combined_certification observed)))
        (doseq [[label region offset replacement] (utf8-three-byte-guard-mutations env assembler)]
          (with-changed-region! root search label region offset replacement
            (fn [mutated]
              (let [invalid (findings (imports/environment mutated [module] true))
                    issue (three invalid)]
                (is (= "construction_obligation" (:kind issue)) label)
                (is (= [assembler] (:unmatched_declarations issue)) label)
                (is (= (two rows) (two invalid)) label)))))
        (let [[region offset] (decoder-tail-projection env (reference env step) [1 1 0])]
          (with-changed-region! root search "alter-three-byte-original-tail" region offset 3
            (fn [mutated]
              (let [issue (three (findings (imports/environment mutated [module] true)))]
                (is (= "construction_obligation" (:kind issue)))
                (is (= [step] (:unmatched_declarations issue)))))))
        (imports/verify! context)))))

(defn- utf8-four-byte-guard-mutations [env assembler]
  (let [ref (reference env assembler)
        parts (.-parts ^purelib.artifacts.typed.Decoder (:decoder ref))
        peel #(get-in (b/ctor parts % 6 3 9) [2 2])
        application #(b/ctor parts % 5 2 8)
        arguments (partial utf8-application-arguments application)
        [_ continuation _ _ accepted] (arguments (nth (iterate peel (nth (:fields ref) 1)) 4) 5)
        [_ invalid _] (arguments continuation 3)
        [fourth-region fourth-offset [first-two _]] (application invalid)
        [_ _ [_ repeat-third]] (application first-two)
        [_ _ [_ _ _ guarded]] (b/ctor parts accepted 8 4 9)
        [_ shortest _ _ large-enough] (arguments guarded 5)
        [min-region min-offset [_ minimum]] (application shortest)
        [_ largest _ _ ordinary] (arguments (peel large-enough) 5)
        [_ _ [with-maximum _]] (application largest)
        [max-region max-offset [_ maximum]] (application with-maximum)
        [_ _ [_ char]] (application (peel ordinary))
        [_ _ [_ validity]] (application char)
        [proof-region proof-offset [proof-prefix _]] (application validity)
        [_ _ [_ replaced-maximum-witness]] (application proof-prefix)]
    [["repeat-third-continuation-test" fourth-region (- fourth-offset 8) repeat-third [assembler]]
     ["alter-four-byte-shortest-guard" min-region (- min-offset 8) maximum [assembler]]
     ["alter-four-byte-maximum-guard" max-region (- max-offset 8) minimum [assembler (str assembler "._proof_1")]]
     ["alter-four-byte-validity-bound" proof-region (- proof-offset 8) replaced-maximum-witness [assembler]]]))

(deftest ^{:kernel true :memory-gib 4 :heap-mib 1536} original-utf8-four-byte-scalar-keeps-continuations-and-bounds
  (fixture/with-compiler!
    (fn [{:keys [root search]}]
      (let [module "Init.Data.String.Basic"
            assembler "ByteArray.utf8DecodeChar?.assemble₄"
            decoder "String.Internal.utf8DecodeList"
            step (str decoder "._f")
            context (imports/context search)
            env (imports/environment context [module] true)
            findings (fn [env]
                       (constructions/findings env [{:module module :name (:key (reference env "String.toList"))}]
                                               [(measure/reader env)]))
            by-rule (fn [rule rows] (some #(when (= rule (:rule %)) %) rows))
            four (partial by-rule "string-utf8-four-byte-scalar-v1")
            three (partial by-rule "string-utf8-three-byte-scalar-v1")
            rows (findings env)
            observed (four rows)]
        (is (= "conditional_construction" (:kind observed)))
        (is (= ["String.toList" decoder] (:dependency_path observed)))
        (is (= ["(second & 192) = 128" "(third & 192) = 128" "(fourth & 192) = 128"]
               (:continuation_tests observed)))
        (is (= 65536 (:overlong_limit observed)))
        (is (= 1114111 (:maximum_scalar observed)))
        (is (= assembler (:assembler observed)))
        (is (= [decoder step (str decoder ".match_8") (str decoder ".match_1")] (:dispatch observed)))
        (is (= (str assembler "._proof_1") (:validity_proof observed)))
        (is (every? (set (:checked_declarations observed))
                    [(str assembler "Unchecked") "Char.valid" "UInt32.decLt" "dite"]))
        (is (false? (:combined_certification observed)))
        (doseq [[label region offset replacement altered] (utf8-four-byte-guard-mutations env assembler)]
          (with-changed-region! root search label region offset replacement
            (fn [mutated]
              (let [invalid (findings (imports/environment mutated [module] true))
                    issue (four invalid)]
                (is (= "construction_obligation" (:kind issue)) label)
                (is (= altered (:unmatched_declarations issue)) label)
                (is (= (three rows) (three invalid)) label)))))
        (let [[region offset] (decoder-tail-projection env (reference env step) [1 1 1 0])]
          (with-changed-region! root search "alter-four-byte-original-tail" region offset 3
            (fn [mutated]
              (let [issue (four (findings (imports/environment mutated [module] true)))]
                (is (= "construction_obligation" (:kind issue)))
                (is (= [step] (:unmatched_declarations issue)))))))
        (imports/verify! context)))))

(defn- utf8-wide-indexed-mutations [env decoder]
  (let [ref (reference env decoder)
        parts (.-parts ^purelib.artifacts.typed.Decoder (:decoder ref))
        peel #(get-in (b/ctor parts % 6 3 9) [2 2])
        application #(b/ctor parts % 5 2 8)
        arguments (partial utf8-application-arguments application)
        [_ _ _ inside _] (arguments (peel (peel (nth (:fields ref) 1))) 5)
        arms (arguments (peel inside) 7)
        read-assembly (fn [width]
                        (let [[_ _ _ complete _] (arguments (peel (nth arms (+ width 2))) 5)]
                          (peel complete)))
        mutate-repeat (fn [width]
                        (let [[region offset [preceding _]] (application (read-assembly width))
                              [_ _ [_ replacement]] (application preceding)]
                          [(str "indexed-" width "-repeated-continuation") region (- offset 8) replacement]))
        transport (fn [assembly width position]
                    (let [reads (arguments assembly width)
                          bound (last (arguments (nth reads position) 8))]
                      (nth (arguments bound 5) 3)))
        first-three-transport (transport (read-assembly 3) 3 1)
        first-four-transport (transport (read-assembly 4) 4 1)
        [region-three offset-three [_ gap-three]] (application first-three-transport)
        [region-four offset-four [_ gap-four]] (application first-four-transport)]
    [(mutate-repeat 3)
     (mutate-repeat 4)
     ["indexed-three-bad-bound-transport" region-three (- offset-three 8) gap-four]
     ["indexed-four-bad-bound-transport" region-four (- offset-four 8) gap-three]]))

(deftest ^{:kernel true :memory-gib 4 :heap-mib 1536} original-utf8-wide-indexed-dispatch-keeps-original-reads
  (fixture/with-compiler!
    (fn [{:keys [root search]}]
      (let [module "Init.Data.String.Basic"
            decoder "ByteArray.utf8DecodeChar?"
            context (imports/context search)
            env (imports/environment context [module] true)
            findings (fn [env]
                       (constructions/findings env [{:module module :name (:key (reference env decoder))}]
                                               [(measure/reader env)]))
            by-rule (fn [rule rows] (some #(when (= rule (:rule %)) %) rows))
            three (partial by-rule "byte-array-utf8-three-byte-indexed-dispatch-v1")
            four (partial by-rule "byte-array-utf8-four-byte-indexed-dispatch-v1")
            assembled-three "ByteArray.utf8DecodeChar?.assemble₃"
            assembled-four "ByteArray.utf8DecodeChar?.assemble₄"
            rows (findings env)
            reads [{:index "i" :bound "i < bytes.size"}
                   {:index "i + 1" :bound "i + 1 < bytes.size"}
                   {:index "i + 2" :bound "i + 2 < bytes.size"}
                   {:index "i + 3" :bound "i + 3 < bytes.size"}]
            from (fn [index guard gap]
                   {:index index :from_guard guard :added gap
                    :proof_calls ["Nat.le_add_right" "Nat.lt_of_le_of_lt"]})]
        (is (= (subvec reads 0 3) (:reads (three rows))))
        (is (= reads (:reads (four rows))))
        (is (= [(from "i + 1" "i + 2 < bytes.size" 1)] (:transported_bounds (three rows))))
        (is (= [(from "i + 1" "i + 3 < bytes.size" 2) (from "i + 2" "i + 3 < bytes.size" 1)]
               (:transported_bounds (four rows))))
        (doseq [[select-width width assembler] [[three 3 assembled-three] [four 4 assembled-four]]
                :let [observed (select-width rows)]]
          (is (= "conditional_construction" (:kind observed)))
          (is (= [decoder] (:dependency_path observed)))
          (is (= (str assembler "._proof_1") (:validity_proof observed)))
          (is (= width (:encoding_width observed)))
          (is (= "Option.none" (:truncated_result observed)))
          (is (every? (set (:checked_declarations observed))
                      ["Array.getInternal" "Nat.lt_of_le_of_lt" "Nat.le_add_right"]))
          (is (false? (:combined_certification observed))))
        (doseq [[label region offset replacement] (utf8-wide-indexed-mutations env decoder)]
          (with-changed-region! root search label region offset replacement
            (fn [mutated]
              (let [invalid (findings (imports/environment mutated [module] true))]
                (doseq [select-width [three four]
                        :let [issue (select-width invalid)]]
                  (is (= "construction_obligation" (:kind issue)) label)
                  (is (= [decoder] (:unmatched_declarations issue)) label))))))
        (doseq [[select-width other assembler [label region offset replacement]]
                [[three four assembled-three (first (utf8-three-byte-guard-mutations env assembled-three))]
                 [four three assembled-four (first (utf8-four-byte-guard-mutations env assembled-four))]]]
          (with-changed-region! root search (str "indexed-malformed-" label) region offset replacement
            (fn [mutated]
              (let [invalid (findings (imports/environment mutated [module] true))
                    issue (select-width invalid)]
                (is (= "construction_obligation" (:kind issue)) label)
                (is (= [assembler] (:unmatched_declarations issue)) label)
                (is (= (other rows) (other invalid)) label)))))
        (imports/verify! context)))))

(defn- raw-next-position-mutations [env]
  (let [successor "String.Pos.Raw.next"
        ref (reference env successor)
        get-ref (reference env "String.Pos.Raw.get")
        parts (.-parts ^purelib.artifacts.typed.Decoder (:decoder ref))
        peel #(get-in (b/ctor parts % 6 3 9) [2 2])
        application #(b/ctor parts % 5 2 8)
        arguments (partial utf8-application-arguments application)
        [_ start _] (arguments (nth (iterate peel (nth (:fields get-ref) 1)) 2) 3)
        body (nth (iterate peel (nth (:fields ref) 1)) 2)
        [_ _ [_ _ getter addition]] (b/ctor parts body 8 4 9)
        [getter-region getter-offset _] (application getter)
        [_ _ [plus-position _]] (application addition)
        [add-region add-offset _] (application plus-position)]
    [["raw-next-changed-getter-position" successor getter-region (- getter-offset 8) start]
     ["raw-next-changed-return-position" successor add-region (- add-offset 8) start]]))

(defn- raw-width-change [env]
  (let [ref (reference env "Char.utf8Size")
        parts (.-parts ^purelib.artifacts.typed.Decoder (:decoder ref))
        peel #(get-in (b/ctor parts % 6 3 9) [2 2])
        application #(b/ctor parts % 5 2 8)
        arguments (partial utf8-application-arguments application)
        [_ _ [_ _ _ widths]] (b/ctor parts (peel (nth (:fields ref) 1)) 8 4 9)
        [_ _ _ _ rest] (arguments widths 5)
        [_ _ _ _ last-choice] (arguments rest 5)
        [_ _ _ _ replace-with] (arguments last-choice 5)
        [_ _ [first-branch _]] (application widths)
        [region offset _] (application first-branch)]
    [region (- offset 8) replace-with]))

(defn- raw-end-offset-change [env]
  (let [ref (reference env "String.Pos.Raw.atEnd")
        parts (.-parts ^purelib.artifacts.typed.Decoder (:decoder ref))
        peel #(get-in (b/ctor parts % 6 3 9) [2 2])
        application #(b/ctor parts % 5 2 8)
        [_ _ [_ choose]] (application (peel (peel (nth (:fields ref) 1))))
        [_ _ [with-test _]] (application (peel (peel choose)))
        [_ _ [_ comparison]] (application with-test)
        [region offset [with-left _]] (application comparison)
        [_ _ [_ left]] (application with-left)]
    [region (- offset 8) left]))

(deftest ^{:kernel true :memory-gib 4 :heap-mib 1536} original-raw-next-retains-offset-and-positive-scalar-width
  (fixture/with-compiler!
    (fn [{:keys [root search]}]
      (let [module "Init.Data.String.Basic"
            successor "String.Pos.Raw.next"
            at-end "String.Pos.Raw.atEnd"
            context (imports/context search)
            env (imports/environment context [module] true)
            findings (fn [env root]
                       (constructions/findings env [{:module module :name (:key (reference env root))}]
                                               [(measure/reader env)]))
            by-rule (fn [rule rows] (some #(when (= rule (:rule %)) %) rows))
            next-evidence (partial by-rule "string-raw-next-scalar-width-v1")
            end-evidence (partial by-rule "string-raw-end-byte-size-v1")
            next-row (next-evidence (findings env successor))
            end-row (end-evidence (findings env at-end))
            [width-region width-offset width-replacement] (raw-width-change env)]
        (is (= "conditional_construction" (:kind next-row)))
        (is (= [successor] (:dependency_path next-row)))
        (is (= [1 2 3 4] (:scalar_widths next-row)))
        (is (every? (set (:checked_declarations next-row))
                    ["String.Pos.Raw.get" "Char.utf8Size" "String.instHAddRawChar" "String.Pos.Raw.byteIdx"]))
        (is (= "conditional_construction" (:kind end-row)))
        (is (= [at-end] (:dependency_path end-row)))
        (is (every? (set (:checked_declarations end-row)) ["String.utf8ByteSize" "String.Pos.Raw.byteIdx"]))
        (is (false? (:combined_certification next-row)))
        (doseq [[label altered region offset replacement]
                (conj (raw-next-position-mutations env)
                      ["raw-next-changed-scalar-width" "Char.utf8Size" width-region width-offset width-replacement])]
          (with-changed-region! root search label region offset replacement
            (fn [mutated]
              (let [candidate (imports/environment mutated [module] true)
                    issue (next-evidence (findings candidate successor))]
                (is (= "construction_obligation" (:kind issue)) label)
                (is (= [altered] (:unmatched_declarations issue)) label)
                (is (= end-row (end-evidence (findings candidate at-end))) label)))))
        (let [[region offset replacement] (raw-end-offset-change env)]
          (with-changed-region! root search "raw-end-changed-size-comparison" region offset replacement
            (fn [mutated]
              (let [candidate (imports/environment mutated [module] true)
                    issue (end-evidence (findings candidate at-end))]
                (is (= "construction_obligation" (:kind issue)))
                (is (= [at-end] (:unmatched_declarations issue)))
                (is (= next-row (next-evidence (findings candidate successor))))))))
        (imports/verify! context)))))
