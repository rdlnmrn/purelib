(ns purelib.artifacts.natural-measure.core
  "Core term DSL, record matching, and Nat/fuel family primitives for natural-measure admission."
  (:require [purelib.artifacts.child-enumeration :as enumeration]
            [purelib.artifacts.expression-shapes :as shapes]
            [purelib.artifacts.names :as names]
            [purelib.artifacts.structural-fields :as structural]
            [purelib.artifacts.typed :as t])
  (:import [java.util HashMap LinkedHashMap]))

(set! *warn-on-reflection* true)

(def fix "WellFounded.Nat.fix")

(def ^:private go (str fix ".go"))

(def ^:private zero-bound (str go "._proof_1"))

(def ^:private decrease (str fix "._proof_1"))

(def ^:private initial-bound (str fix "._proof_2"))

(def ^:private eager "WellFounded.Nat.eager")

(def ^:private eager-eq "WellFounded.Nat.eager_eq")

(def ^:private rule "natural-measure-fuel-logical-v1")

(def ^:private family-rule "natural-structural-family-v1")

(def family-declarations ["Nat" "Nat.zero" "Nat.succ" "Nat.rec"])

(def gcd-owner "Init.Data.Nat.Gcd")

(def gcd "Nat.gcd")

(def gcd-unary "Nat.gcd._unary")

(def gcd-decrease "_private.Init.Data.Nat.Gcd.0.Nat.gcd._unary._proof_1")

(def gcd-rule "natural-measure-gcd-logical-v1")

(def log2 "Nat.log2")

(def log2-rule "natural-fuel-log2-logical-v1")

(def protocol-owner "Purelib.Computation.Query.Computation")

(def protocol "Purelib.Computation.Query.Protocol")

(def iterate-name (str protocol ".iterate"))

(def query-list-name (str protocol ".queryList"))

(def iterate-rule "query-iterate-structural-spine-v1")

(def query-list-rule "query-list-structural-spine-v1")

(def json-parser-owner "Purelib.Data.Json.Parser")

(def json-parser-private (str "_private." json-parser-owner ".0.Purelib.Data.Json."))

(def json-parser-rule "json-parser-structural-fuel-v1")


(def zero [:zero])

(def one [:successor zero])

(def u [:parameter 0])

(def v [:parameter 1])

(def w [:parameter 2])

(defn app [name levels & args] [:app name levels args])

(defn constant [name] (app name []))

(def nat (constant "Nat"))

(def nat-zero (constant "Nat.zero"))

(defn succ [n] (app "Nat.succ" [] n))

(defn bind [tag bindings result]
  (reduce (fn [body [name type]] [tag name type body]) result (rseq bindings)))

(defn call [f & arguments]
  (reduce (fn [fn-term arg] [:apply fn-term arg]) [:variable f] arguments))

(defn variable [name] [:variable name])

(defn eq [type left right] (app "Eq" [one] type left right))

(defn lt [left right] (app "LT.lt" [zero] nat (constant "instLTNat") left right))

(defn arrow [from to] (bind :forall [[nil from]] to))


(def ^:private natural-less
  (bind :lambda [[:left nat] [:right nat]] (lt (variable :left) (variable :right))))


(defn measured-less [level carrier measure next current]
  (app "InvImage" [level one] carrier nat natural-less measure next current))


(defn- smaller [next current]
  (measured-less u (variable :carrier) (variable :measure) next current))


(defn- step-type []
  (bind :forall [[:step-input (variable :carrier)]]
        (arrow (bind :forall [[:callee (variable :carrier)]]
                     (arrow (smaller (variable :callee) (variable :step-input)) (call :motive (variable :callee))))
               (call :motive (variable :step-input)))))


(def ^:private measure-type (arrow (variable :carrier) nat))

(def ^:private carrier-and-measure [[:carrier [:sort u]] [:measure measure-type]])

(def ^:private operator-bindings
  [[:carrier [:sort u]] [:motive (arrow (variable :carrier) [:sort v])]
   [:measure measure-type] [:step (step-type)]])


(defn- fuel-result [fuel]
  (bind :forall [[:fuel-input (variable :carrier)]]
        (arrow (lt (call :measure (variable :fuel-input)) fuel)
               (call :motive (variable :fuel-input)))))


(defn- initial-fuel [value] (app eager [] (shapes/nat-add-one value)))


(defn- go-body [separate-zero-proof?]
  (let [carrier (variable :carrier)
        x (variable :input)
        y (variable :next)
        measure-x (call :measure x)
        previous (variable :pred)
        bound (variable :bound)
        empty-fuel (bind :lambda [[:input carrier] [:bound (lt measure-x nat-zero)]]
                         (app "False.elim" [v] (call :motive x)
                              (if separate-zero-proof?
                                (app zero-bound [u] carrier (variable :measure) x bound)
                                (app "Nat.not_succ_le_zero" [] measure-x bound))))
        next-fuel (bind :lambda [[:pred nat] [:ih (fuel-result previous)]
                                 [:input carrier] [:bound (lt measure-x (succ previous))]]
                        (call :step x
                              (bind :lambda [[:next carrier] [:smaller (smaller y x)]]
                                    (call :ih y (app decrease [u] carrier (variable :measure)
                                                     previous x bound y (variable :smaller))))))]
    (app "Nat.rec" [[:imax u v]]
         (bind :lambda [[:amount nat]] (fuel-result (variable :amount)))
         empty-fuel next-fuel (variable :fuel))))


(defn- eager-test [value]
  (let [compared (app "Nat.beq" [] value value) truth (constant "Bool.true")]
    [(eq (constant "Bool") compared truth) (app "instDecidableEqBool" [] compared truth)]))


(defn- initial-bound-proof [value]
  (let [plus (shapes/nat-add-one value) fuel (initial-fuel value)
        motive (bind :lambda [[:target nat] [nil (eq nat plus (variable :target))]]
                     (lt value (variable :target)))]
    (app "Eq.rec" [zero one] nat plus motive (app "Nat.lt_add_one" [] value) fuel
         (app "Eq.symm" [one] nat fuel plus (app eager-eq [] plus)))))


(defn- zero-bound-record []
  (let [input (variable :input)
        measure-input (call :measure input)
        args (into carrier-and-measure [[:input (variable :carrier)] [:bound (lt measure-input nat-zero)]])]
    [zero-bound 2 [] 1
     (bind :forall args (constant "False"))
     (bind :lambda args (app "Nat.not_succ_le_zero" [] measure-input (variable :bound)))]))


(defn- operator-records [separate-zero-proof?]
  (let [carrier (variable :carrier) measure (variable :measure) step (variable :step)
        x (variable :input) y (variable :next) previous (variable :pred)
        measure-x (call :measure x) measure-y (call :measure y)
        value (variable :value)
        [condition decision] (eager-test value)
        decrease-args (into carrier-and-measure
                            [[:pred nat] [:input carrier] [:bound (lt measure-x (succ previous))]
                             [:next carrier] [:smaller (smaller y x)]])
        initial-args (conj carrier-and-measure [:input carrier])]
    [[fix 1 [1] 2
      (bind :forall (conj operator-bindings [:input carrier]) (call :motive x))
      (bind :lambda (conj operator-bindings [:input carrier])
            (app go [u v] carrier (variable :motive) measure step (initial-fuel measure-x) x
                 (app initial-bound [u] carrier measure x)))]
     [go 1 [1] 2
      (bind :forall (conj operator-bindings [:fuel nat]) (fuel-result (variable :fuel)))
      (bind :lambda (conj operator-bindings [:fuel nat]) (go-body separate-zero-proof?))]
     [decrease 2 [] 1
      (bind :forall decrease-args (lt measure-y previous))
      (bind :lambda decrease-args
            (app "Nat.lt_of_lt_of_le" [] measure-y measure-x previous (variable :smaller)
                 (app "Nat.le_of_lt_add_one" [] measure-x previous (variable :bound))))]
     [initial-bound 2 [] 1
      (bind :forall initial-args (lt measure-x (initial-fuel measure-x)))
      (bind :lambda initial-args (initial-bound-proof measure-x))]
     [eager 1 [1] 0 (arrow nat nat)
      (bind :lambda [[:value nat]] (app "ite" [one] nat condition decision value value))]
     [eager-eq 2 [] 0 (bind :forall [[:value nat]] (eq nat (app eager [] value) value))
      (bind :lambda [[:value nat]] (app "ite_self" [one] nat condition decision value))]]))


(def nat-pair-second-type (bind :lambda [[nil nat]] nat))

(def nat-pair-type (app "PSigma" [one one] nat nat-pair-second-type))


(defn nat-pair [first second]
  (app "PSigma.mk" [one one] nat nat-pair-second-type first second))


(def bool-type (constant "Bool"))


(defn sigma-shape [a-level b-level result-level]
  (let [a (variable :alpha) b (variable :beta)
        first (variable :first) second (variable :second)
        parameters [[:alpha [:sort a-level]] [:beta (arrow a [:sort b-level])]]
        pair (app "PSigma" [a-level b-level] a b)
        fields [[:first a] [:second (call :beta first)]]
        constructed (app "PSigma.mk" [a-level b-level] a b first second)]
    {:pair pair :parameters parameters :fields fields
     :motive [:motive (arrow pair [:sort result-level])]
     :minor [:minor (bind :forall fields (call :motive constructed))]}))


(defn reflects [bit proposition] (app "Bool.Reflects" [] bit proposition))


(defn dependent-if-record [reflected?]
  (let [a (variable :alpha) p (variable :condition)
        decision (app "Decidable" [] p)
        witness (variable :decision) no (variable :no) yes (variable :yes)
        args [[:alpha [:sort u]] [:condition [:sort zero]] [:decision decision]
              [:yes (arrow p a)] [:no (arrow (app "Not" [] p) a)]]
        body (if reflected?
               (app "Bool.casesOn" [u]
                    (bind :lambda [[:bit bool-type]] (arrow (reflects (variable :bit) p) a))
                    (app "Decidable.decide" [] p witness) no yes
                    (app "Decidable.reflects_decide" [] p witness))
               (app "Decidable.casesOn" [u] p (bind :lambda [[nil decision]] a) witness no yes))]
    ["dite" 1 [1] 1 (bind :forall args a) (bind :lambda args body)]))


(defn reflected-decision-records []
  (let [prop [:sort zero]
        p (variable :condition) bit (variable :bit) witness (variable :decision)
        bool-args [[:bit bool-type] [:condition prop]]
        decision-args [[:condition prop] [:decision (app "Decidable" [] p)]]
        decided (app "Decidable.decide" [] p witness)
        b-false (constant "Bool.false") b-true (constant "Bool.true")
        motive-type (arrow bool-type (arrow prop [:sort u]))
        matcher-args (into [[:motive motive-type]] bool-args)
        branch (fn [value] (bind :forall [[:at prop]] (call :motive value (variable :at))))
        matcher-args (into matcher-args [[:no (branch b-false)] [:yes (branch b-true)]])
        cases-args [[:motive (arrow bool-type [:sort u])] [:bit bool-type]
                    [:no (call :motive b-false)] [:yes (call :motive b-true)]]
        matcher "Bool.Reflects.match_1"]
    [["Decidable.decide" 1 [1] 0 (bind :forall decision-args bool-type)
      (bind :lambda decision-args [:projection "Decidable" 0 witness])]
     ["Decidable.reflects_decide" 2 [] 0 (bind :forall decision-args (reflects decided p))
      (bind :lambda decision-args [:projection "Decidable" 1 witness])]
     ["Bool.Reflects" 1 [1] 0 (bind :forall bool-args prop)
      (bind :lambda bool-args (app matcher [one] (bind :lambda [[nil bool-type] [nil prop]] prop)
                                  bit p (bind :lambda [[:at prop]] (app "Not" [] (variable :at)))
                                  (bind :lambda [[:at prop]] (variable :at))))]
     [matcher 1 [1] 1 (bind :forall matcher-args (call :motive bit p))
      (bind :lambda matcher-args
            (app "Bool.casesOn" [u] (bind :lambda [[:at bool-type]] (call :motive (variable :at) p))
                 bit (call :no p) (call :yes p)))]
     ["Bool.casesOn" 1 [1] 1 (bind :forall cases-args (call :motive bit))
      (bind :lambda cases-args (app "Bool.rec" [u] (variable :motive) (variable :no) (variable :yes) bit))]]))


(defn- recursor-bindings []
  [[:motive (arrow nat [:sort u])]
   [:zero (call :motive nat-zero)]
   [:succ (bind :forall [[:pred nat] [nil (call :motive (variable :pred))]]
                (call :motive (succ (variable :pred))))]])


(defn- recursor-rules []
  (let [pred (variable :pred) prefix (recursor-bindings)]
    [["Nat.zero" 0 (bind :lambda prefix (variable :zero))]
     ["Nat.succ" 1 (bind :lambda (conj prefix [:pred nat])
                         (call :succ pred
                               (app "Nat.rec" [u] (variable :motive) (variable :zero) (variable :succ) pred)))]]))


(defn declaration [env pool owner text]
  (let [name (names/query pool (names/parse text))
        ref (.get ^LinkedHashMap (:by-name env) name)]
    (when (and ref (= owner (.get ^HashMap (:owners env) name))
               (identical? (:module ref) (get-in env [:state owner :module])))
      ref)))


(defn- observe [pool ref]
  (let [store (t/store pool)
        parts (.-parts ^purelib.artifacts.typed.Decoder (:decoder ref))
        decoder (t/decoder parts store)
        name #(names/render (t/observe-name store (t/decode decoder "Name" %)))
        parameters (mapv #(t/observe-name store %)
                         (t/list-items store (t/decode decoder "List:Name" (nth (:base ref) 1))))]
    {:arity (when (= (count parameters) (count (set parameters))) (count parameters))
     :matches? #(shapes/matches? store (t/decode decoder "Expr" %1) parameters %2)
     :names #(mapv (comp names/render (partial t/observe-name store))
                   (t/list-items store (t/decode decoder "List:Name" %)))
     :name name
     :natural #(t/integer-value decoder % false)
     :rules #(mapv (fn [id]
                     (let [node (t/node store id)]
                       [(names/render (t/observe-name store (t/child node 0)))
                        (.-atom (t/node store (t/child node 1)))
                        (fn [schema] (shapes/matches? store (t/child node 2) parameters schema))]))
                   (t/list-items store (t/decode decoder "List:RecursorRule" %)))}))


(defn record-matches? [env pool module [name kind scalar arity type body]]
  (let [ref (declaration env pool module name)]
    (and (= kind (:kind ref)) (= scalar (:scalar ref))
         (let [{:keys [matches?] actual-arity :arity} (observe pool ref)]
           (and (= arity actual-arity)
                (matches? (nth (:base ref) 2) type)
                (or (nil? body) (matches? (nth (:fields ref) 1) body)))))))


(defn constructor-matches? [env pool module [name family arity index parameters fields type]]
  (let [ref (declaration env pool module name)]
    (and (= 6 (:kind ref)) (= [0] (:scalar ref))
         (let [{:keys [name natural matches?] actual-arity :arity} (observe pool ref)
               [_ owner ordinal count-parameters count-fields] (:fields ref)]
           (and (= arity actual-arity) (= family (name owner))
                (= [index parameters fields] (mapv natural [ordinal count-parameters count-fields]))
                (matches? (nth (:base ref) 2) type))))))


(defn data-matches? [env pool module [name scalar arity params ctors type]]
  (let [ref (declaration env pool module name)]
    (and (= 5 (:kind ref)) (= scalar (:scalar ref))
         (let [{:keys [natural names matches?] actual-arity :arity} (observe pool ref)
               [_ parameters indices group constructors nested] (:fields ref)]
           (and (= arity actual-arity) (= [params 0 0] (mapv natural [parameters indices nested]))
                (= [name] (names group)) (= ctors (names constructors))
                (matches? (nth (:base ref) 2) type))))))


(defn recursor-matches? [env pool module [name family arity params type expected-rules]]
  (let [ref (declaration env pool module name)]
    (and (= 7 (:kind ref)) (= [0 0] (:scalar ref))
         (let [{:keys [natural names matches? rules] actual-arity :arity} (observe pool ref)
               [_ group parameters indices motives minors computation] (:fields ref)
               actual (rules computation)]
           (and (= arity actual-arity) (= [family] (names group))
                (= [params 0 1 (count expected-rules)] (mapv natural [parameters indices motives minors]))
                (matches? (nth (:base ref) 2) type)
                (= (mapv #(subvec % 0 2) actual) (mapv #(subvec % 0 2) expected-rules))
                (every? true? (map (fn [[_ _ match] [_ _ schema]] (match schema)) actual expected-rules)))))))


(defn sigma-kernel-records []
  (let [{:keys [pair parameters fields]} (sigma-shape u v w)
        recursor (sigma-shape v w u)
        rec-prefix (into (:parameters recursor) [(:motive recursor) (:minor recursor)])]
    [[data-matches? ["PSigma" [0 0 0] 2 2 ["PSigma.mk"]
                     (bind :forall parameters [:sort [:max [:max one u] v]])]]
     [constructor-matches? ["PSigma.mk" "PSigma" 2 0 2 2 (bind :forall (into parameters fields) pair)]]
     [recursor-matches? ["PSigma.rec" "PSigma" 3 2
                         (bind :forall (conj rec-prefix [:major (:pair recursor)]) (call :motive (variable :major)))
                         [["PSigma.mk" 2 (bind :lambda (into rec-prefix (:fields recursor))
                                               (call :minor (variable :first) (variable :second)))]]]]]))


(defn mod-kernel-records []
  (let [a (variable :alpha) b (variable :beta) c (variable :result)
        type-at #(vector :sort [:successor %])
        a-binder [:alpha (type-at u)]
        hetero-params [a-binder [:beta (type-at v)]
                       [:result (app "outParam" [[:successor [:successor w]]] (type-at w))]]]
    [[data-matches? ["HMod" [0 0 0] 3 3 ["HMod.mk"]
                     (bind :forall hetero-params [:sort [:max [:max [:successor u] [:successor v]] [:successor w]]])]]
     [constructor-matches? ["HMod.mk" "HMod" 3 0 3 1
                            (bind :forall (conj hetero-params [nil (arrow a (arrow b c))]) (app "HMod" [u v w] a b c))]]
     [data-matches? ["Mod" [0 0 0] 1 1 ["Mod.mk"] (bind :forall [a-binder] (type-at u))]]
     [constructor-matches? ["Mod.mk" "Mod" 1 0 1 1
                            (bind :forall [a-binder [nil (arrow a (arrow a a))]] (app "Mod" [u] a))]]]))


(defn bool-kernel-records []
  (let [cases ["Bool.false" "Bool.true"]
        prefix (into [[:motive (arrow bool-type [:sort u])]]
                     (map (fn [case] [case (call :motive (constant case))])) cases)]
    [[data-matches? ["Bool" [0 0 0] 0 0 cases [:sort one]]]
     [constructor-matches? ["Bool.false" "Bool" 0 0 0 0 bool-type]]
     [constructor-matches? ["Bool.true" "Bool" 0 1 0 0 bool-type]]
     [recursor-matches? ["Bool.rec" "Bool" 1 0
                         (bind :forall (conj prefix [:major bool-type]) (call :motive (variable :major)))
                         (mapv #(vector % 0 (bind :lambda prefix (variable %))) cases)]]]))


(defn reflected-decision-kernel-records []
  (let [prop [:sort zero] p (variable :condition)
        constructor "Decidable.intro"
        fields [[:condition prop] [:bit bool-type] [nil (reflects (variable :bit) p)]]]
    (into [[data-matches? ["Decidable" [0 0 0] 0 1 [constructor] (arrow prop [:sort one])]]
           [constructor-matches? [constructor "Decidable" 0 0 1 2
                                  (bind :forall fields (app "Decidable" [] p))]]]
          (bool-kernel-records))))


(defn product-kernel-records []
  (let [a (variable :alpha) b (variable :beta)
        params [[:alpha [:sort u]] [:beta [:sort v]]]]
    [[data-matches? ["PProd" [0 0 0] 2 2 ["PProd.mk"] (bind :forall params [:sort [:max [:max one u] v]])]]
     [constructor-matches? ["PProd.mk" "PProd" 2 0 2 2
                            (bind :forall (into params [[nil a] [nil b]]) (app "PProd" [u v] a b))]]
     [data-matches? ["PUnit" [0 0 0] 1 0 ["PUnit.unit"] [:sort u]]]
     [constructor-matches? ["PUnit.unit" "PUnit" 1 0 0 0 (app "PUnit" [u])]]]))


(defn spine-records [family]
  (let [list? (= "List" family)
        element (variable :element)
        params (if list? [[:element [:sort [:successor v]]]] [])
        arguments (if list? [element] [])
        levels (if list? [u v] [u])
        rec-levels (fn [result] (assoc levels 0 result))
        pack (if list? [:max [:successor v] u] [:max one u])
        successor-pack (if list? [:max [:max one u] pack] pack)
        carrier (if list? (app "List" [v] element) nat)
        previous (variable :previous)
        current (variable :current)
        motive (variable :motive)
        base (if list? (app "List.nil" [v] element) nat-zero)
        next (if list? (app "List.cons" [v] element (variable :head) previous) (succ previous))
        fields (cond-> [] list? (conj [:head element]) true (conj [:previous carrier]))
        field-values (mapv (comp variable first) fields)
        prefix (conj params [:motive (arrow carrier [:sort u])])
        below (fn [x] (apply app (str family ".below") levels (into arguments [motive x])))
        pair-type (fn [x] (app "PProd" [u pack] (call :motive x) (below x)))
        recursively (fn [result & args] (apply app (str family ".rec") (rec-levels result) (into arguments args)))
        unit (app "PUnit" [pack])
        unit-value (app "PUnit.unit" [pack])
        below-binders (conj prefix [:current carrier])
        below-body (recursively [:successor pack] (bind :lambda [[nil carrier]] [:sort pack]) unit
                       (bind :lambda (conj fields [:earlier [:sort pack]])
                             (app "PProd" [u pack] (call :motive previous) (variable :earlier))) current)
        callback-type (bind :forall [[:at carrier] [nil (below (variable :at))]] (call :motive (variable :at)))
        entry-binders (conj below-binders [:callback callback-type])
        callback (variable :callback)
        earlier (variable :earlier)
        go (str family ".brecOn.go")
        go-body (recursively pack (bind :lambda [[:at carrier]] (pair-type (variable :at)))
                    (app "PProd.mk" [u pack] (call :motive base) unit (call :callback base unit-value) unit-value)
                    (bind :lambda (conj fields [:earlier (pair-type previous)])
                          (app "PProd.mk" [u successor-pack] (call :motive next) (pair-type previous)
                               (call :callback next earlier) earlier)) current)
        case-binders (into below-binders [[:base (call :motive base)] [:step (bind :forall fields (call :motive next))]])
        arity (count levels)]
    [[(str family ".below") 1 [1] arity (bind :forall below-binders [:sort pack])
      (bind :lambda below-binders below-body)]
     [go 1 [1] arity (bind :forall entry-binders (pair-type current))
      (bind :lambda entry-binders go-body)]
     [(str family ".brecOn") 1 [1] arity (bind :forall entry-binders (call :motive current))
      (bind :lambda entry-binders
            [:projection "PProd" 0 (apply app go levels (into arguments [motive current callback]))])]
     [(str family ".casesOn") 1 [1] arity (bind :forall case-binders (call :motive current))
      (bind :lambda case-binders
            (recursively u motive (variable :base)
                         (bind :lambda (conj fields [nil (call :motive previous)]) (apply call :step field-values))
                         current))]]))


(defn type-at [level] [:sort [:successor level]])

(defn unmatched-family [env pool]
  (let [records [[data-matches? ["Nat" [1 0 0] 0 0 ["Nat.zero" "Nat.succ"] [:sort one]]]
                 [constructor-matches? ["Nat.zero" "Nat" 0 0 0 0 nat]]
                 [constructor-matches? ["Nat.succ" "Nat" 0 1 0 1 (arrow nat nat)]]
                 [recursor-matches? ["Nat.rec" "Nat" 1 0
                                     (bind :forall (conj (recursor-bindings) [:input nat]) (call :motive (variable :input)))
                                     (recursor-rules)]]]]
    (into [] (keep (fn [[match record]] (when-not (match env pool "Init.Prelude" record) (first record)))) records)))


(defn family-finding [unmatched]
  (if (seq unmatched)
    {:kind "construction_obligation" :rule family-rule
     :reason "the retained natural number family has an unmatched declaration or computation rule"
     :unmatched_declarations unmatched}
    {:kind "conditional_construction" :rule family-rule
     :checked_declarations family-declarations
     :constructor_fields [{:constructor "Nat.zero" :recursive_fields []}
                          {:constructor "Nat.succ" :recursive_fields [0]}]
     :recursor "Nat.rec"
     :pending_contracts ["admitted motive, input and result types"
                         "finite computations in the supplied constructor cases"
                         "actual callback, proof and execution dependencies"]}))


(defn fuel-finding [env pool unmatched]
  (let [separate-zero-proof? (some? (declaration env pool "Init.WF" zero-bound))
        operators (cond-> (operator-records separate-zero-proof?)
                    separate-zero-proof? (conj (zero-bound-record)))
        failures (into (into [] (map first) (remove #(record-matches? env pool "Init.WF" %) operators)) unmatched)]
    (if (seq failures)
      {:kind "construction_obligation" :rule rule
       :reason "the retained natural-measure fuel family has an unmatched declaration or computation rule"
       :unmatched_declarations failures}
      {:kind "conditional_construction" :rule rule
       :checked_declarations (into family-declarations (map first) operators)
       :initial_fuel "Nat.eager (measure input + 1)"
       :decrease "Nat.rec receives one predecessor fuel per recursive request with its retained decrease proof"
       :pending_contracts ["admitted original input and result types"
                           "terminating measure and finite-request step"
                           "actual callback, proof and execution dependencies"]})))


(defn natural-lt-decision-record []
  (let [left (variable :left) right (variable :right) args [[:left nat] [:right nat]]]
    ["Nat.decLt" 1 [1] 0 (bind :forall args (app "Decidable" [] (lt left right)))
     (bind :lambda args (app "Nat.decLe" [] (succ left) right))]))


(defn unit-kernel-records []
  [[record-matches? ["Unit" 1 [1] 0 [:sort one] (app "PUnit" [one])]]
   [record-matches? ["Unit.unit" 1 [1] 0 (constant "Unit") (app "PUnit.unit" [one])]]])


(defn natural-binary-dispatch-records [name projection heterogeneous-projection natural-instance original]
  (let [derived (str "H" name)
        constructor (str name ".mk")
        heterogeneous-constructor (str derived ".mk")
        homogeneous-field (str name "." projection)
        heterogeneous-field (str derived "." heterogeneous-projection)
        lift-instance (str "inst" derived)
        a (variable :alpha) b (variable :beta) c (variable :result)
        type-at #(vector :sort [:successor %])
        lhs [:alpha (type-at u)]
        params [lhs [:beta (type-at v)]
                [:result (app "outParam" [[:successor [:successor w]]] (type-at w))]]
        binary (arrow a (arrow a a))
        operation (arrow a (arrow b c))
        homogeneous (app name [u] a)
        heterogeneous (app derived [u v w] a b c)
        lifted (app derived [u u u] a a a)
        dictionary (variable :instance)
        inputs [[:left a] [:right a]]
        lift [lhs [:instance homogeneous]]]
    [[data-matches? [name [0 0 0] 1 1 [constructor] (bind :forall [lhs] (type-at u))]]
     [constructor-matches? [constructor name 1 0 1 1 (bind :forall [lhs [nil binary]] homogeneous)]]
     [data-matches? [derived [0 0 0] 3 3 [heterogeneous-constructor]
                     (bind :forall params [:sort [:max [:max [:successor u] [:successor v]] [:successor w]]])]]
     [constructor-matches? [heterogeneous-constructor derived 3 0 3 1
                            (bind :forall (conj params [nil operation]) heterogeneous)]]
     [record-matches? [homogeneous-field 1 [1] 1 (bind :forall lift binary)
                       (bind :lambda lift [:projection name 0 dictionary])]]
     [record-matches? [heterogeneous-field 1 [1] 3 (bind :forall (conj params [:instance heterogeneous]) operation)
                       (bind :lambda (conj params [:instance heterogeneous]) [:projection derived 0 dictionary])]]
     [record-matches? [lift-instance 1 [1] 1 (bind :forall lift lifted)
                       (bind :lambda lift
                             (app heterogeneous-constructor [u u u] a a a
                                  (bind :lambda inputs
                                        (app homogeneous-field [u] a dictionary (variable :left) (variable :right)))))]]
     [record-matches? [natural-instance 1 [1] 0 (app name [zero] nat)
                       (app constructor [zero] nat (constant original))]]]))


(defn natural-numeral-records []
  (let [a (variable :element) n (variable :numeral)
        type-at [:sort [:successor u]]
        params [[:element type-at] [:numeral nat]]
        dictionary (app "OfNat" [u] a n)
        fields (conj params [:dictionary dictionary])
        natural-params [[:numeral nat]]]
    [[data-matches? ["OfNat" [0 0 0] 1 2 ["OfNat.mk"] (bind :forall params type-at)]]
     [constructor-matches? ["OfNat.mk" "OfNat" 1 0 2 1 (bind :forall (conj params [nil a]) dictionary)]]
     [record-matches? ["OfNat.ofNat" 1 [1] 1 (bind :forall fields a)
                       (bind :lambda fields [:projection "OfNat" 0 (variable :dictionary)])]]
     [record-matches? ["instOfNatNat" 1 [1] 0 (bind :forall natural-params (app "OfNat" [zero] nat n))
                       (bind :lambda natural-params (app "OfNat.mk" [zero] nat n n))]]]))


(defn natural-zero-successor-matcher [name arity level zero-value]
  (let [value (variable :value) predecessor (variable :predecessor)
        prefix [[:motive (arrow nat [:sort level])] [:value nat]
                [:base (arrow (constant "Unit") (call :motive zero-value))]
                [:step (bind :forall [[:predecessor nat]] (call :motive (succ predecessor)))]]]
    [name 1 [1] arity (bind :forall prefix (call :motive value))
     (bind :lambda prefix
           (app "Nat.casesOn" [level]
                (bind :lambda [[:at nat]] (call :motive (variable :at)))
                value (call :base (constant "Unit.unit"))
                (bind :lambda [[:predecessor nat]] (call :step predecessor))))]))


(defn natural-predecessor-records []
  (let [value (variable :value) predecessor (variable :predecessor)
        zero-value (shapes/nat-numeral 0)]
    [["Nat.pred" 1 [1] 0 (arrow nat nat)
      (bind :lambda [[:value nat]]
            (app "Nat.pow.match_1" [one] (bind :lambda [[nil nat]] nat)
                 value (bind :lambda [[nil (constant "Unit")]] zero-value)
                 (bind :lambda [[:predecessor nat]] predecessor)))]
     (natural-zero-successor-matcher "Nat.pow.match_1" 1 u zero-value)]))


(defn natural-binary-spine-records [name matcher zero-value zero-result next-result]
  (let [left (variable :left) right (variable :right)
        previous (variable :previous) fixed (variable :fixed)
        minor-name (str name "._f")
        binary (arrow nat (arrow nat nat))
        motive (bind :lambda [[nil nat]] (arrow nat nat))
        below (fn [amount] (app "Nat.below" [one] motive amount))
        inputs [[:left nat] [:right nat]]
        minor [[:right nat] [:below (below right)] [:left nat]]
        packed (variable :branch-below)
        match-index (variable :match-index)
        zero-args [[:fixed nat]]
        succ-args [[:fixed nat] [:previous nat]]
        matcher-args [[:motive (arrow nat (arrow nat [:sort u]))] [:left nat] [:right nat]
                      [:base (bind :forall zero-args (call :motive fixed zero-value))]
                      [:step (bind :forall succ-args (call :motive fixed (succ previous)))]]]
    [[name 1 [1] 0 binary
      (bind :lambda inputs (app "Nat.brecOn" [one] motive right (constant minor-name) left))]
     [minor-name 1 [1] 0 (bind :forall minor nat)
      (bind :lambda minor
            (app matcher [one]
                 (bind :lambda [[nil nat] [:match-index nat]] (arrow (below match-index) nat))
                 left right
                 (bind :lambda (conj zero-args [nil (below zero-value)]) (zero-result fixed))
                 (bind :lambda (conj succ-args [:branch-below (below (succ previous))])
                       (next-result [:apply [:projection "PProd" 0 packed] fixed] fixed))
                 (variable :below)))]
     [matcher 1 [1] 1 (bind :forall matcher-args (call :motive left right))
      (bind :lambda matcher-args
            (app "Nat.casesOn" [u] (bind :lambda [[:match-index nat]] (call :motive left match-index))
                 right (call :base left)
                 (bind :lambda [[:previous nat]] (call :step left previous))))]]))


(defn unmatched-spine-product [env pool]
  (into [] (keep (fn [[match record]] (when-not (match env pool "Init.Prelude" record) (first record))))
        (product-kernel-records)))


(defn unmatched-list [env pool]
  (let [family (declaration env pool "Init.Prelude" "List")
        finding (when family (first ((structural/reader env) family)))]
    (cond-> []
      (not (enumeration/original-list? env pool)) (into ["List" "List.nil" "List.cons"])
      (not (and (= "conditional_construction" (:kind finding)) (= "List.rec" (:recursor finding)))) (conj "List.rec"))))


(defn parser-projection [term fields]
  (reduce (fn [operand field] [:projection "PProd" field operand]) term fields))


(defn unmatched-records [env pool records]
  (into []
        (keep (fn [[owner match record]]
                (when-not (match env pool owner record) (first record))))
        records))


(defn conjunction-records []
  (let [left (variable :left) right (variable :right)
        premises [[:left [:sort zero]] [:right [:sort zero]]]
        pair (app "And" [] left right)
        fields [[:first left] [:second right]]
        intro (app "And.intro" [] left right (variable :first) (variable :second))
        cases (into premises [[:motive (arrow pair [:sort u])] [:pair pair]
                              [:branch (bind :forall fields (call :motive intro))]])
        proof (variable :pair)]
    [[data-matches? ["And" [0 0 0] 0 2 ["And.intro"] (bind :forall premises [:sort zero])]]
     [constructor-matches? ["And.intro" "And" 0 0 2 2 (bind :forall (into premises fields) pair)]]
     [record-matches? ["And.casesOn" 1 [1] 1 (bind :forall cases (call :motive proof))
                       (bind :lambda cases
                             (call :branch [:projection "And" 0 proof] [:projection "And" 1 proof]))]]]))


(defn natural-strict-irreflexivity-record []
  (let [value (variable :value)
        args [[:value nat]]]
    ["Nat.lt_irrefl" 2 [] 0 (bind :forall args (app "Not" [] (lt value value)))
     (bind :lambda args (app "Nat.not_succ_le_self" [] value))]))


(defn proof-spine-records [name matcher zero-value result base step]
  (let [minor-name (str name "._f")
        value (variable :value) previous (variable :previous)
        at (variable :at)
        motive (bind :lambda [[:at nat]] (result at))
        below #(app "Nat.below" [zero] motive %)
        input [[:value nat]]
        minor (conj input [:packed (below value)])
        case-index (variable :case-index)]
    [[name 2 [] 0 (bind :forall input (result value))
      (bind :lambda input (app "Nat.brecOn" [zero] motive value (constant minor-name)))]
     [minor-name 1 [1] 0 (bind :forall minor (result value))
      (bind :lambda minor
            (app matcher []
                 (bind :lambda [[:case-index nat]] (arrow (below case-index) (result case-index)))
                 value (bind :lambda [[nil (constant "Unit")] [nil (below zero-value)]] base)
                 (bind :lambda [[:previous nat] [:previous-pack (below (succ previous))]]
                       (step previous [:projection "PProd" 0 (variable :previous-pack)]))
                 (variable :packed)))]
     (natural-zero-successor-matcher matcher 0 zero zero-value)]))


(defn false-rec-record []
  (let [empty-type (constant "False")]
    ["False.rec" "False" 1 0
     (bind :forall [[:motive (arrow empty-type [:sort u])] [:proof empty-type]] (call :motive (variable :proof)))
     []]))


(defn false-elimination-records []
  (let [empty-type (constant "False") result (variable :result) proof (variable :proof)
        inputs [[:result [:sort u]] [:proof empty-type]]]
    [[recursor-matches? (false-rec-record)]
     [record-matches? ["False.elim" 1 [1] 1 (bind :forall inputs result)
                       (bind :lambda inputs
                             (app "False.rec" [u] (bind :lambda [[nil empty-type]] result) proof))]]]))


(defn natural-le-claim [left right]
  (app "LE.le" [zero] nat (constant "instLENat") left right))


(defn natural-add [left right]
  (app "HAdd.hAdd" [zero zero zero] nat nat nat
       (app "instHAdd" [zero] nat (constant "instAddNat")) left right))

