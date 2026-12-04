(ns purelib.artifacts.natural-measure.protocols
  "Logical admission for query spines, JSON parser fuel recursion, and bounded Fin check scans."
  (:require [purelib.artifacts.expression-shapes :as shapes]
            [purelib.artifacts.names :as names]
            [purelib.artifacts.natural-measure.core :as core]
            [purelib.artifacts.typed :as t]))

(set! *warn-on-reflection* true)

(defn- protocol-app [operation levels & args]
  (apply core/app (str core/protocol "." operation) levels args))


(defn- iterate-matcher []
  (let [value (core/variable :value)
        count (core/variable :count) state (core/variable :state) previous (core/variable :previous)
        result #(core/call :motive %1 %2)
        binders [[:value (core/type-at core/v)]
                 [:motive (core/arrow core/nat (core/arrow value [:sort core/u]))]
                 [:count core/nat] [:state value]
                 [:zero (core/bind :forall [[:at value]] (result (shapes/nat-numeral 0) (core/variable :at)))]
                 [:succ (core/bind :forall [[:previous core/nat] [:at value]] (result (core/succ previous) (core/variable :at)))]]]
    [(str core/iterate-name ".match_1") 1 [1] 2 (core/bind :forall binders (result count state))
     (core/bind :lambda binders
           (core/app "Nat.casesOn" [core/u]
                (core/bind :lambda [[:previous core/nat]] (result previous state))
                count (core/call :zero state) (core/bind :lambda [[:previous core/nat]] (core/call :succ previous state))))]))


(defn- iterate-records []
  (let [query (core/variable :query) reply (core/variable :reply) value (core/variable :value)
        count (core/variable :count) state (core/variable :state)
        levels [core/u core/v core/w]
        result-level [:max [:max [:successor core/u] [:successor core/v]] [:successor core/w]]
        result (core/app core/protocol levels query reply value)
        state-result (core/arrow value result)
        prefix [[:query (core/type-at core/u)] [:reply (core/type-at core/v)] [:value (core/type-at core/w)] [:step (core/arrow value result)]]
        parameters [query reply value (core/variable :step)]
        motive (core/bind :lambda [[nil core/nat]] state-result)
        below #(core/app "Nat.below" [result-level] motive %)
        spine (core/variable :spine)
        helper (str core/iterate-name "._f")
        input (conj prefix [:count core/nat] [:state value])
        recur-binders (conj prefix [:count core/nat] [:spine (below count)])
        match-motive (core/bind :lambda [[:at core/nat] [nil value]] (core/arrow (below (core/variable :at)) result))
        base (core/bind :lambda [[:state value] [nil (below (shapes/nat-numeral 0))]]
                   (protocol-app "pure" levels query reply value state))
        step (core/bind :lambda [[:previous core/nat] [:state value] [:spine (below (core/succ (core/variable :previous)))]]
                   (protocol-app "bind" [core/u core/v core/w core/w] query reply value value (core/call :step state)
                                 [:projection "PProd" 0 spine]))]
    [[core/iterate-name 1 [1] 3 (core/bind :forall input result)
      (core/bind :lambda input (core/app "Nat.brecOn" [result-level] motive count (apply core/app helper levels parameters) state))]
     [helper 1 [1] 3 (core/bind :forall recur-binders state-result)
      (core/bind :lambda (conj recur-binders [:state value])
            (core/app (str core/iterate-name ".match_1") [result-level core/w]
                 value match-motive count state base step spine))]
     (iterate-matcher)]))


(defn- query-list-matcher []
  (let [element (core/variable :element) head (core/variable :head) tail (core/variable :tail)
        list-type (core/app "List" [core/u] element)
        nil-list (core/app "List.nil" [core/u] element)
        cons-list (core/app "List.cons" [core/u] element head tail)
        fields [[:head element] [:tail list-type]]
        binders [[:element (core/type-at core/u)] [:motive (core/arrow list-type [:sort core/v])] [:list list-type]
                 [:nil (core/arrow (core/constant "Unit") (core/call :motive nil-list))]
                 [:cons (core/bind :forall fields (core/call :motive cons-list))]]
        result (core/call :motive (core/variable :list))]
    [(str core/query-list-name ".match_1") 1 [1] 2 (core/bind :forall binders result)
     (core/bind :lambda binders
           (core/app "List.casesOn" [core/v core/u] element (core/bind :lambda [[:at list-type]] (core/call :motive (core/variable :at)))
                (core/variable :list) (core/call :nil (core/constant "Unit.unit")) (core/bind :lambda fields (core/call :cons head tail))))]))


(defn- query-list-records []
  (let [query (core/variable :query) reply (core/variable :reply)
        questions (core/variable :questions) head (core/variable :head) tail (core/variable :tail)
        spine (core/variable :spine) dictionary (core/variable :dictionary)
        pair (core/app "Prod" [core/u core/v] query reply)
        pair-level [:max core/v core/u]
        ctor-level [:max core/u core/v]
        input-level [:max [:successor core/u] [:successor core/v]]
        result-level [:max input-level [:successor pair-level]]
        pair-list (core/app "List" [pair-level] pair)
        result (core/app core/protocol [core/u core/v pair-level] query reply pair-list)
        list-type (core/app "List" [core/u] query)
        nil-list (core/app "List.nil" [core/u] query)
        cons-list (core/app "List.cons" [core/u] query head tail)
        levels [core/u core/v]
        prefix [[:query (core/type-at core/u)] [:reply (core/type-at core/v)] [:dictionary (core/app "DecidableEq" [[:successor core/u]] query)]]
        parameters [query reply dictionary]
        input (conj prefix [:questions list-type])
        motive (core/bind :lambda [[nil list-type]] result)
        below #(core/app "List.below" [result-level core/u] query motive %)
        helper (str core/query-list-name "._f")
        match-motive (core/bind :lambda [[:at list-type]] (core/arrow (below (core/variable :at)) result))
        base (core/bind :lambda [[nil (core/constant "Unit")] [nil (below nil-list)]]
                   (protocol-app "pure" [core/u core/v ctor-level] query reply pair-list (core/app "List.nil" [ctor-level] pair)))
        prepend (core/bind :lambda [[:after (core/app "List" [ctor-level] pair)]]
                      (core/app "List.cons" [ctor-level] pair (core/app "Prod.mk" [core/u core/v] query reply head (core/variable :answer))
                           (core/variable :after)))
        continuation (core/bind :lambda [[:answer reply]]
                           (protocol-app "map" [core/u core/v ctor-level ctor-level] query reply
                                         (core/app "List" [ctor-level] pair) pair-list prepend [:projection "PProd" 0 spine]))
        step (core/bind :lambda [[:head query] [:tail list-type] [:spine (below cons-list)]]
                   (protocol-app "bind" [core/u core/v core/v ctor-level] query reply reply pair-list
                                 (protocol-app "query" [core/u core/v] query reply dictionary head) continuation))]
    [[core/query-list-name 1 [1] 2 (core/bind :forall input result)
      (core/bind :lambda input
            (core/app "List.brecOn" [result-level core/u] query motive questions (apply core/app helper levels parameters)))]
     [helper 1 [1] 2 (core/bind :forall (conj input [:spine (below questions)]) result)
      (core/bind :lambda (conj input [:spine (below questions)])
            (core/app (str core/query-list-name ".match_1") [core/u input-level] query match-motive questions base step spine))]
     (query-list-matcher)]))


(defn query-spine-finding [env pool natural-family product-family operation]
  (let [iterate? (= operation core/iterate-name)
        family (if iterate? "Nat" "List")
        rule (if iterate? core/iterate-rule core/query-list-rule)
        family-names (if iterate? core/family-declarations ["List" "List.nil" "List.cons" "List.rec"])
        spine (core/spine-records family)
        local (if iterate? (iterate-records) (query-list-records))
        failures (into (into (if iterate? natural-family (core/unmatched-list env pool)) product-family)
                       (concat (keep (fn [record]
                                       (when-not (core/record-matches? env pool "Init.Prelude" record) (first record))) spine)
                               (keep (fn [record]
                                       (when-not (core/record-matches? env pool core/protocol-owner record) (first record))) local)))]
    (if (seq failures)
      {:kind "construction_obligation" :rule rule
       :reason "the retained query traversal or one of its original spine declarations has unmatched evidence"
       :unmatched_declarations failures}
      {:kind "conditional_construction" :rule rule
       :recursor (str family ".brecOn") :kernel_recursor (str family ".rec")
       :traversal (if iterate? "original counter and its immediate predecessor" "original list and its immediate tail")
       :recursive_projection ["PProd" 0]
       :retained_constructor_case (if iterate? "same supplied step on the current state, then bind the predecessor continuation"
                                               "same supplied equality dictionary on the original head, then prepend its actual reply")
       :checked_declarations (into (into family-names ["PProd" "PProd.mk" "PUnit" "PUnit.unit"])
                                   (map first) (concat spine local))
       :pending_contracts (into [(if iterate? "admitted supplied state-dependent step and its selected protocol"
                                              "admitted supplied query equality and reply procedures")]
                                ["actual composition callbacks, proof dependencies and native execution"])})))


(defn parser-name [suffix] (str core/json-parser-private suffix))


(defn- parser-spine-binder [store ^purelib.artifacts.typed.Node node binders depth]
  (when (= 0 (.-tag node))
    (let [index (.-atom (t/node store (t/child node 0)))]
      (when (<= depth index)
        (let [binder (nth binders (- index depth) nil)]
          (when (#{:outer-spine :zero-spine :step-spine} binder) binder))))))


(defn- parser-spine-projection [store node binders depth]
  (loop [^purelib.artifacts.typed.Node node node fields ()]
    (if (= 11 (.-tag node))
      (recur (shapes/strip-metadata store (t/child node 2))
             (conj fields [(names/render (t/observe-name store (t/child node 0)))
                           (.-atom (t/node store (t/child node 1)))]))
      (when-some [binder (parser-spine-binder store node binders depth)]
        [binder (vec fields)]))))


(defn- parser-spine-uses?
  "Allow only checked projections from the current successor's own below binder."
  [recursive-names expected store expr binders]
  (let [expected (set (map (fn [path] (mapv #(vector "PProd" %) path)) expected))]
    (loop [pending [[expr 0]] seen #{} paths #{}]
      (if-some [[id depth :as entry] (peek pending)]
        (let [pending (pop pending)]
          (if (seen entry)
            (recur pending seen paths)
            (let [node (shapes/strip-metadata store id)
                  tag (.-tag node)
                  child (fn [index] [(t/child node index) depth])
                  scoped (fn [index] [(t/child node index) (inc depth)])
                  seen (conj seen entry)]
              (cond
                (= 11 tag)
                (if-some [[binder path] (parser-spine-projection store node binders depth)]
                  (if (and (= :step-spine binder) (expected path))
                    (recur pending seen (conj paths path))
                    false)
                  (recur (conj pending (child 2)) seen paths))

                (or (#{1 2} tag)
                    (parser-spine-binder store node binders depth)
                    (and (= 4 tag) (contains? recursive-names
                                              (names/render (t/observe-name store (t/child node 0))))))
                false

                :else
                (let [children (case tag
                                 5 [(child 0) (child 1)]
                                 (6 7) [(child 1) (scoped 2)]
                                 8 [(child 1) (child 2) (scoped 3)]
                                 [])]
                  (recur (into pending children) seen paths))))))
        (= expected paths)))))


(defn- parser-matcher []
  (let [fuel (core/variable :fuel)
        binders [[:motive (core/arrow core/nat [:sort core/u])]
                 [:fuel core/nat]
                 [:zero (core/arrow (core/constant "Unit") (core/call :motive (shapes/nat-numeral 0)))]
                 [:step (core/bind :forall [[:pred core/nat]] (core/call :motive (core/succ (core/variable :pred))))]]
        result (core/call :motive fuel)]
    [(parser-name "value.match_1") 1 [1] 1 (core/bind :forall binders result)
     (core/bind :lambda binders
           (core/app "Nat.casesOn" [core/u] (core/bind :lambda [[:at core/nat]] (core/call :motive (core/variable :at)))
                fuel (core/call :zero (core/constant "Unit.unit"))
                (core/bind :lambda [[:pred core/nat]] (core/call :step (core/variable :pred)))))]))


(defn- parser-records []
  (let [json (core/constant "Purelib.Data.Json")
        parser #(core/app (parser-name "Parser") [] %)
        fields (core/app "List" [core/zero] (core/app "Prod" [core/zero core/zero] (core/constant "String") json))
        array (core/app "Array" [core/zero] json)
        specifications [["value" json [] [0] [[0 1 0] [0 1 1]]]
                        ["objectContents" fields [[:retained fields]] [1 0] [[0 0] [0 1 0]]]
                        ["arrayContents" array [[:retained array]] [1 1] [[0 0] [0 1 1]]]]
        result-types (mapv (fn [[_ result args]] (core/bind :forall args (parser result))) specifications)
        pair #(core/app "PProd" [core/one core/one] %1 %2)
        make-pair #(core/app "PProd.mk" [core/one core/one] %1 %2 %3 %4)
        [value-type object-type array-type] result-types
        contents-type (pair object-type array-type)
        motive (core/bind :lambda [[nil core/nat]] (pair value-type contents-type))
        below #(core/app "Nat.below" [core/one] motive %)
        fuel (core/variable :fuel)
        outer-spine (core/variable :outer-spine)
        [value-step object-step array-step] (mapv (fn [[suffix]]
                                                  (core/app (parser-name (str suffix "._f")) [] fuel outer-spine))
                                                specifications)
        packed-step (core/bind :lambda [[:fuel core/nat] [:outer-spine (below fuel)]]
                          (make-pair value-type contents-type value-step
                                     (make-pair object-type array-type object-step array-step)))
        recursive-names (into #{} (mapcat (fn [[suffix]]
                                           [(parser-name suffix) (parser-name (str suffix "._f"))]))
                              specifications)]
    (into [(parser-matcher)]
          (mapcat
            (fn [[suffix result args projection predecessor-paths]]
              (let [result (parser result)
                    entry (into [[:fuel core/nat]] args)
                    callback (into [[:fuel core/nat] [:outer-spine (below fuel)]] args)
                    selected (core/parser-projection (core/app "Nat.brecOn" [core/one] motive fuel packed-step) projection)
                    wrapper (reduce (fn [term [binder]] [:apply term (core/variable binder)]) selected args)
                    match-motive (core/bind :lambda [[:at core/nat]] (core/arrow (below (core/variable :at)) result))
                    base (core/bind :lambda [[nil (core/constant "Unit")] [:zero-spine (below (shapes/nat-numeral 0))]]
                               [:check (partial parser-spine-uses? recursive-names [])])
                    step (core/bind :lambda [[:pred core/nat] [:step-spine (below (core/succ (core/variable :pred)))]]
                               [:check (partial parser-spine-uses? recursive-names predecessor-paths)])]
                [[(parser-name suffix) 1 [1] 0 (core/bind :forall entry result)
                  (core/bind :lambda entry wrapper)]
                 [(parser-name (str suffix "._f")) 1 [1] 0 (core/bind :forall callback result)
                  (core/bind :lambda callback
                        (core/app (parser-name "value.match_1") [core/one] match-motive fuel base step outer-spine))]])))
          specifications)))


(defn parser-finding [env pool natural-family product-family]
  (let [spine (core/spine-records "Nat") local (parser-records)
        failures (into (into natural-family product-family)
                       (concat (keep (fn [record]
                                       (when-not (core/record-matches? env pool "Init.Prelude" record) (first record))) spine)
                               (keep (fn [record]
                                       (when-not (core/record-matches? env pool core/json-parser-owner record) (first record))) local)))]
    (if (seq failures)
      {:kind "construction_obligation" :rule core/json-parser-rule
       :reason "the retained JSON grammar or one of its original structural-fuel declarations has unmatched evidence"
       :unmatched_declarations failures}
      {:kind "conditional_construction" :rule core/json-parser-rule
       :recursor "Nat.brecOn" :kernel_recursor "Nat.rec"
       :packed_motive ["value" "objectContents" "arrayContents"]
       :recursive_calls "only projections of the immediately preceding fuel result"
       :checked_declarations (into (into core/family-declarations ["PProd" "PProd.mk" "PUnit" "PUnit.unit"])
                                   (map first) (concat spine local))
       :pending_contracts ["sufficient initial fuel at the original remaining byte cursor in each grammar phase"
                           "admitted called parser operations, their callback and proof dependencies"
                           "actual physical recursion, cursor progress and selected native execution"]})))


(def ^:private fin-check-owner "Purelib.Data.Fin.Check")

(def fin-check-name (str fin-check-owner ".check"))

(def ^:private fin-check-rule "bounded-fin-check-structural-callback-v1")


(defn- fin [size] (core/app "Fin" [] size))

(defn- fin-predicate [size] (core/arrow (fin size) [:sort core/zero]))

(defn- fin-decision [size predicate] (core/app "DecidablePred" [core/one] (fin size) predicate))

(defn- check-type [size predicate] (core/app fin-check-owner [] size predicate))

(defn- check-valid [size predicate proof] (core/app (str fin-check-owner ".valid") [] size predicate proof))

(defn- check-invalid [size predicate index proof]
  (core/app (str fin-check-owner ".invalid") [] size predicate index proof))

(defn- fin-successor [size index] (core/app "Fin.succ" [] size index))

(defn- fin-zero [predecessor]
  (let [size (shapes/nat-add-one predecessor) literal [:nat-literal 0]]
    (core/app "OfNat.ofNat" [core/zero] (fin size) literal
         (core/app "Fin.instOfNat" [] size (core/app "Purelib.Data.Nat.successorNeZero" [] predecessor) literal))))

(defn- predicate-proof [size predicate-slot]
  (core/bind :forall [[:index (fin size)]] (core/call predicate-slot (core/variable :index))))

(defn- check-arguments [size predicate-slot dictionary-slot]
  [[predicate-slot (fin-predicate size)] [dictionary-slot (fin-decision size (core/variable predicate-slot))]])


(defn- fin-check-result-records []
  (let [size (core/variable :size) predicate (core/variable :predicate)
        result (check-type size predicate)
        parameters [[:size core/nat] [:predicate (fin-predicate size)]]
        valid-name (str fin-check-owner ".valid")
        invalid-name (str fin-check-owner ".invalid")
        accepted [[:checked (predicate-proof size :predicate)]]
        rejected [[:index (fin size)] [:failed (core/app "Not" [] (core/call :predicate (core/variable :index)))]]
        motive [:motive (core/arrow result [:sort core/u])]
        minors [[:valid (core/bind :forall accepted (core/call :motive (check-valid size predicate (core/variable :checked))))]
                [:invalid (core/bind :forall rejected (core/call :motive (check-invalid size predicate
                                                                             (core/variable :index) (core/variable :failed))))]]
        major [:major result]
        rec-prefix (into (conj parameters motive) minors)
        cases-prefix (into (conj parameters motive major) minors)
        output (core/call :motive (core/variable :major))
        cases-body (core/app (str fin-check-owner ".rec") [core/u] size predicate (core/variable :motive)
                        (core/bind :lambda accepted (core/call :valid (core/variable :checked)))
                        (core/bind :lambda rejected (core/call :invalid (core/variable :index) (core/variable :failed)))
                        (core/variable :major))]
    [[core/data-matches? [fin-check-owner [0 0 0] 0 2 [valid-name invalid-name]
                     (core/bind :forall parameters [:sort core/one])]]
     [core/constructor-matches? [valid-name fin-check-owner 0 0 2 1 (core/bind :forall (into parameters accepted) result)]]
     [core/constructor-matches? [invalid-name fin-check-owner 0 1 2 2 (core/bind :forall (into parameters rejected) result)]]
     [core/recursor-matches? [(str fin-check-owner ".rec") fin-check-owner 1 2
                         (core/bind :forall (conj rec-prefix major) output)
                         [[valid-name 1 (core/bind :lambda (into rec-prefix accepted) (core/call :valid (core/variable :checked)))]
                          [invalid-name 2 (core/bind :lambda (into rec-prefix rejected)
                                                (core/call :invalid (core/variable :index) (core/variable :failed)))]]]]
     [core/record-matches? [(str fin-check-owner ".casesOn") 1 [1] 1 (core/bind :forall cases-prefix output)
                       (core/bind :lambda cases-prefix cases-body)]]]))


(defn- fin-check-size-matcher []
  (let [size (core/variable :size) previous (core/variable :previous)
        base (shapes/nat-numeral 0)
        predicate (core/variable :predicate) decision (core/variable :decision)
        call-motive #(core/call :motive % predicate decision)
        arguments #(check-arguments % :predicate :decision)
        motive (core/bind :forall (into [[:size core/nat]] (arguments size)) [:sort core/u])
        binders (into [[:motive motive] [:size core/nat]] (arguments size))
        minors [[:zero (core/bind :forall (arguments base) (call-motive base))]
                [:next (core/bind :forall (into [[:previous core/nat]] (arguments (shapes/nat-add-one previous)))
                             (call-motive (core/succ previous)))]]
        binders (into binders minors)
        cases (core/app "Nat.casesOn" [core/u]
                   (core/bind :lambda [[:size core/nat]] (core/bind :forall (arguments size) (call-motive size)))
                   size
                   (core/bind :lambda (arguments core/nat-zero) (core/call :zero predicate decision))
                   (core/bind :lambda (into [[:previous core/nat]] (arguments (core/succ previous)))
                         (core/call :next previous predicate decision))
                   predicate decision)]
    [(str fin-check-name ".match_3") 1 [1] 1 (core/bind :forall binders (call-motive size))
     (core/bind :lambda binders cases)]))


(defn- fin-check-outcome-matcher []
  (let [size (core/variable :size)
        shift (core/bind :lambda [[:index (fin size)]] (core/call :predicate (fin-successor size (core/variable :index))))
        result (check-type size shift)
        valid-fields [[:checked (core/bind :forall [[:index (fin size)]]
                                      (core/call :predicate (fin-successor size (core/variable :index))))]]
        invalid-fields [[:index (fin size)]
                        [:failed (core/app "Not" [] (core/call :predicate (fin-successor size (core/variable :index))))]]
        binders [[:size core/nat] [:predicate (fin-predicate (shapes/nat-add-one size))]
                 [:motive (core/arrow result [:sort core/u])] [:outcome result]
                 [:bad (core/bind :forall invalid-fields
                             (core/call :motive (check-invalid size shift (core/variable :index) (core/variable :failed))))]
                 [:good (core/bind :forall valid-fields (core/call :motive (check-valid size shift (core/variable :checked))))]]
        body (core/app (str fin-check-owner ".casesOn") [core/u] size shift
                  (core/bind :lambda [[:outcome result]] (core/call :motive (core/variable :outcome)))
                  (core/variable :outcome)
                  (core/bind :lambda valid-fields (core/call :good (core/variable :checked)))
                  (core/bind :lambda invalid-fields (core/call :bad (core/variable :index) (core/variable :failed))))]
    [(str fin-check-name ".match_1") 1 [1] 1 (core/bind :forall binders (core/call :motive (core/variable :outcome)))
     (core/bind :lambda binders body)]))


(defn- fin-check-records []
  (let [size (core/variable :size) previous (core/variable :previous)
        predicate (core/variable :predicate) decision (core/variable :decision)
        result (check-type size predicate)
        successor (shapes/nat-add-one previous)
        arguments #(check-arguments % :predicate :decision)
        check-at #(core/bind :forall (arguments %) (check-type % predicate))
        spine-motive (core/bind :lambda [[:size core/nat]] (check-at size))
        below #(core/app "Nat.below" [core/one] spine-motive %)
        spine (core/variable :spine)
        base (shapes/nat-numeral 0)
        helper (str fin-check-name "._f")
        input (into [[:size core/nat]] (arguments size))
        helper-input [[:size core/nat] [:spine (below size)]]
        step-output (check-type successor predicate)
        head (fin-zero previous)
        head-prop (core/call :predicate head)
        shift (core/bind :lambda [[:later (fin previous)]]
                    (core/call :predicate (fin-successor previous (core/variable :later))))
        shift-decision (core/bind :lambda [[:later (fin previous)]]
                             (core/call :decision (fin-successor previous (core/variable :later))))
        recurse [:apply [:apply [:projection "PProd" 0 spine] shift] shift-decision]
        passed (core/bind :lambda [[:head head-prop]]
                     (core/app (str fin-check-name ".match_1") [core/one] previous predicate
                          (core/bind :lambda [[nil (check-type previous shift)]] step-output) recurse
                          (core/bind :lambda [[:index (fin previous)]
                                         [:failure (core/app "Not" [] (core/call :predicate (fin-successor previous (core/variable :index))))]]
                                (check-invalid successor predicate (fin-successor previous (core/variable :index))
                                               (core/variable :failure)))
                          (core/bind :lambda [[:checked (core/bind :forall [[:later (fin previous)]]
                                                         (core/call :predicate (fin-successor previous (core/variable :later))))]]
                                (check-valid successor predicate
                                             (core/app "Purelib.Data.Fin.casesDependent" [core/zero] previous predicate
                                                  (core/variable :head) (core/variable :checked))))))
        rejected (core/bind :lambda [[:failure (core/app "Not" [] head-prop)]]
                       (check-invalid successor predicate head (core/variable :failure)))
        empty-case (core/bind :lambda (conj (arguments base) [nil (below base)])
                         (check-valid base predicate
                                      (core/bind :lambda [[:index (fin base)]]
                                            (core/app "Fin.elim0" [core/zero] (core/call :predicate (core/variable :index)) (core/variable :index)))))
        next-case (core/bind :lambda (into [[:previous core/nat]] (conj (arguments successor) [:spine (below (core/succ previous))]))
                        (core/app "dite" [core/one] step-output head-prop (core/call :decision head) passed rejected))]
    [[fin-check-name 1 [1] 0 (core/bind :forall input result)
      (core/bind :lambda input (core/app "Nat.brecOn" [core/one] spine-motive size (core/constant helper) predicate decision))]
     [helper 1 [1] 0 (core/bind :forall helper-input (check-at size))
      (core/bind :lambda (into helper-input (arguments size))
            (core/app (str fin-check-name ".match_3") [core/one]
                 (core/bind :lambda input (core/arrow (below size) result))
                 size predicate decision empty-case next-case spine))]
     (fin-check-size-matcher)
     (fin-check-outcome-matcher)]))


(defn fin-check-evidence
  "Check the original bounded Fin scan, its predecessor and its supplied successor dictionary."
  [env]
  (let [pool (.-names ^purelib.artifacts.typed.Store (get-in env [:context :store]))
        records (fin-check-records)
        result-records (fin-check-result-records)
        spine (core/spine-records "Nat")
        failures (into (into (core/unmatched-family env pool) (core/unmatched-spine-product env pool))
                       (concat
                        (keep (fn [record]
                                (when-not (core/record-matches? env pool "Init.Prelude" record) (first record))) spine)
                        (keep (fn [record]
                                (when-not (core/record-matches? env pool fin-check-owner record) (first record))) records)
                        (keep (fn [[check record]]
                                (when-not (check env pool fin-check-owner record) (first record))) result-records)))]
    (if (seq failures)
      {:kind "construction_obligation" :rule fin-check-rule :unmatched_declarations failures
       :reason "the original finite predicate scan or one of its retained cases has unmatched evidence"}
      {:kind "conditional_construction" :rule fin-check-rule :owner fin-check-owner
       :recursor "Nat.brecOn" :kernel_recursor "Nat.rec" :recursive_projection ["PProd" 0]
       :base "valid without a decision at size zero"
       :step "apply the original supplied decision at index zero, then recurse on its successor restriction"
       :failure "retain zero immediately, or advance the retained tail index by one"
       :checked_declarations (into (into core/family-declarations ["PProd" "PProd.mk" "PUnit" "PUnit.unit"])
                                   (map first) (concat spine records (map second result-records)))
       :pending_contracts ["admitted original bounded index, zero and successor operations"
                           "actual supplied predicate, decision procedure and their dependencies"
                           "actual native worker, callback and caller ingress"]})))

