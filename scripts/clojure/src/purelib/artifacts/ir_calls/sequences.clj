(ns purelib.artifacts.ir-calls.sequences
  "Linear finite-body checks, direct call-sequence ownership and boxed partial-closure placement."
  (:require [purelib.artifacts.bytes :as b]
            [purelib.artifacts.ir-calls.core :as core]
            [purelib.artifacts.ir-flow :as flow]
            [purelib.artifacts.names :as names]))

(set! *warn-on-reflection* true)

(def linear-finite-body-rule "lean-original-ir-linear-finite-return-v2")

(def ^:private max-constructor-tag 243)

(def ^:private max-constructor-object-fields 255)

(defn- small-tagged-natural? [value]
  ;; Fits LEAN_MAX_SMALL_NAT even with a 32-bit size_t.
  (and (integer? value) (<= 0 value Integer/MAX_VALUE)))

(defn- object-constructor-step?
  [types type {:keys [constructor index object-fields usize-fields scalar-bytes arguments]}]
  (and (vector? constructor) (seq constructor)
       (= [0 0] [usize-fields scalar-bytes])
       (vector? arguments) (nat-int? object-fields) (= object-fields (count arguments))
       (if (zero? object-fields)
         (and (= :tagged type) (small-tagged-natural? index))
         (and (core/reference-types type) (nat-int? index) (<= index max-constructor-tag)
              (<= object-fields max-constructor-object-fields)
              (every? (fn [{:keys [kind variable]}]
                        (and (= :variable kind) (core/object-storage-types (types variable))))
                      arguments)))))

(defn- linear-finite-steps? [parameters result-type records]
  (let [formal-types (into {} (map (juxt :variable :type)) parameters)]
    (and (= (count formal-types) (count parameters))
         (core/object-storage-types result-type)
         (every? #(and (pos-int? (:variable %)) (core/reference-types (:type %))) parameters)
         (loop [pending (seq records) types formal-types]
           (when-let [{:keys [kind source variable type argument count check?]} (first pending)]
             (case kind
               :definition
               (and (pos-int? variable) (not (contains? types variable))
                    (case (:kind source)
                      :projection (and (core/reference-types type) (nat-int? (:index source))
                                       (core/reference-types (types (:container source))))
                      :string-literal (and (= type :object) (string? (:value source)))
                      :literal (and (= type :tagged) (small-tagged-natural? (:value source)))
                      :constructor (object-constructor-step? types type source)
                      false)
                    (recur (next pending) (assoc types variable type)))
               :inc
               (let [type (types variable)]
                 (and (= 1 count) (core/reference-types type) (or (= :object type) check?)
                      (recur (next pending) types)))
               :return
               (let [type (types (:variable argument))]
                 (and (nil? (next pending)) (= :variable (:kind argument))
                      (or (= result-type type)
                          (and (= :tobject result-type) (core/object-storage-types type)))))
               false))))))

(def linear-call-continuation-rule "lean-original-ir-single-call-linear-continuation-v1")

(def call-sequence-rule "lean-original-ir-direct-call-sequence-ownership-v1")

(defn- linear-call-continuation [row parameters result records calls]
  (let [[call] calls
        retained (filterv #(not= :erased (:type %)) parameters)
        projected (core/wire-named-call call)]
    (when (and (= 1 (count calls)) (<= 2 (count records))
               (= [:direct 0 []] ((juxt :kind :instruction :site) call))
               (core/reference-types (:result-type call))
               (= [projected] (:calls row))
               (= (mapv #(core/variable-argument (:variable %)) retained) (:arguments call))
               (= (count parameters) (count (set (map :variable parameters))))
               (every? #(pos-int? (:variable %)) parameters)
               (= :direct-result (get-in records [0 :source :kind]))
               (not-any? #(= (:variable %) (:result-variable call)) parameters)
               (core/object-storage-types result)
               (every? #(core/reference-types (:type %)) retained)
               (not-any? #(= :projection (get-in % [:source :kind])) (subvec records 1))
               (linear-finite-steps? [{:variable (:result-variable call) :type (:result-type call)}]
                 result (subvec records 1)))
      {:target (:target projected) :call projected
       :parameters (mapv #(select-keys % [:type :borrowed?]) retained)
       :call_result_type (:result-type call)})))

(defn- selected-call-count? [mode calls]
  (if (= :single-projected-tail mode) (= 1 (count calls)) (<= 2 (count calls))))

(defn- call-sequence-candidate [row steps calls mode]
  (when (and (selected-call-count? mode calls)
             (every? #(and (= :direct (:kind %)) (seq (:arguments %))) calls)
             (not-any? #(= (:name_parts row) (names/parts (:target %))) calls)
             (= (mapv core/wire-named-call calls) (:calls row))
             (every? (fn [{:keys [kind source]}]
                       (or (not= :definition kind) (#{:projection :literal :direct-result} (:kind source))))
                     steps))
    {:rule call-sequence-rule :calls (:calls row)}))

(defn original-finite-body-observer
  "Check local linear IR progress. With call checking enabled, also return
  direct-call candidates for validation against independently checked callees.
  Native realization, initialization and caller contracts remain separate.
  An independently selected single projected tail may request that mode."
  [context capacity & [include-calls?]]
  (let [load-table (core/module-table {:context context} capacity)
        pool (.-names ^purelib.artifacts.typed.Store (:store context))]
    (fn [{:keys [owner name_parts artifact interpreter_parts] :as row} & [mode]]
      (when-let [[^purelib.artifacts.imports.Module ir table] (load-table owner)]
        (when-let [[kind fields pointer] (get table (names/query pool name_parts))]
          (let [region (core/declaration-region ir pointer)]
            (when (and (= kind 0) (= artifact (assoc (core/part-identity region) :pointer pointer))
                       (= interpreter_parts (mapv core/part-identity (.-roots ir))))
              (let [^purelib.artifacts.typed.Decoder decoder (.-decoder ir)
                    parameters (mapv #(core/parameter decoder %) (b/array-pointers (.-parts decoder) (nth fields 1)))
                    result (core/ir-type decoder (nth fields 2))
                    body (nth fields 3)
                    {:keys [calls records linear-rc-return]} (core/body-calls decoder body :finite-body)
                    steps (when linear-rc-return
                            (mapv (fn [record]
                                    (cond-> record
                                      (= :constructor (get-in record [:source :kind]))
                                      (update-in [:source :constructor] names/parts)))
                                  records))
                    proof (when steps
                            (cond
                              (and (empty? calls) (linear-finite-steps? parameters result steps))
                              {:rule linear-finite-body-rule}

                              include-calls?
                              (or (when-some [continuation (linear-call-continuation row parameters result steps calls)]
                                    {:rule linear-call-continuation-rule :continuation continuation})
                                  (call-sequence-candidate row steps calls mode))))]
                (when proof
                  (b/verify! region)
                  (assoc proof :owner owner :name_parts name_parts :artifact artifact
                         :interpreter_parts interpreter_parts :body_pointer body :parameters parameters
                         :result_type result :steps steps))))))))))

(defn original-nullary-call-observer
  "Read the original direct nullary object-returning sites in a reached body."
  [context capacity]
  (let [load-table (core/module-table {:context context} capacity)
        pool (.-names ^purelib.artifacts.typed.Store (:store context))]
    (fn [{:keys [owner name_parts artifact interpreter_parts boundary]}]
      (when (nil? boundary)
        (when-let [[^purelib.artifacts.imports.Module ir table] (load-table owner)]
          (when-let [[kind fields pointer] (get table (names/query pool name_parts))]
            (let [region (core/declaration-region ir pointer)]
              (when (and (= 0 kind) (= artifact (assoc (core/part-identity region) :pointer pointer))
                         (= interpreter_parts (mapv core/part-identity (.-roots ir))))
                (let [body (core/body-calls (.-decoder ir) (nth fields 3) :sites)
                      sites (into [] (comp (filter #(and (= :direct (:kind %)) (empty? (:arguments %))
                                                        (= :object (:result-type %))))
                                           (map core/wire-named-call))
                                  (:calls body))]
                  (b/verify! region)
                  sites)))))))))

(def nullary-string-rule "lean-original-ir-nullary-string-return-v1")

(defn check-nullary-string-return
  "Bind an exact original nullary direct call to its string-returning body.

  The arguments are the decoded caller, one of its calls, the decoded target
  and the target's checked finite-body observation. Native selection, runtime
  initialization and interpreter effects are separate obligations."
  [caller call target body]
  (let [identity #(select-keys % [:owner :name_parts :artifact :interpreter_parts])
        [definition result] (:steps body)
        value (get-in definition [:source :value])]
    (when (and (nil? (:boundary caller)) (nil? (:boundary target))
               (= (:target call) (:name_parts target))
               (= 1 (count (filter #{call} (:calls caller))))
               (= ["direct" [] "object"] ((juxt :kind :arguments :result-type) call))
               (empty? (:calls target)) (empty? (:shared_sites target))
               (= (identity target) (identity body))
               (= linear-finite-body-rule (:rule body))
               (= [] (:parameters body)) (= :object (:result_type body))
               (= 2 (count (:steps body)))
               (= [:definition :object :string-literal]
                  [(:kind definition) (:type definition) (get-in definition [:source :kind])])
               (pos-int? (:variable definition)) (string? value)
               (= [:return {:kind :variable :variable (:variable definition)}]
                  ((juxt :kind :argument) result)))
      {:rule nullary-string-rule :caller (identity caller) :call call :target (identity target)
       :body_pointer (:body_pointer body) :value value
       :premises ["original-interpreter-selection-and-successful-string-literal-creation"]})))

(defn original-call-signature-observer
  "Read the retained interface of an original reached direct callee.

  For a call outside the projected project, the caller supplies the resolved
  original owner and independently checks the returned parts against its inputs."
  [context capacity]
  (let [load-table (core/module-table {:context context} capacity)
        pool (.-names ^purelib.artifacts.typed.Store (:store context))]
    (fn [{:keys [owner name_parts artifact interpreter_parts boundary]}]
      (when (contains? #{nil "extern" "outside-project"} boundary)
        (when-let [[^purelib.artifacts.imports.Module ir table] (load-table owner)]
          (when-let [[kind fields pointer] (get table (names/query pool name_parts))]
            (let [region (core/declaration-region ir pointer)
                  identity (assoc (core/part-identity region) :pointer pointer)
                  parts (mapv core/part-identity (.-roots ir))]
              (when (case boundary
                      "outside-project" true
                      (and (= kind (if (= "extern" boundary) 1 0))
                           (= artifact identity) (= interpreter_parts parts)))
                (let [decoder (.-decoder ir)]
                  (b/verify! region)
                  {:owner owner :name_parts name_parts :artifact identity :interpreter_parts parts
                   :kind (if (= 1 kind) :extern :function)
                   :parameters (mapv #(core/parameter decoder %) (b/array-pointers (.-parts ^purelib.artifacts.typed.Decoder decoder) (nth fields 1)))
                   :result_type (core/ir-type decoder (nth fields 2))})))))))))

(def ^:private call-sequence-types (conj core/object-storage-types :uint8))

(defn- call-value-fits? [given needed]
  (or (= given needed) (and (= :tobject needed) (core/object-storage-types given))))

(defn- live-call-value? [values variable]
  (loop [variable variable]
    (when-some [{:keys [type owned borrowed? container]} (values variable)]
      (if (or (not (core/reference-types type)) (pos? owned) borrowed?)
        true
        (recur container)))))

(defn- take-call-value [values variable]
  (when (live-call-value? values variable)
    (let [{:keys [type owned]} (values variable)]
      (if (core/reference-types type)
        (when (pos? owned) (update-in values [variable :owned] dec))
        values))))

(defn- owned-call-value [type origin]
  {:type type :origin origin :owned (if (core/reference-types type) 1 0)})

(defn- sequence-call [values result-type call callee]
  (let [arguments (:arguments call)
        formals (:parameters callee)
        pairs (mapv vector arguments formals)]
    (when (and (= (:target call) (:name_parts callee))
               (= (count arguments) (count formals))
               (call-sequence-types (:result_type callee))
               (call-value-fits? (:result_type callee) result-type)
               (every? (fn [[{:keys [kind variable]} formal]]
                         (and (= "variable" kind) (call-sequence-types (:type formal))
                              (live-call-value? values variable)
                              (call-value-fits? (get-in values [variable :type]) (:type formal))))
                       pairs))
      (when-let [remaining (reduce (fn [state [{:keys [variable]} formal]]
                                    (if (:borrowed? formal)
                                      state
                                      (or (take-call-value state variable) (reduced nil))))
                                  values pairs)]
        (when (every? (fn [[{:keys [variable]} formal]]
                        (or (not (:borrowed? formal)) (live-call-value? remaining variable))) pairs)
          [remaining
           (assoc call :callee callee
                       :operands (mapv (fn [[{:keys [variable]} formal]]
                                        (assoc (select-keys (values variable) [:type :origin])
                                               :variable variable :formal formal))
                                      pairs))])))))

(defn check-call-sequence
  "Bind operand origin, ownership and result transport for a linear direct-call sequence.

  The ordered original callees must themselves preserve borrowed storage,
  consume owned arguments, and return one owned value or the declared scalar.
  The explicit single projected tail mode is for an independently selected call.
  This checks no callee's actual termination, implementation, or native entry."
  [{:keys [rule parameters result_type steps calls] :as candidate} signatures & [mode]]
  (let [values (into {} (map (fn [{:keys [variable type borrowed?]}]
                              [variable (cond-> (owned-call-value type {:kind :parameter :variable variable})
                                          borrowed? (assoc :borrowed? true :owned 0))])) parameters)]
    (when (and (= rule call-sequence-rule) (call-sequence-types result_type)
               (= (count parameters) (count values))
               (every? #(and (pos-int? (:variable %)) (call-sequence-types (:type %))) parameters))
      (loop [remaining steps pending calls values values observed []]
        (when-let [{:keys [kind source variable type instruction argument check? persistent?] amount :count} (first remaining)]
          (let [tail (next remaining)]
            (case kind
              :definition
              (when (and (pos-int? variable) (not (contains? values variable)) (call-sequence-types type))
                (let [origin {:kind (:kind source) :instruction instruction}]
                  (case (:kind source)
                    :projection (let [{:keys [container index]} source]
                                  (when (and (core/reference-types (get-in values [container :type]))
                                             (live-call-value? values container) (core/reference-types type) (nat-int? index))
                                    (recur tail pending (assoc values variable {:type type :owned 0 :container container
                                                     :origin (assoc origin :container container :index index)}) observed)))
                    :literal (when (and (= :tagged type) (small-tagged-natural? (:value source)))
                               (recur tail pending (assoc values variable
                                                      (owned-call-value type (assoc origin :value (:value source)))) observed))
                    :direct-result (let [call (first pending)]
                                     (when (and (= [instruction variable (name type) (names/parts (:target source))]
                                                   ((juxt :instruction :result-variable :result-type :target) call))
                                                (= (mapv #(update % :kind name) (:arguments source)) (:arguments call)))
                                       (when-let [[state site] (sequence-call values type call (signatures (:target call)))]
                                         (recur tail (next pending) (assoc state variable (owned-call-value type origin))
                                                (conj observed site)))))
                    nil)))
              (:inc :dec)
              (when (and (= 1 amount) (not persistent?) (live-call-value? values variable)
                         (let [type (get-in values [variable :type])]
                           (or (= :object type) (and (= :tobject type) check?))))
                (when-let [state (if (= :inc kind) (update-in values [variable :owned] inc)
                                    (take-call-value values variable))]
                  (recur tail pending state observed)))
              :return
              (let [result (:variable argument)]
                (when (and (nil? tail) (empty? pending) (selected-call-count? mode observed)
                           (= :variable (:kind argument))
                           (call-value-fits? (get-in values [result :type]) result_type))
                  (when-let [state (take-call-value values result)]
                    (when (every? #(zero? (:owned %)) (vals state))
                      (assoc candidate :calls observed :maximum_local_instructions (count steps)
                                       :result (assoc (select-keys (values result) [:type :origin]) :variable result))))))
              nil)))))))

(def partial-closure-rule "lean-original-ir-boxed-partial-closure-placement-v1")

(defn- boxed-closure-signature? [target {:keys [name_parts kind parameters result_type artifact interpreter_parts]}]
  ;; The pinned ordinary lean_apply_N ABI passes boxed words for up to 16 arguments.
  (and (= target name_parts) (= :function kind) (:pointer artifact) (seq interpreter_parts)
       (<= 1 (count parameters) 16) (core/object-storage-types result_type)
       (every? #(and (core/object-storage-types (:type %)) (not (:borrowed? %))) parameters)))

(defn- variable-uses [records calls variable]
  (let [sites (into {} (map (juxt :instruction identity)) calls)]
    (into [] (mapcat (fn [record]
                       (let [use (or (sites (:instruction record))
                                     (when (= :jump (:kind record)) record)
                                     (core/noncall-use record))]
                         (cond-> (into [] (keep-indexed (fn [slot operand]
                                                         (when (= variable (:variable operand)) [use slot])))
                                        (:arguments use))
                           (= variable (:function-variable use)) (conj [use :function]))))) records)))

(defn- observed-linear-steps? [site records]
  (every? (fn [{:keys [kind source] :as record}]
            (and (= site (:site record))
                 (#{:definition :inc :dec :delete-object :object-field-store :constructor-tag-store
                    :usize-field-store :scalar-field-store} kind)
                 (not= :unsupported-expression (:kind source)))) records))

(defn- owned-capture-count [capture-site records calls arguments origin body-parameters signatures]
  (let [{:keys [instruction site]} capture-site
        variable (:variable arguments)
        parameter (some #(when (= variable (:variable %)) %) body-parameters)
        projection? (= :projection (:kind origin))
        same-site? (or (and (empty? site) (= :entry-parameter (:kind origin)) parameter)
                       (and projection? (= site (:site origin))))
        start (if projection? (:instruction origin) -1)
        local-path (filterv #(< start (:instruction %) instruction) records)
        uses (variable-uses local-path calls variable)
        initial (if (and parameter (not (:borrowed? parameter))) 1 0)]
    (when (and same-site? (observed-linear-steps? site local-path)
               (or (not projection?)
                   (let [first-step (first local-path)]
                     (and (= [:inc variable] ((juxt :kind :variable) first-step))
                          (= (inc start) (:instruction first-step))))))
      (reduce (fn [credit [{:keys [kind target check? persistent? source arguments] amount :count} slot]]
                (let [updated (case kind
                                :inc (when (and (= amount 1) (not persistent?)
                                                (or (= :object (:type origin)) check?))
                                       (inc credit))
                                :definition (when (and (pos? credit) (= :projection (:kind source))) credit)
                                :direct (let [formals (:parameters (signatures (names/parts target)))
                                              formal (get formals slot)]
                                          (when (and (= (count arguments) (count formals))
                                                     (pos? credit) (core/object-storage-types (:type formal)))
                                            (if (:borrowed? formal) credit (dec credit))))
                                nil)]
                  (if (some? updated) updated (reduced nil))))
              initial uses))))

(defn- closure-placement [closure captured-origins records calls parameters signatures]
  (let [{:keys [kind target instruction site result-type result-variable arguments]} closure
        target-parts (names/parts target)
        matching (signatures target-parts)
        formals (:parameters matching)
        matching-node (get records instruction)
        uses (variable-uses records calls result-variable)
        [[consumer position]] uses
        receiver (when (= :direct (:kind consumer)) (signatures (names/parts (:target consumer))))
        captures (mapv :variable arguments)]
    (when (and (= :partial kind) (= :object result-type) (boxed-closure-signature? target-parts matching)
               (< (count arguments) (count formals)) (= (count arguments) (count captured-origins))
               (= (count captures) (count (set captures)))
               (= (select-keys closure [:instruction :site :pointer]) (select-keys matching-node [:instruction :site :pointer]))
               (= [:closure-result target arguments] ((juxt :kind :target :arguments) (:source matching-node)))
               (= 1 (count uses)) (= site (:site consumer)) (< instruction (:instruction consumer))
               (observed-linear-steps? site (subvec records (inc instruction) (:instruction consumer))))
      (let [credits (mapv (fn [argument {:keys [origin forwarding]} formal]
                            (when (and (= :variable (:kind argument)) (core/object-storage-types (:type origin))
                                       (= (:variable origin) (:variable argument)) (empty? forwarding)
                                       (or (not= :tagged (:type formal)) (= :tagged (:type origin))))
                              (owned-capture-count closure records calls argument origin parameters signatures)))
                          arguments captured-origins formals)
            node (get records (:instruction consumer))
            source (:source node)
            placement
            (case (:kind consumer)
              :return (when (= {:kind :variable :variable result-variable} (:argument node))
                        {:kind :return :instruction (:instruction consumer)})
              :definition (when (and (= :constructor (:kind source)) (= :object (:type node))
                                     (= 0 (:usize-fields source) (:scalar-bytes source))
                                     (= (:object-fields source) (count (:arguments source)))
                                     (= {:kind :variable :variable result-variable} (get (:arguments source) position))
                                     (= [:return (:variable node)]
                                        ((juxt :kind #(get-in % [:argument :variable])) (get records (inc (:instruction consumer))))))
                                {:kind :constructor-slot :constructor (names/parts (:constructor source))
                                 :instruction (:instruction consumer) :field position
                                 :object-fields (:object-fields source)})
              :direct (let [formal (get (:parameters receiver) position)]
                        (when (and (:artifact receiver) (= (count (:arguments consumer)) (count (:parameters receiver)))
                                   (core/reference-types (:type formal)) (not (:borrowed? formal)))
                          {:kind :direct-argument :callee (select-keys receiver [:name_parts :owner :artifact :interpreter_parts])
                           :instruction (:instruction consumer) :formal position}))
              nil)]
        (when (and placement (every? pos-int? credits))
          {:partial-site instruction :pointer (:pointer closure) :site site :target target-parts :target-artifact (:artifact matching)
           :target-interpreter-parts (:interpreter_parts matching) :arity (count formals)
           :remaining (- (count formals) (count arguments)) :capture-order captures
           :capture-origins (mapv #(select-keys (:origin %) [:kind :container :index :variable :type :instruction]) captured-origins)
           :owned_before credits :placement placement})))))

(defn original-partial-closure-observer
  "Read original partial-application sites and their local operand origins."
  [context capacity]
  (let [load-table (core/module-table {:context context} capacity)
        pool (.-names ^purelib.artifacts.typed.Store (:store context))]
    (fn [{:keys [owner name_parts artifact interpreter_parts calls] :as row}]
      (when-let [[^purelib.artifacts.imports.Module module table] (load-table owner)]
        (when-let [[kind fields pointer] (get table (names/query pool name_parts))]
          (let [region (core/declaration-region module pointer)]
            (when (and (= kind 0) (= artifact (assoc (core/part-identity region) :pointer pointer))
                       (= interpreter_parts (mapv core/part-identity (.-roots module))))
              (let [^purelib.artifacts.typed.Decoder decoder (.-decoder module)
                    parameters (mapv #(core/parameter decoder %) (b/array-pointers (.-parts decoder) (nth fields 1)))
                    {:keys [records shared] original :calls} (core/body-calls decoder (nth fields 3) :finite-body)
                    sites (filterv #(= :partial (:kind %)) original)]
                (when (and (empty? shared) (seq sites) (core/object-storage-types (core/ir-type decoder (nth fields 2)))
                           (= (mapv :instruction records) (vec (range (count records))))
                           (= (mapv core/wire-named-call sites) (filterv #(= "partial" (:kind %)) calls)))
                  (b/verify! region)
                  (assoc (select-keys row [:owner :name_parts :artifact :interpreter_parts])
                         :parameters parameters :records records :calls original
                         :sites (:uses (flow/observe parameters sites records false))))))))))))

(defn check-partial-closure-placements
  "Check exact boxed closure captures and their first original consumer.

  Each object-word capture follows its original ownership-bearing path to the
  corresponding prefix slot. Closure creation requires the selected original
  boxed target, canonical values and successful runtime operations. Calls may
  consume the resulting closure without justifying its later invocation."
  [{:keys [parameters records calls sites] :as candidate} signatures]
  (into []
        (keep (fn [site]
                (when-some [placement (closure-placement site (:operand-origins site) records calls parameters signatures)]
                  (assoc placement :rule partial-closure-rule
                         :source (select-keys candidate [:owner :name_parts :artifact :interpreter_parts])))))
        sites))
