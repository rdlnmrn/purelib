(ns purelib.artifacts.ir-calls.core
  "Core Lean IR decoding, body traversal, extern inspection and declaration observation."
  (:require [purelib.artifacts.bytes :as b]
            [purelib.artifacts.imports :as imports]
            [purelib.artifacts.ir-flow :as flow]
            [purelib.artifacts.names :as names]
            [purelib.artifacts.observations :as obs]
            [purelib.artifacts.typed :as typed])
  (:import [java.util HashMap HashSet LinkedHashMap]
           [java.util.concurrent ConcurrentHashMap]))

(set! *warn-on-reflection* true)

(defonce ^:private ^ConcurrentHashMap shared-ir-entries-cache (ConcurrentHashMap.))
(defonce ^:private ^ConcurrentHashMap shared-ir-closure-obs-cache (ConcurrentHashMap.))

(defn- cache-put! [^ConcurrentHashMap cache key value]
  (when (< (.size cache) 65536)
    (.putIfAbsent cache key value))
  value)

(def body-shapes
  [[4 0] [4 0] [4 0] [3 0] [4 0] [6 0] [3 2] [3 2] [2 0] [4 0] [1 0] [2 0]])

(def ^:private expression-shapes
  [[2 0] [2 0] [3 1] [2 0] [2 0] [3 0] [2 0] [2 0] [2 0] [2 0] [1 0] [1 0] [1 0]])

(def ^:private scalar-types
  [:float :uint8 :uint16 :uint32 :uint64 :usize :erased :object :tobject :float32 nil nil :tagged :void])

(defn- tag [parts pointer]
  (let [[region offset] (b/locate parts pointer)] (b/u8 region (+ offset 7))))

(defn constructor [parts pointer shapes]
  (let [tag (tag parts pointer)
        [fields scalars] (get shapes tag)]
    (b/require! fields "unsupported Lean IR constructor")
    (let [[region offset fields] (b/ctor parts pointer tag fields scalars)
          flags (when (pos? scalars) (mapv #(b/u8 region (+ offset %)) (range scalars)))]
      (b/require! (every? #{0 1} flags) "invalid scalar flag in retained Lean IR")
      [tag fields flags])))

(defn name-key [^purelib.artifacts.typed.Decoder decoder pointer]
  (imports/decode-name decoder (long pointer)))

(defn- optional-name [^purelib.artifacts.typed.Decoder decoder pointer]
  (when-not (= 1 pointer)
    (name-key decoder (first (nth (b/ctor (.-parts decoder) pointer 1 1 0) 2)))))

(defn ir-type [^purelib.artifacts.typed.Decoder decoder pointer]
  (if (odd? pointer)
    (let [type (get scalar-types (unsigned-bit-shift-right pointer 1))]
      (b/require! type "invalid immediate Lean IR type")
      type)
    (let [parts (.-parts decoder) kind (tag parts pointer)]
      (b/require! (#{10 11} kind) "invalid aggregate Lean IR type")
      (let [[_ _ [name fields]] (b/ctor parts pointer kind 2 0)]
        {:kind (if (= kind 10) :struct :union)
         :name (if (= kind 10) (optional-name decoder name) (name-key decoder name))
         :field-count (count (b/array-pointers parts fields))
         :pointer pointer}))))

(defn parameter [^purelib.artifacts.typed.Decoder decoder pointer]
  (let [[region offset [variable type]] (b/ctor (.-parts decoder) pointer 0 2 1)
        borrow (b/u8 region offset)]
    (b/require! (#{0 1} borrow) "invalid Lean IR parameter borrow flag")
    {:variable (typed/integer-value decoder variable false)
     :borrowed? (= 1 borrow)
     :type (ir-type decoder type)}))

(defn variable-argument [variable]
  {:kind :variable :variable variable})

(defn- argument [^purelib.artifacts.typed.Decoder decoder pointer]
  (if (= pointer 3)
    {:kind :erased}
    (variable-argument
      (typed/integer-value decoder (first (nth (b/ctor (.-parts decoder) pointer 0 1 0) 2)) false))))

(defn- arguments [^purelib.artifacts.typed.Decoder decoder pointer]
  (mapv #(argument decoder %) (b/array-pointers (.-parts decoder) pointer)))

(defn- call-site [decoder ordinal site pointer fields expr expression]
  (let [[operand args] expression]
    (merge {:kind (case (int expr) 6 :direct 7 :partial :indirect)
            :instruction ordinal :site site :pointer pointer
            :result-variable (typed/integer-value decoder (first fields) false)
            :result-type (ir-type decoder (second fields))
            :arguments (arguments decoder args)}
           (if (= expr 8)
             {:function-variable (typed/integer-value decoder operand false)}
             {:target (name-key decoder operand)}))))

(defn next-bodies [^purelib.artifacts.typed.Decoder decoder kind fields site ordinal detailed?]
  (let [parts (.-parts decoder)]
    (case (int kind)
      1 (mapv (fn [child part]
                [child (if detailed? (conj site {:kind :join :instruction ordinal :part part}) site) false])
              (subvec fields 2) [:body :continuation])
      9 (mapv (fn [index alt]
                (let [[alternative fields] (constructor parts alt [[2 0] [1 0]])]
                  [(peek fields)
                   (if detailed?
                     (conj site {:kind :case :instruction ordinal :alternative index
                                 :arm (if (zero? alternative) :constructor :default)})
                     site)
                   false]))
              (range) (b/array-pointers parts (peek fields)))
      (if (< kind 9) [[(peek fields) site false]] []))))

(defn case-alternatives [parts alternatives observe]
  (mapv (fn [alt]
          (let [[kind [info]] (constructor parts alt [[2 0] [1 0]])]
            (when (zero? kind)
              (observe (nth (b/ctor parts info 0 5 0) 2)))))
        (b/array-pointers parts alternatives)))

(defn- flow-record [decoder ordinal site pointer kind fields flags expr expression call]
  (let [parts (.-parts ^purelib.artifacts.typed.Decoder decoder)
        number #(typed/integer-value decoder % false)
        origin {:instruction ordinal :site site :pointer pointer}]
    (case (int kind)
      0 (assoc origin :kind :definition :variable (number (first fields))
               :type (ir-type decoder (second fields))
               :source (case (int expr)
                         0 (let [[_ _ [name index object-fields usize-fields scalar-bytes]]
                                 (b/ctor parts (first expression) 0 5 0)]
                             {:kind :constructor :constructor (name-key decoder name)
                              :index (number index) :object-fields (number object-fields)
                              :usize-fields (number usize-fields) :scalar-bytes (number scalar-bytes)
                              :arguments (arguments decoder (second expression))})
                         3 {:kind :projection :index (number (first expression))
                            :container (number (second expression))}
                         6 (assoc (select-keys call [:target :arguments]) :kind :direct-result)
                         7 (assoc (select-keys call [:target :arguments]) :kind :closure-result)
                         8 (assoc (select-keys call [:function-variable :arguments]) :kind :indirect-result)
                         9 {:kind :scalar-box :scalar-type (ir-type decoder (first expression))
                            :arguments [(variable-argument (number (second expression)))]}
                         10 {:kind :scalar-unbox :arguments [(variable-argument (number (first expression)))]}
                         11 (let [[literal [value]] (constructor parts (first expression) [[1 0] [1 0]])]
                              (if (zero? literal) {:kind :literal :value (number value)}
                                {:kind :string-literal :value (b/string-value parts value false)}))
                         12 {:kind :is-shared :container (number (first expression))}
                         {:kind :unsupported-expression :tag expr}))
      1 (assoc origin :kind :join :join (number (first fields))
               :parameters (mapv #(parameter decoder %) (b/array-pointers parts (second fields))))
      2 (let [[container index value] fields]
          (assoc origin :kind :object-field-store :container (number container)
                 :index (number index) :value (argument decoder value)))
      3 (let [[container index] fields]
          (assoc origin :kind :constructor-tag-store :container (number container) :index (number index)))
      4 (let [[container index value] fields]
          (assoc origin :kind :usize-field-store :container (number container) :index (number index)
                 :value (variable-argument (number value))))
      5 (let [[container index offset value type] fields]
          (assoc origin :kind :scalar-field-store :container (number container) :index (number index)
                 :offset (number offset) :type (ir-type decoder type) :value (variable-argument (number value))))
      (6 7) (let [[variable amount] fields
                  [check persistent] flags]
              (assoc origin :kind (if (= kind 6) :inc :dec)
                     :variable (number variable) :count (number amount)
                     :check? (= 1 check) :persistent? (= 1 persistent)))
      8 (assoc origin :kind :delete-object :container (number (first fields)))
      9 (assoc origin :kind :case :variable (number (second fields))
               :type (ir-type decoder (nth fields 2))
               :alternatives
               (case-alternatives parts (peek fields) #(number (second %))))
      10 (assoc origin :kind :return :argument (argument decoder (first fields)))
      11 (assoc origin :kind :jump :join (number (first fields))
                :arguments (arguments decoder (second fields)))
      nil)))

(defn- linear-return [ordinal records shared step-kinds]
  (when (and (empty? shared) (= ordinal (count records))
             (= :return (:kind (peek records)))
             (every? #(and (step-kinds (:kind %)) (= [] (:site %))) (pop records)))
    (select-keys (peek records) [:instruction :argument])))

(defn body-calls [^purelib.artifacts.typed.Decoder decoder body mode]
  (let [parts (.-parts decoder)
        detailed? (or (true? mode) (= :finite-body mode))
        sites? (or detailed? (= :sites mode))]
    (loop [pending [[body [] nil]] active #{} seen {} targets #{} indirect? false
           calls [] records [] shared [] ordinal 0]
      (if-let [[ptr site completed] (peek pending)]
        (let [pending (pop pending)]
          (cond
            completed
            (let [terminal (if-some [next (:cleanup-next completed)] (get seen next) (:return completed))]
              (recur pending (disj active ptr) (assoc seen ptr terminal) targets indirect? calls records shared ordinal))
            (contains? seen ptr)
            (recur pending active seen targets indirect? calls records
                   (cond-> shared
                     sites? (conj (cond-> {:site site :entry ptr}
                                    detailed? (assoc :return (get seen ptr)))))
                   ordinal)
            (odd? ptr) (do (b/require! (= ptr 25) "invalid immediate Lean IR body")
                           (recur pending active seen targets indirect? calls records shared (inc ordinal)))
            :else
            (let [[kind fields flags] (constructor parts ptr body-shapes)
                  _ (b/require! (not (active ptr)) "cyclic retained Lean IR body")
                  [expr expression] (when (zero? kind) (constructor parts (nth fields 2) expression-shapes))
                  targets (if (#{6 7} expr) (conj targets (name-key decoder (first expression))) targets)
                  call (when (and sites? (#{6 7 8} expr))
                         (call-site decoder ordinal site ptr fields expr expression))
                  record (when detailed? (flow-record decoder ordinal site ptr kind fields flags expr expression call))
                  ;; RC adjustments ending in a return cannot hide a second
                  ;; definition, decision, call or jump at the reused site.
                  completed (if detailed?
                              (case (int kind)
                                10 {:return (select-keys record [:instruction :pointer :argument])}
                                (6 7) {:cleanup-next (peek fields)}
                                {})
                              {})
                  next (next-bodies decoder kind fields site ordinal sites?)]
              (recur (into (conj pending [ptr site completed]) (rseq next)) (conj active ptr) seen
                     targets (or indirect? (= expr 8)) (cond-> calls call (conj call))
                     (cond-> records record (conj record)) shared (inc ordinal)))))
        (cond-> {:targets targets :indirect? indirect?}
          sites? (assoc :calls calls :shared shared)
          detailed? (assoc :records records)
          (and detailed? (linear-return ordinal records shared #{:definition}))
          (assoc :straight-line-return (select-keys (peek records) [:instruction :argument]))
          (= :finite-body mode) (assoc :linear-rc-return (linear-return ordinal records shared #{:definition :inc :dec})))))))

(def declaration-extension "Lean.IR.declMapExt")

(defn entries
  ([module] (entries module nil false false))
  ([^purelib.artifacts.imports.Module module part unique? required?]
   (imports/verify-module-regions! module)
   (let [ck (imports/module-cache-key module [:ir-ent part (boolean unique?) (boolean required?)])]
     (or (when ck (.get shared-ir-entries-cache ck))
         (let [^purelib.artifacts.typed.Decoder decoder (.-decoder module) parts (.-parts decoder)
               table (reduce (fn [out pointer]
                               (let [[tag fields] (constructor parts pointer [[5 0] [4 0]])
                                     key (name-key decoder (first fields))]
                                 (b/require! (not (contains? out key)) "duplicate retained Lean IR declaration")
                                 (assoc out key [tag fields pointer])))
                             {} (obs/extension-entries module declaration-extension part unique? required?))]
           (when ck (cache-put! shared-ir-entries-cache ck table))
           table)))))

(defn module-table
  ([env] (module-table env nil))
  ([env capacity]
   (let [^HashMap tables (if capacity (LinkedHashMap. 16 0.75 true) (HashMap.))]
     (when capacity (b/require! (pos-int? capacity) "retained module table capacity must be positive"))
     (fn [owner]
       (when owner
         (when-not (.containsKey tables owner)
           (when (and capacity (= capacity (.size tables)))
             (let [oldest (.iterator (.keySet tables))]
               (.next oldest)
               (.remove oldest)))
           (.put tables owner
                 (when-let [ir (imports/load! (:context env) owner true)]
                   [ir (entries ir)])))
         (.get tables owner))))))

(defn lookup
  "Project named/indirect dependencies for conservative source-role attribution."
  [env]
  (let [^HashMap owners (:owners env) load-table (module-table env)]
    (fn [name]
      (when-let [[^purelib.artifacts.imports.Module ir table] (load-table (.get owners name))]
        (when-let [[kind fields] (get table name)]
          (if (= kind 1)
            {:targets #{} :extern? true}
            (body-calls (.-decoder ir) (nth fields 3) false)))))))

(defn- extern-entries [^purelib.artifacts.typed.Decoder decoder pointer]
  (let [parts (.-parts decoder)]
    (loop [pending pointer seen #{} entries []]
      (if (= pending 1)
        entries
        (let [_ (b/require! (not (seen pending)) "cyclic Lean IR extern entry list")
              [_ _ [entry next]] (b/ctor parts pending 1 2 0)
              value (if (= entry 7)
                      {:kind :opaque}
                      (let [[kind [backend text]] (constructor parts entry [[1 0] [2 0] [2 0]])]
                        (cond-> {:kind (case (int kind) 0 :adhoc 1 :inline 2 :standard)
                                 :backend (name-key decoder backend)}
                          (= kind 1) (assoc :pattern (b/string-value parts text false))
                          (= kind 2) (assoc :symbol (b/string-value parts text false)))))]
          (recur next (conj seen pending) (conj entries value)))))))

(defn- c-extern? [{:keys [kind backend]}]
  (or (= kind :opaque)
      (#{[[1 "all"]] [[1 "c"]]} (names/parts backend))))

(defn noncall-use [{:keys [kind type variable source argument container value] :as record}]
  (when-some [arguments (case kind
                          (:case :inc :dec) [(variable-argument variable)]
                          :return [argument]
                          (:object-field-store :usize-field-store :scalar-field-store) [(variable-argument container) value]
                          (:constructor-tag-store :delete-object) [(variable-argument container)]
                          :definition (case (:kind source)
                                        (:constructor :scalar-box :scalar-unbox) (:arguments source)
                                        :projection (when (#{:object :tobject} type)
                                                      [(variable-argument (:container source))])
                                        :is-shared [(variable-argument (:container source))]
                                        nil)
                          nil)]
    (assoc record :arguments arguments)))

(defn part-identity [^purelib.artifacts.bytes.Region part]
  {:path (str (.-path part)) :sha256 (.-sha part)})

(defn declaration-region ^purelib.artifacts.bytes.Region [^purelib.artifacts.imports.Module ir pointer]
  (let [^purelib.artifacts.typed.Decoder decoder (.-decoder ir)
        [region] (b/locate (.-parts decoder) pointer)]
    (b/require! (some #(identical? region %) (.-roots ir))
                "physical interpreter declaration belongs to a different artifact")
    region))

(defn closure-observer
  "Return fast physical IR observers for complete execution-closure auditing.

  Provides :module-declarations (nil if the owner lacks a compiled .ir artifact,
  otherwise the vector of retained IR declaration names) and :observe (which
  returns exact extern bindings/ABI, function direct+partial callees and IR
  sorry pointers without full SSA flow reconstruction)."
  [env]
  (let [^HashMap owners (:owners env)
        load-table (module-table env)
        verified-ir (HashSet.)
        obs-caches (HashMap.)
        mod-obs-cache (fn [^purelib.artifacts.imports.Module ir owner]
                        (when (.add verified-ir ir)
                          (imports/verify-module-regions! ir))
                        (or (.get obs-caches ir)
                            (when-let [ck (imports/module-cache-key ir [:ir-obs owner])]
                              (let [m (or (.get shared-ir-closure-obs-cache ck)
                                          (let [fresh (ConcurrentHashMap.)]
                                            (if (< (.size shared-ir-closure-obs-cache) 65536)
                                              (or (.putIfAbsent shared-ir-closure-obs-cache ck fresh) fresh)
                                              fresh)))]
                                (.put obs-caches ir m)
                                m))))]
    {:module-declarations
     (fn [owner]
       (when-let [[_ table] (load-table owner)]
         (vec (keys table))))
     :observe
     (fn [name]
       (let [owner (.get owners name)
             [^purelib.artifacts.imports.Module ir table] (load-table owner)]
         (if-let [[kind fields pointer] (get table name)]
           (let [^ConcurrentHashMap mcache (mod-obs-cache ir owner)]
             (or (when mcache (.get mcache name))
                 (let [^purelib.artifacts.typed.Decoder decoder (.-decoder ir)
                       region (declaration-region ir pointer)
                       res (if (= kind 1)
                             (let [params (mapv #(let [p (parameter decoder %)] [(:type p) (:borrowed? p)])
                                                (b/array-pointers (.-parts decoder) (nth fields 1)))
                                   result-type (ir-type decoder (nth fields 2))
                                   bindings (extern-entries decoder (nth fields 3))
                                   selected (some #(when (c-extern? %) %) bindings)]
                               {:kind :extern :name name :owner owner
                                :parameters params :result-type result-type
                                :extern-entries bindings :c-extern selected :targets []})
                             (let [body (nth fields 3)
                                   {:keys [targets indirect?]} (body-calls decoder body false)
                                   info (nth fields 4)
                                   sorry-ptr (case (.-format region)
                                               2 info
                                               4 (first (nth (b/ctor (.-parts decoder) info 0 3 0) 2)))
                                   sorry (optional-name decoder sorry-ptr)]
                               {:kind :function :name name :owner owner
                                :targets (vec targets) :indirect? indirect?
                                :sorry sorry :unreachable? (= body 25)}))]
                   (when mcache (.putIfAbsent mcache name res))
                   res)))
           {:kind :unresolved :name name :owner owner :targets []
            :reason (cond (nil? owner) :missing-owner
                          (nil? ir) :missing-ir
                          :else :missing-declaration)})))}))

(defn- observe-declaration [^purelib.artifacts.imports.Module ir name owner [kind fields pointer]]
  (let [^purelib.artifacts.typed.Decoder decoder (.-decoder ir)
        region (declaration-region ir pointer)
        params (mapv #(parameter decoder %) (b/array-pointers (.-parts decoder) (nth fields 1)))
        result-type (ir-type decoder (nth fields 2))
        details (cond-> {:kind (if (= kind 0) :function :extern) :name name :owner owner
                         :artifact (assoc (part-identity region) :pointer pointer)
                         :parameters params :result-type result-type}
                  (= 4 (.-format region)) (assoc :interpreter-parts (mapv part-identity (.-roots ir))))
        variables (map :variable params)
        _ (b/require! (= (count variables) (count (set variables))) "duplicate Lean IR parameter variable")
        abi-obligations (into (if (map? result-type) [{:kind :aggregate-abi :position :result}] [])
                              (keep-indexed (fn [index param]
                                              (when (map? (:type param))
                                                {:kind :aggregate-abi :position :parameter :index index})))
                              params)]
    (if (= kind 1)
      (let [bindings (extern-entries decoder (nth fields 3)) selected (some #(when (c-extern? %) %) bindings)]
        (assoc details :extern-entries bindings :c-extern selected :calls []
               :obligations (conj abi-obligations
                                  {:kind (if (= :standard (:kind selected)) :native-contract :extern-binding)})))
      (let [body (nth fields 3)
            {:keys [calls records shared straight-line-return]} (body-calls decoder body true)
            unclassified-sharing? (boolean (some #(nil? (:return %)) shared))
            uses (if unclassified-sharing? calls (into calls (keep noncall-use) records))
            {:keys [uses control-joins]} (flow/observe params uses records unclassified-sharing?)
            call-count (count calls)
            calls (subvec uses 0 call-count)
            noncalls (group-by (fn [{:keys [kind source]}]
                                 (case kind
                                   :definition (case (:kind source)
                                                 :projection :projection
                                                 :scalar-unbox :unbox
                                                 :is-shared :sharing-test
                                                 :construction)
                                   (:inc :dec) :reference-count
                                   (:object-field-store :usize-field-store :scalar-field-store
                                    :constructor-tag-store :delete-object) :mutation
                                   kind))
                               (subvec uses call-count))
            returns (mapv #(-> %
                               (assoc :argument-origin (first (:operand-origins %)))
                               (dissoc :kind :arguments :operand-origins))
                          (:return noncalls))
            cases (mapv #(-> %
                             (assoc :discriminant-origin (first (:operand-origins %)))
                             (dissoc :pointer :kind :arguments :operand-origins))
                        (:case noncalls))
            constructions (mapv #(dissoc % :kind :arguments) (:construction noncalls))
            projections (mapv #(dissoc % :kind :arguments) (:projection noncalls))
            unboxes (mapv #(dissoc % :kind :arguments) (:unbox noncalls))
            sharing-tests (mapv #(dissoc % :kind :arguments) (:sharing-test noncalls))
            mutations (mapv #(dissoc % :arguments) (:mutation noncalls))
            reference-count-operations (mapv #(dissoc % :arguments) (:reference-count noncalls))
            info (nth fields 4)
            sorry-pointer (case (.-format region)
                            2 info
                            4 (first (nth (b/ctor (.-parts decoder) info 0 3 0) 2)))
            sorry (optional-name decoder sorry-pointer)]
        (cond-> (assoc details :calls calls
               :obligations (into (cond-> (conj abi-obligations
                                               {:kind (if (= body 25) :unreachable-entry :finite-body-contract)})
                                    sorry (conj {:kind :sorry-dependency :name sorry}))
                                  (mapcat (fn [{:keys [kind instruction result-type]}]
                                            (cond-> []
                                              (= kind :indirect) (conj {:kind :indirect-call :instruction instruction})
                                              (map? result-type) (conj {:kind :aggregate-abi :position :call-result
                                                                        :instruction instruction}))))
                                  calls))
          straight-line-return (assoc :straight-line-return straight-line-return)
          (seq cases) (assoc :case-dispatches cases)
          (seq control-joins) (assoc :control-joins control-joins)
          (seq returns) (assoc :returns returns)
          (seq constructions) (assoc :object-constructions constructions)
          (seq projections) (assoc :object-projections projections)
          (seq unboxes) (assoc :scalar-unboxes unboxes)
          (seq sharing-tests) (assoc :sharing-tests sharing-tests)
          (seq mutations) (assoc :object-mutations mutations)
          (seq reference-count-operations) (assoc :reference-count-operations reference-count-operations)
          (and (seq shared) (not unclassified-sharing?)) (assoc :shared-return-tails shared))))))

(defn observe
  "Return an observer over the original import environment. Each returned call is
  one distinct physical instruction in first-encounter body order. A shared
  instruction retains its first site. Reused cleanup-and-return tails retain
  their other sites. Def-use evidence covers call operands, including the
  function in an indirect application, and each reachable join predecessor.
  The observer also records case discriminants, object projections, scalar
  unboxes, sharing tests, field mutations and reference count operations.
  Consumers establish runtime value and lifetime contracts separately.
  Finish reads with imports/verify! on the same context before publishing."
  [env]
  (let [^HashMap owners (:owners env) load-table (module-table env)]
    (fn [name]
      (let [owner (.get owners name)
            [ir table] (load-table owner)]
        (if-let [entry (get table name)]
          (observe-declaration ir name owner entry)
          {:kind :unresolved :name name :owner owner :calls []
           :obligations [{:kind (cond (nil? owner) :missing-owner
                                      (nil? ir) :missing-ir
                                      :else :missing-declaration)}]})))))

(defn call-site-observer
  "Read all retained call occurrences without constructing operand-flow annotations.
  Nonproject owners, missing entries and extern declarations are explicit boundaries."
  ([env project] (call-site-observer env project nil))
  ([env project table-capacity]
   (let [owners (:owners env) load-table (module-table env table-capacity)]
     (fn [name]
       (let [owner (get owners name)
             [ir table] (when (contains? project owner) (load-table owner))
             [kind fields pointer] (get table name)
             identity {:name name :owner owner}
             boundary (cond (nil? owner) "missing-owner"
                            (not (contains? project owner)) "outside-project"
                            (nil? ir) "missing-ir"
                            (nil? pointer) "missing-declaration")]
         (if boundary
           (assoc identity :boundary boundary :calls [])
           (let [^purelib.artifacts.imports.Module ir ir
                 decoder (.-decoder ir)
                 artifact (assoc (part-identity (declaration-region ir pointer)) :pointer pointer)
                 identity (assoc identity :artifact artifact :interpreter_parts (mapv part-identity (.-roots ir)))]
             (if (= 1 kind)
               (assoc identity :boundary "extern" :calls []
                               :c_extern (some #(when (c-extern? %) %) (extern-entries decoder (nth fields 3))))
               (let [{:keys [calls shared]} (body-calls decoder (nth fields 3) :sites)]
                 (assoc identity :calls calls :shared_sites shared))))))))))

(def reference-types #{:object :tobject})

(def object-storage-types (conj reference-types :tagged))
;; LeanMaxCtorTag and LEAN_MAX_CTOR_NUM_OBJS in the pinned Lean runtime.

(defn wire-named-call
  "Encode a decoded direct call or partial application for a retained report."
  [call]
  (when (and (#{:direct :partial} (:kind call)) (keyword? (:result-type call)))
    (-> call
        (update :kind name)
        (update :target names/parts)
        (update :result-type name)
        (update :arguments #(mapv (fn [argument] (update argument :kind name)) %))
        (update :site #(mapv (fn [frame]
                              (reduce-kv (fn [row field value]
                                           (assoc row field (if (keyword? value) (name value) value)))
                                         {} frame)) %)))))

(defn declaration-identity [ref]
  (let [[part] (b/locate (.-parts ^purelib.artifacts.typed.Decoder (:decoder ref)) (:pointer ref))]
    (assoc (part-identity part) :pointer (:pointer ref))))
