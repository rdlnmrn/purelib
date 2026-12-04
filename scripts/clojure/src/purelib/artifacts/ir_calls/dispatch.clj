(ns purelib.artifacts.ir-calls.dispatch
  "IR control graphs, enumerated constructor dispatch, projected closure replay and local control bounds."
  (:require [purelib.artifacts.bytes :as b]
            [purelib.artifacts.imports :as imports]
            [purelib.artifacts.ir-calls.core :as core]
            [purelib.artifacts.ir-flow :as flow]
            [purelib.artifacts.names :as names]
            [purelib.artifacts.observations :as obs]
            [purelib.artifacts.typed :as typed])
  (:import [java.util HashMap]))

(set! *warn-on-reflection* true)

(defn- body-control-graph [decoder body records]
  (let [parts (.-parts ^purelib.artifacts.typed.Decoder decoder)
        ordinals (into {} (map (juxt :pointer :instruction)) records)
        joins (into {} (comp (filter #(= :join (:kind %))) (map (juxt :join :instruction))) records)]
    {:entry (ordinals body)
     :nodes (mapv (fn [{:keys [pointer instruction site join] :as row}]
                    (let [[kind fields] (core/constructor parts pointer core/body-shapes)
                          children (core/next-bodies decoder kind fields site instruction false)]
                      (cond-> (assoc (dissoc row :pointer) :children (mapv (comp ordinals first) children))
                        (= :jump (:kind row)) (assoc :join-declaration (joins join)))))
                  records)}))

(defn original-control-observer
  "Read one explicitly selected original function's retained control graph.

  Successors use ordinals from this same decoded body, including shared child
  pointers. Join jumps retain their declarations. This does not classify
  operand flow for shared bodies in the general call inventory. Optional case
  sites map an original function to instruction and constructor-index pairs.
  Matched named arms are returned separately from the control graph."
  [env & [case-sites]]
  (let [^HashMap owners (:owners env) load-table (core/module-table env)]
    (fn [owner name artifact]
      (when (= owner (.get owners name))
        (let [[^purelib.artifacts.imports.Module ir table] (load-table owner)
              [kind fields pointer] (get table name)
              region (when pointer (core/declaration-region ir pointer))]
          (when (and (= 0 kind) (= artifact (core/part-identity region)))
            (let [^purelib.artifacts.typed.Decoder decoder (.-decoder ir)
                  parts (.-parts decoder)
                  body (nth fields 3)
                  records (:records (core/body-calls decoder body true))
                  graph (body-control-graph decoder body records)
                  _ (b/require! (and (some? (:entry graph)) (every? some? (mapcat :children (:nodes graph))))
                                "missing original control graph successor")
                  requested (get case-sites name)
                  named-arms
                  (when (seq requested)
                    (into {}
                          (keep (fn [{:keys [kind pointer instruction]}]
                                  (when-some [expected (when (= kind :case) (requested instruction))]
                                    (let [[_ _ fields] (b/ctor parts pointer 9 4 0)
                                          number #(typed/integer-value decoder % false)
                                          arms (core/case-alternatives parts (peek fields)
                                                 (fn [[ctor index objects usize scalar]]
                                                   (when (= expected (number index))
                                                     {:constructor (core/name-key decoder ctor) :tag expected
                                                      :object-fields (number objects)
                                                      :usize-fields (number usize) :scalar-bytes (number scalar)})))
                                          [arm duplicate] (filter some? arms)]
                                      (when (and arm (nil? duplicate)) [instruction arm])))))
                          records))
                  result {:owner owner :name name :artifact artifact
                          :parameters (mapv #(core/parameter decoder %) (b/array-pointers parts (nth fields 1)))
                          :result-type (core/ir-type decoder (nth fields 2))
                          :graph graph}]
              (b/verify! region)
              (cond-> result named-arms (assoc :named-case-arms named-arms)))))))))

(defn original-scoped-call-observer
  "Check explicitly requested call operands and consumers in one retained function.

  Bind the declaration location, exact interpreter parts and original call
  occurrences before returning scoped graph evidence. Ordinary flow observation
  retains its existing shared-body obligations. The evidence covers retained flow."
  [env]
  (let [control (original-control-observer env)
        pool (.-names ^purelib.artifacts.typed.Store (get-in env [:context :store]))]
    (fn [{:keys [owner name_parts artifact interpreter_parts] :as endpoint} requests]
      (let [name (names/query pool name_parts)
            original ((core/call-site-observer env #{owner} 1) name)]
        (when (and (nil? (:boundary original))
                   (= [owner artifact interpreter_parts] ((juxt :owner :artifact :interpreter_parts) original)))
          (when-some [{:keys [graph parameters]} (control owner name (dissoc artifact :pointer))]
            (when-some [origins (flow/scoped-call-origins parameters graph requests)]
              (let [by-instruction (into {} (map (juxt :instruction identity)) (:calls original))
                    checked (mapv (fn [{:keys [instruction] :as site}]
                                    (when-some [call (core/wire-named-call (by-instruction instruction))]
                                      (assoc (dissoc site :instruction) :call call))) origins)]
                (when (every? some? checked)
                  (assoc (select-keys endpoint [:owner :name_parts :artifact :interpreter_parts])
                         :sites checked))))))))))

(def enumerated-body-rule "lean-original-ir-nullary-constructor-dispatch-v1")

(defn- monomorphic-constant [decoder pointer]
  (let [[tag fields] (typed/descriptor decoder "Expr" pointer)]
    (when (and (= 4 tag) (= ["List:Level" 1] (second fields)))
      (core/name-key decoder (second (first fields))))))

(defn- original-enumeration [kernel family]
  (when-let [{:keys [kind decoder fields] :as ref} (get kernel family)]
    (when (and (= 5 kind) (not (obs/unsafe? ref)))
      (let [[_ params indices members constructors nested] fields
            number #(typed/integer-value decoder % false)
            names-of (fn [pointer]
                       (let [store (.-store ^purelib.artifacts.typed.Decoder decoder)]
                         (mapv #(typed/observe-name store %)
                               (typed/list-items store (typed/decode decoder "List:Name" pointer)))))
            [sort fields] (typed/descriptor decoder "Expr" (nth (:base ref) 2))
            [level level-fields] (when (= 3 sort)
                                   (typed/descriptor decoder "Level" (second (first fields))))]
        (when (and (= [0 0 0] (mapv number [params indices nested]))
                   (= [family] (names-of members))
                   (= [1 [["Level" 1]]] [level level-fields]))
          (let [ctors (names-of constructors)]
            (when (<= 1 (count ctors) 256)
              (let [bindings
                    (mapv (fn [index ctor]
                            (when-let [{:keys [kind decoder fields] :as ref} (kernel ctor)]
                              (let [[_ owner tag params width] fields]
                                (when (and (= 6 kind) (not (obs/unsafe? ref))
                                           (= [index 0 0] (mapv #(typed/integer-value decoder % false) [tag params width]))
                                           (= family (core/name-key decoder owner)
                                              (monomorphic-constant decoder (nth (:base ref) 2))))
                                  {:name (names/parts ctor) :tag index :layout [0 0 0]
                                   :kernel (core/declaration-identity ref)}))))
                          (range) ctors)]
                (when (every? some? bindings)
                  {:family (names/parts family) :kernel (core/declaration-identity ref) :constructors bindings})))))))))

(defn- original-enumerated-signature [kernel name params result]
  (when-let [{:keys [kind decoder] :as ref} (kernel name)]
    (when (and (= 1 kind) (not (obs/unsafe? ref)) (= :uint8 result) (seq params)
               (every? #(and (= :uint8 (:type %)) (pos-int? (:variable %))) params)
               (= (count params) (count (set (map :variable params)))))
      (loop [type (nth (:base ref) 2) pending (seq params) arguments {}]
        (if-some [parameter (first pending)]
          (let [[tag [_ domain body]] (typed/descriptor decoder "Expr" type)]
            (when (= 7 tag)
              (when-some [enum (original-enumeration kernel (monomorphic-constant decoder (second domain)))]
                (recur (second body) (next pending) (assoc arguments (:variable parameter) enum)))))
          (when-some [enum (original-enumeration kernel (monomorphic-constant decoder type))]
            {:declaration (core/declaration-identity ref) :parameters arguments :result enum}))))))

(defn- wire-enum-arms [decoder pointer]
  (let [parts (.-parts ^purelib.artifacts.typed.Decoder decoder)
        number #(typed/integer-value decoder % false)
        [_ _ fields] (b/ctor parts pointer 9 4 0)]
    (core/case-alternatives parts (peek fields)
      (fn [[ctor tag objects words bytes]]
        {:name (names/parts (core/name-key decoder ctor)) :tag (number tag)
         :layout (mapv number [objects words bytes])}))))

(defn- reachable-excluding [successors entry excluded]
  (loop [pending [entry] reached #{}]
    (if-some [node (peek pending)]
      (if (or (= excluded node) (contains? reached node))
        (recur (pop pending) reached)
        (recur (into (pop pending) (successors node)) (conj reached node)))
      reached)))

(defn- checked-enum-body? [{:keys [parameters result]} entry nodes]
  (let [successors (mapv :children nodes)
        tags (set (map :tag (:constructors result)))
        indexes (set (range (count nodes)))
        definitions (filterv #(= :definition (:kind %)) nodes)
        literals (into {} (map (juxt :variable identity)) definitions)]
    ;; The original decoder has checked that the syntax graph is acyclic.
    ;; This rule accepts only child edges and excludes join jumps.
    (and (indexes entry)
         (= (vec (range (count nodes))) (mapv :instruction nodes))
         (= (count definitions) (count literals))
         (every? pos-int? (keys literals))
         (not-any? parameters (keys literals))
         (some #(= :case (:kind %)) nodes)
         (every? (fn [{:keys [kind type source variable arms instruction children argument]}]
                   (and (every? indexes children)
                        (case kind
                          :definition (and (= 1 (count children)) (= :uint8 type)
                                           (= :literal (:kind source)) (tags (:value source)))
                          :case (and (= :uint8 type) (contains? parameters variable)
                                     (= (count arms) (count children))
                                     (= (mapv #(dissoc % :kernel) (:constructors (parameters variable))) arms))
                          :return (and (empty? children) (= :variable (:kind argument))
                                       (let [variable (:variable argument)
                                             enum (parameters variable)
                                             literal (literals variable)]
                                         (or (= result enum)
                                             (and literal
                                                  (not (contains? (reachable-excluding successors entry (:instruction literal))
                                                                  instruction))))))
                          false)))
                 nodes))))

(defn original-enumerated-body-observer
  "Check call-free dispatch on original nullary constructor domains.

  This rule checks the complete branch graph over the canonical scalar
  tags of the declared inputs. Native argument and result transport are separate."
  [context capacity]
  (let [load-table (core/module-table {:context context} capacity)
        pool (.-names ^purelib.artifacts.typed.Store (:store context))]
    (fn [{:keys [owner name_parts artifact interpreter_parts calls]}]
      (when (empty? calls)
        (when-let [[^purelib.artifacts.imports.Module ir table] (load-table owner)]
          (let [name (names/query pool name_parts)
                [kind fields pointer] (get table name)
                region (when pointer (core/declaration-region ir pointer))]
            (when (and (= kind 0) (= artifact (assoc (core/part-identity region) :pointer pointer))
                       (= interpreter_parts (mapv core/part-identity (.-roots ir))))
              (let [^purelib.artifacts.typed.Decoder decoder (.-decoder ir)
                    parts (.-parts decoder)
                    params (mapv #(core/parameter decoder %) (b/array-pointers parts (nth fields 1)))
                    result (core/ir-type decoder (nth fields 2))
                    body (nth fields 3)]
                (when (and (= :uint8 result) (seq params) (every? #(= :uint8 (:type %)) params))
                  (let [{:keys [calls records]} (core/body-calls decoder body :finite-body)]
                    (when (and (empty? calls) (seq records) (some #(= :case (:kind %)) records))
                      (let [kernel-module (imports/load! context owner false)
                            kernel (into {} (map (fn [[name ref _]] [name ref])) (imports/entries kernel-module true))]
                        (when-some [signature (original-enumerated-signature kernel name params result)]
                          (let [{:keys [entry nodes]} (body-control-graph decoder body records)
                                nodes (mapv (fn [{:keys [pointer kind]} node]
                                              (cond-> node
                                                (= :case kind) (assoc :arms (wire-enum-arms decoder pointer))))
                                            records nodes)]
                            (when (checked-enum-body? signature entry nodes)
                              (b/verify! region)
                              {:rule enumerated-body-rule :owner owner :name_parts name_parts :artifact artifact
                               :interpreter_parts interpreter_parts :signature (update signature :parameters
                                            (fn [domains] (mapv #(assoc (domains (:variable %))
                                                                   :variable (:variable %)) params)))
                               :entry entry :nodes nodes
                               :maximum_instructions (count nodes)})))))))))))))))

(def boxed-enumerated-body-rule "lean-original-ir-boxed-enumerated-dispatch-v1")

(defn- unborrowed-parameters? [type params]
  (and (seq params)
       (every? #(and (= type (:type %)) (false? (:borrowed? %)) (pos-int? (:variable %))) params)))

(defn- boxed-enum-adapter? [params result records call]
  (let [arity (count params)]
    (when (= (+ arity 3) (count records))
      (let [unboxes (subvec records 0 arity)
            [invoke box ret] (subvec records arity)
            variables (into (mapv :variable params) (map :variable) (pop records))
            argument-of (comp core/variable-argument :variable)]
        (and (= :tagged result)
             (unborrowed-parameters? :tagged params)
             (every? pos-int? variables) (= (count variables) (count (set variables)))
             (every? (fn [[parameter record]]
                       (= [:definition :uint8 {:kind :scalar-unbox :arguments [(argument-of parameter)]}]
                          ((juxt :kind :type :source) record)))
                     (map vector params unboxes))
             (= [:direct arity [] (:pointer invoke) (:variable invoke) :uint8 (mapv argument-of unboxes)]
                ((juxt :kind :instruction :site :pointer :result-variable :result-type :arguments) call))
             (= [:definition :uint8 {:kind :direct-result :target (:target call) :arguments (:arguments call)}]
                ((juxt :kind :type :source) invoke))
             (= [:definition :tagged {:kind :scalar-box :scalar-type :uint8 :arguments [(argument-of invoke)]}]
                ((juxt :kind :type :source) box))
             (= [:return (argument-of box)] ((juxt :kind :argument) ret)))))))

(defn original-boxed-enumerated-adapter-observer
  "Check an original boxed adapter and bind the exact original unboxed target.

  This is a candidate until the same worker projection supplies a checked
  constructor dispatch receipt for the bound target. Native ABI and call
  selection remain open."
  [context capacity]
  (let [load-table (core/module-table {:context context} capacity)
        pool (.-names ^purelib.artifacts.typed.Store (:store context))]
    (fn [{:keys [owner name_parts artifact interpreter_parts calls shared_sites]}]
      (when (and (< 1 (count name_parts)) (= [1 "_boxed"] (peek name_parts))
                 (= 1 (count calls)) (empty? shared_sites))
        (let [target-parts (pop name_parts)]
          (when (= target-parts (:target (first calls)))
            (when-let [[^purelib.artifacts.imports.Module ir table] (load-table owner)]
              (let [name (names/query pool name_parts)
                    target (names/query pool target-parts)
                    [kind fields pointer] (get table name)
                    [callee-kind callee-fields callee-pointer] (get table target)]
                (when (and (= kind callee-kind 0)
                           (= interpreter_parts (mapv core/part-identity (.-roots ir))))
                  (let [region (core/declaration-region ir pointer)
                        callee-region (core/declaration-region ir callee-pointer)]
                    (when (= artifact (assoc (core/part-identity region) :pointer pointer))
                      (let [^purelib.artifacts.typed.Decoder decoder (.-decoder ir)
                            parts (.-parts decoder)
                            parameters #(mapv (partial core/parameter decoder) (b/array-pointers parts (nth % 1)))
                            params (parameters fields)
                            target-params (parameters callee-fields)
                            result (core/ir-type decoder (nth fields 2))
                            body (nth fields 3)
                            {decoded :calls :keys [records straight-line-return]} (core/body-calls decoder body :finite-body)
                            call (first decoded)]
                        (when (and straight-line-return (= target (:target call))
                                   (= calls (mapv core/wire-named-call decoded))
                                   (= (count params) (count target-params))
                                   (unborrowed-parameters? :uint8 target-params)
                                   (= :uint8 (core/ir-type decoder (nth callee-fields 2)))
                                   (boxed-enum-adapter? params result records call))
                          (b/verify! region)
                          (b/verify! callee-region)
                          {:rule boxed-enumerated-body-rule :owner owner :name_parts name_parts
                           :artifact artifact :interpreter_parts interpreter_parts :parameters params
                           :body_pointer body :steps (update-in records [(count params) :source :target] names/parts)
                           :call (first calls)
                           :callee {:owner owner :name_parts target-parts :interpreter_parts interpreter_parts
                                    :artifact (assoc (core/part-identity callee-region) :pointer callee-pointer)}})))))))))))))

(defn- bind-original-operands [parameters values]
  (when (and (= (count parameters) (count values))
             (= (count parameters) (count (set (map :variable parameters))))
             (every? some? values)
             (every? (fn [[formal actual]]
                       (or (= (:type formal) (:type actual))
                           (and (#{:object :tobject} (:type formal)) (core/object-storage-types (:type actual)))))
                     (map vector parameters values)))
    (zipmap (map :variable parameters) values)))

(defn- original-operand-values [values arguments]
  (when (every? #(and (= :variable (:kind %)) (contains? values (:variable %))) arguments)
    (mapv (comp values :variable) arguments)))

(defn- resolved-boxed-target? [{:keys [kind parameters result-type]}]
  (and (= 0 kind) (<= 1 (count parameters) 16) (core/object-storage-types result-type)
       (every? #(and (core/object-storage-types (:type %)) (not (:borrowed? %))) parameters)))

(defn- original-closure-body-reader [env replacements]
  (let [table (core/module-table env 8)
        pool (.-names ^purelib.artifacts.typed.Store (get-in env [:context :store]))
        replacement-of (obs/implemented-by-reader env)]
    (memoize
      (fn [name]
        (let [key (names/query pool name)
              owner (get (:owners env) key)]
          (when (and owner (not (replacements name)) (nil? (replacement-of key)))
            (when-let [[^purelib.artifacts.imports.Module module rows] (table owner)]
              (when-let [[kind fields pointer] (rows key)]
                (let [parts (.-roots module)
                      region (core/declaration-region module pointer)
                      decoder (.-decoder module)
                      body (when (= kind 0) (nth fields 3))
                      {:keys [records calls shared]} (when body (core/body-calls decoder body :finite-body))
                      graph (when (and body (empty? shared)) (body-control-graph decoder body records))
                      case-arms (into {} (keep (fn [{:keys [kind pointer instruction]}]
                                                (when (= :case kind) [instruction (wire-enum-arms decoder pointer)]))) records)]
                  (b/verify! region)
                  {:owner owner :kind kind :name name :shared shared
                   :parts (mapv core/part-identity parts) :artifact (assoc (core/part-identity region) :pointer pointer)
                   :parameters (mapv #(core/parameter decoder %) (b/array-pointers (.-parts ^purelib.artifacts.typed.Decoder decoder) (nth fields 1)))
                   :result-type (core/ir-type decoder (nth fields 2))
                   :graph graph :case-arms case-arms :records records :calls calls})))))))))

(defn- replay-original-closure-producer [resolve expanded root operands]
  (letfn [(replay [name operands active]
            (when (and (< (count active) 16) (not (active name)))
              (when-some [{:keys [kind graph parameters case-arms artifact parts] :as decl} (resolve name)]
                (let [{:keys [entry nodes]} graph
                      initial (bind-original-operands parameters operands)]
                  (when (and (= kind 0) initial (nat-int? entry) (<= (count nodes) 256)
                             (= (mapv :instruction nodes) (vec (range (count nodes))))
                             (every? #(and (nat-int? %) (< % (count nodes))) (mapcat :children nodes)))
                    (loop [pc entry values initial replayed #{} events []]
                      (when-not (replayed pc)
                        (let [{:keys [kind variable type source children site argument] :as node} (get nodes pc)
                              seen (conj replayed pc)
                              next-child (first children)
                              origin {:owner (:owner decl) :name name :artifact artifact :parts parts :instruction pc}]
                          (case kind
                            :join (when (= 2 (count children)) (recur (second children) values seen events))
                            :jump (let [target (get nodes (:join-declaration node))
                                        frame {:kind :join :instruction (:instruction target) :part :continuation}
                                        child (first (:children target))
                                        supplied (original-operand-values values (:arguments node))
                                        bindings (when supplied (bind-original-operands (:parameters target) supplied))]
                                    (when (and (= :join (:kind target)) (= (:join target) (:join node))
                                               (some #{frame} site) bindings)
                                      (recur child (into values bindings) seen events)))
                            :case (let [tagged (values variable) arms (case-arms pc)
                                        tag (:value tagged)]
                                    (when (and (= :uint8 type (:type tagged)) (= :literal (:kind tagged))
                                               (nat-int? tag) (< tag (count children))
                                               (= (vec (range (count children))) (mapv :tag arms))
                                               (every? #(and (seq (:name %)) (= [0 0 0] (:layout %))) arms))
                                      (recur (children tag) values seen (conj events [origin :case tag]))))
                            (:inc :dec) (when (and (= 1 (count children)) (core/object-storage-types (:type (values variable))))
                                          (recur next-child values seen events))
                            :definition
                            (let [{source-kind :kind :keys [target arguments constructor index object-fields usize-fields scalar-bytes container]} source
                                  called (some-> target names/parts)
                                  arguments (when (:arguments source) (original-operand-values values arguments))
                                  physical (when called (resolve called))
                                  produced
                                  (case source-kind
                                    :literal (when (or (and (= :uint8 type) (<= 0 (:value source) 255))
                                                       (and (= :tagged type) (<= 0 (:value source) Integer/MAX_VALUE)))
                                               {:kind :literal :value (:value source) :type type :origin origin})
                                    :projection (let [record (values container)]
                                                  (when (= :constructor (:kind record)) (get (:fields record) index)))
                                    :constructor (when (and (= :object type) arguments (= object-fields (count arguments))
                                                            (= 0 usize-fields scalar-bytes) (every? (comp core/object-storage-types :type) arguments))
                                                   {:kind :constructor :name (names/parts constructor) :tag index
                                                    :type type :fields arguments :origin origin})
                                    :closure-result (when (and (= :object type) arguments (resolved-boxed-target? physical)
                                                               (< (count arguments) (count (:parameters physical)))
                                                               (bind-original-operands (subvec (:parameters physical) 0 (count arguments)) arguments))
                                                      {:kind :closure :target called :signature (select-keys physical [:owner :name :artifact :parts :parameters :result-type])
                                                       :type type :captures arguments :origin origin})
                                    :direct-result
                                    (when (and physical arguments (bind-original-operands (:parameters physical) arguments))
                                      (if (expanded called)
                                        (when-some [observed (replay called arguments (conj active name))]
                                          (assoc (:returned observed) :replay (:events observed)))
                                        (when (or (= type (:result-type physical))
                                                  (and (core/reference-types type) (core/object-storage-types (:result-type physical))))
                                          {:kind :original-call-result :type type :target called :arguments arguments :origin origin
                                           :signature (select-keys physical [:owner :name :artifact :parts :parameters :result-type])})))
                                    nil)]
                              (when (and produced (= 1 (count children)) (not (contains? values variable)))
                                (recur next-child (assoc values variable produced) seen events)))
                            :return (when-some [value (first (original-operand-values values [argument]))]
                                      {:returned value :events (conj events [origin :returned])})
                            nil)))))))))]
    (replay root operands #{})))

(defn- check-projected-closure-site [resolve expand producer-shape caller instruction]
  (let [decl (resolve caller)
        {:keys [parameters records calls shared]} decl
        site (some #(when (= instruction (:instruction %)) %) calls)
        observed (when (and site (empty? shared)) (first (:uses (flow/observe parameters [site] records false))))
        {:keys [origin forwarding]} (:function-origin observed)
        container-use (when (= :projection (:kind origin))
                        (assoc (get records (:instruction origin)) :arguments [{:kind :variable :variable (:container origin)}]))
        container (when container-use (-> (flow/observe parameters [container-use] records false) :uses first :operand-origins first))
        producer (get-in container [:origin :target])
        producer-result (when (and producer (= :direct-result (get-in container [:origin :kind]))
                                   (= (:container origin) (get-in container [:origin :variable]))
                                   (every? empty? [(:forwarding container) (get-in container [:origin :arguments]) forwarding]))
                          (replay-original-closure-producer resolve expand (names/parts producer) []))
        record (:returned producer-result)
        closure (when (and (= :constructor (:kind record)) (= producer-shape (:name record))) (get (:fields record) (:index origin)))
        signature (:signature closure)
        new-arguments (mapv (fn [argument {:keys [origin]}]
                              (when (and origin (= :variable (:kind argument)) (core/object-storage-types (:type origin)))
                                (if (= :literal (:kind origin))
                                  (select-keys origin [:kind :type :value :instruction])
                                  {:kind :original-operand :type (:type origin) :variable (:variable argument)
                                   :source (cond-> (select-keys origin [:kind :instruction :target])
                                             (:target origin) (update :target names/parts))})))
                            (:arguments site) (:operand-origins observed))
        ordered (into (:captures closure) new-arguments)]
    (when (and (= :indirect (:kind site)) (= :closure (:kind closure)) (seq new-arguments)
               (= (:result-type site) (:result-type signature))
               (bind-original-operands (:parameters signature) ordered))
      {:caller {:owner (:owner decl) :name_parts caller :artifact (:artifact decl) :interpreter_parts (:parts decl)}
       :call (-> (select-keys site [:kind :instruction :site :pointer :arguments :result-variable :result-type :function-variable])
                 (update :kind name) (update :result-type name)
                 (update :arguments #(mapv (fn [arg] (update arg :kind name)) %))
                 (update :site #(mapv (fn [frame] (-> frame (update :kind name) (cond-> (:part frame) (update :part name) (:arm frame) (update :arm name)))) %)))
       :projection (select-keys origin [:instruction :index :container :pointer]) :producer (names/parts producer)
       :constructor (:origin record) :closure-origin (:origin closure)
       :target signature :fixed (count (:captures closure)) :ordered ordered})))

(def projected-closure-call-rule "lean-original-ir-projected-closure-call-v1")

(defn original-projected-closure-call-observer
  "Replay a projected closure call through bounded original returned data.

  Resolve exactly the named originals in the same worker environment. The
  expansion set selects bodies to inspect. Other original call results remain
  symbolic and can be captured, with no structural conclusions about them.
  Valid canonical values, completing operations and original ownership are
  premises. The proof establishes the original boxed callable and argument
  order. It leaves native selection and the invoked body's outcome open."
  [env replacements expanded constructor]
  (let [read-body (original-closure-body-reader env replacements)]
    (fn [caller instruction]
      (let [inputs (volatile! {})
            resolve (fn [name]
                      (when-some [body (read-body name)]
                        (vswap! inputs assoc name {:name_parts name :owner (:owner body)
                                                   :artifact (:artifact body) :interpreter_parts (:parts body)})
                        body))]
        (when-some [result (check-projected-closure-site resolve expanded constructor caller instruction)]
          (assoc result :rule projected-closure-call-rule
                        :inputs (vec (sort-by (comp names/render-parts :name_parts) (vals @inputs)))))))))

(def local-control-bound-rule "lean-original-ir-acyclic-local-control-v1")

(defn- local-control-successors [nodes]
  (let [indexes (set (range (count nodes)))
        declarations (filterv #(= :join (:kind %)) nodes)
        joins (into {} (map (juxt :join identity)) declarations)]
    (when (and (= (count declarations) (count joins))
               (= (vec (range (count nodes))) (mapv :instruction nodes))
               (every? pos-int? (keys joins)))
      (mapv (fn [{:keys [kind children join site arguments arms source] :as record}]
              (when (every? indexes children)
                (case kind
                  :return (when (and (empty? children) (= :variable (get-in record [:argument :kind]))) [])
                  :join (when (and (= 2 (count children))
                                   (= (count (:parameters record))
                                      (count (set (map :variable (:parameters record))))))
                          [(second children)])
                  :jump (let [target (joins join)
                              scope {:kind :join :instruction (:instruction target) :part :continuation}]
                          (when (and (empty? children) target (= 2 (count (:children target)))
                                     (some #{scope} site)
                                     (= (count arguments) (count (:parameters target)))
                                     (every? #(#{:erased :variable} (:kind %)) arguments))
                            [(first (:children target))]))
                  :case (when (and (#{:object :uint8} (:type record))
                                   (<= 1 (count arms) 256) (= (count arms) (count children))
                                   (every? #(and (seq (:name %)) (vector? (:layout %))) arms)
                                   (= (vec (range (count arms))) (mapv :tag arms)))
                          children)
                  :definition (when (and (= 1 (count children))
                                         (#{:constructor :projection :is-shared} (:kind source)))
                                children)
                  (:inc :dec :object-field-store) (when (= 1 (count children)) children)
                  nil)))
            nodes))))

(defn- local-control-bound [entry nodes]
  (when (and (nat-int? entry) (< entry (count nodes)) (<= (count nodes) 256))
    (when-some [successors (local-control-successors nodes)]
      (when (every? some? successors)
        (let [checked (HashMap.)]
          (letfn [(bound [node active]
                    (if (.containsKey checked node)
                      (.get checked node)
                      (when-not (contains? active node)
                        (let [next (successors node)
                              lengths (mapv #(bound % (conj active node)) next)]
                          (when (every? some? lengths)
                            (let [length (inc (reduce max 0 lengths))]
                              (.put checked node length)
                              length))))))]
            (when-some [maximum (bound entry #{})]
              (when (= (count nodes) (.size checked)) maximum))))))))

(defn original-local-control-observer
  "Check an instruction bound for original call-free local IR control.

  The bound assumes defined operations, their storage and ownership premises,
  and canonical discriminants selecting a recorded case. Operand and result
  correspondence, runtime operation termination and native execution are separate."
  [context capacity]
  (let [load-table (core/module-table {:context context} capacity)
        pool (.-names ^purelib.artifacts.typed.Store (:store context))]
    (fn [{:keys [owner name_parts artifact interpreter_parts calls]}]
      (when (empty? calls)
        (when-let [[^purelib.artifacts.imports.Module ir table] (load-table owner)]
          (let [[kind fields pointer] (get table (names/query pool name_parts))
                region (when pointer (core/declaration-region ir pointer))]
            (when (and (= 0 kind) (= artifact (assoc (core/part-identity region) :pointer pointer))
                       (= interpreter_parts (mapv core/part-identity (.-roots ir))))
              (let [decoder (.-decoder ir) body (nth fields 3)
                    {:keys [records calls shared]} (core/body-calls decoder body :finite-body)]
                (when (and (empty? calls) (empty? shared) (some #(= :join (:kind %)) records))
                  (let [{:keys [entry nodes]} (body-control-graph decoder body records)
                        nodes (mapv (fn [{:keys [kind pointer]} node]
                                      (cond-> node
                                        (= :case kind) (assoc :arms (wire-enum-arms decoder pointer))
                                        (= :constructor (get-in node [:source :kind]))
                                        (update-in [:source :constructor] names/parts)))
                                    records nodes)]
                    (when-some [maximum (local-control-bound entry nodes)]
                      (b/verify! region)
                      {:rule local-control-bound-rule :owner owner :name_parts name_parts :artifact artifact
                       :interpreter_parts interpreter_parts :entry entry :nodes nodes
                       :maximum_instructions maximum
                       :pending_contracts ["defined canonical inputs and original constructor storage"
                                           "completing runtime operations and original reference ownership"
                                           "operand and result correspondence and native execution"]})))))))))))
