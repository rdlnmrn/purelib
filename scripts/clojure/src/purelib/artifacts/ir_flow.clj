(ns purelib.artifacts.ir-flow
  "Conservative operand origins in one retained structured IR body.")

(set! *warn-on-reflection* true)

(defn- within? [scope site]
  (and (<= (count scope) (count site))
       (= scope (subvec site 0 (count scope)))))

(defn- join-scope [join part]
  (conj (:site join) {:kind :join :instruction (:instruction join) :part part}))

(defn- enclosing-block [site]
  (some #(when (and (= :join (:kind %)) (= :body (:part %))) (:instruction %))
        (rseq site)))

(defn- reachable-blocks [joins jumps]
  (let [outgoing (group-by #(enclosing-block (:site %)) jumps)]
    (loop [pending [nil] reached #{}]
      (if (empty? pending)
        reached
        (let [block (peek pending) remaining (pop pending)]
          (if (contains? reached block)
            (recur remaining reached)
            (recur (into remaining (map #(get-in joins [(:join %) :instruction])) (outgoing block))
                   (conj reached block))))))))

(defn- flow-index [parameters records shared?]
  (let [by-kind (group-by :kind records)
        declarations (get by-kind :join [])
        joins (into {} (map (juxt :join identity)) declarations)
        jumps (get by-kind :jump [])
        origins (into (mapv #(assoc % :kind :entry-parameter :site []) parameters)
                      (concat (get by-kind :definition)
                              (mapcat (fn [join]
                                        (map-indexed (fn [slot parameter]
                                                       (assoc parameter :kind :join-parameter
                                                              :join (:join join) :slot slot
                                                              :instruction (:instruction join)
                                                              :site (join-scope join :body)))
                                                     (:parameters join)))
                                      declarations)))
        definitions (into {} (map (juxt :variable identity)) origins)]
    (cond
      shared? {:reason :shared-body}
      ;; Lean IR uses separate namespaces for VarId and JoinPointId.
      (or (not= (count declarations) (count joins))
          (not= (count origins) (count definitions))) {:reason :ambiguous-binder}
      (some (fn [{:keys [join site arguments]}]
              (let [declared (get joins join)]
                (not (and declared (within? (join-scope declared :continuation) site)
                          (= (count (:parameters declared)) (count arguments))))))
            jumps) {:reason :invalid-jump}
      :else
      (let [reached (reachable-blocks joins jumps)
            predecessors (group-by :join (filter #(contains? reached (enclosing-block (:site %))) jumps))]
        {:definitions definitions :joins declarations :predecessors predecessors :reached reached}))))

(defn- in-scope? [definition use]
  (and definition
       (or (nil? (:instruction definition)) (< (:instruction definition) (:instruction use)))
       (within? (:site definition) (:site use))))

(defn- unresolved [reason joins]
  {:status :unresolved :reason reason :forwarding joins})

(defn- trace-operand [{:keys [definitions predecessors reached reason]} call operand]
  (cond
    (= :erased (:kind operand)) {:status :erased}
    reason (unresolved reason [])
    (not (contains? reached (enclosing-block (:site call)))) (unresolved :unreached-block [])
    :else
    (loop [operand operand use call seen #{} forwarding []]
      (let [variable (:variable operand)
            {:keys [kind join slot source] :as definition} (definitions variable)]
        (cond
          (not (in-scope? definition use)) (unresolved :variable-out-of-scope forwarding)
          (seen variable) (unresolved :cyclic-origin forwarding)
          (= :join-parameter kind)
          (let [incoming (mapv (fn [jump]
                                 (assoc (select-keys jump [:instruction :pointer :site])
                                        :argument (nth (:arguments jump) slot)))
                               (predecessors join))
                step {:join join :slot slot :parameter variable
                      :declaration (:instruction definition) :predecessors incoming}
                path (conj forwarding step)
                [first-incoming] incoming
                argument (:argument first-incoming)]
            (cond
              (empty? incoming) (unresolved :missing-predecessors path)
              (not (every? #(and (= :variable (get-in % [:argument :kind]))
                                 (in-scope? (definitions (get-in % [:argument :variable])) %))
                           incoming)) (unresolved :unresolved-predecessor path)
              (not (every? #(= argument (:argument %)) incoming))
              (unresolved :predecessor-disagreement path)
              :else (recur argument first-incoming (conj seen variable) path)))
          :else
          (let [location (select-keys definition [:instruction :pointer :variable :type :site])
                classified (case kind :entry-parameter {:kind kind} :definition source)
                origin (into location classified)]
            (if (#{:direct-result :entry-parameter :literal} (:kind origin))
              {:status :observed :origin origin :forwarding forwarding}
              (assoc (unresolved :unclassified-producer forwarding) :origin origin))))))))

(defn- operand-origins [index use]
  (mapv #(trace-operand index use %) (:arguments use)))

(defn observe
  "Return ordered uses with their operand origins and reachable join edges.

  A join body enters the conservative reachability set through an in-scope
  jump. All case alternatives contribute. Each forwarded slot must receive
  the same in-scope variable from every such predecessor. The individual
  incoming operands remain visible even when their origins disagree. Indirect
  calls track the function operand separately from its applied arguments.
  Shared bodies and unclassified producers leave explicit obligations. An
  observed origin establishes no execution or runtime value contract."
  [parameters uses records shared?]
  (let [{:keys [joins predecessors reached] :as index} (flow-index parameters records shared?)]
    {:uses (mapv (fn [use]
                   (cond-> (assoc use :operand-origins (operand-origins index use))
                     (= :indirect (:kind use))
                     (assoc :function-origin
                            (trace-operand index use {:kind :variable :variable (:function-variable use)}))))
                 uses)
     :control-joins (into []
                         (comp (filter #(contains? reached (:instruction %)))
                               (map (fn [join]
                                      (assoc (select-keys join [:instruction :join :site :parameters])
                                             :predecessors
                                             (mapv (fn [jump]
                                                     (assoc (select-keys jump [:instruction :site :arguments])
                                                            :operand-origins (operand-origins index jump)))
                                                   (predecessors (:join join)))))))
                         joins)}))

(defn- acyclic-nodes [edges entry]
  (loop [pending [[entry false]] active #{} visited #{}]
    (if-some [[node leaving?] (peek pending)]
      (let [remaining (pop pending)]
        (cond
          leaving? (recur remaining (disj active node) (conj visited node))
          (active node) nil
          (visited node) (recur remaining active visited)
          :else (recur (into (conj remaining [node true]) (map #(vector % false)) (edges node))
                       (conj active node) visited)))
      visited)))

(defn- reachable-except [edges entry omitted skip-edge]
  (loop [pending [entry] visited #{}]
    (if-some [node (peek pending)]
      (let [remaining (pop pending)]
        (if (or (= omitted node) (visited node))
          (recur remaining visited)
          (recur (into remaining (remove #(= [node %] skip-edge)) (edges node)) (conj visited node))))
      visited)))

(defn- scoped-node? [size {:keys [kind children alternatives join parameters arguments source]}]
  (and (vector? children) (every? #(and (nat-int? %) (< % size)) children)
       (case kind
         :definition (and (= 1 (count children)) (map? source))
         (:inc :dec :delete-object :object-field-store :constructor-tag-store
               :usize-field-store :scalar-field-store) (= 1 (count children))
         :join (and (= 2 (count children)) (apply not= children) (nat-int? join) (vector? parameters))
         :case (and (seq children) (vector? alternatives) (= (count alternatives) (count children)))
         :jump (and (empty? children) (nat-int? join) (vector? arguments))
         :return (empty? children)
         false)))

(defn- scoped-flow-index [parameters {:keys [entry nodes]}]
  (when (and (vector? nodes) (vector? parameters) (nat-int? entry) (< entry (count nodes))
             (every? #(scoped-node? (count nodes) %) nodes)
             (= (range (count nodes)) (map :instruction nodes)))
    (let [join-rows (filter #(= :join (:kind %)) nodes)
          joins (into {} (map (juxt :join identity)) join-rows)
          declarations (filter #(= :definition (:kind %)) nodes)
          binders (into (vec parameters) (concat declarations (mapcat :parameters join-rows)))
          syntax (mapv :children nodes)
          syntax-reached (acyclic-nodes syntax entry)]
      (when (and (= (count syntax-reached) (count nodes))
                 (= (count joins) (count join-rows))
                 (= (count binders) (count (set (map :variable binders))))
                 (every? #(nat-int? (:variable %)) binders))
        (let [outside-continuation
              (memoize (fn [{:keys [instruction children]}]
                         (reachable-except syntax entry nil [instruction (second children)])))
              edges (mapv (fn [{:keys [kind children join join-declaration arguments instruction]}]
                            (case kind
                              :join [(second children)]
                              :jump (when-some [target (joins join)]
                                      (when (and (= join-declaration (:instruction target))
                                                 (= (count arguments) (count (:parameters target)))
                                                 (not (contains? (outside-continuation target) instruction)))
                                        [(first (:children target))]))
                              children))
                          nodes)
              reached (when (every? some? edges) (acyclic-nodes edges entry))]
          (when reached
            {:nodes nodes :edges edges :reached reached
             :parameters (into {} (map (juxt :variable identity)) parameters)
             :definitions (into {} (map (juxt :variable identity)) declarations)
             :outside-definition (memoize #(into (reachable-except syntax entry % nil)
                                                  (reachable-except edges entry % nil)))}))))))

(defn- scoped-producer [{:keys [parameters definitions reached outside-definition]} use variable]
  (when (contains? reached use)
    (if-some [parameter (parameters variable)]
      (assoc parameter :kind :entry-parameter)
      (when-some [{:keys [instruction source] :as definition} (definitions variable)]
        (when (and (#{:direct-result :projection :literal} (:kind source))
                   (not= instruction use) (contains? reached instruction)
                   (not (contains? (outside-definition instruction) use)))
          (select-keys definition [:kind :instruction :variable :type :source]))))))

(defn- scoped-call [{:keys [nodes edges] :as index}
                    {:keys [instruction consumer]}]
  (let [{:keys [kind type variable source]} (get nodes instruction)
        {use :instruction consumer-kind :kind slot :argument-index} consumer
        result-use (get nodes use)
        result-origin (scoped-producer index use variable)
        argument {:kind :variable :variable variable}]
    (when (and (= :definition kind) (= :direct-result (:kind source))
               (= instruction (:instruction result-origin))
               (case consumer-kind
                 :case (= [:case variable type] ((juxt :kind :variable :type) result-use))
                 :direct-argument
                 (and (= [:definition :direct-result]
                         [(:kind result-use) (get-in result-use [:source :kind])])
                      (nat-int? slot) (= argument (get-in result-use [:source :arguments slot])))
                 false)
               ;; On ordinary completion, no successor path can exit before this use.
               (not-any? #(empty? (edges %))
                         (reachable-except edges (first (edges instruction)) use nil)))
      (let [operands (mapv (fn [{:keys [kind variable]}]
                             (when (= :variable kind) (scoped-producer index instruction variable)))
                           (:arguments source))]
        (when (every? some? operands)
          {:instruction instruction :operands operands
           :consumer (cond-> (select-keys result-use [:kind :instruction :source :variable :type :alternatives :children])
                       (= :direct-argument consumer-kind) (assoc :argument-index slot))})))))

(defn scoped-call-origins
  "Check only the requested direct calls in an original acyclic control graph.

  Each request supplies an instruction and the consumer instruction, kind
  (:case or :direct-argument), and argument index for a direct consumer.
  Keep every case alternative. A declaration enters its continuation and a
  jump enters its lexically bound join body. Producers dominate their uses in
  both the structural and executed graph. Each normal path after the selected
  call reaches the specified use of its result. Shared nodes retain every
  incoming edge. Recognized origins are entry parameters and exact definitions
  by direct call, projection or literal. Join parameters fail closed.

  This reads original producer terms. Their evaluation, valid values and
  lifetimes remain premises."
  [parameters graph requests]
  (when (and (vector? requests) (seq requests)
             (= (count requests) (count (set (map :instruction requests)))))
    (when-some [index (scoped-flow-index parameters graph)]
      (let [sites (mapv (partial scoped-call index) requests)]
        (when (every? some? sites) sites)))))
