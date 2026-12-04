(ns purelib.artifacts.structural-fields.nested
  "Nested container specialization and equation checks for structural-field rules."
  (:require [clojure.walk :as walk]
            [purelib.artifacts.expression-shapes :as shapes]
            [purelib.artifacts.imports :as imports]
            [purelib.artifacts.names :as names]
            [purelib.artifacts.observations :as obs]
            [purelib.artifacts.structural-fields.core :as core]
            [purelib.artifacts.typed :as t]))

(set! *warn-on-reflection* true)

(def ^:private nested-rule "structural-stored-nested-family-v1")

(defn observe-carrier [env ref group remaining allow-nested?]
  (let [{:keys [natural names levels store] :as view} (core/read-reference env ref)
        [_ nparams nindices members ctor-keys nnested] (:fields ref)
        parameters (natural nparams) nested (natural nnested)
        ctor-keys (names ctor-keys)
        members-set (set group)]
    (core/require-shape! (and (= 5 (:kind ref)) (= group (names members))
                         (zero? (natural nindices)) (zero? (second (:scalar ref))) (zero? (nth (:scalar ref) 2))
                         (<= parameters 32) (<= nested 32) (<= (count ctor-keys) 128)
                         (= (count levels) (count (set levels))) (= (count ctor-keys) (count (set ctor-keys))))
                    "unmatched_evidence" "unsupported original carrier metadata")
    (let [slots (mapv core/slot (range parameters))
          schema-levels (mapv core/parameter-schema (range (count levels)))
          args (mapv #(vector :variable %) slots)
          carrier (core/datum (:key ref) schema-levels args)
          {:keys [binders expressions result]} (core/telescope view slots remaining)]
      (core/require-shape! (not-any? #(some members-set (obs/expression-names store % true)) expressions)
                      "unmatched_evidence" "recursive occurrence in a family parameter")
      {:ref ref :carrier carrier :constructor-levels schema-levels :arguments args
       :param-binders binders :sort result :nested nested :raw-levels levels
       :constructors (mapv #(core/constructor env ref levels binders carrier %1 %2 remaining allow-nested?)
                           (range) ctor-keys)})))


(defn check-container [env name remaining]
  (let [text (names/render name)
        {level-count :levels scalar :scalar field-specs :fields} (get core/original-container-layouts text)
        ref (get (:by-name env) name)]
    (core/require-shape! (and level-count (= 5 (:kind ref)) (= scalar (:scalar ref))
                         (= name (core/named-key env text))
                         (= "Init.Prelude" (get (:owners env) (:key ref))))
                    "unsupported_scope" "nested carrier has no checked original finite representation")
    (let [{:keys [carrier constructor-levels arguments param-binders sort nested raw-levels constructors] :as record}
          (observe-carrier env ref [name] remaining false)
          fields {:first (first arguments) :second (second arguments) :self carrier
                  :list (core/datum (core/named-key env "List") constructor-levels arguments)}
          parameters (mapv (fn [position] [(core/slot position) (core/type-sort (core/parameter-schema position))]) (range level-count))
          expected-sort (case (int level-count)
                          1 (core/type-sort (first constructor-levels))
                          2 [:sort (into [:max] (map #(vector :successor %) constructor-levels))])]
      (core/require-shape! (and (= level-count (count constructor-levels)) (zero? nested)
                           (= parameters param-binders) (= expected-sort sort)
                           (= (mapv (fn [[constructor slots]] [(core/named-key env constructor) (mapv fields slots)]) field-specs)
                              (mapv (fn [{:keys [name fields]}] [name (mapv second fields)]) constructors)))
                      "unmatched_evidence" "original nested container field retention differs")
      (core/recursor! env ref raw-levels param-binders carrier constructors)
      record)))


(defn specialize-container [{:keys [constructors] :as record} application]
  (let [{:keys [args levels]} (core/schema-head application)
        specialize (fn [schema]
                     (walk/postwalk (fn [term]
                                      (if (vector? term)
                                        (case (first term)
                                          :parameter (nth levels (dec (second term)))
                                          :variable (if (= :data-parameter (first (second term)))
                                                      (nth args (second (second term)))
                                                      term)
                                          term)
                                        term))
                                    schema))]
    (core/require-shape! (and (= (count args) (count (:arguments record)))
                         (= (count levels) (count (:constructor-levels record))))
                    "unmatched_evidence" "original carrier application changes arity")
    (assoc record :carrier application :arguments args :constructor-levels levels
           :constructors (mapv (fn [c]
                                 (update c :fields #(mapv (fn [[slot type]] [slot (specialize type)]) %)))
                               constructors))))


(defn- retains-name? [schema name]
  (boolean (some #(and (vector? %) (= :app (first %)) (= name (second %)))
                 (tree-seq vector? seq schema))))


(defn- carrier-family [env root remaining]
  (let [root-name (get-in root [:ref :key])]
    ;; The pinned kernel appends new auxiliaries as it visits each carrier's
    ;; constructors and original fields, then processes the queue in that order.
    (loop [pending (conj clojure.lang.PersistentQueue/EMPTY (:carrier root))
           carriers {} schemas {} order []]
      (if-let [application (peek pending)]
        (if (contains? carriers application)
          (recur (pop pending) carriers schemas order)
          (let [{:keys [name]} (core/schema-head application)
                _ (core/require-shape! name "unsupported_scope" "nested carrier head is outside the supported stored forms")]
            (core/require-shape! (and (< (count carriers) 33)
                                 (or (not= name root-name) (= application (:carrier root))))
                            "unsupported_scope" "nonuniform or oversized nested carrier family")
            (let [schema (when (not= application (:carrier root))
                           (or (get schemas name) (check-container env name remaining)))
                  carrier (if schema (specialize-container schema application) root)
                  children (into []
                                 (comp (mapcat :fields) (map second) (filter #(retains-name? % root-name)))
                                 (:constructors carrier))]
              (recur (into (pop pending) children) (assoc carriers application carrier)
                     (cond-> schemas schema (assoc name schema)) (conj order application)))))
        {:carriers carriers :order order}))))


(defn nested-recursors [env root members {:keys [carriers order]}]
  (let [{:keys [ref param-binders raw-levels nested]} root
        owner (:key ref)
        pool (.-names ^purelib.artifacts.typed.Store (get-in env [:context :store]))
        param-count (count param-binders)
        motive-count (+ (count members) nested)
        minor-count (reduce + (map #(count (:constructors %)) (vals carriers)))
        prefix-count (+ param-count motive-count minor-count)
        recursor-name #(names/query pool (conj (names/parts %1) [1 %2]))
        expected (into (mapv #(recursor-name % "rec") members)
                       (map #(recursor-name owner (str "rec_" %)))
                       (range 1 (inc nested)))
        retained (core/original-family-recursors env ref (set members))]
    (core/require-shape! (= motive-count (count order))
                    "unmatched_evidence" "original nested carrier count differs from retained metadata")
    (core/require-shape! (<= prefix-count 128) "unsupported_scope" "nested recursor observation budget exceeded")
    (core/require-shape! (and (= (count expected) (count retained)) (= (set expected) (set retained)))
                    "unmatched_evidence" "original nested recursor inventory differs")
    {:order order
     :by-major
     (into {}
           (map (fn [key carrier]
                  (let [recursor (core/original-ref env ref key 7)
                        {:keys [levels names natural] :as view} (core/read-reference env recursor)
                        [_ group nparams nindices nmotives nminors] (:fields recursor)]
                    (core/require-shape! (and (= [0 0] (:scalar recursor)) (= members (names group))
                                         (= [param-count 0 motive-count minor-count]
                                            (mapv natural [nparams nindices nmotives nminors]))
                                         (= (count levels) (inc (count raw-levels))) (= raw-levels (subvec levels 1))
                                         (= (count levels) (count (set levels))))
                                    "unmatched_evidence" (str "original nested recursor metadata differs for " (names/render key)))
                    [carrier view]))
                expected order))}))


(defn check-nested-equations [root carriers {:keys [order by-major]}]
  (let [rec-levels (into [[:parameter 0]] (:constructor-levels root))
        index (zipmap order (range))
        motives (mapv #(vector [:motive (index %)] [:forall :motive-input % [:sort [:parameter 0]]]) order)
        motive-value (fn [carrier] [:variable [:motive (index carrier)]])
        apply-motive (fn [carrier argument] (core/apply-schema (motive-value carrier) [argument]))
        constructors (vec (for [carrier order
                                constructor (get-in carriers [carrier :constructors])]
                            [carrier constructor]))
        minor-slots (zipmap (map (fn [[carrier c]] [carrier (:name c)]) constructors)
                            (map #(vector :minor %) (range)))
        recursive-fields (fn [fields] (filter #(contains? carriers (second %)) fields))
        minors (mapv
                (fn [[carrier {:keys [name fields]}]]
                  (let [values (mapv #(vector :variable (first %)) fields)
                        hyps (mapv (fn [[slot type]] [[:ih slot] (apply-motive type [:variable slot])])
                                   (recursive-fields fields))
                        {:keys [constructor-levels arguments]} (get carriers carrier)
                        value (core/datum name constructor-levels (into arguments values))]
                    [(get minor-slots [carrier name]) (core/bind-schema :forall (into fields hyps) (apply-motive carrier value))]))
                constructors)
        prefix (into (into (:param-binders root) motives) minors)
        prefix-values (mapv #(vector :variable (first %)) prefix)]
    (into []
          (mapcat
           (fn [carrier]
             (let [{:keys [ref store decoder levels]} (get by-major carrier)
                   type (core/bind-schema :forall (conj prefix [:major carrier]) (apply-motive carrier [:variable :major]))
                   rules (t/list-items store (t/decode decoder "List:RecursorRule" (nth (:fields ref) 6)))
                   constructors (get-in carriers [carrier :constructors])]
               (core/require-shape! (and (= (count constructors) (count rules))
                                    (shapes/matches? store (imports/type-id ref) levels type))
                               "unmatched_evidence" (str "nested recursor original type or rule count differs for " (names/render (:key ref))))
               (mapv
                (fn [{:keys [name fields]} id]
                  (let [node (t/node store id)
                        calls (mapv (fn [[slot type]]
                                      (let [name (get-in by-major [type :ref :key])]
                                        (core/datum name rec-levels (conj prefix-values [:variable slot]))))
                                    (recursive-fields fields))
                        fields-values (mapv #(vector :variable (first %)) fields)
                        rhs (core/bind-schema :lambda (into prefix fields)
                                         (core/apply-schema [:variable (get minor-slots [carrier name])]
                                                       (into fields-values calls)))]
                    (core/require-shape!
                     (and (= name (t/observe-name store (t/child node 0)))
                          (= (count fields) (.-atom (t/node store (t/child node 1))))
                          (shapes/matches? store (t/child node 2) levels rhs))
                     "unmatched_evidence" (str "nested recursor equation differs for "
                                               (names/render (:key ref)) " and " (names/render name)))
                    {:recursor (names/render (:key ref)) :recursor_id (names/encode (:key ref))
                     :constructor (names/render name)
                     :constructor_id (names/encode name)
                     :field_count (count fields)
                     :recursive_fields (mapv (comp second first) (recursive-fields fields))}))
                constructors rules)))
           order))))


(defn inspect-nested [env ref]
  (try
    (let [remaining (volatile! 10000)
          members [(:key ref)]
          root (observe-carrier env ref members remaining true)
          _ (core/require-shape! (core/data-sort? (:sort root)) "unsupported_scope"
                            "original nested family result is outside the supported Type universe shape")
          {:keys [carriers] :as family} (carrier-family env root remaining)
          recursors (nested-recursors env root members family)
          recursor (get-in recursors [:by-major (:carrier root) :ref :key])
          recursor-id (names/encode recursor)
          equations (check-nested-equations root carriers recursors)]
      {:kind "conditional_construction" :rule nested-rule :recursor (names/render recursor) :equations equations
       :constructor_fields (into [] (comp (filter #(= recursor-id (:recursor_id %)))
                                          (map #(dissoc % :recursor :recursor_id))) equations)
       :pending_contracts core/pending-contracts})
    (catch clojure.lang.ExceptionInfo error
      (if-let [classification (::core/classification (ex-data error))]
        {:kind "construction_obligation" :rule nested-rule :classification classification :reason (.getMessage error)}
        (throw error)))))

