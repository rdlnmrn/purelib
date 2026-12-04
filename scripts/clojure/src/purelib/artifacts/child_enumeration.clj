(ns purelib.artifacts.child-enumeration
  "Retained original-domain enumeration evidence in a constructor telescope."
  (:require [purelib.artifacts.expression-shapes :as shapes]
            [purelib.artifacts.names :as names]
            [purelib.artifacts.typed :as t])
  (:import [java.util LinkedHashMap]))

(set! *warn-on-reflection* true)

(defn- natural [store ^purelib.artifacts.typed.Node node pos]
  (.-atom (t/node store (t/child node pos))))

(defn- application [store expr]
  (let [[head args] (shapes/application store expr)]
    (when (= 4 (.-tag ^purelib.artifacts.typed.Node head))
      {:name (t/observe-name store (t/child head 0))
       :levels (t/list-items store (t/child head 1))
       :args args})))

(defn- binder [context local index]
  (if (< index local)
    [:inner index]
    (let [position (- (+ context local) index 1)]
      (when (<= 0 position) [:constructor position]))))

(defn- same-domain?
  "Compare two original terms while resolving each reference in its own telescope."
  [store left left-depth right right-depth]
  (loop [pending [[left right 0]] visited #{}]
    (if-some [[a b local :as pair] (peek pending)]
      (let [pending (pop pending)]
        (if (visited pair)
          (recur pending visited)
          (let [a (shapes/strip-metadata store a) b (shapes/strip-metadata store b)
                tag (.-tag a)
                match-child? #(= (.-equality (t/node store (t/child a %)))
                                 (.-equality (t/node store (t/child b %))))
                tasks (when (= tag (.-tag b))
                        (case tag
                          0 (when-let [x (binder left-depth local (natural store a 0))]
                              (when (= x (binder right-depth local (natural store b 0))) []))
                          (3 9) (when (match-child? 0) [])
                          4 (when (and (match-child? 0) (match-child? 1)) [])
                          5 [[(t/child a 0) (t/child b 0) local]
                             [(t/child a 1) (t/child b 1) local]]
                          (6 7) [[(t/child a 1) (t/child b 1) local]
                                 [(t/child a 2) (t/child b 2) (inc local)]]
                          8 [[(t/child a 1) (t/child b 1) local]
                             [(t/child a 2) (t/child b 2) local]
                             [(t/child a 3) (t/child b 3) (inc local)]]
                          11 (when (and (match-child? 0) (match-child? 1))
                               [[(t/child a 2) (t/child b 2) local]])
                          nil))]
            (if (some? tasks)
              (recur (into pending tasks) (conj visited pair))
              false))))
      true)))

(defn- binder-index? [store expr index]
  (let [node (shapes/strip-metadata store expr)]
    (and (= 0 (.-tag node)) (= index (natural store node 0)))))

(def ^:private universe [:parameter 0])
(def ^:private carrier-sort [:sort [:successor universe]])
(def ^:private prop [:sort [:zero]])

(defn- bound [index] [:bound index])
(defn- core-app [name & args] [:app name [universe] args])
(defn- list-of [item] (core-app "List" item))
(defn- member-of [domain item items] (core-app "List.Mem" domain item items))
(defn- telescope [domains result] (reduce #(vector :forall nil %2 %1) result (rseq domains)))

(defn- observe-schema [pool ref]
  (let [store (t/store pool)
        decoder (t/decoder (.-parts ^purelib.artifacts.typed.Decoder (:decoder ref)) store)
        decode-name #(t/observe-name store (t/decode decoder "Name" %))
        names-at #(mapv (comp names/render (partial t/observe-name store))
                        (t/list-items store (t/decode decoder "List:Name" %)))
        parameters (mapv #(t/observe-name store %)
                         (t/list-items store (t/decode decoder "List:Name" (nth (:base ref) 1))))]
    {:matches? #(and (= 1 (count parameters))
                     (shapes/matches? store (t/decode decoder "Expr" (nth (:base ref) 2)) parameters %))
     :names names-at
     :name #(names/render (decode-name %))
     :nat #(t/integer-value decoder % false)}))

(defn- inductive-schema? [pool ref family parameters indices constructors type]
  (when (and (= 5 (:kind ref)) (= [1 0 0] (:scalar ref)))
    (let [{:keys [matches? names nat]} (observe-schema pool ref)
          [_ num-params num-indices all ctors nested] (:fields ref)]
      (and (= [parameters indices 0] (mapv nat [num-params num-indices nested]))
           (= [family] (names all)) (= constructors (names ctors)) (matches? type)))))

(defn- ctor-schema? [pool ref family index parameters fields type]
  (when (and (= 6 (:kind ref)) (= [0] (:scalar ref)))
    (let [{:keys [matches? name nat]} (observe-schema pool ref)
          [_ owner ordinal num-params num-fields] (:fields ref)]
      (and (= family (name owner)) (= [index parameters fields] (mapv nat [ordinal num-params num-fields]))
           (matches? type)))))

(defn- owned-reference [env pool module name]
  (let [^LinkedHashMap declarations (:by-name env)
        key (names/query pool (names/parse name))]
    (when (= module (get (:owners env) key)) (.get declarations key))))

(defn original-list?
  "Check the original Prelude list and exact nil and cons constructor telescopes."
  [env pool]
  (let [list-decl (partial owned-reference env pool "Init.Prelude")
        list-type (telescope [carrier-sort] carrier-sort)
        list-nil (telescope [carrier-sort] (list-of (bound 0)))
        list-cons (telescope [carrier-sort (bound 0) (list-of (bound 1))] (list-of (bound 2)))]
    (and (inductive-schema? pool (list-decl "List") "List" 1 0 ["List.nil" "List.cons"] list-type)
         (ctor-schema? pool (list-decl "List.nil") "List" 0 1 0 list-nil)
         (ctor-schema? pool (list-decl "List.cons") "List" 1 1 2 list-cons))))

(defn original-membership?
  "Check the original list-membership Prop family and both constructor telescopes."
  [env pool]
  (let [mem-decl (partial owned-reference env pool "Init.Data.List.Basic")
        cons (fn [domain item tail] (core-app "List.cons" domain item tail))
        mem-type (telescope [carrier-sort (bound 0) (list-of (bound 1))] prop)
        mem-head (telescope [carrier-sort (bound 0) (list-of (bound 1))]
                   (member-of (bound 2) (bound 1) (cons (bound 2) (bound 1) (bound 0))))
        mem-tail (telescope [carrier-sort (bound 0) (bound 1) (list-of (bound 2))
                             (member-of (bound 3) (bound 2) (bound 0))]
                   (member-of (bound 4) (bound 3) (cons (bound 4) (bound 2) (bound 1))))]
    (and (original-list? env pool)
         (inductive-schema? pool (mem-decl "List.Mem") "List.Mem" 2 1 ["List.Mem.head" "List.Mem.tail"] mem-type)
         (ctor-schema? pool (mem-decl "List.Mem.head") "List.Mem" 0 2 1 mem-head)
         (ctor-schema? pool (mem-decl "List.Mem.tail") "List.Mem" 1 2 3 mem-tail))))

(defn- coverage-shape [store cover domain child-depth cov-depth mem-name]
  (let [cover (shapes/strip-metadata store cover)]
    (when (and (= 7 (.-tag cover))
               (same-domain? store domain child-depth (t/child cover 1) cov-depth))
      (let [{:keys [name levels args]} (application store (t/child cover 2))
            [type index indices] args]
        (when (and (= mem-name name) (= 1 (count levels)) (= 3 (count args))
                   (same-domain? store domain child-depth type (inc cov-depth))
                   (binder-index? store index 0))
          (let [list-index (shapes/strip-metadata store indices)]
            (when (= 0 (.-tag list-index))
              {:index (natural store list-index 0) :level (first levels)})))))))

(defn- original-list-field?
  [store expression depth domain child-depth list-name level]
  (let [{:keys [name args levels]} (application store expression)]
    (and (= list-name name) (= 1 (count args)) (= 1 (count levels))
         (= (.-equality (t/node store level)) (.-equality (t/node store (first levels))))
         (same-domain? store domain child-depth (first args) depth))))

(defn reader
  "Check a direct original list field and the exhaustive proposition over that field.

  Field types are read in order in their original constructor contexts. Evidence
  certifies the matching types and bound positions only. The child builder,
  concrete enumeration and whole recursive construction require their own rules."
  [env pool]
  (let [list-name (names/query pool (names/parse "List"))
        mem-name (names/query pool (names/parse "List.Mem"))
        checked-membership (delay (original-membership? env pool))]
    (fn [store fields params child-position domain]
      (let [child-depth (+ params child-position)]
        (some (fn [position]
                (when-let [{:keys [index level]}
                           (coverage-shape store (nth fields position) domain child-depth (+ params position) mem-name)]
                  (let [indices-position (- position index)]
                    (when (and (<= 0 indices-position (dec position))
                               (original-list-field? store (nth fields indices-position) (+ params indices-position)
                                                     domain child-depth list-name level))
                      (if @checked-membership
                        {:indices_field indices-position :coverage_field position
                         :membership "List.Mem" :retained_original_coverage true}
                        {:retained_original_coverage false
                         :reason "original list and membership schemas remain unchecked"})))))
              (range child-position))))))
