(ns purelib.artifacts.constructions
  "Structural construction findings in the retained logical declaration graph."
  (:require [clojure.string :as str]
            [purelib.artifacts.expression-shapes :as shapes]
            [purelib.artifacts.names :as names]
            [purelib.artifacts.observations :as obs]
            [purelib.artifacts.typed :as t])
  (:import [java.util ArrayDeque HashMap LinkedHashMap]))

(set! *warn-on-reflection* true)

(defn quotient-violations
  "Recognize the pinned ConstantInfo.quotInfo kind independently of named axioms."
  [ref]
  (when (= 4 (:kind ref))
    [{:rule "quotient-primitive-exclusion-v1" :reason "retained quotient primitive"}]))

(defn accessibility-obligations
  "Recognize the original unrestricted accessibility recursor in its retained closure.

  Generic fixpoints and proof eliminators reach this recursor through their
  original bodies. The direct natural-measure operator descends through Nat.rec.
  Its original proofs and equation dependencies are still visited by the walk."
  [env]
  (let [pool (.-names ^purelib.artifacts.typed.Store (get-in env [:context :store]))
        recursor (names/query pool (names/parse "Acc.rec"))
        carrier (names/query pool (names/parse "Acc"))
        ^HashMap owners (:owners env)]
    (fn [ref]
      (when (= recursor (:key ref))
        (let [original? (and (= 7 (:kind ref))
                             (= "Init.WF" (.get owners recursor) (.get owners carrier))
                             (let [store (t/store pool)
                                   parts (.-parts ^purelib.artifacts.typed.Decoder (:decoder ref))
                                   decoder (t/decoder parts store)
                                   group (t/decode decoder "List:Name" (nth (:fields ref) 1))]
                               (= [carrier] (mapv #(t/observe-name store %) (t/list-items store group)))))]
          [{:kind "construction_obligation" :rule "generic-accessibility-recursion-v1"
            :reason (if original?
                      "generic accessibility recursion requires an admitted finite specialization"
                      "original accessibility recursor identity is unverified")}])))))

(defn- prop-result-sort? [store expr]
  (loop [e expr]
    (let [node (shapes/strip-metadata store e)
          tag (.-tag node)]
      (cond
        (= tag 7) (recur (t/child node 2))
        (= tag 3) (zero? (.-tag (t/node store (t/child node 0))))
        :else false))))

(defn large-eliminating-recursive-prop-obligations
  "Structurally reject any recursive Prop inductive whose recursor eliminates into Type
   (such as private clones of Acc), outside Init.WF.Acc already handled by accessibility-obligations."
  [env]
  (let [pool (.-names ^purelib.artifacts.typed.Store (get-in env [:context :store]))
        ^LinkedHashMap decls (:by-name env)
        ^HashMap owners (:owners env)
        acc (names/query pool (names/parse "Acc"))
        acc-below (names/query pool (names/parse "Acc.below"))]
    (fn [ref]
      (when (and (= 5 (:kind ref))
                 (= 1 (first (:scalar ref)))
                 (not (and (= "Init.WF" (.get owners (:key ref)))
                           (or (= acc (:key ref)) (= acc-below (:key ref))))))
        (let [d (t/decoder (.-parts ^purelib.artifacts.typed.Decoder (:decoder ref)) (t/store pool))
              s (.-store d)
              ty (t/decode d "Expr" (nth (:base ref) 2))]
          (when (prop-result-sort? s ty)
            (let [ind-levels (count (t/list-items s (t/decode d "List:Name" (nth (:base ref) 1))))
                  rec-name (names/query pool (conj (names/parts (:key ref)) [1 "rec"]))
                  rec-ref (when rec-name (.get decls rec-name))]
              (when (and rec-ref (= 7 (:kind rec-ref)))
                (let [rd (t/decoder (.-parts ^purelib.artifacts.typed.Decoder (:decoder rec-ref)) (t/store pool))
                      rs (.-store rd)
                      rec-levels (count (t/list-items rs (t/decode rd "List:Name" (nth (:base rec-ref) 1))))]
                  (when (> rec-levels ind-levels)
                    [{:kind "construction_violation"
                      :rule "large-eliminating-recursive-prop-v1"
                      :reason "recursive Prop inductive with large elimination into Type requires an admitted finite specialization"}]))))))))))

(def ^:private disallowed-infinity-namespaces
  ["Mathlib.SetTheory"
   "Mathlib.Order.Filter"
   "Mathlib.Topology"
   "Mathlib.MeasureTheory"
   "Mathlib.Analysis"
   "Mathlib.Data.Set"
   "Mathlib.Data.ENat"
   "Mathlib.Data.Part"
   "Mathlib.Data.PFun"
   "Init.Data.Stream"])

(defn disallowed-infinity-owner?
  "Return true when an owning module belongs to an excluded infinity-oriented namespace."
  [owner]
  (and (string? owner)
       (boolean
         (some (fn [prefix]
                 (or (= owner prefix)
                     (str/starts-with? owner (str prefix "."))))
               disallowed-infinity-namespaces))))

(defn infinity-namespace-exclusions
  "Reject retained logical dependencies owned by infinity-oriented Mathlib/Core namespaces."
  [env]
  (let [^HashMap owners (:owners env)]
    (fn [ref]
      (let [owner (.get owners (:key ref))]
        (when (disallowed-infinity-owner? owner)
          [{:kind "construction_violation"
            :rule "infinity-namespace-exclusion-v1"
            :reason (str "retained logical dependency on disallowed infinity-oriented namespace: " owner)}])))))

(defn- dependency-path [^HashMap parents name]
  (loop [name name path ()]
    (if name
      (recur (.get parents name) (conj path name))
      path)))

(defn findings
  "Run structural rules once per reached declaration and retain one original selected path per finding.

  Each rule consumes a retained declaration reference and returns its own findings.
  A conditional logical construction does not establish an execution contract.
  This walk uses original types, bodies, projections, literals, constructors and recursor
  rules. The imported axiom cache does not establish any construction coverage."
  ([env requests rules]
   (findings env requests rules
     (obs/logical-dependency-reader (.-names ^purelib.artifacts.typed.Store (get-in env [:context :store])))))
  ([env requests rules dependencies]
   (let [^LinkedHashMap declarations (:by-name env) ^HashMap owners (:owners env)
         parents (HashMap.) roots (HashMap.) pending (ArrayDeque.)]
     (letfn [(enqueue! [name parent]
               (when-not (.containsKey parents name)
                 (.put parents name parent)
                 (.add pending name)))
             (finding [name kind evidence]
               (let [path (dependency-path parents name) root (first path)]
                 (assoc evidence :kind kind :name (names/render name) :owner (.get owners name)
                        :scanned_module (.get roots root) :root (names/render root)
                        :dependency_path (mapv names/render path) :combined_certification false)))]
       (doseq [{:keys [module name]} requests]
         (when (enqueue! name nil) (.put roots name module)))
       (loop [out []]
         (if-some [name (.poll pending)]
           (do
             (when (.isInterrupted (Thread/currentThread))
               (throw (InterruptedException. "retained construction audit interrupted")))
             (if-some [ref (.get declarations name)]
               (do
                 (doseq [dependency (dependencies ref)] (enqueue! dependency name))
                 (recur (into out
                              (comp (mapcat #(% ref))
                                    (map #(finding name (get % :kind "construction_violation") %)))
                              rules)))
               (recur (conj out (finding name "construction_obligation"
                                        {:rule "retained-logical-dependency-v1"
                                         :reason "missing retained kernel declaration"})))))
           out))))))
