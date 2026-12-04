(ns purelib.artifacts.expression-shapes
  "Compare small checked schemas with original typed kernel expressions."
  (:require [purelib.artifacts.names :as names]
            [purelib.artifacts.typed :as t])
  (:import [java.util HashMap IdentityHashMap]))

(set! *warn-on-reflection* true)

(defn strip-metadata ^purelib.artifacts.typed.Node [store expr]
  (loop [expr expr]
    (let [node (t/node store expr)]
      (if (= 10 (.-tag node)) (recur (t/child node 1)) node))))

(defn application [store expr]
  (loop [expr expr args ()]
    (let [node (strip-metadata store expr)]
      (if (= 5 (.-tag node))
        (recur (t/child node 0) (conj args (t/child node 1)))
        [node (vec args)]))))

(defn- level-shape? [store level parameters [form left right]]
  (let [node (t/node store level)]
    (case form
      :zero (= 0 (.-tag node))
      :successor (and (= 1 (.-tag node)) (level-shape? store (t/child node 0) parameters left))
      :max (and (= 2 (.-tag node))
                (level-shape? store (t/child node 0) parameters left)
                (level-shape? store (t/child node 1) parameters right))
      :imax (and (= 3 (.-tag node))
                 (level-shape? store (t/child node 0) parameters left)
                 (level-shape? store (t/child node 1) parameters right))
      :parameter (and (= 4 (.-tag node))
                      (= (nth parameters left nil) (t/observe-name store (t/child node 0)))))))

(defn nat-numeral
  "Match the original natural numeral and its instance at the supplied value."
  [n]
  (let [literal [:nat-literal n]]
    [:app "OfNat.ofNat" [[:zero]]
     [[:app "Nat" [] []] literal [:app "instOfNatNat" [] [literal]]]]))

(defn nat-add-one
  "Match the original elaboration of adding one to a specified natural."
  [value]
  (let [nat [:app "Nat" [] []]]
    [:app "HAdd.hAdd" [[:zero] [:zero] [:zero]]
     [nat nat nat [:app "instHAdd" [[:zero]] [nat [:app "instAddNat" [] []]]] value (nat-numeral 1)]]))

(defn matches?
  "Match the whole expression, interpreting bound variable names by binder identity.

  Binder names, binder modes and metadata play no role in kernel reduction.
  Constant names, universe arguments, application order, projection fields,
  binder domains, let values and variable occurrences must agree. A checked subterm can
  inspect its current lexical binders when the rest of its shape is supplied
  separately."
  [store expr parameters schema]
  (let [memo (IdentityHashMap.)]
    (letfn [(matches [expr [form a b c body :as schema] binders]
              (if (= form :check)
                (true? (a store expr binders))
                (let [^HashMap by-key (or (.get memo schema)
                                          (let [m (HashMap.)] (.put memo schema m) m))
                      k [expr binders]
                      cached (.get by-key k)]
                  (if (some? cached)
                    (boolean cached)
                    (let [node (strip-metadata store expr)
                          child #(t/child node %)
                          natural #(.-atom (t/node store (child %)))
                          result
                          (boolean
                            (case form
                              :bound (and (= 0 (.-tag node)) (= a (natural 0)))
                              :variable (and (= 0 (.-tag node)) (= a (nth binders (natural 0) nil)))
                              :sort (and (= 3 (.-tag node)) (level-shape? store (child 0) parameters a))
                              :nat-literal (and (= 9 (.-tag node))
                                                (let [literal (t/node store (child 0))]
                                                  (and (zero? (.-tag literal))
                                                       (= a (.-atom (t/node store (t/child literal 0)))))))
                              (:forall :lambda) (and (= ({:forall 7 :lambda 6} form) (.-tag node))
                                                    (matches (child 1) b binders)
                                                    (matches (child 2) c (cons a binders)))
                              :let (and (= 8 (.-tag node))
                                        (matches (child 1) b binders)
                                        (matches (child 2) c binders)
                                        (matches (child 3) body (cons a binders)))
                              :app (let [[head args] (application store expr)]
                                     (and (= 4 (.-tag ^purelib.artifacts.typed.Node head))
                                          (let [actual (t/observe-name store (t/child head 0))]
                                            (= a (if (string? a) (names/render actual) actual)))
                                          (let [levels (t/list-items store (t/child head 1))]
                                            (and (= (count levels) (count b)) (= (count args) (count c))
                                                 (every? true? (map #(level-shape? store %1 parameters %2) levels b))
                                                 (every? true? (map #(matches %1 %2 binders) args c))))))
                              :apply (and (= 5 (.-tag node))
                                          (matches (child 0) a binders)
                                          (matches (child 1) b binders))
                              :projection (and (= 11 (.-tag node))
                                               (= a (names/render (t/observe-name store (child 0))))
                                               (= b (natural 1))
                                               (matches (child 2) c binders))))]
                      (.put by-key k result)
                      result)))))]
      (matches expr schema ()))))
