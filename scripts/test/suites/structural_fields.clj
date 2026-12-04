(ns purelib.test.structural-fields
  "Compiled controls for exact stored-field recursor validation."
  (:require [clojure.test :refer [deftest is]]
            [purelib.artifacts.bytes :as b]
            [purelib.artifacts.constructions :as constructions]
            [purelib.artifacts.imports :as imports]
            [purelib.artifacts.names :as names]
            [purelib.artifacts.observations :as obs]
            [purelib.artifacts.recursive-children :as children]
            [purelib.artifacts.structural-fields :as structural]
            [purelib.testing.compiled-audit :as fixture])
  (:import [java.io RandomAccessFile]
           [java.nio.file CopyOption Files Path]))

(def ^:private module "StructuralFields.Original")

(def ^:private source
  "module
namespace StructuralFields
set_option genInjectivity false

public inductive Tree (bound : Nat) where
  | leaf (index : Fin bound)
  | join (left right : Tree bound) (firstPosition secondPosition : Nat)

public inductive WithFunction where
  | leaf
  | branch (observe : Nat → Nat) (child : WithFunction)

end StructuralFields
")

(defn- reference [env text]
  (let [pool (.-names ^purelib.artifacts.typed.Store (get-in env [:context :store]))]
    (get (:by-name env) (names/query pool (names/parse text)))))

(defn- indexed-recursive-arguments [ref binder-count reason]
  ;; Peel the recursive equation's original binders. The last argument to
  ;; the minor is the self-call, whose last two arguments are index and proof.
  (let [parts (.-parts ^purelib.artifacts.typed.Decoder (:decoder ref))
        pointers #(nth (b/ctor parts %1 %2 %3 %4) 2)
        [_ tail] (pointers (nth (:fields ref) 6) 1 2 0)
        [step] (pointers tail 1 2 0)
        [_ _ rhs] (pointers step 0 3 0)
        body (reduce (fn [term _] (nth (pointers term 6 3 9) 2)) rhs (range binder-count))
        [_ recursive-call] (pointers body 5 2 8)
        [proof-region proof-offset [indexed-call _]] (b/ctor parts recursive-call 5 2 8)
        [index-region index-offset [prefix _]] (b/ctor parts indexed-call 5 2 8)
        [before-step _] (pointers prefix 5 2 8)
        [before-base base] (pointers before-step 5 2 8)
        [before-motive _] (pointers before-base 5 2 8)
        [_ original-parameter] (pointers before-motive 5 2 8)]
    [["index" index-region (- index-offset 8) original-parameter reason]
     ["subproof" proof-region (- proof-offset 8) base reason]]))

(defn- replaced-membership-constructor-index [env]
  ;; The tail constructor must retain the stored head, even when it differs
  ;; from the element whose membership is proved.
  (let [ref (reference env "List.Mem.tail")
        parts (.-parts ^purelib.artifacts.typed.Decoder (:decoder ref))
        body (reduce (fn [term _] (nth (nth (b/ctor parts term 7 3 9) 2) 2)) (nth (:base ref) 2) (range 5))
        [_ _ [member-type index]] (b/ctor parts body 5 2 8)
        [_ _ [_ member]] (b/ctor parts member-type 5 2 8)
        [_ _ [applied-cons _]] (b/ctor parts index 5 2 8)
        [region offset _] (b/ctor parts applied-cons 5 2 8)]
    [["constructor-head" region (- offset 8) member
      "list membership changes its original Prop family or constructor indices"]]))

(defn- check-indexed-recursion!
  [{:keys [owner family rule index-count elimination binder-count description constructor-fields constructor-mutations
           recursor-mutations source]
    :or {index-count 1 elimination "Prop"}}]
  (fixture/with-compiler!
    (fn [{:keys [root search] :as compiler}]
      (when source (fixture/compile! compiler owner source))
      (let [context (imports/context search)
            env (imports/environment context [owner] true)
            recursor-name (str family ".rec")
            recursor (reference env recursor-name)
            findings (fn [env]
                       (filterv #(= rule (:rule %))
                                (constructions/findings env [{:module owner :name (:key (reference env recursor-name))}]
                                                        [(children/reader env)])))
            [finding :as admitted] (findings env)
            reason (str description " computation changes a constructor case, stored index or immediate child")
            mutations (into (if recursor-mutations
                              (recursor-mutations env reason)
                              (indexed-recursive-arguments recursor binder-count reason))
                            (when constructor-mutations (constructor-mutations env)))]
        (is (= 1 (count admitted)))
        (is (= "conditional_construction" (:kind finding)))
        (is (= [recursor-name family] (:dependency_path finding)))
        (is (= [recursor-name index-count elimination false]
               ((juxt :recursor :index_count :elimination :combined_certification) finding)))
        (is (= constructor-fields (:constructor_fields finding)))
        (doseq [[changed ^purelib.artifacts.bytes.Region region offset replacement reason] mutations]
          (let [original (.-path region)
                copy (.resolve ^Path root (str "indexed-proof-" changed ".olean"))]
            (Files/copy original copy (make-array CopyOption 0))
            (with-open [file (RandomAccessFile. (.toFile copy) "rw")]
              (.seek file offset)
              (.writeLong file (Long/reverseBytes replacement)))
            (let [base-open (or imports/*default-open-region* b/open-region)
                  mutated (assoc (imports/context search) :open-region
                                 (fn [cache path]
                                   (if (= original (b/path path))
                                     (b/open-region cache copy)
                                     (base-open cache path))))
                  [finding :as rejected] (findings (imports/environment mutated [owner] true))]
              (is (= 1 (count rejected)) changed)
              (is (= ["construction_obligation" "unmatched_evidence"]
                     ((juxt :kind :classification) finding)) changed)
              (is (= reason (:reason finding)) changed)
              (imports/verify! mutated))))
        (imports/verify! context)))))

(deftest ^{:kernel true :memory-gib 4 :heap-mib 1536} natural-order-recursion-must-retain-its-original-predecessor-and-proof
  (check-indexed-recursion!
   {:owner "Init.Prelude" :family "Nat.le" :rule "structural-indexed-natural-order-proof-v1"
    :binder-count 6 :description "natural order"
    :constructor-fields [{:constructor "Nat.le.refl" :field_count 0 :recursive_fields []}
                         {:constructor "Nat.le.step" :field_count 2 :recursive_fields [1]}]}))

(deftest ^{:kernel true :memory-gib 4 :heap-mib 1536} list-membership-recursion-must-retain-its-original-tail-and-proof
  (check-indexed-recursion!
   {:owner "Init.Data.List.Basic" :family "List.Mem" :rule "structural-indexed-list-membership-proof-v1"
    :binder-count 8 :description "list membership"
    :constructor-fields [{:constructor "List.Mem.head" :field_count 1 :recursive_fields []}
                         {:constructor "List.Mem.tail" :field_count 3 :recursive_fields [2]}]
    :constructor-mutations replaced-membership-constructor-index}))

(defn- replaced-list-pairwise-member [env]
  ;; The cons premise relates the stored head to the actual member of its tail.
  (let [ref (reference env "List.Pairwise.cons")
        parts (.-parts ^purelib.artifacts.typed.Decoder (:decoder ref))
        pointers #(nth (b/ctor parts %1 %2 %3 %4) 2)
        related-binder (nth (iterate #(nth (pointers % 7 3 9) 2) (nth (:base ref) 2)) 4)
        related (second (pointers related-binder 7 3 9))
        relation (nth (iterate #(nth (pointers % 7 3 9) 2) related) 2)
        [region offset [relation-to-head _]] (b/ctor parts relation 5 2 8)
        [_ head] (pointers relation-to-head 5 2 8)]
    [["pairwise-head-instead-of-member" region (- offset 8) head
      "list pairwise constructor changes its original relation, list or subproof"]]))

(deftest ^{:kernel true :memory-gib 4 :heap-mib 1536} list-pairwise-retains-the-original-member-and-tail-proof
  (check-indexed-recursion!
   {:owner "Init.Data.List.Basic" :family "List.Pairwise" :rule "structural-indexed-list-pairwise-proof-v1"
    :binder-count 9 :description "list pairwise relation"
    :constructor-fields [{:constructor "List.Pairwise.nil" :field_count 0 :recursive_fields []}
                         {:constructor "List.Pairwise.cons" :field_count 4 :recursive_fields [3]}]
    :constructor-mutations replaced-list-pairwise-member}))

(defn- permutation-recursion-mutations [env reason]
  ;; The trans case binds the parameter, motive, four minors and five fields.
  ;; Its minor receives the two immediate recursion results after the fields.
  (let [ref (reference env "List.Perm.rec")
        parts (.-parts ^purelib.artifacts.typed.Decoder (:decoder ref))
        pointers #(nth (b/ctor parts %1 %2 %3 %4) 2)
        rules (nth (:fields ref) 6)
        [trans] (pointers (nth (iterate #(second (pointers % 1 2 0)) rules) 3) 1 2 0)
        [_ _ rhs] (pointers trans 0 3 0)
        body (reduce (fn [term _] (nth (pointers term 6 3 9) 2)) rhs (range 11))
        [call-region call-offset [before-second second-call]] (b/ctor parts body 5 2 8)
        [_ first-call] (pointers before-second 5 2 8)
        [before-first-proof _] (pointers first-call 5 2 8)
        [before-second-proof _] (pointers second-call 5 2 8)
        [_ middle-index] (pointers before-first-proof 5 2 8)
        [index-region index-offset _] (b/ctor parts before-second-proof 5 2 8)]
    [["duplicate-first-proof" call-region (- call-offset 8) first-call reason]
     ["lose-target-index" index-region (- index-offset 8) middle-index reason]]))

(deftest ^{:kernel true :memory-gib 4 :heap-mib 1536} list-permutation-recursion-retains-both-subproofs-and-their-original-indices
  (check-indexed-recursion!
   {:owner "Init.Data.List.Basic" :family "List.Perm" :rule "structural-indexed-list-permutation-proof-v1"
    :index-count 2 :description "list permutation"
    :constructor-fields [{:constructor "List.Perm.nil" :field_count 0 :recursive_fields []}
                         {:constructor "List.Perm.cons" :field_count 4 :recursive_fields [3]}
                         {:constructor "List.Perm.swap" :field_count 3 :recursive_fields []}
                         {:constructor "List.Perm.trans" :field_count 5 :recursive_fields [3 4]}]
    :recursor-mutations permutation-recursion-mutations}))

(def ^:private permutation-obstruction-fixture
  "module
namespace Purelib.Data.List.Permutation
universe u
variable {Alpha : Type u}
set_option genInjectivity false in
public inductive Invalid : List Alpha → List Alpha → Type u where
  | excess (head : Alpha) (tail : List Alpha) : Invalid [] (head :: tail)
  | missing (head : Alpha) (tail right : List Alpha) (absent : head ∉ right) : Invalid (head :: tail) right
  | matched (head : Alpha) (tail right remaining : List Alpha)
      (ordering : List.Perm right (head :: remaining)) (invalid : Invalid tail remaining) :
      Invalid (head :: tail) right
end Purelib.Data.List.Permutation
")

(defn- permutation-obstruction-mutations [env reason]
  (let [recursor (reference env "Purelib.Data.List.Permutation.Invalid.rec")
        parts (.-parts ^purelib.artifacts.typed.Decoder (:decoder recursor))
        pointers #(nth (b/ctor parts %1 %2 %3 %4) 2)
        arguments #(pointers % 5 2 8)
        rules (nth (:fields recursor) 6)
        [matched] (pointers (nth (iterate #(second (pointers % 1 2 0)) rules) 2) 1 2 0)
        [_ _ rhs] (pointers matched 0 3 0)
        ;; One parameter, one motive, three minors and six original constructor fields.
        body (nth (iterate #(nth (pointers % 6 3 9) 2) rhs) 11)
        [minor recursive-call] (arguments body)
        [remainder-application _] (arguments recursive-call)
        [region offset _] (b/ctor parts remainder-application 5 2 8)
        [_ original-right] (arguments (nth (iterate #(first (arguments %)) minor) 3))]
    [["discard-remainder" region (- offset 8) original-right reason]]))

(deftest ^{:kernel true :memory-gib 4 :heap-mib 1536} permutation-obstruction-recurses-on-the-actual-extraction-remainder
  (check-indexed-recursion!
   {:owner "Purelib.Data.List.Permutation" :family "Purelib.Data.List.Permutation.Invalid"
    :rule "structural-indexed-permutation-obstruction-v1" :description "permutation obstruction"
    :source permutation-obstruction-fixture :index-count 2 :elimination "Sort"
    :constructor-fields [{:constructor "Purelib.Data.List.Permutation.Invalid.excess" :field_count 2 :recursive_fields []}
                         {:constructor "Purelib.Data.List.Permutation.Invalid.missing" :field_count 4 :recursive_fields []}
                         {:constructor "Purelib.Data.List.Permutation.Invalid.matched" :field_count 6 :recursive_fields [5]}]
    :recursor-mutations permutation-obstruction-mutations}))

(def ^:private box-tree-fixture
  [["Purelib.Geometry.Rational.Box.Basic"
    "module
namespace Purelib.Geometry.Rational
public structure Box where
  endpoint : Nat
end Purelib.Geometry.Rational
"]
   ["Purelib.Geometry.Rational.Box.Subdivision"
    "module
public import Purelib.Geometry.Rational.Box.Basic
namespace Purelib.Geometry.Rational.Box
public structure SeparatedChildren (parent : Box) where
  left : Box
  right : Box
end Purelib.Geometry.Rational.Box
"]
   ["Purelib.Geometry.Rational.Box.Sample"
    "module
public import Purelib.Geometry.Rational.Box.Basic
namespace Purelib.Geometry.Rational.Box
public structure NonzeroSample (box : Box) where
  coordinate : Nat
end Purelib.Geometry.Rational.Box
"]
   ["Purelib.Geometry.Rational.Box.Tree"
    "module
public import Purelib.Geometry.Rational.Box.Subdivision
public import Purelib.Geometry.Rational.Box.Sample
namespace Purelib.Geometry.Rational.Box
set_option genInjectivity false in
public inductive Tree : Box → Nat → Type where
  | leaf (box : Box) (sample : NonzeroSample box) : Tree box 0
  | fork {box : Box} {depth : Nat} (children : SeparatedChildren box)
      (left : Tree children.left depth) (right : Tree children.right depth) : Tree box (depth + 1)
public theorem Tree.positiveHeight {box : Box} {depth : Nat} (tree : Tree box depth) : 0 < depth + 1 := by
  induction tree with
  | leaf _ _ => exact Nat.zero_lt_succ _
  | fork _ _ _ left _ => exact Nat.lt_trans left (Nat.lt_succ_self _)
end Purelib.Geometry.Rational.Box
"]])

(defn- box-tree-mutations [env]
  (let [recursor (reference env "Purelib.Geometry.Rational.Box.Tree.rec")
        parts (.-parts ^purelib.artifacts.typed.Decoder (:decoder recursor))
        pointers #(nth (b/ctor parts %1 %2 %3 %4) 2)
        [_ tail] (pointers (nth (:fields recursor) 6) 1 2 0)
        [fork] (pointers tail 1 2 0)
        [_ _ rhs] (pointers fork 0 3 0)
        ;; One motive, two minors and the original five fork fields.
        body (nth (iterate #(nth (pointers % 6 3 9) 2) rhs) 8)
        [with-left right-call] (pointers body 5 2 8)
        [_ left-call] (pointers with-left 5 2 8)
        [left-depth] (pointers left-call 5 2 8)
        [right-depth] (pointers right-call 5 2 8)
        [left-box] (pointers left-depth 5 2 8)
        [right-box] (pointers right-depth 5 2 8)
        [_ left-owner] (pointers left-box 5 2 8)
        left (reference env "Purelib.Geometry.Rational.Box.SeparatedChildren.left")
        right (reference env "Purelib.Geometry.Rational.Box.SeparatedChildren.right")
        projection-parts (.-parts ^purelib.artifacts.typed.Decoder (:decoder right))
        project #(nth (iterate (fn [term] (nth (nth (b/ctor projection-parts term 6 3 9) 2) 2))
                               (nth (:fields %) 1)) 2)
        [_ left-field] (nth (b/ctor projection-parts (project left) 11 3 8) 2)]
    [{:description "reuse the first complete recursion result" :parts parts :pointer body :replacement left-call
      :reason "rational box tree computation changes a constructor case, stored index or immediate child"}
     {:description "call the stored right child at the left box" :parts parts :pointer right-box :replacement left-owner
      :reason "rational box tree computation changes a constructor case, stored index or immediate child"}
     {:description "read the left field through the right projection" :parts projection-parts
      :pointer (project right) :replacement left-field
      :reason "rational box tree changes an original retained child projection"}]))

(deftest ^{:kernel true :memory-gib 4 :heap-mib 1536} rational-box-tree-retains-both-original-child-boxes-and-depth
  (fixture/with-compiler!
    (fn [{:keys [search] :as compiler}]
      (let [module "Purelib.Geometry.Rational.Box.Tree"
            rule "structural-indexed-rational-box-tree-v1"]
        (doseq [[owner source] box-tree-fixture]
          (fixture/compile! compiler owner source))
        (let [context (imports/context search)
              env (imports/environment context [module] true)
              pool (.-names ^purelib.artifacts.typed.Store (:store context))
              root (str module ".positiveHeight")
              recursor (str module ".rec")
              dependencies (obs/logical-dependency-reader pool)
              admitted (constructions/findings env [{:module module :name (:key (reference env root))}]
                                                [(children/reader env)] dependencies)
              [finding :as matching] (filterv #(= rule (:rule %)) admitted)
              original-ctor b/ctor]
          (is (some #{(:key (reference env recursor))} (dependencies (reference env root))))
          (is (= 1 (count matching)))
          (is (= ["conditional_construction" recursor 2 "Sort" false]
                 ((juxt :kind :recursor :index_count :elimination :combined_certification) finding)))
          (is (= [[(str module ".leaf") 2 []] [(str module ".fork") 5 [3 4]]]
                 (mapv (juxt :constructor :field_count :recursive_fields) (:constructor_fields finding))))
          (doseq [{:keys [description parts pointer replacement reason]} (box-tree-mutations env)]
            (let [changed? (volatile! false)
                  [issue] (with-redefs [b/ctor (fn [input ptr tag count scalars]
                                               (let [[region end fields :as original] (original-ctor input ptr tag count scalars)]
                                                 (if (and (identical? input parts) (= ptr pointer))
                                                   (do (vreset! changed? true) [region end (assoc fields 1 replacement)])
                                                   original)))]
                            ((structural/reader env) (reference env module)))]
              (is @changed? description)
              (is (= ["construction_obligation" "unmatched_evidence" reason]
                     ((juxt :kind :classification :reason) issue)) description)))
          (imports/verify! context))))))

(deftest ^{:kernel true :memory-gib 4 :heap-mib 1536} original-list-and-parameterized-tree-retain-all-field-positions
  (fixture/with-compiler!
    (fn [{:keys [search] :as compiler}]
      (fixture/compile! compiler module source)
      (let [context (imports/context search)
            env (imports/environment context [module] true)
            reader (structural/reader env)
            finding #(first (reader (reference env %)))
            list-family (finding "List")
            tree-family (finding "StructuralFields.Tree")
            outside (finding "StructuralFields.WithFunction")
            root (:key (reference env "StructuralFields.Tree.leaf"))
            reached (constructions/findings env [{:name root :module module}] [reader])
            from-constructor (first (filter #(= "StructuralFields.Tree" (:name %)) reached))]
        (is (= "conditional_construction" (:kind list-family)))
        (is (= [{:constructor "List.nil" :field_count 0 :recursive_fields []}
                {:constructor "List.cons" :field_count 2 :recursive_fields [1]}]
               (:constructor_fields list-family)))
        (is (= "conditional_construction" (:kind tree-family)))
        (is (= "StructuralFields.Tree.rec" (:recursor tree-family)))
        (is (= ["StructuralFields.Tree.leaf" "StructuralFields.Tree"] (:dependency_path from-constructor)))
        (is (= "StructuralFields.Tree.rec" (:recursor from-constructor)))
        (is (false? (:combined_certification from-constructor)))
        (is (= [{:constructor "StructuralFields.Tree.leaf" :field_count 1 :recursive_fields []}
                {:constructor "StructuralFields.Tree.join" :field_count 4 :recursive_fields [0 1]}]
               (:constructor_fields tree-family)))
        (is (= "construction_obligation" (:kind outside)))
        (is (= "unsupported_scope" (:classification outside)))
        (imports/verify! context)))))

(defn- duplicate-recursive-result! [^Path objects ref]
  ;; The join rule binds one parameter, one motive, two minor cases and four fields.
  (let [parts (.-parts ^purelib.artifacts.typed.Decoder (:decoder ref))
        pointers #(nth (b/ctor parts %1 %2 %3 %4) 2)
        [_ unexamined] (pointers (nth (:fields ref) 6) 1 2 0)
        [join] (pointers unexamined 1 2 0)
        [_ _ rhs] (pointers join 0 3 0)
        body (reduce (fn [term _] (nth (pointers term 6 3 9) 2)) rhs (range 8))
        [^purelib.artifacts.bytes.Region region after-fields [previous _]] (b/ctor parts body 5 2 8)
        [_ left-result] (pointers previous 5 2 8)
        path (.-path region)]
    (b/require! (.startsWith path objects) "only mutate the isolated compiler fixture")
    (with-open [file (RandomAccessFile. (.toFile path) "rw")]
      (.seek file (- after-fields 8))
      (.writeLong file (Long/reverseBytes left-result)))))

(deftest ^{:kernel true :memory-gib 4 :heap-mib 1536} changed-retained-equation-cannot-replace-an-original-child
  (fixture/with-compiler!
    (fn [{:keys [search objects] :as compiler}]
      (fixture/compile! compiler module source)
      (let [context (imports/context search)
            env (imports/environment context [module] true)]
        (imports/verify! context)
        (duplicate-recursive-result! objects (reference env "StructuralFields.Tree.rec")))
      (let [context (imports/context search)
            env (imports/environment context [module] true)
            [finding] ((structural/reader env) (reference env "StructuralFields.Tree"))]
        (is (= "construction_obligation" (:kind finding)))
        (is (= "unmatched_evidence" (:classification finding)))
        (is (= "recursor computation does not use the exact original child fields in order" (:reason finding)))
        (imports/verify! context)))))

(def ^:private nested-module "StructuralFields.Nested")

(def ^:private nested-source
  "module
namespace StructuralFields
set_option genInjectivity false in
public inductive Value where
  | null
  | number (value : Nat)
  | array (values : Array Value)
  | object (fields : List (String × Value))
end StructuralFields
")

(deftest ^{:kernel true :memory-gib 4 :heap-mib 1536} exact-nested-equations-retain-each-specialized-list
  (fixture/with-compiler!
    (fn [{:keys [search] :as compiler}]
      (fixture/compile! compiler nested-module nested-source)
      (let [context (imports/context search)
            env (imports/environment context [nested-module] true)
            owner "StructuralFields.Value"
            objects (reference env (str owner ".rec_2"))
            entries (reference env (str owner ".rec_3"))
            replaced (java.util.LinkedHashMap. ^java.util.Map (:by-name env))
            requests (mapv (fn [suffix] {:module nested-module :name (:key (reference env (str owner suffix)))})
                           [".array" ".object"])
            findings #(constructions/findings % requests [(children/reader %)])
            positive (findings env)
            family (first (filter #(= owner (:name %)) positive))]
        (is (every? #(= "conditional_construction" (:kind %)) positive))
        (is (= "structural-stored-nested-family-v1" (:rule family)))
        (is (= [[(str owner ".rec") (str owner ".null") []]
                [(str owner ".rec") (str owner ".number") []]
                [(str owner ".rec") (str owner ".array") [0]]
                [(str owner ".rec") (str owner ".object") [0]]
                [(str owner ".rec_1") "Array.mk" [0]]
                [(str owner ".rec_2") "List.nil" []]
                [(str owner ".rec_2") "List.cons" [0 1]]
                [(str owner ".rec_3") "List.nil" []]
                [(str owner ".rec_3") "List.cons" [0 1]]
                [(str owner ".rec_4") "Prod.mk" [1]]]
               (mapv (juxt :recursor :constructor :recursive_fields) (:equations family))))
        (.put replaced (:key objects) (assoc-in objects [:fields 6] (nth (:fields entries) 6)))
        (let [obligations (filter #(= "construction_obligation" (:kind %))
                                  (findings (assoc env :by-name replaced)))]
          (is (= [(str owner ".array") (str owner ".object")] (mapv :name obligations)))
          (is (every? #(= "unmatched_evidence" (get-in % [:whole_construction :classification])) obligations))
          (is (every? #(re-find #"nested recursor equation differs" (get-in % [:whole_construction :reason])) obligations)))
        ;; Keep the original names and metadata at both slots, but exchange
        ;; their retained types and equations across the two specialized lists.
        (.put replaced (:key objects) (-> objects
                                          (assoc-in [:base 2] (nth (:base entries) 2))
                                          (assoc-in [:fields 6] (nth (:fields entries) 6))))
        (.put replaced (:key entries) (-> entries
                                          (assoc-in [:base 2] (nth (:base objects) 2))
                                          (assoc-in [:fields 6] (nth (:fields objects) 6))))
        (let [obligations (filter #(= "construction_obligation" (:kind %))
                                  (findings (assoc env :by-name replaced)))]
          (is (= [(str owner ".array") (str owner ".object")] (mapv :name obligations)))
          (is (every? #(= (str "nested recursor original type or rule count differs for " owner ".rec_2")
                          (get-in % [:whole_construction :reason])) obligations)))
        (imports/verify! context)))))

(deftest ^{:kernel true :memory-gib 4 :heap-mib 1536} defaulted-field-retains-its-original-domain-and-dependencies
  (fixture/with-compiler!
    (fn [{:keys [search]}]
      (let [context (imports/context search)
            env (imports/environment context ["Init.Data.Format.Basic"] true)
            family (reference env "Std.Format")
            constructor (reference env "Std.Format.group")
            annotation (reference env "optParam")
            default-value (reference env "Std.Format.FlattenBehavior.allOrNone")
            pool (.-names ^purelib.artifacts.typed.Store (:store context))
            [finding] ((structural/reader env) family)
            replaced (java.util.LinkedHashMap. ^java.util.Map (:by-name env))]
        (is (= "conditional_construction" (:kind finding)))
        (is (some #{{:constructor "Std.Format.group" :field_count 2 :recursive_fields [0]}}
                  (:constructor_fields finding)))
        (is (some #{(:key default-value)} ((obs/logical-dependency-reader pool) constructor)))
        (.put replaced (:key annotation) (assoc-in annotation [:fields 1] (nth (:base annotation) 2)))
        (let [[invalid] ((structural/reader (assoc env :by-name replaced)) family)]
          (is (= "construction_obligation" (:kind invalid)))
          (is (= "unmatched_evidence" (:classification invalid)))
          (is (= "optional binder has no checked original optParam projection" (:reason invalid))))
        (imports/verify! context)))))

(deftest ^{:kernel true :memory-gib 4 :heap-mib 1536} recovery-iteration-retains-both-selected-continuation-indices
  (let [owner "Purelib.Geometry.Triangles.BoxRefinement.RecoveryIteration"]
    (check-indexed-recursion!
     {:owner owner :family owner :rule "structural-indexed-recovery-iteration-v1"
      :index-count 2 :elimination "Sort" :description "indexed data"
      :source "module
namespace Purelib.Geometry.Triangles.BoxRefinement
set_option genInjectivity false
public inductive RecoveryIteration (start first last : Nat) :
    (faces : Nat) → Fin (faces + 1) → Type where
  | zero (faces : Nat) (previous : Fin (faces + 1)) (count : faces = 0) :
      RecoveryIteration start first last faces previous
  | exhausted (faces : Nat) (previous : Fin (faces + 1)) (attempts : List Nat)
      (originals : attempts = []) (unready : ∀ attempt : Nat, attempt = attempt) :
      RecoveryIteration start first last faces previous
  | recovered (faces : Nat) (previous : Fin (faces + 1)) (selection : Nat)
      (ready : selection ≤ faces) (same : first = last) (selected : selection = faces) :
      RecoveryIteration start first last faces previous
  | clear (faces : Nat) (previous : Fin (faces + 1)) (flipped : Nat)
      (refined : Fin (flipped + 1)) (ready : flipped ≤ faces) (selected : first = last)
      (next : RecoveryIteration start first last flipped refined) :
      RecoveryIteration start first last faces previous
end Purelib.Geometry.Triangles.BoxRefinement
"
      :constructor-fields (mapv (fn [name count children]
                                  {:constructor (str owner "." name) :field_count count
                                   :recursive_fields children})
                              ["zero" "exhausted" "recovered" "clear"] [3 5 6 7] [[] [] [] [6]])
      :recursor-mutations
      (fn [env reason]
        (let [ref (reference env (str owner ".rec"))
              parts (.-parts ^purelib.artifacts.typed.Decoder (:decoder ref))
              pointers #(nth (b/ctor parts %1 %2 %3 %4) 2)
              last-rule (nth (iterate #(second (pointers % 1 2 0)) (nth (:fields ref) 6)) 3)
              [clear] (pointers last-rule 1 2 0)
              [_ _ rhs] (pointers clear 0 3 0)
              body (nth (iterate #(nth (pointers % 6 3 9) 2) rhs) 15)
              [minor recursive] (pointers body 5 2 8)
              fields (reverse (map #(second (pointers % 5 2 8))
                                (take 7 (iterate #(first (pointers % 5 2 8)) minor))))
              [faces previous] fields
              [with-indices] (pointers recursive 5 2 8)
              [index-region index-offset [with-faces _]] (b/ctor parts with-indices 5 2 8)
              [faces-region faces-offset] (b/ctor parts with-faces 5 2 8)
              [child-region child-offset] (b/ctor parts recursive 5 2 8)]
          [["flipped-faces" faces-region (- faces-offset 8) faces reason]
           ["refined-owner" index-region (- index-offset 8) previous reason]
           ["original-child" child-region (- child-offset 8) previous reason]]))})))

(deftest ^{:kernel true :memory-gib 4 :heap-mib 1536} indexed-data-fallback-requires-original-stored-children
  (fixture/with-compiler!
    (fn [{:keys [search] :as compiler}]
      (let [owner "IndexedStored.Negative"
            source "module
namespace IndexedStored
set_option genInjectivity false

public inductive Direct : Nat → Type where
  | zero : Direct 0
  | step {i : Nat} (observe : Nat → Nat) (tail : Direct i) : Direct (i + 1)

public inductive Functional : Nat → Type where
  | zero : Functional 0
  | step {i : Nat} (children : Nat → Functional i) : Functional (i + 1)

public inductive FinChildren : Nat → Type where
  | zero : FinChildren 0
  | step {i : Nat} (children : Fin (i + 1) → FinChildren i) : FinChildren (i + 1)

public inductive Nested : Nat → Type where
  | zero : Nested 0
  | step {i : Nat} (children : List (Nested 0)) : Nested (i + 1)

public abbrev SameType (α : Type) : Type := α

public inductive Aliased : Nat → Type where
  | zero : Aliased 0
  | step {i : Nat} (tail : SameType (Aliased i)) : Aliased (i + 1)

public inductive Optional : Nat → Type where
  | zero : Optional 0
  | step (base : Optional 0) (tail : Optional 0 := base) : Optional 1

public inductive Proof : Nat → Prop where
  | zero : Proof 0
  | step {i : Nat} (tail : Proof i) : Proof (i + 1)

public inductive SingleProof : Nat → Prop where
  | step {i : Nat} (tail : SingleProof i) : SingleProof (i + 1)

public inductive PolyProof (α : Type u) (β : Type v) : List (α × β) → Prop where
  | nil : PolyProof α β []
  | cons (head : α × β) (rest : List (α × β)) (tail : PolyProof α β rest) :
      PolyProof α β (head :: rest)

public abbrev SameProp (p : Prop) : Prop := p

public inductive AliasedProof : Nat → Prop where
  | zero : AliasedProof 0
  | step {i : Nat} (tail : SameProp (AliasedProof i)) : AliasedProof (i + 1)

end IndexedStored
"]
        (fixture/compile! compiler owner source)
        (let [context (imports/context search)
              env (imports/environment context [owner] true)
              reader (children/reader env)
              findings #(reader (reference env (str "IndexedStored." %)))
              [direct :as admitted] (findings "Direct")]
          (is (= 1 (count admitted)))
          (is (= ["conditional_construction" "structural-indexed-stored-family-v1" 1 [[] [2]]]
                 ((juxt :kind :rule :index_count #(mapv :recursive_fields (:constructor_fields %))) direct)))
          (doseq [[family existing-rule] [["Functional" "direct-nat-recursive-child-exclusion-v1"]
                                          ["FinChildren" "fin-recursive-child-whole-construction-v1"]
                                          ["Nested" "nested-recursive-child-whole-construction-v1"]]]
            (is (empty? (findings family)) family)
            (is (= [existing-rule] (mapv :rule (findings (str family ".step")))) family))
          (doseq [family ["Aliased" "Optional"]]
            (is (= [["construction_obligation" "structural-indexed-stored-family-v1" "unsupported_scope"]]
                   (mapv (juxt :kind :rule :classification) (findings family))) family)
            (is (= ["aliased-recursive-child-whole-construction-v1"]
                   (mapv :rule (findings (str family ".step")))) family))
          (doseq [[family child] [["Proof" 1] ["PolyProof" 2]]]
            (is (= [["conditional_construction" "structural-indexed-stored-proof-family-v1" "Prop" 1 [[] [child]]]]
                   (mapv (juxt :kind :rule :elimination :index_count #(mapv :recursive_fields (:constructor_fields %)))
                         (findings family))) family))
          (is (empty? (findings "SingleProof")))
          (is (= [["construction_obligation" "structural-indexed-stored-proof-family-v1" "unsupported_scope"]]
                 (mapv (juxt :kind :rule :classification) (findings "AliasedProof"))))
          (is (= ["structural-indexed-natural-order-proof-v1"]
                 (mapv :rule (reader (reference env "Nat.le")))))
          (imports/verify! context))))))

(deftest ^{:kernel true :memory-gib 4 :heap-mib 1536} direct-family-allows-nonrecursive-subtype-and-projection-fields
  (fixture/with-compiler!
    (fn [{:keys [search] :as compiler}]
      (let [owner "DirectSubtypeFixture"
            source
            "module
namespace DirectSubtypeFixture

public structure Carrier where
  val : Nat

public inductive Valid (c : Carrier) : Type where
  | base (sub : { n : Nat // n = c.val }) : Valid c
  | step (sub : { n : Nat // n = c.val }) (tail : Valid c) : Valid c

public inductive FunctionField (c : Carrier) : Type where
  | base : FunctionField c
  | step (f : Nat → Nat) (tail : FunctionField c) : FunctionField c

end DirectSubtypeFixture
"]
        (fixture/compile! compiler owner source)
        (let [context (imports/context search)
              env (imports/environment context [owner] true)
              reader (children/reader env)
              findings #(reader (reference env (str "DirectSubtypeFixture." %)))
              [valid :as admitted] (findings "Valid")
              [bad :as rejected] (findings "FunctionField")]
          (is (= 1 (count admitted)))
          (is (= ["conditional_construction" "structural-direct-family-v1" [[] [1]]]
                 ((juxt :kind :rule #(mapv :recursive_fields (:constructor_fields %))) valid)))
          (is (= 1 (count rejected)))
          (is (= ["construction_obligation" "structural-direct-family-v1" "unsupported_scope"]
                 ((juxt :kind :rule :classification) bad)))
          (imports/verify! context))))))
