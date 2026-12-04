(ns purelib.test.recursive-children
  "Compiled controls for original recursive child domains."
  (:require [clojure.string :as str] [clojure.test :refer [deftest is]]
            [purelib.artifacts.bytes :as b] [purelib.compiled-graph :as graph]
            [purelib.artifacts.imports :as imports] [purelib.artifacts.names :as names]
            [purelib.artifacts.natural-measure :as measure]
            [purelib.artifacts.structural-fields :as structural] [purelib.artifacts.typed]
            [purelib.testing :as testing]
            [purelib.testing.compiled-audit :as fixture])
  (:import [java.util LinkedHashMap]))

(def plain-module "RecursiveChildren.Plain")
(def restricted-module "RecursiveChildren.Restricted")
(def rejected-module "RecursiveChildren.Rejected")
(def consumer-module "RecursiveChildren.Consumer")
(def enumerated-module "RecursiveChildren.Enumerated")

(def plain
  "module
namespace RecursiveChildren
set_option genInjectivity false
public inductive Tree where
  | leaf
  | branch (children : Nat → Tree)
end RecursiveChildren
")

(def restricted
  "module
namespace RecursiveChildren
set_option genInjectivity false
public inductive FiniteTree where
  | leaf
  | branch (bound : Nat) (observe : Nat → Nat) (children : Fin bound → FiniteTree)
  | dependent (bound : Nat) (children : (index : Fin bound) → Fin (index.val + 1) → FiniteTree)
public inductive Counter where
  | sample (read : Nat → Nat)
end RecursiveChildren
")

(def rejected
  "module
namespace RecursiveChildren
set_option genInjectivity false
public abbrev Index := Nat
public abbrev SecondIndex := Index
mutual
  public inductive Left where
    | leaf
    | branch (label : Nat) (children : SecondIndex → Right)
  public inductive Right where
    | wrap (child : Left)
end
end RecursiveChildren
")

(def consumer
  "module
public import RecursiveChildren.Rejected
namespace RecursiveChildren
public def read : Left := .leaf
end RecursiveChildren
")

(def enumerated
  "module
namespace RecursiveChildren
set_option genInjectivity false

public inductive Covered (Carrier : Nat → Type u) where
  | leaf
  | branch (stage : Nat) (sample indices : List (Carrier stage))
      (covers : ∀ i : Carrier stage, List.Mem i indices)
      (children : Carrier stage → Covered Carrier)

public inductive DifferentDomain (I J : Type u) where
  | leaf
  | branch (indices : List J) (covers : ∀ i : J, List.Mem i indices)
      (children : I → DifferentDomain I J)

public inductive RebuiltIndices where
  | leaf
  | branch (indices : List Bool) (covers : ∀ i : Bool, List.Mem i (false :: indices))
      (children : Bool → RebuiltIndices)

public inductive ErasedEnumeration : Prop where
  | leaf
  | branch (indices : List Bool) (covers : ∀ i : Bool, List.Mem i indices)
      (children : Bool → ErasedEnumeration)

public inductive CurriedTree where
  | leaf
  | stage (children : Fin 0 → Nat → CurriedTree)

end RecursiveChildren
")

(defn- findings [result]
  (mapv graph/parse-json (str/split-lines (b/read-text (str (:path result) ".constructions.jsonl")))))

(defn- child-findings [result]
  (filterv #(contains? % "inductive") (findings result)))

(defn- violations [result root]
  (filterv #(and (= "construction_violation" (get % "kind"))
                 (= "direct-nat-recursive-child-exclusion-v1" (get % "rule"))
                 (= root (get % "root")))
           (findings result)))

(defn- audit! [compiler module]
  (fixture/audit! compiler [module] {:policy {"canonical" [module] "support" [module]}}))

(deftest ^{:kernel true :memory-gib 4 :heap-mib 1536} original-query-history-chains-recurse-at-the-cached-next-code
  (fixture/with-compiler!
    (fn [{:keys [search] :as compiler}]
      (let [owner "Purelib.Computation.Query.History"
            chain (str owner ".Chain")
            defect (str chain ".Invalid")
            consumer "RecursiveChildren.QueryHistoryReader"
            rule "structural-indexed-query-history-chain-v1"
            chain-findings #(filterv (fn [row] (= rule (get row "rule"))) (findings %))
            carriers "module

public section

namespace Purelib.Computation.Query.History

universe u v w

set_option genInjectivity false in
/-- One original request and the complete code saved after answering it. -/
structure Step (Request : Type u) (Code : Type v) where
  /-- The exact original tagged request. -/ request : Request
  /-- The complete retained next code. -/ next : Code

set_option genInjectivity false in
/-- A chronological chain certifies every saved step from its exact preceding code.

The transition predicate retains its original code and saved step arguments.
Each successor starts its suffix at that same step's cached next code.
-/
inductive Chain {Request : Type u} {Code : Type v}
    (valid : Code → Step Request Code → Prop) : Code → List (Step Request Code) → Prop where
  /-- No request changes the supplied current code. -/ | nil (code : Code) : Chain valid code []
  /-- A certified saved transition consumes the current code and continues its original suffix. -/ | cons
      {earlier : Code} (step : Step Request Code) {remaining : List (Step Request Code)}
      (head : valid earlier step) (tail : Chain valid step.next remaining) :
      Chain valid earlier (step :: remaining)

namespace Chain

variable {Request : Type u} {Code : Type v} {valid : Code → Step Request Code → Prop}

set_option genInjectivity false in
/-- A chronological defect retains the actual preceding code and original failing suffix. -/
inductive Invalid (reason : Code → Step Request Code → Type w) :
    Code → List (Step Request Code) → Type (max u v w) where
  /-- The first saved request has this exact defect. -/ | head {earlier : Code} (step : Step Request Code)
      {remaining : List (Step Request Code)} (failed : reason earlier step) :
      Invalid reason earlier (step :: remaining)
  /-- A later defect retains the original intervening saved request. -/ | tail {earlier : Code}
      (step : Step Request Code) {remaining : List (Step Request Code)}
      (failed : Invalid reason step.next remaining) : Invalid reason earlier (step :: remaining)

"
            finish "end Chain
end Purelib.Computation.Query.History
"
            checker "def check {reason : Code → Step Request Code → Type w}
    (checkStep : (earlier : Code) → (step : Step Request Code) →
      Except (reason earlier step) (PLift (valid earlier step))) :
    (earlier : Code) → (steps : List (Step Request Code)) →
      Except (Invalid reason earlier steps) (PLift (Chain valid earlier steps))
  | earlier, [] => .ok ⟨.nil earlier⟩
  | earlier, step :: remaining =>
      match checkStep earlier step with
      | .error reason => .error (.head step reason)
      | .ok head =>
          match check checkStep step.next remaining with
          | .error reason => .error (.tail step reason)
          | .ok tail => .ok ⟨.cons step head.down tail.down⟩

example :
    (match check (valid := fun _ _ => True) (reason := fun _ _ => Unit)
      (fun (earlier : Nat) (step : Step Bool Nat) =>
        if step.request && earlier == 7 then .ok ⟨True.intro⟩ else .error ())
      7 [⟨true, 8⟩, ⟨true, 9⟩, ⟨false, 10⟩] with
    | .error (.tail _ (.head _ _)) => true
    | _ => false) = true := rfl

"
            reader "module
public import Purelib.Computation.Query.History
namespace RecursiveChildren
open Purelib.Computation.Query.History
public def failureDepth {earlier : Nat} {steps : List (Step Bool Nat)} :
    Chain.Invalid (fun _ _ => Unit) earlier steps → Nat
  | .head _ _ => 0
  | .tail _ remaining => failureDepth remaining + 1
public def checkHistory (steps : List (Step Bool Nat)) : Option Nat :=
  match Chain.check (valid := fun _ _ => True)
    (reason := fun _ _ => Unit)
    (fun earlier step => if step.request && earlier == 7 then .ok ⟨True.intro⟩ else .error ()) 7 steps with
  | .error failure => some (failureDepth failure)
  | .ok _ => none
end RecursiveChildren
"]
        (fixture/compile! compiler owner (str carriers checker finish))
        (fixture/compile! compiler consumer reader)
        (let [checked (audit! compiler consumer)
              rows (into {} (map (juxt #(get % "name") identity)) (chain-findings checked))
              context (imports/context search)
              env (imports/environment context [owner] true)
              pool (.-names ^purelib.artifacts.typed.Store (:store context))
              reference #(get (:by-name env) (names/query pool (names/parse %)))
              recursor (reference (str defect ".rec"))
              parts (.-parts ^purelib.artifacts.typed.Decoder (:decoder recursor))
              read-ctor b/ctor
              pointers #(nth (read-ctor parts %1 %2 %3 %4) 2)
              arguments #(pointers % 5 2 8)
              [_ tail-rules] (pointers (nth (:fields recursor) 6) 1 2 0)
              [tail-rule] (pointers tail-rules 1 2 0)
              [_ _ rhs] (pointers tail-rule 0 3 0)
              body (nth (iterate #(nth (pointers % 6 3 9) 2) rhs) 10)
              [minor recursive-call] (arguments body)
              earlier (second (arguments (nth (iterate #(first (arguments %)) minor) 3)))
              next-argument (nth (iterate #(first (arguments %)) recursive-call) 2)
              substituted? (volatile! false)]
          (is (true? (get-in checked [:result :ok])))
          (is (= #{chain defect} (set (keys rows))))
          (doseq [[name elimination field-count recursive-field]
                  [[chain "Prop" [1 5] 4] [defect "Sort" [4 4] 3]]]
            (let [row (get rows name)
                  fields (get row "constructor_fields")]
              (is (= owner (get row "owner")))
              (is (= consumer (get row "scanned_module")))
              (is (= (str name ".rec") (get row "recursor")))
              (is (= 2 (get row "index_count")))
              (is (= elimination (get row "elimination")))
              (is (= field-count (mapv #(get % "field_count") fields)))
              (is (= [[] [recursive-field]] (mapv #(get % "recursive_fields") fields)))))
          (let [[issue] (with-redefs [b/ctor (fn [input ptr tag count scalars]
                                              (let [[region end fields :as original] (read-ctor input ptr tag count scalars)]
                                                (if (and (identical? input parts) (= ptr next-argument))
                                                  (do (vreset! substituted? true) [region end (assoc fields 1 earlier)])
                                                  original)))]
                          ((structural/reader env) (reference defect)))]
            (is @substituted?)
            (is (= "construction_obligation" (:kind issue)))
            (is (= rule (:rule issue)))
            (is (str/includes? (:reason issue) "query history defect chain computation changes")))
          (imports/verify! context))
        (doseq [[name original replacement]
                [[chain "Chain valid step.next remaining" "Chain valid (wrongNext earlier step.next) remaining"]
                 [defect "Invalid reason step.next remaining" "Invalid reason (wrongNext earlier step.next) remaining"]]]
          (is (str/includes? carriers original))
          (fixture/compile! compiler owner
            (str (-> carriers
                     (str/replace "universe u v w" "universe u v w

def wrongNext {Code : Type v} (earlier _next : Code) : Code := earlier")
                     (str/replace original replacement))
                 finish))
          (let [checked (audit! compiler owner)
                issue (first (filter #(= name (get % "name")) (chain-findings checked)))]
            (is (false? (get-in checked [:result :ok])))
            (is (= "construction_obligation" (get issue "kind")))
            (is (str/includes? (get issue "reason") "constructor changes the original state, word or stored continuation"))))))))

(deftest ^{:kernel true :memory-gib 4 :heap-mib 1536} original-list-path-recurses-at-the-intermediate-endpoint-and-tail-word
  (fixture/with-compiler!
    (fn [{:keys [search] :as compiler}]
      (let [owner "Purelib.Data.List.Path"
            consumer "RecursiveChildren.ListPathReader"
            rule "structural-indexed-list-path-v1"
            finding #(first (filter (fn [row] (= rule (get row "rule"))) (findings %)))
            path "module
namespace Purelib.Data.List
universe u v
set_option genInjectivity false in
public inductive Path {α : Type u} (Step : α → α → Type v) (Included : α → Prop) :
    α → List α → Type (max u v) where
  | nil (start : α) (included : Included start) : Path Step Included start []
  | cons {start finish : α} {remaining : List α}
      (step : Step start finish) (tail : Path Step Included finish remaining) :
      Path Step Included start (finish :: remaining)
end Purelib.Data.List
"
            read "module
public import Purelib.Data.List.Path
public def RecursiveChildren.readPath :
    {start : Nat} → {word : List Nat} →
    Purelib.Data.List.Path (fun _ _ : Nat => Nat) (fun _ => True) start word → List Nat
  | _, _, .nil _ _ => []
  | _, _, .cons step tail => step :: RecursiveChildren.readPath tail
"]
        (fixture/compile! compiler owner path)
        (fixture/compile! compiler consumer read)
        (let [checked (audit! compiler consumer)
              row (finding checked)
              context (imports/context search)
              env (imports/environment context [owner] true)
              pool (.-names ^purelib.artifacts.typed.Store (:store context))
              reference #(get (:by-name env) (names/query pool (names/parse %)))
              recursor (reference (str owner ".rec"))
              parts (.-parts ^purelib.artifacts.typed.Decoder (:decoder recursor))
              read-ctor b/ctor
              pointers #(nth (read-ctor parts %1 %2 %3 %4) 2)
              arguments #(pointers % 5 2 8)
              [_ cons-list] (pointers (nth (:fields recursor) 6) 1 2 0)
              [cons-rule] (pointers cons-list 1 2 0)
              [_ _ rhs] (pointers cons-rule 0 3 0)
              body (nth (iterate #(nth (pointers % 6 3 9) 2) rhs) 11)
              [minor-fields recursion] (arguments body)
              [word-application] (arguments recursion)
              [endpoint-application] (arguments word-application)
              [_ start] (arguments (nth (iterate #(first (arguments %)) minor-fields) 4))
              substituted? (volatile! false)]
          (is (true? (get-in checked [:result :ok])))
          (is (= "conditional_construction" (get row "kind")))
          (is (= owner (get row "owner")))
          (is (= consumer (get row "scanned_module")))
          (is (= (str owner ".rec") (get row "recursor")))
          (is (= 2 (get row "index_count")))
          (is (= "Sort" (get row "elimination")))
          (is (= [2 5] (mapv #(get % "field_count") (get row "constructor_fields"))))
          (is (= [[] [4]] (mapv #(get % "recursive_fields") (get row "constructor_fields"))))
          (is (false? (get row "combined_certification")))
          (let [[issue] (with-redefs [b/ctor (fn [input ptr tag count scalars]
                                              (let [[region end fields :as original] (read-ctor input ptr tag count scalars)]
                                                (if (and (identical? input parts) (= ptr endpoint-application))
                                                  (do (vreset! substituted? true) [region end (assoc fields 1 start)])
                                                  original)))]
                          ((structural/reader env) (reference owner)))]
            (is @substituted?)
            (is (= "construction_obligation" (:kind issue)))
            (is (= rule (:rule issue)))
            (is (str/includes? (:reason issue) "list path computation changes")))
          (imports/verify! context))
        (doseq [[original changed reason]
                [["tail : Path Step Included finish remaining"
                  "tail : Path Step Included start remaining"
                  "list path changes its original parameters or ordered indices"]
                 ["start (finish :: remaining)" "start (start :: remaining)"
                  "list path constructor changes its original endpoints, word or stored step"]]]
          (fixture/compile! compiler owner (str/replace path original changed))
          (let [checked (audit! compiler owner)
                issue (finding checked)]
            (is (false? (get-in checked [:result :ok])) changed)
            (is (= "construction_obligation" (get issue "kind")) changed)
            (is (= reason (get issue "reason")) changed)))))))

(deftest ^{:kernel true :memory-gib 4 :heap-mib 1536} original-machine-syntax-preserves-the-stored-instruction-list
  (fixture/with-compiler!
    (fn [{:keys [search] :as compiler}]
      (let [owner "Purelib.Computation.Machine.Syntax"
            name #(str "Purelib.Computation.Machine." %)
            members [(name "Value") (name "Instruction")]
            recursors (mapv name ["Value.rec" "Instruction.rec" "Value.rec_1"])
            syntax (b/read-text (.resolve (testing/root) "Purelib/Computation/Machine/Syntax.lean"))
            rule "structural-stored-machine-syntax-v1"
            assessments #(filterv (fn [row] (= rule (get row "rule"))) (findings %))]
        (fixture/compile! compiler owner syntax)
        (let [checked (audit! compiler owner)
              rows (assessments checked)
              context (imports/context search)
              env (imports/environment context [owner] true)
              pool (.-names ^purelib.artifacts.typed.Store (:store context))
              reference #(get (:by-name env) (names/query pool (names/parse %)))
              originals (mapv reference members)
              recursor (reference (name "Value.rec_1"))
              parts (.-parts ^purelib.artifacts.typed.Decoder (:decoder recursor))
              read-ctor b/ctor
              pointers #(nth (read-ctor parts %1 %2 %3 %4) 2)
              arguments #(pointers % 5 2 8)
              [_ cons-list] (pointers (nth (:fields recursor) 6) 1 2 0)
              [cons-rule] (pointers cons-list 1 2 0)
              [_ _ rhs] (pointers cons-rule 0 3 0)
              body (nth (iterate #(nth (pointers % 6 3 9) 2) rhs) 22)
              [before-tail tail-call] (arguments body)
              [_ head-call] (arguments before-tail)
              [_ head] (arguments head-call)
              observed? (volatile! false)]
          (is (true? (get-in checked [:result :ok])))
          (is (= (set members) (set (map #(get % "name") rows))))
          (doseq [row rows]
            (is (= "conditional_construction" (get row "kind")))
            (is (= members (get row "mutual_group")))
            (is (= recursors (get row "recursors")))
            (is (= {(name "Value.pair") [0 1] (name "Value.program") [0]
                    (name "Instruction.constant") [1] "List.cons" [0 1]}
                   (into {} (keep (fn [{:strs [constructor recursive_fields]}]
                                    (when (seq recursive_fields) [constructor recursive_fields])))
                         (get row "equations"))))
            (is (= 17 (count (get row "equations"))))
            (is (false? (get row "combined_certification"))))
          (let [results (with-redefs [b/ctor (fn [input ptr tag count scalars]
                                              (let [[region end fields :as original] (read-ctor input ptr tag count scalars)]
                                                (if (and (identical? input parts) (= ptr tail-call))
                                                  (do (vreset! observed? true) [region end (assoc fields 1 head)])
                                                  original)))]
                          (let [read-family (structural/reader env)]
                            (mapv (comp first read-family) originals)))]
            (is @observed?)
            (is (= ["construction_obligation" "construction_obligation"] (mapv :kind results)))
            (is (every? #(str/includes? (:reason %) "Value.rec_1 and List.cons") results)))
          (imports/verify! context))
        (fixture/compile! compiler owner (str/replace syntax "List Instruction" "Array Instruction"))
        (let [checked (audit! compiler owner)
              issues (assessments checked)]
          (is (false? (get-in checked [:result :ok])))
          (is (= (set members) (set (map #(get % "name") issues))))
          (is (= ["construction_obligation" "construction_obligation"] (mapv #(get % "kind") issues))))))))

(deftest ^{:kernel true :memory-gib 4 :heap-mib 1536} original-dependent-vector-preserves-shifted-family
  (fixture/with-compiler!
    (fn [{:keys [search] :as compiler}]
      (let [owner "Purelib.Data.Vector.Dependent"
            carrier "Purelib.Data.Vector.DependentVector"
            rule "structural-indexed-dependent-vector-spine-v1"
            vector-finding #(first (filter (fn [row] (= rule (get row "rule"))) (findings %)))
            spine "module
public import Purelib.Data.Nat.Order
namespace Purelib.Data.Vector
open scoped Purelib.Data.Nat
set_option genInjectivity false in
public inductive DependentVector : {size : Nat} → (Fin size → Type u) → Type (u + 1) where
  | nil {family : Fin 0 → Type u} : DependentVector family
  | cons {size : Nat} {family : Fin (size + 1) → Type u}
      (head : family 0) (tail : DependentVector (fun index => family index.succ)) : DependentVector family
end Purelib.Data.Vector
"]
        ;; The isolated package needs the same retained instance as the original owner.
        (fixture/compile! compiler "Purelib.Data.Nat.Order"
                          "module
namespace Purelib.Data.Nat
public scoped instance (priority := 2000) successorNeZero {value : Nat} : NeZero (value + 1) :=
  ⟨fun impossible => Nat.noConfusion impossible⟩
attribute [instance 2000] successorNeZero
end Purelib.Data.Nat
")
        (fixture/compile! compiler owner spine)
        (let [checked (audit! compiler owner)
              row (vector-finding checked)
              context (imports/context search)
              env (imports/environment context [owner] true)
              pool (.-names ^purelib.artifacts.typed.Store (:store context))
              reference #(get (:by-name env) (names/query pool (names/parse %)))
              recursor (reference (str carrier ".rec"))
              parts (.-parts ^purelib.artifacts.typed.Decoder (:decoder recursor))
              read-ctor b/ctor
              pointers #(nth (read-ctor parts %1 %2 %3 %4) 2)
              arguments #(pointers % 5 2 8)
              [_ cons-list] (pointers (nth (:fields recursor) 6) 1 2 0)
              [cons-rule] (pointers cons-list 1 2 0)
              [_ _ rhs] (pointers cons-rule 0 3 0)
              body (nth (iterate #(nth (pointers % 6 3 9) 2) rhs) 7)
              [minor-fields recursion] (arguments body)
              [family-argument] (arguments recursion)
              minor-before-head (nth (iterate #(first (arguments %)) minor-fields) 2)
              [_ whole-family] (arguments minor-before-head)
              observed? (volatile! false)]
          (is (true? (get-in checked [:result :ok])))
          (is (= "conditional_construction" (get row "kind")))
          (is (= owner (get row "owner")))
          (is (= (str carrier ".rec") (get row "recursor")))
          (is (= 2 (get row "index_count")))
          (is (= "Sort" (get row "elimination")))
          (is (= [1 4] (mapv #(get % "field_count") (get row "constructor_fields"))))
          (is (= [[] [3]] (mapv #(get % "recursive_fields") (get row "constructor_fields"))))
          (is (false? (get row "combined_certification")))
          (let [[issue]
                (with-redefs [b/ctor (fn [input ptr tag count scalars]
                                       (let [[region end fields :as original] (read-ctor input ptr tag count scalars)]
                                         (if (and (identical? input parts) (= ptr family-argument))
                                           (do (vreset! observed? true) [region end (assoc fields 1 whole-family)])
                                           original)))]
                  ((structural/reader env) (reference carrier)))]
            (is @observed?)
            (is (= "construction_obligation" (:kind issue)))
            (is (= rule (:rule issue)))
            (is (str/includes? (:reason issue) "dependent vector computation changes")))
          (imports/verify! context))
        (doseq [[original changed] [["fun index => family index.succ"
                                    "fun (_ : Fin size) => family (0 : Fin (size + 1))"]
                                   ["head : family 0" "head : family ⟨0, Nat.zero_lt_succ size⟩"]]]
          (fixture/compile! compiler owner (str/replace spine original changed))
          (let [checked (audit! compiler owner)
                issue (vector-finding checked)]
            (is (false? (get-in checked [:result :ok])) changed)
            (is (= "construction_obligation" (get issue "kind")) changed)
            (is (str/includes? (get issue "reason") "dependent vector constructor changes") changed)))))))

(deftest ^{:kernel true :memory-gib 4 :heap-mib 1536} original-mutual-polynomial-recursors-preserve-arity-and-fields
  (fixture/with-compiler!
    (fn [{:keys [search] :as compiler}]
      (let [owner "Purelib.Polynomial.RecursiveDense.Rational.Basic"
            member #(str owner "." %)
            expression (member "Expression")
            coefficients (member "Coefficients")
            polynomial "module
public import Purelib.Data.Rat.Fraction
namespace Purelib.Polynomial.RecursiveDense.Rational.Basic
set_option genInjectivity false in
mutual
  public inductive Expression : Nat → Type
    | constant : Purelib.Data.Rat.Fraction.Rational → Expression 0
    | next {arity : Nat} : Coefficients arity → Expression (arity + 1)
  public inductive Coefficients : Nat → Type
    | nil {arity : Nat} : Coefficients arity
    | cons {arity : Nat} : Expression arity → Coefficients arity → Coefficients arity
end
end Purelib.Polynomial.RecursiveDense.Rational.Basic
"
            rule "structural-indexed-recursive-dense-polynomial-v1"
            polynomial-rows #(filterv (fn [row] (= rule (get row "rule"))) (findings %))]
        (fixture/compile! compiler "Purelib.Data.Rat.Fraction"
                         "module
public structure Purelib.Data.Rat.Fraction.Rational where
  num : Int
  den : Nat
")
        (fixture/compile! compiler owner polynomial)
        (let [checked (audit! compiler owner)
              rows (polynomial-rows checked)
              context (imports/context search)
              env (imports/environment context [owner] true)
              pool (.-names ^purelib.artifacts.typed.Store (:store context))
              reference #(get (:by-name env) (names/query pool (names/parse %)))
              originals (mapv reference [expression coefficients])
              rec (reference (member "Coefficients.rec"))
              parts (.-parts ^purelib.artifacts.typed.Decoder (:decoder rec))
              read-ctor b/ctor
              pointers #(nth (read-ctor parts %1 %2 %3 %4) 2)
              arguments #(pointers % 5 2 8)
              [_ cons-list] (pointers (nth (:fields rec) 6) 1 2 0)
              [cons-rule] (pointers cons-list 1 2 0)
              [_ _ rhs] (pointers cons-rule 0 3 0)
              body (nth (iterate #(nth (pointers % 6 3 9) 2) rhs) 9)
              [first-argument tail-call] (arguments body)
              [_ head-call] (arguments first-argument)
              [head-index head-value] (arguments head-call)
              [_ tail-value] (arguments tail-call)
              head-entry (nth (iterate #(first (arguments %)) head-call) 7)
              tail-entry (nth (iterate #(first (arguments %)) tail-call) 7)
              [wrong-callee] (arguments tail-entry)]
          (is (true? (get-in checked [:result :ok])))
          (is (= #{expression coefficients} (set (map #(get % "name") rows))))
          (doseq [row rows]
            (is (= "conditional_construction" (get row "kind")))
            (is (= [expression coefficients] (get row "mutual_group")))
            (is (= [[] [1] [] [1 2]] (mapv #(get % "recursive_fields") (get row "equations"))))
            (is (= [[] [(member "Coefficients.rec")] [] [(member "Expression.rec") (member "Coefficients.rec")]]
                   (mapv #(get % "recursive_callees") (get row "equations"))))
            (is (false? (get row "combined_certification"))))
          (doseq [[description replaced slot value]
                  [["arity" head-index 1 head-value]
                   ["callee" head-entry 0 wrong-callee]
                   ["field" head-call 1 tail-value]]]
            (let [changed? (volatile! false)
                  result
                  (with-redefs [b/ctor (fn [input ptr tag count scalars]
                                         (let [[region end fields :as original] (read-ctor input ptr tag count scalars)]
                                           ;; Substitute one saved field in the original recursor's equation.
                                           (if (and (identical? input parts) (= ptr replaced))
                                             (do (vreset! changed? true) [region end (assoc fields slot value)])
                                             original)))]
                    (let [read-family (structural/reader env)]
                      (mapv (comp first read-family) originals)))]
              (is @changed? description)
              (is (= ["construction_obligation" "construction_obligation"] (mapv :kind result)) description)
              (is (every? #(str/includes? (:reason %) "polynomial computation changes") result) description)))
          (imports/verify! context))
        (fixture/compile! compiler owner (str/replace polynomial "Expression (arity + 1)" "Expression (arity + 2)"))
        (let [checked (audit! compiler owner)
              issues (polynomial-rows checked)]
          (is (false? (get-in checked [:result :ok])))
          (is (= #{expression coefficients} (set (map #(get % "name") issues))))
          (is (= ["construction_obligation" "construction_obligation"] (mapv #(get % "kind") issues))))))))

(deftest ^{:kernel true :memory-gib 4 :heap-mib 1536} original-indexed-vector-keeps-its-stored-predecessor
  (fixture/with-compiler!
    (fn [{:keys [search] :as compiler}]
      (let [owner "Purelib.Data.Vector.Basic"
            consumer "RecursiveChildren.VectorReader"
            spine "module
namespace Purelib.Data
set_option genInjectivity false in
public inductive Vector (K : Type u) : Nat → Type u
  | nil : Vector K 0
  | cons {n : Nat} : K → Vector K n → Vector K (n + 1)
end Purelib.Data
"
            read "module
public import Purelib.Data.Vector.Basic
public def RecursiveChildren.length : {n : Nat} → Purelib.Data.Vector K n → Nat
  | _, .nil => 0
  | _, .cons _ tail => RecursiveChildren.length tail + 1
"
            vector-rule "structural-indexed-vector-spine-v1"
            vector-finding #(first (filter (fn [row] (= vector-rule (get row "rule"))) (findings %)))]
        (fixture/compile! compiler owner spine)
        (fixture/compile! compiler consumer read)
        (let [checked (audit! compiler consumer)
              row (vector-finding checked)
              context (imports/context search)
              env (imports/environment context [owner] true)
              pool (.-names ^purelib.artifacts.typed.Store (:store context))
              carrier-key (names/query pool (names/parse "Purelib.Data.Vector"))
              recursor-key (names/query pool (names/parse "Purelib.Data.Vector.rec"))
              declarations (LinkedHashMap. ^LinkedHashMap (:by-name env))
              original (.get declarations recursor-key)
              parts (.-parts ^purelib.artifacts.typed.Decoder (:decoder original))
              [_ _ [_ remaining-rules]] (b/ctor parts (nth (:fields original) 6) 1 2 0)]
          (is (true? (get-in checked [:result :ok])))
          (is (= "conditional_construction" (get row "kind")))
          (is (= owner (get row "owner")))
          (is (= "Purelib.Data.Vector.rec" (get row "recursor")))
          (is (= [0 3] (mapv #(get % "field_count") (get row "constructor_fields"))))
          (is (= [[] [2]] (mapv #(get % "recursive_fields") (get row "constructor_fields"))))
          (is (= consumer (get row "scanned_module")))
          (is (= "Purelib.Data.Vector" (peek (get row "dependency_path"))))
          (is (str/includes? (get row "root") "RecursiveChildren.length"))
          (is (false? (get row "combined_certification")))
          (.put declarations recursor-key (assoc-in original [:fields 6] remaining-rules))
          (let [changed (assoc env :by-name declarations)
                [issue] ((structural/reader changed) (.get declarations carrier-key))]
            (is (= "construction_obligation" (:kind issue)))
            (is (= vector-rule (:rule issue)))
            (is (str/includes? (:reason issue) "computation rules")))
          (imports/verify! context))
        (doseq [changed ["K → Vector K n → Vector K (n + 2)"
                         "K → Vector K (n + 1) → Vector K (n + 1)"]]
          (fixture/compile! compiler owner (str/replace spine "K → Vector K n → Vector K (n + 1)" changed))
          (let [checked (audit! compiler owner)
                issue (vector-finding checked)]
            (is (false? (get-in checked [:result :ok])) changed)
            (is (= "construction_obligation" (get issue "kind")) changed)
            (is (str/includes? (get issue "reason") "original fields or result length") changed)))))))

(deftest ^{:kernel true :memory-gib 4 :heap-mib 1536} retained-direct-natural-children-are-excluded
  (fixture/with-compiler!
    (fn [compiler]
      (fixture/compile! compiler plain-module plain)
      (let [result (audit! compiler plain-module)
            [issue :as found] (violations result "RecursiveChildren.Tree.branch")]
        (is (false? (get-in result [:result :ok])))
        (is (= 1 (count found)))
        (is (= ["Nat"] (get issue "domain_aliases")))
        (is (= 0 (get issue "field"))))
      (fixture/compile! compiler rejected-module rejected)
      (fixture/compile! compiler consumer-module consumer)
      (let [result (audit! compiler consumer-module)
            [issue :as found] (violations result "RecursiveChildren.read")]
        (is (false? (get-in result [:result :ok])))
        (is (= 1 (count found)))
        (is (= rejected-module (get issue "owner")))
        (is (= "RecursiveChildren.Right" (get issue "child")))
        (is (= 1 (get issue "field")))
        (is (= ["RecursiveChildren.SecondIndex" "RecursiveChildren.Index" "Nat"]
               (get issue "domain_aliases")))
        (is (= ["RecursiveChildren.read" "RecursiveChildren.Left" "RecursiveChildren.Left.branch"]
               (get issue "dependency_path")))))))

(deftest ^{:kernel true :memory-gib 4 :heap-mib 1536} exact-fin-bounds-retain-whole-and-joint-obligations
  (fixture/with-compiler!
    (fn [compiler]
      (fixture/compile! compiler restricted-module restricted)
      (let [{:keys [result] :as audit} (audit! compiler restricted-module)
            rows (into {} (map (juxt #(get % "name") identity)) (child-findings audit))
            branch (get rows "RecursiveChildren.FiniteTree.branch")
            dependent (get rows "RecursiveChildren.FiniteTree.dependent")]
        (is (false? (:ok result)))
        (is (= #{"RecursiveChildren.FiniteTree.branch" "RecursiveChildren.FiniteTree.dependent"}
               (set (keys rows))))
        (is (= {"kind" "construction_obligation" "rule" "fin-recursive-child-whole-construction-v1"
                "field" 2 "retained_original_coverage" true "combined_certification" false
                "fin_domains" [{"domain" "Fin" "dimension" 0 "constructor_prefix_binders" 2
                                "bound_expression" {"root" 0 "nodes" [["bvar" 1]]}}]}
               (select-keys branch ["kind" "rule" "field" "retained_original_coverage"
                                    "combined_certification" "fin_domains"])))
        (is (= "curried-recursive-child-enumeration-v1" (get dependent "rule")))
        (is (= "construction_obligation" (get dependent "kind")))
        (is (false? (get dependent "retained_original_coverage")))
        (is (= [0 1] (mapv #(get % "dimension") (get dependent "fin_domains"))))
        (is (= [1 2] (mapv #(get % "constructor_prefix_binders") (get dependent "fin_domains"))))
        (is (some #(= ["bvar" 0] %)
                  (get-in dependent ["fin_domains" 1 "bound_expression" "nodes"])))))))

(deftest ^{:kernel true :memory-gib 4 :heap-mib 1536} original-index-coverage-leaves-a-whole-construction-obligation
  (fixture/with-compiler!
    (fn [compiler]
      (fixture/compile! compiler enumerated-module enumerated)
      (let [result (audit! compiler enumerated-module)
            rows (into {} (map (juxt #(get % "name") identity)) (child-findings result))
            covered (get rows "RecursiveChildren.Covered.branch")
            curried (get rows "RecursiveChildren.CurriedTree.stage")]
        (is (false? (get-in result [:result :ok])))
        (is (= #{"construction_obligation"} (set (map #(get % "kind") (vals rows)))))
        (is (= {"rule" "enumerated-recursive-child-whole-construction-v1"
                "indices_field" 2 "coverage_field" 3 "field" 4
                "membership" "List.Mem" "retained_original_coverage" true "combined_certification" false}
               (select-keys covered ["rule" "indices_field" "coverage_field" "field"
                                     "membership" "retained_original_coverage" "combined_certification"])))
        (doseq [constructor ["DifferentDomain.branch" "RebuiltIndices.branch" "ErasedEnumeration.branch"]]
          (let [row (get rows (str "RecursiveChildren." constructor))]
            (is (= "direct-recursive-child-enumeration-v1" (get row "rule")) constructor)
            (is (false? (get row "retained_original_coverage")) constructor)))
        (is (= "curried-recursive-child-enumeration-v1" (get curried "rule")))
        (is (= 2 (get curried "dimensions")))))))

(def alias-definitions-module "RecursiveChildren.AliasDefinitions")
(def aliased-nested-module "RecursiveChildren.AliasedNested")

(def alias-definitions
  "module
namespace RecursiveChildren
public abbrev Same (A : Type u) := A
public abbrev Family (I A : Type) := I → A
public abbrev Ignore (_ : Type) := Nat
public structure Store (A : Type) where
  observe : Nat → Nat
  children : Nat → A
public inductive Phantom (A : Type) where
  | inert (value : Nat)
public inductive StoredAt (A : Type) : Bool → Type where
  | empty : StoredAt A true
  | callbacks (children : Nat → A) : StoredAt A false
end RecursiveChildren
")

(def aliased-nested
  "module
public import RecursiveChildren.AliasDefinitions
namespace RecursiveChildren
set_option genInjectivity false

public inductive Aliased where
  | leaf
  | result (children : Nat → Same Aliased)
  | family (children : Family Nat Aliased)
  | index (children : Same Nat → Aliased)
  | localResult (children : let A := Aliased; Nat → A)
  | immediate (child : Same Aliased)
  | ignored (observe : Nat → Ignore Aliased)

public inductive Nested where
  | leaf
  | branch (children : List Nested)
  | storedCallback (wrapper : Store Nested)
  | listOfCallbacks (children : List (Nat → Nested))
  | prefixed (children : Fin 0 → List (Nat → Nested))

public inductive WithPhantom where
  | leaf
  | phantom (child : Phantom WithPhantom)

public inductive WithSelectedIndex where
  | branch (stored : StoredAt WithSelectedIndex true)

mutual
  public inductive Parent where
    | leaf
    | branch (children : List Child)
  public inductive Child where
    | wrap (parent : Parent)
end

end RecursiveChildren
")

(deftest ^{:kernel true :memory-gib 4 :heap-mib 1536} aliased-and-nested-children-retain-original-positions
  (fixture/with-compiler!
    (fn [compiler]
      (fixture/compile! compiler alias-definitions-module alias-definitions)
      (fixture/compile! compiler aliased-nested-module aliased-nested)
      (let [audit (audit! compiler aliased-nested-module)
            rows (group-by #(get % "name") (child-findings audit))
            position #(get rows (str "RecursiveChildren." %))
            result (first (position "Aliased.result"))
            family (first (position "Aliased.family"))
            immediate (first (position "Aliased.immediate"))
            local-result (first (position "Aliased.localResult"))
            branch (first (position "Nested.branch"))
            stored (first (position "Nested.storedCallback"))
            list-callback (first (position "Nested.listOfCallbacks"))
            prefixed (first (position "Nested.prefixed"))
            phantom (first (position "WithPhantom"))
            indexed (first (position "WithSelectedIndex.branch"))
            mutual-child (first (position "Parent.branch"))]
        (is (false? (get-in audit [:result :ok])))
        (is (every? #(= 1 (count %)) (vals rows)))
        (is (= ["RecursiveChildren.Same"] (get result "result_aliases")))
        (is (= ["RecursiveChildren.Family"] (get family "result_aliases")))
        (is (= ["RecursiveChildren.Same" "Nat"] (get (first (position "Aliased.index")) "domain_aliases")))
        (doseq [row [result family local-result]]
          (is (= "direct-nat-recursive-child-exclusion-v1" (get row "rule")))
          (is (= "RecursiveChildren.Aliased" (get row "child")))
          (is (= 0 (get row "field")))
          (is (= ["Nat"] (get row "domain_aliases"))))
        (is (= "aliased-recursive-child-whole-construction-v1" (get immediate "rule")))
        (is (= 0 (get immediate "dimensions")))
        (is (nil? (position "Aliased.ignored")))
        (is (= "nested-recursive-child-whole-construction-v1" (get branch "rule")))
        (is (= [{"carrier" "List" "constructor" "List.cons" "field" 0}]
               (get branch "nested_path") (get list-callback "nested_path")))
        (is (= [{"carrier" "RecursiveChildren.Store" "constructor" "RecursiveChildren.Store.mk" "field" 1}]
               (get stored "nested_path")))
        (doseq [row [stored list-callback]]
          (is (= "nested-nat-recursive-child-exclusion-v1" (get row "rule")))
          (is (= "RecursiveChildren.Nested" (get row "child")))
          (is (= ["Nat"] (get row "domain_aliases"))))
        (is (= "nested-recursive-child-whole-construction-v1" (get prefixed "rule")))
        (is (= 2 (get prefixed "dimensions")))
        (is (= "nested-recursive-carrier-v1" (get phantom "rule")))
        (is (= 1 (get phantom "nested_auxiliaries")))
        (is (nil? (position "WithPhantom.phantom")))
        (is (= "indexed-nested-recursive-child-v1" (get indexed "rule")))
        (is (= "construction_obligation" (get indexed "kind")))
        (is (= {"carrier" "RecursiveChildren.StoredAt" "index_count" 1} (get indexed "indexed_container")))
        (is (nil? (position "WithSelectedIndex")))
        (is (= "nested-recursive-child-whole-construction-v1" (get mutual-child "rule")))
        (is (= "RecursiveChildren.Child" (get mutual-child "child")))
        (is (nil? (position "Child")))))))

(def finite-measure-module "RecursiveChildren.FiniteMeasure")
(def generic-accessibility-module "RecursiveChildren.GenericAccessibility")
(def measure-proof-dependencies-module "RecursiveChildren.MeasureProofDependencies")

(def finite-measure
  "module
namespace RecursiveChildren

public def countdown (value : Nat) : Nat :=
  WellFounded.Nat.fix (motive := fun _ : Nat => Nat) (fun n => n)
    (fun n recurse =>
      if positive : 0 < n then
        Nat.succ (recurse (Nat.pred n) (Nat.pred_lt_self positive))
      else 0) value

end RecursiveChildren
")

(def generic-accessibility
  "module
namespace RecursiveChildren

public theorem generic (value : Nat) (accessible : Acc (· < ·) value) : value = value :=
  Acc.rec (motive := fun n _ => n = n) (fun _ _ _ => rfl) accessible

end RecursiveChildren
")

(def measure-proof-dependencies
  "module
namespace RecursiveChildren

public axiom uncheckedDecrease (n : Nat) : 0 < n → Nat.pred n < n

public def uncheckedCountdown (value : Nat) : Nat :=
  WellFounded.Nat.fix (motive := fun _ : Nat => Nat) (fun n => n)
    (fun n recurse =>
      if positive : 0 < n then
        Nat.succ (recurse (Nat.pred n) (uncheckedDecrease n positive))
      else 0) value

public theorem stockEquation {A : Type} (measure : A → Nat)
    (step : (x : A) → ((y : A) → InvImage (· < ·) measure y x → Nat) → Nat) (x : A) :
    WellFounded.Nat.fix measure step x = step x (fun y _ => WellFounded.Nat.fix measure step y) :=
  WellFounded.Nat.fix_eq measure step x

end RecursiveChildren
")

(deftest ^{:kernel true :memory-gib 4 :heap-mib 1536} generic-accessibility-is-distinct-from-natural-fuel-recursion
  (fixture/with-compiler!
    (fn [compiler]
      (fixture/compile! compiler finite-measure-module finite-measure)
      (let [{:keys [result] :as audit} (audit! compiler finite-measure-module)
            [shape :as matches] (filterv #(= "natural-measure-fuel-logical-v1" (get % "rule"))
                                         (findings audit))]
        (is (true? (:ok result)) (:message result))
        (is (= 1 (count matches)))
        (is (= "conditional_construction" (get shape "kind")))
        (is (= "RecursiveChildren.countdown" (get shape "root")))
        (is (= "WellFounded.Nat.fix" (peek (get shape "dependency_path"))))
        (is (false? (get shape "combined_certification")))
        (is (some #{"WellFounded.Nat.fix._proof_1"} (get shape "checked_declarations")))
        (is (some #{"WellFounded.Nat.fix._proof_2"} (get shape "checked_declarations"))))
      (fixture/compile! compiler generic-accessibility-module generic-accessibility)
      (let [result (audit! compiler generic-accessibility-module)
            [issue :as accessibility] (filterv #(= "generic-accessibility-recursion-v1" (get % "rule"))
                                               (findings result))
            path (get issue "dependency_path")]
        (is (false? (get-in result [:result :ok])))
        (is (= 1 (count accessibility)))
        (is (= "construction_obligation" (get issue "kind")))
        (is (= "Init.WF" (get issue "owner")))
        (is (= "generic accessibility recursion requires an admitted finite specialization" (get issue "reason")))
        (is (every? #(empty? (get % "axioms")) (:rows result)))
        (is (= ["RecursiveChildren.generic" "Acc.rec"] path)))
      (fixture/compile! compiler measure-proof-dependencies-module measure-proof-dependencies)
      (let [result (audit! compiler measure-proof-dependencies-module)
            axioms (into {}
                         (comp (filter #(= "root" (get % "kind")))
                               (map (juxt #(get % "name") #(set (get % "axioms")))))
                         (:rows result))]
        (is (false? (get-in result [:result :ok])))
        (is (contains? (get axioms "RecursiveChildren.uncheckedCountdown") "RecursiveChildren.uncheckedDecrease"))
        (is (contains? (get axioms "RecursiveChildren.stockEquation") "Quot.sound"))
        (is (not-any? #(= "generic-accessibility-recursion-v1" (get % "rule")) (findings result)))))))

(deftest ^{:kernel true :memory-gib 4 :heap-mib 1536} a-changed-retained-fuel-worker-requires-admission
  (fixture/with-compiler!
    (fn [{:keys [search]}]
      (let [context (imports/context search)
            env (imports/environment context ["Init.WF"] true)
            pool (.-names ^purelib.artifacts.typed.Store (:store context))
            declarations (LinkedHashMap. ^LinkedHashMap (:by-name env))
            key #(names/query pool (names/parse %))
            fix (.get declarations (key "WellFounded.Nat.fix"))
            worker-key (key "WellFounded.Nat.fix.go")
            worker (.get declarations worker-key)
            zero-proof-name "WellFounded.Nat.fix.go._proof_1"
            zero-proof-key (key zero-proof-name)
            zero-proof (.get declarations zero-proof-key)
            original-body (nth (:fields fix) 1)
            finding #(first ((measure/reader (assoc env :by-name declarations)) fix))]
        (.put declarations worker-key (assoc-in worker [:fields 1] original-body))
        (let [result (finding)]
          (is (= "construction_obligation" (:kind result)))
          (is (= ["WellFounded.Nat.fix.go"] (:unmatched_declarations result))))
        (.put declarations worker-key worker)
        (when zero-proof
          (let [result (finding)]
            (is (= "conditional_construction" (:kind result)))
            (is (some #{zero-proof-name} (:checked_declarations result))))
          (.put declarations zero-proof-key (assoc-in zero-proof [:fields 1] original-body))
          (let [result (finding)]
            (is (= "construction_obligation" (:kind result)))
            (is (= [zero-proof-name] (:unmatched_declarations result)))))
        (imports/verify! context)))))
