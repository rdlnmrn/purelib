module
import Purelib.Data.List.Membership

public import Purelib.Integration.Partition.Interval.Chain.Presentation
import Purelib.Integration.Partition.Interval.Coverage
import Purelib.Integration.Partition.Length
public import Purelib.Data.List.Permutation
import Purelib.Data.Fin.Check
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Append
import Purelib.Data.List.Map
import Purelib.Data.List.Pairwise
import Purelib.Data.List.Sort.Basic
import Purelib.Tactic.QuotientFreeOmega

/-! # Positive interval tilings with original occurrence identities -/

namespace Purelib.Integration.Partition.Interval

open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order

set_option genInjectivity false in
/-- The original source occurrences tile the displayed directed interval.

The retained order is a permutation of all original indices. Positivity
and exact endpoint matching certify covering and disjoint interiors.
-/
public structure Tiling {count : Nat} (outer : Interval) (source : Fin count → Interval) where
  /-- The original containing interval has positive width. -/
  proper : outer.start < outer.finish
  /-- The retained original occurrence indices in their geometric order. -/
  order : List (Fin count)
  /-- Every original occurrence is used exactly once. -/
  permutation : List.Perm (List.ofFn (fun index : Fin count => index)) order
  /-- Exact endpoint incidence along the actual original occurrences. -/
  chain : Chain outer.start outer.finish (order.map source)
  /-- Every retained source interval has positive width. -/
  positive : ∀ index, (source index).start < (source index).finish

namespace Tiling

variable {count : Nat} {outer : Interval} {source : Fin count → Interval}

set_option genInjectivity false in
/-- A completed finite tiling check retains its exact result and any failed obligation. -/
public inductive Outcome (outer : Interval) (source : Fin count → Interval) where
  /-- The supplied containing interval has no positive width. -/
  | improper (failure : ¬ outer.start < outer.finish)
  /-- An original interval has no positive width. -/
  | nonpositive (index : Fin count) (failure : ¬ (source index).start < (source index).finish)
  /-- The tested order does not use the complete original occurrence inventory. -/
  | unmatched (order : List (Fin count)) (failure : Permutation.Invalid (List.ofFn fun index => index) order)
  /-- The complete tested order has an exact broken endpoint, with its original location. -/
  | disconnected (order : List (Fin count))
      (permutation : List.Perm (List.ofFn fun index => index) order)
      (failure : Chain.Presentation.Failure outer.start outer.finish (order.map source))
  /-- The retained source occurrences tile the original interval. -/
  | certified (tiling : Tiling outer source)

namespace Outcome

/-- The original interval check returned its certified tiling. -/
@[expose] public def Accepted (result : Outcome outer source) : Prop :=
  match result with
  | .certified _ => True
  | _ => False

/-- Decide success by the retained constructor of the original tiling check. -/
public instance (result : Outcome outer source) : Decidable result.Accepted := by
  unfold Accepted
  split <;> infer_instance

/-- Read the tiling from its original outcome, retaining the exact outcome equation. -/
public def readCertified (result : Outcome outer source) (accepted : result.Accepted) :
    { tiling : Tiling outer source // result = .certified tiling } := by
  cases result
  case certified tiling => exact ⟨tiling, rfl⟩
  all_goals exact False.elim accepted

end Outcome

/-- Check each source width and the exact original occurrence inventory before testing endpoint incidence. -/
private def inspect (outer : Interval) (source : Fin count → Interval)
    (ordering : List (Fin count) → List (Fin count)) : Outcome outer source :=
  if proper : outer.start < outer.finish then
    match Purelib.Data.Fin.Check.check (fun index => (source index).start < (source index).finish) with
    | .invalid index failure => .nonpositive index failure
    | .valid positive =>
      let original := List.ofFn (fun index : Fin count => index)
      let order := ordering original
      match Permutation.certify original order with
      | .error failure => .unmatched order failure
      | .ok inventory =>
        match Chain.Presentation.check outer.start outer.finish (order.map source) with
        | .rejected failure => .disconnected order inventory.permutation failure
        | .accepted chain => .certified ⟨proper, order, inventory.permutation, chain, positive⟩
  else .improper proper

/-- Check a submitted geometric order against all original source intervals. -/
public def checkOrder (outer : Interval) (source : Fin count → Interval) (order : List (Fin count)) :
    Outcome outer source :=
  inspect outer source (fun _ => order)

/-- Sort by the original rational starts and check the resulting occurrence order.

The sort retains the original indices. The verifier checks every width,
its complete permutation, and each exact chain endpoint before certifying
the tiling. A disconnected witness refers to the actual tested order.
-/
public def check (outer : Interval) (source : Fin count → Interval) : Outcome outer source :=
  inspect outer source (fun original =>
    Sort.mergeSort original (fun first last => decide ((source first).start ≤ (source last).start)))

/-- Read back membership of any original occurrence in the actual tiling order. -/
public theorem mem_order (tiling : Tiling outer source) (index : Fin count) : index ∈ tiling.order :=
  (Permutation.mem_iff tiling.permutation index).mp (Permutation.ofFn_mem _ index)

/-- The checked order has the same number of intervals as the original table. -/
public theorem order_length (tiling : Tiling outer source) : tiling.order.length = count :=
  (Permutation.length_eq tiling.permutation).symm.trans OfFn.Basic.length_ofFn

/-- Each interval in the projected chain has its original strict orientation. -/
private theorem chain_positive (tiling : Tiling outer source) :
    ∀ cell ∈ tiling.order.map source, cell.start < cell.finish := by
  intro cell member
  obtain ⟨index, _, equal⟩ := Map.mem_map.mp member
  cases equal
  exact tiling.positive index

/-- Locate an actual original source index containing the supplied parameter.

A parameter at a shared endpoint selects the earlier geometric
occurrence by the existing chain scan.
-/
public def locate (tiling : Tiling outer source) (time : Rational)
    (lower : outer.start ≤ time) (upper : time ≤ outer.finish) :
    {index : Fin count // (source index).start ≤ time ∧ time ≤ (source index).finish} :=
  have nonempty : 0 < tiling.order.length := by
    have actual := tiling.chain.nonempty tiling.proper.ne
    rw [Map.length_map] at actual
    exact actual
  let selected := Chain.locate source time tiling.order outer.start outer.finish tiling.chain nonempty lower upper
  ⟨selected.entry, selected.lower, selected.upper⟩

/-- In a forward chain every earlier finish lies at or before each later start. -/
private theorem chain_separated {start finish : Rational} {cells : List Interval}
    (chain : Chain start finish cells) (ordered : ∀ cell ∈ cells, cell.start ≤ cell.finish) :
    cells.Pairwise (fun first last => first.finish ≤ last.start) := by
  induction chain with
  | nil _ => exact .nil
  | cons tail retained =>
    have later := fun cell member => ordered cell (List.mem_cons_of_mem _ member)
    exact .cons (tail.start_le_of_ordered later) (retained later)

/-- Different original indices in a tiling have disjoint strict interiors. -/
public theorem separated (tiling : Tiling outer source) {first last : Fin count} (different : first ≠ last) :
    (source first).finish ≤ (source last).start ∨ (source last).finish ≤ (source first).start := by
  let apart := fun first last : Interval => first.finish ≤ last.start
  have projected := chain_separated tiling.chain (fun cell member => (tiling.chain_positive cell member).le)
  have indexed : tiling.order.Pairwise (fun a b => apart (source a) (source b)) :=
    Pairwise.pairwise_map.mp projected
  obtain ⟨i, first_eq⟩ := List.mem_iff_get.mp (tiling.mem_order first)
  obtain ⟨j, last_eq⟩ := List.mem_iff_get.mp (tiling.mem_order last)
  have distinct : i.val ≠ j.val :=
    fun equal => different (first_eq.symm.trans ((congrArg tiling.order.get (Fin.ext equal)).trans last_eq))
  have before (a b : Fin tiling.order.length) (strict : a.val < b.val) :
      apart (source (tiling.order.get a)) (source (tiling.order.get b)) :=
    Pairwise.pairwise_getElem indexed a.val b.val a.isLt b.isLt strict
  rcases Nat.lt_trichotomy i.val j.val with prior | equal | after
  · exact Or.inl (first_eq ▸ last_eq ▸ before i j prior)
  · exact (distinct equal).elim
  · exact Or.inr (first_eq ▸ last_eq ▸ before j i after)

/-- Strict containment at the same parameter identifies the same original interval occurrence. -/
public theorem strict_unique (tiling : Tiling outer source) {first last : Fin count} {time : Rational}
    (firstInside : (source first).start < time ∧ time < (source first).finish)
    (lastInside : (source last).start < time ∧ time < (source last).finish) : first = last := by
  by_cases same : first = last
  · exact same
  rcases tiling.separated same with before | after
  · exact ((firstInside.2.trans_le before).trans lastInside.1).false.elim
  · exact ((lastInside.2.trans_le after).trans firstInside.1).false.elim

/-- The executable location reads the unique original occurrence containing the parameter strictly. -/
public theorem locate_index_of_strict (tiling : Tiling outer source) {time : Rational}
    (lower : outer.start ≤ time) (upper : time ≤ outer.finish) (index : Fin count)
    (inside : (source index).start < time ∧ time < (source index).finish) :
    (tiling.locate time lower upper).val = index := by
  let located := tiling.locate time lower upper
  by_cases same : located.val = index
  · exact same
  rcases tiling.separated same with before | after
  · exact ((located.property.2.trans before).trans_lt inside.1).false.elim
  · exact (inside.2.trans_le (after.trans located.property.1)).false.elim

/-- Read the actual split endpoints in their exact geometric order.

The original start of each occurrence is retained once, followed by the
terminal coordinate of the containing interval.
-/
public def endpoints (tiling : Tiling outer source) : List Rational :=
  (tiling.order.map fun index => (source index).start) ++ [outer.finish]

/-- The positive chain contributes one more endpoint than original interval occurrences. -/
public theorem endpoints_length (tiling : Tiling outer source) : tiling.endpoints.length = count + 1 := by
  unfold endpoints
  rw [Append.length_append, Map.length_map, tiling.order_length]
  rfl

/-- A positive chain's starts followed by its terminal endpoint are strictly increasing. -/
private theorem chain_endpoints {start finish : Rational} {cells : List Interval}
    (chain : Chain start finish cells) (strict : ∀ cell ∈ cells, cell.start < cell.finish) :
    start ≤ finish ∧ ((cells.map Interval.start) ++ [finish]).Pairwise (· < ·) := by
  induction chain with
  | nil point =>
    exact ⟨le_rfl, Pairwise.pairwise_singleton _ point⟩
  | @cons start middle finish tail rest retained =>
    have tailStrict := fun cell member => strict cell (List.mem_cons_of_mem _ member)
    have head := strict ⟨start, middle⟩ List.mem_cons_self
    have later := retained tailStrict
    refine ⟨head.le.trans later.1, List.Pairwise.cons ?_ later.2⟩
    intro time member
    rcases Membership.mem_append.mp member with source | terminal
    · obtain ⟨cell, belongs, equal⟩ := Map.mem_map.mp source
      cases equal
      exact head.trans_le (rest.start_le_of_ordered (fun cell member => (tailStrict cell member).le) cell belongs)
    · cases Membership.mem_singleton.mp terminal
      exact head.trans_le later.1

/-- The exact split endpoints are strictly ordered, including the terminal coordinate. -/
public theorem endpoints_strict (tiling : Tiling outer source) : tiling.endpoints.Pairwise (· < ·) := by
  have ordered := (chain_endpoints tiling.chain tiling.chain_positive).2
  rw [Map.map_map] at ordered
  exact ordered

/-- The endpoint count counts distinct physical parameters. -/
public theorem endpoints_nodup (tiling : Tiling outer source) : tiling.endpoints.Nodup :=
  tiling.endpoints_strict.imp (fun strictly => strictly.ne)

/-- The original start of every source occurrence is in the exact endpoint inventory. -/
public theorem start_mem_endpoints (tiling : Tiling outer source) (index : Fin count) :
    (source index).start ∈ tiling.endpoints :=
  Membership.mem_append.mpr (Or.inl (Map.mem_map_of_mem (tiling.mem_order index)))

/-- Every original finish belongs to the exact endpoint inventory. -/
public theorem finish_mem_endpoints (tiling : Tiling outer source) (index : Fin count) :
    (source index).finish ∈ tiling.endpoints := by
  have perm := tiling.chain.endpoint_permutation (fun time => time)
  have member : (source index).finish ∈ outer.start :: (tiling.order.map source).map Interval.finish :=
    List.mem_cons_of_mem _ (Map.mem_map_of_mem (Map.mem_map_of_mem (tiling.mem_order index)))
  have moved := (Permutation.mem_iff perm _).mp member
  rcases Membership.mem_cons.mp moved with terminal | start
  · exact Membership.mem_append.mpr (Or.inr (Membership.mem_singleton.mpr terminal))
  · rw [Map.map_map] at start
    exact Membership.mem_append.mpr (Or.inl start)

/-- A parameter away from the split endpoints is located strictly inside one original occurrence. -/
public theorem locate_strict_of_not_endpoint (tiling : Tiling outer source) {time : Rational}
    (lower : outer.start ≤ time) (upper : time ≤ outer.finish) (different : time ∉ tiling.endpoints) :
    let located := tiling.locate time lower upper
    (source located.val).start < time ∧ time < (source located.val).finish := by
  let located := tiling.locate time lower upper
  refine ⟨⟨located.property.1, ?_⟩, ⟨located.property.2, ?_⟩⟩
  · intro reverse
    have equal := Basic.le_antisymm _ _ reverse located.property.1
    exact different (equal.symm ▸ tiling.start_mem_endpoints located.val)
  · intro reverse
    have equal := Basic.le_antisymm _ _ located.property.2 reverse
    exact different (equal.symm ▸ tiling.finish_mem_endpoints located.val)

/-- Read the actual interior split parameters in their geometric order.

The initial start and the terminal coordinate belong to the outer interval.
Each other start represents the junction of two successive pieces.
-/
public def interiorEndpoints (tiling : Tiling outer source) : List Rational :=
  ((tiling.order.map source).map Interval.start).tail

/-- The full observed endpoint word includes exactly the initial and terminal coordinates around the interior word. -/
public theorem endpoints_eq (tiling : Tiling outer source) :
    tiling.endpoints = outer.start :: (tiling.interiorEndpoints ++ [outer.finish]) := by
  unfold endpoints interiorEndpoints
  change (tiling.order.map (Interval.start ∘ source)) ++ [outer.finish] = _
  rw [← Map.map_map]
  have chain := tiling.chain
  cases read : tiling.order.map source with
  | nil =>
    rw [read] at chain
    have impossible := chain.nonempty tiling.proper.ne
    nomatch impossible
  | cons first rest =>
    rw [read] at chain
    have initial := chain.first_start (Nat.zero_lt_succ _)
    change first.start = outer.start at initial
    rw [List.map_cons, initial]
    rfl

/-- A positive tiling has one fewer interior parameter than original positive pieces. -/
public theorem interiorEndpoints_length (tiling : Tiling outer source) :
    tiling.interiorEndpoints.length = count - 1 := by
  have total := tiling.endpoints_length
  rw [tiling.endpoints_eq, List.length_cons, Append.length_append] at total
  change tiling.interiorEndpoints.length + 1 + 1 = count + 1 at total
  omega0

/-- Every positive tiling has at least one actual piece. -/
public theorem count_positive (tiling : Tiling outer source) : 0 < count := by
  have original := tiling.chain.nonempty tiling.proper.ne
  rw [Map.length_map, tiling.order_length] at original
  exact original

/-- The interior word has distinct original parameters. -/
public theorem interiorEndpoints_nodup (tiling : Tiling outer source) : tiling.interiorEndpoints.Nodup := by
  have ordered := tiling.endpoints_nodup
  rw [tiling.endpoints_eq] at ordered
  have tail := (List.pairwise_cons.mp ordered).2
  have removed := Pairwise.pairwise_remove_middle (before := tiling.interiorEndpoints) (after := []) tail
  rw [Append.append_nil] at removed
  exact removed

/-- Every interior split parameter is the start of an actual bounded tiling piece. -/
public theorem exists_start_of_mem_interiorEndpoints (tiling : Tiling outer source)
    {time : Rational} (member : time ∈ tiling.interiorEndpoints) :
    ∃ index : Fin count, (source index).start = time := by
  unfold interiorEndpoints at member
  have inStarts : time ∈ (tiling.order.map source).map Interval.start := by
    cases read : (tiling.order.map source).map Interval.start with
    | nil => rw [read] at member; nomatch member
    | cons first rest =>
      rw [read] at member
      exact List.mem_cons_of_mem first member
  rw [Map.map_map] at inStarts
  obtain ⟨index, _, named⟩ := Map.mem_map.mp inStarts
  exact ⟨index, named⟩

/-- The interior word retains precisely the observed endpoints strictly inside the original interval. -/
public theorem mem_interiorEndpoints (tiling : Tiling outer source) (time : Rational) :
    time ∈ tiling.interiorEndpoints ↔ time ∈ tiling.endpoints ∧ outer.start < time ∧ time < outer.finish := by
  have ordered := tiling.endpoints_strict
  rw [tiling.endpoints_eq] at ordered
  constructor
  · intro member
    have found : time ∈ tiling.interiorEndpoints ++ [outer.finish] :=
      Membership.mem_append.mpr (Or.inl member)
    refine ⟨tiling.endpoints_eq.symm ▸ List.mem_cons_of_mem _ found, (List.pairwise_cons.mp ordered).1 time found, ?_⟩
    have index := List.mem_iff_get.mp member
    obtain ⟨slot, read⟩ := index
    have between := (List.pairwise_cons.mp ordered).2
    have length := Append.length_append tiling.interiorEndpoints [outer.finish]
    have left : slot.val < (tiling.interiorEndpoints ++ [outer.finish]).length := by omega0
    have right : tiling.interiorEndpoints.length < (tiling.interiorEndpoints ++ [outer.finish]).length := by
      rw [length]
      exact Nat.lt_succ_self _
    have compared := Pairwise.pairwise_getElem between slot.val tiling.interiorEndpoints.length left right slot.isLt
    rw [Append.getElem_append_left tiling.interiorEndpoints [outer.finish] slot.val slot.isLt left] at compared
    have readLast : (tiling.interiorEndpoints ++ [outer.finish])[tiling.interiorEndpoints.length]'right =
        outer.finish :=
      Append.getElem_append_right tiling.interiorEndpoints [outer.finish] 0 (Nat.zero_lt_succ _) right
    rw [readLast] at compared
    change tiling.interiorEndpoints[slot.val] < outer.finish at compared
    exact read ▸ compared
  · rintro ⟨member, afterStart, beforeFinish⟩
    rw [tiling.endpoints_eq] at member
    rcases Membership.mem_cons.mp member with initial | rest
    · exact (afterStart.ne initial.symm).elim
    rcases Membership.mem_append.mp rest with inner | terminal
    · exact inner
    · exact (beforeFinish.ne (Membership.mem_singleton.mp terminal)).elim

end Tiling

end Purelib.Integration.Partition.Interval
