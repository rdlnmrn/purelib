module

public import Purelib.Data.Fin.Bijection.Basic
public import Purelib.Data.Fin.Bijection.Decomposition
public import Purelib.Data.Fin.Bijection.Iteration
public import Purelib.Topology.Knot.Braid.Basic
public import Purelib.Topology.Knot.Braid.Word.Writhe
public import Purelib.Topology.Knot.Closure.Basic
public import Purelib.Topology.Knot.Closure.Orbits
import Purelib.Data.Fin.Bijection.Transposition
import Purelib.Data.Fin.Cardinality
import Purelib.Data.List.Membership
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Nat.Division
import Purelib.Data.Nat.Remainder
import Purelib.Tactic.QuotientFreeOmega

/-!
# Combinatorial oriented planar link diagrams and braid-closure conversion

Represents an oriented planar link diagram with `c` crossings as an explicit
crossing-sign assignment `Fin c → CrossingSign`, an explicit gluing bijection
`glue : Bijection (2 * c) (2 * c)` from outgoing crossing ports (`2 * k` over,
`2 * k + 1` under) to incoming crossing ports, and a count of crossing-free
trivial circles. Because strands pass straight through each crossing from
incoming over/under to outgoing over/under, the strand-following permutation on
directed edges is literally `glue`.

Includes executable orbit counts for arbitrary finite bijections, exact diagram
mirroring, disjoint union, crossing-relabeling isomorphisms, and conversion
`ofBraidClosure` from any `Braid.Closure` preserving writhe.
-/

namespace Purelib.Topology.Knot.Diagram.Basic

open Purelib.Data.Fin
open Purelib.Data.Fin.Bijection
open Purelib.Data.Fin.Bijection.Basic
open Purelib.Data.List
open Purelib.Data.Nat
open Purelib.Topology.Knot.Braid

public section

/-! ## Small zero-axiom arithmetic helpers -/

/-- If `a < b * c`, then `a / b < c`. -/
theorem div_lt_of_lt_mul_direct {a b c : Nat} (h : a < b * c) : a / b < c := by
  have hDM := Division.mod_add_div a b
  by_cases hZero : b = 0
  · subst hZero; simp only [Nat.zero_mul] at h; exact False.elim (Nat.not_lt_zero _ h)
  · by_cases hLe : c ≤ a / b
    · have hMul : b * c ≤ b * (a / b) := Nat.mul_le_mul_left b hLe
      omega0
    · omega0

private theorem mod_self_direct (n : Nat) : n % n = 0 := by
  cases n with
  | zero => rfl
  | succ k =>
      have hPos : 0 < k + 1 := Nat.zero_lt_succ k
      have hDM := Division.mod_add_div (k + 1) (k + 1)
      have hLt := Nat.mod_lt (k + 1) hPos
      have hGe : 1 ≤ (k + 1) / (k + 1) := by
        by_cases hZ : (k + 1) / (k + 1) = 0
        · rw [hZ, Nat.mul_zero] at hDM; omega0
        · exact Nat.pos_of_ne_zero hZ
      have hMul : (k + 1) * 1 ≤ (k + 1) * ((k + 1) / (k + 1)) := Nat.mul_le_mul_left (k + 1) hGe
      omega0

private theorem div_self_direct {n : Nat} (hPos : 0 < n) : n / n = 1 := by
  have hDM := Division.mod_add_div n n
  rw [mod_self_direct n] at hDM
  have hEq : n * (n / n) = n * 1 := by omega0
  exact Nat.eq_of_mul_eq_mul_left hPos hEq

private theorem mod_add_self_direct {a n : Nat} (ha : a < n) : (a + n) % n = a := by
  have hPos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le a) ha
  have hDM := Division.mod_add_div (a + n) n
  have hSelf := div_self_direct hPos
  have hGe := Division.div_le_div_right (by omega0 : n ≤ a + n) n
  have hLt := div_lt_of_lt_mul_direct (by omega0 : a + n < n * 2)
  have hQ : (a + n) / n = 1 := by omega0
  rw [hQ] at hDM
  omega0

/-! ## Executable orbit counting for arbitrary finite bijections -/

set_option genInjectivity false in
/-- An explicit orbit labeling assigning each index in `Fin n` a label in `Fin k`
that is constant on orbits, hits every label, and merges only indices in the same orbit. -/
structure OrbitLabeling {n : Nat} (bijection : Bijection n n) (k : Nat) where
  /-- Component label assigned to each index. -/
  label : Fin n → Fin k
  /-- Stepping forward along the bijection preserves the label. -/
  preserved : ∀ i : Fin n, label (bijection.forward i) = label i
  /-- Every label in `Fin k` is achieved by at least one index. -/
  represented : ∀ c : Fin k, ∃ i : Fin n, label i = c
  /-- Equal labels imply forward reachability along the bijection. -/
  separated : ∀ a b : Fin n, label a = label b →
    ∃ steps : Nat, iterateForward bijection steps a = b

/-- Executable number of disjoint orbits of an arbitrary finite bijection. -/
@[expose] def orbitCount {n : Nat} (bijection : Bijection n n) : Nat :=
  (Decomposition.ofPermutation bijection).components.length

private abbrev memFin {count : Nat} (entry : Fin count) (entries : List (Fin count)) :
    Decidable (entry ∈ entries) :=
  @Membership.decideEq (Fin count) (instDecidableEqFin count) entry entries

private def locateOrbitCert {count : Nat} {bijection : Bijection count count} (entry : Fin count) :
    (components : List (Component bijection)) → entry ∈ components.flatMap Component.nodes →
      { idx : Fin components.length // entry ∈ (components[idx.val]'idx.isLt).nodes }
  | [], member => False.elim (by cases member)
  | head :: tail, member =>
      match memFin entry head.nodes with
      | isTrue visited => ⟨⟨0, Nat.zero_lt_succ tail.length⟩, visited⟩
      | isFalse absent =>
          let restMember : entry ∈ tail.flatMap Component.nodes := by
            change entry ∈ head.nodes ++ tail.flatMap Component.nodes at member
            rcases Membership.mem_append.mp member with inHead | inTail
            · exact False.elim (absent inHead)
            · exact inTail
          let sub := locateOrbitCert entry tail restMember
          ⟨⟨sub.1.val + 1, Nat.succ_lt_succ sub.1.isLt⟩, sub.2⟩

private theorem nodup_append_destruct {α : Type} :
    ∀ {left right : List α}, (left ++ right).Nodup →
      right.Nodup ∧ (∀ a ∈ left, a ∉ right)
  | [], right, h => ⟨h, fun _ ha => by cases ha⟩
  | x :: xs, right, List.Pairwise.cons hx htail => by
      have ih := nodup_append_destruct htail
      refine ⟨ih.1, fun a ha => ?_⟩
      cases ha with
      | head =>
          intro hInRight
          exact hx x (Membership.mem_append.mpr (.inr hInRight)) rfl
      | tail _ hInXs => exact ih.2 a hInXs

private theorem mem_flatMap_of_mem {α β : Type} {f : α → List β} {a : α} {b : β} :
    ∀ {xs : List α}, a ∈ xs → b ∈ f a → b ∈ xs.flatMap f
  | [], ha, _ => by cases ha
  | x :: xs, ha, hb => by
      change b ∈ f x ++ xs.flatMap f
      cases ha with
      | head => exact Membership.mem_append.mpr (.inl hb)
      | tail _ hxs => exact Membership.mem_append.mpr (.inr (mem_flatMap_of_mem hxs hb))

private theorem orbit_index_unique {count : Nat} {bijection : Bijection count count} (entry : Fin count) :
    ∀ (components : List (Component bijection)),
      (components.flatMap Component.nodes).Nodup →
      ∀ (i j : Fin components.length),
        entry ∈ (components[i.val]'i.isLt).nodes →
        entry ∈ (components[j.val]'j.isLt).nodes → i = j
  | [], _, i, _, _, _ => False.elim (Nat.not_lt_zero i.val i.isLt)
  | head :: tail, nodup, i, j, hi, hj => by
      have ⟨tailNodup, disj⟩ := nodup_append_destruct nodup
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => rfl
        | succ j' =>
            have hjMem : entry ∈ tail.flatMap Component.nodes :=
              mem_flatMap_of_mem (List.getElem_mem j'.isLt) hj
            exact False.elim (disj entry hi hjMem)
      | succ i' =>
        cases j using Fin.cases with
        | zero =>
            have hiMem : entry ∈ tail.flatMap Component.nodes :=
              mem_flatMap_of_mem (List.getElem_mem i'.isLt) hi
            exact False.elim (disj entry hj hiMem)
        | succ j' =>
            exact congrArg Fin.succ (orbit_index_unique entry tail tailNodup i' j' hi hj)

private theorem orbit_mem_of_iterate {count : Nat} {bijection : Bijection count count}
    {start : Fin count} (orbit : Orbit bijection start) {a b : Fin count}
    (ha : a ∈ orbit.nodes) (hb : b ∈ orbit.nodes) :
    ∃ steps : Nat, iterateForward bijection steps a = b := by
  rcases (orbit.mem_nodes a).mp ha with ⟨ia, hia⟩
  rcases (orbit.mem_nodes b).mp hb with ⟨ib, hib⟩
  rw [orbit.node_eq] at hia hib
  by_cases hle : ia.val ≤ ib.val
  · refine ⟨ib.val - ia.val, ?_⟩
    rw [← hia, ← iterateForward_add]
    have hEq : ia.val + (ib.val - ia.val) = ib.val := by omega0
    rw [hEq, hib]
  · refine ⟨orbit.length - ia.val + ib.val, ?_⟩
    rw [← hia, ← iterateForward_add]
    have hEq : ia.val + (orbit.length - ia.val + ib.val) = orbit.length + ib.val := by
      have := ia.isLt; omega0
    rw [hEq, iterateForward_add, orbit.returned, hib]

/-- Build the canonical `OrbitLabeling` of any finite bijection from its orbit decomposition. -/
def canonicalOrbitLabeling {n : Nat} (bijection : Bijection n n) :
    OrbitLabeling bijection (orbitCount bijection) := by
  let decomp := Decomposition.ofPermutation bijection
  let labelFn (i : Fin n) : Fin decomp.components.length :=
    (locateOrbitCert i decomp.components (Decomposition.exhaustive bijection i)).1
  have memLabel (i : Fin n) : i ∈ (decomp.components[(labelFn i).val]'(labelFn i).isLt).nodes :=
    (locateOrbitCert i decomp.components (Decomposition.exhaustive bijection i)).2
  exact
    { label := labelFn
      preserved := fun i => by
        have hIn := memLabel i
        have hFwd : bijection.forward i ∈
            (decomp.components[(labelFn i).val]'(labelFn i).isLt).nodes :=
          (decomp.components[(labelFn i).val]'(labelFn i).isLt).orbit.forward_closed hIn
        exact orbit_index_unique (bijection.forward i) decomp.components decomp.unique
          (labelFn (bijection.forward i)) (labelFn i) (memLabel (bijection.forward i)) hFwd
      represented := fun c => by
        let comp := decomp.components[c.val]'c.isLt
        refine ⟨comp.start, ?_⟩
        exact orbit_index_unique comp.start decomp.components decomp.unique
          (labelFn comp.start) c (memLabel comp.start) comp.orbit.start_mem
      separated := fun a b hab => by
        have ha := memLabel a
        have hb := memLabel b
        rw [hab] at ha
        exact orbit_mem_of_iterate (decomp.components[(labelFn b).val]'(labelFn b).isLt).orbit ha hb }

/-- Any orbit labeling is invariant under arbitrary forward iteration. -/
theorem orbitLabeling_iterate {n k : Nat} {bijection : Bijection n n}
    (L : OrbitLabeling bijection k) (steps : Nat) (i : Fin n) :
    L.label (iterateForward bijection steps i) = L.label i := by
  induction steps with
  | zero => rfl
  | succ m ih => rw [iterateForward_succ, L.preserved, ih]

private def pickOrbitRep {n k : Nat} {bijection : Bijection n n}
    (L : OrbitLabeling bijection k) (c : Fin k) : Fin n :=
  let rec go : (xs : List (Fin n)) → (∃ i ∈ xs, L.label i = c) → Fin n
    | [], h => False.elim (by rcases h with ⟨_, hm, _⟩; cases hm)
    | head :: tail, h =>
        if hHead : L.label head = c then head
        else go tail (by
          rcases h with ⟨i, hm, hi⟩
          cases hm with
          | head => exact False.elim (hHead hi)
          | tail _ ht => exact ⟨i, ht, hi⟩)
  go (List.ofFn fun i : Fin n => i) (by
    rcases L.represented c with ⟨i, hi⟩
    exact ⟨i, OfFn.Basic.mem_ofFn.mpr ⟨i, rfl⟩, hi⟩)

private theorem pickOrbitRep_spec {n k : Nat} {bijection : Bijection n n}
    (L : OrbitLabeling bijection k) (c : Fin k) :
    L.label (pickOrbitRep L c) = c := by
  unfold pickOrbitRep
  suffices ∀ (xs : List (Fin n)) (h : ∃ i ∈ xs, L.label i = c),
      L.label (pickOrbitRep.go L c xs h) = c from this _ _
  intro xs
  induction xs with
  | nil => intro h; rcases h with ⟨_, hm, _⟩; cases hm
  | cons head tail ih =>
      intro h
      unfold pickOrbitRep.go
      split
      · rename_i hHead; exact hHead
      · exact ih _

private theorem orbitLabeling_card_le {n k₁ k₂ : Nat} {bijection : Bijection n n}
    (L₁ : OrbitLabeling bijection k₁) (L₂ : OrbitLabeling bijection k₂) : k₁ ≤ k₂ := by
  let f (c : Fin k₁) : Fin k₂ := L₂.label (pickOrbitRep L₁ c)
  have inj : Function.Injective f := by
    intro a b hab
    have ha := pickOrbitRep_spec L₁ a
    have hb := pickOrbitRep_spec L₁ b
    rcases L₂.separated (pickOrbitRep L₁ a) (pickOrbitRep L₁ b) hab with ⟨steps, hreach⟩
    rw [← ha, ← hb, ← hreach, orbitLabeling_iterate]
  exact Cardinality.fin_card_le_of_injective_direct f inj

/-- Every valid `OrbitLabeling` of a bijection has label count equal to `orbitCount`. -/
theorem orbitCount_eq_of_labeling {n k : Nat} {bijection : Bijection n n}
    (L : OrbitLabeling bijection k) : k = orbitCount bijection :=
  Nat.le_antisymm
    (orbitLabeling_card_le L (canonicalOrbitLabeling bijection))
    (orbitLabeling_card_le (canonicalOrbitLabeling bijection) L)

/-- Pointwise equal bijections have the same `orbitCount`. -/
theorem orbitCount_same {n : Nat} {first second : Bijection n n}
    (same : Same first second) : orbitCount first = orbitCount second := by
  have iterEq : ∀ (m : Nat) (x : Fin n),
      iterateForward first m x = iterateForward second m x := by
    intro m x
    induction m with
    | zero => rfl
    | succ m ih => rw [iterateForward_succ, iterateForward_succ, same, ih]
  let L := canonicalOrbitLabeling first
  let transported : OrbitLabeling second (orbitCount first) :=
    { label := L.label
      preserved := fun i => by rw [← same i]; exact L.preserved i
      represented := L.represented
      separated := fun a b hab => by
        rcases L.separated a b hab with ⟨steps, hreach⟩
        exact ⟨steps, (iterEq steps a).symm.trans hreach⟩ }
  exact orbitCount_eq_of_labeling transported

/-- Conjugate bijections across any bijection `f : Bijection n m` have equal `orbitCount`. -/
theorem orbitCount_conjugate {n m : Nat} (f : Bijection n m)
    (b₁ : Bijection n n) (b₂ : Bijection m m)
    (hConj : ∀ i : Fin n, b₂.forward (f.forward i) = f.forward (b₁.forward i)) :
    orbitCount b₁ = orbitCount b₂ := by
  have iterConj : ∀ (steps : Nat) (i : Fin n),
      iterateForward b₂ steps (f.forward i) = f.forward (iterateForward b₁ steps i) := by
    intro steps i
    induction steps with
    | zero => rfl
    | succ s ih => rw [iterateForward_succ, iterateForward_succ, ih, hConj]
  let L := canonicalOrbitLabeling b₁
  let transported : OrbitLabeling b₂ (orbitCount b₁) :=
    { label := fun y => L.label (f.backward y)
      preserved := fun y => by
        have hStep := hConj (f.backward y)
        rw [f.forward_backward] at hStep
        rw [hStep, f.backward_forward]
        exact L.preserved (f.backward y)
      represented := fun c => by
        rcases L.represented c with ⟨x, hx⟩
        exact ⟨f.forward x, by rw [f.backward_forward]; exact hx⟩
      separated := fun y₁ y₂ hy => by
        rcases L.separated (f.backward y₁) (f.backward y₂) hy with ⟨steps, hreach⟩
        refine ⟨steps, ?_⟩
        have h := iterConj steps (f.backward y₁)
        rw [f.forward_backward, hreach, f.forward_backward] at h
        exact h }
  exact orbitCount_eq_of_labeling transported

/-- The unique bijection on `Fin 0` has zero orbits. -/
theorem orbitCount_zero (b : Bijection 0 0) : orbitCount b = 0 := by
  let L : OrbitLabeling b 0 :=
    { label := Fin.elim0
      preserved := fun i => Fin.elim0 i
      represented := fun c => Fin.elim0 c
      separated := fun a => Fin.elim0 a }
  exact (orbitCount_eq_of_labeling L).symm

/-- The identity bijection on `Fin n` has `n` orbits. -/
theorem orbitCount_identity (n : Nat) : orbitCount (identity n) = n := by
  let L : OrbitLabeling (identity n) n :=
    { label := fun i => i
      preserved := fun _ => rfl
      represented := fun c => ⟨c, rfl⟩
      separated := fun _ _ hab => ⟨0, hab⟩ }
  exact (orbitCount_eq_of_labeling L).symm

/-- Forward map of the disjoint sum of two bijections on `Fin n` and `Fin m`. -/
@[expose] def bijectionSumFwd {n m : Nat} (a : Bijection n n) (b : Bijection m m)
    (i : Fin (n + m)) : Fin (n + m) :=
  if h : i.val < n then
    ⟨(a.forward ⟨i.val, h⟩).val, by have := (a.forward ⟨i.val, h⟩).isLt; omega0⟩
  else
    ⟨n + (b.forward ⟨i.val - n, by have := i.isLt; omega0⟩).val,
      by have := (b.forward ⟨i.val - n, by have := i.isLt; omega0⟩).isLt; omega0⟩

/-- Backward map of the disjoint sum of two bijections on `Fin n` and `Fin m`. -/
@[expose] def bijectionSumBwd {n m : Nat} (a : Bijection n n) (b : Bijection m m)
    (i : Fin (n + m)) : Fin (n + m) :=
  if h : i.val < n then
    ⟨(a.backward ⟨i.val, h⟩).val, by have := (a.backward ⟨i.val, h⟩).isLt; omega0⟩
  else
    ⟨n + (b.backward ⟨i.val - n, by have := i.isLt; omega0⟩).val,
      by have := (b.backward ⟨i.val - n, by have := i.isLt; omega0⟩).isLt; omega0⟩

private theorem bijectionSumFwd_left {n m : Nat} (a : Bijection n n) (b : Bijection m m)
    (x : Fin n) :
    bijectionSumFwd a b ⟨x.val, by have := x.isLt; omega0⟩ =
      ⟨(a.forward x).val, by have := (a.forward x).isLt; omega0⟩ := by
  unfold bijectionSumFwd
  rw [dite_eq_left x.isLt]

private theorem bijectionSumFwd_right {n m : Nat} (a : Bijection n n) (b : Bijection m m)
    (y : Fin m) :
    bijectionSumFwd a b ⟨n + y.val, by have := y.isLt; omega0⟩ =
      ⟨n + (b.forward y).val, by have := (b.forward y).isLt; omega0⟩ := by
  unfold bijectionSumFwd
  have hNot : ¬ (n + y.val < n) := by omega0
  rw [dite_eq_right hNot]
  apply Fin.ext
  have hSub : (⟨n + y.val - n, by have := y.isLt; omega0⟩ : Fin m) = y :=
    Fin.ext (by change n + y.val - n = y.val; omega0)
  change n + (b.forward _).val = n + (b.forward y).val
  rw [hSub]

private theorem bijectionSumBwd_left {n m : Nat} (a : Bijection n n) (b : Bijection m m)
    (x : Fin n) :
    bijectionSumBwd a b ⟨x.val, by have := x.isLt; omega0⟩ =
      ⟨(a.backward x).val, by have := (a.backward x).isLt; omega0⟩ := by
  unfold bijectionSumBwd
  rw [dite_eq_left x.isLt]

private theorem bijectionSumBwd_right {n m : Nat} (a : Bijection n n) (b : Bijection m m)
    (y : Fin m) :
    bijectionSumBwd a b ⟨n + y.val, by have := y.isLt; omega0⟩ =
      ⟨n + (b.backward y).val, by have := (b.backward y).isLt; omega0⟩ := by
  unfold bijectionSumBwd
  have hNot : ¬ (n + y.val < n) := by omega0
  rw [dite_eq_right hNot]
  apply Fin.ext
  have hSub : (⟨n + y.val - n, by have := y.isLt; omega0⟩ : Fin m) = y :=
    Fin.ext (by change n + y.val - n = y.val; omega0)
  change n + (b.backward _).val = n + (b.backward y).val
  rw [hSub]

/-- Disjoint sum of two bijections on `Fin n` and `Fin m`. -/
@[expose] def bijectionSum {n m : Nat} (a : Bijection n n) (b : Bijection m m) :
    Bijection (n + m) (n + m) where
  forward := bijectionSumFwd a b
  backward := bijectionSumBwd a b
  backward_forward i := by
    by_cases h : i.val < n
    · have hi : i = ⟨(⟨i.val, h⟩ : Fin n).val, by omega0⟩ := Fin.ext rfl
      rw [hi, bijectionSumFwd_left, bijectionSumBwd_left]
      exact Fin.ext (by change (a.backward (a.forward ⟨i.val, h⟩)).val = i.val; rw [a.backward_forward])
    · let y : Fin m := ⟨i.val - n, by have := i.isLt; omega0⟩
      have hi : i = ⟨n + y.val, by have := y.isLt; omega0⟩ := Fin.ext (by change i.val = n + (i.val - n); omega0)
      rw [hi, bijectionSumFwd_right, bijectionSumBwd_right]
      exact Fin.ext (by change n + (b.backward (b.forward y)).val = n + y.val; rw [b.backward_forward])
  forward_backward i := by
    by_cases h : i.val < n
    · have hi : i = ⟨(⟨i.val, h⟩ : Fin n).val, by omega0⟩ := Fin.ext rfl
      rw [hi, bijectionSumBwd_left, bijectionSumFwd_left]
      exact Fin.ext (by change (a.forward (a.backward ⟨i.val, h⟩)).val = i.val; rw [a.forward_backward])
    · let y : Fin m := ⟨i.val - n, by have := i.isLt; omega0⟩
      have hi : i = ⟨n + y.val, by have := y.isLt; omega0⟩ := Fin.ext (by change i.val = n + (i.val - n); omega0)
      rw [hi, bijectionSumBwd_right, bijectionSumFwd_right]
      exact Fin.ext (by change n + (b.forward (b.backward y)).val = n + y.val; rw [b.forward_backward])

/-- Orbit count is additive under disjoint sum of bijections. -/
theorem orbitCount_bijectionSum {n m : Nat} (a : Bijection n n) (b : Bijection m m) :
    orbitCount (bijectionSum a b) = orbitCount a + orbitCount b := by
  let La := canonicalOrbitLabeling a
  let Lb := canonicalOrbitLabeling b
  let ka := orbitCount a
  let kb := orbitCount b
  let sumLabel (i : Fin (n + m)) : Fin (ka + kb) :=
    if h : i.val < n then
      ⟨(La.label ⟨i.val, h⟩).val, by have := (La.label ⟨i.val, h⟩).isLt; omega0⟩
    else
      ⟨ka + (Lb.label ⟨i.val - n, by have := i.isLt; omega0⟩).val,
        by have := (Lb.label ⟨i.val - n, by have := i.isLt; omega0⟩).isLt; omega0⟩
  have sumLabel_left (x : Fin n) :
      sumLabel ⟨x.val, by have := x.isLt; omega0⟩ =
        ⟨(La.label x).val, by have := (La.label x).isLt; omega0⟩ := by
    change (if h : x.val < n then _ else _) = _
    rw [dite_eq_left x.isLt]
  have sumLabel_right (y : Fin m) :
      sumLabel ⟨n + y.val, by have := y.isLt; omega0⟩ =
        ⟨ka + (Lb.label y).val, by have := (Lb.label y).isLt; omega0⟩ := by
    change (if h : n + y.val < n then _ else _) = _
    have hNot : ¬ (n + y.val < n) := by omega0
    rw [dite_eq_right hNot]
    apply Fin.ext
    have hSub : (⟨n + y.val - n, by have := y.isLt; omega0⟩ : Fin m) = y :=
      Fin.ext (by change n + y.val - n = y.val; omega0)
    change ka + (Lb.label _).val = ka + (Lb.label y).val
    rw [hSub]
  have iterLeft : ∀ (steps : Nat) (x : Fin n),
      iterateForward (bijectionSum a b) steps ⟨x.val, by have := x.isLt; omega0⟩ =
        ⟨(iterateForward a steps x).val, by have := (iterateForward a steps x).isLt; omega0⟩ := by
    intro steps x
    induction steps with
    | zero => rfl
    | succ s ih =>
        rw [iterateForward_succ, ih]
        change bijectionSumFwd a b ⟨(iterateForward a s x).val, _⟩ = _
        rw [bijectionSumFwd_left]
        apply Fin.ext
        change (a.forward (iterateForward a s x)).val = (iterateForward a (s + 1) x).val
        rw [iterateForward_succ]
  have iterRight : ∀ (steps : Nat) (y : Fin m),
      iterateForward (bijectionSum a b) steps ⟨n + y.val, by have := y.isLt; omega0⟩ =
        ⟨n + (iterateForward b steps y).val, by have := (iterateForward b steps y).isLt; omega0⟩ := by
    intro steps y
    induction steps with
    | zero => rfl
    | succ s ih =>
        rw [iterateForward_succ, ih]
        change bijectionSumFwd a b ⟨n + (iterateForward b s y).val, _⟩ = _
        rw [bijectionSumFwd_right]
        apply Fin.ext
        change n + (b.forward (iterateForward b s y)).val = n + (iterateForward b (s + 1) y).val
        rw [iterateForward_succ]
  let L : OrbitLabeling (bijectionSum a b) (ka + kb) :=
    { label := sumLabel
      preserved := fun i => by
        by_cases h : i.val < n
        · let x : Fin n := ⟨i.val, h⟩
          have hi : i = ⟨x.val, by have := x.isLt; omega0⟩ := Fin.ext rfl
          rw [hi]
          change sumLabel (bijectionSumFwd a b ⟨x.val, _⟩) = sumLabel ⟨x.val, _⟩
          rw [bijectionSumFwd_left, sumLabel_left, sumLabel_left]
          exact Fin.ext (by change (La.label (a.forward x)).val = (La.label x).val; rw [La.preserved])
        · let y : Fin m := ⟨i.val - n, by have := i.isLt; omega0⟩
          have hi : i = ⟨n + y.val, by have := y.isLt; omega0⟩ :=
            Fin.ext (by change i.val = n + (i.val - n); omega0)
          rw [hi]
          change sumLabel (bijectionSumFwd a b ⟨n + y.val, _⟩) = sumLabel ⟨n + y.val, _⟩
          rw [bijectionSumFwd_right, sumLabel_right, sumLabel_right]
          exact Fin.ext (by change ka + (Lb.label (b.forward y)).val = ka + (Lb.label y).val; rw [Lb.preserved])
      represented := fun c => by
        by_cases h : c.val < ka
        · rcases La.represented ⟨c.val, h⟩ with ⟨x, hx⟩
          refine ⟨⟨x.val, by have := x.isLt; omega0⟩, ?_⟩
          rw [sumLabel_left]
          exact Fin.ext (by change (La.label x).val = c.val; rw [hx])
        · rcases Lb.represented ⟨c.val - ka, by have := c.isLt; omega0⟩ with ⟨y, hy⟩
          refine ⟨⟨n + y.val, by have := y.isLt; omega0⟩, ?_⟩
          rw [sumLabel_right]
          exact Fin.ext (by change ka + (Lb.label y).val = c.val; rw [hy]; change ka + (c.val - ka) = c.val; omega0)
      separated := fun i j hij => by
        by_cases hi : i.val < n
        · let x : Fin n := ⟨i.val, hi⟩
          have hiEq : i = ⟨x.val, by have := x.isLt; omega0⟩ := Fin.ext rfl
          by_cases hj : j.val < n
          · let x' : Fin n := ⟨j.val, hj⟩
            have hjEq : j = ⟨x'.val, by have := x'.isLt; omega0⟩ := Fin.ext rfl
            rw [hiEq, hjEq, sumLabel_left, sumLabel_left] at hij
            have hEq : La.label x = La.label x' := Fin.ext (by
              have hv := congrArg Fin.val hij; exact hv)
            rcases La.separated x x' hEq with ⟨steps, hreach⟩
            refine ⟨steps, ?_⟩
            rw [hiEq, iterLeft steps x, hjEq]
            exact Fin.ext (by change (iterateForward a steps x).val = x'.val; rw [hreach])
          · let y' : Fin m := ⟨j.val - n, by have := j.isLt; omega0⟩
            have hjEq : j = ⟨n + y'.val, by have := y'.isLt; omega0⟩ :=
              Fin.ext (by change j.val = n + (j.val - n); omega0)
            rw [hiEq, hjEq, sumLabel_left, sumLabel_right] at hij
            have hv := congrArg Fin.val hij
            have hLt := (La.label x).isLt
            change (La.label x).val = ka + (Lb.label y').val at hv
            exact False.elim (by omega0)
        · let y : Fin m := ⟨i.val - n, by have := i.isLt; omega0⟩
          have hiEq : i = ⟨n + y.val, by have := y.isLt; omega0⟩ :=
            Fin.ext (by change i.val = n + (i.val - n); omega0)
          by_cases hj : j.val < n
          · let x' : Fin n := ⟨j.val, hj⟩
            have hjEq : j = ⟨x'.val, by have := x'.isLt; omega0⟩ := Fin.ext rfl
            rw [hiEq, hjEq, sumLabel_right, sumLabel_left] at hij
            have hv := congrArg Fin.val hij
            have hLt := (La.label x').isLt
            change ka + (Lb.label y).val = (La.label x').val at hv
            exact False.elim (by omega0)
          · let y' : Fin m := ⟨j.val - n, by have := j.isLt; omega0⟩
            have hjEq : j = ⟨n + y'.val, by have := y'.isLt; omega0⟩ :=
              Fin.ext (by change j.val = n + (j.val - n); omega0)
            rw [hiEq, hjEq, sumLabel_right, sumLabel_right] at hij
            have hv := congrArg Fin.val hij
            change ka + (Lb.label y).val = ka + (Lb.label y').val at hv
            have hEq : Lb.label y = Lb.label y' := Fin.ext (by omega0)
            rcases Lb.separated y y' hEq with ⟨steps, hreach⟩
            refine ⟨steps, ?_⟩
            rw [hiEq, iterRight steps y, hjEq]
            exact Fin.ext (by change n + (iterateForward b steps y).val = n + y'.val; rw [hreach]) }
  exact (orbitCount_eq_of_labeling L).symm

/-! ## Oriented planar link diagrams -/

/-- Port encoding for the over-strand (`2 * c`) of crossing `c`. -/
@[expose] def overPort {crossings : Nat} (c : Fin crossings) : Fin (2 * crossings) :=
  ⟨2 * c.val, by have := c.isLt; omega0⟩

/-- Port encoding for the under-strand (`2 * c + 1`) of crossing `c`. -/
@[expose] def underPort {crossings : Nat} (c : Fin crossings) : Fin (2 * crossings) :=
  ⟨2 * c.val + 1, by have := c.isLt; omega0⟩

/-- Crossing index owning port `p : Fin (2 * crossings)`. -/
@[expose] def portCrossing {crossings : Nat} (p : Fin (2 * crossings)) : Fin crossings :=
  ⟨p.val / 2, div_lt_of_lt_mul_direct (by have := p.isLt; omega0)⟩

/-- Involution on `Fin (2 * crossings)` swapping over-strand (`2 * c`) and under-strand (`2 * c + 1`) ports. -/
@[expose] def swapOverUnder (crossings : Nat) : Bijection (2 * crossings) (2 * crossings) where
  forward p :=
    if h : p.val % 2 = 0 then ⟨p.val + 1, by have := p.isLt; omega0⟩
    else ⟨p.val - 1, by have := p.isLt; omega0⟩
  backward p :=
    if h : p.val % 2 = 0 then ⟨p.val + 1, by have := p.isLt; omega0⟩
    else ⟨p.val - 1, by have := p.isLt; omega0⟩
  backward_forward p := by
    apply Fin.ext
    by_cases h : p.val % 2 = 0
    · rw [dite_eq_left h]
      have hOdd : (p.val + 1) % 2 ≠ 0 := by omega0
      change (if h' : (p.val + 1) % 2 = 0 then
          (⟨p.val + 1 + 1, by have := p.isLt; omega0⟩ : Fin (2 * crossings))
        else ⟨p.val + 1 - 1, by have := p.isLt; omega0⟩).val = p.val
      rw [dite_eq_right hOdd]
      change p.val + 1 - 1 = p.val
      omega0
    · rw [dite_eq_right h]
      have hEven : (p.val - 1) % 2 = 0 := by omega0
      change (if h' : (p.val - 1) % 2 = 0 then
          (⟨p.val - 1 + 1, by have := p.isLt; omega0⟩ : Fin (2 * crossings))
        else ⟨p.val - 1 - 1, by have := p.isLt; omega0⟩).val = p.val
      rw [dite_eq_left hEven]
      change p.val - 1 + 1 = p.val
      omega0
  forward_backward p := by
    apply Fin.ext
    by_cases h : p.val % 2 = 0
    · rw [dite_eq_left h]
      have hOdd : (p.val + 1) % 2 ≠ 0 := by omega0
      change (if h' : (p.val + 1) % 2 = 0 then
          (⟨p.val + 1 + 1, by have := p.isLt; omega0⟩ : Fin (2 * crossings))
        else ⟨p.val + 1 - 1, by have := p.isLt; omega0⟩).val = p.val
      rw [dite_eq_right hOdd]
      change p.val + 1 - 1 = p.val
      omega0
    · rw [dite_eq_right h]
      have hEven : (p.val - 1) % 2 = 0 := by omega0
      change (if h' : (p.val - 1) % 2 = 0 then
          (⟨p.val - 1 + 1, by have := p.isLt; omega0⟩ : Fin (2 * crossings))
        else ⟨p.val - 1 - 1, by have := p.isLt; omega0⟩).val = p.val
      rw [dite_eq_left hEven]
      change p.val - 1 + 1 = p.val
      omega0

set_option genInjectivity false in
/-- An oriented planar link diagram with `crossings` signed 4-valent crossings, `trivialCircles`
crossing-free unknotted circles, and an explicit port-gluing bijection `glue` sending each
outgoing port (`2 * c` over, `2 * c + 1` under) to the next incoming port along the strand. -/
structure LinkDiagram where
  /-- Number of crossings in the diagram. -/
  crossings : Nat
  /-- Number of crossing-free trivial circles. -/
  trivialCircles : Nat
  /-- Crossing sign at each crossing index. -/
  signs : Fin crossings → CrossingSign
  /-- Bijection sending each outgoing crossing port to its connected incoming crossing port. -/
  glue : Bijection (2 * crossings) (2 * crossings)

namespace LinkDiagram

/-- Sum of integer weights of a list of crossings indexed from `0` to `n - 1`. -/
@[expose] def sumWeights : (n : Nat) → (Fin n → CrossingSign) → Int
  | 0, _ => 0
  | n + 1, f => sumWeights n (fun i => f i.castSucc) + (f (Fin.last n)).weight

/-- Total signed writhe of an oriented planar link diagram. -/
@[expose] def writhe (diagram : LinkDiagram) : Int :=
  sumWeights diagram.crossings diagram.signs

/-- Executable number of link components of a planar link diagram. -/
@[expose] def componentCount (diagram : LinkDiagram) : Nat :=
  diagram.trivialCircles + orbitCount diagram.glue

/-- A planar link diagram represents a single-component knot when its component count is `1`. -/
@[expose] def IsKnot (diagram : LinkDiagram) : Prop :=
  diagram.componentCount = 1

/-- The standard zero-crossing unknot diagram. -/
@[expose] def unknot : LinkDiagram where
  crossings := 0
  trivialCircles := 1
  signs := Fin.elim0
  glue := identity 0

/-- The standard zero-crossing `k`-component unlink diagram. -/
@[expose] def unlink (k : Nat) : LinkDiagram where
  crossings := 0
  trivialCircles := k
  signs := Fin.elim0
  glue := identity 0

/-- Add one disjoint crossing-free unknotted circle to a diagram. -/
@[expose] def addCircle (diagram : LinkDiagram) : LinkDiagram where
  crossings := diagram.crossings
  trivialCircles := diagram.trivialCircles + 1
  signs := diagram.signs
  glue := diagram.glue

/-- Mirror image of a planar link diagram: reverses every crossing sign and swaps over/under ports. -/
@[expose] def mirror (diagram : LinkDiagram) : LinkDiagram where
  crossings := diagram.crossings
  trivialCircles := diagram.trivialCircles
  signs := fun c => (diagram.signs c).reverse
  glue := Bijection.comp (swapOverUnder diagram.crossings)
    (Bijection.comp diagram.glue (swapOverUnder diagram.crossings))

/-- The unknot diagram has component count `1`. -/
theorem unknot_componentCount : unknot.componentCount = 1 := by
  change 1 + orbitCount (identity 0) = 1
  rw [orbitCount_zero]

/-- The `k`-component unlink diagram has component count `k`. -/
theorem unlink_componentCount (k : Nat) : (unlink k).componentCount = k := by
  change k + orbitCount (identity 0) = k
  rw [orbitCount_zero]
  omega0

/-- Adding a trivial circle increases the component count by `1`. -/
theorem addCircle_componentCount (diagram : LinkDiagram) :
    diagram.addCircle.componentCount = diagram.componentCount + 1 := by
  change diagram.trivialCircles + 1 + orbitCount diagram.glue =
    diagram.trivialCircles + orbitCount diagram.glue + 1
  omega0

/-- Adding a trivial circle preserves writhe. -/
theorem addCircle_writhe (diagram : LinkDiagram) :
    diagram.addCircle.writhe = diagram.writhe := rfl

private theorem sumWeights_reverse (n : Nat) (f : Fin n → CrossingSign) :
    sumWeights n (fun c => (f c).reverse) = -(sumWeights n f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change sumWeights n (fun i => (f i.castSucc).reverse) + (f (Fin.last n)).reverse.weight =
        -(sumWeights n (fun i => f i.castSucc) + (f (Fin.last n)).weight)
      rw [ih (fun i => f i.castSucc), CrossingSign.weight_reverse]
      omega0

/-- Mirroring a link diagram negates its writhe. -/
theorem mirror_writhe (diagram : LinkDiagram) :
    diagram.mirror.writhe = -diagram.writhe :=
  sumWeights_reverse diagram.crossings diagram.signs

/-- Mirroring a link diagram preserves its exact component count. -/
theorem mirror_componentCount (diagram : LinkDiagram) :
    diagram.mirror.componentCount = diagram.componentCount := by
  unfold componentCount mirror
  have hOrb := orbitCount_conjugate (swapOverUnder diagram.crossings) diagram.glue
    (Bijection.comp (swapOverUnder diagram.crossings)
      (Bijection.comp diagram.glue (swapOverUnder diagram.crossings)))
    (fun i => by
      change (swapOverUnder diagram.crossings).forward
        (diagram.glue.forward ((swapOverUnder diagram.crossings).forward
          ((swapOverUnder diagram.crossings).forward i))) = _
      have hInv : (swapOverUnder diagram.crossings).forward ((swapOverUnder diagram.crossings).forward i) = i :=
        (swapOverUnder diagram.crossings).backward_forward i
      rw [hInv])
  exact congrArg (fun x => diagram.trivialCircles + x) hOrb.symm

/-- Cast port indices from `2 * c₁ + 2 * c₂` to `2 * (c₁ + c₂)`. -/
@[expose] def castSumPorts (c₁ c₂ : Nat) :
    Bijection (2 * c₁ + 2 * c₂) (2 * (c₁ + c₂)) where
  forward i := ⟨i.val, by have := i.isLt; omega0⟩
  backward i := ⟨i.val, by have := i.isLt; omega0⟩
  backward_forward _ := Fin.ext rfl
  forward_backward _ := Fin.ext rfl

/-- Cast port indices from `2 * (c₁ + c₂)` to `2 * c₁ + 2 * c₂`. -/
@[expose] def castSumPortsInv (c₁ c₂ : Nat) :
    Bijection (2 * (c₁ + c₂)) (2 * c₁ + 2 * c₂) where
  forward i := ⟨i.val, by have := i.isLt; omega0⟩
  backward i := ⟨i.val, by have := i.isLt; omega0⟩
  backward_forward _ := Fin.ext rfl
  forward_backward _ := Fin.ext rfl

/-- Disjoint union of two planar link diagrams. -/
@[expose] def disjointUnion (first second : LinkDiagram) : LinkDiagram where
  crossings := first.crossings + second.crossings
  trivialCircles := first.trivialCircles + second.trivialCircles
  signs := fun c =>
    if h : c.val < first.crossings then first.signs ⟨c.val, h⟩
    else second.signs ⟨c.val - first.crossings, by have := c.isLt; omega0⟩
  glue :=
    Bijection.comp (castSumPorts first.crossings second.crossings)
      (Bijection.comp (bijectionSum first.glue second.glue)
        (castSumPortsInv first.crossings second.crossings))

private theorem sumWeights_congr {n : Nat} {f g : Fin n → CrossingSign}
    (h : ∀ i : Fin n, f i = g i) : sumWeights n f = sumWeights n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change sumWeights n (fun i => f i.castSucc) + (f (Fin.last n)).weight =
        sumWeights n (fun i => g i.castSucc) + (g (Fin.last n)).weight
      rw [ih (fun i => h i.castSucc), h (Fin.last n)]

private theorem sumWeights_append (n m : Nat) (f : Fin n → CrossingSign) (g : Fin m → CrossingSign) :
    sumWeights (n + m) (fun c =>
      if h : c.val < n then f ⟨c.val, h⟩ else g ⟨c.val - n, by have := c.isLt; omega0⟩) =
      sumWeights n f + sumWeights m g := by
  induction m with
  | zero =>
      have hCong : sumWeights n (fun c : Fin n =>
          if h : c.val < n then f ⟨c.val, h⟩ else g ⟨c.val - n, by have := c.isLt; omega0⟩) =
          sumWeights n f :=
        sumWeights_congr (fun c => dite_eq_left c.isLt)
      change sumWeights n (fun c : Fin n =>
          if h : c.val < n then f ⟨c.val, h⟩ else g ⟨c.val - n, by have := c.isLt; omega0⟩) =
        sumWeights n f + 0
      rw [hCong]
      omega0
  | succ m ih =>
      have hLastVal : (if h : n + m < n then f ⟨n + m, h⟩ else g ⟨n + m - n, by omega0⟩) = g (Fin.last m) := by
        have hNot : ¬ (n + m < n) := by omega0
        rw [dite_eq_right hNot]
        have hSub : (⟨n + m - n, by omega0⟩ : Fin (m + 1)) = Fin.last m :=
          Fin.ext (by change n + m - n = m; omega0)
        rw [hSub]
      change sumWeights (n + m) (fun i =>
          if h : i.val < n then f ⟨i.val, h⟩ else g ⟨i.val - n, by have := i.isLt; omega0⟩) +
          (if h : n + m < n then f ⟨n + m, h⟩ else g ⟨n + m - n, by omega0⟩).weight =
        sumWeights n f + (sumWeights m (fun j => g j.castSucc) + (g (Fin.last m)).weight)
      rw [hLastVal]
      have hRec := ih (fun j => g j.castSucc)
      have hCong : sumWeights (n + m) (fun i : Fin (n + m) =>
          if h : i.val < n then f ⟨i.val, h⟩ else g ⟨i.val - n, by have := i.isLt; omega0⟩) =
          sumWeights (n + m) (fun i : Fin (n + m) =>
            if h : i.val < n then f ⟨i.val, h⟩ else g (⟨i.val - n, by have := i.isLt; omega0⟩ : Fin m).castSucc) :=
        sumWeights_congr (fun i => by
          by_cases h : i.val < n
          · rw [dite_eq_left h, dite_eq_left h]
          · rw [dite_eq_right h, dite_eq_right h]; rfl)
      rw [hCong, hRec]
      omega0

/-- Writhe is additive under disjoint union of link diagrams. -/
theorem disjointUnion_writhe (first second : LinkDiagram) :
    (disjointUnion first second).writhe = first.writhe + second.writhe :=
  sumWeights_append first.crossings second.crossings first.signs second.signs

/-- Component count is additive under disjoint union of link diagrams. -/
theorem disjointUnion_componentCount (first second : LinkDiagram) :
    (disjointUnion first second).componentCount = first.componentCount + second.componentCount := by
  unfold componentCount disjointUnion
  have hConj := orbitCount_conjugate (castSumPorts first.crossings second.crossings)
    (bijectionSum first.glue second.glue)
    (Bijection.comp (castSumPorts first.crossings second.crossings)
      (Bijection.comp (bijectionSum first.glue second.glue)
        (castSumPortsInv first.crossings second.crossings)))
    (fun i => by
      change (castSumPorts first.crossings second.crossings).forward
        ((bijectionSum first.glue second.glue).forward
          ((castSumPortsInv first.crossings second.crossings).forward
            ((castSumPorts first.crossings second.crossings).forward i))) = _
      have hId : (castSumPortsInv first.crossings second.crossings).forward
          ((castSumPorts first.crossings second.crossings).forward i) = i := Fin.ext rfl
      rw [hId])
  dsimp only
  rw [← hConj, orbitCount_bijectionSum]
  omega0

/-! ## Diagram isomorphism (crossing relabeling) -/

/-- Lift a crossing relabeling bijection `perm : Bijection c₁ c₂` to ports `Fin (2 * c₁) → Fin (2 * c₂)`. -/
@[expose] def liftCrossingBijection {c₁ c₂ : Nat} (perm : Bijection c₁ c₂) :
    Bijection (2 * c₁) (2 * c₂) where
  forward p :=
    let c := perm.forward (portCrossing p)
    ⟨2 * c.val + p.val % 2, by have := c.isLt; omega0⟩
  backward p :=
    let c := perm.backward (portCrossing p)
    ⟨2 * c.val + p.val % 2, by have := c.isLt; omega0⟩
  backward_forward p := by
    apply Fin.ext
    have hMod : (2 * (perm.forward (portCrossing p)).val + p.val % 2) % 2 = p.val % 2 := by omega0
    have hDiv : (2 * (perm.forward (portCrossing p)).val + p.val % 2) / 2 =
        (perm.forward (portCrossing p)).val := by
      have hLt : p.val % 2 < 2 := Nat.mod_lt p.val (by decide)
      have h := Division.mod_add_div (2 * (perm.forward (portCrossing p)).val + p.val % 2) 2
      omega0
    have hPort : portCrossing ⟨2 * (perm.forward (portCrossing p)).val + p.val % 2,
        by have := (perm.forward (portCrossing p)).isLt; omega0⟩ = perm.forward (portCrossing p) :=
      Fin.ext hDiv
    change 2 * (perm.backward _).val + _ = p.val
    rw [hPort, perm.backward_forward, hMod]
    have hDM := Division.mod_add_div p.val 2
    change 2 * (p.val / 2) + p.val % 2 = p.val
    omega0
  forward_backward p := by
    apply Fin.ext
    have hMod : (2 * (perm.backward (portCrossing p)).val + p.val % 2) % 2 = p.val % 2 := by omega0
    have hDiv : (2 * (perm.backward (portCrossing p)).val + p.val % 2) / 2 =
        (perm.backward (portCrossing p)).val := by
      have hLt : p.val % 2 < 2 := Nat.mod_lt p.val (by decide)
      have h := Division.mod_add_div (2 * (perm.backward (portCrossing p)).val + p.val % 2) 2
      omega0
    have hPort : portCrossing ⟨2 * (perm.backward (portCrossing p)).val + p.val % 2,
        by have := (perm.backward (portCrossing p)).isLt; omega0⟩ = perm.backward (portCrossing p) :=
      Fin.ext hDiv
    change 2 * (perm.forward _).val + _ = p.val
    rw [hPort, perm.forward_backward, hMod]
    have hDM := Division.mod_add_div p.val 2
    change 2 * (p.val / 2) + p.val % 2 = p.val
    omega0

set_option genInjectivity false in
/-- An isomorphism of oriented planar link diagrams relabels crossings while preserving signs,
trivial circles, and port gluing. -/
structure Iso (first second : LinkDiagram) where
  /-- Bijection relabeling crossing indices. -/
  crossingPerm : Bijection first.crossings second.crossings
  /-- Equal count of crossing-free trivial circles. -/
  trivialCirclesEq : first.trivialCircles = second.trivialCircles
  /-- Crossing signs are preserved under the relabeling. -/
  signsEq : ∀ c : Fin first.crossings, second.signs (crossingPerm.forward c) = first.signs c
  /-- Port gluing commutes with the lifted crossing relabeling. -/
  glueComm : ∀ p : Fin (2 * first.crossings),
    second.glue.forward ((liftCrossingBijection crossingPerm).forward p) =
      (liftCrossingBijection crossingPerm).forward (first.glue.forward p)

namespace Iso

/-- Isomorphic link diagrams have the exact same component count. -/
theorem componentCount_eq {first second : LinkDiagram} (iso : Iso first second) :
    first.componentCount = second.componentCount := by
  unfold componentCount
  have hOrb := orbitCount_conjugate (liftCrossingBijection iso.crossingPerm)
    first.glue second.glue iso.glueComm
  rw [iso.trivialCirclesEq, hOrb]

/-- Reflexivity of link diagram isomorphism. -/
@[expose] def refl (D : LinkDiagram) : Iso D D where
  crossingPerm := identity D.crossings
  trivialCirclesEq := rfl
  signsEq := fun _ => rfl
  glueComm := fun p => by
    have hId : ∀ q : Fin (2 * D.crossings),
        (liftCrossingBijection (identity D.crossings)).forward q = q := fun q => by
      apply Fin.ext
      change 2 * (q.val / 2) + q.val % 2 = q.val
      have hDM := Division.mod_add_div q.val 2
      omega0
    rw [hId p, hId (D.glue.forward p)]

/-- Symmetry (inverse) of link diagram isomorphism. -/
@[expose] def symm {first second : LinkDiagram} (iso : Iso first second) : Iso second first where
  crossingPerm := iso.crossingPerm.reverse
  trivialCirclesEq := iso.trivialCirclesEq.symm
  signsEq := fun c => by
    have h := iso.signsEq (iso.crossingPerm.backward c)
    rw [iso.crossingPerm.forward_backward] at h
    exact h.symm
  glueComm := fun p => by
    have hLiftRev : ∀ q : Fin (2 * second.crossings),
        (liftCrossingBijection iso.crossingPerm.reverse).forward q =
          (liftCrossingBijection iso.crossingPerm).backward q := fun _ => Fin.ext rfl
    rw [hLiftRev p, hLiftRev (second.glue.forward p)]
    have hComm := iso.glueComm ((liftCrossingBijection iso.crossingPerm).backward p)
    rw [(liftCrossingBijection iso.crossingPerm).forward_backward] at hComm
    have hBack := congrArg (liftCrossingBijection iso.crossingPerm).backward hComm
    rw [(liftCrossingBijection iso.crossingPerm).backward_forward] at hBack
    exact hBack.symm

/-- Transitivity (composition) of link diagram isomorphism. -/
@[expose] def trans {first second third : LinkDiagram}
    (i₁ : Iso first second) (i₂ : Iso second third) : Iso first third where
  crossingPerm := Bijection.comp i₂.crossingPerm i₁.crossingPerm
  trivialCirclesEq := i₁.trivialCirclesEq.trans i₂.trivialCirclesEq
  signsEq := fun c => (i₂.signsEq (i₁.crossingPerm.forward c)).trans (i₁.signsEq c)
  glueComm := fun p => by
    have hComp : ∀ q : Fin (2 * first.crossings),
        (liftCrossingBijection (Bijection.comp i₂.crossingPerm i₁.crossingPerm)).forward q =
          (liftCrossingBijection i₂.crossingPerm).forward
            ((liftCrossingBijection i₁.crossingPerm).forward q) := fun q => by
      apply Fin.ext
      have hMod : (2 * (i₁.crossingPerm.forward (portCrossing q)).val + q.val % 2) % 2 = q.val % 2 := by
        omega0
      have hDiv : (2 * (i₁.crossingPerm.forward (portCrossing q)).val + q.val % 2) / 2 =
          (i₁.crossingPerm.forward (portCrossing q)).val := by
        have hLt : q.val % 2 < 2 := Nat.mod_lt q.val (by decide)
        have hDM := Division.mod_add_div
          (2 * (i₁.crossingPerm.forward (portCrossing q)).val + q.val % 2) 2
        omega0
      have hPort : portCrossing ((liftCrossingBijection i₁.crossingPerm).forward q) =
          i₁.crossingPerm.forward (portCrossing q) := Fin.ext hDiv
      change 2 * (i₂.crossingPerm.forward (i₁.crossingPerm.forward (portCrossing q))).val + q.val % 2 =
        2 * (i₂.crossingPerm.forward (portCrossing ((liftCrossingBijection i₁.crossingPerm).forward q))).val +
          (2 * (i₁.crossingPerm.forward (portCrossing q)).val + q.val % 2) % 2
      rw [hPort, hMod]
    rw [hComp p, hComp (first.glue.forward p), i₂.glueComm, i₁.glueComm]

end Iso

/-- Mirroring a planar link diagram twice yields an isomorphic diagram (`D.mirror.mirror ≅ D`). -/
@[expose] def mirror_mirror_iso (D : LinkDiagram) : Iso D.mirror.mirror D where
  crossingPerm := identity D.crossings
  trivialCirclesEq := rfl
  signsEq := fun c => by
    change D.signs c = ((D.signs c).reverse).reverse
    rw [CrossingSign.reverse_reverse]
  glueComm := fun p => by
    have hId : ∀ q : Fin (2 * D.crossings),
        (liftCrossingBijection (identity D.crossings)).forward q = q := fun q => by
      apply Fin.ext
      change 2 * (q.val / 2) + q.val % 2 = q.val
      have hDM := Division.mod_add_div q.val 2
      omega0
    change D.glue.forward ((liftCrossingBijection (identity D.crossings)).forward p) =
      (liftCrossingBijection (identity D.crossings)).forward (D.mirror.mirror.glue.forward p)
    rw [hId p, hId (D.mirror.mirror.glue.forward p)]
    change D.glue.forward p =
      (swapOverUnder D.crossings).forward ((swapOverUnder D.crossings).forward
        (D.glue.forward ((swapOverUnder D.crossings).forward
          ((swapOverUnder D.crossings).forward p))))
    have hSwap : ∀ q : Fin (2 * D.crossings),
        (swapOverUnder D.crossings).forward ((swapOverUnder D.crossings).forward q) = q :=
      (swapOverUnder D.crossings).backward_forward
    rw [hSwap p, hSwap (D.glue.forward p)]

/-- Swapping the crossing indices of `disjointUnion D E` to `disjointUnion E D`. -/
@[expose] def swapBlockBijection (n m : Nat) : Bijection (n + m) (m + n) where
  forward i :=
    if h : i.val < n then ⟨m + i.val, by omega0⟩
    else ⟨i.val - n, by have := i.isLt; omega0⟩
  backward j :=
    if h : j.val < m then ⟨n + j.val, by omega0⟩
    else ⟨j.val - m, by have := j.isLt; omega0⟩
  backward_forward i := by
    by_cases h : i.val < n
    · rw [dite_eq_left h]
      have hNot : ¬ (m + i.val < m) := by omega0
      rw [dite_eq_right hNot]
      exact Fin.ext (by change m + i.val - m = i.val; omega0)
    · rw [dite_eq_right h]
      have hLt : i.val - n < m := by have := i.isLt; omega0
      rw [dite_eq_left hLt]
      exact Fin.ext (by change n + (i.val - n) = i.val; omega0)
  forward_backward j := by
    by_cases h : j.val < m
    · rw [dite_eq_left h]
      have hNot : ¬ (n + j.val < n) := by omega0
      rw [dite_eq_right hNot]
      exact Fin.ext (by change n + j.val - n = j.val; omega0)
    · rw [dite_eq_right h]
      have hLt : j.val - m < n := by have := j.isLt; omega0
      rw [dite_eq_left hLt]
      exact Fin.ext (by change m + (j.val - m) = j.val; omega0)

/-- Disjoint union of planar link diagrams is commutative up to crossing-relabeling isomorphism. -/
@[expose] def disjointUnion_comm_iso (D E : LinkDiagram) :
    Iso (disjointUnion D E) (disjointUnion E D) where
  crossingPerm := swapBlockBijection D.crossings E.crossings
  trivialCirclesEq := Nat.add_comm D.trivialCircles E.trivialCircles
  signsEq := fun c => by
    unfold disjointUnion swapBlockBijection
    dsimp only
    by_cases hc : c.val < D.crossings
    · rw [dite_eq_left hc, dite_eq_left hc]
      have hNot : ¬ (E.crossings + c.val < E.crossings) := by omega0
      rw [dite_eq_right hNot]
      exact congrArg D.signs (Fin.ext (by change E.crossings + c.val - E.crossings = c.val; omega0))
    · rw [dite_eq_right hc, dite_eq_right hc]
      have hcLt : c.val < D.crossings + E.crossings := c.isLt
      have hLt : c.val - D.crossings < E.crossings := by omega0
      rw [dite_eq_left hLt]
  glueComm := fun p => by
    have hLiftLeft : ∀ q : Fin (2 * D.crossings),
        (liftCrossingBijection (swapBlockBijection D.crossings E.crossings)).forward
          ⟨q.val, by have := q.isLt; omega0⟩ =
          ⟨2 * E.crossings + q.val, by have := q.isLt; omega0⟩ := fun q => by
      have hDiv : q.val / 2 < D.crossings := div_lt_of_lt_mul_direct q.isLt
      have hDM := Division.mod_add_div q.val 2
      apply Fin.ext
      change 2 * ((if h : q.val / 2 < D.crossings then
        (⟨E.crossings + q.val / 2, by omega0⟩ : Fin (E.crossings + D.crossings))
        else ⟨q.val / 2 - D.crossings, by omega0⟩)).val + q.val % 2 = 2 * E.crossings + q.val
      rw [dite_eq_left hDiv]
      change 2 * (E.crossings + q.val / 2) + q.val % 2 = 2 * E.crossings + q.val
      omega0
    have hLiftRight : ∀ q : Fin (2 * E.crossings),
        (liftCrossingBijection (swapBlockBijection D.crossings E.crossings)).forward
          ⟨2 * D.crossings + q.val, by have := q.isLt; omega0⟩ =
          ⟨q.val, by have := q.isLt; omega0⟩ := fun q => by
      have hDM := Division.mod_add_div q.val 2
      have hDM2 := Division.mod_add_div (2 * D.crossings + q.val) 2
      have hMod : (2 * D.crossings + q.val) % 2 = q.val % 2 := by omega0
      have hDiv : (2 * D.crossings + q.val) / 2 = D.crossings + q.val / 2 := by omega0
      have hNot : ¬ ((2 * D.crossings + q.val) / 2 < D.crossings) := by omega0
      apply Fin.ext
      change 2 * ((if h : (2 * D.crossings + q.val) / 2 < D.crossings then
        (⟨E.crossings + (2 * D.crossings + q.val) / 2, by omega0⟩ : Fin (E.crossings + D.crossings))
        else ⟨(2 * D.crossings + q.val) / 2 - D.crossings, by omega0⟩)).val +
          (2 * D.crossings + q.val) % 2 = q.val
      rw [dite_eq_right hNot]
      change 2 * ((2 * D.crossings + q.val) / 2 - D.crossings) + (2 * D.crossings + q.val) % 2 = q.val
      rw [hMod, hDiv]
      omega0
    have hGlueL : ∀ (A B : LinkDiagram) (q : Fin (2 * A.crossings)),
        (disjointUnion A B).glue.forward
            (⟨q.val, by have := q.isLt; omega0⟩ : Fin (2 * (A.crossings + B.crossings))) =
          (⟨(A.glue.forward q).val, by have := (A.glue.forward q).isLt; omega0⟩ :
            Fin (2 * (A.crossings + B.crossings))) :=
      fun A B q => by
        apply Fin.ext
        change (bijectionSumFwd A.glue B.glue ⟨q.val, by have := q.isLt; omega0⟩).val = (A.glue.forward q).val
        rw [bijectionSumFwd_left]
    have hGlueR : ∀ (A B : LinkDiagram) (q : Fin (2 * B.crossings)),
        (disjointUnion A B).glue.forward
            (⟨2 * A.crossings + q.val, by have := q.isLt; omega0⟩ : Fin (2 * (A.crossings + B.crossings))) =
          (⟨2 * A.crossings + (B.glue.forward q).val, by have := (B.glue.forward q).isLt; omega0⟩ :
            Fin (2 * (A.crossings + B.crossings))) :=
      fun A B q => by
        apply Fin.ext
        change (bijectionSumFwd A.glue B.glue
          ⟨2 * A.crossings + q.val, by have := q.isLt; omega0⟩).val =
            2 * A.crossings + (B.glue.forward q).val
        rw [bijectionSumFwd_right]
    have hpLt : p.val < 2 * (D.crossings + E.crossings) := p.isLt
    by_cases hp : p.val < 2 * D.crossings
    · let q : Fin (2 * D.crossings) := ⟨p.val, hp⟩
      have hpEq : (p : Fin (2 * (D.crossings + E.crossings))) =
          (⟨q.val, by have := q.isLt; omega0⟩ : Fin (2 * (D.crossings + E.crossings))) := Fin.ext rfl
      change (disjointUnion E D).glue.forward
          ((liftCrossingBijection (swapBlockBijection D.crossings E.crossings)).forward p) =
        (liftCrossingBijection (swapBlockBijection D.crossings E.crossings)).forward
          ((disjointUnion D E).glue.forward p)
      rw [hpEq, hLiftLeft q, hGlueR E D q, hGlueL D E q, hLiftLeft (D.glue.forward q)]
    · let q : Fin (2 * E.crossings) := ⟨p.val - 2 * D.crossings, by omega0⟩
      have hpEq : (p : Fin (2 * (D.crossings + E.crossings))) =
          (⟨2 * D.crossings + q.val, by have := q.isLt; omega0⟩ :
            Fin (2 * (D.crossings + E.crossings))) :=
        Fin.ext (by change p.val = 2 * D.crossings + (p.val - 2 * D.crossings); omega0)
      change (disjointUnion E D).glue.forward
          ((liftCrossingBijection (swapBlockBijection D.crossings E.crossings)).forward p) =
        (liftCrossingBijection (swapBlockBijection D.crossings E.crossings)).forward
          ((disjointUnion D E).glue.forward p)
      rw [hpEq, hLiftRight q, hGlueL E D q, hGlueR D E q, hLiftRight (E.glue.forward q)]

end LinkDiagram

/-! ## Conversion from arbitrary braid closures to oriented planar link diagrams -/

private theorem generator_perm_left {strands : Nat} (g : Generator strands) :
    g.permutation.forward g.left = g.right := by
  change Transposition.swapIndices g.left g.right g.left = g.right
  unfold Transposition.swapIndices
  exact ite_eq_left rfl

private theorem generator_perm_right {strands : Nat} (g : Generator strands) :
    g.permutation.forward g.right = g.left := by
  change Transposition.swapIndices g.left g.right g.right = g.left
  unfold Transposition.swapIndices
  rw [ite_eq_right g.left_ne_right.symm, ite_eq_left rfl]

/-- The braid strand position entering port `p : Fin (2 * word.length)`. -/
@[expose] def portEnterStrand {strands : Nat} (word : Word strands)
    (p : Fin (2 * word.length)) : Fin strands :=
  let c := portCrossing p
  let g := word[c.val]'c.isLt
  if p.val % 2 = 0 then
    match g.sign with
    | .positive => g.left
    | .negative => g.right
  else
    match g.sign with
    | .positive => g.right
    | .negative => g.left

/-- The braid strand position exiting port `p : Fin (2 * word.length)`. -/
@[expose] def portExitStrand {strands : Nat} (word : Word strands)
    (p : Fin (2 * word.length)) : Fin strands :=
  let c := portCrossing p
  let g := word[c.val]'c.isLt
  if p.val % 2 = 0 then
    match g.sign with
    | .positive => g.right
    | .negative => g.left
  else
    match g.sign with
    | .positive => g.left
    | .negative => g.right

/-- Crossing index of an over-port equals the crossing itself. -/
theorem portCrossing_over {n : Nat} (t : Fin n) : portCrossing (overPort t) = t :=
  Fin.ext (by change (2 * t.val) / 2 = t.val; have := Division.mod_add_div (2 * t.val) 2; omega0)

/-- Crossing index of an under-port equals the crossing itself. -/
theorem portCrossing_under {n : Nat} (t : Fin n) : portCrossing (underPort t) = t :=
  Fin.ext (by change (2 * t.val + 1) / 2 = t.val; have := Division.mod_add_div (2 * t.val + 1) 2; omega0)

/-- Entry strand of an over-port of crossing `t`. -/
theorem portEnterStrand_over {strands : Nat} (word : Word strands) (t : Fin word.length) :
    portEnterStrand word (overPort t) =
      match (word[t.val]'t.isLt).sign with
      | .positive => (word[t.val]'t.isLt).left
      | .negative => (word[t.val]'t.isLt).right := by
  unfold portEnterStrand
  have hMod : (overPort t).val % 2 = 0 := by change (2 * t.val) % 2 = 0; omega0
  rw [ite_eq_left hMod]
  have hC := portCrossing_over t
  have hG : word[(portCrossing (overPort t)).val]'(portCrossing (overPort t)).isLt = word[t.val]'t.isLt := by
    congr 1; exact congrArg Fin.val hC
  rw [hG]

/-- Entry strand of an under-port of crossing `t`. -/
theorem portEnterStrand_under {strands : Nat} (word : Word strands) (t : Fin word.length) :
    portEnterStrand word (underPort t) =
      match (word[t.val]'t.isLt).sign with
      | .positive => (word[t.val]'t.isLt).right
      | .negative => (word[t.val]'t.isLt).left := by
  unfold portEnterStrand
  have hMod : (underPort t).val % 2 ≠ 0 := by change (2 * t.val + 1) % 2 ≠ 0; omega0
  rw [ite_eq_right hMod]
  have hC := portCrossing_under t
  have hG : word[(portCrossing (underPort t)).val]'(portCrossing (underPort t)).isLt = word[t.val]'t.isLt := by
    congr 1; exact congrArg Fin.val hC
  rw [hG]

/-- Exit strand of an over-port of crossing `t`. -/
theorem portExitStrand_over {strands : Nat} (word : Word strands) (t : Fin word.length) :
    portExitStrand word (overPort t) =
      match (word[t.val]'t.isLt).sign with
      | .positive => (word[t.val]'t.isLt).right
      | .negative => (word[t.val]'t.isLt).left := by
  unfold portExitStrand
  have hMod : (overPort t).val % 2 = 0 := by change (2 * t.val) % 2 = 0; omega0
  rw [ite_eq_left hMod]
  have hC := portCrossing_over t
  have hG : word[(portCrossing (overPort t)).val]'(portCrossing (overPort t)).isLt = word[t.val]'t.isLt := by
    congr 1; exact congrArg Fin.val hC
  rw [hG]

/-- Exit strand of an under-port of crossing `t`. -/
theorem portExitStrand_under {strands : Nat} (word : Word strands) (t : Fin word.length) :
    portExitStrand word (underPort t) =
      match (word[t.val]'t.isLt).sign with
      | .positive => (word[t.val]'t.isLt).left
      | .negative => (word[t.val]'t.isLt).right := by
  unfold portExitStrand
  have hMod : (underPort t).val % 2 ≠ 0 := by change (2 * t.val + 1) % 2 ≠ 0; omega0
  rw [ite_eq_right hMod]
  have hC := portCrossing_under t
  have hG : word[(portCrossing (underPort t)).val]'(portCrossing (underPort t)).isLt = word[t.val]'t.isLt := by
    congr 1; exact congrArg Fin.val hC
  rw [hG]

/-- The exit strand of a port equals the generator's forward image of its entry strand. -/
theorem portExitStrand_eq_forward {strands : Nat} (word : Word strands)
    (p : Fin (2 * word.length)) :
    portExitStrand word p =
      (word[(portCrossing p).val]'(portCrossing p).isLt).permutation.forward (portEnterStrand word p) := by
  unfold portExitStrand portEnterStrand
  let g := word[(portCrossing p).val]'(portCrossing p).isLt
  change (if p.val % 2 = 0 then _ else _) = g.permutation.forward (if p.val % 2 = 0 then _ else _)
  by_cases hEven : p.val % 2 = 0
  · rw [ite_eq_left hEven, ite_eq_left hEven]
    cases g.sign with
    | positive => exact (generator_perm_left g).symm
    | negative => exact (generator_perm_right g).symm
  · rw [ite_eq_right hEven, ite_eq_right hEven]
    cases g.sign with
    | positive => exact (generator_perm_right g).symm
    | negative => exact (generator_perm_left g).symm

/-- Check whether crossing `t` touches strand `s`, returning the unique entry port if so. -/
@[expose] def entryPortAt {strands : Nat} (word : Word strands)
    (t : Fin word.length) (s : Fin strands) : Option (Fin (2 * word.length)) :=
  if portEnterStrand word (overPort t) = s then some (overPort t)
  else if portEnterStrand word (underPort t) = s then some (underPort t)
  else none

/-- Check whether crossing `t` touches strand `s`, returning the unique exit port if so. -/
@[expose] def exitPortAt {strands : Nat} (word : Word strands)
    (t : Fin word.length) (s : Fin strands) : Option (Fin (2 * word.length)) :=
  if portExitStrand word (overPort t) = s then some (overPort t)
  else if portExitStrand word (underPort t) = s then some (underPort t)
  else none

/-- Two ports at the same crossing have distinct entry strands. -/
private theorem portEnterStrand_over_ne_under {strands : Nat} (word : Word strands)
    (t : Fin word.length) :
    portEnterStrand word (overPort t) ≠ portEnterStrand word (underPort t) := by
  rw [portEnterStrand_over, portEnterStrand_under]
  cases (word[t.val]'t.isLt).sign with
  | positive => exact (word[t.val]'t.isLt).left_ne_right
  | negative => exact (word[t.val]'t.isLt).left_ne_right.symm

/-- Two ports at the same crossing have distinct exit strands. -/
private theorem portExitStrand_over_ne_under {strands : Nat} (word : Word strands)
    (t : Fin word.length) :
    portExitStrand word (overPort t) ≠ portExitStrand word (underPort t) := by
  rw [portExitStrand_over, portExitStrand_under]
  cases (word[t.val]'t.isLt).sign with
  | positive => exact (word[t.val]'t.isLt).left_ne_right.symm
  | negative => exact (word[t.val]'t.isLt).left_ne_right

/-- A crossing touches strand `s` at entry iff it touches strand `s` at exit. -/
theorem entryPortAt_isSome_iff_exit {strands : Nat} (word : Word strands)
    (t : Fin word.length) (s : Fin strands) :
    (entryPortAt word t s).isSome = (exitPortAt word t s).isSome := by
  unfold entryPortAt exitPortAt
  rw [portEnterStrand_over, portEnterStrand_under, portExitStrand_over, portExitStrand_under]
  cases (word[t.val]'t.isLt).sign with
  | positive =>
      by_cases hL : (word[t.val]'t.isLt).left = s
      · by_cases hR : (word[t.val]'t.isLt).right = s
        · rw [ite_eq_left hL, ite_eq_left hR]
        · rw [ite_eq_left hL, ite_eq_right hR, ite_eq_left hL]; rfl
      · by_cases hR : (word[t.val]'t.isLt).right = s
        · rw [ite_eq_right hL, ite_eq_left hR, ite_eq_left hR]; rfl
        · rw [ite_eq_right hL, ite_eq_right hR, ite_eq_right hR, ite_eq_right hL]
  | negative =>
      by_cases hL : (word[t.val]'t.isLt).left = s
      · by_cases hR : (word[t.val]'t.isLt).right = s
        · rw [ite_eq_left hR, ite_eq_left hL]
        · rw [ite_eq_right hR, ite_eq_left hL, ite_eq_left hL]; rfl
      · by_cases hR : (word[t.val]'t.isLt).right = s
        · rw [ite_eq_left hR, ite_eq_right hL, ite_eq_left hR]; rfl
        · rw [ite_eq_right hR, ite_eq_right hL, ite_eq_right hL, ite_eq_right hR]

/-- Finding the entry port of `p` at its own crossing returns `some p`. -/
theorem entryPortAt_self {strands : Nat} (word : Word strands)
    (p : Fin (2 * word.length)) :
    entryPortAt word (portCrossing p) (portEnterStrand word p) = some p := by
  unfold entryPortAt
  have hDM := Division.mod_add_div p.val 2
  by_cases hEven : p.val % 2 = 0
  · have hP : overPort (portCrossing p) = p := Fin.ext (by change 2 * (p.val / 2) = p.val; omega0)
    rw [hP, ite_eq_left rfl]
  · have hP : underPort (portCrossing p) = p := Fin.ext (by change 2 * (p.val / 2) + 1 = p.val; omega0)
    have hNe : portEnterStrand word (overPort (portCrossing p)) ≠ portEnterStrand word p := by
      have h := portEnterStrand_over_ne_under word (portCrossing p)
      rw [hP] at h
      exact h
    rw [ite_eq_right hNe, hP, ite_eq_left rfl]

/-- Finding the exit port of `p` at its own crossing returns `some p`. -/
theorem exitPortAt_self {strands : Nat} (word : Word strands)
    (p : Fin (2 * word.length)) :
    exitPortAt word (portCrossing p) (portExitStrand word p) = some p := by
  unfold exitPortAt
  have hDM := Division.mod_add_div p.val 2
  by_cases hEven : p.val % 2 = 0
  · have hP : overPort (portCrossing p) = p := Fin.ext (by change 2 * (p.val / 2) = p.val; omega0)
    rw [hP, ite_eq_left rfl]
  · have hP : underPort (portCrossing p) = p := Fin.ext (by change 2 * (p.val / 2) + 1 = p.val; omega0)
    have hNe : portExitStrand word (overPort (portCrossing p)) ≠ portExitStrand word p := by
      have h := portExitStrand_over_ne_under word (portCrossing p)
      rw [hP] at h
      exact h
    rw [ite_eq_right hNe, hP, ite_eq_left rfl]

/-- Specification of a `some` result from `entryPortAt`. -/
theorem entryPortAt_some_spec {strands : Nat} (word : Word strands)
    (t : Fin word.length) (s : Fin strands) (q : Fin (2 * word.length))
    (h : entryPortAt word t s = some q) :
    portCrossing q = t ∧ portEnterStrand word q = s := by
  unfold entryPortAt at h
  by_cases h0 : portEnterStrand word (overPort t) = s
  · rw [ite_eq_left h0] at h
    have hq : q = overPort t := Option.some.inj h.symm
    rw [hq]
    exact ⟨portCrossing_over t, h0⟩
  · rw [ite_eq_right h0] at h
    by_cases h1 : portEnterStrand word (underPort t) = s
    · rw [ite_eq_left h1] at h
      have hq : q = underPort t := Option.some.inj h.symm
      rw [hq]
      exact ⟨portCrossing_under t, h1⟩
    · rw [ite_eq_right h1] at h; cases h

/-- Specification of a `some` result from `exitPortAt`. -/
theorem exitPortAt_some_spec {strands : Nat} (word : Word strands)
    (t : Fin word.length) (s : Fin strands) (p : Fin (2 * word.length))
    (h : exitPortAt word t s = some p) :
    portCrossing p = t ∧ portExitStrand word p = s := by
  unfold exitPortAt at h
  by_cases h0 : portExitStrand word (overPort t) = s
  · rw [ite_eq_left h0] at h
    have hp : p = overPort t := Option.some.inj h.symm
    rw [hp]
    exact ⟨portCrossing_over t, h0⟩
  · rw [ite_eq_right h0] at h
    by_cases h1 : portExitStrand word (underPort t) = s
    · rw [ite_eq_left h1] at h
      have hp : p = underPort t := Option.some.inj h.symm
      rw [hp]
      exact ⟨portCrossing_under t, h1⟩
    · rw [ite_eq_right h1] at h; cases h

/-- Scan forward cyclically from crossing `start` for the first crossing touching strand `s`. -/
@[expose] def scanForwardAux {strands : Nat} (word : Word strands) (hPos : 0 < word.length)
    (start : Nat) (s : Fin strands) : (step rem : Nat) →
    Option (Fin (2 * word.length))
  | _, 0 => none
  | step, rem + 1 =>
      match entryPortAt word ⟨(start + step) % word.length, Nat.mod_lt _ hPos⟩ s with
      | some q => some q
      | none => scanForwardAux word hPos start s (step + 1) rem

/-- Scan backward cyclically from crossing `start` for the first crossing whose exit touches strand `s`. -/
@[expose] def scanBackwardAux {strands : Nat} (word : Word strands) (hPos : 0 < word.length)
    (start : Nat) (s : Fin strands) : (step rem : Nat) →
    Option (Fin (2 * word.length))
  | _, 0 => none
  | step, rem + 1 =>
      match exitPortAt word
        ⟨(start + word.length - step % word.length) % word.length, Nat.mod_lt _ hPos⟩ s with
      | some p => some p
      | none => scanBackwardAux word hPos start s (step + 1) rem

/-- Forward scan returns `some` whenever some offset within `rem` hits strand `s`. -/
theorem scanForwardAux_some_of_hit {strands : Nat} (word : Word strands)
    (hPos : 0 < word.length) (start : Nat) (s : Fin strands)
    (step rem k : Nat) (hk : k < rem)
    (hHit : (entryPortAt word ⟨(start + (step + k)) % word.length, Nat.mod_lt _ hPos⟩ s).isSome = true) :
    ∃ q, scanForwardAux word hPos start s step rem = some q := by
  induction rem generalizing step k with
  | zero => exact False.elim (Nat.not_lt_zero _ hk)
  | succ rem ih =>
      cases hCur : entryPortAt word ⟨(start + step) % word.length, Nat.mod_lt _ hPos⟩ s with
      | some q =>
          refine ⟨q, ?_⟩
          unfold scanForwardAux
          rw [hCur]
      | none =>
          cases k with
          | zero =>
              have h0 : step + 0 = step := Nat.add_zero step
              rw [h0, hCur] at hHit; cases hHit
          | succ k' =>
              have hAssoc : start + (step + (k' + 1)) = start + ((step + 1) + k') := by omega0
              rw [hAssoc] at hHit
              rcases ih (step + 1) k' (Nat.lt_of_succ_lt_succ hk) hHit with ⟨q, hq⟩
              refine ⟨q, ?_⟩
              unfold scanForwardAux
              rw [hCur]
              exact hq

/-- Backward scan returns `some` whenever some offset within `rem` hits strand `s`. -/
theorem scanBackwardAux_some_of_hit {strands : Nat} (word : Word strands)
    (hPos : 0 < word.length) (start : Nat) (s : Fin strands)
    (step rem k : Nat) (hk : k < rem)
    (hHit : (exitPortAt word
      ⟨(start + word.length - (step + k) % word.length) % word.length, Nat.mod_lt _ hPos⟩ s).isSome = true) :
    ∃ p, scanBackwardAux word hPos start s step rem = some p := by
  induction rem generalizing step k with
  | zero => exact False.elim (Nat.not_lt_zero _ hk)
  | succ rem ih =>
      cases hCur : exitPortAt word
          ⟨(start + word.length - step % word.length) % word.length, Nat.mod_lt _ hPos⟩ s with
      | some p =>
          refine ⟨p, ?_⟩
          unfold scanBackwardAux
          rw [hCur]
      | none =>
          cases k with
          | zero =>
              have h0 : step + 0 = step := Nat.add_zero step
              rw [h0, hCur] at hHit; cases hHit
          | succ k' =>
              have hAssoc : step + (k' + 1) = (step + 1) + k' := by omega0
              rw [hAssoc] at hHit
              rcases ih (step + 1) k' (Nat.lt_of_succ_lt_succ hk) hHit with ⟨p, hp⟩
              refine ⟨p, ?_⟩
              unfold scanBackwardAux
              rw [hCur]
              exact hp

/-- Specification of a `some` result from `scanForwardAux`: minimal forward hit offset. -/
theorem scanForwardAux_spec {strands : Nat} (word : Word strands)
    (hPos : 0 < word.length) (start : Nat) (s : Fin strands) :
    ∀ (step rem : Nat) (q : Fin (2 * word.length)),
      scanForwardAux word hPos start s step rem = some q →
      ∃ k, k < rem ∧
        entryPortAt word ⟨(start + (step + k)) % word.length, Nat.mod_lt _ hPos⟩ s = some q ∧
        (∀ j, j < k →
          entryPortAt word ⟨(start + (step + j)) % word.length, Nat.mod_lt _ hPos⟩ s = none)
  | _, 0, _, h => by cases h
  | step, rem + 1, q, h => by
      unfold scanForwardAux at h
      cases hCur : entryPortAt word ⟨(start + step) % word.length, Nat.mod_lt _ hPos⟩ s with
      | some q' =>
          rw [hCur] at h
          have hEq : q' = q := Option.some.inj h
          rw [← hEq]
          exact ⟨0, Nat.zero_lt_succ _, hCur, fun j hj => False.elim (Nat.not_lt_zero _ hj)⟩
      | none =>
          rw [hCur] at h
          rcases scanForwardAux_spec word hPos start s (step + 1) rem q h with ⟨k, hk, hHit, hNone⟩
          refine ⟨k + 1, Nat.succ_lt_succ hk, ?_, ?_⟩
          · have hAssoc : start + (step + (k + 1)) = start + ((step + 1) + k) := by omega0
            rw [hAssoc]; exact hHit
          · intro j hj
            cases j with
            | zero => exact hCur
            | succ j' =>
                have hAssoc : start + (step + (j' + 1)) = start + ((step + 1) + j') := by omega0
                rw [hAssoc]; exact hNone j' (Nat.lt_of_succ_lt_succ hj)

/-- Specification of a `some` result from `scanBackwardAux`: minimal backward hit offset. -/
theorem scanBackwardAux_spec {strands : Nat} (word : Word strands)
    (hPos : 0 < word.length) (start : Nat) (s : Fin strands) :
    ∀ (step rem : Nat) (p : Fin (2 * word.length)),
      scanBackwardAux word hPos start s step rem = some p →
      ∃ k, k < rem ∧
        exitPortAt word
          ⟨(start + word.length - (step + k) % word.length) % word.length, Nat.mod_lt _ hPos⟩ s = some p ∧
        (∀ j, j < k →
          exitPortAt word
            ⟨(start + word.length - (step + j) % word.length) % word.length, Nat.mod_lt _ hPos⟩ s = none)
  | _, 0, _, h => by cases h
  | step, rem + 1, p, h => by
      unfold scanBackwardAux at h
      cases hCur : exitPortAt word
          ⟨(start + word.length - step % word.length) % word.length, Nat.mod_lt _ hPos⟩ s with
      | some p' =>
          rw [hCur] at h
          have hEq : p' = p := Option.some.inj h
          rw [← hEq]
          exact ⟨0, Nat.zero_lt_succ _, hCur, fun j hj => False.elim (Nat.not_lt_zero _ hj)⟩
      | none =>
          rw [hCur] at h
          rcases scanBackwardAux_spec word hPos start s (step + 1) rem p h with ⟨k, hk, hHit, hNone⟩
          refine ⟨k + 1, Nat.succ_lt_succ hk, ?_, ?_⟩
          · have hAssoc : step + (k + 1) = (step + 1) + k := by omega0
            rw [hAssoc]; exact hHit
          · intro j hj
            cases j with
            | zero => exact hCur
            | succ j' =>
                have hAssoc : step + (j' + 1) = (step + 1) + j' := by omega0
                rw [hAssoc]; exact hNone j' (Nat.lt_of_succ_lt_succ hj)

/-- `scanBackwardAux` returns `some p` when `k` is the first backward hit offset. -/
theorem scanBackwardAux_eq_at {strands : Nat} (word : Word strands)
    (hPos : 0 < word.length) (start : Nat) (s : Fin strands) :
    ∀ (step rem k : Nat) (p : Fin (2 * word.length)), k < rem →
      exitPortAt word
        ⟨(start + word.length - (step + k) % word.length) % word.length, Nat.mod_lt _ hPos⟩ s = some p →
      (∀ j, j < k →
        exitPortAt word
          ⟨(start + word.length - (step + j) % word.length) % word.length, Nat.mod_lt _ hPos⟩ s = none) →
      scanBackwardAux word hPos start s step rem = some p
  | _, 0, _, _, hk, _, _ => False.elim (Nat.not_lt_zero _ hk)
  | step, rem + 1, 0, p, _, hHit, _ => by
      unfold scanBackwardAux
      have h0 : step + 0 = step := Nat.add_zero step
      rw [h0] at hHit
      rw [hHit]
  | step, rem + 1, k + 1, p, hk, hHit, hNone => by
      unfold scanBackwardAux
      have h0 := hNone 0 (Nat.zero_lt_succ k)
      have hz : step + 0 = step := Nat.add_zero step
      rw [hz] at h0
      rw [h0]
      have hAssoc : step + (k + 1) = (step + 1) + k := by omega0
      rw [hAssoc] at hHit
      exact scanBackwardAux_eq_at word hPos start s (step + 1) rem k p (Nat.lt_of_succ_lt_succ hk)
        hHit (fun j hj => by
          have hA : (step + 1) + j = step + (j + 1) := by omega0
          rw [hA]; exact hNone (j + 1) (Nat.succ_lt_succ hj))

/-- `scanForwardAux` returns `some q` when `k` is the first forward hit offset. -/
theorem scanForwardAux_eq_at {strands : Nat} (word : Word strands)
    (hPos : 0 < word.length) (start : Nat) (s : Fin strands) :
    ∀ (step rem k : Nat) (q : Fin (2 * word.length)), k < rem →
      entryPortAt word ⟨(start + (step + k)) % word.length, Nat.mod_lt _ hPos⟩ s = some q →
      (∀ j, j < k →
        entryPortAt word ⟨(start + (step + j)) % word.length, Nat.mod_lt _ hPos⟩ s = none) →
      scanForwardAux word hPos start s step rem = some q
  | _, 0, _, _, hk, _, _ => False.elim (Nat.not_lt_zero _ hk)
  | step, rem + 1, 0, q, _, hHit, _ => by
      unfold scanForwardAux
      have h0 : step + 0 = step := Nat.add_zero step
      rw [h0] at hHit
      rw [hHit]
  | step, rem + 1, k + 1, q, hk, hHit, hNone => by
      unfold scanForwardAux
      have h0 := hNone 0 (Nat.zero_lt_succ k)
      have hz : step + 0 = step := Nat.add_zero step
      rw [hz] at h0
      rw [h0]
      have hAssoc : start + (step + (k + 1)) = start + ((step + 1) + k) := by omega0
      rw [hAssoc] at hHit
      exact scanForwardAux_eq_at word hPos start s (step + 1) rem k q (Nat.lt_of_succ_lt_succ hk)
        hHit (fun j hj => by
          have hA : start + ((step + 1) + j) = start + (step + (j + 1)) := by omega0
          rw [hA]; exact hNone (j + 1) (Nat.succ_lt_succ hj))

private theorem mod_sub_self_direct {x L : Nat} (h1 : L ≤ x) (h2 : x < 2 * L) : x % L = x - L := by
  have hPos : 0 < L := by omega0
  have hDM := Division.mod_add_div x L
  have hSelf := div_self_direct hPos
  have ha' := Division.div_le_div_right h1 L
  have hb' := div_lt_of_lt_mul_direct (by omega0 : x < L * 2)
  have hQ : x / L = 1 := by omega0
  rw [hQ] at hDM
  omega0

private theorem mod_add_sub_cancel (L a d : Nat) (ha : a < L) (hd : d ≤ L) :
    ((a + d) % L + L - d % L) % L = a := by
  by_cases hdEq : d = L
  · rw [hdEq, mod_self_direct L, Nat.sub_zero, mod_add_self_direct ha, mod_add_self_direct ha]
  · have hdLt : d < L := by omega0
    rw [Remainder.mod_eq_of_lt hdLt]
    by_cases hSum : a + d < L
    · rw [Remainder.mod_eq_of_lt hSum]
      have hEq : a + d + L - d = a + L := by omega0
      rw [hEq, mod_add_self_direct ha]
    · rw [mod_sub_self_direct (x := a + d) (by omega0) (by omega0)]
      have hEq : a + d - L + L - d = a := by omega0
      rw [hEq, Remainder.mod_eq_of_lt ha]

private theorem mod_sub_add_cancel (L a d : Nat) (ha : a < L) (hd : d ≤ L) :
    ((a + L - d % L) % L + d) % L = a := by
  by_cases hdEq : d = L
  · rw [hdEq, mod_self_direct L, Nat.sub_zero, mod_add_self_direct ha, mod_add_self_direct ha]
  · have hdLt : d < L := by omega0
    rw [Remainder.mod_eq_of_lt hdLt]
    by_cases hGe : d ≤ a
    · have hEq : a + L - d = (a - d) + L := by omega0
      rw [hEq, mod_add_self_direct (by omega0)]
      have hSum : a - d + d = a := by omega0
      rw [hSum, Remainder.mod_eq_of_lt ha]
    · have hLt : a + L - d < L := by omega0
      rw [Remainder.mod_eq_of_lt hLt]
      have hSum : a + L - d + d = a + L := by omega0
      rw [hSum, mod_add_self_direct ha]

private theorem mod_eq_of_diff {L x y : Nat} (hx : x < 2 * L) (hy : y < 2 * L)
    (hDiff : x = y ∨ x = y + L ∨ y = x + L) : x % L = y % L := by
  rcases hDiff with hEq | hXL | hYL
  · rw [hEq]
  · rw [hXL, mod_add_self_direct (by omega0), Remainder.mod_eq_of_lt (by omega0)]
  · rw [hYL, mod_add_self_direct (by omega0), Remainder.mod_eq_of_lt (by omega0)]

private theorem mod_sub_shift (L a k j : Nat) (ha : a < L) (hk : k < L) (hj : j < k) :
    ((a + (1 + k)) % L + L - (1 + j) % L) % L = (a + (1 + (k - 1 - j))) % L := by
  have hModLt1 : 1 + j < L := by omega0
  rw [Remainder.mod_eq_of_lt hModLt1]
  by_cases h1 : a + (1 + k) < L
  · rw [Remainder.mod_eq_of_lt h1]
    exact mod_eq_of_diff (by omega0) (by omega0) (.inr (.inl (by omega0)))
  · rw [mod_sub_self_direct (x := a + (1 + k)) (by omega0) (by omega0)]
    exact mod_eq_of_diff (by omega0) (by omega0) (.inl (by omega0))

private theorem mod_add_shift (L a k j : Nat) (ha : a < L) (hk : k < L) (hj : j < k) :
    ((a + L - (1 + k) % L) % L + (1 + j)) % L =
      (a + L - (1 + (k - 1 - j)) % L) % L := by
  have hK1 : 1 + (k - 1 - j) < L := by omega0
  rw [Remainder.mod_eq_of_lt hK1]
  by_cases hkEq : 1 + k = L
  · rw [hkEq, mod_self_direct L, Nat.sub_zero, mod_add_self_direct ha]
    exact mod_eq_of_diff (by omega0) (by omega0) (.inl (by omega0))
  · have hkLt : 1 + k < L := by omega0
    rw [Remainder.mod_eq_of_lt hkLt]
    by_cases hSub : a + L - (1 + k) < L
    · rw [Remainder.mod_eq_of_lt hSub]
      exact mod_eq_of_diff (by omega0) (by omega0) (.inl (by omega0))
    · rw [mod_sub_self_direct (x := a + L - (1 + k)) (by omega0) (by omega0)]
      exact mod_eq_of_diff (by omega0) (by omega0) (.inr (.inr (by omega0)))

/-- Forward gluing map along strands of a braid closure. -/
@[expose] def braidGlueForward {strands : Nat} (word : Word strands)
    (p : Fin (2 * word.length)) : Fin (2 * word.length) :=
  have hPos : 0 < word.length := by have := p.isLt; omega0
  let t := portCrossing p
  let s := portExitStrand word p
  match hScan : scanForwardAux word hPos t.val s 1 word.length with
  | some q => q
  | none =>
      False.elim (by
        have hHit : (entryPortAt word ⟨(t.val + (1 + (word.length - 1))) % word.length,
            Nat.mod_lt _ hPos⟩ s).isSome = true := by
          have hIdx : (⟨(t.val + (1 + (word.length - 1))) % word.length,
              Nat.mod_lt _ hPos⟩ : Fin word.length) = t := by
            apply Fin.ext
            change (t.val + (1 + (word.length - 1))) % word.length = t.val
            have hEq : t.val + (1 + (word.length - 1)) = t.val + word.length := by omega0
            rw [hEq]
            exact mod_add_self_direct t.isLt
          rw [hIdx, entryPortAt_isSome_iff_exit, exitPortAt_self]; rfl
        rcases scanForwardAux_some_of_hit word hPos t.val s 1 word.length (word.length - 1)
          (by omega0) hHit with ⟨q, hq⟩
        rw [hScan] at hq; cases hq)

/-- Backward gluing map along strands of a braid closure. -/
@[expose] def braidGlueBackward {strands : Nat} (word : Word strands)
    (q : Fin (2 * word.length)) : Fin (2 * word.length) :=
  have hPos : 0 < word.length := by have := q.isLt; omega0
  let t := portCrossing q
  let s := portEnterStrand word q
  match hScan : scanBackwardAux word hPos t.val s 1 word.length with
  | some p => p
  | none =>
      False.elim (by
        have hHit : (exitPortAt word
            ⟨(t.val + word.length - (1 + (word.length - 1)) % word.length) % word.length,
              Nat.mod_lt _ hPos⟩ s).isSome = true := by
          have hIdx : (⟨(t.val + word.length - (1 + (word.length - 1)) % word.length) % word.length,
              Nat.mod_lt _ hPos⟩ : Fin word.length) = t := by
            apply Fin.ext
            change (t.val + word.length - (1 + (word.length - 1)) % word.length) % word.length = t.val
            have hEq : 1 + (word.length - 1) = word.length := by omega0
            rw [hEq, mod_self_direct word.length, Nat.sub_zero]
            exact mod_add_self_direct t.isLt
          rw [hIdx, ← entryPortAt_isSome_iff_exit, entryPortAt_self]; rfl
        rcases scanBackwardAux_some_of_hit word hPos t.val s 1 word.length (word.length - 1)
          (by omega0) hHit with ⟨p, hp⟩
        rw [hScan] at hp; cases hp)

/-- `braidGlueForward` agrees with the full cyclic forward scan. -/
theorem braidGlueForward_spec {strands : Nat} (word : Word strands)
    (p : Fin (2 * word.length)) :
    scanForwardAux word (by have := p.isLt; omega0) (portCrossing p).val
      (portExitStrand word p) 1 word.length = some (braidGlueForward word p) := by
  unfold braidGlueForward
  dsimp only
  split
  · rename_i q hScan; exact hScan
  · rename_i hScan
    have hPos : 0 < word.length := by have := p.isLt; omega0
    have hHit : (entryPortAt word ⟨((portCrossing p).val + (1 + (word.length - 1))) % word.length,
        Nat.mod_lt _ hPos⟩ (portExitStrand word p)).isSome = true := by
      have hIdx : (⟨((portCrossing p).val + (1 + (word.length - 1))) % word.length,
          Nat.mod_lt _ hPos⟩ : Fin word.length) = portCrossing p := by
        apply Fin.ext
        change ((portCrossing p).val + (1 + (word.length - 1))) % word.length = (portCrossing p).val
        have hEq : (portCrossing p).val + (1 + (word.length - 1)) = (portCrossing p).val + word.length := by omega0
        rw [hEq]
        exact mod_add_self_direct (portCrossing p).isLt
      rw [hIdx, entryPortAt_isSome_iff_exit, exitPortAt_self]; rfl
    rcases scanForwardAux_some_of_hit word hPos (portCrossing p).val (portExitStrand word p)
      1 word.length (word.length - 1) (by omega0) hHit with ⟨q, hq⟩
    rw [hScan] at hq; cases hq

/-- `braidGlueBackward` agrees with the full cyclic backward scan. -/
theorem braidGlueBackward_spec {strands : Nat} (word : Word strands)
    (q : Fin (2 * word.length)) :
    scanBackwardAux word (by have := q.isLt; omega0) (portCrossing q).val
      (portEnterStrand word q) 1 word.length = some (braidGlueBackward word q) := by
  unfold braidGlueBackward
  dsimp only
  split
  · rename_i p hScan; exact hScan
  · rename_i hScan
    have hPos : 0 < word.length := by have := q.isLt; omega0
    have hHit : (exitPortAt word
        ⟨((portCrossing q).val + word.length - (1 + (word.length - 1)) % word.length) % word.length,
          Nat.mod_lt _ hPos⟩ (portEnterStrand word q)).isSome = true := by
      have hIdx : (⟨((portCrossing q).val + word.length - (1 + (word.length - 1)) % word.length) % word.length,
          Nat.mod_lt _ hPos⟩ : Fin word.length) = portCrossing q := by
        apply Fin.ext
        change ((portCrossing q).val + word.length - (1 + (word.length - 1)) % word.length) % word.length =
          (portCrossing q).val
        have hEq : 1 + (word.length - 1) = word.length := by omega0
        rw [hEq, mod_self_direct word.length, Nat.sub_zero]
        exact mod_add_self_direct (portCrossing q).isLt
      rw [hIdx, ← entryPortAt_isSome_iff_exit, entryPortAt_self]; rfl
    rcases scanBackwardAux_some_of_hit word hPos (portCrossing q).val (portEnterStrand word q)
      1 word.length (word.length - 1) (by omega0) hHit with ⟨p, hp⟩
    rw [hScan] at hp; cases hp

/-- If `entryPortAt` is `none`, then `exitPortAt` is also `none`. -/
theorem exitPortAt_none_of_entryPortAt_none {strands : Nat} (word : Word strands)
    (t : Fin word.length) (s : Fin strands) (h : entryPortAt word t s = none) :
    exitPortAt word t s = none := by
  have hIso := entryPortAt_isSome_iff_exit word t s
  rw [h] at hIso
  cases hEx : exitPortAt word t s with
  | none => rfl
  | some _ => rw [hEx] at hIso; cases hIso

/-- If `exitPortAt` is `none`, then `entryPortAt` is also `none`. -/
theorem entryPortAt_none_of_exitPortAt_none {strands : Nat} (word : Word strands)
    (t : Fin word.length) (s : Fin strands) (h : exitPortAt word t s = none) :
    entryPortAt word t s = none := by
  have hIso := entryPortAt_isSome_iff_exit word t s
  rw [h] at hIso
  cases hEn : entryPortAt word t s with
  | none => rfl
  | some _ => rw [hEn] at hIso; cases hIso

/-- Port-gluing bijection of a braid word's closure. -/
@[expose] def braidGlue {strands : Nat} (word : Word strands) :
    Bijection (2 * word.length) (2 * word.length) where
  forward := braidGlueForward word
  backward := braidGlueBackward word
  backward_forward p := by
    have hPos : 0 < word.length := by have := p.isLt; omega0
    let q := braidGlueForward word p
    have hFwd := braidGlueForward_spec word p
    rcases scanForwardAux_spec word hPos (portCrossing p).val (portExitStrand word p)
      1 word.length q hFwd with ⟨k, hk, hHit, hNone⟩
    have ⟨hqCross, hqEnter⟩ := entryPortAt_some_spec word _ _ q hHit
    have hBackScan : scanBackwardAux word hPos (portCrossing q).val (portEnterStrand word q)
        1 word.length = some p := by
      rw [hqCross, hqEnter]
      apply scanBackwardAux_eq_at word hPos _ (portExitStrand word p) 1 word.length k p hk
      · have hIdx : (⟨(((portCrossing p).val + (1 + k)) % word.length + word.length -
            (1 + k) % word.length) % word.length, Nat.mod_lt _ hPos⟩ : Fin word.length) =
            portCrossing p :=
          Fin.ext (mod_add_sub_cancel word.length (portCrossing p).val (1 + k)
            (portCrossing p).isLt (by omega0))
        rw [hIdx]
        exact exitPortAt_self word p
      · intro j hj
        have hIdx : (⟨(((portCrossing p).val + (1 + k)) % word.length + word.length -
            (1 + j) % word.length) % word.length, Nat.mod_lt _ hPos⟩ : Fin word.length) =
            ⟨((portCrossing p).val + (1 + (k - 1 - j))) % word.length, Nat.mod_lt _ hPos⟩ :=
          Fin.ext (mod_sub_shift word.length (portCrossing p).val k j (portCrossing p).isLt hk hj)
        rw [hIdx]
        exact exitPortAt_none_of_entryPortAt_none word _ _ (hNone (k - 1 - j) (by omega0))
    have hSpec := braidGlueBackward_spec word q
    rw [hBackScan] at hSpec
    exact Option.some.inj hSpec.symm
  forward_backward q := by
    have hPos : 0 < word.length := by have := q.isLt; omega0
    let p := braidGlueBackward word q
    have hBack := braidGlueBackward_spec word q
    rcases scanBackwardAux_spec word hPos (portCrossing q).val (portEnterStrand word q)
      1 word.length p hBack with ⟨k, hk, hHit, hNone⟩
    have ⟨hpCross, hpExit⟩ := exitPortAt_some_spec word _ _ p hHit
    have hFwdScan : scanForwardAux word hPos (portCrossing p).val (portExitStrand word p)
        1 word.length = some q := by
      rw [hpCross, hpExit]
      apply scanForwardAux_eq_at word hPos _ (portEnterStrand word q) 1 word.length k q hk
      · have hIdx : (⟨(((portCrossing q).val + word.length - (1 + k) % word.length) % word.length +
            (1 + k)) % word.length, Nat.mod_lt _ hPos⟩ : Fin word.length) =
            portCrossing q :=
          Fin.ext (mod_sub_add_cancel word.length (portCrossing q).val (1 + k)
            (portCrossing q).isLt (by omega0))
        rw [hIdx]
        exact entryPortAt_self word q
      · intro j hj
        have hIdx : (⟨(((portCrossing q).val + word.length - (1 + k) % word.length) % word.length +
            (1 + j)) % word.length, Nat.mod_lt _ hPos⟩ : Fin word.length) =
            ⟨((portCrossing q).val + word.length - (1 + (k - 1 - j)) % word.length) % word.length,
              Nat.mod_lt _ hPos⟩ :=
          Fin.ext (mod_add_shift word.length (portCrossing q).val k j (portCrossing q).isLt hk hj)
        rw [hIdx]
        exact entryPortAt_none_of_exitPortAt_none word _ _ (hNone (k - 1 - j) (by omega0))
    have hSpec := braidGlueForward_spec word p
    rw [hFwdScan] at hSpec
    exact Option.some.inj hSpec.symm

/-- Locate the first crossing index (if any) where strand `s` enters a crossing in `word`. -/
@[expose] def firstEntryPort {strands : Nat} (word : Word strands) (s : Fin strands) :
    Option (Fin (2 * word.length)) :=
  let rec go : (idx : Nat) → Option (Fin (2 * word.length))
    | 0 => none
    | rem + 1 =>
        let tVal := word.length - (rem + 1)
        if h : tVal < word.length then
          match entryPortAt word ⟨tVal, h⟩ s with
          | some p => some p
          | none => go rem
        else none
  go word.length

/-- Decide whether strand `s` is untouched by every generator in `word`. -/
@[expose] def isUntouchedStrand {strands : Nat} (word : Word strands) (s : Fin strands) : Bool :=
  (firstEntryPort word s).isNone

/-- Count the number of crossing-free strands in a braid closure. -/
@[expose] def untouchedStrandCount (closure : Braid.Closure) : Nat :=
  let rec go : Nat → Nat
    | 0 => 0
    | k + 1 =>
        (if h : k < closure.strands then
          if isUntouchedStrand closure.word ⟨k, h⟩ then 1 else 0
        else 0) + go k
  go closure.strands

/-- Convert any finite braid closure into its canonical oriented planar link diagram. -/
@[expose] def ofBraidClosure (closure : Braid.Closure) : LinkDiagram where
  crossings := closure.word.length
  trivialCircles := untouchedStrandCount closure
  signs := fun c => (closure.word[c.val]'c.isLt).sign
  glue := braidGlue closure.word

/-- Helper: `sumWeights` peels off index `0` at the head. -/
private theorem sumWeights_cons (n : Nat) (f : Fin (n + 1) → CrossingSign) :
    LinkDiagram.sumWeights (n + 1) f =
      (f ⟨0, Nat.zero_lt_succ n⟩).weight + LinkDiagram.sumWeights n (fun i => f i.succ) := by
  induction n with
  | zero =>
      change (0 + (f ⟨0, Nat.zero_lt_succ 0⟩).weight) = (f ⟨0, Nat.zero_lt_succ 0⟩).weight + 0
      omega0
  | succ n ih =>
      change LinkDiagram.sumWeights (n + 1) (fun i => f i.castSucc) + (f (Fin.last (n + 1))).weight =
        (f ⟨0, Nat.zero_lt_succ (n + 1)⟩).weight +
          (LinkDiagram.sumWeights n (fun i => f i.succ.castSucc) + (f (Fin.last n).succ).weight)
      rw [ih (fun i => f i.castSucc)]
      have hZero : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)).castSucc = ⟨0, Nat.zero_lt_succ (n + 1)⟩ :=
        Fin.ext rfl
      have hLast : (Fin.last n).succ = Fin.last (n + 1) := Fin.ext rfl
      rw [hZero, hLast]
      omega0

/-- Converting a braid closure to a planar link diagram preserves the exact integer writhe. -/
theorem ofBraidClosure_writhe (closure : Braid.Closure) :
    (ofBraidClosure closure).writhe = closure.word.writhe := by
  unfold ofBraidClosure LinkDiagram.writhe
  generalize closure.word = word
  induction word with
  | nil => rfl
  | cons g rest ih =>
      change LinkDiagram.sumWeights (rest.length + 1) (fun c => ((g :: rest)[c.val]'c.isLt).sign) =
        g.weight + Word.writhe rest
      rw [sumWeights_cons]
      exact congrArg (fun x => g.weight + x) ih

/-! ## Component-count equivalence between braid closures and planar diagrams -/

private theorem list_drop_eq_cons {α : Type} :
    ∀ (xs : List α) (k : Nat) (hk : k < xs.length),
      xs.drop k = (xs[k]'hk) :: xs.drop (k + 1)
  | [], _, hk => False.elim (Nat.not_lt_zero _ hk)
  | _ :: _, 0, _ => rfl
  | _ :: rest, k + 1, hk =>
      list_drop_eq_cons rest k (Nat.lt_of_succ_lt_succ hk)

private theorem list_drop_length {α : Type} :
    ∀ (xs : List α), xs.drop xs.length = []
  | [] => rfl
  | _ :: rest => list_drop_length rest

/-- Prefix permutation of the first `k` generators of `word`. -/
private def prefixPerm {strands : Nat} (word : Word strands) :
    (k : Nat) → k ≤ word.length → Bijection strands strands
  | 0, _ => identity strands
  | k + 1, hk =>
      Bijection.comp (word[k]'hk).permutation (prefixPerm word k (Nat.le_of_succ_le hk))

private theorem prefixPerm_proof_irrel {strands : Nat} (word : Word strands)
    (k : Nat) (h1 h2 : k ≤ word.length) (s : Fin strands) :
    (prefixPerm word k h1).forward s = (prefixPerm word k h2).forward s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
      change (word[k]'h1).permutation.forward ((prefixPerm word k (Nat.le_of_succ_le h1)).forward s) =
        (word[k]'h2).permutation.forward ((prefixPerm word k (Nat.le_of_succ_le h2)).forward s)
      rw [ih (Nat.le_of_succ_le h1) (Nat.le_of_succ_le h2) s]

private theorem drop_permutation_comp_prefixPerm {strands : Nat} (word : Word strands) :
    ∀ (k : Nat) (hk : k ≤ word.length) (s : Fin strands),
      (Word.permutation (word.drop k)).forward ((prefixPerm word k hk).forward s) =
        word.permutation.forward s
  | 0, _, _ => rfl
  | k + 1, hk, s => by
      have hk' : k ≤ word.length := Nat.le_of_succ_le hk
      have hDrop := list_drop_eq_cons word k hk
      have hPrev := drop_permutation_comp_prefixPerm word k hk' s
      rw [hDrop] at hPrev
      exact hPrev

private theorem prefixPerm_full {strands : Nat} (word : Word strands) (s : Fin strands) :
    (prefixPerm word word.length (Nat.le_refl _)).forward s = word.permutation.forward s := by
  have h := drop_permutation_comp_prefixPerm word word.length (Nat.le_refl _) s
  rw [list_drop_length] at h
  exact h

private theorem perm_fix_of_entryPortAt_none {strands : Nat} (word : Word strands)
    (t : Fin word.length) (s : Fin strands) (hNone : entryPortAt word t s = none) :
    (word[t.val]'t.isLt).permutation.forward s = s := by
  unfold entryPortAt at hNone
  have hNeOver : portEnterStrand word (overPort t) ≠ s := by
    intro hEq
    rw [ite_eq_left hEq] at hNone
    cases hNone
  rw [ite_eq_right hNeOver] at hNone
  have hNeUnder : portEnterStrand word (underPort t) ≠ s := by
    intro hEq
    rw [ite_eq_left hEq] at hNone
    cases hNone
  rw [portEnterStrand_over] at hNeOver
  rw [portEnterStrand_under] at hNeUnder
  let g := word[t.val]'t.isLt
  have hNeL : s ≠ g.left := by
    cases hs : g.sign with
    | positive => rw [hs] at hNeOver; exact hNeOver.symm
    | negative => rw [hs] at hNeUnder; exact hNeUnder.symm
  have hNeR : s ≠ g.right := by
    cases hs : g.sign with
    | positive => rw [hs] at hNeUnder; exact hNeUnder.symm
    | negative => rw [hs] at hNeOver; exact hNeOver.symm
  change Transposition.swapIndices g.left g.right s = s
  unfold Transposition.swapIndices
  rw [ite_eq_right hNeL, ite_eq_right hNeR]

private theorem prefixPerm_eq_of_none_range {strands : Nat} (word : Word strands)
    (a : Nat) (ha : a ≤ word.length) (sTop s : Fin strands)
    (hStart : (prefixPerm word a ha).forward sTop = s) :
    ∀ (b : Nat) (hb : b ≤ word.length), a ≤ b →
      (∀ (r : Nat) (hr : r < word.length), a ≤ r → r < b →
        entryPortAt word ⟨r, hr⟩ s = none) →
      (prefixPerm word b hb).forward sTop = s
  | 0, hb, hab, _ => by
      have ha0 : a = 0 := by omega0
      subst ha0
      exact (prefixPerm_proof_irrel word 0 hb ha sTop).trans hStart
  | b + 1, hb, hab, hNone => by
      by_cases hEq : a = b + 1
      · subst hEq
        exact (prefixPerm_proof_irrel word (b + 1) hb ha sTop).trans hStart
      · have hab' : a ≤ b := by omega0
        have hb' : b ≤ word.length := Nat.le_of_succ_le hb
        have hPrev := prefixPerm_eq_of_none_range word a ha sTop s hStart b hb' hab'
          (fun r hr har hrb => hNone r hr har (Nat.lt_succ_of_lt hrb))
        change (word[b]'hb).permutation.forward ((prefixPerm word b hb').forward sTop) = s
        rw [hPrev]
        exact perm_fix_of_entryPortAt_none word ⟨b, hb⟩ s (hNone b hb hab' (Nat.lt_succ_self b))

private theorem firstEntryPort_go_none {strands : Nat} (word : Word strands) (s : Fin strands) :
    ∀ (rem : Nat), rem ≤ word.length →
      firstEntryPort.go word s rem = none →
      ∀ (r : Nat) (hr : r < word.length), word.length - rem ≤ r →
        entryPortAt word ⟨r, hr⟩ s = none
  | 0, _, _, r, hr, hGe => False.elim (by omega0)
  | rem + 1, hRem, hGo, r, hr, hGe => by
      have hLt : word.length - (rem + 1) < word.length := by omega0
      change (if h : word.length - (rem + 1) < word.length then
        match entryPortAt word ⟨word.length - (rem + 1), h⟩ s with
        | some p => some p
        | none => firstEntryPort.go word s rem
        else none) = none at hGo
      rw [dite_eq_left hLt] at hGo
      cases hAt : entryPortAt word ⟨word.length - (rem + 1), hLt⟩ s with
      | some p => rw [hAt] at hGo; cases hGo
      | none =>
          rw [hAt] at hGo
          by_cases hEq : r = word.length - (rem + 1)
          · have hFin : (⟨r, hr⟩ : Fin word.length) = ⟨word.length - (rem + 1), hLt⟩ := Fin.ext hEq
            rw [hFin]; exact hAt
          · exact firstEntryPort_go_none word s rem (Nat.le_of_succ_le hRem) hGo r hr (by omega0)

/-- If `firstEntryPort word s = none`, then no crossing touches strand `s`. -/
theorem firstEntryPort_none_spec {strands : Nat} (word : Word strands) (s : Fin strands)
    (hNone : firstEntryPort word s = none) (t : Fin word.length) :
    entryPortAt word t s = none :=
  firstEntryPort_go_none word s word.length (Nat.le_refl _) hNone t.val t.isLt (by omega0)

private theorem firstEntryPort_go_some {strands : Nat} (word : Word strands) (s : Fin strands) :
    ∀ (rem : Nat), rem ≤ word.length →
      ∀ (p : Fin (2 * word.length)), firstEntryPort.go word s rem = some p →
        word.length - rem ≤ (portCrossing p).val ∧
        entryPortAt word (portCrossing p) s = some p ∧
        (∀ (r : Nat) (hr : r < word.length),
          word.length - rem ≤ r → r < (portCrossing p).val →
          entryPortAt word ⟨r, hr⟩ s = none)
  | 0, _, _, hGo => by cases hGo
  | rem + 1, hRem, p, hGo => by
      have hLt : word.length - (rem + 1) < word.length := by omega0
      change (if h : word.length - (rem + 1) < word.length then
        match entryPortAt word ⟨word.length - (rem + 1), h⟩ s with
        | some q => some q
        | none => firstEntryPort.go word s rem
        else none) = some p at hGo
      rw [dite_eq_left hLt] at hGo
      cases hAt : entryPortAt word ⟨word.length - (rem + 1), hLt⟩ s with
      | some q =>
          rw [hAt] at hGo
          have hqp : q = p := Option.some.inj hGo
          subst hqp
          have ⟨hCross, _⟩ := entryPortAt_some_spec word _ _ q hAt
          refine ⟨by rw [hCross]; exact Nat.le_refl _, ?_, fun r hr hGe hR => ?_⟩
          · rw [hCross]; exact hAt
          · rw [hCross] at hR; change r < word.length - (rem + 1) at hR; exact False.elim (by omega0)
      | none =>
          rw [hAt] at hGo
          have ⟨hLo, hHit, hNone⟩ := firstEntryPort_go_some word s rem (Nat.le_of_succ_le hRem) p hGo
          refine ⟨by omega0, hHit, fun r hr hGe hR => ?_⟩
          by_cases hEq : r = word.length - (rem + 1)
          · have hFin : (⟨r, hr⟩ : Fin word.length) = ⟨word.length - (rem + 1), hLt⟩ := Fin.ext hEq
            rw [hFin]; exact hAt
          · exact hNone r hr (by omega0) hR

/-- Specification of `firstEntryPort word s = some p`. -/
theorem firstEntryPort_some_spec {strands : Nat} (word : Word strands) (s : Fin strands)
    (p : Fin (2 * word.length)) (hSome : firstEntryPort word s = some p) :
    entryPortAt word (portCrossing p) s = some p ∧
    portEnterStrand word p = s ∧
    (∀ (r : Nat) (hr : r < word.length), r < (portCrossing p).val →
      entryPortAt word ⟨r, hr⟩ s = none) := by
  have ⟨_, hHit, hNone⟩ := firstEntryPort_go_some word s word.length (Nat.le_refl _) p hSome
  have ⟨_, hEnt⟩ := entryPortAt_some_spec word _ _ p hHit
  exact ⟨hHit, hEnt, fun r hr hR => hNone r hr (by omega0) hR⟩

private theorem firstEntryPort_go_eq_some {strands : Nat} (word : Word strands) (s : Fin strands)
    (t : Fin word.length) (p : Fin (2 * word.length))
    (hHit : entryPortAt word t s = some p)
    (hBefore : ∀ (r : Nat) (hr : r < word.length), r < t.val → entryPortAt word ⟨r, hr⟩ s = none) :
    ∀ (rem : Nat), rem ≤ word.length → word.length - rem ≤ t.val →
      firstEntryPort.go word s rem = some p
  | 0, _, hGe => False.elim (by have := t.isLt; omega0)
  | rem + 1, hRem, hGe => by
      have hLt : word.length - (rem + 1) < word.length := by omega0
      change (if h : word.length - (rem + 1) < word.length then
        match entryPortAt word ⟨word.length - (rem + 1), h⟩ s with
        | some q => some q
        | none => firstEntryPort.go word s rem
        else none) = some p
      rw [dite_eq_left hLt]
      by_cases hEq : word.length - (rem + 1) = t.val
      · have hFin : (⟨word.length - (rem + 1), hLt⟩ : Fin word.length) = t := Fin.ext hEq
        rw [hFin, hHit]
      · have hAt := hBefore (word.length - (rem + 1)) hLt (by omega0)
        rw [hAt]
        exact firstEntryPort_go_eq_some word s t p hHit hBefore rem (Nat.le_of_succ_le hRem) (by omega0)

private theorem firstEntryPort_eq_some {strands : Nat} (word : Word strands) (s : Fin strands)
    (t : Fin word.length) (p : Fin (2 * word.length))
    (hHit : entryPortAt word t s = some p)
    (hBefore : ∀ (r : Nat) (hr : r < word.length), r < t.val → entryPortAt word ⟨r, hr⟩ s = none) :
    firstEntryPort word s = some p :=
  firstEntryPort_go_eq_some word s t p hHit hBefore word.length (Nat.le_refl _) (by omega0)

/-- Top-of-braid strand index corresponding to port `p`. -/
private def topOfPort {strands : Nat} (word : Word strands)
    (p : Fin (2 * word.length)) : Fin strands :=
  (prefixPerm word (portCrossing p).val (Nat.le_of_lt (portCrossing p).isLt)).backward
    (portEnterStrand word p)

private theorem topOfPort_firstEntryPort {strands : Nat} (word : Word strands)
    (s : Fin strands) (p : Fin (2 * word.length)) (hSome : firstEntryPort word s = some p) :
    topOfPort word p = s := by
  have ⟨_, hEnt, hBefore⟩ := firstEntryPort_some_spec word s p hSome
  have hFix : (prefixPerm word (portCrossing p).val (Nat.le_of_lt (portCrossing p).isLt)).forward s = s :=
    prefixPerm_eq_of_none_range word 0 (Nat.zero_le _) s s rfl
      (portCrossing p).val (Nat.le_of_lt (portCrossing p).isLt) (Nat.zero_le _)
      (fun r hr _ hR => hBefore r hr hR)
  unfold topOfPort
  rw [hEnt]
  conv => lhs; rw [← hFix]
  exact (prefixPerm word (portCrossing p).val (Nat.le_of_lt (portCrossing p).isLt)).backward_forward s

private theorem braidGlueForward_step {strands : Nat} (word : Word strands)
    (p : Fin (2 * word.length)) :
    let q := braidGlueForward word p
    ((portCrossing p).val < (portCrossing q).val ∧ topOfPort word q = topOfPort word p) ∨
    (topOfPort word q = word.permutation.forward (topOfPort word p) ∧
     firstEntryPort word (word.permutation.forward (topOfPort word p)) = some q) := by
  dsimp only
  have hPos : 0 < word.length := by have := p.isLt; omega0
  let q := braidGlueForward word p
  let t := portCrossing p
  let sOut := portExitStrand word p
  let sTop := topOfPort word p
  have hFwd := braidGlueForward_spec word p
  rcases scanForwardAux_spec word hPos t.val sOut 1 word.length q hFwd with ⟨k, hk, hHit, hNone⟩
  have ⟨hqCross, hqEnt⟩ := entryPortAt_some_spec word _ _ q hHit
  have hStepT1 : (prefixPerm word (t.val + 1) t.isLt).forward sTop = sOut := by
    change (word[t.val]'t.isLt).permutation.forward
        ((prefixPerm word t.val (Nat.le_of_lt t.isLt)).forward sTop) = sOut
    have hAtT : (prefixPerm word t.val (Nat.le_of_lt t.isLt)).forward sTop = portEnterStrand word p :=
      (prefixPerm word t.val (Nat.le_of_lt t.isLt)).forward_backward (portEnterStrand word p)
    rw [hAtT]
    exact (portExitStrand_eq_forward word p).symm
  by_cases hNoWrap : t.val + (1 + k) < word.length
  · refine Or.inl ⟨?_, ?_⟩
    · have hVal : (portCrossing q).val = t.val + (1 + k) := by
        rw [hqCross]
        exact Remainder.mod_eq_of_lt hNoWrap
      dsimp only [q, t] at hVal
      omega0
    · have hVal : (portCrossing q).val = t.val + (1 + k) := by
        rw [hqCross]
        exact Remainder.mod_eq_of_lt hNoWrap
      have hRange : ∀ (r : Nat) (hr : r < word.length),
          t.val + 1 ≤ r → r < (portCrossing q).val → entryPortAt word ⟨r, hr⟩ sOut = none := by
        intro r hr hGe hLt
        let j := r - (t.val + 1)
        have hj : j < k := by omega0
        have hEqMod : (t.val + (1 + j)) % word.length = r := by
          have hSum : t.val + (1 + j) = r := by omega0
          rw [hSum]
          exact Remainder.mod_eq_of_lt hr
        have hFin : (⟨r, hr⟩ : Fin word.length) = ⟨(t.val + (1 + j)) % word.length, Nat.mod_lt _ hPos⟩ :=
          Fin.ext hEqMod.symm
        rw [hFin]
        exact hNone j hj
      have hReached :
          (prefixPerm word (portCrossing q).val (Nat.le_of_lt (portCrossing q).isLt)).forward sTop = sOut :=
        prefixPerm_eq_of_none_range word (t.val + 1) t.isLt sTop sOut hStepT1
          (portCrossing q).val (Nat.le_of_lt (portCrossing q).isLt) (by omega0) hRange
      change (prefixPerm word (portCrossing q).val (Nat.le_of_lt (portCrossing q).isLt)).backward
          (portEnterStrand word q) = sTop
      rw [hqEnt, ← hReached]
      exact (prefixPerm word (portCrossing q).val (Nat.le_of_lt (portCrossing q).isLt)).backward_forward sTop
  · refine Or.inr ?_
    have hVal : (portCrossing q).val = t.val + (1 + k) - word.length := by
      rw [hqCross]
      exact mod_sub_self_direct (by omega0) (by have := t.isLt; omega0)
    have hTailNone : ∀ (r : Nat) (hr : r < word.length),
        t.val + 1 ≤ r → r < word.length → entryPortAt word ⟨r, hr⟩ sOut = none := by
      intro r hr hGe _
      let j := r - (t.val + 1)
      have hj : j < k := by omega0
      have hEqMod : (t.val + (1 + j)) % word.length = r := by
        have hSum : t.val + (1 + j) = r := by omega0
        rw [hSum]
        exact Remainder.mod_eq_of_lt hr
      have hFin : (⟨r, hr⟩ : Fin word.length) = ⟨(t.val + (1 + j)) % word.length, Nat.mod_lt _ hPos⟩ :=
        Fin.ext hEqMod.symm
      rw [hFin]
      exact hNone j hj
    have hPermFull : word.permutation.forward sTop = sOut := by
      rw [← prefixPerm_full word sTop]
      exact prefixPerm_eq_of_none_range word (t.val + 1) t.isLt sTop sOut hStepT1
        word.length (Nat.le_refl _) t.isLt hTailNone
    have hHeadNone : ∀ (r : Nat) (hr : r < word.length),
        r < (portCrossing q).val → entryPortAt word ⟨r, hr⟩ sOut = none := by
      intro r hr hR
      let j := word.length - (t.val + 1) + r
      have hj : j < k := by have := t.isLt; omega0
      have hEqMod : (t.val + (1 + j)) % word.length = r := by
        have hSum : t.val + (1 + j) = r + word.length := by have := t.isLt; omega0
        rw [hSum]
        exact mod_add_self_direct hr
      have hFin : (⟨r, hr⟩ : Fin word.length) = ⟨(t.val + (1 + j)) % word.length, Nat.mod_lt _ hPos⟩ :=
        Fin.ext hEqMod.symm
      rw [hFin]
      exact hNone j hj
    have hHitAtQ : entryPortAt word (portCrossing q) sOut = some q := by
      rw [hqCross]; exact hHit
    have hFirst : firstEntryPort word (word.permutation.forward sTop) = some q := by
      rw [hPermFull]
      exact firstEntryPort_eq_some word sOut (portCrossing q) q hHitAtQ hHeadNone
    exact ⟨topOfPort_firstEntryPort word (word.permutation.forward sTop) q hFirst, hFirst⟩

private theorem braidGlue_iter_topOfPort {strands : Nat} (word : Word strands) :
    ∀ (m : Nat) (p : Fin (2 * word.length)),
      ∃ r : Nat, iterateForward word.permutation r (topOfPort word p) =
        topOfPort word (iterateForward (braidGlue word) m p)
  | 0, _ => ⟨0, rfl⟩
  | m + 1, p => by
      rcases braidGlue_iter_topOfPort word m p with ⟨r, hr⟩
      let cur := iterateForward (braidGlue word) m p
      rw [iterateForward_succ]
      rcases braidGlueForward_step word cur with ⟨_, hSame⟩ | ⟨hNext, _⟩
      · exact ⟨r, hr.trans hSame.symm⟩
      · refine ⟨r + 1, ?_⟩
        rw [iterateForward_succ, hr]
        exact hNext.symm

private theorem reach_firstEntryPort_next_aux {strands : Nat} (word : Word strands) :
    ∀ (fuel : Nat) (p : Fin (2 * word.length)),
      word.length - (portCrossing p).val ≤ fuel →
      ∃ (steps : Nat) (q : Fin (2 * word.length)),
        iterateForward (braidGlue word) steps p = q ∧
        firstEntryPort word (word.permutation.forward (topOfPort word p)) = some q
  | 0, p, hFuel => False.elim (by have := (portCrossing p).isLt; omega0)
  | fuel + 1, p, hFuel => by
      rcases braidGlueForward_step word p with ⟨hGt, hSame⟩ | ⟨_, hFirst⟩
      · let q₁ := braidGlueForward word p
        have hFuel1 : word.length - (portCrossing q₁).val ≤ fuel := by dsimp only [q₁]; omega0
        rcases reach_firstEntryPort_next_aux word fuel q₁ hFuel1 with ⟨steps, q, hReach, hFirst⟩
        rw [hSame] at hFirst
        refine ⟨1 + steps, q, ?_, hFirst⟩
        rw [iterateForward_add]
        exact hReach
      · exact ⟨1, braidGlueForward word p, rfl, hFirst⟩

private theorem reach_firstEntryPort_next {strands : Nat} (word : Word strands)
    (p : Fin (2 * word.length)) :
    ∃ (steps : Nat) (q : Fin (2 * word.length)),
      iterateForward (braidGlue word) steps p = q ∧
      firstEntryPort word (word.permutation.forward (topOfPort word p)) = some q :=
  reach_firstEntryPort_next_aux word (word.length - (portCrossing p).val) p (Nat.le_refl _)

private theorem untouched_perm_fix {strands : Nat} (word : Word strands) (s : Fin strands)
    (hNone : firstEntryPort word s = none) :
    word.permutation.forward s = s := by
  rw [← prefixPerm_full word s]
  exact prefixPerm_eq_of_none_range word 0 (Nat.zero_le _) s s rfl
    word.length (Nat.le_refl _) (Nat.zero_le _)
    (fun r hr _ _ => firstEntryPort_none_spec word s hNone ⟨r, hr⟩)

private theorem untouchedCount_mono (closure : Braid.Closure) :
    ∀ (a b : Nat), a ≤ b →
      untouchedStrandCount.go closure a ≤ untouchedStrandCount.go closure b
  | a, 0, hab => by
      have ha0 : a = 0 := by omega0
      subst ha0; exact Nat.le_refl _
  | a, b + 1, hab => by
      by_cases hEq : a = b + 1
      · subst hEq; exact Nat.le_refl _
      · have hPrev := untouchedCount_mono closure a b (by omega0)
        change untouchedStrandCount.go closure a ≤ _ + untouchedStrandCount.go closure b
        omega0

/-- Untouched-strand prefix count is strictly less than the total count at every untouched strand. -/
theorem untouchedCount_lt_of_untouched (closure : Braid.Closure)
    (s : Fin closure.strands) (hU : isUntouchedStrand closure.word s = true) :
    untouchedStrandCount.go closure s.val < untouchedStrandCount closure := by
  have hStep : untouchedStrandCount.go closure (s.val + 1) =
      1 + untouchedStrandCount.go closure s.val := by
    change (if h : s.val < closure.strands then
        if isUntouchedStrand closure.word ⟨s.val, h⟩ then 1 else 0 else 0) +
        untouchedStrandCount.go closure s.val = 1 + untouchedStrandCount.go closure s.val
    rw [dite_eq_left s.isLt, hU, ite_eq_left rfl]
  have hMono := untouchedCount_mono closure (s.val + 1) closure.strands s.isLt
  change untouchedStrandCount.go closure s.val < untouchedStrandCount.go closure closure.strands
  omega0

/-- Untouched-strand prefix count is strictly monotone on untouched strands. -/
theorem untouchedCount_strict_mono (closure : Braid.Closure)
    {s₁ s₂ : Fin closure.strands} (hLt : s₁.val < s₂.val)
    (hU₁ : isUntouchedStrand closure.word s₁ = true) :
    untouchedStrandCount.go closure s₁.val < untouchedStrandCount.go closure s₂.val := by
  have hStep : untouchedStrandCount.go closure (s₁.val + 1) =
      1 + untouchedStrandCount.go closure s₁.val := by
    change (if h : s₁.val < closure.strands then
        if isUntouchedStrand closure.word ⟨s₁.val, h⟩ then 1 else 0 else 0) +
        untouchedStrandCount.go closure s₁.val = 1 + untouchedStrandCount.go closure s₁.val
    rw [dite_eq_left s₁.isLt, hU₁, ite_eq_left rfl]
  have hMono := untouchedCount_mono closure (s₁.val + 1) s₂.val hLt
  omega0

/-- Every rank below `untouchedStrandCount.go closure k` is attained by an untouched strand. -/
theorem untouchedCount_surj (closure : Braid.Closure) :
    ∀ (k : Nat), k ≤ closure.strands →
      ∀ (j : Nat), j < untouchedStrandCount.go closure k →
        ∃ (s : Fin closure.strands),
          isUntouchedStrand closure.word s = true ∧ untouchedStrandCount.go closure s.val = j
  | 0, _, _, hj => False.elim (Nat.not_lt_zero _ hj)
  | k + 1, hk, j, hj => by
      change j < (if h : k < closure.strands then
        if isUntouchedStrand closure.word ⟨k, h⟩ then 1 else 0 else 0) +
        untouchedStrandCount.go closure k at hj
      have hkLt : k < closure.strands := hk
      rw [dite_eq_left hkLt] at hj
      cases hU : isUntouchedStrand closure.word ⟨k, hkLt⟩ with
      | false =>
          rw [hU, ite_eq_right (by decide : false ≠ true)] at hj
          exact untouchedCount_surj closure k (Nat.le_of_succ_le hk) j (by omega0)
      | true =>
          rw [hU, ite_eq_left rfl] at hj
          by_cases hEq : j = untouchedStrandCount.go closure k
          · exact ⟨⟨k, hk⟩, hU, hEq.symm⟩
          · exact untouchedCount_surj closure k (Nat.le_of_succ_le hk) j (by omega0)

/-- Converting a braid closure to its canonical planar link diagram preserves the exact
component count: `(ofBraidClosure closure).componentCount = Closure.Orbits.componentCount closure`. -/
theorem ofBraidClosure_componentCount (closure : Braid.Closure) :
    (ofBraidClosure closure).componentCount = Closure.Orbits.componentCount closure := by
  let u := untouchedStrandCount closure
  let k := orbitCount (braidGlue closure.word)
  let LG := canonicalOrbitLabeling (braidGlue closure.word)
  let labelFn (s : Fin closure.strands) : Fin (u + k) :=
    match hFirst : firstEntryPort closure.word s with
    | none =>
        have hU : isUntouchedStrand closure.word s = true := by
          unfold isUntouchedStrand; rw [hFirst]; rfl
        ⟨untouchedStrandCount.go closure s.val,
          Nat.lt_of_lt_of_le (untouchedCount_lt_of_untouched closure s hU) (Nat.le_add_right u k)⟩
    | some p =>
        ⟨u + (LG.label p).val, by have := (LG.label p).isLt; omega0⟩
  have hLabelNone : ∀ (s : Fin closure.strands), firstEntryPort closure.word s = none →
      (labelFn s).val = untouchedStrandCount.go closure s.val := fun s hN => by
    dsimp only [labelFn]
    split
    · rfl
    · rename_i p hEq; rw [hN] at hEq; cases hEq
  have hLabelSome : ∀ (s : Fin closure.strands) (p : Fin (2 * closure.word.length)),
      firstEntryPort closure.word s = some p →
      (labelFn s).val = u + (LG.label p).val := fun s p hS => by
    dsimp only [labelFn]
    split
    · rename_i hEq; rw [hS] at hEq; cases hEq
    · rename_i p' hEq
      rw [hS] at hEq
      have hp : p' = p := Option.some.inj hEq.symm
      subst hp; rfl
  let L : OrbitLabeling closure.permutation (u + k) :=
    { label := labelFn
      preserved := fun s => by
        cases hF : firstEntryPort closure.word s with
        | none =>
            have hFix := untouched_perm_fix closure.word s hF
            change labelFn (closure.word.permutation.forward s) = labelFn s
            rw [hFix]
        | some p =>
            rcases reach_firstEntryPort_next closure.word p with ⟨steps, q, hReach, hNext⟩
            have hTop := topOfPort_firstEntryPort closure.word s p hF
            rw [hTop] at hNext
            apply Fin.ext
            rw [hLabelSome (closure.permutation.forward s) q hNext, hLabelSome s p hF]
            have hLab : LG.label q = LG.label p := by
              rw [← hReach]
              exact orbitLabeling_iterate LG steps p
            exact congrArg (fun x => u + x) (congrArg Fin.val hLab)
      represented := fun c => by
        by_cases hc : c.val < u
        · rcases untouchedCount_surj closure closure.strands (Nat.le_refl _) c.val hc with ⟨s, hU, hVal⟩
          have hNone : firstEntryPort closure.word s = none := by
            unfold isUntouchedStrand at hU
            cases hF : firstEntryPort closure.word s with
            | none => rfl
            | some _ => rw [hF] at hU; cases hU
          exact ⟨s, Fin.ext ((hLabelNone s hNone).trans hVal)⟩
        · let cG : Fin k := ⟨c.val - u, by have := c.isLt; omega0⟩
          rcases LG.represented cG with ⟨p, hp⟩
          rcases reach_firstEntryPort_next closure.word p with ⟨steps, q, hReach, hNext⟩
          let s' := closure.word.permutation.forward (topOfPort closure.word p)
          refine ⟨s', Fin.ext ?_⟩
          rw [hLabelSome s' q hNext]
          have hLab : LG.label q = cG := by
            rw [← hReach, orbitLabeling_iterate LG steps p, hp]
          rw [hLab]
          change u + (c.val - u) = c.val
          omega0
      separated := fun s₁ s₂ hEq => by
        have hValEq : (labelFn s₁).val = (labelFn s₂).val := congrArg Fin.val hEq
        cases hF₁ : firstEntryPort closure.word s₁ with
        | none =>
            have hU₁ : isUntouchedStrand closure.word s₁ = true := by
              unfold isUntouchedStrand; rw [hF₁]; rfl
            have hLt₁ := untouchedCount_lt_of_untouched closure s₁ hU₁
            rw [hLabelNone s₁ hF₁] at hValEq
            cases hF₂ : firstEntryPort closure.word s₂ with
            | none =>
                have hU₂ : isUntouchedStrand closure.word s₂ = true := by
                  unfold isUntouchedStrand; rw [hF₂]; rfl
                rw [hLabelNone s₂ hF₂] at hValEq
                by_cases h12 : s₁.val < s₂.val
                · have hS := untouchedCount_strict_mono closure h12 hU₁
                  exact False.elim (by omega0)
                · by_cases h21 : s₂.val < s₁.val
                  · have hS := untouchedCount_strict_mono closure h21 hU₂
                    exact False.elim (by omega0)
                  · exact ⟨0, Fin.ext (by change s₁.val = s₂.val; omega0)⟩
            | some p₂ =>
                rw [hLabelSome s₂ p₂ hF₂] at hValEq
                exact False.elim (by omega0)
        | some p₁ =>
            rw [hLabelSome s₁ p₁ hF₁] at hValEq
            cases hF₂ : firstEntryPort closure.word s₂ with
            | none =>
                have hU₂ : isUntouchedStrand closure.word s₂ = true := by
                  unfold isUntouchedStrand; rw [hF₂]; rfl
                have hLt₂ := untouchedCount_lt_of_untouched closure s₂ hU₂
                rw [hLabelNone s₂ hF₂] at hValEq
                exact False.elim (by omega0)
            | some p₂ =>
                rw [hLabelSome s₂ p₂ hF₂] at hValEq
                have hLabEq : LG.label p₁ = LG.label p₂ := Fin.ext (by omega0)
                rcases LG.separated p₁ p₂ hLabEq with ⟨m, hm⟩
                rcases braidGlue_iter_topOfPort closure.word m p₁ with ⟨r, hr⟩
                rw [hm, topOfPort_firstEntryPort closure.word s₁ p₁ hF₁,
                    topOfPort_firstEntryPort closure.word s₂ p₂ hF₂] at hr
                exact ⟨r, hr⟩ }
  exact orbitCount_eq_of_labeling L

end

end Purelib.Topology.Knot.Diagram.Basic
