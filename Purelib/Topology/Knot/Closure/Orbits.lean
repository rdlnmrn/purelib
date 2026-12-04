module

public import Purelib.Data.Fin.Bijection.Decomposition
import Purelib.Data.Fin.Bijection.Cycle
public import Purelib.Topology.Knot.Closure.Labeling
import Purelib.Data.Fin.Bijection.Basic
import Purelib.Data.Fin.Bijection.Iteration
import Purelib.Data.Fin.Cardinality
import Purelib.Data.List.Append
import Purelib.Data.List.Membership
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Nodup
import Purelib.Data.List.Permutation
import Purelib.Tactic.QuotientFreeOmega

/-!
# Executable orbit decomposition and component counts for arbitrary braid closures

Every finite bijection decomposes into disjoint first-return orbits via
`Bijection.Decomposition.ofPermutation`. This module turns that decomposition
into a canonical `ComponentLabeling` for any `Braid.Closure`, proves uniqueness
of the component count across all valid labelings, characterizes `IsKnot` as
`componentCount = 1` for nonempty closures, and proves invariance under
bijection equality, inversion, and conjugation.
-/

namespace Purelib.Topology.Knot.Closure.Orbits

open Purelib.Data.Fin
open Purelib.Data.Fin.Bijection
open Purelib.Data.Fin.Bijection.Basic
open Purelib.Data.List
open Purelib.Topology.Knot.Braid
open Purelib.Topology.Knot.Closure.Labeling

public section

/-- Decide whether a bounded index belongs to a stored finite list of indices. -/
private abbrev memFin {count : Nat} (entry : Fin count) (entries : List (Fin count)) : Decidable (entry ∈ entries) :=
  @Membership.decideEq (Fin count) (instDecidableEqFin count) entry entries

/-- Locate the bounded component index containing a supplied entry, together with its membership proof. -/
private def locateComponentCert {count : Nat} {bijection : Bijection count count} (entry : Fin count) :
    (components : List (Component bijection)) → entry ∈ components.flatMap Component.nodes →
      { idx : Fin components.length // entry ∈ (components[idx.val]'idx.isLt).nodes }
  | [], member => False.elim (by cases member)
  | head :: tail, member =>
      match memFin entry head.nodes with
      | isTrue visited =>
          ⟨⟨0, Nat.zero_lt_succ tail.length⟩, visited⟩
      | isFalse absent =>
          let restMember : entry ∈ tail.flatMap Component.nodes := by
            change entry ∈ head.nodes ++ tail.flatMap Component.nodes at member
            rcases Membership.mem_append.mp member with inHead | inTail
            · exact False.elim (absent inHead)
            · exact inTail
          let sub := locateComponentCert entry tail restMember
          ⟨⟨sub.1.val + 1, Nat.succ_lt_succ sub.1.isLt⟩, sub.2⟩

/-- Locate the bounded component index containing a supplied entry in a list of components. -/
private def locateComponent {count : Nat} {bijection : Bijection count count} (entry : Fin count)
    (components : List (Component bijection)) (member : entry ∈ components.flatMap Component.nodes) :
    Fin components.length :=
  (locateComponentCert entry components member).1

/-- The located component genuinely contains the searched original index. -/
private theorem mem_locatedComponent {count : Nat} {bijection : Bijection count count} (entry : Fin count)
    (components : List (Component bijection)) (member : entry ∈ components.flatMap Component.nodes) :
    entry ∈ (components[(locateComponent entry components member).val]'
      (locateComponent entry components member).isLt).nodes :=
  (locateComponentCert entry components member).2

/-- Extract disjointness and tail `Nodup` from `Nodup (left ++ right)`. -/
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

/-- Membership in a `flatMap` from an explicit element witness. -/
private theorem mem_flatMap_of_mem {α β : Type} {f : α → List β} {a : α} {b : β} :
    ∀ {xs : List α}, a ∈ xs → b ∈ f a → b ∈ xs.flatMap f
  | [], ha, _ => by cases ha
  | x :: xs, ha, hb => by
      change b ∈ f x ++ xs.flatMap f
      cases ha with
      | head => exact Membership.mem_append.mpr (.inl hb)
      | tail _ hxs => exact Membership.mem_append.mpr (.inr (mem_flatMap_of_mem hxs hb))

/-- Distinct components in a duplicate-free flattened list share no original index. -/
private theorem component_index_unique {count : Nat} {bijection : Bijection count count} (entry : Fin count) :
    ∀ (components : List (Component bijection)),
      (components.flatMap Component.nodes).Nodup →
      ∀ (first second : Fin components.length),
        entry ∈ (components[first.val]'first.isLt).nodes →
        entry ∈ (components[second.val]'second.isLt).nodes →
        first = second
  | [], _, first, _, _, _ => Fin.elim0 first
  | head :: tail, unique, first, second, memFirst, memSecond => by
      have ⟨tailUnique, disjoint⟩ := nodup_append_destruct (left := head.nodes)
        (right := tail.flatMap Component.nodes) unique
      cases first using Fin.cases with
      | zero =>
          cases second using Fin.cases with
          | zero => rfl
          | succ j =>
              have inTail : entry ∈ tail.flatMap Component.nodes :=
                mem_flatMap_of_mem (List.getElem_mem j.isLt) memSecond
              exact False.elim (disjoint entry memFirst inTail)
      | succ i =>
          cases second using Fin.cases with
          | zero =>
              have inTail : entry ∈ tail.flatMap Component.nodes :=
                mem_flatMap_of_mem (List.getElem_mem i.isLt) memFirst
              exact False.elim (disjoint entry memSecond inTail)
          | succ j =>
              exact congrArg Fin.succ (component_index_unique entry tail tailUnique i j memFirst memSecond)

/-- Two entries belonging to the same first-return orbit reach one another within `count` forward steps. -/
private theorem orbit_reaches {count : Nat} {bijection : Bijection count count} {start : Fin count}
    (orbit : Orbit bijection start) {first second : Fin count}
    (memFirst : first ∈ orbit.nodes) (memSecond : second ∈ orbit.nodes) :
    ∃ steps : Fin count, iterateForward bijection steps.val first = second := by
  rcases (orbit.mem_nodes first).mp memFirst with ⟨i, hi⟩
  rcases (orbit.mem_nodes second).mp memSecond with ⟨j, hj⟩
  rw [orbit.node_eq] at hi hj
  by_cases ordered : i.val ≤ j.val
  · refine ⟨⟨j.val - i.val, by have := j.isLt; have := orbit.bounded; omega0⟩, ?_⟩
    rw [← hi, ← iterateForward_add, show i.val + (j.val - i.val) = j.val by omega0, hj]
  · refine ⟨⟨orbit.length - i.val + j.val, by have := i.isLt; have := j.isLt; have := orbit.bounded; omega0⟩, ?_⟩
    calc
      iterateForward bijection (orbit.length - i.val + j.val) first
          = iterateForward bijection j.val (iterateForward bijection (orbit.length - i.val) first) :=
            iterateForward_add bijection (orbit.length - i.val) j.val first
      _ = iterateForward bijection j.val
            (iterateForward bijection (i.val + (orbit.length - i.val)) start) := by
            rw [← hi, iterateForward_add]
      _ = iterateForward bijection j.val (iterateForward bijection orbit.length start) := by
            rw [show i.val + (orbit.length - i.val) = orbit.length by have := i.isLt; omega0]
      _ = iterateForward bijection j.val start := by rw [orbit.returned]
      _ = second := hj

/-- Any forward iterate of an index lies in the same first-return orbit. -/
theorem iterateForward_in_orbit {count : Nat} {bijection : Bijection count count} {start : Fin count}
    (orbit : Orbit bijection start) {entry : Fin count} (member : entry ∈ orbit.nodes) (steps : Nat) :
    iterateForward bijection steps entry ∈ orbit.nodes := by
  induction steps with
  | zero => exact member
  | succ k ih => exact orbit.forward_closed ih

/-- The canonical first-return orbit decomposition of a finite braid closure's endpoint permutation. -/
@[expose] def decomposition (closure : Closure) :
    Decomposition closure.permutation (List.ofFn fun index : Fin closure.strands => index) :=
  Decomposition.ofPermutation closure.permutation

/-- The exact executable number of closed link components of an arbitrary braid closure. -/
@[expose] def componentCount (closure : Closure) : Nat :=
  (decomposition closure).components.length

/-- The canonical orbit-based `ComponentLabeling` of an arbitrary braid closure. -/
def canonicalLabeling (closure : Closure) : ComponentLabeling closure (componentCount closure) where
  componentOfStrand := fun strand =>
    locateComponent strand (decomposition closure).components
      (Decomposition.exhaustive closure.permutation strand)
  preserved := fun strand => by
    let decomp := decomposition closure
    let c1 := locateComponent strand decomp.components (Decomposition.exhaustive closure.permutation strand)
    let c2 := locateComponent (closure.permutation.forward strand) decomp.components
      (Decomposition.exhaustive closure.permutation (closure.permutation.forward strand))
    have mem1 : strand ∈ (decomp.components[c1.val]'c1.isLt).nodes :=
      mem_locatedComponent strand decomp.components _
    have mem1Fwd : closure.permutation.forward strand ∈ (decomp.components[c1.val]'c1.isLt).nodes :=
      (decomp.components[c1.val]'c1.isLt).orbit.forward_closed mem1
    have mem2 : closure.permutation.forward strand ∈ (decomp.components[c2.val]'c2.isLt).nodes :=
      mem_locatedComponent (closure.permutation.forward strand) decomp.components _
    exact component_index_unique (closure.permutation.forward strand) decomp.components decomp.unique c2 c1 mem2 mem1Fwd
  represented := fun comp => by
    let decomp := decomposition closure
    let start := (decomp.components[comp.val]'comp.isLt).start
    refine ⟨start, ?_⟩
    have memStart : start ∈ (decomp.components[comp.val]'comp.isLt).nodes :=
      (decomp.components[comp.val]'comp.isLt).orbit.start_mem
    let loc := locateComponent start decomp.components (Decomposition.exhaustive closure.permutation start)
    have memLoc : start ∈ (decomp.components[loc.val]'loc.isLt).nodes :=
      mem_locatedComponent start decomp.components _
    exact component_index_unique start decomp.components decomp.unique loc comp memLoc memStart
  separated := fun first second equal => by
    let decomp := decomposition closure
    have mem1 : first ∈ (decomp.components[
        (locateComponent first decomp.components (Decomposition.exhaustive closure.permutation first)).val]'
        (locateComponent first decomp.components (Decomposition.exhaustive closure.permutation first)).isLt).nodes :=
      mem_locatedComponent first decomp.components _
    have mem2 : second ∈ (decomp.components[
        (locateComponent second decomp.components (Decomposition.exhaustive closure.permutation second)).val]'
        (locateComponent second decomp.components (Decomposition.exhaustive closure.permutation second)).isLt).nodes :=
      mem_locatedComponent second decomp.components _
    have mem2' : second ∈ (decomp.components[
        (locateComponent first decomp.components (Decomposition.exhaustive closure.permutation first)).val]'
        (locateComponent first decomp.components (Decomposition.exhaustive closure.permutation first)).isLt).nodes := by
      have eqLoc : locateComponent first decomp.components (Decomposition.exhaustive closure.permutation first) =
          locateComponent second decomp.components (Decomposition.exhaustive closure.permutation second) := equal
      simpa only [eqLoc] using mem2
    exact orbit_reaches (decomp.components[
      (locateComponent first decomp.components (Decomposition.exhaustive closure.permutation first)).val]'
      (locateComponent first decomp.components (Decomposition.exhaustive closure.permutation first)).isLt).orbit
      mem1 mem2'

/-- Any component labeling is preserved by arbitrary forward iteration of the closure permutation. -/
theorem labeling_preserved_iterate {closure : Closure} {k : Nat}
    (labeling : ComponentLabeling closure k) (steps : Nat) (strand : Fin closure.strands) :
    labeling.componentOfStrand (iterateForward closure.permutation steps strand) =
      labeling.componentOfStrand strand := by
  induction steps with
  | zero => rfl
  | succ m ih =>
      rw [iterateForward_succ, labeling.preserved, ih]

/-- Any component labeling is preserved by the backward permutation step. -/
theorem labeling_preserved_backward {closure : Closure} {k : Nat}
    (labeling : ComponentLabeling closure k) (strand : Fin closure.strands) :
    labeling.componentOfStrand (closure.permutation.backward strand) =
      labeling.componentOfStrand strand := by
  have h := labeling.preserved (closure.permutation.backward strand)
  rw [closure.permutation.forward_backward] at h
  exact h.symm

/-- Pick the first strand with a given component label from a guaranteed-nonempty filtered candidate list. -/
private def pickRepresentative {closure : Closure} {k : Nat}
    (labeling : ComponentLabeling closure k) (c : Fin k) : Fin closure.strands :=
  let rec go : (xs : List (Fin closure.strands)) → (∃ s ∈ xs, labeling.componentOfStrand s = c) → Fin closure.strands
    | [], h => False.elim (by rcases h with ⟨_, hmem, _⟩; cases hmem)
    | head :: tail, h =>
        if hHead : labeling.componentOfStrand head = c then head
        else go tail (by
          rcases h with ⟨s, hmem, hs⟩
          cases hmem with
          | head => exact False.elim (hHead hs)
          | tail _ htail => exact ⟨s, htail, hs⟩)
  go (List.ofFn fun s : Fin closure.strands => s) (by
    rcases labeling.represented c with ⟨s, hs⟩
    exact ⟨s, OfFn.Basic.mem_ofFn.mpr ⟨s, rfl⟩, hs⟩)

/-- The picked representative genuinely carries the requested component label. -/
private theorem pickRepresentative_spec {closure : Closure} {k : Nat}
    (labeling : ComponentLabeling closure k) (c : Fin k) :
    labeling.componentOfStrand (pickRepresentative labeling c) = c := by
  unfold pickRepresentative
  suffices ∀ (xs : List (Fin closure.strands)) (h : ∃ s ∈ xs, labeling.componentOfStrand s = c),
      labeling.componentOfStrand (pickRepresentative.go labeling c xs h) = c from this _ _
  intro xs
  induction xs with
  | nil => intro h; rcases h with ⟨_, hmem, _⟩; cases hmem
  | cons head tail ih =>
      intro h
      unfold pickRepresentative.go
      split
      · rename_i hHead; exact hHead
      · exact ih _

/-- Construct an injection from `Fin k₁` into `Fin k₂` whenever a closure admits labelings of both sizes. -/
private theorem labeling_card_le {closure : Closure} {k₁ k₂ : Nat}
    (first : ComponentLabeling closure k₁) (second : ComponentLabeling closure k₂) :
    k₁ ≤ k₂ := by
  let map (c : Fin k₁) : Fin k₂ := second.componentOfStrand (pickRepresentative first c)
  have inj : Function.Injective map := by
    intro a b hab
    let sa := pickRepresentative first a
    let sb := pickRepresentative first b
    have hsa : first.componentOfStrand sa = a := pickRepresentative_spec first a
    have hsb : first.componentOfStrand sb = b := pickRepresentative_spec first b
    rcases second.separated sa sb hab with ⟨steps, hreach⟩
    rw [← hsa, ← hsb, ← hreach, labeling_preserved_iterate]
  exact Cardinality.fin_card_le_of_injective_direct map inj

/-- Every valid `ComponentLabeling` of a braid closure has the exact canonical component count. -/
theorem labeling_count_eq {closure : Closure} {k : Nat}
    (labeling : ComponentLabeling closure k) : k = componentCount closure :=
  Nat.le_antisymm
    (labeling_card_le labeling (canonicalLabeling closure))
    (labeling_card_le (canonicalLabeling closure) labeling)

/-- Any two valid component labelings of the same braid closure have equal component counts. -/
theorem labeling_count_unique {closure : Closure} {k₁ k₂ : Nat}
    (first : ComponentLabeling closure k₁) (second : ComponentLabeling closure k₂) : k₁ = k₂ :=
  (labeling_count_eq first).trans (labeling_count_eq second).symm

/-- Any braid closure with component count one is a knot (no nonemptiness hypothesis required). -/
theorem isKnot_of_componentCount_one {closure : Closure}
    (countOne : componentCount closure = 1) : closure.IsKnot := by
  let decomp := decomposition closure
  have lenOne : decomp.components.length = 1 := countOne
  cases hcomp : decomp.components with
  | nil =>
      rw [hcomp] at lenOne
      cases lenOne
  | cons comp rest =>
      cases rest with
      | cons _ _ =>
          rw [hcomp] at lenOne
          cases lenOne
      | nil =>
          have nodesEqFlat : comp.orbit.nodes = decomp.components.flatMap Component.nodes := by
            rw [hcomp]
            exact (Append.append_nil comp.orbit.nodes).symm
          have perm : List.Perm comp.orbit.nodes (List.ofFn fun index : Fin closure.strands => index) := by
            have distinct := OfFn.Nodup.nodup_ofFn_of_injective
              (fun (a b : Fin closure.strands) (same : a = b) => same)
            apply Permutation.of_nodup_mem_iff comp.orbit.nodes_unique distinct
            intro entry
            rw [nodesEqFlat]
            exact decomp.covered entry
          have orbitLen : comp.orbit.length = closure.strands := by
            calc
              comp.orbit.length = comp.orbit.nodes.length := comp.orbit.nodes_length.symm
              _ = (List.ofFn fun index : Fin closure.strands => index).length :=
                  Permutation.length_eq perm
              _ = closure.strands := OfFn.Basic.length_ofFn
          apply isSingleCycle_of_noEarlyReturn
          intro index steps stepsPos stepsSmall returned
          have memIdx : index ∈ comp.orbit.nodes := by
            rw [nodesEqFlat]
            exact Decomposition.exhaustive closure.permutation index
          rcases (comp.orbit.mem_nodes index).mp memIdx with ⟨k, hk⟩
          rw [comp.orbit.node_eq] at hk
          have startReturns : iterateForward closure.permutation steps comp.start = comp.start := by
            apply iterateForward_injective closure.permutation k.val
            calc
              iterateForward closure.permutation k.val (iterateForward closure.permutation steps comp.start)
                  = iterateForward closure.permutation (steps + k.val) comp.start :=
                    (iterateForward_add closure.permutation steps k.val comp.start).symm
              _ = iterateForward closure.permutation (k.val + steps) comp.start := by rw [Nat.add_comm]
              _ = iterateForward closure.permutation steps (iterateForward closure.permutation k.val comp.start) :=
                    iterateForward_add closure.permutation k.val steps comp.start
              _ = iterateForward closure.permutation steps index := by rw [hk]
              _ = index := returned
              _ = iterateForward closure.permutation k.val comp.start := hk.symm
          exact comp.orbit.minimal steps stepsPos (orbitLen.symm ▸ stepsSmall) startReturns

/-- A nonempty braid closure is a knot if and only if its component count equals one. -/
theorem isKnot_iff_one_component {closure : Closure} (nonempty : 0 < closure.strands) :
    closure.IsKnot ↔ componentCount closure = 1 := by
  constructor
  · intro single
    let oneLabel : ComponentLabeling closure 1 :=
      { componentOfStrand := fun _ => ⟨0, by decide⟩
        preserved := fun _ => rfl
        represented := fun c => ⟨⟨0, nonempty⟩, Fin.ext (by have := c.isLt; omega0)⟩
        separated := fun a b _ => single.reaches a b }
    exact (labeling_count_eq oneLabel).symm
  · exact isKnot_of_componentCount_one

/-- Pointwise equal closure permutations on the same strand count have equal component counts. -/
theorem componentCount_eq_of_permutationSame {strands : Nat} {left right : Word strands}
    (same : Same left.permutation right.permutation) :
    componentCount ⟨strands, left⟩ = componentCount ⟨strands, right⟩ := by
  let L := canonicalLabeling ⟨strands, left⟩
  let transported : ComponentLabeling ⟨strands, right⟩ (componentCount ⟨strands, left⟩) :=
    { componentOfStrand := L.componentOfStrand
      preserved := fun s => by
        change L.componentOfStrand (right.permutation.forward s) = L.componentOfStrand s
        rw [← same s]
        exact L.preserved s
      represented := L.represented
      separated := fun a b hab => by
        rcases L.separated a b hab with ⟨steps, hreach⟩
        refine ⟨steps, ?_⟩
        change iterateForward right.permutation steps.val a = b
        rw [← Iteration.iterateForward_same same steps.val a]
        exact hreach }
  exact labeling_count_eq transported

/-- Pointwise equal closure permutations on the same strand count preserve knothood. -/
theorem isKnot_iff_of_permutationSame {strands : Nat} {left right : Word strands}
    (same : Same left.permutation right.permutation) :
    (⟨strands, left⟩ : Closure).IsKnot ↔ (⟨strands, right⟩ : Closure).IsKnot := by
  constructor
  · intro h
    exact
      { return_at_count := fun i => by
          change iterateForward right.permutation strands i = i
          rw [← Iteration.iterateForward_same same strands i]
          exact h.return_at_count i
        no_early_return := fun i steps hp hs hr => by
          change iterateForward right.permutation steps i = i at hr
          rw [← Iteration.iterateForward_same same steps i] at hr
          exact h.no_early_return i steps hp hs hr }
  · intro h
    have sameSymm := Bijection.same_symm same
    exact
      { return_at_count := fun i => by
          change iterateForward left.permutation strands i = i
          rw [← Iteration.iterateForward_same sameSymm strands i]
          exact h.return_at_count i
        no_early_return := fun i steps hp hs hr => by
          change iterateForward left.permutation steps i = i at hr
          rw [← Iteration.iterateForward_same sameSymm steps i] at hr
          exact h.no_early_return i steps hp hs hr }

/-- Inverting a braid word preserves its closure component count. -/
theorem componentCount_inverse {strands : Nat} (word : Word strands) :
    componentCount ⟨strands, word.inverse⟩ = componentCount ⟨strands, word⟩ := by
  let L := canonicalLabeling ⟨strands, word⟩
  have hInv : Same word.inverse.permutation word.permutation.reverse := Word.permutation_inverse word
  let transported : ComponentLabeling ⟨strands, word.inverse⟩ (componentCount ⟨strands, word⟩) :=
    { componentOfStrand := L.componentOfStrand
      preserved := fun s => by
        change L.componentOfStrand (word.inverse.permutation.forward s) = L.componentOfStrand s
        rw [hInv s]
        exact labeling_preserved_backward L s
      represented := L.represented
      separated := fun a b hab => by
        rcases L.separated b a hab.symm with ⟨steps, hreach⟩
        refine ⟨steps, ?_⟩
        change iterateForward word.inverse.permutation steps.val a = b
        rw [Iteration.iterateForward_same hInv steps.val a]
        have hstep : iterateForward word.permutation.reverse steps.val
            (iterateForward word.permutation steps.val b) = b :=
          Iteration.iterate_reverse_cancel word.permutation.reverse steps.val b
        change iterateForward word.permutation steps.val b = a at hreach
        rw [hreach] at hstep
        exact hstep }
  exact (labeling_count_eq transported).symm

/-- Inverting a braid word preserves knothood of its closure. -/
theorem isKnot_inverse_iff {strands : Nat} (word : Word strands) :
    (⟨strands, word.inverse⟩ : Closure).IsKnot ↔ (⟨strands, word⟩ : Closure).IsKnot := by
  have hInv : Same word.inverse.permutation word.permutation.reverse := Word.permutation_inverse word
  constructor
  · intro h
    have hRev : IsSingleCycle word.permutation.reverse :=
      { return_at_count := fun i => by
          rw [← Iteration.iterateForward_same hInv strands i]
          exact h.return_at_count i
        no_early_return := fun i steps hp hs hr => by
          rw [← Iteration.iterateForward_same hInv steps i] at hr
          exact h.no_early_return i steps hp hs hr }
    exact Cycle.IsSingleCycle.reverse hRev
  · intro h
    have hRev := Cycle.IsSingleCycle.reverse h
    exact
      { return_at_count := fun i => by
          change iterateForward word.inverse.permutation strands i = i
          rw [Iteration.iterateForward_same hInv strands i]
          exact hRev.return_at_count i
        no_early_return := fun i steps hp hs hr => by
          change iterateForward word.inverse.permutation steps i = i at hr
          rw [Iteration.iterateForward_same hInv steps i] at hr
          exact hRev.no_early_return i steps hp hs hr }

/-- Iterating a conjugated bijection equals conjugating the iterated bijection. -/
theorem iterateForward_conjugate {count : Nat} (conj target : Bijection count count)
    (steps : Nat) (index : Fin count) :
    iterateForward (Bijection.comp conj.reverse (Bijection.comp target conj)) steps index =
      conj.backward (iterateForward target steps (conj.forward index)) := by
  induction steps with
  | zero =>
      change index = conj.backward (conj.forward index)
      exact (conj.backward_forward index).symm
  | succ k ih =>
      rw [iterateForward_succ, iterateForward_succ, ih]
      change conj.backward (target.forward (conj.forward (conj.backward
        (iterateForward target k (conj.forward index)))))
        = conj.backward (target.forward (iterateForward target k (conj.forward index)))
      rw [conj.forward_backward]

/-- Conjugating a braid word preserves its closure component count. -/
theorem componentCount_conjugate {strands : Nat} (conj word : Word strands) :
    componentCount ⟨strands, conj ++ word ++ conj.inverse⟩ = componentCount ⟨strands, word⟩ := by
  let σ := conj.permutation
  have hPerm : Same (conj ++ word ++ conj.inverse).permutation
      (Bijection.comp σ.reverse (Bijection.comp word.permutation σ)) := by
    intro i
    calc
      (conj ++ word ++ conj.inverse).permutation.forward i
          = conj.inverse.permutation.forward ((conj ++ word).permutation.forward i) :=
            Word.permutation_append (conj ++ word) conj.inverse i
      _ = σ.backward ((conj ++ word).permutation.forward i) :=
            Word.permutation_inverse conj _
      _ = σ.backward (word.permutation.forward (σ.forward i)) := by
            rw [Word.permutation_append conj word i]
            rfl
  let L := canonicalLabeling ⟨strands, word⟩
  let transported : ComponentLabeling ⟨strands, conj ++ word ++ conj.inverse⟩ (componentCount ⟨strands, word⟩) :=
    { componentOfStrand := fun s => L.componentOfStrand (σ.forward s)
      preserved := fun s => by
        change L.componentOfStrand (σ.forward ((conj ++ word ++ conj.inverse).permutation.forward s)) =
          L.componentOfStrand (σ.forward s)
        rw [hPerm s]
        change L.componentOfStrand (σ.forward (σ.backward (word.permutation.forward (σ.forward s)))) = _
        rw [σ.forward_backward]
        exact L.preserved (σ.forward s)
      represented := fun c => by
        rcases L.represented c with ⟨s, hs⟩
        refine ⟨σ.backward s, ?_⟩
        rw [σ.forward_backward]
        exact hs
      separated := fun a b hab => by
        rcases L.separated (σ.forward a) (σ.forward b) hab with ⟨steps, hreach⟩
        refine ⟨steps, ?_⟩
        change iterateForward (conj ++ word ++ conj.inverse).permutation steps.val a = b
        rw [Iteration.iterateForward_same hPerm steps.val a, iterateForward_conjugate]
        change iterateForward word.permutation steps.val (σ.forward a) = σ.forward b at hreach
        rw [hreach, σ.backward_forward] }
  exact (labeling_count_eq transported).symm

/-- Conjugating a braid word preserves knothood of its closure. -/
theorem isKnot_conjugate_iff {strands : Nat} (conj word : Word strands) :
    (⟨strands, conj ++ word ++ conj.inverse⟩ : Closure).IsKnot ↔ (⟨strands, word⟩ : Closure).IsKnot := by
  cases strands with
  | zero =>
      constructor <;> intro _ <;> exact
        { return_at_count := fun i => Fin.elim0 i
          no_early_return := fun i => Fin.elim0 i }
  | succ n =>
      exact (isKnot_iff_one_component (Nat.zero_lt_succ n)).trans
        ((by rw [componentCount_conjugate] : componentCount ⟨n + 1, conj ++ word ++ conj.inverse⟩ = 1 ↔
          componentCount ⟨n + 1, word⟩ = 1).trans (isKnot_iff_one_component (Nat.zero_lt_succ n)).symm)

end

end Purelib.Topology.Knot.Closure.Orbits
