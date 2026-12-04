module

public import Purelib.Data.Fin.Bijection.Basic
public import Purelib.Topology.Knot.Diagram.Basic
import Purelib.Data.Fin.Bijection.Iteration
import Purelib.Data.Fin.Cardinality
import Purelib.Data.List.OfFn.Basic
import Purelib.Tactic.QuotientFreeOmega

/-!
# Symmetric orbit-counting transfer bridge for finite bijections

Proves evenness of the orbit count of two fixed-point-free involutions
(`involutions_orbitCount_even`) and the universal symmetric `OrbitBridge` transfer theorem
(`orbitCount_of_bridge : orbitCount f₁ + K₂ = orbitCount f₂ + K₁`) used across Kauffman
bracket Reidemeister moves, Temperley–Lieb trace invariants, and the braid–diagram Jones bridge.
-/

namespace Purelib.Topology.Knot.Invariants.KauffmanBracket.Orbits

open Purelib.Data.Fin
open Purelib.Data.Fin.Bijection
open Purelib.Data.Fin.Bijection.Basic
open Purelib.Data.List
open Purelib.Topology.Knot.Diagram.Basic

public section

/-! ## Two fixed-point-free involutions have an even orbit count -/

/-- Fixed-point-free involution separation lemma for iterates of `α ∘ β`. -/
theorem involutions_step_ne_alpha {N : Nat} (α β : Bijection N N)
    (hαInv : ∀ x, α.forward (α.forward x) = x)
    (hβInv : ∀ x, β.forward (β.forward x) = x)
    (hαFpf : ∀ x, α.forward x ≠ x)
    (hβFpf : ∀ x, β.forward x ≠ x) :
    ∀ (k : Nat) (x : Fin N), iterateForward (Bijection.comp α β) k x ≠ α.forward x := by
  intro k
  suffices hStrong : ∀ m ≤ k, ∀ x : Fin N,
      iterateForward (Bijection.comp α β) m x ≠ α.forward x from hStrong k (Nat.le_refl k)
  induction k with
  | zero =>
      intro m hm x
      have hm0 : m = 0 := by omega0
      subst hm0
      exact fun h => hαFpf x h.symm
  | succ k ih =>
      intro m hm x
      cases m with
      | zero => exact fun h => hαFpf x h.symm
      | succ m1 =>
          cases m1 with
          | zero =>
              intro hEq
              have hStep : α.forward (β.forward x) = α.forward x := hEq
              have hB := congrArg α.forward hStep
              rw [hαInv, hαInv] at hB
              exact hβFpf x hB
          | succ m2 =>
              intro hEq
              have hExpand :
                  α.forward (β.forward (iterateForward (Bijection.comp α β) m2 (α.forward (β.forward x)))) =
                    α.forward x := by
                have hSplit : m2 + 2 = 1 + m2 + 1 := by omega0
                rw [hSplit, iterateForward_add, iterateForward_add] at hEq
                exact hEq
              have h1 := congrArg α.forward hExpand
              rw [hαInv, hαInv] at h1
              have h2 := congrArg β.forward h1
              rw [hβInv] at h2
              have hGoal : iterateForward (Bijection.comp α β) m2 (α.forward (β.forward x)) =
                  α.forward (α.forward (β.forward x)) :=
                h2.trans (hαInv (β.forward x)).symm
              exact ih m2 (by omega0) (α.forward (β.forward x)) hGoal

/-- Conjugation identity for iterates of two involutions `α ∘ β`. -/
theorem involutions_conj_iter {N : Nat} (α β : Bijection N N)
    (hαInv : ∀ x, α.forward (α.forward x) = x)
    (hβInv : ∀ x, β.forward (β.forward x) = x) :
    ∀ (k : Nat) (x : Fin N),
      iterateForward (Bijection.comp α β) k (α.forward (iterateForward (Bijection.comp α β) k x)) =
        α.forward x := by
  intro k
  induction k with
  | zero => intro x; rfl
  | succ k ih =>
      intro x
      have hOne : iterateForward (Bijection.comp α β) (k + 1) x =
          α.forward (β.forward (iterateForward (Bijection.comp α β) k x)) :=
        iterateForward_succ (Bijection.comp α β) k x
      rw [hOne, hαInv]
      have hLeft : iterateForward (Bijection.comp α β) (k + 1)
          (β.forward (iterateForward (Bijection.comp α β) k x)) =
          iterateForward (Bijection.comp α β) k
            (α.forward (β.forward (β.forward (iterateForward (Bijection.comp α β) k x)))) := by
        have hAdd : k + 1 = 1 + k := by omega0
        rw [hAdd, iterateForward_add]
        rfl
      rw [hLeft, hβInv]
      exact ih x

/-- Pick a representative element in orbit `c` of a bijection. -/
@[expose] def pickRep {n k : Nat} {bijection : Bijection n n}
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

/-- `pickRep` lands in the requested orbit `c`. -/
theorem pickRep_spec {n k : Nat} {bijection : Bijection n n}
    (L : OrbitLabeling bijection k) (c : Fin k) :
    L.label (pickRep L c) = c := by
  unfold pickRep
  suffices ∀ (xs : List (Fin n)) (h : ∃ i ∈ xs, L.label i = c),
      L.label (pickRep.go L c xs h) = c from this _ _
  intro xs
  induction xs with
  | nil => intro h; rcases h with ⟨_, hm, _⟩; cases hm
  | cons head tail ih =>
      intro h
      unfold pickRep.go
      split
      · rename_i hHead; exact hHead
      · exact ih _

/-- Keep list elements satisfying a Boolean predicate. -/
@[expose] def listFilter {α : Type} (p : α → Bool) : List α → List α
  | [] => []
  | x :: xs => if p x then x :: listFilter p xs else listFilter p xs

/-- Partitioning a list by `p` and `!p` preserves total length. -/
theorem listFilter_length_add {α : Type} (p q : α → Bool) :
    ∀ (xs : List α),
      (∀ x, (p x = true ∧ q x = false) ∨ (p x = false ∧ q x = true)) →
      (listFilter p xs).length + (listFilter q xs).length = xs.length
  | [], _ => rfl
  | x :: xs, hpq => by
      have hRec := listFilter_length_add p q xs hpq
      change (if p x then x :: listFilter p xs else listFilter p xs).length +
          (if q x then x :: listFilter q xs else listFilter q xs).length = xs.length + 1
      rcases hpq x with ⟨hp, hq⟩ | ⟨hp, hq⟩
      · rw [hp, hq, ite_eq_left rfl, ite_eq_right (by decide : false ≠ true)]
        change (listFilter p xs).length + 1 + (listFilter q xs).length = xs.length + 1
        omega0
      · rw [hp, hq, ite_eq_right (by decide : false ≠ true), ite_eq_left rfl]
        change (listFilter p xs).length + ((listFilter q xs).length + 1) = xs.length + 1
        omega0

/-- Membership characterization for `listFilter`. -/
theorem mem_listFilter_iff {α : Type} (p : α → Bool) {x : α} :
    ∀ {xs : List α}, x ∈ listFilter p xs ↔ x ∈ xs ∧ p x = true
  | [] => ⟨fun h => (by cases h), fun h => (by cases h.1)⟩
  | y :: ys => by
      change x ∈ (if p y then y :: listFilter p ys else listFilter p ys) ↔ _
      cases hpy : p y with
      | true =>
          rw [ite_eq_left rfl]
          constructor
          · intro h
            cases h with
            | head => exact ⟨List.mem_cons_self, hpy⟩
            | tail _ hIn =>
                have ⟨hM, hP⟩ := (mem_listFilter_iff p).mp hIn
                exact ⟨List.mem_cons_of_mem _ hM, hP⟩
          · intro ⟨hM, hP⟩
            cases hM with
            | head => exact List.mem_cons_self
            | tail _ hIn => exact List.mem_cons_of_mem _ ((mem_listFilter_iff p).mpr ⟨hIn, hP⟩)
      | false =>
          rw [ite_eq_right (by decide : false ≠ true)]
          constructor
          · intro h
            have ⟨hM, hP⟩ := (mem_listFilter_iff p).mp h
            exact ⟨List.mem_cons_of_mem _ hM, hP⟩
          · intro ⟨hM, hP⟩
            cases hM with
            | head => rw [hpy] at hP; cases hP
            | tail _ hIn => exact (mem_listFilter_iff p).mpr ⟨hIn, hP⟩

/-- Pairwise distinctness predicate on a list. -/
@[expose] def listDistinct {α : Type} : List α → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ listDistinct xs

/-- Filtering a pairwise-distinct list preserves distinctness. -/
theorem distinct_listFilter {α : Type} (p : α → Bool) :
    ∀ {xs : List α}, listDistinct xs → listDistinct (listFilter p xs)
  | [], _ => trivial
  | y :: ys, ⟨hNotMem, hTail⟩ => by
      change listDistinct (if p y then y :: listFilter p ys else listFilter p ys)
      cases hpy : p y with
      | true =>
          rw [ite_eq_left rfl]
          exact ⟨fun hIn => hNotMem ((mem_listFilter_iff p).mp hIn).1,
            distinct_listFilter p hTail⟩
      | false =>
          rw [ite_eq_right (by decide : false ≠ true)]
          exact distinct_listFilter p hTail

/-- Remove the first occurrence of `a` from a list. -/
@[expose] def removeOne {α : Type} [DecidableEq α] (a : α) : List α → List α
  | [] => []
  | y :: ys => if y = a then ys else y :: removeOne a ys

/-- Removing a member decreases list length by one. -/
theorem removeOne_length_of_mem {α : Type} [DecidableEq α] {a : α} :
    ∀ {ys : List α}, a ∈ ys → (removeOne a ys).length + 1 = ys.length
  | [], h => by cases h
  | y :: ys, h => by
      change (if y = a then ys else y :: removeOne a ys).length + 1 = ys.length + 1
      by_cases hEq : y = a
      · rw [ite_eq_left hEq]
      · rw [ite_eq_right hEq]
        cases h with
        | head => exact False.elim (hEq rfl)
        | tail _ hIn =>
            change (removeOne a ys).length + 1 + 1 = ys.length + 1
            have hRec := removeOne_length_of_mem hIn
            omega0

/-- Removing `a` preserves membership of every `x ≠ a`. -/
theorem mem_removeOne_of_ne {α : Type} [DecidableEq α] {a b : α} (hne : b ≠ a) :
    ∀ {ys : List α}, b ∈ ys → b ∈ removeOne a ys
  | [], h => by cases h
  | y :: ys, h => by
      change b ∈ (if y = a then ys else y :: removeOne a ys)
      by_cases hEq : y = a
      · rw [ite_eq_left hEq]
        cases h with
        | head => exact False.elim (hne hEq)
        | tail _ hIn => exact hIn
      · rw [ite_eq_right hEq]
        cases h with
        | head => exact List.mem_cons_self
        | tail _ hIn => exact List.mem_cons_of_mem _ (mem_removeOne_of_ne hne hIn)

/-- Pigeonhole bound: a distinct list injecting into another has length at most the target's. -/
theorem length_le_of_distinct_inj {α : Type} [DecidableEq α] (f : α → α)
    (hInj : ∀ a b, f a = f b → a = b) :
    ∀ {xs ys : List α}, listDistinct xs → (∀ x, x ∈ xs → f x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, ys, ⟨hNotMem, hTail⟩, hMap => by
      have hFxIn : f x ∈ ys := hMap x List.mem_cons_self
      have hSub : ∀ z, z ∈ xs → f z ∈ removeOne (f x) ys := by
        intro z hz
        have hNe : f z ≠ f x := fun hEq => hNotMem (hInj z x hEq ▸ hz)
        exact mem_removeOne_of_ne hNe (hMap z (List.mem_cons_of_mem _ hz))
      have hRec := length_le_of_distinct_inj f hInj hTail hSub
      have hLen := removeOne_length_of_mem hFxIn
      change xs.length + 1 ≤ ys.length
      omega0

/-- Canonical list of all elements of `Fin n`. -/
@[expose] def allFin : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => Fin.last n :: (allFin n).map Fin.castSucc

private theorem listMap_length {α β : Type} (g : α → β) :
    ∀ xs : List α, (xs.map g).length = xs.length
  | [] => rfl
  | _ :: xs => congrArg Nat.succ (listMap_length g xs)

private theorem mem_listMap_intro {α β : Type} (g : α → β) {x : α} :
    ∀ {xs : List α}, x ∈ xs → g x ∈ xs.map g
  | [], h => by cases h
  | _ :: xs, h => by
      cases h with
      | head => exact List.mem_cons_self
      | tail _ hIn => exact List.mem_cons_of_mem _ (mem_listMap_intro g hIn)

private theorem mem_listMap_elim {α β : Type} (g : α → β) {y : β} :
    ∀ {xs : List α}, y ∈ xs.map g → ∃ x, x ∈ xs ∧ g x = y
  | [], h => by cases h
  | x :: xs, h => by
      cases h with
      | head => exact ⟨x, List.mem_cons_self, rfl⟩
      | tail _ hIn =>
          rcases mem_listMap_elim g hIn with ⟨w, hw, hEq⟩
          exact ⟨w, List.mem_cons_of_mem _ hw, hEq⟩

private theorem distinct_listMap {α β : Type} (g : α → β) (hInj : ∀ a b, g a = g b → a = b) :
    ∀ {xs : List α}, listDistinct xs → listDistinct (xs.map g)
  | [], _ => trivial
  | x :: xs, ⟨hNot, hTail⟩ =>
      ⟨fun hMem => by
        rcases mem_listMap_elim g hMem with ⟨w, hw, hEq⟩
        exact hNot (hInj w x hEq ▸ hw),
       distinct_listMap g hInj hTail⟩

/-- `allFin n` has length `n`. -/
theorem allFin_length : ∀ n : Nat, (allFin n).length = n
  | 0 => rfl
  | n + 1 => by
      change ((allFin n).map Fin.castSucc).length + 1 = n + 1
      rw [listMap_length, allFin_length n]

/-- Every `x : Fin n` belongs to `allFin n`. -/
theorem mem_allFin : ∀ {n : Nat} (c : Fin n), c ∈ allFin n
  | 0, c => False.elim (Nat.not_lt_zero c.val c.isLt)
  | n + 1, c => by
      by_cases hLt : c.val < n
      · let c' : Fin n := ⟨c.val, hLt⟩
        have hEq : c'.castSucc = c := Fin.ext rfl
        rw [← hEq]
        exact List.mem_cons_of_mem _ (mem_listMap_intro Fin.castSucc (mem_allFin c'))
      · have hLast : c = Fin.last n := Fin.ext (by have := c.isLt; change c.val = n; omega0)
        rw [hLast]
        exact List.mem_cons_self

/-- `allFin n` has pairwise distinct elements. -/
theorem distinct_allFin : ∀ n : Nat, listDistinct (allFin n)
  | 0 => trivial
  | n + 1 => by
      refine ⟨?_, distinct_listMap Fin.castSucc
        (fun a b h => Fin.ext (by have hv := congrArg Fin.val h; exact hv))
        (distinct_allFin n)⟩
      intro hIn
      rcases mem_listMap_elim Fin.castSucc hIn with ⟨w, _, hEq⟩
      have hVal := congrArg Fin.val hEq
      have hw := w.isLt
      change w.val = n at hVal
      omega0

private theorem fpf_involution_even {k : Nat} (inv : Fin k → Fin k)
    (hInv : ∀ c, inv (inv c) = c) (hFpf : ∀ c, inv c ≠ c) :
    k % 2 = 0 := by
  let all : List (Fin k) := allFin k
  let p : Fin k → Bool := fun c => decide (c.val < (inv c).val)
  let q : Fin k → Bool := fun c => decide ((inv c).val < c.val)
  have hpq : ∀ c, (p c = true ∧ q c = false) ∨ (p c = false ∧ q c = true) := by
    intro c
    have hNe : c.val ≠ (inv c).val := fun hEq => hFpf c (Fin.ext hEq.symm)
    by_cases hLt : c.val < (inv c).val
    · left
      exact ⟨decide_eq_true hLt, decide_eq_false (by omega0 : ¬ ((inv c).val < c.val))⟩
    · right
      exact ⟨decide_eq_false hLt, decide_eq_true (by omega0 : (inv c).val < c.val)⟩
  have hSum : (listFilter p all).length + (listFilter q all).length = k :=
    (listFilter_length_add p q all hpq).trans (allFin_length k)
  have hInvInj : ∀ a b, inv a = inv b → a = b := fun a b h => by
    have h2 := congrArg inv h; rw [hInv a, hInv b] at h2; exact h2
  have hLe1 : (listFilter p all).length ≤ (listFilter q all).length :=
    length_le_of_distinct_inj inv hInvInj (distinct_listFilter p (distinct_allFin k)) (fun c hc => by
      have hpC : p c = true := ((mem_listFilter_iff p).mp hc).2
      have hLt : c.val < (inv c).val := of_decide_eq_true hpC
      refine (mem_listFilter_iff q).mpr ⟨mem_allFin (inv c), decide_eq_true ?_⟩
      rw [hInv c]; exact hLt)
  have hLe2 : (listFilter q all).length ≤ (listFilter p all).length :=
    length_le_of_distinct_inj inv hInvInj (distinct_listFilter q (distinct_allFin k)) (fun c hc => by
      have hqC : q c = true := ((mem_listFilter_iff q).mp hc).2
      have hLt : (inv c).val < c.val := of_decide_eq_true hqC
      refine (mem_listFilter_iff p).mpr ⟨mem_allFin (inv c), decide_eq_true ?_⟩
      rw [hInv c]; exact hLt)
  omega0

/-- The composition of any two fixed-point-free involutions on `Fin N` has an even orbit count. -/
theorem involutions_orbitCount_even {N : Nat} (α β : Bijection N N)
    (hαInv : ∀ x, α.forward (α.forward x) = x)
    (hβInv : ∀ x, β.forward (β.forward x) = x)
    (hαFpf : ∀ x, α.forward x ≠ x)
    (hβFpf : ∀ x, β.forward x ≠ x) :
    orbitCount (Bijection.comp α β) % 2 = 0 := by
  let g := Bijection.comp α β
  let L := canonicalOrbitLabeling g
  let invOrb (c : Fin (orbitCount g)) : Fin (orbitCount g) :=
    L.label (α.forward (pickRep L c))
  have hAlphaRespect : ∀ x y, L.label x = L.label y → L.label (α.forward x) = L.label (α.forward y) := by
    intro x y hxy
    rcases L.separated x y hxy with ⟨s, hs⟩
    have hBack := involutions_conj_iter α β hαInv hβInv s x
    rw [hs] at hBack
    have hIter := orbitLabeling_iterate L s (α.forward y)
    rw [hBack] at hIter
    exact hIter
  have hInv : ∀ c, invOrb (invOrb c) = c := by
    intro c
    dsimp only [invOrb]
    have hEq := hAlphaRespect (pickRep L (L.label (α.forward (pickRep L c)))) (α.forward (pickRep L c))
      (pickRep_spec L _)
    rw [hEq, hαInv, pickRep_spec L c]
  have hFpf : ∀ c, invOrb c ≠ c := by
    intro c hEq
    dsimp only [invOrb] at hEq
    have hSame : L.label (pickRep L c) = L.label (α.forward (pickRep L c)) :=
      (pickRep_spec L c).trans hEq.symm
    rcases L.separated (pickRep L c) (α.forward (pickRep L c)) hSame with ⟨s, hs⟩
    exact involutions_step_ne_alpha α β hαInv hβInv hαFpf hβFpf s (pickRep L c) hs
  exact fpf_involution_even invOrb hInv hFpf

/-! ## Universal symmetric orbit-counting transfer bridge -/

set_option genInjectivity false in
/-- Symmetric orbit-transfer certificate between two finite bijections `f₁` and `f₂`
with `K₁` and `K₂` closed internal orbits respectively, proving `orbitCount f₁ + K₂ = orbitCount f₂ + K₁`. -/
structure OrbitBridge {N₁ N₂ : Nat} (f₁ : Bijection N₁ N₁) (f₂ : Bijection N₂ N₂) (K₁ K₂ : Nat) where
  /-- Maps each node of `f₁` to either an aligned node of `f₂` or one of `K₁` internal orbits. -/
  toTwo : Fin N₁ → Sum (Fin N₂) (Fin K₁)
  /-- Maps each node of `f₂` to either an aligned node of `f₁` or one of `K₂` internal orbits. -/
  toOne : Fin N₂ → Sum (Fin N₁) (Fin K₂)
  /-- Representative of each closed internal orbit of `f₁`. -/
  rep₁ : Fin K₁ → Fin N₁
  /-- Representative of each closed internal orbit of `f₂`. -/
  rep₂ : Fin K₂ → Fin N₂
  /-- `rep₁ k` maps to internal orbit `k`. -/
  toTwo_rep₁ : ∀ k, toTwo (rep₁ k) = Sum.inr k
  /-- `rep₂ k` maps to internal orbit `k`. -/
  toOne_rep₂ : ∀ k, toOne (rep₂ k) = Sum.inr k
  /-- Stepping along `f₁` preserves internal orbits and moves aligned nodes within the same `f₂`-orbit. -/
  step₁ : ∀ x, match toTwo x with
    | Sum.inl y => ∃ y', toTwo (f₁.forward x) = Sum.inl y' ∧ ∃ s, iterateForward f₂ s y = y'
    | Sum.inr k => toTwo (f₁.forward x) = Sum.inr k
  /-- Stepping along `f₂` preserves internal orbits and moves aligned nodes within the same `f₁`-orbit. -/
  step₂ : ∀ y, match toOne y with
    | Sum.inl x => ∃ x', toOne (f₂.forward y) = Sum.inl x' ∧ ∃ s, iterateForward f₁ s x = x'
    | Sum.inr k => toOne (f₂.forward y) = Sum.inr k
  /-- Roundtrip from `f₁` through `toTwo` and `toOne` stays in the same `f₁`-orbit,
  and internal nodes reach their representative. -/
  round₁ : ∀ x, match toTwo x with
    | Sum.inl y => ∃ x', toOne y = Sum.inl x' ∧ ∃ s, iterateForward f₁ s x = x'
    | Sum.inr k => ∃ s, iterateForward f₁ s x = rep₁ k
  /-- Roundtrip from `f₂` through `toOne` and `toTwo` stays in the same `f₂`-orbit,
  and internal nodes reach their representative. -/
  round₂ : ∀ y, match toOne y with
    | Sum.inl x => ∃ y', toTwo x = Sum.inl y' ∧ ∃ s, iterateForward f₂ s y = y'
    | Sum.inr k => ∃ s, iterateForward f₂ s y = rep₂ k

private theorem orbitBridge_iter₁ {N₁ N₂ K₁ K₂ : Nat}
    {f₁ : Bijection N₁ N₁} {f₂ : Bijection N₂ N₂}
    (B : OrbitBridge f₁ f₂ K₁ K₂) :
    ∀ (steps : Nat) (x : Fin N₁), match B.toTwo x with
      | Sum.inl y => ∃ y', B.toTwo (iterateForward f₁ steps x) = Sum.inl y' ∧ ∃ s, iterateForward f₂ s y = y'
      | Sum.inr k => B.toTwo (iterateForward f₁ steps x) = Sum.inr k := by
  intro steps
  induction steps with
  | zero =>
      intro x
      cases h : B.toTwo x with
      | inl y => exact ⟨y, h, 0, rfl⟩
      | inr k => exact h
  | succ m ih =>
      intro x
      have hPrev := ih x
      cases hX : B.toTwo x with
      | inl y =>
          rw [hX] at hPrev
          rcases hPrev with ⟨y1, hy1, s1, hs1⟩
          have hStep := B.step₁ (iterateForward f₁ m x)
          rw [hy1] at hStep
          rcases hStep with ⟨y2, hy2, s2, hs2⟩
          refine ⟨y2, ?_, s1 + s2, ?_⟩
          · rw [iterateForward_succ]; exact hy2
          · rw [iterateForward_add, hs1, hs2]
      | inr k =>
          rw [hX] at hPrev
          have hStep := B.step₁ (iterateForward f₁ m x)
          rw [hPrev] at hStep
          rw [iterateForward_succ]
          exact hStep

private def orbitBridge_symm {N₁ N₂ K₁ K₂ : Nat}
    {f₁ : Bijection N₁ N₁} {f₂ : Bijection N₂ N₂}
    (B : OrbitBridge f₁ f₂ K₁ K₂) :
    OrbitBridge f₂ f₁ K₂ K₁ where
  toTwo := B.toOne
  toOne := B.toTwo
  rep₁ := B.rep₂
  rep₂ := B.rep₁
  toTwo_rep₁ := B.toOne_rep₂
  toOne_rep₂ := B.toTwo_rep₁
  step₁ := B.step₂
  step₂ := B.step₁
  round₁ := B.round₂
  round₂ := B.round₁

private theorem orbitBridge_le {N₁ N₂ K₁ K₂ : Nat}
    {f₁ : Bijection N₁ N₁} {f₂ : Bijection N₂ N₂}
    (B : OrbitBridge f₁ f₂ K₁ K₂) :
    orbitCount f₁ + K₂ ≤ orbitCount f₂ + K₁ := by
  let L₁ := canonicalOrbitLabeling f₁
  let L₂ := canonicalOrbitLabeling f₂
  let C₁ := orbitCount f₁
  let C₂ := orbitCount f₂
  let mapIdx (a : Fin (C₁ + K₂)) : Fin (C₂ + K₁) :=
    if h : a.val < C₁ then
      let x := pickRep L₁ ⟨a.val, h⟩
      match B.toTwo x with
      | Sum.inl y => ⟨(L₂.label y).val, by have := (L₂.label y).isLt; omega0⟩
      | Sum.inr k₁ => ⟨C₂ + k₁.val, by have := k₁.isLt; omega0⟩
    else
      let k₂ : Fin K₂ := ⟨a.val - C₁, by have := a.isLt; omega0⟩
      ⟨(L₂.label (B.rep₂ k₂)).val, by have := (L₂.label (B.rep₂ k₂)).isLt; omega0⟩
  have hInj : Function.Injective mapIdx := by
    intro a b hEq
    by_cases ha : a.val < C₁ <;> by_cases hb : b.val < C₁
    · let xa := pickRep L₁ ⟨a.val, ha⟩
      let xb := pickRep L₁ ⟨b.val, hb⟩
      have hSpecA : L₁.label xa = ⟨a.val, ha⟩ := pickRep_spec L₁ ⟨a.val, ha⟩
      have hSpecB : L₁.label xb = ⟨b.val, hb⟩ := pickRep_spec L₁ ⟨b.val, hb⟩
      dsimp only [mapIdx] at hEq
      rw [dite_eq_left ha, dite_eq_left hb] at hEq
      change (match B.toTwo xa with
          | Sum.inl y => (⟨(L₂.label y).val, _⟩ : Fin (C₂ + K₁))
          | Sum.inr k₁ => ⟨C₂ + k₁.val, _⟩) =
        (match B.toTwo xb with
          | Sum.inl y => ⟨(L₂.label y).val, _⟩
          | Sum.inr k₁ => ⟨C₂ + k₁.val, _⟩) at hEq
      cases hTa : B.toTwo xa with
      | inl ya =>
          cases hTb : B.toTwo xb with
          | inl yb =>
              rw [hTa, hTb] at hEq
              have hLabY : L₂.label ya = L₂.label yb := Fin.ext (by have hv := congrArg Fin.val hEq; exact hv)
              rcases L₂.separated ya yb hLabY with ⟨s2, hs2⟩
              have hRa := B.round₁ xa; rw [hTa] at hRa
              have hRb := B.round₁ xb; rw [hTb] at hRb
              rcases hRa with ⟨xa', hOa, sa, hsa⟩
              rcases hRb with ⟨xb', hOb, sb, hsb⟩
              have hIter2 := orbitBridge_iter₁ (orbitBridge_symm B) s2 ya
              change match B.toOne ya with
                | Sum.inl x =>
                    ∃ x', B.toOne (iterateForward f₂ s2 ya) = Sum.inl x' ∧ ∃ s, iterateForward f₁ s x = x'
                | Sum.inr k => B.toOne (iterateForward f₂ s2 ya) = Sum.inr k at hIter2
              rw [hOa, hs2, hOb] at hIter2
              rcases hIter2 with ⟨xMid, hEqMid, sMid, hsMid⟩
              cases hEqMid
              have hSameA : L₁.label xa' = L₁.label xa := by rw [← hsa, orbitLabeling_iterate]
              have hSameB : L₁.label xb' = L₁.label xb := by rw [← hsb, orbitLabeling_iterate]
              have hSameMid : L₁.label xb' = L₁.label xa' := by rw [← hsMid, orbitLabeling_iterate]
              have hLabX : L₁.label xa = L₁.label xb :=
                hSameA.symm.trans (hSameMid.symm.trans hSameB)
              rw [hSpecA, hSpecB] at hLabX
              exact Fin.ext (by have hv := congrArg Fin.val hLabX; exact hv)
          | inr kb =>
              rw [hTa, hTb] at hEq
              have hVal := congrArg Fin.val hEq
              have hLt := (L₂.label ya).isLt
              change (L₂.label ya).val = C₂ + kb.val at hVal
              exact False.elim (by omega0)
      | inr ka =>
          cases hTb : B.toTwo xb with
          | inl yb =>
              rw [hTa, hTb] at hEq
              have hVal := congrArg Fin.val hEq
              have hLt := (L₂.label yb).isLt
              change C₂ + ka.val = (L₂.label yb).val at hVal
              exact False.elim (by omega0)
          | inr kb =>
              rw [hTa, hTb] at hEq
              have hVal := congrArg Fin.val hEq
              change C₂ + ka.val = C₂ + kb.val at hVal
              have hK : ka = kb := Fin.ext (by omega0)
              subst hK
              have hRa := B.round₁ xa; rw [hTa] at hRa
              have hRb := B.round₁ xb; rw [hTb] at hRb
              rcases hRa with ⟨sa, hsa⟩
              rcases hRb with ⟨sb, hsb⟩
              have hLa : L₁.label (B.rep₁ ka) = L₁.label xa := by rw [← hsa, orbitLabeling_iterate]
              have hLb : L₁.label (B.rep₁ ka) = L₁.label xb := by rw [← hsb, orbitLabeling_iterate]
              have hLabX : L₁.label xa = L₁.label xb := hLa.symm.trans hLb
              rw [hSpecA, hSpecB] at hLabX
              exact Fin.ext (by have hv := congrArg Fin.val hLabX; exact hv)
    · let xa := pickRep L₁ ⟨a.val, ha⟩
      let kb : Fin K₂ := ⟨b.val - C₁, by have := b.isLt; omega0⟩
      dsimp only [mapIdx] at hEq
      rw [dite_eq_left ha, dite_eq_right hb] at hEq
      change (match B.toTwo xa with
          | Sum.inl y => (⟨(L₂.label y).val, _⟩ : Fin (C₂ + K₁))
          | Sum.inr k₁ => ⟨C₂ + k₁.val, _⟩) =
        ⟨(L₂.label (B.rep₂ kb)).val, _⟩ at hEq
      cases hTa : B.toTwo xa with
      | inl ya =>
          rw [hTa] at hEq
          have hLabY : L₂.label ya = L₂.label (B.rep₂ kb) := Fin.ext (by have hv := congrArg Fin.val hEq; exact hv)
          rcases L₂.separated ya (B.rep₂ kb) hLabY with ⟨s2, hs2⟩
          have hRa := B.round₁ xa; rw [hTa] at hRa
          rcases hRa with ⟨xa', hOa, _, _⟩
          have hIter2 := orbitBridge_iter₁ (orbitBridge_symm B) s2 ya
          change match B.toOne ya with
            | Sum.inl x =>
                ∃ x', B.toOne (iterateForward f₂ s2 ya) = Sum.inl x' ∧ ∃ s, iterateForward f₁ s x = x'
            | Sum.inr k => B.toOne (iterateForward f₂ s2 ya) = Sum.inr k at hIter2
          rw [hOa, hs2, B.toOne_rep₂ kb] at hIter2
          rcases hIter2 with ⟨_, hContra, _⟩
          cases hContra
      | inr ka =>
          rw [hTa] at hEq
          have hVal := congrArg Fin.val hEq
          have hLt := (L₂.label (B.rep₂ kb)).isLt
          change C₂ + ka.val = (L₂.label (B.rep₂ kb)).val at hVal
          exact False.elim (by omega0)
    · let ka : Fin K₂ := ⟨a.val - C₁, by have := a.isLt; omega0⟩
      let xb := pickRep L₁ ⟨b.val, hb⟩
      dsimp only [mapIdx] at hEq
      rw [dite_eq_right ha, dite_eq_left hb] at hEq
      change (⟨(L₂.label (B.rep₂ ka)).val, _⟩ : Fin (C₂ + K₁)) =
        (match B.toTwo xb with
          | Sum.inl y => ⟨(L₂.label y).val, _⟩
          | Sum.inr k₁ => ⟨C₂ + k₁.val, _⟩) at hEq
      cases hTb : B.toTwo xb with
      | inl yb =>
          rw [hTb] at hEq
          have hLabY : L₂.label yb = L₂.label (B.rep₂ ka) :=
            Fin.ext (by have hv := congrArg Fin.val hEq.symm; exact hv)
          rcases L₂.separated yb (B.rep₂ ka) hLabY with ⟨s2, hs2⟩
          have hRb := B.round₁ xb; rw [hTb] at hRb
          rcases hRb with ⟨xb', hOb, _, _⟩
          have hIter2 := orbitBridge_iter₁ (orbitBridge_symm B) s2 yb
          change match B.toOne yb with
            | Sum.inl x =>
                ∃ x', B.toOne (iterateForward f₂ s2 yb) = Sum.inl x' ∧ ∃ s, iterateForward f₁ s x = x'
            | Sum.inr k => B.toOne (iterateForward f₂ s2 yb) = Sum.inr k at hIter2
          rw [hOb, hs2, B.toOne_rep₂ ka] at hIter2
          rcases hIter2 with ⟨_, hContra, _⟩
          cases hContra
      | inr kb =>
          rw [hTb] at hEq
          have hVal := congrArg Fin.val hEq
          have hLt := (L₂.label (B.rep₂ ka)).isLt
          change (L₂.label (B.rep₂ ka)).val = C₂ + kb.val at hVal
          exact False.elim (by omega0)
    · let ka : Fin K₂ := ⟨a.val - C₁, by have := a.isLt; omega0⟩
      let kb : Fin K₂ := ⟨b.val - C₁, by have := b.isLt; omega0⟩
      dsimp only [mapIdx] at hEq
      rw [dite_eq_right ha, dite_eq_right hb] at hEq
      have hLabY : L₂.label (B.rep₂ ka) = L₂.label (B.rep₂ kb) :=
        Fin.ext (by have hv := congrArg Fin.val hEq; exact hv)
      rcases L₂.separated (B.rep₂ ka) (B.rep₂ kb) hLabY with ⟨s2, hs2⟩
      have hIter2 := orbitBridge_iter₁ (orbitBridge_symm B) s2 (B.rep₂ ka)
      change match B.toOne (B.rep₂ ka) with
        | Sum.inl x =>
            ∃ x', B.toOne (iterateForward f₂ s2 (B.rep₂ ka)) = Sum.inl x' ∧ ∃ s, iterateForward f₁ s x = x'
        | Sum.inr k => B.toOne (iterateForward f₂ s2 (B.rep₂ ka)) = Sum.inr k at hIter2
      rw [B.toOne_rep₂ ka, hs2, B.toOne_rep₂ kb] at hIter2
      dsimp only at hIter2
      have hKEq : kb = ka := Sum.inr.inj hIter2
      have hVal := congrArg Fin.val hKEq
      change b.val - C₁ = a.val - C₁ at hVal
      exact Fin.ext (by omega0)
  exact Cardinality.fin_card_le_of_injective_direct mapIdx hInj

/-- Symmetric orbit-count transfer theorem: any `OrbitBridge f₁ f₂ K₁ K₂` proves
`orbitCount f₁ + K₂ = orbitCount f₂ + K₁`. -/
theorem orbitCount_of_bridge {N₁ N₂ K₁ K₂ : Nat}
    {f₁ : Bijection N₁ N₁} {f₂ : Bijection N₂ N₂}
    (B : OrbitBridge f₁ f₂ K₁ K₂) :
    orbitCount f₁ + K₂ = orbitCount f₂ + K₁ :=
  Nat.le_antisymm (orbitBridge_le B) (orbitBridge_le (orbitBridge_symm B))

end

end Purelib.Topology.Knot.Invariants.KauffmanBracket.Orbits
