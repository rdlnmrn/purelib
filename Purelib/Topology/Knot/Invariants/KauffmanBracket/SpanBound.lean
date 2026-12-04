module

public import Purelib.Polynomial.Laurent.Integer
public import Purelib.Topology.Knot.Diagram.Basic
public import Purelib.Topology.Knot.Invariants.KauffmanBracket.Basic
import Purelib.Data.Fin.Bijection.Basic
import Purelib.Data.Fin.Bijection.Iteration
import Purelib.Data.Fin.Cardinality
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Topology.Knot.Invariants.KauffmanBracket.Orbits

/-!
# Kauffman–Murasugi–Thistlethwaite and Turaev span bounds

Proves single-crossing state-flip bounds (`|Δ stateCircles| ≤ 1`), crossing-graph connectivity
(`CrossingReach`), the Euler/Turaev dual-state circle inequality `s(A) + s(B) ≤ c + 2 k`, and
the sharp Kauffman–Murasugi–Thistlethwaite span bound `span (bracket D) ≤ 4 * D.crossings`
for connected link diagrams.
-/

namespace Purelib.Topology.Knot.Invariants.KauffmanBracket.SpanBound

open Purelib.Data.Fin
open Purelib.Data.Fin.Bijection
open Purelib.Data.Fin.Bijection.Basic
open Purelib.Data.List
open Purelib.Polynomial.Laurent.Integer
open Purelib.Topology.Knot.Braid
open Purelib.Topology.Knot.Diagram.Basic
open Purelib.Topology.Knot.Invariants.KauffmanBracket.Basic
open Purelib.Topology.Knot.Invariants.KauffmanBracket.Orbits

public section

/-! ## Single-crossing flip bounds, dual-state span bound, and Turaev/KMT `4c` theorem -/

/-- Transposition bijection swapping `a` and `b` in `Fin N`. -/
private def swapBij {N : Nat} (a b : Fin N) : Bijection N N where
  forward x := if x = a then b else if x = b then a else x
  backward x := if x = a then b else if x = b then a else x
  backward_forward x := by
    by_cases h1 : x = a
    · rw [h1, ite_eq_left rfl]
      by_cases h2 : b = a
      · rw [ite_eq_left h2]; exact h2
      · rw [ite_eq_right h2, ite_eq_left rfl]
    · rw [ite_eq_right h1]
      by_cases h2 : x = b
      · rw [h2, ite_eq_left rfl, ite_eq_left rfl]
      · rw [ite_eq_right h2, ite_eq_right h1, ite_eq_right h2]
  forward_backward x := by
    by_cases h1 : x = a
    · rw [h1, ite_eq_left rfl]
      by_cases h2 : b = a
      · rw [ite_eq_left h2]; exact h2
      · rw [ite_eq_right h2, ite_eq_left rfl]
    · rw [ite_eq_right h1]
      by_cases h2 : x = b
      · rw [h2, ite_eq_left rfl, ite_eq_left rfl]
      · rw [ite_eq_right h2, ite_eq_right h1, ite_eq_right h2]

private theorem swapBij_self {N : Nat} (a x : Fin N) : (swapBij a a).forward x = x := by
  change (if x = a then a else if x = a then a else x) = x
  by_cases h : x = a
  · rw [ite_eq_left h, h]
  · rw [ite_eq_right h, ite_eq_right h]

private theorem swapBij_invol {N : Nat} (a b x : Fin N) :
    (swapBij a b).forward ((swapBij a b).forward x) = x :=
  (swapBij a b).backward_forward x

private theorem orbitCount_transposition_le {N : Nat} (f : Bijection N N) (a b : Fin N) :
    orbitCount (Bijection.comp (swapBij a b) f) ≤ orbitCount f + 1 := by
  let f' := Bijection.comp (swapBij a b) f
  let L := canonicalOrbitLabeling f
  let L' := canonicalOrbitLabeling f'
  let C := orbitCount f
  let C' := orbitCount f'
  have hIterAgree : ∀ (x : Fin N), L'.label x ≠ L'.label a → L'.label x ≠ L'.label b →
      ∀ m : Nat, iterateForward f' m x = iterateForward f m x := by
    intro x hNa hNb m
    induction m with
    | zero => rfl
    | succ m ih =>
        rw [iterateForward_succ, iterateForward_succ, ih]
        let y := f.forward (iterateForward f m x)
        have hStep : f'.forward (iterateForward f' m x) = (swapBij a b).forward y := by
          rw [ih]; rfl
        have hLabStep : L'.label ((swapBij a b).forward y) = L'.label x := by
          rw [← hStep, ← iterateForward_succ, orbitLabeling_iterate]
        have hyA : y ≠ a := by
          intro hEq
          have hSw : (swapBij a b).forward y = b := by
            rw [hEq]; change (if a = a then b else _) = b; rw [ite_eq_left rfl]
          rw [hSw] at hLabStep
          exact hNb hLabStep.symm
        have hyB : y ≠ b := by
          intro hEq
          have hSw : (swapBij a b).forward y = a := by
            rw [hEq]; change (if b = a then b else if b = b then a else b) = a
            by_cases hba : b = a
            · rw [ite_eq_left hba, hba]
            · rw [ite_eq_right hba, ite_eq_left rfl]
          rw [hSw] at hLabStep
          exact hNa hLabStep.symm
        change (if y = a then b else if y = b then a else y) = y
        rw [ite_eq_right hyA, ite_eq_right hyB]
  let inj (c : Fin C') : Fin (C + 1) :=
    if c = L'.label a then ⟨(L.label a).val, by have := (L.label a).isLt; omega0⟩
    else if c = L'.label b then Fin.last C
    else ⟨(L.label (pickRep L' c)).val, by have := (L.label (pickRep L' c)).isLt; omega0⟩
  have hNotHitA : ∀ c : Fin C', c ≠ L'.label a → c ≠ L'.label b →
      L.label (pickRep L' c) ≠ L.label a := by
    intro c hNa hNb hEq
    rcases L.separated (pickRep L' c) a hEq with ⟨m, hm⟩
    have hNa' : L'.label (pickRep L' c) ≠ L'.label a := by rw [pickRep_spec L' c]; exact hNa
    have hNb' : L'.label (pickRep L' c) ≠ L'.label b := by rw [pickRep_spec L' c]; exact hNb
    have hAg := hIterAgree (pickRep L' c) hNa' hNb' m
    rw [hm] at hAg
    have hL : L'.label a = L'.label (pickRep L' c) := by
      rw [← hAg, orbitLabeling_iterate]
    exact hNa' hL.symm
  have hInj : Function.Injective inj := by
    intro c₁ c₂ hEq
    dsimp only [inj] at hEq
    by_cases h1a : c₁ = L'.label a
    · rw [ite_eq_left h1a] at hEq
      by_cases h2a : c₂ = L'.label a
      · exact h1a.trans h2a.symm
      · rw [ite_eq_right h2a] at hEq
        by_cases h2b : c₂ = L'.label b
        · rw [ite_eq_left h2b] at hEq
          have hV := congrArg Fin.val hEq
          have hLt := (L.label a).isLt
          change (L.label a).val = C at hV
          exact False.elim (by omega0)
        · rw [ite_eq_right h2b] at hEq
          have hV := congrArg Fin.val hEq
          have hLab : L.label (pickRep L' c₂) = L.label a := Fin.ext hV.symm
          exact False.elim (hNotHitA c₂ h2a h2b hLab)
    · rw [ite_eq_right h1a] at hEq
      by_cases h1b : c₁ = L'.label b
      · rw [ite_eq_left h1b] at hEq
        by_cases h2a : c₂ = L'.label a
        · rw [ite_eq_left h2a] at hEq
          have hV := congrArg Fin.val hEq
          have hLt := (L.label a).isLt
          change C = (L.label a).val at hV
          exact False.elim (by omega0)
        · rw [ite_eq_right h2a] at hEq
          by_cases h2b : c₂ = L'.label b
          · exact h1b.trans h2b.symm
          · rw [ite_eq_right h2b] at hEq
            have hV := congrArg Fin.val hEq
            have hLt := (L.label (pickRep L' c₂)).isLt
            change C = (L.label (pickRep L' c₂)).val at hV
            exact False.elim (by omega0)
      · rw [ite_eq_right h1b] at hEq
        by_cases h2a : c₂ = L'.label a
        · rw [ite_eq_left h2a] at hEq
          have hV := congrArg Fin.val hEq
          have hLab : L.label (pickRep L' c₁) = L.label a := Fin.ext hV
          exact False.elim (hNotHitA c₁ h1a h1b hLab)
        · rw [ite_eq_right h2a] at hEq
          by_cases h2b : c₂ = L'.label b
          · rw [ite_eq_left h2b] at hEq
            have hV := congrArg Fin.val hEq
            have hLt := (L.label (pickRep L' c₁)).isLt
            change (L.label (pickRep L' c₁)).val = C at hV
            exact False.elim (by omega0)
          · rw [ite_eq_right h2b] at hEq
            have hV := congrArg Fin.val hEq
            have hLab : L.label (pickRep L' c₁) = L.label (pickRep L' c₂) := Fin.ext hV
            rcases L.separated (pickRep L' c₁) (pickRep L' c₂) hLab with ⟨m, hm⟩
            have h1a' : L'.label (pickRep L' c₁) ≠ L'.label a := by rw [pickRep_spec L' c₁]; exact h1a
            have h1b' : L'.label (pickRep L' c₁) ≠ L'.label b := by rw [pickRep_spec L' c₁]; exact h1b
            have hAg := hIterAgree (pickRep L' c₁) h1a' h1b' m
            rw [hm] at hAg
            have hL : L'.label (pickRep L' c₂) = L'.label (pickRep L' c₁) := by
              rw [← hAg, orbitLabeling_iterate]
            rw [pickRep_spec L' c₁, pickRep_spec L' c₂] at hL
            exact hL.symm
  exact Cardinality.fin_card_le_of_injective_direct inj hInj

/-- Merging two distinct orbits of `f` by composing on the left with `swapBij a b`:
reduces `orbitCount` by `1`, merges the orbits of `a` and `b`, and preserves all
existing same-orbit pairs. -/
private theorem orbitCount_transposition_merge {N : Nat} (f : Bijection N N) (a b : Fin N)
    (hDiff : (canonicalOrbitLabeling f).label a ≠ (canonicalOrbitLabeling f).label b) :
    let f' := Bijection.comp (swapBij a b) f
    orbitCount f' + 1 = orbitCount f ∧
    (∀ x y, (canonicalOrbitLabeling f).label x = (canonicalOrbitLabeling f).label y →
      (canonicalOrbitLabeling f').label x = (canonicalOrbitLabeling f').label y) ∧
    (canonicalOrbitLabeling f').label a = (canonicalOrbitLabeling f').label b := by
  let f' := Bijection.comp (swapBij a b) f
  let L := canonicalOrbitLabeling f
  let C := orbitCount f
  let la := L.label a
  let lb := L.label b
  have hAbNe : a ≠ b := fun h => hDiff (by rw [h])
  have hCLt : 1 < C := by
    have ha := la.isLt
    have hb := lb.isLt
    have hNe : la.val ≠ lb.val := fun h => hDiff (Fin.ext h)
    omega0
  -- Helper: given an f-path of length k from x to target, find a minimal-length f-path
  have hMinPath : ∀ (x target : Fin N) (k : Nat), iterateForward f k x = target →
      ∃ m, iterateForward f m x = target ∧ ∀ j < m, iterateForward f j x ≠ target := by
    intro x target k
    suffices hStrong : ∀ (bound : Nat) (k' : Nat), k' ≤ bound → iterateForward f k' x = target →
        ∃ m, iterateForward f m x = target ∧ ∀ j < m, iterateForward f j x ≠ target from
      hStrong k k (Nat.le_refl k)
    intro bound
    induction bound with
    | zero =>
        intro k' hk' hEq
        have h0 : k' = 0 := by omega0
        subst h0
        exact ⟨0, hEq, fun j hj => False.elim (Nat.not_lt_zero j hj)⟩
    | succ bound ih =>
        intro k' hk' hEq
        let rec findEarlier : (r : Nat) → r ≤ k' →
            (∃ j < r, iterateForward f j x = target) ∨ (∀ j < r, iterateForward f j x ≠ target)
          | 0, _ => Or.inr (fun j hj => False.elim (Nat.not_lt_zero j hj))
          | r + 1, hr =>
              match findEarlier r (Nat.le_of_succ_le hr) with
              | Or.inl ⟨j, hj, hE⟩ => Or.inl ⟨j, Nat.lt_succ_of_lt hj, hE⟩
              | Or.inr hNone =>
                  if hR : iterateForward f r x = target then
                    Or.inl ⟨r, Nat.lt_succ_self r, hR⟩
                  else
                    Or.inr (fun j hj => by
                      by_cases hje : j = r
                      · rw [hje]; exact hR
                      · exact hNone j (by omega0))
        rcases findEarlier k' (Nat.le_refl k') with ⟨j, hj, hE⟩ | hNone
        · exact ih j (by omega0) hE
        · exact ⟨k', hEq, hNone⟩
  -- Helper: f-iterates agree with f'-iterates as long as no intermediate point hits f⁻¹(a) or f⁻¹(b)
  have hAgreePrefix : ∀ (x : Fin N) (m : Nat),
      (∀ j < m, f.forward (iterateForward f j x) ≠ a ∧ f.forward (iterateForward f j x) ≠ b) →
      iterateForward f' m x = iterateForward f m x := by
    intro x m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
        intro hAvoid
        have hPrev := ih (fun j hj => hAvoid j (Nat.lt_succ_of_lt hj))
        rw [iterateForward_succ, iterateForward_succ, hPrev]
        have ⟨hNa, hNb⟩ := hAvoid m (Nat.lt_succ_self m)
        change (if f.forward (iterateForward f m x) = a then b
          else if f.forward (iterateForward f m x) = b then a
          else f.forward (iterateForward f m x)) = f.forward (iterateForward f m x)
        rw [ite_eq_right hNa, ite_eq_right hNb]
  -- Helper: any x in O_a reaches b under f'
  have hReachFromA : ∀ x : Fin N, L.label x = la → ∃ s, iterateForward f' s x = b := by
    intro x hx
    have hLabBwd : L.label (f.backward a) = la := by
      have h1 := L.preserved (f.backward a)
      rw [f.forward_backward] at h1
      exact h1.symm
    rcases L.separated x (f.backward a) (hx.trans hLabBwd.symm) with ⟨k, hk⟩
    rcases hMinPath x (f.backward a) k hk with ⟨m, hm, hMin⟩
    have hAg := hAgreePrefix x m (fun j hj => by
      constructor
      · intro hEq
        have hB := congrArg f.backward hEq
        rw [f.backward_forward] at hB
        exact hMin j hj hB
      · intro hEq
        have hL : L.label (f.forward (iterateForward f j x)) = la := by
          rw [L.preserved, orbitLabeling_iterate, hx]
        rw [hEq] at hL
        exact hDiff hL.symm)
    refine ⟨m + 1, ?_⟩
    rw [iterateForward_succ, hAg, hm]
    change (swapBij a b).forward (f.forward (f.backward a)) = b
    rw [f.forward_backward]
    change (if a = a then b else _) = b
    rw [ite_eq_left rfl]
  -- Helper: any x in O_b reaches a under f'
  have hReachFromB : ∀ x : Fin N, L.label x = lb → ∃ s, iterateForward f' s x = a := by
    intro x hx
    have hLabBwd : L.label (f.backward b) = lb := by
      have h1 := L.preserved (f.backward b)
      rw [f.forward_backward] at h1
      exact h1.symm
    rcases L.separated x (f.backward b) (hx.trans hLabBwd.symm) with ⟨k, hk⟩
    rcases hMinPath x (f.backward b) k hk with ⟨m, hm, hMin⟩
    have hAg := hAgreePrefix x m (fun j hj => by
      constructor
      · intro hEq
        have hL : L.label (f.forward (iterateForward f j x)) = lb := by
          rw [L.preserved, orbitLabeling_iterate, hx]
        rw [hEq] at hL
        exact hDiff hL
      · intro hEq
        have hB := congrArg f.backward hEq
        rw [f.backward_forward] at hB
        exact hMin j hj hB)
    refine ⟨m + 1, ?_⟩
    rw [iterateForward_succ, hAg, hm]
    change (swapBij a b).forward (f.forward (f.backward b)) = a
    rw [f.forward_backward]
    change (if b = a then b else if b = b then a else b) = a
    rw [ite_eq_right hAbNe.symm, ite_eq_left rfl]
  -- Helper: a reaches any y in O_a under f'
  have hAReaches : ∀ y : Fin N, L.label y = la → ∃ s, iterateForward f' s a = y := by
    intro y hy
    rcases L.separated a y hy.symm with ⟨k, hk⟩
    rcases hMinPath a y k hk with ⟨m, hm, hMin⟩
    have hAg := hAgreePrefix a m (fun j hj => by
      constructor
      · intro hEq
        have hLoop : iterateForward f (j + 1) a = a := by
          rw [iterateForward_succ]; exact hEq
        have hShorter : iterateForward f (m - (j + 1)) a = y := by
          have hSplit : m = (j + 1) + (m - (j + 1)) := by omega0
          rw [hSplit, iterateForward_add, hLoop] at hm
          exact hm
        exact hMin (m - (j + 1)) (by omega0) hShorter
      · intro hEq
        have hL : L.label (f.forward (iterateForward f j a)) = la := by
          rw [L.preserved, orbitLabeling_iterate]
        rw [hEq] at hL
        exact hDiff hL.symm)
    exact ⟨m, hAg.trans hm⟩
  -- Helper: b reaches any y in O_b under f'
  have hBReaches : ∀ y : Fin N, L.label y = lb → ∃ s, iterateForward f' s b = y := by
    intro y hy
    rcases L.separated b y hy.symm with ⟨k, hk⟩
    rcases hMinPath b y k hk with ⟨m, hm, hMin⟩
    have hAg := hAgreePrefix b m (fun j hj => by
      constructor
      · intro hEq
        have hL : L.label (f.forward (iterateForward f j b)) = lb := by
          rw [L.preserved, orbitLabeling_iterate]
        rw [hEq] at hL
        exact hDiff hL
      · intro hEq
        have hLoop : iterateForward f (j + 1) b = b := by
          rw [iterateForward_succ]; exact hEq
        have hShorter : iterateForward f (m - (j + 1)) b = y := by
          have hSplit : m = (j + 1) + (m - (j + 1)) := by omega0
          rw [hSplit, iterateForward_add, hLoop] at hm
          exact hm
        exact hMin (m - (j + 1)) (by omega0) hShorter)
    exact ⟨m, hAg.trans hm⟩
  -- Helper: any x, y in O_a ∪ O_b reach each other under f'
  have hMergeReach : ∀ x y : Fin N,
      (L.label x = la ∨ L.label x = lb) → (L.label y = la ∨ L.label y = lb) →
      ∃ s, iterateForward f' s x = y := by
    intro x y hx hy
    rcases hx with hxA | hxB <;> rcases hy with hyA | hyB
    · rcases hReachFromA x hxA with ⟨s1, hs1⟩
      rcases hReachFromB b rfl with ⟨s2, hs2⟩
      rcases hAReaches y hyA with ⟨s3, hs3⟩
      exact ⟨s1 + s2 + s3, by rw [iterateForward_add, iterateForward_add, hs1, hs2, hs3]⟩
    · rcases hReachFromA x hxA with ⟨s1, hs1⟩
      rcases hBReaches y hyB with ⟨s2, hs2⟩
      exact ⟨s1 + s2, by rw [iterateForward_add, hs1, hs2]⟩
    · rcases hReachFromB x hxB with ⟨s1, hs1⟩
      rcases hAReaches y hyA with ⟨s2, hs2⟩
      exact ⟨s1 + s2, by rw [iterateForward_add, hs1, hs2]⟩
    · rcases hReachFromB x hxB with ⟨s1, hs1⟩
      rcases hReachFromA a rfl with ⟨s2, hs2⟩
      rcases hBReaches y hyB with ⟨s3, hs3⟩
      exact ⟨s1 + s2 + s3, by rw [iterateForward_add, iterateForward_add, hs1, hs2, hs3]⟩
  -- Collapse Fin C → Fin (C - 1) merging lb into la
  let dropB (c : Fin C) : Fin (C - 1) :=
    if hLt : c.val < lb.val then ⟨c.val, by have := lb.isLt; omega0⟩
    else ⟨c.val - 1, by have := c.isLt; omega0⟩
  let collapse (c : Fin C) : Fin (C - 1) :=
    if c = lb then dropB la else dropB c
  have hDropInj : ∀ c₁ c₂ : Fin C, c₁ ≠ lb → c₂ ≠ lb → dropB c₁ = dropB c₂ → c₁ = c₂ := by
    intro c₁ c₂ h1 h2 hEq
    have hNe1 : c₁.val ≠ lb.val := fun h => h1 (Fin.ext h)
    have hNe2 : c₂.val ≠ lb.val := fun h => h2 (Fin.ext h)
    dsimp only [dropB] at hEq
    by_cases hLt1 : c₁.val < lb.val <;> by_cases hLt2 : c₂.val < lb.val
    · rw [dite_eq_left hLt1, dite_eq_left hLt2] at hEq
      have hV := congrArg Fin.val hEq; exact Fin.ext hV
    · rw [dite_eq_left hLt1, dite_eq_right hLt2] at hEq
      have hV := congrArg Fin.val hEq; change c₁.val = c₂.val - 1 at hV
      exact False.elim (by omega0)
    · rw [dite_eq_right hLt1, dite_eq_left hLt2] at hEq
      have hV := congrArg Fin.val hEq; change c₁.val - 1 = c₂.val at hV
      exact False.elim (by omega0)
    · rw [dite_eq_right hLt1, dite_eq_right hLt2] at hEq
      have hV := congrArg Fin.val hEq; change c₁.val - 1 = c₂.val - 1 at hV
      exact Fin.ext (by omega0)
  have hCollapseEq : ∀ c₁ c₂ : Fin C, collapse c₁ = collapse c₂ →
      c₁ = c₂ ∨ ((c₁ = la ∨ c₁ = lb) ∧ (c₂ = la ∨ c₂ = lb)) := by
    intro c₁ c₂ hEq
    dsimp only [collapse] at hEq
    by_cases h1 : c₁ = lb <;> by_cases h2 : c₂ = lb
    · exact Or.inl (h1.trans h2.symm)
    · rw [ite_eq_left h1, ite_eq_right h2] at hEq
      have hLa : la = c₂ := hDropInj la c₂ hDiff h2 hEq
      exact Or.inr ⟨Or.inr h1, Or.inl hLa.symm⟩
    · rw [ite_eq_right h1, ite_eq_left h2] at hEq
      have hLa : c₁ = la := hDropInj c₁ la h1 hDiff hEq
      exact Or.inr ⟨Or.inl hLa, Or.inr h2⟩
    · rw [ite_eq_right h1, ite_eq_right h2] at hEq
      exact Or.inl (hDropInj c₁ c₂ h1 h2 hEq)
  let L' : OrbitLabeling f' (C - 1) :=
    { label := fun x => collapse (L.label x)
      preserved := fun x => by
        change collapse (L.label ((swapBij a b).forward (f.forward x))) = collapse (L.label x)
        by_cases hfa : f.forward x = a
        · have hSw : (swapBij a b).forward (f.forward x) = b := by
            rw [hfa]; change (if a = a then b else _) = b; rw [ite_eq_left rfl]
          have hLx : L.label x = la := by rw [← L.preserved x, hfa]
          rw [hSw, hLx]
          dsimp only [collapse]
          rw [ite_eq_left rfl, ite_eq_right hDiff]
        · by_cases hfb : f.forward x = b
          · have hSw : (swapBij a b).forward (f.forward x) = a := by
              rw [hfb]; change (if b = a then b else if b = b then a else b) = a
              rw [ite_eq_right hAbNe.symm, ite_eq_left rfl]
            have hLx : L.label x = lb := by rw [← L.preserved x, hfb]
            rw [hSw, hLx]
            dsimp only [collapse]
            rw [ite_eq_right hDiff, ite_eq_left rfl]
          · have hSw : (swapBij a b).forward (f.forward x) = f.forward x := by
              change (if f.forward x = a then b else if f.forward x = b then a else f.forward x) = f.forward x
              rw [ite_eq_right hfa, ite_eq_right hfb]
            rw [hSw, L.preserved x]
      represented := fun d => by
        by_cases hd : d.val < lb.val
        · let c0 : Fin C := ⟨d.val, by have := d.isLt; omega0⟩
          have hc0Ne : c0 ≠ lb := fun h => by
            have hV := congrArg Fin.val h; change d.val = lb.val at hV; omega0
          refine ⟨pickRep L c0, ?_⟩
          rw [pickRep_spec L c0]
          dsimp only [collapse]
          rw [ite_eq_right hc0Ne]
          dsimp only [dropB]
          rw [dite_eq_left hd]
        · let c0 : Fin C := ⟨d.val + 1, by have := d.isLt; omega0⟩
          have hc0Ne : c0 ≠ lb := fun h => by
            have hV := congrArg Fin.val h; change d.val + 1 = lb.val at hV; omega0
          refine ⟨pickRep L c0, ?_⟩
          rw [pickRep_spec L c0]
          dsimp only [collapse]
          rw [ite_eq_right hc0Ne]
          dsimp only [dropB]
          rw [dite_eq_right (by omega0 : ¬(d.val + 1 < lb.val))]
          exact Fin.ext (by change d.val + 1 - 1 = d.val; omega0)
      separated := fun x y hEq => by
        rcases hCollapseEq (L.label x) (L.label y) hEq with hSame | ⟨hx, hy⟩
        · by_cases hIn : L.label x = la ∨ L.label x = lb
          · exact hMergeReach x y hIn (by rw [← hSame]; exact hIn)
          · rcases L.separated x y hSame with ⟨k, hk⟩
            have hAg := hAgreePrefix x k (fun j _ => by
              constructor
              · intro hFa
                have hL : L.label (f.forward (iterateForward f j x)) = L.label x := by
                  rw [L.preserved, orbitLabeling_iterate]
                rw [hFa] at hL
                exact hIn (Or.inl hL.symm)
              · intro hFb
                have hL : L.label (f.forward (iterateForward f j x)) = L.label x := by
                  rw [L.preserved, orbitLabeling_iterate]
                rw [hFb] at hL
                exact hIn (Or.inr hL.symm))
            exact ⟨k, hAg.trans hk⟩
        · exact hMergeReach x y hx hy }
  have hCount : orbitCount f' = C - 1 := (orbitCount_eq_of_labeling L').symm
  refine ⟨by change orbitCount f' + 1 = C; omega0, fun x y hxy => ?_, ?_⟩
  · have hEq' : L'.label x = L'.label y := congrArg collapse hxy
    rcases L'.separated x y hEq' with ⟨s, hs⟩
    exact (orbitLabeling_iterate (canonicalOrbitLabeling f') s x).symm.trans (by rw [hs])
  · rcases hMergeReach a b (Or.inl rfl) (Or.inr rfl) with ⟨s, hs⟩
    exact (orbitLabeling_iterate (canonicalOrbitLabeling f') s a).symm.trans (by rw [hs])

/-- Flipping a single crossing `k` in a smoothing state `s`. -/
@[expose] def flipState {n : Nat} (s : Fin n → Bool) (k : Fin n) (i : Fin n) : Bool :=
  if i = k then !(s i) else s i

private theorem smoothOffset_flip (oriented : Bool) (r : Nat) (hr : r < 4) :
    smoothOffset (!oriented) r =
      let y := smoothOffset oriented r
      if y = 0 then 1 else if y = 1 then 0 else if y = 2 then 3 else 2 := by
  cases oriented <;> (
    match r, hr with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | r + 4, hr => exact False.elim (by omega0))

private theorem fin_ne_4c {N : Nat} {a b : Fin N} {c1 r1 c2 r2 : Nat}
    (ha : a.val = 4 * c1 + r1) (hb : b.val = 4 * c2 + r2)
    (h1 : r1 < 4) (h2 : r2 < 4) (hNe : c1 ≠ c2 ∨ r1 ≠ r2) : a ≠ b := by
  intro hEq
  have hv : a.val = b.val := congrArg Fin.val hEq
  rw [ha, hb] at hv
  rcases hNe with hC | hR
  · exact hC (by omega0)
  · exact hR (by omega0)

/-- Factoring `stateStep D (flipState s k)` as two disjoint transpositions composed with
`stateStep D s`: `(4k, 4k+1) ∘ (4k+2, 4k+3) ∘ stateStep D s`. -/
private theorem stateStep_flip_eq (D : LinkDiagram) (s : Fin D.crossings → Bool)
    (k : Fin D.crossings) (h : Fin (4 * D.crossings)) :
    (stateStep D (flipState s k)).forward h =
      (Bijection.comp
        (swapBij ⟨4 * k.val + 0, by have := k.isLt; omega0⟩
                 ⟨4 * k.val + 1, by have := k.isLt; omega0⟩)
        (Bijection.comp
          (swapBij ⟨4 * k.val + 2, by have := k.isLt; omega0⟩
                   ⟨4 * k.val + 3, by have := k.isLt; omega0⟩)
          (stateStep D s))).forward h := by
  let h0 : Fin (4 * D.crossings) := ⟨4 * k.val + 0, by have := k.isLt; omega0⟩
  let h1 : Fin (4 * D.crossings) := ⟨4 * k.val + 1, by have := k.isLt; omega0⟩
  let h2 : Fin (4 * D.crossings) := ⟨4 * k.val + 2, by have := k.isLt; omega0⟩
  let h3 : Fin (4 * D.crossings) := ⟨4 * k.val + 3, by have := k.isLt; omega0⟩
  let e := edgeInvFwd D h
  let c : Fin D.crossings := ⟨e.val / 4, by have := e.isLt; omega0⟩
  let r := e.val % 4
  have hr : r < 4 := by omega0
  have heSub : e = ⟨4 * c.val + r, by have := c.isLt; omega0⟩ :=
    Fin.ext (by change e.val = 4 * (e.val / 4) + e.val % 4; omega0)
  change smoothInvFwd D (flipState s k) e =
    (swapBij h0 h1).forward ((swapBij h2 h3).forward (smoothInvFwd D s e))
  rw [heSub]
  let y := smoothInvFwd D s ⟨4 * c.val + r, by have := c.isLt; omega0⟩
  have hyVal : y.val = 4 * c.val + smoothOffset (isOrientedSmoothing (D.signs c) (s c)) r :=
    smoothInvFwd_eval D s c r hr
  have hOffLt : smoothOffset (isOrientedSmoothing (D.signs c) (s c)) r < 4 :=
    smoothOffset_lt _ r
  by_cases hck : c = k
  · subst hck
    have hFlipOri : isOrientedSmoothing (D.signs c) (flipState s c c) =
        !(isOrientedSmoothing (D.signs c) (s c)) := by
      unfold flipState
      rw [ite_eq_left rfl]
      cases D.signs c <;> cases s c <;> rfl
    apply Fin.ext
    rw [smoothInvFwd_eval D (flipState s c) c r hr, hFlipOri,
        smoothOffset_flip (isOrientedSmoothing (D.signs c) (s c)) r hr]
    generalize smoothOffset (isOrientedSmoothing (D.signs c) (s c)) r = o at hyVal hOffLt ⊢
    match o, hOffLt with
    | 0, _ =>
        have hY0 : y = h0 := Fin.ext hyVal
        have hNe2 : y ≠ h2 := fin_ne_4c hyVal rfl (by decide) (by decide) (Or.inr (by decide))
        have hNe3 : y ≠ h3 := fin_ne_4c hyVal rfl (by decide) (by decide) (Or.inr (by decide))
        change 4 * c.val + 1 = ((swapBij h0 h1).forward ((swapBij h2 h3).forward y)).val
        have hS1 : (swapBij h2 h3).forward y = y := by
          change (if y = h2 then h3 else if y = h3 then h2 else y) = y
          rw [ite_eq_right hNe2, ite_eq_right hNe3]
        rw [hS1, hY0]; change 4 * c.val + 1 = (if h0 = h0 then h1 else _).val
        rw [ite_eq_left rfl]
    | 1, _ =>
        have hY1 : y = h1 := Fin.ext hyVal
        have hNe0 : h1 ≠ h0 := fin_ne_4c rfl rfl (by decide) (by decide) (Or.inr (by decide))
        have hNe2 : y ≠ h2 := fin_ne_4c hyVal rfl (by decide) (by decide) (Or.inr (by decide))
        have hNe3 : y ≠ h3 := fin_ne_4c hyVal rfl (by decide) (by decide) (Or.inr (by decide))
        change 4 * c.val + 0 = ((swapBij h0 h1).forward ((swapBij h2 h3).forward y)).val
        have hS1 : (swapBij h2 h3).forward y = y := by
          change (if y = h2 then h3 else if y = h3 then h2 else y) = y
          rw [ite_eq_right hNe2, ite_eq_right hNe3]
        rw [hS1, hY1]; change 4 * c.val + 0 = (if h1 = h0 then h1 else if h1 = h1 then h0 else h1).val
        rw [ite_eq_right hNe0, ite_eq_left rfl]
    | 2, _ =>
        have hY2 : y = h2 := Fin.ext hyVal
        have hNe0 : h3 ≠ h0 := fin_ne_4c rfl rfl (by decide) (by decide) (Or.inr (by decide))
        have hNe1 : h3 ≠ h1 := fin_ne_4c rfl rfl (by decide) (by decide) (Or.inr (by decide))
        change 4 * c.val + 3 = ((swapBij h0 h1).forward ((swapBij h2 h3).forward y)).val
        have hS1 : (swapBij h2 h3).forward y = h3 := by
          rw [hY2]; change (if h2 = h2 then h3 else _) = h3; rw [ite_eq_left rfl]
        rw [hS1]; change 4 * c.val + 3 = (if h3 = h0 then h1 else if h3 = h1 then h0 else h3).val
        rw [ite_eq_right hNe0, ite_eq_right hNe1]
    | 3, _ =>
        have hY3 : y = h3 := Fin.ext hyVal
        have hNe2 : h3 ≠ h2 := fin_ne_4c rfl rfl (by decide) (by decide) (Or.inr (by decide))
        have hNe0 : h2 ≠ h0 := fin_ne_4c rfl rfl (by decide) (by decide) (Or.inr (by decide))
        have hNe1 : h2 ≠ h1 := fin_ne_4c rfl rfl (by decide) (by decide) (Or.inr (by decide))
        change 4 * c.val + 2 = ((swapBij h0 h1).forward ((swapBij h2 h3).forward y)).val
        have hS1 : (swapBij h2 h3).forward y = h2 := by
          rw [hY3]; change (if h3 = h2 then h3 else if h3 = h3 then h2 else h3) = h2
          rw [ite_eq_right hNe2, ite_eq_left rfl]
        rw [hS1]; change 4 * c.val + 2 = (if h2 = h0 then h1 else if h2 = h1 then h0 else h2).val
        rw [ite_eq_right hNe0, ite_eq_right hNe1]
    | _ + 4, ho => exact False.elim (by omega0)
  · have hValNe : c.val ≠ k.val := fun h => hck (Fin.ext h)
    have hFlipOther : flipState s k c = s c := ite_eq_right hck
    have hNe0 : y ≠ h0 := fin_ne_4c hyVal rfl hOffLt (by decide) (Or.inl hValNe)
    have hNe1 : y ≠ h1 := fin_ne_4c hyVal rfl hOffLt (by decide) (Or.inl hValNe)
    have hNe2 : y ≠ h2 := fin_ne_4c hyVal rfl hOffLt (by decide) (Or.inl hValNe)
    have hNe3 : y ≠ h3 := fin_ne_4c hyVal rfl hOffLt (by decide) (Or.inl hValNe)
    have hS1 : (swapBij h2 h3).forward y = y := by
      change (if y = h2 then h3 else if y = h3 then h2 else y) = y
      rw [ite_eq_right hNe2, ite_eq_right hNe3]
    have hS2 : (swapBij h0 h1).forward y = y := by
      change (if y = h0 then h1 else if y = h1 then h0 else y) = y
      rw [ite_eq_right hNe0, ite_eq_right hNe1]
    rw [hS1, hS2]
    apply Fin.ext
    rw [smoothInvFwd_eval D (flipState s k) c r hr, hyVal, hFlipOther]

/-- Flipping a single crossing `k` in a smoothing state `s` changes `stateCircles` by at most `1`. -/
theorem stateCircles_flip_diff (D : LinkDiagram) (s : Fin D.crossings → Bool)
    (k : Fin D.crossings) :
    stateCircles D s ≤ stateCircles D (flipState s k) + 1 ∧
      stateCircles D (flipState s k) ≤ stateCircles D s + 1 := by
  have hOneDir : ∀ t : Fin D.crossings → Bool,
      stateCircles D (flipState t k) ≤ stateCircles D t + 1 := by
    intro t
    let h0 : Fin (4 * D.crossings) := ⟨4 * k.val + 0, by have := k.isLt; omega0⟩
    let h1 : Fin (4 * D.crossings) := ⟨4 * k.val + 1, by have := k.isLt; omega0⟩
    let h2 : Fin (4 * D.crossings) := ⟨4 * k.val + 2, by have := k.isLt; omega0⟩
    let h3 : Fin (4 * D.crossings) := ⟨4 * k.val + 3, by have := k.isLt; omega0⟩
    have hEq : orbitCount (stateStep D (flipState t k)) =
        orbitCount (Bijection.comp (swapBij h0 h1) (Bijection.comp (swapBij h2 h3) (stateStep D t))) :=
      orbitCount_same (stateStep_flip_eq D t k)
    have hLe1 := orbitCount_transposition_le
      (Bijection.comp (swapBij h2 h3) (stateStep D t)) h0 h1
    have hLe2 := orbitCount_transposition_le (stateStep D t) h2 h3
    have hT1 := two_mul_stateCircles D t
    have hT2 := two_mul_stateCircles D (flipState t k)
    omega0
  have hInv : ∀ i, flipState (flipState s k) k i = s i := fun i => by
    unfold flipState
    by_cases h : i = k
    · rw [ite_eq_left h, ite_eq_left h]; cases s i <;> rfl
    · rw [ite_eq_right h, ite_eq_right h]
  have hBack := hOneDir (flipState s k)
  rw [stateCircles_congr D hInv] at hBack
  exact ⟨hBack, hOneDir s⟩

/-- The all-`A` (`false`) smoothing state of a planar link diagram. -/
@[expose] def allAState (D : LinkDiagram) : Fin D.crossings → Bool := fun _ => false

/-- The all-`B` (`true`) smoothing state of a planar link diagram. -/
@[expose] def allBState (D : LinkDiagram) : Fin D.crossings → Bool := fun _ => true

/-- Number of `true` (`B`-smoothed) crossings in a smoothing state `s : Fin n → Bool`. -/
@[expose] def countTrue : (n : Nat) → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, s => countTrue n (fun i => s i.castSucc) + if s (Fin.last n) then 1 else 0

/-- Number of `false` (`A`-smoothed) crossings in a smoothing state `s : Fin n → Bool`. -/
@[expose] def countFalse (n : Nat) (s : Fin n → Bool) : Nat :=
  n - countTrue n s

private theorem countTrue_congr :
    ∀ {n : Nat} {s₁ s₂ : Fin n → Bool}, (∀ i, s₁ i = s₂ i) → countTrue n s₁ = countTrue n s₂
  | 0, _, _, _ => rfl
  | n + 1, _, _, h => by
      change countTrue n _ + _ = countTrue n _ + _
      rw [countTrue_congr (fun i => h i.castSucc), h (Fin.last n)]

private theorem countTrue_le : ∀ {n : Nat} (s : Fin n → Bool), countTrue n s ≤ n
  | 0, _ => Nat.le_refl 0
  | n + 1, s => by
      have ih := countTrue_le (fun i : Fin n => s i.castSucc)
      change countTrue n (fun i => s i.castSucc) + (if s (Fin.last n) then 1 else 0) ≤ n + 1
      cases s (Fin.last n) with
      | false => change countTrue n _ + 0 ≤ n + 1; omega0
      | true => change countTrue n _ + 1 ≤ n + 1; omega0

private theorem countTrue_allA : ∀ n : Nat, countTrue n (fun _ => false) = 0
  | 0 => rfl
  | n + 1 => by
      change countTrue n (fun _ => false) + 0 = 0
      rw [countTrue_allA n]

private theorem countTrue_allB : ∀ n : Nat, countTrue n (fun _ => true) = n
  | 0 => rfl
  | n + 1 => by
      change countTrue n (fun _ => true) + 1 = n + 1
      rw [countTrue_allB n]

private theorem countTrue_flip_true :
    ∀ {n : Nat} (s : Fin n → Bool) (k : Fin n), s k = true →
      countTrue n (flipState s k) + 1 = countTrue n s
  | 0, _, k, _ => False.elim (Nat.not_lt_zero k.val k.isLt)
  | n + 1, s, k, hk => by
      by_cases hLt : k.val < n
      · let k' : Fin n := ⟨k.val, hLt⟩
        have hk' : s k'.castSucc = true := hk
        have hLastNe : Fin.last n ≠ k := fun h => by
          have hv := congrArg Fin.val h; change n = k.val at hv; omega0
        have hLast : flipState s k (Fin.last n) = s (Fin.last n) := ite_eq_right hLastNe
        have hPref : countTrue n (fun i => flipState s k i.castSucc) =
            countTrue n (flipState (fun i => s i.castSucc) k') :=
          countTrue_congr (fun i => by
            unfold flipState
            by_cases hi : i = k'
            · have hi2 : i.castSucc = k := Fin.ext (by have hv := congrArg Fin.val hi; exact hv)
              rw [ite_eq_left hi2, ite_eq_left hi]
            · have hi2 : i.castSucc ≠ k := fun h => hi (Fin.ext (by have hv := congrArg Fin.val h; exact hv))
              rw [ite_eq_right hi2, ite_eq_right hi])
        have ih := countTrue_flip_true (fun i : Fin n => s i.castSucc) k' hk'
        change countTrue n (fun i => flipState s k i.castSucc) +
            (if flipState s k (Fin.last n) then 1 else 0) + 1 =
          countTrue n (fun i => s i.castSucc) + (if s (Fin.last n) then 1 else 0)
        rw [hPref, hLast]
        omega0
      · have hkLast : k = Fin.last n := Fin.ext (by have := k.isLt; change k.val = n; omega0)
        subst hkLast
        have hPref : countTrue n (fun i => flipState s (Fin.last n) i.castSucc) =
            countTrue n (fun i => s i.castSucc) :=
          countTrue_congr (fun i => by
            unfold flipState
            have hNe : i.castSucc ≠ Fin.last n := fun h => by
              have hv := congrArg Fin.val h; have := i.isLt; change i.val = n at hv; omega0
            rw [ite_eq_right hNe])
        have hLast : flipState s (Fin.last n) (Fin.last n) = false := by
          unfold flipState; rw [ite_eq_left rfl, hk]; rfl
        change countTrue n (fun i => flipState s (Fin.last n) i.castSucc) +
            (if flipState s (Fin.last n) (Fin.last n) then 1 else 0) + 1 =
          countTrue n (fun i => s i.castSucc) + (if s (Fin.last n) then 1 else 0)
        rw [hPref, hLast, hk]
        change countTrue n (fun i => s i.castSucc) + 0 + 1 = countTrue n (fun i => s i.castSucc) + 1
        omega0

private theorem countTrue_flip_false {n : Nat} (s : Fin n → Bool) (k : Fin n) (hk : s k = false) :
    countTrue n (flipState s k) = countTrue n s + 1 := by
  have hk' : flipState s k k = true := by unfold flipState; rw [ite_eq_left rfl, hk]; rfl
  have h1 := countTrue_flip_true (flipState s k) k hk'
  have hInv : ∀ i, flipState (flipState s k) k i = s i := fun i => by
    unfold flipState
    by_cases h : i = k
    · rw [ite_eq_left h, ite_eq_left h]; cases s i <;> rfl
    · rw [ite_eq_right h, ite_eq_right h]
  rw [countTrue_congr hInv] at h1
  exact h1.symm

private theorem exists_true_of_countTrue_pos :
    ∀ {n : Nat} (s : Fin n → Bool), 0 < countTrue n s → ∃ k : Fin n, s k = true
  | 0, _, h => False.elim (Nat.not_lt_zero 0 h)
  | n + 1, s, h => by
      cases hLast : s (Fin.last n) with
      | true => exact ⟨Fin.last n, hLast⟩
      | false =>
          change 0 < countTrue n (fun i => s i.castSucc) + (if s (Fin.last n) then 1 else 0) at h
          rw [hLast] at h
          have hPos : 0 < countTrue n (fun i => s i.castSucc) := by
            change 0 < countTrue n (fun i => s i.castSucc) + 0 at h; omega0
          rcases exists_true_of_countTrue_pos (fun i => s i.castSucc) hPos with ⟨k, hk⟩
          exact ⟨k.castSucc, hk⟩

private theorem exists_false_of_countTrue_lt :
    ∀ {n : Nat} (s : Fin n → Bool), countTrue n s < n → ∃ k : Fin n, s k = false
  | 0, _, h => False.elim (Nat.not_lt_zero 0 h)
  | n + 1, s, h => by
      cases hLast : s (Fin.last n) with
      | false => exact ⟨Fin.last n, hLast⟩
      | true =>
          change countTrue n (fun i => s i.castSucc) + (if s (Fin.last n) then 1 else 0) < n + 1 at h
          rw [hLast] at h
          have hLt : countTrue n (fun i => s i.castSucc) < n := by
            change countTrue n (fun i => s i.castSucc) + 1 < n + 1 at h; omega0
          rcases exists_false_of_countTrue_lt (fun i => s i.castSucc) hLt with ⟨k, hk⟩
          exact ⟨k.castSucc, hk⟩

/-- Exact relation `stateExp n s = n - 2 * countTrue n s`. -/
theorem stateExp_eq_sub_two_countTrue :
    ∀ {n : Nat} (s : Fin n → Bool),
      stateExp n s = Int.ofNat n - 2 * Int.ofNat (countTrue n s)
  | 0, _ => rfl
  | n + 1, s => by
      have ih := stateExp_eq_sub_two_countTrue (fun i : Fin n => s i.castSucc)
      change stateExp n (fun i => s i.castSucc) + (if s (Fin.last n) then -1 else 1) =
        Int.ofNat (n + 1) - 2 * Int.ofNat (countTrue n (fun i => s i.castSucc) +
          if s (Fin.last n) then 1 else 0)
      rw [ih]
      cases s (Fin.last n) with
      | false =>
          change ((n : Int) - 2 * (countTrue n (fun i => s i.castSucc) : Int)) + 1 =
            ((n + 1 : Nat) : Int) - 2 * ((countTrue n (fun i => s i.castSucc) + 0 : Nat) : Int)
          omega0
      | true =>
          change ((n : Int) - 2 * (countTrue n (fun i => s i.castSucc) : Int)) + (-1) =
            ((n + 1 : Nat) : Int) - 2 * ((countTrue n (fun i => s i.castSucc) + 1 : Nat) : Int)
          omega0

/-- Hamming-distance upper bound from the all-`A` state:
`stateCircles D s ≤ stateCircles D (allAState D) + countTrue D.crossings s`. -/
theorem stateCircles_le_allA_add (D : LinkDiagram) (s : Fin D.crossings → Bool) :
    stateCircles D s ≤ stateCircles D (allAState D) + countTrue D.crossings s := by
  suffices ∀ (m : Nat) (t : Fin D.crossings → Bool), countTrue D.crossings t = m →
      stateCircles D t ≤ stateCircles D (allAState D) + m from this _ s rfl
  intro m
  induction m with
  | zero =>
      intro t ht
      have hAllFalse : ∀ i, t i = allAState D i := by
        intro i
        cases hi : t i with
        | false => rfl
        | true =>
            have h1 := countTrue_flip_true t i hi
            exact False.elim (by omega0)
      rw [stateCircles_congr D hAllFalse]
      omega0
  | succ m ih =>
      intro t ht
      rcases exists_true_of_countTrue_pos t (by omega0) with ⟨k, hk⟩
      have hCnt := countTrue_flip_true t k hk
      have hRec := ih (flipState t k) (by omega0)
      have ⟨hDiff, _⟩ := stateCircles_flip_diff D t k
      omega0

/-- Hamming-distance upper bound from the all-`B` state:
`stateCircles D s ≤ stateCircles D (allBState D) + countFalse D.crossings s`. -/
theorem stateCircles_le_allB_add (D : LinkDiagram) (s : Fin D.crossings → Bool) :
    stateCircles D s ≤ stateCircles D (allBState D) + countFalse D.crossings s := by
  suffices ∀ (m : Nat) (t : Fin D.crossings → Bool), countFalse D.crossings t = m →
      stateCircles D t ≤ stateCircles D (allBState D) + m from this _ s rfl
  intro m
  induction m with
  | zero =>
      intro t ht
      unfold countFalse at ht
      have hLe := countTrue_le t
      have hAllTrue : ∀ i, t i = allBState D i := by
        intro i
        cases hi : t i with
        | true => rfl
        | false =>
            have h1 := countTrue_flip_false t i hi
            have h2 := countTrue_le (flipState t i)
            exact False.elim (by omega0)
      rw [stateCircles_congr D hAllTrue]
      omega0
  | succ m ih =>
      intro t ht
      unfold countFalse at ht
      have hLe := countTrue_le t
      rcases exists_false_of_countTrue_lt t (by omega0) with ⟨k, hk⟩
      have hCnt := countTrue_flip_false t k hk
      have hRec := ih (flipState t k) (by unfold countFalse; omega0)
      have ⟨hDiff, _⟩ := stateCircles_flip_diff D t k
      omega0

/-- Sharp dual-state support bound for the Kauffman bracket of any planar link diagram `D`:
all nonzero terms lie between `-c - 2 (s_B + t - 1)` and `c + 2 (s_A + t - 1)`. -/
theorem bracket_hasSupportIn_dual (D : LinkDiagram) :
    HasSupportIn (bracket D)
      (-(Int.ofNat D.crossings) - 2 * Int.ofNat (totalCircles D (allBState D) - 1))
      (Int.ofNat D.crossings + 2 * Int.ofNat (totalCircles D (allAState D) - 1)) := by
  refine hasSupportIn_sumStates (fun s => ?_)
  unfold stateTerm
  have hExp := stateExp_eq_sub_two_countTrue s
  have hLeA := stateCircles_le_allA_add D s
  have hLeB := stateCircles_le_allB_add D s
  have hCntLe := countTrue_le s
  have hVarSup : HasSupportIn (varPow (stateExp D.crossings s))
      (stateExp D.crossings s) (stateExp D.crossings s) := by
    have hEq : varPow (stateExp D.crossings s) = monomial 1 (stateExp D.crossings s) := ext (fun _ => rfl)
    rw [hEq]
    exact hasSupportIn_monomial (fun _ => Int.le_refl _) (fun _ => Int.le_refl _)
  have hPowSup := hasSupportIn_kauffmanD_pow (totalCircles D s - 1)
  have hMulSup := hasSupportIn_mul hVarSup hPowSup
  intro e he
  have ⟨hLo, hHi⟩ := hMulSup e he
  unfold totalCircles at hLo hHi ⊢
  unfold countFalse at hLeB
  by_cases hc0 : D.crossings = 0
  · have hZ1 : stateCircles D s = 0 := by have := stateCircles_le D s; omega0
    have hZ2 : stateCircles D (allAState D) = 0 := by have := stateCircles_le D (allAState D); omega0
    have hZ3 : stateCircles D (allBState D) = 0 := by have := stateCircles_le D (allBState D); omega0
    have hCT0 : countTrue D.crossings s = 0 := by omega0
    rw [hZ1, hExp, hCT0, hc0] at hLo hHi
    rw [hZ2, hZ3, hc0]
    change ((0 : Int) - 2 * (0 : Int)) + (-2 * ((D.trivialCircles + 0 - 1 : Nat) : Int)) ≤ e at hLo
    change e ≤ ((0 : Int) - 2 * (0 : Int)) + (2 * ((D.trivialCircles + 0 - 1 : Nat) : Int)) at hHi
    change (-(0 : Int) - 2 * ((D.trivialCircles + 0 - 1 : Nat) : Int)) ≤ e ∧
      e ≤ ((0 : Int) + 2 * ((D.trivialCircles + 0 - 1 : Nat) : Int))
    exact ⟨by omega0, by omega0⟩
  · have hPosA : 0 < stateCircles D (allAState D) :=
      stateCircles_pos_of_crossings_pos D (by omega0) (allAState D)
    have hPosB : 0 < stateCircles D (allBState D) :=
      stateCircles_pos_of_crossings_pos D (by omega0) (allBState D)
    have hPosS : 0 < stateCircles D s :=
      stateCircles_pos_of_crossings_pos D (by omega0) s
    rw [hExp] at hLo hHi
    change (-(D.crossings : Int) - 2 * ((D.trivialCircles + stateCircles D (allBState D) - 1 : Nat) : Int)) ≤ e ∧
      e ≤ ((D.crossings : Int) + 2 * ((D.trivialCircles + stateCircles D (allAState D) - 1 : Nat) : Int))
    change ((D.crossings : Int) - 2 * (countTrue D.crossings s : Int)) +
        (-2 * ((D.trivialCircles + stateCircles D s - 1 : Nat) : Int)) ≤ e at hLo
    change e ≤ ((D.crossings : Int) - 2 * (countTrue D.crossings s : Int)) +
        (2 * ((D.trivialCircles + stateCircles D s - 1 : Nat) : Int)) at hHi
    exact ⟨by omega0, by omega0⟩

/-- Dual-state Laurent span bound for any planar link diagram `D`:
`span (bracket D) ≤ 2 * D.crossings + 2 * (totalCircles D allA - 1) + 2 * (totalCircles D allB - 1)`. -/
theorem bracket_span_le_dual (D : LinkDiagram) :
    span (bracket D) ≤
      2 * D.crossings + 2 * (totalCircles D (allAState D) - 1) + 2 * (totalCircles D (allBState D) - 1) := by
  have hSpan := span_le_of_hasSupportIn (bracket_hasSupportIn_dual D)
  have hDiff :
      ((Int.ofNat D.crossings + 2 * Int.ofNat (totalCircles D (allAState D) - 1)) -
        (-(Int.ofNat D.crossings) - 2 * Int.ofNat (totalCircles D (allBState D) - 1))).toNat =
        2 * D.crossings + 2 * (totalCircles D (allAState D) - 1) + 2 * (totalCircles D (allBState D) - 1) := by
    have hInt :
        (Int.ofNat D.crossings + 2 * Int.ofNat (totalCircles D (allAState D) - 1)) -
          (-(Int.ofNat D.crossings) - 2 * Int.ofNat (totalCircles D (allBState D) - 1)) =
          Int.ofNat (2 * D.crossings + 2 * (totalCircles D (allAState D) - 1) +
            2 * (totalCircles D (allBState D) - 1)) := by
      change ((D.crossings : Int) + 2 * ((totalCircles D (allAState D) - 1 : Nat) : Int)) -
          (-(D.crossings : Int) - 2 * ((totalCircles D (allBState D) - 1 : Nat) : Int)) =
        ((2 * D.crossings + 2 * (totalCircles D (allAState D) - 1) +
          2 * (totalCircles D (allBState D) - 1) : Nat) : Int)
      omega0
    rw [hInt]; rfl
  rw [← hDiff]
  exact hSpan

/-! ## Crossing-graph connected components and Euler/Turaev dual-state bound -/

/-- The crossing reached from half-edge `4 * u + r` across `edgeInv D`. -/
@[expose] def neighborCrossing (D : LinkDiagram) (u : Fin D.crossings) (r : Fin 4) : Fin D.crossings :=
  ⟨((edgeInv D).forward ⟨4 * u.val + r.val, by have := u.isLt; have := r.isLt; omega0⟩).val / 4,
   by have := ((edgeInv D).forward ⟨4 * u.val + r.val, by have := u.isLt; have := r.isLt; omega0⟩).isLt; omega0⟩

/-- One-step undirected adjacency in the crossing shadow graph of `D`. -/
@[expose] def CrossingAdj (D : LinkDiagram) (u v : Fin D.crossings) : Prop :=
  ∃ r : Fin 4, neighborCrossing D u r = v

/-- Reflexive-transitive reachability in the crossing shadow graph of `D`. -/
inductive CrossingReach (D : LinkDiagram) : Fin D.crossings → Fin D.crossings → Prop
  /-- Every crossing reaches itself in zero steps. -/
  | refl (u : Fin D.crossings) : CrossingReach D u u
  /-- Prepend one crossing-adjacency step to a reachability witness. -/
  | step {u v w : Fin D.crossings} : CrossingAdj D u v → CrossingReach D v w → CrossingReach D u w

private theorem crossingAdj_symm {D : LinkDiagram} {u v : Fin D.crossings}
    (h : CrossingAdj D u v) : CrossingAdj D v u := by
  rcases h with ⟨r, hr⟩
  let hu : Fin (4 * D.crossings) := ⟨4 * u.val + r.val, by have := u.isLt; have := r.isLt; omega0⟩
  let hv := (edgeInv D).forward hu
  let r' : Fin 4 := ⟨hv.val % 4, by omega0⟩
  refine ⟨r', Fin.ext ?_⟩
  have hvEq : (⟨4 * v.val + r'.val, by have := v.isLt; have := r'.isLt; omega0⟩ : Fin (4 * D.crossings)) = hv := by
    apply Fin.ext
    have hV : v.val = hv.val / 4 := (congrArg Fin.val hr).symm
    change 4 * v.val + hv.val % 4 = hv.val
    omega0
  change ((edgeInv D).forward ⟨4 * v.val + r'.val, _⟩).val / 4 = u.val
  rw [hvEq]
  change (edgeInvFwd D (edgeInvFwd D hu)).val / 4 = u.val
  rw [edgeInvFwd_inv]
  change (4 * u.val + r.val) / 4 = u.val
  have := r.isLt; omega0

private theorem crossingReach_trans {D : LinkDiagram} {u v w : Fin D.crossings}
    (h1 : CrossingReach D u v) (h2 : CrossingReach D v w) : CrossingReach D u w := by
  induction h1 with
  | refl _ => exact h2
  | step hadj _ ih => exact CrossingReach.step hadj (ih h2)

private theorem crossingReach_symm {D : LinkDiagram} {u v : Fin D.crossings}
    (h : CrossingReach D u v) : CrossingReach D v u := by
  induction h with
  | refl u => exact CrossingReach.refl u
  | step hadj _ ih =>
      exact crossingReach_trans ih (CrossingReach.step (crossingAdj_symm hadj) (CrossingReach.refl _))

/-- One BFS relaxation step on a boolean visited mask over `Fin D.crossings`. -/
@[expose] def crossingReachStep (D : LinkDiagram) (vis : Fin D.crossings → Bool)
    (v : Fin D.crossings) : Bool :=
  vis v || vis (neighborCrossing D v ⟨0, by decide⟩) ||
    vis (neighborCrossing D v ⟨1, by decide⟩) ||
    vis (neighborCrossing D v ⟨2, by decide⟩) ||
    vis (neighborCrossing D v ⟨3, by decide⟩)

/-- Iterated `k`-step reachability mask from source crossing `u`. -/
@[expose] def crossingReachMask (D : LinkDiagram) (u : Fin D.crossings) : Nat → (Fin D.crossings → Bool)
  | 0 => fun v => decide (v = u)
  | k + 1 => crossingReachStep D (crossingReachMask D u k)

/-- Executable reachability predicate in the crossing shadow graph of `D`. -/
@[expose] def crossingReachBool (D : LinkDiagram) (u v : Fin D.crossings) : Bool :=
  crossingReachMask D u D.crossings v

private theorem crossingReachMask_sound (D : LinkDiagram) (u : Fin D.crossings) :
    ∀ (k : Nat) (v : Fin D.crossings), crossingReachMask D u k v = true → CrossingReach D u v
  | 0, v, hv => by
      have hEq : v = u := of_decide_eq_true hv
      rw [hEq]; exact CrossingReach.refl u
  | k + 1, v, hv => by
      change ((((crossingReachMask D u k v ||
          crossingReachMask D u k (neighborCrossing D v ⟨0, by decide⟩)) ||
          crossingReachMask D u k (neighborCrossing D v ⟨1, by decide⟩)) ||
          crossingReachMask D u k (neighborCrossing D v ⟨2, by decide⟩)) ||
          crossingReachMask D u k (neighborCrossing D v ⟨3, by decide⟩)) = true at hv
      have hStep : ∀ (r : Fin 4), crossingReachMask D u k (neighborCrossing D v r) = true →
          CrossingReach D u v := fun r hr =>
        crossingReach_trans (crossingReachMask_sound D u k _ hr)
          (CrossingReach.step (crossingAdj_symm ⟨r, rfl⟩) (CrossingReach.refl v))
      cases h0 : crossingReachMask D u k v
      · cases h1 : crossingReachMask D u k (neighborCrossing D v ⟨0, by decide⟩)
        · cases h2 : crossingReachMask D u k (neighborCrossing D v ⟨1, by decide⟩)
          · cases h3 : crossingReachMask D u k (neighborCrossing D v ⟨2, by decide⟩)
            · cases h4 : crossingReachMask D u k (neighborCrossing D v ⟨3, by decide⟩)
              · rw [h0, h1, h2, h3, h4] at hv; cases hv
              · exact hStep ⟨3, by decide⟩ h4
            · exact hStep ⟨2, by decide⟩ h3
          · exact hStep ⟨1, by decide⟩ h2
        · exact hStep ⟨0, by decide⟩ h1
      · exact crossingReachMask_sound D u k v h0

private theorem crossingReachMask_mono (D : LinkDiagram) (u : Fin D.crossings) (k : Nat)
    (v : Fin D.crossings) (hv : crossingReachMask D u k v = true) :
    crossingReachMask D u (k + 1) v = true := by
  change ((((crossingReachMask D u k v || _) || _) || _) || _) = true
  rw [hv]; rfl

private theorem crossingReachMask_adj (D : LinkDiagram) (u : Fin D.crossings) (k : Nat)
    {v w : Fin D.crossings} (hv : crossingReachMask D u k v = true) (hAdj : CrossingAdj D v w) :
    crossingReachMask D u (k + 1) w = true := by
  rcases crossingAdj_symm hAdj with ⟨r, hr⟩
  change ((((crossingReachMask D u k w ||
      crossingReachMask D u k (neighborCrossing D w ⟨0, by decide⟩)) ||
      crossingReachMask D u k (neighborCrossing D w ⟨1, by decide⟩)) ||
      crossingReachMask D u k (neighborCrossing D w ⟨2, by decide⟩)) ||
      crossingReachMask D u k (neighborCrossing D w ⟨3, by decide⟩)) = true
  rcases r with ⟨rv, hrv⟩
  match rv, hrv with
  | 0, _ =>
      have hE : neighborCrossing D w ⟨0, by decide⟩ = v := hr
      rw [hE, hv]; cases crossingReachMask D u k w <;> rfl
  | 1, _ =>
      have hE : neighborCrossing D w ⟨1, by decide⟩ = v := hr
      rw [hE, hv]; cases crossingReachMask D u k w <;>
        cases crossingReachMask D u k (neighborCrossing D w ⟨0, by decide⟩) <;> rfl
  | 2, _ =>
      have hE : neighborCrossing D w ⟨2, by decide⟩ = v := hr
      rw [hE, hv]; cases crossingReachMask D u k w <;>
        cases crossingReachMask D u k (neighborCrossing D w ⟨0, by decide⟩) <;>
        cases crossingReachMask D u k (neighborCrossing D w ⟨1, by decide⟩) <;> rfl
  | 3, _ =>
      have hE : neighborCrossing D w ⟨3, by decide⟩ = v := hr
      rw [hE, hv]; cases crossingReachMask D u k w <;>
        cases crossingReachMask D u k (neighborCrossing D w ⟨0, by decide⟩) <;>
        cases crossingReachMask D u k (neighborCrossing D w ⟨1, by decide⟩) <;>
        cases crossingReachMask D u k (neighborCrossing D w ⟨2, by decide⟩) <;> rfl
  | rv + 4, hrv => exact False.elim (by omega0)

private theorem crossingReachMask_ge (D : LinkDiagram) (u v : Fin D.crossings) :
    ∀ {k₁ k₂ : Nat}, k₁ ≤ k₂ → crossingReachMask D u k₁ v = true → crossingReachMask D u k₂ v = true := by
  intro k₁ k₂ hLe
  induction k₂ with
  | zero =>
      have h0 : k₁ = 0 := by omega0
      rw [h0]; exact id
  | succ k₂ ih =>
      intro hv
      by_cases hEq : k₁ = k₂ + 1
      · rw [← hEq]; exact hv
      · exact crossingReachMask_mono D u k₂ v (ih (by omega0) hv)

/-- Explicit list-witnessed path in the crossing graph from `u` to `v`. -/
private def IsCrossingPath (D : LinkDiagram) :
    Fin D.crossings → Fin D.crossings → List (Fin D.crossings) → Prop
  | u, v, [] => u = v
  | u, v, w :: rest => CrossingAdj D u w ∧ IsCrossingPath D w v rest

private theorem isCrossingPath_of_reach {D : LinkDiagram} {u v : Fin D.crossings}
    (h : CrossingReach D u v) : ∃ p : List (Fin D.crossings), IsCrossingPath D u v p := by
  induction h with
  | refl u => exact ⟨[], rfl⟩
  | step hadj _ ih =>
      rcases ih with ⟨p, hp⟩
      exact ⟨_ :: p, hadj, hp⟩

private theorem isCrossingPath_append {D : LinkDiagram} {u v w : Fin D.crossings} :
    ∀ {p₁ p₂ : List (Fin D.crossings)},
      IsCrossingPath D u v p₁ → IsCrossingPath D v w p₂ → IsCrossingPath D u w (p₁ ++ p₂)
  | [], _, h1, h2 => by rw [h1]; exact h2
  | _ :: _, _, ⟨hadj, hRest⟩, h2 => ⟨hadj, isCrossingPath_append hRest h2⟩

private theorem isCrossingPath_vertex_split {D : LinkDiagram} :
    ∀ {u v : Fin D.crossings} (p : List (Fin D.crossings)) (j : Nat) (hj : j ≤ p.length),
      IsCrossingPath D u v p →
      let vert := if h0 : j = 0 then u else p[j - 1]'(by omega0)
      IsCrossingPath D u vert (p.take j) ∧ IsCrossingPath D vert v (p.drop j)
  | u, v, [], j, hj, hp => by
      have hj0 : j = 0 := by dsimp [List.length] at hj; omega0
      subst hj0
      exact ⟨rfl, hp⟩
  | u, v, w :: rest, 0, _, hp => ⟨rfl, hp⟩
  | u, v, w :: rest, j + 1, hj, ⟨hadj, hRest⟩ => by
      have hj' : j ≤ rest.length := by dsimp [List.length] at hj; omega0
      have ⟨h1, h2⟩ := isCrossingPath_vertex_split rest j hj' hRest
      cases j with
      | zero =>
          exact ⟨⟨hadj, rfl⟩, hRest⟩
      | succ j' =>
          exact ⟨⟨hadj, h1⟩, h2⟩

private theorem isCrossingPath_shorten {D : LinkDiagram} :
    ∀ (k : Nat) {u v : Fin D.crossings} (p : List (Fin D.crossings)),
      p.length = k → IsCrossingPath D u v p →
      ∃ q : List (Fin D.crossings), q.length ≤ D.crossings ∧ IsCrossingPath D u v q := by
  intro k
  suffices hStrong : ∀ (bound k' : Nat), k' ≤ bound →
      ∀ {u v : Fin D.crossings} (p : List (Fin D.crossings)),
        p.length = k' → IsCrossingPath D u v p →
        ∃ q : List (Fin D.crossings), q.length ≤ D.crossings ∧ IsCrossingPath D u v q from
    fun {u v} p hLen hp => hStrong k k (Nat.le_refl k) p hLen hp
  intro bound
  induction bound with
  | zero =>
      intro k' hk' u v p hLen hp
      exact ⟨p, by omega0, hp⟩
  | succ bound ih =>
      intro k' hk' u v p hLen hp
      by_cases hLe : k' ≤ D.crossings
      · exact ⟨p, by omega0, hp⟩
      · let f : Fin (D.crossings + 1) → Fin D.crossings := fun i =>
          if hi : i.val = 0 then u else p[i.val - 1]'(by have := i.isLt; omega0)
        have hNotInj : ¬ Function.Injective f := by
          intro hInj
          have hCard := Cardinality.fin_card_le_of_injective_direct f hInj
          omega0
        let rec findDup : (a : Nat) → a ≤ D.crossings + 1 →
            (∃ i j : Fin (D.crossings + 1), i.val < a ∧ j.val < a ∧ i.val < j.val ∧ f i = f j) ∨
            (∀ i j : Fin (D.crossings + 1), i.val < a → j.val < a → f i = f j → i = j)
          | 0, _ => Or.inr (fun i _ hi => False.elim (Nat.not_lt_zero i.val hi))
          | a + 1, ha =>
              match findDup a (Nat.le_of_succ_le ha) with
              | Or.inl ⟨i, j, hi, hj, hlt, hEq⟩ =>
                  Or.inl ⟨i, j, Nat.lt_succ_of_lt hi, Nat.lt_succ_of_lt hj, hlt, hEq⟩
              | Or.inr hPrev =>
                  let rec checkAgainst : (b : Nat) → b ≤ a →
                      (∃ i : Fin (D.crossings + 1), i.val < b ∧ f i = f ⟨a, ha⟩) ∨
                      (∀ i : Fin (D.crossings + 1), i.val < b → f i ≠ f ⟨a, ha⟩)
                    | 0, _ => Or.inr (fun i hi => False.elim (Nat.not_lt_zero i.val hi))
                    | b + 1, hb =>
                        match checkAgainst b (Nat.le_of_succ_le hb) with
                        | Or.inl ⟨i, hi, hEq⟩ => Or.inl ⟨i, Nat.lt_succ_of_lt hi, hEq⟩
                        | Or.inr hNone =>
                            let bi : Fin (D.crossings + 1) := ⟨b, by omega0⟩
                            if hEq : f bi = f ⟨a, ha⟩ then
                              Or.inl ⟨bi, Nat.lt_succ_self b, hEq⟩
                            else
                              Or.inr (fun i hi => by
                                by_cases hib : i.val = b
                                · have hBi : i = bi := Fin.ext hib
                                  rw [hBi]; exact hEq
                                · exact hNone i (by omega0))
                  match checkAgainst a (Nat.le_refl a) with
                  | Or.inl ⟨i, hi, hEq⟩ =>
                      Or.inl ⟨i, ⟨a, ha⟩, Nat.lt_succ_of_lt hi, Nat.lt_succ_self a, hi, hEq⟩
                  | Or.inr hNone =>
                      Or.inr (fun i j hi hj hEq => by
                        by_cases hiA : i.val = a <;> by_cases hjA : j.val = a
                        · exact Fin.ext (hiA.trans hjA.symm)
                        · have hIA : i = ⟨a, ha⟩ := Fin.ext hiA
                          rw [hIA] at hEq
                          exact False.elim (hNone j (by omega0) hEq.symm)
                        · have hJA : j = ⟨a, ha⟩ := Fin.ext hjA
                          rw [hJA] at hEq
                          exact False.elim (hNone i (by omega0) hEq)
                        · exact hPrev i j (by omega0) (by omega0) hEq)
        rcases findDup (D.crossings + 1) (Nat.le_refl _) with
          ⟨i, j, _, _, hij, hEq⟩ | hAllInj
        · have ⟨h1, _⟩ := isCrossingPath_vertex_split p i.val (by have := i.isLt; omega0) hp
          have ⟨_, h2⟩ := isCrossingPath_vertex_split p j.val (by have := j.isLt; omega0) hp
          have h1' : IsCrossingPath D u (f i) (p.take i.val) := h1
          have h2' : IsCrossingPath D (f i) v (p.drop j.val) := by rw [hEq]; exact h2
          have hShort := isCrossingPath_append h1' h2'
          have hLenTake : (p.take i.val).length = i.val := by
            have hT : ∀ (xs : List (Fin D.crossings)) (n : Nat), n ≤ xs.length → (xs.take n).length = n := by
              intro xs
              induction xs with
              | nil =>
                  intro n hn
                  have h0 : n = 0 := by change n ≤ 0 at hn; omega0
                  rw [h0]; rfl
              | cons _ tl ihT =>
                  intro n hn
                  cases n with
                  | zero => rfl
                  | succ n' => exact congrArg Nat.succ (ihT n' (by dsimp [List.length] at hn; omega0))
            exact hT p i.val (by have := i.isLt; omega0)
          have hLenDrop : (p.drop j.val).length = k' - j.val := by
            have hD : ∀ (xs : List (Fin D.crossings)) (n : Nat), (xs.drop n).length = xs.length - n := by
              intro xs
              induction xs with
              | nil =>
                  intro n
                  cases n with
                  | zero => rfl
                  | succ n' => exact (Nat.zero_sub _).symm
              | cons _ tl ihD =>
                  intro n
                  cases n with
                  | zero => rfl
                  | succ n' =>
                      change (tl.drop n').length = (tl.length + 1) - (n' + 1)
                      rw [ihD n']; omega0
            rw [hD p j.val, hLen]
          have hLenApp : ∀ (a b : List (Fin D.crossings)), (a ++ b).length = a.length + b.length := by
            intro a b
            induction a with
            | nil => change b.length = 0 + b.length; omega0
            | cons _ tl ihA => change (tl ++ b).length + 1 = (tl.length + 1) + b.length; rw [ihA]; omega0
          exact ih ((p.take i.val ++ p.drop j.val).length)
            (by rw [hLenApp, hLenTake, hLenDrop]; have := j.isLt; omega0)
            (p.take i.val ++ p.drop j.val) rfl hShort
        · exact False.elim (hNotInj (fun i j hEq => hAllInj i j i.isLt j.isLt hEq))

private theorem crossingReachBool_complete {D : LinkDiagram} {u v : Fin D.crossings}
    (h : CrossingReach D u v) : crossingReachBool D u v = true := by
  rcases isCrossingPath_of_reach h with ⟨p0, hp0⟩
  rcases isCrossingPath_shorten p0.length p0 rfl hp0 with ⟨p, hpLen, hp⟩
  have hWalk : ∀ (q : List (Fin D.crossings)) (w₁ w₂ : Fin D.crossings) (d : Nat),
      crossingReachMask D u d w₁ = true → IsCrossingPath D w₁ w₂ q →
      crossingReachMask D u (d + q.length) w₂ = true := by
    intro q
    induction q with
    | nil =>
        intro w₁ w₂ d hd hp'
        have hEq : w₁ = w₂ := hp'
        rw [← hEq]; exact hd
    | cons mid rest ih =>
        intro w₁ w₂ d hd ⟨hadj, hRest⟩
        have hNext := ih mid w₂ (d + 1) (crossingReachMask_adj D u d hd hadj) hRest
        have hEq : d + 1 + rest.length = d + (rest.length + 1) := by omega0
        rw [hEq] at hNext
        exact hNext
  have hReached := hWalk p u v 0 (decide_eq_true rfl) hp
  rw [Nat.zero_add] at hReached
  exact crossingReachMask_ge D u v hpLen hReached

/-- Decides whether crossing `v` is the minimum-index representative of its connected component
in the crossing shadow graph of `D`. -/
@[expose] def isMinCompRep (D : LinkDiagram) (v : Fin D.crossings) : Bool :=
  let rec go : (k : Nat) → Bool
    | 0 => true
    | k + 1 =>
        if h : k < D.crossings then
          if crossingReachBool D v ⟨k, h⟩ then false else go k
        else go k
  go v.val

private theorem isMinCompRep_go_eq_true_iff (D : LinkDiagram) (v : Fin D.crossings) :
    ∀ (m : Nat), m ≤ D.crossings →
      (isMinCompRep.go D v m = true ↔ ∀ (u : Fin D.crossings), u.val < m → crossingReachBool D v u = false)
  | 0, _ => ⟨fun _ u hu => False.elim (Nat.not_lt_zero u.val hu), fun _ => rfl⟩
  | m + 1, hm => by
      have ih := isMinCompRep_go_eq_true_iff D v m (Nat.le_of_succ_le hm)
      have hmLt : m < D.crossings := hm
      change (if h : m < D.crossings then
          if crossingReachBool D v ⟨m, h⟩ then false else isMinCompRep.go D v m
        else isMinCompRep.go D v m) = true ↔ _
      rw [dite_eq_left hmLt]
      constructor
      · intro hTrue u hu
        cases hM : crossingReachBool D v ⟨m, hmLt⟩ with
        | true => rw [hM] at hTrue; cases hTrue
        | false =>
            rw [hM] at hTrue
            by_cases hum : u.val = m
            · have hEq : u = ⟨m, hmLt⟩ := Fin.ext hum
              rw [hEq]; exact hM
            · exact ih.mp hTrue u (by omega0)
      · intro hAll
        have hM := hAll ⟨m, hmLt⟩ (Nat.lt_succ_self m)
        rw [hM]
        exact ih.mpr (fun u hu => hAll u (Nat.lt_succ_of_lt hu))

/-- Executable count of connected components of the crossing shadow graph of `D`. -/
@[expose] def crossingComponents (D : LinkDiagram) : Nat :=
  let rec go : Nat → Nat
    | 0 => 0
    | k + 1 =>
        (if h : k < D.crossings then
          if isMinCompRep D ⟨k, h⟩ then 1 else 0
        else 0) + go k
  go D.crossings

/-- A crossing-free diagram has `0` crossing-graph components. -/
theorem crossingComponents_zero (D : LinkDiagram) (hZ : D.crossings = 0) :
    crossingComponents D = 0 := by
  unfold crossingComponents; rw [hZ]; rfl

/-- Any diagram whose crossing graph is connected has at most `1` crossing component. -/
theorem crossingComponents_le_one_of_connected (D : LinkDiagram)
    (hConn : ∀ u v : Fin D.crossings, CrossingReach D u v) :
    crossingComponents D ≤ 1 := by
  cases hc : D.crossings with
  | zero => rw [crossingComponents_zero D hc]; exact Nat.zero_le 1
  | succ c' =>
      have hGo : ∀ m ≤ D.crossings, crossingComponents.go D m ≤ if m = 0 then 0 else 1 := by
        intro m
        induction m with
        | zero => intro _; exact Nat.le_refl 0
        | succ m' ih =>
            intro hm
            change (if h : m' < D.crossings then
                if isMinCompRep D ⟨m', h⟩ then 1 else 0
              else 0) + crossingComponents.go D m' ≤ _
            rw [dite_eq_left (by omega0 : m' < D.crossings)]
            cases m' with
            | zero =>
                change (if isMinCompRep D ⟨0, hm⟩ then 1 else 0) + 0 ≤ 1
                cases isMinCompRep D ⟨0, hm⟩ <;> decide
            | succ m'' =>
                have hRec := ih (Nat.le_of_succ_le hm)
                have hReach0 : crossingReachBool D ⟨m'' + 1, hm⟩ ⟨0, by omega0⟩ = true :=
                  crossingReachBool_complete (hConn _ _)
                have hNotMin : isMinCompRep D ⟨m'' + 1, hm⟩ = false := by
                  cases hMin : isMinCompRep D ⟨m'' + 1, hm⟩ with
                  | false => rfl
                  | true =>
                      have hFalse := (isMinCompRep_go_eq_true_iff D ⟨m'' + 1, hm⟩ (m'' + 1)
                        (Nat.le_of_lt hm)).mp hMin ⟨0, by omega0⟩ (Nat.zero_lt_succ m'')
                      rw [hReach0] at hFalse; cases hFalse
                rw [hNotMin]
                change 0 + crossingComponents.go D (m'' + 1) ≤ 1
                change crossingComponents.go D (m'' + 1) ≤ 1 at hRec
                omega0
      have hAll := hGo D.crossings (Nat.le_refl _)
      unfold crossingComponents
      rw [hc] at hAll ⊢
      exact hAll

private theorem exists_minCompRep (D : LinkDiagram) (v : Fin D.crossings) :
    ∃ r : Fin D.crossings, isMinCompRep D r = true ∧ CrossingReach D r v := by
  suffices hStrong : ∀ (bound k : Nat), k ≤ bound → (hk : k < D.crossings) →
      ∃ r : Fin D.crossings, isMinCompRep D r = true ∧ CrossingReach D r ⟨k, hk⟩ from
    hStrong v.val v.val (Nat.le_refl _) v.isLt
  intro bound
  induction bound with
  | zero =>
      intro k hkLe hk
      have hk0 : k = 0 := by omega0
      subst hk0
      exact ⟨⟨0, hk⟩, rfl, CrossingReach.refl _⟩
  | succ bound ih =>
      intro k hkLe hk
      let u : Fin D.crossings := ⟨k, hk⟩
      cases hMin : isMinCompRep D u with
      | true => exact ⟨u, hMin, CrossingReach.refl u⟩
      | false =>
          have hEx : ∀ m ≤ D.crossings, isMinCompRep.go D u m = false →
              ∃ w : Fin D.crossings, w.val < m ∧ crossingReachBool D u w = true := by
            intro m
            induction m with
            | zero => intro _ h; cases h
            | succ m' ihM =>
                intro hm hF
                change (if h : m' < D.crossings then
                    if crossingReachBool D u ⟨m', h⟩ then false else isMinCompRep.go D u m'
                  else isMinCompRep.go D u m') = false at hF
                rw [dite_eq_left (by omega0 : m' < D.crossings)] at hF
                cases hR : crossingReachBool D u ⟨m', hm⟩ with
                | true => exact ⟨⟨m', hm⟩, Nat.lt_succ_self m', hR⟩
                | false =>
                    rw [hR] at hF
                    rcases ihM (Nat.le_of_succ_le hm) hF with ⟨w, hw, hRw⟩
                    exact ⟨w, Nat.lt_succ_of_lt hw, hRw⟩
          rcases hEx k (Nat.le_of_lt hk) hMin with ⟨w, hwLt, hwReach⟩
          rcases ih w.val (by omega0) w.isLt with ⟨r, hrMin, hrW⟩
          exact ⟨r, hrMin, crossingReach_trans hrW
            (crossingReach_symm (crossingReachMask_sound D u D.crossings w hwReach))⟩

/-- Explicit list of all minimum-index component representatives of `D`. -/
private def minCompReps (D : LinkDiagram) : List (Fin D.crossings) :=
  let rec go : (k : Nat) → k ≤ D.crossings → List (Fin D.crossings)
    | 0, _ => []
    | k + 1, hk =>
        let rest := go k (Nat.le_of_succ_le hk)
        if isMinCompRep D ⟨k, hk⟩ then ⟨k, hk⟩ :: rest else rest
  go D.crossings (Nat.le_refl _)

private theorem minCompReps_length (D : LinkDiagram) :
    (minCompReps D).length = crossingComponents D := by
  have hGo : ∀ (k : Nat) (hk : k ≤ D.crossings),
      (minCompReps.go D k hk).length = crossingComponents.go D k := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
        intro hk
        change (if isMinCompRep D ⟨k, hk⟩ then ⟨k, hk⟩ :: minCompReps.go D k (Nat.le_of_succ_le hk)
            else minCompReps.go D k (Nat.le_of_succ_le hk)).length =
          (if h : k < D.crossings then if isMinCompRep D ⟨k, h⟩ then 1 else 0 else 0) +
            crossingComponents.go D k
        rw [dite_eq_left (by omega0 : k < D.crossings)]
        have hRec := ih (Nat.le_of_succ_le hk)
        cases isMinCompRep D ⟨k, hk⟩
        · change (minCompReps.go D k _).length = 0 + crossingComponents.go D k; omega0
        · change (minCompReps.go D k _).length + 1 = 1 + crossingComponents.go D k; omega0
  exact hGo D.crossings (Nat.le_refl _)

private theorem mem_minCompReps_of_isMin (D : LinkDiagram) (r : Fin D.crossings)
    (hr : isMinCompRep D r = true) : r ∈ minCompReps D := by
  have hGo : ∀ (k : Nat) (hk : k ≤ D.crossings), r.val < k → r ∈ minCompReps.go D k hk := by
    intro k
    induction k with
    | zero => intro _ h; exact False.elim (Nat.not_lt_zero r.val h)
    | succ k ih =>
        intro hk hrk
        change r ∈ (if isMinCompRep D ⟨k, hk⟩ then ⟨k, hk⟩ :: minCompReps.go D k _ else minCompReps.go D k _)
        by_cases hEq : r.val = k
        · have hR : r = ⟨k, hk⟩ := Fin.ext hEq
          rw [← hR, hr]
          exact List.mem_cons_self
        · have hRec := ih (Nat.le_of_succ_le hk) (by omega0)
          cases isMinCompRep D ⟨k, hk⟩
          · exact hRec
          · exact List.mem_cons_of_mem _ hRec
  exact hGo D.crossings (Nat.le_refl _) r.isLt

/-- Undirected smoothing-circle equivalence relation on half-edges `Fin (4 * D.crossings)`:
two half-edges lie on the same circle in state `s` iff they lie in the same `stateStep` orbit
or in paired opposite-orientation orbits swapped by `smoothInv D s`. -/
private def SameCircle (D : LinkDiagram) (s : Fin D.crossings → Bool)
    (h₁ h₂ : Fin (4 * D.crossings)) : Prop :=
  let L := canonicalOrbitLabeling (stateStep D s)
  L.label h₁ = L.label h₂ ∨ L.label h₁ = L.label ((smoothInv D s).forward h₂)

private theorem sameCircle_smooth_respect (D : LinkDiagram) (s : Fin D.crossings → Bool)
    {x y : Fin (4 * D.crossings)}
    (h : (canonicalOrbitLabeling (stateStep D s)).label x =
      (canonicalOrbitLabeling (stateStep D s)).label y) :
    (canonicalOrbitLabeling (stateStep D s)).label ((smoothInv D s).forward x) =
      (canonicalOrbitLabeling (stateStep D s)).label ((smoothInv D s).forward y) := by
  let L := canonicalOrbitLabeling (stateStep D s)
  rcases L.separated x y h with ⟨m, hm⟩
  have hConj := involutions_conj_iter (smoothInv D s) (edgeInv D)
    (smoothInvFwd_inv D s) (edgeInvFwd_inv D) m x
  change iterateForward (stateStep D s) m
      ((smoothInv D s).forward (iterateForward (stateStep D s) m x)) =
    (smoothInv D s).forward x at hConj
  rw [hm] at hConj
  have hIt := orbitLabeling_iterate L m ((smoothInv D s).forward y)
  rw [hConj] at hIt
  exact hIt

private theorem sameCircle_refl (D : LinkDiagram) (s : Fin D.crossings → Bool)
    (h : Fin (4 * D.crossings)) : SameCircle D s h h := Or.inl rfl

private theorem smoothInv_forward_inv (D : LinkDiagram) (s : Fin D.crossings → Bool)
    (x : Fin (4 * D.crossings)) : (smoothInv D s).forward ((smoothInv D s).forward x) = x :=
  smoothInvFwd_inv D s x

private theorem sameCircle_symm {D : LinkDiagram} {s : Fin D.crossings → Bool}
    {x y : Fin (4 * D.crossings)} (h : SameCircle D s x y) : SameCircle D s y x := by
  rcases h with h1 | h2
  · exact Or.inl h1.symm
  · right
    have hS := sameCircle_smooth_respect D s h2
    rw [smoothInv_forward_inv] at hS
    exact hS.symm

private theorem sameCircle_trans {D : LinkDiagram} {s : Fin D.crossings → Bool}
    {x y z : Fin (4 * D.crossings)} (h1 : SameCircle D s x y) (h2 : SameCircle D s y z) :
    SameCircle D s x z := by
  rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
  · exact Or.inl (h1a.trans h2a)
  · exact Or.inr (h1a.trans h2b)
  · exact Or.inr (h1b.trans (sameCircle_smooth_respect D s h2a))
  · left
    have hS := sameCircle_smooth_respect D s h2b
    rw [smoothInv_forward_inv] at hS
    exact h1b.trans hS

private theorem sameCircle_smooth (D : LinkDiagram) (s : Fin D.crossings → Bool)
    (x : Fin (4 * D.crossings)) : SameCircle D s x ((smoothInv D s).forward x) :=
  Or.inr (by rw [smoothInv_forward_inv])

private theorem sameCircle_edge (D : LinkDiagram) (s : Fin D.crossings → Bool)
    (x : Fin (4 * D.crossings)) : SameCircle D s x ((edgeInv D).forward x) := by
  right
  exact ((canonicalOrbitLabeling (stateStep D s)).preserved x).symm

/-- Predicate that all 4 half-edges of crossing `v` lie on the same undirected circle in state `s`. -/
private def CrossingUnified (D : LinkDiagram) (s : Fin D.crossings → Bool)
    (v : Fin D.crossings) : Prop :=
  SameCircle D s ⟨4 * v.val + 0, by have := v.isLt; omega0⟩ ⟨4 * v.val + 1, by have := v.isLt; omega0⟩

private theorem crossingUnified_all_offsets {D : LinkDiagram} {s : Fin D.crossings → Bool}
    {v : Fin D.crossings} (hU : CrossingUnified D s v) (r₁ r₂ : Fin 4) :
    SameCircle D s
      ⟨4 * v.val + r₁.val, by have := v.isLt; have := r₁.isLt; omega0⟩
      ⟨4 * v.val + r₂.val, by have := v.isLt; have := r₂.isLt; omega0⟩ := by
  let h0 : Fin (4 * D.crossings) := ⟨4 * v.val + 0, by have := v.isLt; omega0⟩
  let h1 : Fin (4 * D.crossings) := ⟨4 * v.val + 1, by have := v.isLt; omega0⟩
  let h2 : Fin (4 * D.crossings) := ⟨4 * v.val + 2, by have := v.isLt; omega0⟩
  let h3 : Fin (4 * D.crossings) := ⟨4 * v.val + 3, by have := v.isLt; omega0⟩
  have hTo0 : ∀ r : Fin 4,
      SameCircle D s ⟨4 * v.val + r.val, by have := v.isLt; have := r.isLt; omega0⟩ h0 := by
    intro r
    rcases r with ⟨rv, hrv⟩
    cases hOri : isOrientedSmoothing (D.signs v) (s v) with
    | true =>
        have h03 : (smoothInv D s).forward h0 = h3 := Fin.ext (by
          change (smoothInvFwd D s h0).val = 4 * v.val + 3
          rw [smoothInvFwd_eval D s v 0 (by decide), hOri]; rfl)
        have h12 : (smoothInv D s).forward h1 = h2 := Fin.ext (by
          change (smoothInvFwd D s h1).val = 4 * v.val + 2
          rw [smoothInvFwd_eval D s v 1 (by decide), hOri]; rfl)
        match rv, hrv with
        | 0, _ => exact sameCircle_refl D s h0
        | 1, _ => exact sameCircle_symm hU
        | 2, _ =>
            have h12' : SameCircle D s h1 h2 := by rw [← h12]; exact sameCircle_smooth D s h1
            exact sameCircle_trans (sameCircle_symm h12') (sameCircle_symm hU)
        | 3, _ =>
            have h03' : SameCircle D s h0 h3 := by rw [← h03]; exact sameCircle_smooth D s h0
            exact sameCircle_symm h03'
        | _ + 4, hrv => exact False.elim (by omega0)
    | false =>
        have h02 : (smoothInv D s).forward h0 = h2 := Fin.ext (by
          change (smoothInvFwd D s h0).val = 4 * v.val + 2
          rw [smoothInvFwd_eval D s v 0 (by decide), hOri]; rfl)
        have h13 : (smoothInv D s).forward h1 = h3 := Fin.ext (by
          change (smoothInvFwd D s h1).val = 4 * v.val + 3
          rw [smoothInvFwd_eval D s v 1 (by decide), hOri]; rfl)
        match rv, hrv with
        | 0, _ => exact sameCircle_refl D s h0
        | 1, _ => exact sameCircle_symm hU
        | 2, _ =>
            have h02' : SameCircle D s h0 h2 := by rw [← h02]; exact sameCircle_smooth D s h0
            exact sameCircle_symm h02'
        | 3, _ =>
            have h13' : SameCircle D s h1 h3 := by rw [← h13]; exact sameCircle_smooth D s h1
            exact sameCircle_trans (sameCircle_symm h13') (sameCircle_symm hU)
        | _ + 4, hrv => exact False.elim (by omega0)
  exact sameCircle_trans (hTo0 r₁) (sameCircle_symm (hTo0 r₂))

/-- Flipping a non-unified crossing `v` merges its two distinct smoothing circles:
`stateCircles` drops by exactly `1`, `v` becomes unified, and all previously same-circle
pairs remain on the same circle. -/
private theorem flip_nonunified_merges (D : LinkDiagram) (s : Fin D.crossings → Bool)
    (v : Fin D.crossings) (hNot : ¬ CrossingUnified D s v) :
    stateCircles D (flipState s v) + 1 = stateCircles D s ∧
    CrossingUnified D (flipState s v) v ∧
    (∀ x y, SameCircle D s x y → SameCircle D (flipState s v) x y) := by
  let h0 : Fin (4 * D.crossings) := ⟨4 * v.val + 0, by have := v.isLt; omega0⟩
  let h1 : Fin (4 * D.crossings) := ⟨4 * v.val + 1, by have := v.isLt; omega0⟩
  let h2 : Fin (4 * D.crossings) := ⟨4 * v.val + 2, by have := v.isLt; omega0⟩
  let h3 : Fin (4 * D.crossings) := ⟨4 * v.val + 3, by have := v.isLt; omega0⟩
  let L := canonicalOrbitLabeling (stateStep D s)
  -- The 4 half-edges lie in 4 distinct stateStep orbits: {h0, α(h0)} vs {h1, α(h1)}
  have hDiff01 : L.label h0 ≠ L.label h1 := fun h => hNot (Or.inl h)
  have hDiff0s1 : L.label h0 ≠ L.label ((smoothInv D s).forward h1) := fun h => hNot (Or.inr h)
  have hDiff23 : L.label h2 ≠ L.label h3 := by
    intro hEq
    cases hOri : isOrientedSmoothing (D.signs v) (s v) with
    | true =>
        have h03 : (smoothInv D s).forward h0 = h3 := Fin.ext (by
          change (smoothInvFwd D s h0).val = 4 * v.val + 3
          rw [smoothInvFwd_eval D s v 0 (by decide), hOri]; rfl)
        have h12 : (smoothInv D s).forward h1 = h2 := Fin.ext (by
          change (smoothInvFwd D s h1).val = 4 * v.val + 2
          rw [smoothInvFwd_eval D s v 1 (by decide), hOri]; rfl)
        rw [← h12, ← h03] at hEq
        have hS := sameCircle_smooth_respect D s hEq
        rw [smoothInv_forward_inv, smoothInv_forward_inv] at hS
        exact hDiff01 hS.symm
    | false =>
        have h02 : (smoothInv D s).forward h0 = h2 := Fin.ext (by
          change (smoothInvFwd D s h0).val = 4 * v.val + 2
          rw [smoothInvFwd_eval D s v 0 (by decide), hOri]; rfl)
        have h13 : (smoothInv D s).forward h1 = h3 := Fin.ext (by
          change (smoothInvFwd D s h1).val = 4 * v.val + 3
          rw [smoothInvFwd_eval D s v 1 (by decide), hOri]; rfl)
        rw [← h02, ← h13] at hEq
        have hS := sameCircle_smooth_respect D s hEq
        rw [smoothInv_forward_inv, smoothInv_forward_inv] at hS
        exact hDiff01 hS
  -- First merge: g₁ = swap(h2, h3) ∘ stateStep D s
  let g1 := Bijection.comp (swapBij h2 h3) (stateStep D s)
  have ⟨hCnt1, hPres1, hMerge23⟩ := orbitCount_transposition_merge (stateStep D s) h2 h3 hDiff23
  let L1 := canonicalOrbitLabeling g1
  -- h0 and h1 are STILL in distinct g₁-orbits!
  have hDiff01_g1 : L1.label h0 ≠ L1.label h1 := by
    have hDisj : ∀ z : Fin (4 * D.crossings), (z = h0 ∨ z = h1) →
        L.label z ≠ L.label h2 ∧ L.label z ≠ L.label h3 := by
      intro z hz
      have hNotSelf : ∀ x : Fin (4 * D.crossings), L.label x ≠ L.label ((smoothInv D s).forward x) := by
        intro x hEq
        rcases L.separated x ((smoothInv D s).forward x) hEq with ⟨m, hm⟩
        exact involutions_step_ne_alpha (smoothInv D s) (edgeInv D)
          (smoothInvFwd_inv D s) (edgeInvFwd_inv D)
          (smoothInv_fpf D s) (edgeInv_fpf D) m x hm
      cases hOri : isOrientedSmoothing (D.signs v) (s v) with
      | true =>
          have h03 : (smoothInv D s).forward h0 = h3 := Fin.ext (by
            change (smoothInvFwd D s h0).val = 4 * v.val + 3
            rw [smoothInvFwd_eval D s v 0 (by decide), hOri]; rfl)
          have h12 : (smoothInv D s).forward h1 = h2 := Fin.ext (by
            change (smoothInvFwd D s h1).val = 4 * v.val + 2
            rw [smoothInvFwd_eval D s v 1 (by decide), hOri]; rfl)
          rcases hz with rfl | rfl
          · exact ⟨by rw [← h12]; exact hDiff0s1, by rw [← h03]; exact hNotSelf h0⟩
          · refine ⟨by rw [← h12]; exact hNotSelf h1, fun h => ?_⟩
            rw [← h03] at h
            have hS := sameCircle_smooth_respect D s h
            rw [smoothInv_forward_inv] at hS
            exact hDiff0s1 hS.symm
      | false =>
          have h02 : (smoothInv D s).forward h0 = h2 := Fin.ext (by
            change (smoothInvFwd D s h0).val = 4 * v.val + 2
            rw [smoothInvFwd_eval D s v 0 (by decide), hOri]; rfl)
          have h13 : (smoothInv D s).forward h1 = h3 := Fin.ext (by
            change (smoothInvFwd D s h1).val = 4 * v.val + 3
            rw [smoothInvFwd_eval D s v 1 (by decide), hOri]; rfl)
          rcases hz with rfl | rfl
          · exact ⟨by rw [← h02]; exact hNotSelf h0, by rw [← h13]; exact hDiff0s1⟩
          · refine ⟨fun h => ?_, by rw [← h13]; exact hNotSelf h1⟩
            rw [← h02] at h
            have hS := sameCircle_smooth_respect D s h
            rw [smoothInv_forward_inv] at hS
            exact hDiff0s1 hS.symm
    intro hSame1
    rcases L1.separated h0 h1 hSame1 with ⟨m, hm⟩
    have hAg : ∀ j : Nat, iterateForward g1 j h0 = iterateForward (stateStep D s) j h0 := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih =>
          rw [iterateForward_succ, iterateForward_succ, ih]
          have hL : L.label ((stateStep D s).forward (iterateForward (stateStep D s) j h0)) = L.label h0 := by
            rw [L.preserved, orbitLabeling_iterate]
          have hNe2 : (stateStep D s).forward (iterateForward (stateStep D s) j h0) ≠ h2 :=
            fun h => (hDisj h0 (Or.inl rfl)).1 (hL.symm.trans (by rw [h]))
          have hNe3 : (stateStep D s).forward (iterateForward (stateStep D s) j h0) ≠ h3 :=
            fun h => (hDisj h0 (Or.inl rfl)).2 (hL.symm.trans (by rw [h]))
          change (if (stateStep D s).forward _ = h2 then h3
            else if (stateStep D s).forward _ = h3 then h2
            else (stateStep D s).forward _) = (stateStep D s).forward _
          rw [ite_eq_right hNe2, ite_eq_right hNe3]
    have hSame0 : L.label h1 = L.label h0 := by
      rw [← hm, hAg m, orbitLabeling_iterate]
    exact hDiff01 hSame0.symm
  -- Second merge: g₂ = swap(h0, h1) ∘ g₁ = stateStep D (flipState s v)
  let g2 := Bijection.comp (swapBij h0 h1) g1
  have ⟨hCnt2, hPres2, hMerge01⟩ := orbitCount_transposition_merge g1 h0 h1 hDiff01_g1
  have hStepEq := stateStep_flip_eq D s v
  have hOrbEq : orbitCount (stateStep D (flipState s v)) = orbitCount g2 :=
    orbitCount_same hStepEq
  have hT1 := two_mul_stateCircles D s
  have hT2 := two_mul_stateCircles D (flipState s v)
  have hSameLab : ∀ x y : Fin (4 * D.crossings),
      (canonicalOrbitLabeling g2).label x = (canonicalOrbitLabeling g2).label y →
      (canonicalOrbitLabeling (stateStep D (flipState s v))).label x =
        (canonicalOrbitLabeling (stateStep D (flipState s v))).label y := by
    intro x y hxy
    rcases (canonicalOrbitLabeling g2).separated x y hxy with ⟨m, hm⟩
    have hIterEq : ∀ j : Nat, iterateForward (stateStep D (flipState s v)) j x = iterateForward g2 j x := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih =>
          rw [iterateForward_succ, iterateForward_succ, ih]
          exact hStepEq _
    rw [← hm, ← hIterEq m, orbitLabeling_iterate]
  have hPresAll : ∀ x y, L.label x = L.label y →
      (canonicalOrbitLabeling (stateStep D (flipState s v))).label x =
        (canonicalOrbitLabeling (stateStep D (flipState s v))).label y :=
    fun x y hxy => hSameLab x y (hPres2 x y (hPres1 x y hxy))
  have hUnifiedNew : CrossingUnified D (flipState s v) v :=
    Or.inl (hSameLab h0 h1 hMerge01)
  have hCnt1' : orbitCount g1 + 1 = orbitCount (stateStep D s) := hCnt1
  have hCnt2' : orbitCount g2 + 1 = orbitCount g1 := hCnt2
  refine ⟨by omega0, hUnifiedNew, fun x y hxy => ?_⟩
  rcases hxy with hSame | hOpp
  · exact Or.inl (hPresAll x y hSame)
  · have h1 : SameCircle D (flipState s v) x ((smoothInv D s).forward y) :=
      Or.inl (hPresAll x _ hOpp)
    have h2 : SameCircle D (flipState s v) ((smoothInv D s).forward y) y := by
      let c : Fin D.crossings := ⟨y.val / 4, by have := y.isLt; omega0⟩
      let r : Fin 4 := ⟨y.val % 4, by omega0⟩
      have hySub : y = ⟨4 * c.val + r.val, by have := c.isLt; have := r.isLt; omega0⟩ :=
        Fin.ext (by change y.val = 4 * (y.val / 4) + y.val % 4; omega0)
      by_cases hcv : c = v
      · let r' : Fin 4 := ⟨smoothOffset (isOrientedSmoothing (D.signs c) (s c)) r.val,
          smoothOffset_lt _ r.val⟩
        have hcvVal : c.val = v.val := congrArg Fin.val hcv
        have hSy : (smoothInv D s).forward y =
            ⟨4 * v.val + r'.val, by have := v.isLt; have := r'.isLt; omega0⟩ :=
          Fin.ext (by
            have hSubVal := congrArg (fun x => ((smoothInv D s).forward x).val) hySub
            rw [hSubVal]
            change (smoothInvFwd D s ⟨4 * c.val + r.val, _⟩).val = 4 * v.val + r'.val
            rw [smoothInvFwd_eval D s c r.val r.isLt, hcvVal])
        have hyV : y = ⟨4 * v.val + r.val, by have := v.isLt; have := r.isLt; omega0⟩ :=
          Fin.ext (by
            have hyVal : y.val = 4 * c.val + r.val := congrArg Fin.val hySub
            rw [hyVal, hcvVal])
        have hBase := crossingUnified_all_offsets hUnifiedNew r' r
        have hP1 : SameCircle D (flipState s v) ((smoothInv D s).forward y)
            ⟨4 * v.val + r'.val, by have := v.isLt; have := r'.isLt; omega0⟩ := by
          rw [hSy]; exact sameCircle_refl _ _ _
        have hP2 : SameCircle D (flipState s v)
            ⟨4 * v.val + r.val, by have := v.isLt; have := r.isLt; omega0⟩ y :=
          Or.inl (congrArg (canonicalOrbitLabeling (stateStep D (flipState s v))).label hyV.symm)
        exact sameCircle_trans hP1 (sameCircle_trans hBase hP2)
      · have hEqSmooth : (smoothInv D s).forward y = (smoothInv D (flipState s v)).forward y := by
          apply Fin.ext
          rw [hySub]
          change (smoothInvFwd D s ⟨4 * c.val + r.val, _⟩).val =
            (smoothInvFwd D (flipState s v) ⟨4 * c.val + r.val, _⟩).val
          rw [smoothInvFwd_eval D s c r.val r.isLt,
              smoothInvFwd_eval D (flipState s v) c r.val r.isLt]
          unfold flipState; rw [ite_eq_right hcv]
        rw [hEqSmooth]
        exact sameCircle_symm (sameCircle_smooth D (flipState s v) y)
    exact sameCircle_trans h1 h2

/-- Helper choosing the minimum-index component representative reachable from `v`. -/
private def pickMinRepAux (D : LinkDiagram) (v : Fin D.crossings) :
    (k : Nat) → k ≤ D.crossings → Fin D.crossings
  | 0, _ => v
  | k + 1, hk =>
      let recVal := pickMinRepAux D v k (Nat.le_of_succ_le hk)
      if isMinCompRep D ⟨k, hk⟩ && crossingReachBool D ⟨k, hk⟩ v then ⟨k, hk⟩ else recVal

/-- **Euler / Turaev dual-state bound** (valid for every abstract or planar `LinkDiagram`):
`stateCircles D (allAState D) + stateCircles D (allBState D) ≤ D.crossings + 2 * crossingComponents D`. -/
theorem stateCircles_allA_add_allB_le (D : LinkDiagram) :
    stateCircles D (allAState D) + stateCircles D (allBState D) ≤
      D.crossings + 2 * crossingComponents D := by
  -- Greedy merging from allAState until every false crossing is unified
  let isUnifiedBool (s : Fin D.crossings → Bool) (v : Fin D.crossings) : Bool :=
    let L := canonicalOrbitLabeling (stateStep D s)
    let h0 : Fin (4 * D.crossings) := ⟨4 * v.val + 0, by have := v.isLt; omega0⟩
    let h1 : Fin (4 * D.crossings) := ⟨4 * v.val + 1, by have := v.isLt; omega0⟩
    decide (L.label h0 = L.label h1) || decide (L.label h0 = L.label ((smoothInv D s).forward h1))
  have hUniSpec : ∀ s v, isUnifiedBool s v = true ↔ CrossingUnified D s v := by
    intro s v
    unfold isUnifiedBool CrossingUnified SameCircle
    dsimp only
    constructor
    · intro h
      cases h1 : decide ((canonicalOrbitLabeling (stateStep D s)).label ⟨4 * v.val + 0, _⟩ =
          (canonicalOrbitLabeling (stateStep D s)).label ⟨4 * v.val + 1, _⟩) with
      | true => exact Or.inl (of_decide_eq_true h1)
      | false =>
          rw [h1] at h
          exact Or.inr (of_decide_eq_true h)
    · intro h
      rcases h with h1 | h2
      · rw [decide_eq_true h1]; rfl
      · rw [decide_eq_true h2]
        cases decide ((canonicalOrbitLabeling (stateStep D s)).label ⟨4 * v.val + 0, by have := v.isLt; omega0⟩ =
          (canonicalOrbitLabeling (stateStep D s)).label ⟨4 * v.val + 1, by have := v.isLt; omega0⟩) <;> rfl
  -- Bounded search for a false non-unified crossing
  let rec findMergeable (s : Fin D.crossings → Bool) :
      (k : Nat) → k ≤ D.crossings →
      (∃ v : Fin D.crossings, s v = false ∧ ¬ CrossingUnified D s v) ∨
      (∀ v : Fin D.crossings, v.val < k → s v = false → CrossingUnified D s v)
    | 0, _ => Or.inr (fun v hv => False.elim (Nat.not_lt_zero v.val hv))
    | k + 1, hk =>
        match findMergeable s k (Nat.le_of_succ_le hk) with
        | Or.inl hEx => Or.inl hEx
        | Or.inr hPrev =>
            let vk : Fin D.crossings := ⟨k, hk⟩
            match hSv : s vk with
            | true =>
                Or.inr (fun v hv hF => by
                  by_cases hEq : v.val = k
                  · have hV : v = vk := Fin.ext hEq
                    rw [hV, hSv] at hF; cases hF
                  · exact hPrev v (by omega0) hF)
            | false =>
                match hU : isUnifiedBool s vk with
                | false =>
                    Or.inl ⟨vk, hSv, fun hUni => by
                      have hT := (hUniSpec s vk).mpr hUni
                      rw [hU] at hT; cases hT⟩
                | true =>
                    Or.inr (fun v hv hF => by
                      by_cases hEq : v.val = k
                      · have hV : v = vk := Fin.ext hEq
                        rw [hV]; exact (hUniSpec s vk).mp hU
                      · exact hPrev v (by omega0) hF)
  -- Greedy induction on countFalse D.crossings s
  have hGreedy : ∀ (fuel : Nat) (s : Fin D.crossings → Bool),
      countFalse D.crossings s ≤ fuel →
      (∀ v, s v = true → CrossingUnified D s v) →
      ∃ s', stateCircles D s' + countTrue D.crossings s' =
          stateCircles D s + countTrue D.crossings s ∧
        ∀ v : Fin D.crossings, CrossingUnified D s' v := by
    intro fuel
    induction fuel with
    | zero =>
        intro s hFuel hTrueUni
        unfold countFalse at hFuel
        have hLe := countTrue_le s
        refine ⟨s, rfl, fun v => ?_⟩
        cases hSv : s v with
        | true => exact hTrueUni v hSv
        | false =>
            have h1 := countTrue_flip_false s v hSv
            have h2 := countTrue_le (flipState s v)
            exact False.elim (by omega0)
    | succ fuel ih =>
        intro s hFuel hTrueUni
        rcases findMergeable s D.crossings (Nat.le_refl _) with ⟨v, hSv, hNot⟩ | hAllFalse
        · have ⟨hDrop, hUniV, hPres⟩ := flip_nonunified_merges D s v hNot
          have hCnt := countTrue_flip_false s v hSv
          have hFuel' : countFalse D.crossings (flipState s v) ≤ fuel := by
            unfold countFalse at hFuel ⊢; omega0
          have hTrueUni' : ∀ u, flipState s v u = true → CrossingUnified D (flipState s v) u := by
            intro u hu
            by_cases huv : u = v
            · rw [huv]; exact hUniV
            · unfold flipState at hu
              rw [ite_eq_right huv] at hu
              exact hPres _ _ (hTrueUni u hu)
          rcases ih (flipState s v) hFuel' hTrueUni' with ⟨s', hEq', hAll'⟩
          exact ⟨s', by omega0, hAll'⟩
        · refine ⟨s, rfl, fun v => ?_⟩
          cases hSv : s v with
          | true => exact hTrueUni v hSv
          | false => exact hAllFalse v v.isLt hSv
  rcases hGreedy D.crossings (allAState D) (by unfold countFalse; omega0)
      (fun _ h => by cases h) with ⟨s', hInv, hAllUni⟩
  have hCountA : countTrue D.crossings (allAState D) = 0 := countTrue_allA D.crossings
  rw [hCountA] at hInv
  -- At s', every connected component of the crossing graph lies in one undirected circle
  have hReachCircle : ∀ {u v : Fin D.crossings}, CrossingReach D u v →
      SameCircle D s' ⟨4 * u.val, by have := u.isLt; omega0⟩ ⟨4 * v.val, by have := v.isLt; omega0⟩ := by
    intro u v hR
    induction hR with
    | refl u => exact sameCircle_refl D s' _
    | @step u1 v1 w1 hadj _ ih =>
        rcases hadj with ⟨r, hr⟩
        have h1 := crossingUnified_all_offsets (hAllUni u1) ⟨0, by decide⟩ r
        let hu : Fin (4 * D.crossings) := ⟨4 * u1.val + r.val, by have := u1.isLt; have := r.isLt; omega0⟩
        have h2 := sameCircle_edge D s' hu
        let hv := (edgeInv D).forward hu
        let r' : Fin 4 := ⟨hv.val % 4, by omega0⟩
        have hvEq : hv = ⟨4 * v1.val + r'.val, by have := v1.isLt; have := r'.isLt; omega0⟩ := by
          apply Fin.ext
          have hV : v1.val = hv.val / 4 := (congrArg Fin.val hr).symm
          change hv.val = 4 * v1.val + hv.val % 4
          omega0
        have h3 : SameCircle D s' hv ⟨4 * v1.val, by have := v1.isLt; omega0⟩ := by
          rw [hvEq]
          exact crossingUnified_all_offsets (hAllUni v1) r' ⟨0, by decide⟩
        exact sameCircle_trans h1 (sameCircle_trans h2 (sameCircle_trans h3 ih))
  -- Therefore stateCircles D s' ≤ crossingComponents D
  have hCircLeComp : stateCircles D s' ≤ crossingComponents D := by
    let L' := canonicalOrbitLabeling (stateStep D s')
    let C' := orbitCount (stateStep D s')
    let invOrb (c : Fin C') : Fin C' := L'.label ((smoothInv D s').forward (pickRep L' c))
    have hInvInv : ∀ c, invOrb (invOrb c) = c := by
      intro c; dsimp only [invOrb]
      have hEq := sameCircle_smooth_respect D s' (pickRep_spec L' (invOrb c))
      rw [hEq, smoothInv_forward_inv, pickRep_spec L' c]
    have hInvFpf : ∀ c, invOrb c ≠ c := by
      intro c hEq; dsimp only [invOrb] at hEq
      have hSame : L'.label (pickRep L' c) = L'.label ((smoothInv D s').forward (pickRep L' c)) :=
        (pickRep_spec L' c).trans hEq.symm
      rcases L'.separated (pickRep L' c) ((smoothInv D s').forward (pickRep L' c)) hSame with ⟨m, hm⟩
      exact involutions_step_ne_alpha (smoothInv D s') (edgeInv D)
        (smoothInvFwd_inv D s') (edgeInvFwd_inv D)
        (smoothInv_fpf D s') (edgeInv_fpf D) m (pickRep L' c) hm
    -- Filter to the canonical lower half of orbit pairs (c.val < (invOrb c).val): cardinality = stateCircles D s'
    let p : Fin C' → Bool := fun c => decide (c.val < (invOrb c).val)
    let q : Fin C' → Bool := fun c => decide ((invOrb c).val < c.val)
    have hpq : ∀ c, (p c = true ∧ q c = false) ∨ (p c = false ∧ q c = true) := fun c => by
      have hNe : c.val ≠ (invOrb c).val := fun h => hInvFpf c (Fin.ext h.symm)
      by_cases hLt : c.val < (invOrb c).val
      · exact Or.inl ⟨decide_eq_true hLt, decide_eq_false (by omega0)⟩
      · exact Or.inr ⟨decide_eq_false hLt, decide_eq_true (by omega0)⟩
    have hSumPQ : (listFilter p (allFin C')).length + (listFilter q (allFin C')).length = C' :=
      (listFilter_length_add p q (allFin C') hpq).trans (allFin_length C')
    have hInvInj : ∀ a b, invOrb a = invOrb b → a = b := fun a b h => by
      have h2 := congrArg invOrb h; rw [hInvInv a, hInvInv b] at h2; exact h2
    have hLePQ : (listFilter p (allFin C')).length ≤ (listFilter q (allFin C')).length :=
      length_le_of_distinct_inj invOrb hInvInj (distinct_listFilter p (distinct_allFin C')) (fun c hc => by
        have hLt : c.val < (invOrb c).val := of_decide_eq_true ((mem_listFilter_iff p).mp hc).2
        exact (mem_listFilter_iff q).mpr ⟨mem_allFin (invOrb c), decide_eq_true (by rw [hInvInv c]; exact hLt)⟩)
    have hLeQP : (listFilter q (allFin C')).length ≤ (listFilter p (allFin C')).length :=
      length_le_of_distinct_inj invOrb hInvInj (distinct_listFilter q (distinct_allFin C')) (fun c hc => by
        have hLt : (invOrb c).val < c.val := of_decide_eq_true ((mem_listFilter_iff q).mp hc).2
        exact (mem_listFilter_iff p).mpr ⟨mem_allFin (invOrb c), decide_eq_true (by rw [hInvInv c]; exact hLt)⟩)
    have hHalfLen : (listFilter p (allFin C')).length = stateCircles D s' := by
      have hT := two_mul_stateCircles D s'
      omega0
    -- Map each lower-half orbit c to the minCompRep of the crossing of pickRep L' c
    -- First define an explicit minCompRep function for any crossing
    let pickMinRep (v : Fin D.crossings) : Fin D.crossings :=
      pickMinRepAux D v D.crossings (Nat.le_refl _)
    have hPickMinSpec : ∀ v : Fin D.crossings,
        isMinCompRep D (pickMinRep v) = true ∧ CrossingReach D (pickMinRep v) v := by
      intro v
      rcases exists_minCompRep D v with ⟨r0, hr0Min, hr0Reach⟩
      have hGo : ∀ (k : Nat) (hk : k ≤ D.crossings),
          (r0.val < k → isMinCompRep D (pickMinRepAux D v k hk) = true ∧
            CrossingReach D (pickMinRepAux D v k hk) v) ∧
          (isMinCompRep D (pickMinRepAux D v k hk) = true →
            CrossingReach D (pickMinRepAux D v k hk) v) := by
        intro k
        induction k with
        | zero =>
            intro _
            refine ⟨fun h => False.elim (Nat.not_lt_zero r0.val h), fun _ => CrossingReach.refl v⟩
        | succ k ih =>
            intro hk
            have ⟨ih1, ih2⟩ := ih (Nat.le_of_succ_le hk)
            change (r0.val < k + 1 →
                isMinCompRep D (if isMinCompRep D ⟨k, hk⟩ && crossingReachBool D ⟨k, hk⟩ v then ⟨k, hk⟩
                  else pickMinRepAux D v k (Nat.le_of_succ_le hk)) = true ∧
                CrossingReach D (if isMinCompRep D ⟨k, hk⟩ && crossingReachBool D ⟨k, hk⟩ v then ⟨k, hk⟩
                  else pickMinRepAux D v k (Nat.le_of_succ_le hk)) v) ∧
              (isMinCompRep D (if isMinCompRep D ⟨k, hk⟩ && crossingReachBool D ⟨k, hk⟩ v then ⟨k, hk⟩
                  else pickMinRepAux D v k (Nat.le_of_succ_le hk)) = true →
                CrossingReach D (if isMinCompRep D ⟨k, hk⟩ && crossingReachBool D ⟨k, hk⟩ v then ⟨k, hk⟩
                  else pickMinRepAux D v k (Nat.le_of_succ_le hk)) v)
            cases hCond : (isMinCompRep D ⟨k, hk⟩ && crossingReachBool D ⟨k, hk⟩ v) with
            | true =>
                have hM : isMinCompRep D ⟨k, hk⟩ = true := by
                  cases h1 : isMinCompRep D ⟨k, hk⟩ with
                  | true => rfl
                  | false => rw [h1] at hCond; cases hCond
                have hR : crossingReachBool D ⟨k, hk⟩ v = true := by
                  rw [hM] at hCond; exact hCond
                have hReach := crossingReachMask_sound D ⟨k, hk⟩ D.crossings v hR
                exact ⟨fun _ => ⟨hM, hReach⟩, fun _ => hReach⟩
            | false =>
                refine ⟨fun hrk => ?_, ih2⟩
                by_cases hEq : r0.val = k
                · have hR0 : r0 = ⟨k, hk⟩ := Fin.ext hEq
                  rw [← hR0, hr0Min, crossingReachBool_complete hr0Reach] at hCond
                  cases hCond
                · exact ih1 (by omega0)
      exact (hGo D.crossings (Nat.le_refl _)).1 r0.isLt
    -- Map each lower-half orbit c to pickMinRep (crossing of pickRep L' c), which lands in minCompReps D
    let toComp (c : Fin C') : Fin D.crossings :=
      let h := pickRep L' c
      pickMinRep ⟨h.val / 4, by have := h.isLt; omega0⟩
    -- Prove length (listFilter p (allFin C')) ≤ (minCompReps D).length via distinct injection
    have hSubLen : ∀ {xs : List (Fin C')} {ys : List (Fin D.crossings)},
        listDistinct xs →
        (∀ c, c ∈ xs → p c = true) →
        (∀ c, c ∈ xs → toComp c ∈ ys) →
        (∀ c₁ c₂, c₁ ∈ xs → c₂ ∈ xs → toComp c₁ = toComp c₂ → c₁ = c₂) →
        xs.length ≤ ys.length := by
      intro xs
      induction xs with
      | nil => intro _ _ _ _ _; exact Nat.zero_le _
      | cons c rest ih =>
          intro ys ⟨hNotMem, hDist⟩ hP hIn hInj
          have hcIn : toComp c ∈ ys := hIn c List.mem_cons_self
          have hRec := ih (ys := removeOne (toComp c) ys) hDist
            (fun x hx => hP x (List.mem_cons_of_mem _ hx))
            (fun x hx => by
              have hNe : toComp x ≠ toComp c := fun hEq =>
                hNotMem (hInj x c (List.mem_cons_of_mem _ hx) List.mem_cons_self hEq ▸ hx)
              exact mem_removeOne_of_ne hNe (hIn x (List.mem_cons_of_mem _ hx)))
            (fun x y hx hy => hInj x y (List.mem_cons_of_mem _ hx) (List.mem_cons_of_mem _ hy))
          have hLen := removeOne_length_of_mem hcIn
          change rest.length + 1 ≤ ys.length
          omega0
    have hInjOnP : ∀ c₁ c₂ : Fin C', c₁ ∈ listFilter p (allFin C') → c₂ ∈ listFilter p (allFin C') →
        toComp c₁ = toComp c₂ → c₁ = c₂ := by
      intro c₁ c₂ hc₁ hc₂ hEq
      have hp1 : c₁.val < (invOrb c₁).val := of_decide_eq_true ((mem_listFilter_iff p).mp hc₁).2
      have hp2 : c₂.val < (invOrb c₂).val := of_decide_eq_true ((mem_listFilter_iff p).mp hc₂).2
      let h1 := pickRep L' c₁
      let h2 := pickRep L' c₂
      let v1 : Fin D.crossings := ⟨h1.val / 4, by have := h1.isLt; omega0⟩
      let v2 : Fin D.crossings := ⟨h2.val / 4, by have := h2.isLt; omega0⟩
      have hR1 := (hPickMinSpec v1).2
      have hR2 := (hPickMinSpec v2).2
      have hR12 : CrossingReach D v1 v2 := by
        have hEq' : pickMinRep v1 = pickMinRep v2 := hEq
        rw [hEq'] at hR1
        exact crossingReach_trans (crossingReach_symm hR1) hR2
      have hC1 : SameCircle D s' h1 ⟨4 * v1.val, by have := v1.isLt; omega0⟩ := by
        have hSub : h1 = ⟨4 * v1.val + h1.val % 4, by have := v1.isLt; omega0⟩ :=
          Fin.ext (by change h1.val = 4 * (h1.val / 4) + h1.val % 4; omega0)
        rw [hSub]
        exact crossingUnified_all_offsets (hAllUni v1) ⟨h1.val % 4, by omega0⟩ ⟨0, by decide⟩
      have hC2 : SameCircle D s' ⟨4 * v2.val, by have := v2.isLt; omega0⟩ h2 := by
        have hSub : h2 = ⟨4 * v2.val + h2.val % 4, by have := v2.isLt; omega0⟩ :=
          Fin.ext (by change h2.val = 4 * (h2.val / 4) + h2.val % 4; omega0)
        rw [hSub]
        exact crossingUnified_all_offsets (hAllUni v2) ⟨0, by decide⟩ ⟨h2.val % 4, by omega0⟩
      have hSame12 := sameCircle_trans hC1 (sameCircle_trans (hReachCircle hR12) hC2)
      rcases hSame12 with hA | hB
      · rw [pickRep_spec L' c₁, pickRep_spec L' c₂] at hA
        exact hA
      · rw [pickRep_spec L' c₁] at hB
        have hEqInv : c₁ = invOrb c₂ := hB
        have hInv1 : invOrb c₁ = c₂ := by rw [hEqInv, hInvInv c₂]
        have hV1 : c₁.val = (invOrb c₂).val := congrArg Fin.val hEqInv
        have hV2 : (invOrb c₁).val = c₂.val := congrArg Fin.val hInv1
        exact False.elim (by omega0)
    have hBound := hSubLen (distinct_listFilter p (distinct_allFin C'))
      (fun c hc => ((mem_listFilter_iff p).mp hc).2)
      (fun c _ => mem_minCompReps_of_isMin D _ (hPickMinSpec _).1)
      hInjOnP
    rw [hHalfLen, minCompReps_length] at hBound
    exact hBound
  -- Combine: stateCircles allA = stateCircles s' + countTrue s' and
  -- stateCircles allB ≤ stateCircles s' + (D.crossings - countTrue s')
  -- Wait: use Hamming distance from s' to allB!
  have hToB : stateCircles D (allBState D) ≤ stateCircles D s' + countFalse D.crossings s' := by
    suffices ∀ (m : Nat) (t : Fin D.crossings → Bool), countFalse D.crossings t = m →
        stateCircles D (allBState D) ≤ stateCircles D t + m from this _ s' rfl
    intro m
    induction m with
    | zero =>
        intro t ht
        unfold countFalse at ht
        have hLe := countTrue_le t
        have hAllTrue : ∀ i, allBState D i = t i := fun i => by
          cases hi : t i with
          | true => rfl
          | false =>
              have h1 := countTrue_flip_false t i hi
              have h2 := countTrue_le (flipState t i)
              exact False.elim (by omega0)
        rw [stateCircles_congr D hAllTrue]
        omega0
    | succ m ih =>
        intro t ht
        unfold countFalse at ht
        have hLe := countTrue_le t
        rcases exists_false_of_countTrue_lt t (by omega0) with ⟨k, hk⟩
        have hCnt := countTrue_flip_false t k hk
        have hRec := ih (flipState t k) (by unfold countFalse; omega0)
        have ⟨_, hDiff⟩ := stateCircles_flip_diff D t k
        omega0
  unfold countFalse at hToB
  have hLe := countTrue_le s'
  omega0

/-- **Sharp Kauffman–Murasugi–Thistlethwaite `4c` Kauffman-bracket span bound**:
for every connected crossing-graph diagram `D` with `D.trivialCircles = 0`,
`span (bracket D) ≤ 4 * D.crossings`. -/
theorem bracket_span_le_four_crossings (D : LinkDiagram)
    (hConn : crossingComponents D ≤ 1) (hTriv : D.trivialCircles = 0) :
    span (bracket D) ≤ 4 * D.crossings := by
  have hDual := bracket_span_le_dual D
  have hEuler := stateCircles_allA_add_allB_le D
  unfold totalCircles at hDual
  rw [hTriv] at hDual
  cases hc : D.crossings with
  | zero =>
      have hZ1 : stateCircles D (allAState D) = 0 := by have := stateCircles_le D (allAState D); omega0
      have hZ2 : stateCircles D (allBState D) = 0 := by have := stateCircles_le D (allBState D); omega0
      rw [hZ1, hZ2, hc] at hDual
      omega0
  | succ c' =>
      have hPosA := stateCircles_pos_of_crossings_pos D (by omega0) (allAState D)
      have hPosB := stateCircles_pos_of_crossings_pos D (by omega0) (allBState D)
      omega0

end

end Purelib.Topology.Knot.Invariants.KauffmanBracket.SpanBound
