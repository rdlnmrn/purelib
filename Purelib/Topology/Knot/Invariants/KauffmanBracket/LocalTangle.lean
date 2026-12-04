module

public import Purelib.Polynomial.Laurent.Integer
public import Purelib.Topology.Knot.Invariants.KauffmanBracket.Basic
import Purelib.Data.Fin.Bijection.Iteration
import Purelib.Data.Fin.Bijection.Search
import Purelib.Tactic.QuotientFreeOmega

/-!
# Local-tangle transfer for the Kauffman bracket

Establishes the universal local-tangle orbit-counting transfer theorem
(`orbitCount_of_localTangle`) and the five Kauffman polynomial identities used by
`Reidemeister.lean` and `SlideR3.lean` to reduce finite internal tangle comparisons to
kernel-checked `decide` certificates.
-/

namespace Purelib.Topology.Knot.Invariants.KauffmanBracket.LocalTangle

open Purelib.Data.Fin
open Purelib.Data.Fin.Bijection
open Purelib.Data.Fin.Bijection.Basic
open Purelib.Polynomial.Laurent.Integer
open Purelib.Topology.Knot.Braid
open Purelib.Topology.Knot.Diagram.Basic
open Purelib.Topology.Knot.Invariants.KauffmanBracket.Basic
open Purelib.Topology.Knot.Invariants.KauffmanBracket.Orbits

public section

/-! ## Fundamental Kauffman algebraic identities -/

/-- Positive Reidemeister I identity: `A · d + A⁻¹ = -A³`. -/
theorem kauffman_r1_pos :
    add (mul (varPow 1) kauffmanD) (varPow (-1)) = negA3Pow 1 := by
  decide

/-- Negative Reidemeister I identity: `A + A⁻¹ · d = -A⁻³`. -/
theorem kauffman_r1_neg :
    add (varPow 1) (mul (varPow (-1)) kauffmanD) = negA3Pow (-1) := by
  decide

/-- Reidemeister II cancellation identity: `A² + A⁻² + d = 0`. -/
theorem kauffman_r2_cancel :
    add (add (varPow 2) (varPow (-2))) kauffmanD = zero := by
  decide

/-- Reidemeister III positive reduction: `A + A + A⁻¹ · d + A⁻³ = A`. -/
theorem kauffman_r3_pos :
    add (add (add (varPow 1) (varPow 1)) (mul (varPow (-1)) kauffmanD)) (varPow (-3)) = varPow 1 := by
  decide

/-- Reidemeister III negative reduction: `A⁻¹ + A⁻¹ + A · d + A³ = A⁻¹`. -/
theorem kauffman_r3_neg :
    add (add (add (varPow (-1)) (varPow (-1))) (mul (varPow 1) kauffmanD)) (varPow 3) = varPow (-1) := by
  decide

/-! ## Universal local-tangle orbit-transfer theorem -/

/-- One internal step inside a `(k + j)`-slot local tangle (`0..k-1` boundary, `k..k+j-1` internal). -/
@[expose] def tangleStep {k j : Nat} (intEdge : Fin j → Fin j)
    (S : Fin (k + j) → Fin (k + j)) (u : Fin (k + j)) : Fin (k + j) :=
  if h : u.val < k then u
  else S ⟨k + (intEdge ⟨u.val - k, by have := u.isLt; omega0⟩).val,
    by have := (intEdge ⟨u.val - k, by have := u.isLt; omega0⟩).isLt; omega0⟩

/-- Iterates `tangleStep` `steps` times. -/
@[expose] def tangleIter {k j : Nat} (intEdge : Fin j → Fin j)
    (S : Fin (k + j) → Fin (k + j)) : Nat → Fin (k + j) → Fin (k + j)
  | 0, u => u
  | m + 1, u => tangleStep intEdge S (tangleIter intEdge S m u)

/-- Follows `tangleStep` up to `fuel` steps to find a boundary exit slot (`< k`), if any. -/
@[expose] def tangleExit {k j : Nat} (intEdge : Fin j → Fin j)
    (S : Fin (k + j) → Fin (k + j)) : Nat → Fin (k + j) → Option (Fin k)
  | 0, u => if h : u.val < k then some ⟨u.val, h⟩ else none
  | m + 1, u =>
      if h : u.val < k then some ⟨u.val, h⟩
      else tangleExit intEdge S m (tangleStep intEdge S u)

private theorem tangleExit_some_spec {k j : Nat} (intEdge : Fin j → Fin j)
    (S : Fin (k + j) → Fin (k + j)) :
    ∀ (fuel : Nat) (u : Fin (k + j)) (b : Fin k),
      tangleExit intEdge S fuel u = some b →
      ∃ s : Nat, tangleIter intEdge S s u = ⟨b.val, by have := b.isLt; omega0⟩
  | 0, u, b, h => by
      change (if hLt : u.val < k then some ⟨u.val, hLt⟩ else none) = some b at h
      by_cases hLt : u.val < k
      · rw [dite_eq_left hLt] at h
        have hB : (⟨u.val, hLt⟩ : Fin k) = b := Option.some.inj h
        have hV : u.val = b.val := congrArg Fin.val hB
        exact ⟨0, Fin.ext hV⟩
      · rw [dite_eq_right hLt] at h; cases h
  | m + 1, u, b, h => by
      change (if hLt : u.val < k then some ⟨u.val, hLt⟩
        else tangleExit intEdge S m (tangleStep intEdge S u)) = some b at h
      by_cases hLt : u.val < k
      · rw [dite_eq_left hLt] at h
        have hB : (⟨u.val, hLt⟩ : Fin k) = b := Option.some.inj h
        have hV : u.val = b.val := congrArg Fin.val hB
        exact ⟨0, Fin.ext hV⟩
      · rw [dite_eq_right hLt] at h
        rcases tangleExit_some_spec intEdge S m (tangleStep intEdge S u) b h with ⟨s, hs⟩
        refine ⟨s + 1, ?_⟩
        have hShift : ∀ (t : Nat) (v : Fin (k + j)),
            tangleIter intEdge S (t + 1) v = tangleIter intEdge S t (tangleStep intEdge S v) := by
          intro t
          induction t with
          | zero => intro v; rfl
          | succ t ih =>
              intro v
              change tangleStep intEdge S (tangleIter intEdge S (t + 1) v) =
                tangleStep intEdge S (tangleIter intEdge S t (tangleStep intEdge S v))
              rw [ih v]
        rw [hShift s u, hs]

private theorem tangleExit_step_eq {k j : Nat} (intEdge : Fin j → Fin j)
    (S : Fin (k + j) → Fin (k + j)) (u : Fin (k + j)) (hInt : ¬ (u.val < k))
    (fuel : Nat) (b b' : Fin k)
    (h1 : tangleExit intEdge S fuel u = some b)
    (h2 : tangleExit intEdge S fuel (tangleStep intEdge S u) = some b') :
    b = b' := by
  have hDet : ∀ (f₁ f₂ : Nat) (v : Fin (k + j)) (x y : Fin k),
      tangleExit intEdge S f₁ v = some x → tangleExit intEdge S f₂ v = some y → x = y := by
    intro f₁
    induction f₁ with
    | zero =>
        intro f₂ v x y hx hy
        change (if hLt : v.val < k then some ⟨v.val, hLt⟩ else none) = some x at hx
        by_cases hLt : v.val < k
        · rw [dite_eq_left hLt] at hx
          cases f₂ with
          | zero =>
              change (if hLt' : v.val < k then some ⟨v.val, hLt'⟩ else none) = some y at hy
              rw [dite_eq_left hLt] at hy
              exact (Option.some.inj hx).symm.trans (Option.some.inj hy)
          | succ f₂' =>
              change (if hLt' : v.val < k then some ⟨v.val, hLt'⟩ else _) = some y at hy
              rw [dite_eq_left hLt] at hy
              exact (Option.some.inj hx).symm.trans (Option.some.inj hy)
        · rw [dite_eq_right hLt] at hx; cases hx
    | succ f₁' ih =>
        intro f₂ v x y hx hy
        change (if hLt : v.val < k then some ⟨v.val, hLt⟩ else tangleExit intEdge S f₁' (tangleStep intEdge S v)) =
          some x at hx
        by_cases hLt : v.val < k
        · rw [dite_eq_left hLt] at hx
          cases f₂ with
          | zero =>
              change (if hLt' : v.val < k then some ⟨v.val, hLt'⟩ else none) = some y at hy
              rw [dite_eq_left hLt] at hy
              exact (Option.some.inj hx).symm.trans (Option.some.inj hy)
          | succ f₂' =>
              change (if hLt' : v.val < k then some ⟨v.val, hLt'⟩ else _) = some y at hy
              rw [dite_eq_left hLt] at hy
              exact (Option.some.inj hx).symm.trans (Option.some.inj hy)
        · rw [dite_eq_right hLt] at hx
          cases f₂ with
          | zero =>
              change (if hLt' : v.val < k then some ⟨v.val, hLt'⟩ else none) = some y at hy
              rw [dite_eq_right hLt] at hy; cases hy
          | succ f₂' =>
              change (if hLt' : v.val < k then some ⟨v.val, hLt'⟩
                else tangleExit intEdge S f₂' (tangleStep intEdge S v)) = some y at hy
              rw [dite_eq_right hLt] at hy
              exact ih f₂' (tangleStep intEdge S v) x y hx hy
  cases fuel with
  | zero =>
      change (if hLt : u.val < k then some ⟨u.val, hLt⟩ else none) = some b at h1
      rw [dite_eq_right hInt] at h1; cases h1
  | succ f =>
      change (if hLt : u.val < k then some ⟨u.val, hLt⟩
        else tangleExit intEdge S f (tangleStep intEdge S u)) = some b at h1
      rw [dite_eq_right hInt] at h1
      exact hDet f (f + 1) (tangleStep intEdge S u) b b' h1 h2

/-- Checks whether `u` reaches `target` within `fuel` iterations of `tangleStep`. -/
@[expose] def tangleReaches {k j : Nat} (intEdge : Fin j → Fin j)
    (S : Fin (k + j) → Fin (k + j)) : Nat → Fin (k + j) → Fin (k + j) → Bool
  | 0, u, target => decide (u = target)
  | m + 1, u, target => decide (u = target) || tangleReaches intEdge S m (tangleStep intEdge S u) target

private theorem tangleReaches_spec {k j : Nat} (intEdge : Fin j → Fin j)
    (S : Fin (k + j) → Fin (k + j)) :
    ∀ (fuel : Nat) (u target : Fin (k + j)),
      tangleReaches intEdge S fuel u target = true →
      ∃ s : Nat, tangleIter intEdge S s u = target
  | 0, u, target, h => ⟨0, of_decide_eq_true h⟩
  | m + 1, u, target, h => by
      change (decide (u = target) || tangleReaches intEdge S m (tangleStep intEdge S u) target) = true at h
      by_cases hEq : u = target
      · exact ⟨0, hEq⟩
      · rw [decide_eq_false hEq] at h
        change tangleReaches intEdge S m (tangleStep intEdge S u) target = true at h
        rcases tangleReaches_spec intEdge S m (tangleStep intEdge S u) target h with ⟨s, hs⟩
        refine ⟨s + 1, ?_⟩
        have hShift : ∀ (t : Nat) (v : Fin (k + j)),
            tangleIter intEdge S (t + 1) v = tangleIter intEdge S t (tangleStep intEdge S v) := by
          intro t
          induction t with
          | zero => intro v; rfl
          | succ t ih =>
              intro v
              change tangleStep intEdge S (tangleIter intEdge S (t + 1) v) =
                tangleStep intEdge S (tangleIter intEdge S t (tangleStep intEdge S v))
              rw [ih v]
        rw [hShift s u, hs]

set_option genInjectivity false in
/-- Finite decidable certificate asserting that two local smoothing involutions `S₁, S₂`
on a `(k + j)`-slot tangle have identical boundary pairings and `K₁` vs `K₂` internal orbits. -/
structure LocalTangleCert (k j K₁ K₂ : Nat) (intEdge : Fin j → Fin j)
    (S₁ S₂ : Fin (k + j) → Fin (k + j)) where
  /-- Representatives of the `K₁` closed internal orbits of `S₁`. -/
  rep₁ : Fin K₁ → Fin (k + j)
  /-- Representatives of the `K₂` closed internal orbits of `S₂`. -/
  rep₂ : Fin K₂ → Fin (k + j)
  /-- Internal orbit assignment for trapped slots of `S₁`. -/
  orb₁ : Fin (k + j) → Option (Fin K₁)
  /-- Internal orbit assignment for trapped slots of `S₂`. -/
  orb₂ : Fin (k + j) → Option (Fin K₂)
  /-- Every boundary entry exits at the exact same boundary slot under both `S₁` and `S₂`. -/
  boundary_match : ∀ b : Fin k,
    ∃ bOut : Fin k,
      tangleExit intEdge S₁ (k + j) (S₁ ⟨b.val, by have := b.isLt; omega0⟩) = some bOut ∧
      tangleExit intEdge S₂ (k + j) (S₂ ⟨b.val, by have := b.isLt; omega0⟩) = some bOut
  /-- `rep₁ r` is internal (trapped) and assigned orbit `r`. -/
  rep₁_spec : ∀ r : Fin K₁,
    tangleExit intEdge S₁ (k + j) (rep₁ r) = none ∧ orb₁ (rep₁ r) = some r
  /-- `rep₂ r` is internal (trapped) and assigned orbit `r`. -/
  rep₂_spec : ∀ r : Fin K₂,
    tangleExit intEdge S₂ (k + j) (rep₂ r) = none ∧ orb₂ (rep₂ r) = some r
  /-- Every slot `u` of `S₁` either exits at a boundary or is trapped in a closed orbit `orb₁ u`. -/
  slot₁_spec : ∀ u : Fin (k + j),
    (∃ bOut : Fin k, tangleExit intEdge S₁ (k + j) u = some bOut ∧
      (u.val < k ∨ tangleExit intEdge S₁ (k + j) (tangleStep intEdge S₁ u) = some bOut)) ∨
    (tangleExit intEdge S₁ (k + j) u = none ∧
      tangleExit intEdge S₁ (k + j) (tangleStep intEdge S₁ u) = none ∧
      ∃ r : Fin K₁, orb₁ u = some r ∧ orb₁ (tangleStep intEdge S₁ u) = some r ∧
        tangleReaches intEdge S₁ (k + j) u (rep₁ r) = true)
  /-- Every slot `u` of `S₂` either exits at a boundary or is trapped in a closed orbit `orb₂ u`. -/
  slot₂_spec : ∀ u : Fin (k + j),
    (∃ bOut : Fin k, tangleExit intEdge S₂ (k + j) u = some bOut ∧
      (u.val < k ∨ tangleExit intEdge S₂ (k + j) (tangleStep intEdge S₂ u) = some bOut)) ∨
    (tangleExit intEdge S₂ (k + j) u = none ∧
      tangleExit intEdge S₂ (k + j) (tangleStep intEdge S₂ u) = none ∧
      ∃ r : Fin K₂, orb₂ u = some r ∧ orb₂ (tangleStep intEdge S₂ u) = some r ∧
        tangleReaches intEdge S₂ (k + j) u (rep₂ r) = true)

/-- Helper locating whether `h : Fin N` lies in the image of `loc : Fin m → Fin N`. -/
@[expose] def findSlot {m N : Nat} (loc : Fin m → Fin N) (h : Fin N) : Option (Fin m) :=
  let rec go : (idx : Nat) → idx ≤ m → Option (Fin m)
    | 0, _ => none
    | idx + 1, hLe =>
        if loc ⟨idx, by omega0⟩ = h then some ⟨idx, by omega0⟩
        else go idx (by omega0)
  go m (Nat.le_refl m)

private theorem findSlot_some_eq {m N : Nat} (loc : Fin m → Fin N) (h : Fin N) (u : Fin m)
    (hFind : findSlot loc h = some u) : loc u = h := by
  unfold findSlot at hFind
  suffices ∀ (idx : Nat) (hLe : idx ≤ m), findSlot.go loc h idx hLe = some u → loc u = h from
    this m (Nat.le_refl m) hFind
  intro idx
  induction idx with
  | zero => intro _ hEq; cases hEq
  | succ idx ih =>
      intro hLe hEq
      unfold findSlot.go at hEq
      by_cases hHit : loc ⟨idx, by omega0⟩ = h
      · rw [ite_eq_left hHit] at hEq
        have hU : (⟨idx, by omega0⟩ : Fin m) = u := Option.some.inj hEq
        rw [← hU]; exact hHit
      · rw [ite_eq_right hHit] at hEq
        exact ih (by omega0) hEq

private theorem findSlot_eq_some_of_inj {m N : Nat} (loc : Fin m → Fin N)
    (hInj : ∀ a b, loc a = loc b → a = b) (u : Fin m) :
    findSlot loc (loc u) = some u := by
  unfold findSlot
  have hGo : ∀ (idx : Nat) (hLe : idx ≤ m), u.val < idx → findSlot.go loc (loc u) idx hLe = some u := by
    intro idx
    induction idx with
    | zero => intro _ hLt; exact False.elim (Nat.not_lt_zero u.val hLt)
    | succ idx ih =>
        intro hLe hLt
        unfold findSlot.go
        by_cases hEq : loc ⟨idx, by omega0⟩ = loc u
        · rw [ite_eq_left hEq]
          exact congrArg some (hInj _ _ hEq)
        · rw [ite_eq_right hEq]
          have hNe : u.val ≠ idx := fun hV => hEq (congrArg loc (Fin.ext hV.symm))
          exact ih (by omega0) (by omega0)
  exact hGo m (Nat.le_refl m) u.isLt

private theorem findSlot_none_iff {m N : Nat} (loc : Fin m → Fin N) (h : Fin N) :
    findSlot loc h = none → ∀ u : Fin m, loc u ≠ h := by
  intro hNone u hEq
  unfold findSlot at hNone
  have hGo : ∀ (idx : Nat) (hLe : idx ≤ m), findSlot.go loc h idx hLe = none →
      ∀ v : Fin m, v.val < idx → loc v ≠ h := by
    intro idx
    induction idx with
    | zero => intro _ _ v hv; exact False.elim (Nat.not_lt_zero v.val hv)
    | succ idx ih =>
        intro hLe hN v hv
        unfold findSlot.go at hN
        by_cases hHit : loc ⟨idx, by omega0⟩ = h
        · rw [ite_eq_left hHit] at hN; cases hN
        · rw [ite_eq_right hHit] at hN
          by_cases hV : v.val = idx
          · have hVe : v = ⟨idx, by omega0⟩ := Fin.ext hV
            rw [hVe]; exact hHit
          · exact ih (by omega0) hN v (by omega0)
  exact hGo m (Nat.le_refl m) hNone u u.isLt hEq

/-- Universal local-tangle orbit-count transfer theorem: if two smoothing bijections `bigS₁, bigS₂`
agree outside an embedded `(k + j)`-slot tangle `loc` sharing edge involution `E`, and a finite
`LocalTangleCert` certifies matching boundary pairings and `K₁` vs `K₂` internal orbits, then
`orbitCount (comp bigS₁ E) + K₂ = orbitCount (comp bigS₂ E) + K₁`. -/
theorem orbitCount_of_localTangle {N k j K₁ K₂ : Nat}
    (E bigS₁ bigS₂ : Bijection N N)
    (loc : Fin (k + j) → Fin N)
    (hLocInj : ∀ a b, loc a = loc b → a = b)
    (intEdge : Fin j → Fin j)
    (S₁ S₂ : Fin (k + j) → Fin (k + j))
    (hIntEdge : ∀ i : Fin j,
      E.forward (loc ⟨k + i.val, by have := i.isLt; omega0⟩) =
        loc ⟨k + (intEdge i).val, by have := (intEdge i).isLt; omega0⟩)
    (hS₁Loc : ∀ u, bigS₁.forward (loc u) = loc (S₁ u))
    (hS₂Loc : ∀ u, bigS₂.forward (loc u) = loc (S₂ u))
    (hExtS : ∀ h : Fin N, (∀ u, loc u ≠ h) → bigS₁.forward h = bigS₂.forward h)
    (cert : LocalTangleCert k j K₁ K₂ intEdge S₁ S₂) :
    orbitCount (Bijection.comp bigS₁ E) + K₂ = orbitCount (Bijection.comp bigS₂ E) + K₁ := by
  have hIntEdgeInj : ∀ i₁ i₂ : Fin j, intEdge i₁ = intEdge i₂ → i₁ = i₂ := by
    intro i₁ i₂ hEq
    have hLocEq : E.forward (loc ⟨k + i₁.val, by have := i₁.isLt; omega0⟩) =
        E.forward (loc ⟨k + i₂.val, by have := i₂.isLt; omega0⟩) := by
      rw [hIntEdge i₁, hIntEdge i₂]
      exact congrArg loc (Fin.ext (by change k + (intEdge i₁).val = k + (intEdge i₂).val; rw [hEq]))
    have hPre := E.forward_injective hLocEq
    have hU := hLocInj _ _ hPre
    have hVal : k + i₁.val = k + i₂.val := congrArg Fin.val hU
    exact Fin.ext (by omega0)
  have hBoundOut : ∀ b : Fin k, ∀ i : Fin j,
      E.forward (loc ⟨b.val, by have := b.isLt; omega0⟩) ≠
        loc ⟨k + i.val, by have := i.isLt; omega0⟩ := by
    intro b i hEq
    obtain ⟨i₀, hi₀⟩ := fin_surjective_of_injective intEdge hIntEdgeInj i
    have hTarget : loc ⟨k + i.val, by have := i.isLt; omega0⟩ =
        E.forward (loc ⟨k + i₀.val, by have := i₀.isLt; omega0⟩) := by
      rw [hIntEdge i₀]; exact congrArg loc (Fin.ext (by change k + i.val = k + (intEdge i₀).val; rw [hi₀]))
    have hPre := E.forward_injective (hEq.trans hTarget)
    have hVal : b.val = k + i₀.val := congrArg Fin.val (hLocInj _ _ hPre)
    have := b.isLt
    omega0
  have hExtOut : ∀ h : Fin N, (∀ u, loc u ≠ h) → ∀ i : Fin j,
      E.forward h ≠ loc ⟨k + i.val, by have := i.isLt; omega0⟩ := by
    intro h hNotIn i hEq
    obtain ⟨i₀, hi₀⟩ := fin_surjective_of_injective intEdge hIntEdgeInj i
    have hTarget : loc ⟨k + i.val, by have := i.isLt; omega0⟩ =
        E.forward (loc ⟨k + i₀.val, by have := i₀.isLt; omega0⟩) := by
      rw [hIntEdge i₀]; exact congrArg loc (Fin.ext (by change k + i.val = k + (intEdge i₀).val; rw [hi₀]))
    have hPre := E.forward_injective (hEq.trans hTarget)
    exact hNotIn ⟨k + i₀.val, by have := i₀.isLt; omega0⟩ hPre.symm
  have hS₁Inj : ∀ u₁ u₂ : Fin (k + j), S₁ u₁ = S₁ u₂ → u₁ = u₂ := by
    intro u₁ u₂ hEq
    have hLocEq : bigS₁.forward (loc u₁) = bigS₁.forward (loc u₂) := by
      rw [hS₁Loc u₁, hS₁Loc u₂, hEq]
    exact hLocInj _ _ (bigS₁.forward_injective hLocEq)
  have hExtSOut : ∀ h : Fin N, (∀ u, loc u ≠ h) → ∀ u, loc u ≠ bigS₁.forward h := by
    intro h hNotIn u hEq
    obtain ⟨u₀, hu₀⟩ := fin_surjective_of_injective S₁ hS₁Inj u
    have hTarget : loc u = bigS₁.forward (loc u₀) := by rw [hS₁Loc u₀, hu₀]
    exact hNotIn u₀ (bigS₁.forward_injective (hTarget.symm.trans hEq))
  let f₁ := Bijection.comp bigS₁ E
  let f₂ := Bijection.comp bigS₂ E
  have hIterLoc₁ : ∀ (steps : Nat) (u : Fin (k + j)),
      (∀ t < steps, ¬ ((tangleIter intEdge S₁ t u).val < k)) →
      iterateForward f₁ steps (loc u) = loc (tangleIter intEdge S₁ steps u) := by
    intro steps
    induction steps with
    | zero => intro _ _; rfl
    | succ m ih =>
        intro u hAll
        have hPrev := ih u (fun t ht => hAll t (by omega0))
        have hNotLt : ¬ ((tangleIter intEdge S₁ m u).val < k) := hAll m (by omega0)
        rw [iterateForward_succ, hPrev]
        let v := tangleIter intEdge S₁ m u
        let iv : Fin j := ⟨v.val - k, by have := v.isLt; omega0⟩
        have hvEq : v = ⟨k + iv.val, by have := iv.isLt; omega0⟩ :=
          Fin.ext (by change v.val = k + (v.val - k); omega0)
        change bigS₁.forward (E.forward (loc v)) = loc (tangleStep intEdge S₁ v)
        rw [hvEq, hIntEdge iv, hS₁Loc]
        apply congrArg loc
        unfold tangleStep
        have hNot : ¬ ((⟨k + iv.val, by have := iv.isLt; omega0⟩ : Fin (k + j)).val < k) := by
          change ¬ (k + iv.val < k); omega0
        rw [dite_eq_right hNot]
        have hSub : (⟨(k + iv.val) - k, by have := iv.isLt; omega0⟩ : Fin j) = iv :=
          Fin.ext (by change k + iv.val - k = iv.val; omega0)
        apply congrArg S₁
        exact Fin.ext (by change k + (intEdge iv).val = k + (intEdge _).val; rw [hSub])
  have hIterLoc₂ : ∀ (steps : Nat) (u : Fin (k + j)),
      (∀ t < steps, ¬ ((tangleIter intEdge S₂ t u).val < k)) →
      iterateForward f₂ steps (loc u) = loc (tangleIter intEdge S₂ steps u) := by
    intro steps
    induction steps with
    | zero => intro _ _; rfl
    | succ m ih =>
        intro u hAll
        have hPrev := ih u (fun t ht => hAll t (by omega0))
        have hNotLt : ¬ ((tangleIter intEdge S₂ m u).val < k) := hAll m (by omega0)
        rw [iterateForward_succ, hPrev]
        let v := tangleIter intEdge S₂ m u
        let iv : Fin j := ⟨v.val - k, by have := v.isLt; omega0⟩
        have hvEq : v = ⟨k + iv.val, by have := iv.isLt; omega0⟩ :=
          Fin.ext (by change v.val = k + (v.val - k); omega0)
        change bigS₂.forward (E.forward (loc v)) = loc (tangleStep intEdge S₂ v)
        rw [hvEq, hIntEdge iv, hS₂Loc]
        apply congrArg loc
        unfold tangleStep
        have hNot : ¬ ((⟨k + iv.val, by have := iv.isLt; omega0⟩ : Fin (k + j)).val < k) := by
          change ¬ (k + iv.val < k); omega0
        rw [dite_eq_right hNot]
        have hSub : (⟨(k + iv.val) - k, by have := iv.isLt; omega0⟩ : Fin j) = iv :=
          Fin.ext (by change k + iv.val - k = iv.val; omega0)
        apply congrArg S₂
        exact Fin.ext (by change k + (intEdge iv).val = k + (intEdge _).val; rw [hSub])
  have hExitReach₁ : ∀ (fuel : Nat) (u : Fin (k + j)) (b : Fin k),
      tangleExit intEdge S₁ fuel u = some b →
      ∃ s : Nat, iterateForward f₁ s (loc u) = loc ⟨b.val, by have := b.isLt; omega0⟩ := by
    intro fuel
    induction fuel with
    | zero =>
        intro u b hEx
        change (if hLt : u.val < k then some ⟨u.val, hLt⟩ else none) = some b at hEx
        by_cases hLt : u.val < k
        · rw [dite_eq_left hLt] at hEx
          have hB : (⟨u.val, hLt⟩ : Fin k) = b := Option.some.inj hEx
          have hV : u.val = b.val := congrArg Fin.val hB
          exact ⟨0, congrArg loc (Fin.ext hV)⟩
        · rw [dite_eq_right hLt] at hEx; cases hEx
    | succ m ih =>
        intro u b hEx
        change (if hLt : u.val < k then some ⟨u.val, hLt⟩
          else tangleExit intEdge S₁ m (tangleStep intEdge S₁ u)) = some b at hEx
        by_cases hLt : u.val < k
        · rw [dite_eq_left hLt] at hEx
          have hB : (⟨u.val, hLt⟩ : Fin k) = b := Option.some.inj hEx
          have hV : u.val = b.val := congrArg Fin.val hB
          exact ⟨0, congrArg loc (Fin.ext hV)⟩
        · rw [dite_eq_right hLt] at hEx
          rcases ih (tangleStep intEdge S₁ u) b hEx with ⟨s, hs⟩
          refine ⟨1 + s, ?_⟩
          rw [iterateForward_add]
          have hOne : iterateForward f₁ 1 (loc u) = loc (tangleStep intEdge S₁ u) :=
            hIterLoc₁ 1 u (fun t ht => by have ht0 : t = 0 := (by omega0); rw [ht0]; exact hLt)
          rw [hOne, hs]
  have hExitReach₂ : ∀ (fuel : Nat) (u : Fin (k + j)) (b : Fin k),
      tangleExit intEdge S₂ fuel u = some b →
      ∃ s : Nat, iterateForward f₂ s (loc u) = loc ⟨b.val, by have := b.isLt; omega0⟩ := by
    intro fuel
    induction fuel with
    | zero =>
        intro u b hEx
        change (if hLt : u.val < k then some ⟨u.val, hLt⟩ else none) = some b at hEx
        by_cases hLt : u.val < k
        · rw [dite_eq_left hLt] at hEx
          have hB : (⟨u.val, hLt⟩ : Fin k) = b := Option.some.inj hEx
          have hV : u.val = b.val := congrArg Fin.val hB
          exact ⟨0, congrArg loc (Fin.ext hV)⟩
        · rw [dite_eq_right hLt] at hEx; cases hEx
    | succ m ih =>
        intro u b hEx
        change (if hLt : u.val < k then some ⟨u.val, hLt⟩
          else tangleExit intEdge S₂ m (tangleStep intEdge S₂ u)) = some b at hEx
        by_cases hLt : u.val < k
        · rw [dite_eq_left hLt] at hEx
          have hB : (⟨u.val, hLt⟩ : Fin k) = b := Option.some.inj hEx
          have hV : u.val = b.val := congrArg Fin.val hB
          exact ⟨0, congrArg loc (Fin.ext hV)⟩
        · rw [dite_eq_right hLt] at hEx
          rcases ih (tangleStep intEdge S₂ u) b hEx with ⟨s, hs⟩
          refine ⟨1 + s, ?_⟩
          rw [iterateForward_add]
          have hOne : iterateForward f₂ 1 (loc u) = loc (tangleStep intEdge S₂ u) :=
            hIterLoc₂ 1 u (fun t ht => by have ht0 : t = 0 := (by omega0); rw [ht0]; exact hLt)
          rw [hOne, hs]
  have hExitBound : ∀ (fuel : Nat) (S : Fin (k + j) → Fin (k + j)) (b : Fin k),
      tangleExit intEdge S fuel ⟨b.val, by have := b.isLt; omega0⟩ = some b := by
    intro fuel S b
    cases fuel with
    | zero =>
        change (if hLt : b.val < k then some ⟨b.val, hLt⟩ else none) = some b
        rw [dite_eq_left b.isLt]
    | succ m =>
        change (if hLt : b.val < k then some ⟨b.val, hLt⟩ else _) = some b
        rw [dite_eq_left b.isLt]
  have hTrapReach₁ : ∀ (fuel : Nat) (u target : Fin (k + j)),
      tangleExit intEdge S₁ (k + j) u = none →
      tangleReaches intEdge S₁ fuel u target = true →
      ∃ s : Nat, iterateForward f₁ s (loc u) = loc target := by
    intro fuel
    induction fuel with
    | zero => intro u target _ hR; exact ⟨0, congrArg loc (of_decide_eq_true hR)⟩
    | succ m ih =>
        intro u target hNone hR
        change (decide (u = target) || tangleReaches intEdge S₁ m (tangleStep intEdge S₁ u) target) = true at hR
        by_cases hEq : u = target
        · exact ⟨0, congrArg loc hEq⟩
        · rw [decide_eq_false hEq] at hR
          change tangleReaches intEdge S₁ m (tangleStep intEdge S₁ u) target = true at hR
          have huNotLt : ¬ (u.val < k) := fun huLt => by
            have hB := hExitBound (k + j) S₁ ⟨u.val, huLt⟩
            have hU : (⟨u.val, by have := u.isLt; omega0⟩ : Fin (k + j)) = u := Fin.ext rfl
            rw [hU, hNone] at hB; cases hB
          have hSlot :
              tangleExit intEdge S₁ (k + j) (tangleStep intEdge S₁ u) = none ∧
              ∃ r : Fin K₁, cert.orb₁ u = some r ∧ cert.orb₁ (tangleStep intEdge S₁ u) = some r ∧
                tangleReaches intEdge S₁ (k + j) u (cert.rep₁ r) = true := by
            rcases cert.slot₁_spec u with ⟨b, hEx, _⟩ | ⟨_, hRest⟩
            · rw [hNone] at hEx; cases hEx
            · exact hRest
          rcases ih (tangleStep intEdge S₁ u) target hSlot.1 hR with ⟨s, hs⟩
          refine ⟨1 + s, ?_⟩
          rw [iterateForward_add]
          have hOne : iterateForward f₁ 1 (loc u) = loc (tangleStep intEdge S₁ u) :=
            hIterLoc₁ 1 u (fun t ht => by have ht0 : t = 0 := (by omega0); rw [ht0]; exact huNotLt)
          rw [hOne, hs]
  have hTrapReach₂ : ∀ (fuel : Nat) (u target : Fin (k + j)),
      tangleExit intEdge S₂ (k + j) u = none →
      tangleReaches intEdge S₂ fuel u target = true →
      ∃ s : Nat, iterateForward f₂ s (loc u) = loc target := by
    intro fuel
    induction fuel with
    | zero => intro u target _ hR; exact ⟨0, congrArg loc (of_decide_eq_true hR)⟩
    | succ m ih =>
        intro u target hNone hR
        change (decide (u = target) || tangleReaches intEdge S₂ m (tangleStep intEdge S₂ u) target) = true at hR
        by_cases hEq : u = target
        · exact ⟨0, congrArg loc hEq⟩
        · rw [decide_eq_false hEq] at hR
          change tangleReaches intEdge S₂ m (tangleStep intEdge S₂ u) target = true at hR
          have huNotLt : ¬ (u.val < k) := fun huLt => by
            have hB := hExitBound (k + j) S₂ ⟨u.val, huLt⟩
            have hU : (⟨u.val, by have := u.isLt; omega0⟩ : Fin (k + j)) = u := Fin.ext rfl
            rw [hU, hNone] at hB; cases hB
          have hSlot :
              tangleExit intEdge S₂ (k + j) (tangleStep intEdge S₂ u) = none ∧
              ∃ r : Fin K₂, cert.orb₂ u = some r ∧ cert.orb₂ (tangleStep intEdge S₂ u) = some r ∧
                tangleReaches intEdge S₂ (k + j) u (cert.rep₂ r) = true := by
            rcases cert.slot₂_spec u with ⟨b, hEx, _⟩ | ⟨_, hRest⟩
            · rw [hNone] at hEx; cases hEx
            · exact hRest
          rcases ih (tangleStep intEdge S₂ u) target hSlot.1 hR with ⟨s, hs⟩
          refine ⟨1 + s, ?_⟩
          rw [iterateForward_add]
          have hOne : iterateForward f₂ 1 (loc u) = loc (tangleStep intEdge S₂ u) :=
            hIterLoc₂ 1 u (fun t ht => by have ht0 : t = 0 := (by omega0); rw [ht0]; exact huNotLt)
          rw [hOne, hs]
  let toTwo (x : Fin N) : Sum (Fin N) (Fin K₁) :=
    match findSlot loc x with
    | none => Sum.inl x
    | some u =>
        match tangleExit intEdge S₁ (k + j) u with
        | some b => Sum.inl (loc ⟨b.val, by have := b.isLt; omega0⟩)
        | none =>
            match cert.orb₁ u with
            | some r => Sum.inr r
            | none => Sum.inl x
  let toOne (y : Fin N) : Sum (Fin N) (Fin K₂) :=
    match findSlot loc y with
    | none => Sum.inl y
    | some u =>
        match tangleExit intEdge S₂ (k + j) u with
        | some b => Sum.inl (loc ⟨b.val, by have := b.isLt; omega0⟩)
        | none =>
            match cert.orb₂ u with
            | some r => Sum.inr r
            | none => Sum.inl y
  have hToTwo_ext : ∀ x, findSlot loc x = none → toTwo x = Sum.inl x := by
    intro x hN; unfold toTwo; rw [hN]
  have hToOne_ext : ∀ y, findSlot loc y = none → toOne y = Sum.inl y := by
    intro y hN; unfold toOne; rw [hN]
  have hToTwo_bound : ∀ b : Fin k,
      toTwo (loc ⟨b.val, by have := b.isLt; omega0⟩) = Sum.inl (loc ⟨b.val, by have := b.isLt; omega0⟩) := by
    intro b
    unfold toTwo
    rw [findSlot_eq_some_of_inj loc hLocInj]; dsimp only
    rw [hExitBound (k + j) S₁ b]
  have hToOne_bound : ∀ b : Fin k,
      toOne (loc ⟨b.val, by have := b.isLt; omega0⟩) = Sum.inl (loc ⟨b.val, by have := b.isLt; omega0⟩) := by
    intro b
    unfold toOne
    rw [findSlot_eq_some_of_inj loc hLocInj]; dsimp only
    rw [hExitBound (k + j) S₂ b]
  have hStepFromNonInt₁ : ∀ x : Fin N,
      (∀ i : Fin j, E.forward x ≠ loc ⟨k + i.val, by have := i.isLt; omega0⟩) →
      ∃ y', toTwo (f₁.forward x) = Sum.inl y' ∧ ∃ s, iterateForward f₂ s x = y' := by
    intro x hNoInt
    cases hEF : findSlot loc (E.forward x) with
    | none =>
        have hNotIn := findSlot_none_iff loc (E.forward x) hEF
        have hSEq := hExtS (E.forward x) hNotIn
        have hOutS := hExtSOut (E.forward x) hNotIn
        have hF₁Out : findSlot loc (f₁.forward x) = none := by
          cases hF : findSlot loc (f₁.forward x) with
          | none => rfl
          | some u =>
              have hHit := findSlot_some_eq loc (f₁.forward x) u hF
              exact False.elim (hOutS u hHit)
        refine ⟨f₂.forward x, ?_, 1, rfl⟩
        rw [hToTwo_ext _ hF₁Out]
        exact congrArg Sum.inl hSEq
    | some u =>
        have hEHit : loc u = E.forward x := findSlot_some_eq loc (E.forward x) u hEF
        have huLt : u.val < k := by
          by_cases hLt : u.val < k
          · exact hLt
          · let iu : Fin j := ⟨u.val - k, by have := u.isLt; omega0⟩
            have huEq : u = ⟨k + iu.val, by have := iu.isLt; omega0⟩ :=
              Fin.ext (by change u.val = k + (u.val - k); omega0)
            exact False.elim (hNoInt iu (hEHit.symm.trans (congrArg loc huEq)))
        let b : Fin k := ⟨u.val, huLt⟩
        have hLocU : loc u = loc ⟨b.val, by have := b.isLt; omega0⟩ := congrArg loc (Fin.ext rfl)
        have hF₁ : f₁.forward x = loc (S₁ ⟨b.val, by have := b.isLt; omega0⟩) := by
          change bigS₁.forward (E.forward x) = _
          rw [← hEHit, hLocU, hS₁Loc]
        have hF₂ : f₂.forward x = loc (S₂ ⟨b.val, by have := b.isLt; omega0⟩) := by
          change bigS₂.forward (E.forward x) = _
          rw [← hEHit, hLocU, hS₂Loc]
        rcases cert.boundary_match b with ⟨bOut, hEx₁, hEx₂⟩
        rcases hExitReach₂ (k + j) (S₂ ⟨b.val, by have := b.isLt; omega0⟩) bOut hEx₂ with ⟨s2, hs2⟩
        refine ⟨loc ⟨bOut.val, by have := bOut.isLt; omega0⟩, ?_, 1 + s2, ?_⟩
        · unfold toTwo
          rw [hF₁, findSlot_eq_some_of_inj loc hLocInj]; dsimp only; rw [hEx₁]
        · rw [iterateForward_add]
          change iterateForward f₂ s2 (f₂.forward x) = _
          rw [hF₂, hs2]
  have hStepFromNonInt₂ : ∀ y : Fin N,
      (∀ i : Fin j, E.forward y ≠ loc ⟨k + i.val, by have := i.isLt; omega0⟩) →
      ∃ x', toOne (f₂.forward y) = Sum.inl x' ∧ ∃ s, iterateForward f₁ s y = x' := by
    intro y hNoInt
    cases hEF : findSlot loc (E.forward y) with
    | none =>
        have hNotIn := findSlot_none_iff loc (E.forward y) hEF
        have hSEq := hExtS (E.forward y) hNotIn
        have hOutS := hExtSOut (E.forward y) hNotIn
        have hF₂Out : findSlot loc (f₂.forward y) = none := by
          cases hF : findSlot loc (f₂.forward y) with
          | none => rfl
          | some u =>
              have hHit := findSlot_some_eq loc (f₂.forward y) u hF
              exact False.elim (hOutS u (hHit.trans hSEq.symm))
        refine ⟨f₁.forward y, ?_, 1, rfl⟩
        rw [hToOne_ext _ hF₂Out]
        exact congrArg Sum.inl hSEq.symm
    | some u =>
        have hEHit : loc u = E.forward y := findSlot_some_eq loc (E.forward y) u hEF
        have huLt : u.val < k := by
          by_cases hLt : u.val < k
          · exact hLt
          · let iu : Fin j := ⟨u.val - k, by have := u.isLt; omega0⟩
            have huEq : u = ⟨k + iu.val, by have := iu.isLt; omega0⟩ :=
              Fin.ext (by change u.val = k + (u.val - k); omega0)
            exact False.elim (hNoInt iu (hEHit.symm.trans (congrArg loc huEq)))
        let b : Fin k := ⟨u.val, huLt⟩
        have hLocU : loc u = loc ⟨b.val, by have := b.isLt; omega0⟩ := congrArg loc (Fin.ext rfl)
        have hF₁ : f₁.forward y = loc (S₁ ⟨b.val, by have := b.isLt; omega0⟩) := by
          change bigS₁.forward (E.forward y) = _
          rw [← hEHit, hLocU, hS₁Loc]
        have hF₂ : f₂.forward y = loc (S₂ ⟨b.val, by have := b.isLt; omega0⟩) := by
          change bigS₂.forward (E.forward y) = _
          rw [← hEHit, hLocU, hS₂Loc]
        rcases cert.boundary_match b with ⟨bOut, hEx₁, hEx₂⟩
        rcases hExitReach₁ (k + j) (S₁ ⟨b.val, by have := b.isLt; omega0⟩) bOut hEx₁ with ⟨s1, hs1⟩
        refine ⟨loc ⟨bOut.val, by have := bOut.isLt; omega0⟩, ?_, 1 + s1, ?_⟩
        · unfold toOne
          rw [hF₂, findSlot_eq_some_of_inj loc hLocInj]; dsimp only; rw [hEx₂]
        · rw [iterateForward_add]
          change iterateForward f₁ s1 (f₁.forward y) = _
          rw [hF₁, hs1]
  let bridge : OrbitBridge f₁ f₂ K₁ K₂ :=
    { toTwo := toTwo
      toOne := toOne
      rep₁ := fun r => loc (cert.rep₁ r)
      rep₂ := fun r => loc (cert.rep₂ r)
      toTwo_rep₁ := fun r => by
        unfold toTwo
        rw [findSlot_eq_some_of_inj loc hLocInj]; dsimp only
        rw [(cert.rep₁_spec r).1]; dsimp only
        rw [(cert.rep₁_spec r).2]
      toOne_rep₂ := fun r => by
        unfold toOne
        rw [findSlot_eq_some_of_inj loc hLocInj]; dsimp only
        rw [(cert.rep₂_spec r).1]; dsimp only
        rw [(cert.rep₂_spec r).2]
      step₁ := fun x => by
        cases hF : findSlot loc x with
        | none =>
            rw [hToTwo_ext x hF]
            exact hStepFromNonInt₁ x (hExtOut x (findSlot_none_iff loc x hF))
        | some u =>
            have hxEq : loc u = x := findSlot_some_eq loc x u hF
            have hSlot := cert.slot₁_spec u
            cases hEx : tangleExit intEdge S₁ (k + j) u with
            | some bOut =>
                have hCase : u.val < k ∨ tangleExit intEdge S₁ (k + j) (tangleStep intEdge S₁ u) = some bOut := by
                  rcases hSlot with ⟨bOut', hEx', hC⟩ | ⟨hN, _⟩
                  · rw [hEx] at hEx'
                    have hEqB : bOut = bOut' := Option.some.inj hEx'
                    rw [hEqB]; exact hC
                  · rw [hEx] at hN; cases hN
                have hTo : toTwo x = Sum.inl (loc ⟨bOut.val, by have := bOut.isLt; omega0⟩) := by
                  unfold toTwo; rw [hF]; dsimp only; rw [hEx]
                rw [hTo]
                rcases hCase with huLt | hStepEx
                · have hU : u = ⟨bOut.val, by have := bOut.isLt; omega0⟩ := by
                    have hExB := hExitBound (k + j) S₁ ⟨u.val, huLt⟩
                    have hEqS : some ⟨u.val, huLt⟩ = some bOut := hExB.symm.trans hEx
                    have hV : u.val = bOut.val := congrArg Fin.val (Option.some.inj hEqS)
                    exact Fin.ext hV
                  rw [← hxEq, hU]
                  exact hStepFromNonInt₁ (loc ⟨bOut.val, by have := bOut.isLt; omega0⟩) (hBoundOut bOut)
                · by_cases huLt : u.val < k
                  · have hU : u = ⟨bOut.val, by have := bOut.isLt; omega0⟩ := by
                      have hExB := hExitBound (k + j) S₁ ⟨u.val, huLt⟩
                      have hEqS : some ⟨u.val, huLt⟩ = some bOut := hExB.symm.trans hEx
                      have hV : u.val = bOut.val := congrArg Fin.val (Option.some.inj hEqS)
                      exact Fin.ext hV
                    rw [← hxEq, hU]
                    exact hStepFromNonInt₁ (loc ⟨bOut.val, by have := bOut.isLt; omega0⟩) (hBoundOut bOut)
                  · have hOne : f₁.forward x = loc (tangleStep intEdge S₁ u) := by
                      rw [← hxEq]
                      exact hIterLoc₁ 1 u (fun t ht => by have ht0 : t = 0 := (by omega0); rw [ht0]; exact huLt)
                    refine ⟨loc ⟨bOut.val, by have := bOut.isLt; omega0⟩, ?_, 0, rfl⟩
                    unfold toTwo
                    rw [hOne, findSlot_eq_some_of_inj loc hLocInj]; dsimp only; rw [hStepEx]
            | none =>
                have huNotLt : ¬ (u.val < k) := fun huLt => by
                  have hB := hExitBound (k + j) S₁ ⟨u.val, huLt⟩
                  have hU : (⟨u.val, by have := u.isLt; omega0⟩ : Fin (k + j)) = u := Fin.ext rfl
                  rw [hU, hEx] at hB; cases hB
                have hNoneRest :
                    tangleExit intEdge S₁ (k + j) (tangleStep intEdge S₁ u) = none ∧
                    ∃ r : Fin K₁, cert.orb₁ u = some r ∧ cert.orb₁ (tangleStep intEdge S₁ u) = some r ∧
                      tangleReaches intEdge S₁ (k + j) u (cert.rep₁ r) = true := by
                  rcases hSlot with ⟨_, hEx', _⟩ | ⟨_, hR⟩
                  · rw [hEx] at hEx'; cases hEx'
                  · exact hR
                rcases hNoneRest with ⟨hStepNone, r, hOrbU, hOrbNext, _⟩
                have hTo : toTwo x = Sum.inr r := by unfold toTwo; rw [hF]; dsimp only; rw [hEx]; dsimp only; rw [hOrbU]
                rw [hTo]
                have hOne : f₁.forward x = loc (tangleStep intEdge S₁ u) := by
                  rw [← hxEq]
                  exact hIterLoc₁ 1 u (fun t ht => by have ht0 : t = 0 := (by omega0); rw [ht0]; exact huNotLt)
                unfold toTwo
                rw [hOne, findSlot_eq_some_of_inj loc hLocInj]; dsimp only; rw [hStepNone]; dsimp only; rw [hOrbNext]
      step₂ := fun y => by
        cases hF : findSlot loc y with
        | none =>
            rw [hToOne_ext y hF]
            exact hStepFromNonInt₂ y (hExtOut y (findSlot_none_iff loc y hF))
        | some u =>
            have hyEq : loc u = y := findSlot_some_eq loc y u hF
            have hSlot := cert.slot₂_spec u
            cases hEx : tangleExit intEdge S₂ (k + j) u with
            | some bOut =>
                have hCase : u.val < k ∨ tangleExit intEdge S₂ (k + j) (tangleStep intEdge S₂ u) = some bOut := by
                  rcases hSlot with ⟨bOut', hEx', hC⟩ | ⟨hN, _⟩
                  · rw [hEx] at hEx'
                    have hEqB : bOut = bOut' := Option.some.inj hEx'
                    rw [hEqB]; exact hC
                  · rw [hEx] at hN; cases hN
                have hTo : toOne y = Sum.inl (loc ⟨bOut.val, by have := bOut.isLt; omega0⟩) := by
                  unfold toOne; rw [hF]; dsimp only; rw [hEx]
                rw [hTo]
                rcases hCase with huLt | hStepEx
                · have hU : u = ⟨bOut.val, by have := bOut.isLt; omega0⟩ := by
                    have hExB := hExitBound (k + j) S₂ ⟨u.val, huLt⟩
                    have hEqS : some ⟨u.val, huLt⟩ = some bOut := hExB.symm.trans hEx
                    have hV : u.val = bOut.val := congrArg Fin.val (Option.some.inj hEqS)
                    exact Fin.ext hV
                  rw [← hyEq, hU]
                  exact hStepFromNonInt₂ (loc ⟨bOut.val, by have := bOut.isLt; omega0⟩) (hBoundOut bOut)
                · by_cases huLt : u.val < k
                  · have hU : u = ⟨bOut.val, by have := bOut.isLt; omega0⟩ := by
                      have hExB := hExitBound (k + j) S₂ ⟨u.val, huLt⟩
                      have hEqS : some ⟨u.val, huLt⟩ = some bOut := hExB.symm.trans hEx
                      have hV : u.val = bOut.val := congrArg Fin.val (Option.some.inj hEqS)
                      exact Fin.ext hV
                    rw [← hyEq, hU]
                    exact hStepFromNonInt₂ (loc ⟨bOut.val, by have := bOut.isLt; omega0⟩) (hBoundOut bOut)
                  · have hOne : f₂.forward y = loc (tangleStep intEdge S₂ u) := by
                      rw [← hyEq]
                      exact hIterLoc₂ 1 u (fun t ht => by have ht0 : t = 0 := (by omega0); rw [ht0]; exact huLt)
                    refine ⟨loc ⟨bOut.val, by have := bOut.isLt; omega0⟩, ?_, 0, rfl⟩
                    unfold toOne
                    rw [hOne, findSlot_eq_some_of_inj loc hLocInj]; dsimp only; rw [hStepEx]
            | none =>
                have huNotLt : ¬ (u.val < k) := fun huLt => by
                  have hB := hExitBound (k + j) S₂ ⟨u.val, huLt⟩
                  have hU : (⟨u.val, by have := u.isLt; omega0⟩ : Fin (k + j)) = u := Fin.ext rfl
                  rw [hU, hEx] at hB; cases hB
                have hNoneRest :
                    tangleExit intEdge S₂ (k + j) (tangleStep intEdge S₂ u) = none ∧
                    ∃ r : Fin K₂, cert.orb₂ u = some r ∧ cert.orb₂ (tangleStep intEdge S₂ u) = some r ∧
                      tangleReaches intEdge S₂ (k + j) u (cert.rep₂ r) = true := by
                  rcases hSlot with ⟨_, hEx', _⟩ | ⟨_, hR⟩
                  · rw [hEx] at hEx'; cases hEx'
                  · exact hR
                rcases hNoneRest with ⟨hStepNone, r, hOrbU, hOrbNext, _⟩
                have hTo : toOne y = Sum.inr r := by unfold toOne; rw [hF]; dsimp only; rw [hEx]; dsimp only; rw [hOrbU]
                rw [hTo]
                have hOne : f₂.forward y = loc (tangleStep intEdge S₂ u) := by
                  rw [← hyEq]
                  exact hIterLoc₂ 1 u (fun t ht => by have ht0 : t = 0 := (by omega0); rw [ht0]; exact huNotLt)
                unfold toOne
                rw [hOne, findSlot_eq_some_of_inj loc hLocInj]; dsimp only; rw [hStepNone]; dsimp only; rw [hOrbNext]
      round₁ := fun x => by
        cases hF : findSlot loc x with
        | none =>
            rw [hToTwo_ext x hF]
            exact ⟨x, hToOne_ext x hF, 0, rfl⟩
        | some u =>
            have hxEq : loc u = x := findSlot_some_eq loc x u hF
            cases hEx : tangleExit intEdge S₁ (k + j) u with
            | some bOut =>
                have hTo : toTwo x = Sum.inl (loc ⟨bOut.val, by have := bOut.isLt; omega0⟩) := by
                  unfold toTwo; rw [hF]; dsimp only; rw [hEx]
                rw [hTo]
                refine ⟨loc ⟨bOut.val, by have := bOut.isLt; omega0⟩, hToOne_bound bOut, ?_⟩
                rw [← hxEq]
                exact hExitReach₁ (k + j) u bOut hEx
            | none =>
                have hNoneRest :
                    tangleExit intEdge S₁ (k + j) (tangleStep intEdge S₁ u) = none ∧
                    ∃ r : Fin K₁, cert.orb₁ u = some r ∧ cert.orb₁ (tangleStep intEdge S₁ u) = some r ∧
                      tangleReaches intEdge S₁ (k + j) u (cert.rep₁ r) = true := by
                  rcases cert.slot₁_spec u with ⟨_, hEx', _⟩ | ⟨_, hR⟩
                  · rw [hEx] at hEx'; cases hEx'
                  · exact hR
                rcases hNoneRest with ⟨_, r, hOrbU, _, hReach⟩
                have hTo : toTwo x = Sum.inr r := by unfold toTwo; rw [hF]; dsimp only; rw [hEx]; dsimp only; rw [hOrbU]
                rw [hTo, ← hxEq]
                exact hTrapReach₁ (k + j) u (cert.rep₁ r) hEx hReach
      round₂ := fun y => by
        cases hF : findSlot loc y with
        | none =>
            rw [hToOne_ext y hF]
            exact ⟨y, hToTwo_ext y hF, 0, rfl⟩
        | some u =>
            have hyEq : loc u = y := findSlot_some_eq loc y u hF
            cases hEx : tangleExit intEdge S₂ (k + j) u with
            | some bOut =>
                have hTo : toOne y = Sum.inl (loc ⟨bOut.val, by have := bOut.isLt; omega0⟩) := by
                  unfold toOne; rw [hF]; dsimp only; rw [hEx]
                rw [hTo]
                refine ⟨loc ⟨bOut.val, by have := bOut.isLt; omega0⟩, hToTwo_bound bOut, ?_⟩
                rw [← hyEq]
                exact hExitReach₂ (k + j) u bOut hEx
            | none =>
                have hNoneRest :
                    tangleExit intEdge S₂ (k + j) (tangleStep intEdge S₂ u) = none ∧
                    ∃ r : Fin K₂, cert.orb₂ u = some r ∧ cert.orb₂ (tangleStep intEdge S₂ u) = some r ∧
                      tangleReaches intEdge S₂ (k + j) u (cert.rep₂ r) = true := by
                  rcases cert.slot₂_spec u with ⟨_, hEx', _⟩ | ⟨_, hR⟩
                  · rw [hEx] at hEx'; cases hEx'
                  · exact hR
                rcases hNoneRest with ⟨_, r, hOrbU, _, hReach⟩
                have hTo : toOne y = Sum.inr r := by unfold toOne; rw [hF]; dsimp only; rw [hEx]; dsimp only; rw [hOrbU]
                rw [hTo, ← hyEq]
                exact hTrapReach₂ (k + j) u (cert.rep₂ r) hEx hReach }
  exact orbitCount_of_bridge bridge

/-! ## Axiom-free Boolean certificate builder -/

/-- Axiom-free projection of `a && b = true` into its two components. -/
private theorem boolAnd_true {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | cases h

/-- Axiom-free universal Boolean check over `Fin n`. -/
@[expose] def checkAllFin : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => true
  | m + 1, p => p ⟨m, Nat.lt_succ_self m⟩ && checkAllFin m (fun i => p i.castSucc)

/-- Soundness of `checkAllFin`: extracts `p i = true` for every `i : Fin n`. -/
private theorem checkAllFin_sound : ∀ (n : Nat) (p : Fin n → Bool),
    checkAllFin n p = true → ∀ i : Fin n, p i = true
  | 0, _, _, i => False.elim (Nat.not_lt_zero i.val i.isLt)
  | m + 1, p, h, i => by
      have ⟨hLast, hRest⟩ := boolAnd_true h
      by_cases hi : i.val < m
      · have hEq : i = (⟨i.val, hi⟩ : Fin m).castSucc := Fin.ext rfl
        rw [hEq]
        exact checkAllFin_sound m (fun j => p j.castSucc) hRest ⟨i.val, hi⟩
      · have hEq : i = ⟨m, Nat.lt_succ_self m⟩ :=
          Fin.ext (by have := i.isLt; change i.val = m; omega0)
        rw [hEq]; exact hLast

/-- Boolean check that boundary slot `b` exits identically under `S₁` and `S₂`. -/
@[expose] def checkTangleBound {k j : Nat} (intEdge : Fin j → Fin j)
    (S₁ S₂ : Fin (k + j) → Fin (k + j)) (b : Fin k) : Bool :=
  match tangleExit intEdge S₁ (k + j) (S₁ ⟨b.val, by have := b.isLt; omega0⟩),
        tangleExit intEdge S₂ (k + j) (S₂ ⟨b.val, by have := b.isLt; omega0⟩) with
  | some x, some y => x.val == y.val
  | _, _ => false

/-- Boolean check that internal orbit representative `r` is trapped and mapped to `some r`. -/
@[expose] def checkTangleRep {k j K : Nat} (intEdge : Fin j → Fin j)
    (S : Fin (k + j) → Fin (k + j)) (rep : Fin K → Fin (k + j))
    (orb : Fin (k + j) → Option (Fin K)) (r : Fin K) : Bool :=
  match tangleExit intEdge S (k + j) (rep r), orb (rep r) with
  | none, some r' => r'.val == r.val
  | _, _ => false

/-- Boolean check that slot `u` satisfies the `LocalTangleCert` exit/orbit specification. -/
@[expose] def checkTangleSlot {k j K : Nat} (intEdge : Fin j → Fin j)
    (S : Fin (k + j) → Fin (k + j)) (rep : Fin K → Fin (k + j))
    (orb : Fin (k + j) → Option (Fin K)) (u : Fin (k + j)) : Bool :=
  match tangleExit intEdge S (k + j) u with
  | some bOut =>
      if u.val < k then true
      else match tangleExit intEdge S (k + j) (tangleStep intEdge S u) with
        | some b2 => b2.val == bOut.val
        | none => false
  | none =>
      if u.val < k then false
      else match tangleExit intEdge S (k + j) (tangleStep intEdge S u), orb u,
          orb (tangleStep intEdge S u) with
        | none, some r₁, some r₂ =>
            (r₁.val == r₂.val) && tangleReaches intEdge S (k + j) u (rep r₁)
        | _, _, _ => false

/-- Complete axiom-free Boolean verifier for all obligations of a `LocalTangleCert`. -/
@[expose] def checkLocalTangleCert {k j K₁ K₂ : Nat} (intEdge : Fin j → Fin j)
    (S₁ S₂ : Fin (k + j) → Fin (k + j))
    (rep₁ : Fin K₁ → Fin (k + j)) (rep₂ : Fin K₂ → Fin (k + j))
    (orb₁ : Fin (k + j) → Option (Fin K₁)) (orb₂ : Fin (k + j) → Option (Fin K₂)) : Bool :=
  checkAllFin k (checkTangleBound intEdge S₁ S₂) &&
  checkAllFin K₁ (checkTangleRep intEdge S₁ rep₁ orb₁) &&
  checkAllFin K₂ (checkTangleRep intEdge S₂ rep₂ orb₂) &&
  checkAllFin (k + j) (checkTangleSlot intEdge S₁ rep₁ orb₁) &&
  checkAllFin (k + j) (checkTangleSlot intEdge S₂ rep₂ orb₂)

private theorem checkTangleBound_sound {k j : Nat} (intEdge : Fin j → Fin j)
    (S₁ S₂ : Fin (k + j) → Fin (k + j)) (b : Fin k)
    (h : checkTangleBound intEdge S₁ S₂ b = true) :
    ∃ bOut : Fin k,
      tangleExit intEdge S₁ (k + j) (S₁ ⟨b.val, by have := b.isLt; omega0⟩) = some bOut ∧
      tangleExit intEdge S₂ (k + j) (S₂ ⟨b.val, by have := b.isLt; omega0⟩) = some bOut := by
  unfold checkTangleBound at h
  cases h1 : tangleExit intEdge S₁ (k + j) (S₁ ⟨b.val, by have := b.isLt; omega0⟩) with
  | none => rw [h1] at h; cases h
  | some x =>
      cases h2 : tangleExit intEdge S₂ (k + j) (S₂ ⟨b.val, by have := b.isLt; omega0⟩) with
      | none => rw [h1, h2] at h; cases h
      | some y =>
          rw [h1, h2] at h; dsimp only at h
          have hxy : x = y := Fin.ext (Nat.eq_of_beq_eq_true h)
          exact ⟨x, rfl, hxy ▸ rfl⟩

private theorem checkTangleRep_sound {k j K : Nat} (intEdge : Fin j → Fin j)
    (S : Fin (k + j) → Fin (k + j)) (rep : Fin K → Fin (k + j))
    (orb : Fin (k + j) → Option (Fin K)) (r : Fin K)
    (h : checkTangleRep intEdge S rep orb r = true) :
    tangleExit intEdge S (k + j) (rep r) = none ∧ orb (rep r) = some r := by
  unfold checkTangleRep at h
  cases hEx : tangleExit intEdge S (k + j) (rep r) with
  | some _ => rw [hEx] at h; cases h
  | none =>
      cases hO : orb (rep r) with
      | none => rw [hEx, hO] at h; cases h
      | some r' =>
          rw [hEx, hO] at h; dsimp only at h
          have hEq : r' = r := Fin.ext (Nat.eq_of_beq_eq_true h)
          exact ⟨rfl, hEq ▸ rfl⟩

private theorem checkTangleSlot_sound {k j K : Nat} (intEdge : Fin j → Fin j)
    (S : Fin (k + j) → Fin (k + j)) (rep : Fin K → Fin (k + j))
    (orb : Fin (k + j) → Option (Fin K)) (u : Fin (k + j))
    (h : checkTangleSlot intEdge S rep orb u = true) :
    (∃ bOut : Fin k, tangleExit intEdge S (k + j) u = some bOut ∧
      (u.val < k ∨ tangleExit intEdge S (k + j) (tangleStep intEdge S u) = some bOut)) ∨
    (tangleExit intEdge S (k + j) u = none ∧
      tangleExit intEdge S (k + j) (tangleStep intEdge S u) = none ∧
      ∃ r : Fin K, orb u = some r ∧ orb (tangleStep intEdge S u) = some r ∧
        tangleReaches intEdge S (k + j) u (rep r) = true) := by
  unfold checkTangleSlot at h
  cases hEx : tangleExit intEdge S (k + j) u with
  | some bOut =>
      rw [hEx] at h; dsimp only at h
      by_cases hLt : u.val < k
      · exact Or.inl ⟨bOut, rfl, Or.inl hLt⟩
      · rw [ite_eq_right hLt] at h
        cases hEx2 : tangleExit intEdge S (k + j) (tangleStep intEdge S u) with
        | none => rw [hEx2] at h; cases h
        | some b2 =>
            rw [hEx2] at h; dsimp only at h
            have hEq : b2 = bOut := Fin.ext (Nat.eq_of_beq_eq_true h)
            exact Or.inl ⟨bOut, rfl, Or.inr (hEq ▸ rfl)⟩
  | none =>
      rw [hEx] at h; dsimp only at h
      by_cases hLt : u.val < k
      · rw [ite_eq_left hLt] at h; cases h
      · rw [ite_eq_right hLt] at h
        cases hEx2 : tangleExit intEdge S (k + j) (tangleStep intEdge S u) with
        | some _ => rw [hEx2] at h; cases h
        | none =>
            cases hO1 : orb u with
            | none => rw [hEx2, hO1] at h; cases h
            | some r₁ =>
                cases hO2 : orb (tangleStep intEdge S u) with
                | none => rw [hEx2, hO1, hO2] at h; cases h
                | some r₂ =>
                    rw [hEx2, hO1, hO2] at h; dsimp only at h
                    have ⟨hEqB, hReach⟩ := boolAnd_true h
                    have hEqR : r₁ = r₂ := Fin.ext (Nat.eq_of_beq_eq_true hEqB)
                    exact Or.inr ⟨rfl, rfl, r₁, rfl, hEqR ▸ rfl, hReach⟩

/-- Constructs a `LocalTangleCert` from a single axiom-free Boolean check (`by decide +kernel`). -/
def mkLocalTangleCert {k j K₁ K₂ : Nat} (intEdge : Fin j → Fin j)
    (S₁ S₂ : Fin (k + j) → Fin (k + j))
    (rep₁ : Fin K₁ → Fin (k + j)) (rep₂ : Fin K₂ → Fin (k + j))
    (orb₁ : Fin (k + j) → Option (Fin K₁)) (orb₂ : Fin (k + j) → Option (Fin K₂))
    (hCheck : checkLocalTangleCert intEdge S₁ S₂ rep₁ rep₂ orb₁ orb₂ = true) :
    LocalTangleCert k j K₁ K₂ intEdge S₁ S₂ :=
  let h1 := boolAnd_true hCheck
  let h2 := boolAnd_true h1.1
  let h3 := boolAnd_true h2.1
  let h4 := boolAnd_true h3.1
  { rep₁ := rep₁
    rep₂ := rep₂
    orb₁ := orb₁
    orb₂ := orb₂
    boundary_match := fun b =>
      checkTangleBound_sound intEdge S₁ S₂ b (checkAllFin_sound k _ h4.1 b)
    rep₁_spec := fun r =>
      checkTangleRep_sound intEdge S₁ rep₁ orb₁ r (checkAllFin_sound K₁ _ h4.2 r)
    rep₂_spec := fun r =>
      checkTangleRep_sound intEdge S₂ rep₂ orb₂ r (checkAllFin_sound K₂ _ h3.2 r)
    slot₁_spec := fun u =>
      checkTangleSlot_sound intEdge S₁ rep₁ orb₁ u (checkAllFin_sound (k + j) _ h2.2 u)
    slot₂_spec := fun u =>
      checkTangleSlot_sound intEdge S₂ rep₂ orb₂ u (checkAllFin_sound (k + j) _ h1.2 u) }

end

end Purelib.Topology.Knot.Invariants.KauffmanBracket.LocalTangle
