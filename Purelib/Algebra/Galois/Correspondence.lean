module

public import Mathlib.Algebra.Ring.Defs
public import Purelib.Algebra.Field.ExplicitField
import Purelib.Algebra.FiniteSum.Fin
public import Purelib.Algebra.Galois.CyclotomicRadical
public import Purelib.Algebra.Galois.ExplicitAlgebra
public import Purelib.Algebra.Galois.NormalBasis
public import Purelib.Algebra.Galois.SolvableSeries
public import Purelib.Data.Fin.Bijection.Derived
public import Purelib.Data.Vector.Basic
public import Purelib.LinearAlgebra.Matrix.NormalForm.Kernel
public import Purelib.Polynomial.Dense.Basic
import Purelib.Data.Fin.Bijection.Basic
import Purelib.Data.List.Map
import Purelib.Data.List.Nodup
import Purelib.Data.List.OfFn.Basic
import Purelib.LinearAlgebra.Matrix.NormalForm.Basic
import Purelib.LinearAlgebra.Matrix.NormalForm.Compute
import Purelib.LinearAlgebra.Matrix.NormalForm.Coordinates
import Purelib.LinearAlgebra.Matrix.Rectangular
import Purelib.LinearAlgebra.Vector.Unit
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.RootBound
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Constructive Fundamental Theorem of Galois Theory, quotient groups, and solvable closure

Constructs quotient-free canonical coset representatives, Lagrange's theorem,
explicit subgroup and quotient `FinGroup`s, solvable-group closure under
subgroups, quotients, and normal extensions, the constructive Primitive Element
Theorem over any `CharZeroField K`, and the complete Fundamental Theorem of
Galois Theory (order-reversing subgroup/subfield correspondence and normal
subgroups ↔ Galois subextensions with quotient automorphism groups).
-/

public section

namespace Purelib.Algebra.Galois

open Purelib.Algebra.Field (ExplicitField)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_succ sumFin_zero sumFin_congr)
open Purelib.Data renaming Vector → Vec
open Purelib.Data.Fin (Bijection)
open Purelib.Data.Fin.Bijection (Action DerivedMember derivedAt)
open Purelib.Data.Vector.Basic (vector_ext vectorOfFn vectorOfFn_apply)
open Purelib.LinearAlgebra.Matrix (Rectangular NormalForm)
open Purelib.LinearAlgebra.Vector.Unit (unitVector unitVector_apply)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.RootBound.Extensionality (nodup_zeros_length_lt_degreeCount)

/-! ## Section 1: Decidable finite helpers, canonical cosets, Lagrange's theorem, and quotients -/

/-- Decidable universal quantifier over `Fin n`. -/
@[expose] def allFin : {n : Nat} → (Fin n → Bool) → Bool
  | 0, _ => true
  | _ + 1, p => p ⟨0, Nat.zero_lt_succ _⟩ && allFin (fun i => p i.succ)

theorem allFin_eq_true : {n : Nat} → {p : Fin n → Bool} →
    (allFin p = true ↔ ∀ i : Fin n, p i = true)
  | 0, _ => ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  | _ + 1, p => by
      constructor
      · intro h i
        unfold allFin at h
        cases hp0 : p ⟨0, Nat.zero_lt_succ _⟩ with
        | false => rw [hp0] at h; exact Bool.noConfusion h
        | true =>
            rw [hp0, Bool.true_and] at h
            rcases i with ⟨v, hv⟩
            cases v with
            | zero => exact hp0
            | succ k => exact (allFin_eq_true.mp h) ⟨k, Nat.lt_of_succ_lt_succ hv⟩
      · intro h
        unfold allFin
        rw [h ⟨0, Nat.zero_lt_succ _⟩, Bool.true_and]
        exact allFin_eq_true.mpr (fun i => h i.succ)

/-- Enumerate the indices of `Fin n` satisfying a Boolean predicate `p : Fin n → Bool`
as an injective map `Fin (countFin p) → Fin n`. -/
def enumFiltered : {n : Nat} → (p : Fin n → Bool) → Fin (countFin p) → Fin n
  | 0, _, i => Fin.elim0 i
  | _ + 1, p, i =>
      if hp0 : p ⟨0, Nat.zero_lt_succ _⟩ = true then
        if h0 : i.val = 0 then ⟨0, Nat.zero_lt_succ _⟩
        else
          (enumFiltered (fun j => p j.succ)
            ⟨i.val - 1, by
              have hLt := i.isLt
              change i.val < boolToNat (p ⟨0, Nat.zero_lt_succ _⟩) + countFin (fun j => p j.succ) at hLt
              rw [hp0] at hLt
              change i.val < 1 + countFin (fun j => p j.succ) at hLt
              omega0⟩).succ
      else
        (enumFiltered (fun j => p j.succ)
          ⟨i.val, by
            have hLt := i.isLt
            change i.val < boolToNat (p ⟨0, Nat.zero_lt_succ _⟩) + countFin (fun j => p j.succ) at hLt
            have hF : p ⟨0, Nat.zero_lt_succ _⟩ = false := by
              cases h : p ⟨0, Nat.zero_lt_succ _⟩ with
              | false => rfl
              | true => exact False.elim (hp0 h)
            rw [hF] at hLt
            change i.val < 0 + countFin (fun j => p j.succ) at hLt
            omega0⟩).succ

theorem enumFiltered_mem : {n : Nat} → (p : Fin n → Bool) → (i : Fin (countFin p)) →
    p (enumFiltered p i) = true
  | 0, _, i => Fin.elim0 i
  | _ + 1, p, i => by
      unfold enumFiltered
      by_cases hp0 : p ⟨0, Nat.zero_lt_succ _⟩ = true
      · rw [dite_eq_left hp0]
        by_cases h0 : i.val = 0
        · rw [dite_eq_left h0]; exact hp0
        · rw [dite_eq_right h0]; exact enumFiltered_mem (fun j => p j.succ) _
      · rw [dite_eq_right hp0]
        exact enumFiltered_mem (fun j => p j.succ) _

theorem enumFiltered_injective : {n : Nat} → (p : Fin n → Bool) →
    ∀ {i j : Fin (countFin p)}, enumFiltered p i = enumFiltered p j → i = j
  | 0, _, i, _, _ => Fin.elim0 i
  | _ + 1, p, i, j, hEq => by
      unfold enumFiltered at hEq
      by_cases hp0 : p ⟨0, Nat.zero_lt_succ _⟩ = true
      · rw [dite_eq_left hp0, dite_eq_left hp0] at hEq
        by_cases hi : i.val = 0
        · rw [dite_eq_left hi] at hEq
          by_cases hj : j.val = 0
          · exact Fin.ext (hi.trans hj.symm)
          · rw [dite_eq_right hj] at hEq
            exact False.elim (Nat.succ_ne_zero _ (congrArg Fin.val hEq).symm)
        · rw [dite_eq_right hi] at hEq
          by_cases hj : j.val = 0
          · rw [dite_eq_left hj] at hEq
            exact False.elim (Nat.succ_ne_zero _ (congrArg Fin.val hEq))
          · rw [dite_eq_right hj] at hEq
            have hTail := enumFiltered_injective (fun k => p k.succ)
              (Fin.ext (Nat.succ.inj (congrArg Fin.val hEq)))
            have hVal := congrArg Fin.val hTail
            dsimp only at hVal
            exact Fin.ext (by omega0)
      · rw [dite_eq_right hp0, dite_eq_right hp0] at hEq
        have hTail := enumFiltered_injective (fun k => p k.succ)
          (Fin.ext (Nat.succ.inj (congrArg Fin.val hEq)))
        have hVal := congrArg Fin.val hTail
        exact Fin.ext hVal

/-- Inverse index of an element `x : Fin n` with `p x = true` in `enumFiltered p`. -/
def enumFilteredIdx : {n : Nat} → (p : Fin n → Bool) → (x : Fin n) → p x = true → Fin (countFin p)
  | 0, _, x, _ => Fin.elim0 x
  | _ + 1, p, ⟨0, _⟩, hx0 =>
      ⟨0, by
        change 0 < boolToNat (p ⟨0, Nat.zero_lt_succ _⟩) + countFin (fun j => p j.succ)
        rw [hx0]; change 0 < 1 + _; omega0⟩
  | _ + 1, p, ⟨k + 1, hk⟩, hxk =>
      let prev := enumFilteredIdx (fun j => p j.succ) ⟨k, Nat.lt_of_succ_lt_succ hk⟩ hxk
      if hp0 : p ⟨0, Nat.zero_lt_succ _⟩ = true then
        ⟨prev.val + 1, by
          change prev.val + 1 < boolToNat (p ⟨0, Nat.zero_lt_succ _⟩) + countFin (fun j => p j.succ)
          rw [hp0]; change prev.val + 1 < 1 + countFin (fun j => p j.succ)
          have := prev.isLt; omega0⟩
      else
        ⟨prev.val, by
          change prev.val < boolToNat (p ⟨0, Nat.zero_lt_succ _⟩) + countFin (fun j => p j.succ)
          have hF : p ⟨0, Nat.zero_lt_succ _⟩ = false := by
            cases h : p ⟨0, Nat.zero_lt_succ _⟩ with
            | false => rfl
            | true => exact False.elim (hp0 h)
          rw [hF]; change prev.val < 0 + countFin (fun j => p j.succ)
          have := prev.isLt; omega0⟩

theorem enumFiltered_idx : {n : Nat} → (p : Fin n → Bool) → (x : Fin n) → (hx : p x = true) →
    enumFiltered p (enumFilteredIdx p x hx) = x
  | 0, _, x, _ => Fin.elim0 x
  | _ + 1, p, ⟨0, _⟩, hx => by
      unfold enumFilteredIdx enumFiltered
      have h0 : p ⟨0, Nat.zero_lt_succ _⟩ = true := hx
      rw [dite_eq_left h0, dite_eq_left rfl]
  | _ + 1, p, ⟨k + 1, hk⟩, hx => by
      unfold enumFilteredIdx enumFiltered
      by_cases hp0 : p ⟨0, Nat.zero_lt_succ _⟩ = true
      · rw [dite_eq_left hp0, dite_eq_left hp0]
        let prev := enumFilteredIdx (fun j => p j.succ) ⟨k, Nat.lt_of_succ_lt_succ hk⟩ hx
        have hNe : prev.val + 1 ≠ 0 := Nat.succ_ne_zero _
        rw [dite_eq_right hNe]
        have hSub : (⟨prev.val + 1 - 1, by
            have hLt := prev.isLt; omega0⟩ : Fin (countFin (fun j => p j.succ))) = prev :=
          Fin.ext (Nat.add_sub_cancel prev.val 1)
        change (enumFiltered (fun j => p j.succ) ⟨prev.val + 1 - 1, _⟩).succ = ⟨k + 1, hk⟩
        rw [hSub]
        have hRec := enumFiltered_idx (fun j => p j.succ) ⟨k, Nat.lt_of_succ_lt_succ hk⟩ hx
        exact Fin.ext (congrArg (· + 1) (congrArg Fin.val hRec))
      · rw [dite_eq_right hp0, dite_eq_right hp0]
        have hRec := enumFiltered_idx (fun j => p j.succ) ⟨k, Nat.lt_of_succ_lt_succ hk⟩ hx
        exact Fin.ext (congrArg (· + 1) (congrArg Fin.val hRec))

theorem enumFilteredIdx_enumFiltered {n : Nat} (p : Fin n → Bool) (i : Fin (countFin p)) :
    enumFilteredIdx p (enumFiltered p i) (enumFiltered_mem p i) = i :=
  enumFiltered_injective p (enumFiltered_idx p (enumFiltered p i) (enumFiltered_mem p i))

theorem countFin_eq_of_bij {m n : Nat} {p : Fin m → Bool} {q : Fin n → Bool}
    (f : Fin m → Fin n) (g : Fin n → Fin m)
    (hMap : ∀ x, p x = true → q (f x) = true)
    (hInvMap : ∀ y, q y = true → p (g y) = true)
    (hGF : ∀ x, p x = true → g (f x) = x)
    (hFG : ∀ y, q y = true → f (g y) = y) :
    countFin p = countFin q := by
  have hLe : ∀ {a b : Nat} (φ : Fin a → Fin b), (∀ x y, φ x = φ y → x = y) → a ≤ b := by
    intro a b φ hInj
    by_cases h : a ≤ b
    · exact h
    · exfalso
      have hGt : b + 1 ≤ a := by omega0
      let ψ : Fin (b + 1) → Fin b := fun i => φ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hGt⟩
      obtain ⟨i, j, hLt, hEq⟩ := fin_pigeonhole ψ
      have hSub := congrArg Fin.val (hInj _ _ hEq)
      dsimp only at hSub
      omega0
  have h1 : countFin p ≤ countFin q :=
    hLe (fun i => enumFilteredIdx q (f (enumFiltered p i)) (hMap _ (enumFiltered_mem p i))) (fun i j hEq => by
      have hF : f (enumFiltered p i) = f (enumFiltered p j) := by
        have := congrArg (enumFiltered q) hEq
        rwa [enumFiltered_idx, enumFiltered_idx] at this
      have hE : enumFiltered p i = enumFiltered p j := by
        have := congrArg g hF
        rwa [hGF _ (enumFiltered_mem p i), hGF _ (enumFiltered_mem p j)] at this
      exact enumFiltered_injective p hE)
  have h2 : countFin q ≤ countFin p :=
    hLe (fun i => enumFilteredIdx p (g (enumFiltered q i)) (hInvMap _ (enumFiltered_mem q i))) (fun i j hEq => by
      have hG : g (enumFiltered q i) = g (enumFiltered q j) := by
        have := congrArg (enumFiltered p) hEq
        rwa [enumFiltered_idx, enumFiltered_idx] at this
      have hE : enumFiltered q i = enumFiltered q j := by
        have := congrArg f hG
        rwa [hFG _ (enumFiltered_mem q i), hFG _ (enumFiltered_mem q j)] at this
      exact enumFiltered_injective q hE)
  exact Nat.le_antisymm h1 h2

theorem countFin_true : (n : Nat) → countFin (fun _ : Fin n => true) = n
  | 0 => rfl
  | n + 1 => by
      change 1 + countFin (fun _ : Fin n => true) = n + 1
      rw [countFin_true n, Nat.add_comm]

/-! ### Canonical left coset representatives and Lagrange's theorem -/

namespace Subgroup

variable {G : FinGroup}

/-- Canonical representative of the left coset `g H`: the least element of `g H` in `Fin G.order`. -/
def canonRep (H : Subgroup G) (g : Fin G.order) : Fin G.order :=
  match findFin? (fun x : Fin G.order => H.mem (G.mul (G.inv g) x)) with
  | some r => r
  | none => g

theorem canonRep_mem_coset (H : Subgroup G) (g : Fin G.order) :
    H.mem (G.mul (G.inv g) (H.canonRep g)) = true := by
  unfold canonRep
  cases hF : findFin? (fun x : Fin G.order => H.mem (G.mul (G.inv g) x)) with
  | some r => exact findFin?_eq_some (p := fun x : Fin G.order => H.mem (G.mul (G.inv g) x)) hF
  | none =>
      exfalso
      have hNone := findFin?_eq_none (p := fun x : Fin G.order => H.mem (G.mul (G.inv g) x)) hF g
      rw [G.inv_mul, H.mem_id] at hNone
      exact Bool.noConfusion hNone

theorem canonRep_same_coset_eq (H : Subgroup G) {g1 g2 : Fin G.order}
    (hSame : H.mem (G.mul (G.inv g1) g2) = true) :
    H.canonRep g1 = H.canonRep g2 := by
  have hPred : ∀ x : Fin G.order, H.mem (G.mul (G.inv g1) x) = H.mem (G.mul (G.inv g2) x) := by
    intro x
    have hEq1 : G.mul (G.inv g1) x = G.mul (G.mul (G.inv g1) g2) (G.mul (G.inv g2) x) := by
      rw [G.mul_assoc, ← G.mul_assoc g2, G.mul_inv, G.id_mul]
    have hEq2 : G.mul (G.inv g2) x = G.mul (G.inv (G.mul (G.inv g1) g2)) (G.mul (G.inv g1) x) := by
      rw [G.inv_mul_rev, G.inv_inv, G.mul_assoc, ← G.mul_assoc g1, G.mul_inv, G.id_mul]
    cases h1 : H.mem (G.mul (G.inv g1) x) with
    | true =>
        rw [hEq2]; exact (H.mem_mul (H.mem_inv hSame) h1).symm
    | false =>
        cases h2 : H.mem (G.mul (G.inv g2) x) with
        | false => rfl
        | true =>
            rw [hEq1] at h1
            rw [H.mem_mul hSame h2] at h1
            exact Bool.noConfusion h1
  have hFindEq : ∀ {n : Nat} {p q : Fin n → Bool}, (∀ x, p x = q x) → findFin? p = findFin? q := by
    intro n
    induction n with
    | zero => intro _ _ _; rfl
    | succ n ih =>
        intro p q hpq
        unfold findFin?
        rw [hpq ⟨0, Nat.zero_lt_succ n⟩]
        cases q ⟨0, Nat.zero_lt_succ n⟩ with
        | true => rfl
        | false => rw [ih (fun i => hpq i.succ)]
  unfold canonRep
  rw [hFindEq hPred]
  cases hF : findFin? (fun x : Fin G.order => H.mem (G.mul (G.inv g2) x)) with
  | some _ => rfl
  | none =>
      exfalso
      have hNone := findFin?_eq_none (p := fun x : Fin G.order => H.mem (G.mul (G.inv g2) x)) hF g2
      rw [G.inv_mul, H.mem_id] at hNone
      exact Bool.noConfusion hNone

theorem canonRep_eq_iff (H : Subgroup G) (g1 g2 : Fin G.order) :
    H.canonRep g1 = H.canonRep g2 ↔ H.mem (G.mul (G.inv g1) g2) = true := by
  constructor
  · intro hEq
    have h1 := H.canonRep_mem_coset g1
    have h2 := H.canonRep_mem_coset g2
    rw [← hEq] at h2
    have hProd := H.mem_mul h1 (H.mem_inv h2)
    have hSimp : G.mul (G.mul (G.inv g1) (H.canonRep g1)) (G.inv (G.mul (G.inv g2) (H.canonRep g1))) =
        G.mul (G.inv g1) g2 := by
      rw [G.inv_mul_rev, G.inv_inv, G.mul_assoc, ← G.mul_assoc (H.canonRep g1), G.mul_inv, G.id_mul]
    rwa [hSimp] at hProd
  · exact H.canonRep_same_coset_eq

theorem canonRep_idem (H : Subgroup G) (g : Fin G.order) :
    H.canonRep (H.canonRep g) = H.canonRep g :=
  (H.canonRep_same_coset_eq (H.canonRep_mem_coset g)).symm

/-- Predicate identifying the canonical left coset representatives of `H` in `G`. -/
@[expose] def isCanonRep (H : Subgroup G) (g : Fin G.order) : Bool :=
  decide (H.canonRep g = g)

/-- The index `[G : H]` counted as the number of distinct canonical left coset representatives. -/
@[expose] def index (H : Subgroup G) : Nat :=
  countFin (H.isCanonRep)

theorem isCanonRep_canonRep (H : Subgroup G) (g : Fin G.order) :
    H.isCanonRep (H.canonRep g) = true :=
  decide_eq_true (H.canonRep_idem g)

theorem index_pos (H : Subgroup G) : 0 < H.index :=
  countFin_pos_of_mem (H.canonRep G.id) (H.isCanonRep_canonRep G.id)

/-- Enumerate the `H.index` distinct canonical left coset representatives of `H` in `G`. -/
def cosetRep (H : Subgroup G) (i : Fin H.index) : Fin G.order :=
  enumFiltered H.isCanonRep i

theorem cosetRep_isCanon (H : Subgroup G) (i : Fin H.index) :
    H.canonRep (H.cosetRep i) = H.cosetRep i :=
  of_decide_eq_true (enumFiltered_mem H.isCanonRep i)

theorem cosetRep_injective (H : Subgroup G) {i j : Fin H.index}
    (h : H.cosetRep i = H.cosetRep j) : i = j :=
  enumFiltered_injective H.isCanonRep h

/-- Project any group element `g` to the index of its left coset `g H` in `Fin H.index`. -/
def cosetIdx (H : Subgroup G) (g : Fin G.order) : Fin H.index :=
  enumFilteredIdx H.isCanonRep (H.canonRep g) (H.isCanonRep_canonRep g)

theorem cosetRep_cosetIdx (H : Subgroup G) (g : Fin G.order) :
    H.cosetRep (H.cosetIdx g) = H.canonRep g :=
  enumFiltered_idx H.isCanonRep (H.canonRep g) (H.isCanonRep_canonRep g)

theorem cosetIdx_cosetRep (H : Subgroup G) (i : Fin H.index) :
    H.cosetIdx (H.cosetRep i) = i :=
  H.cosetRep_injective (by rw [H.cosetRep_cosetIdx, H.cosetRep_isCanon])

theorem cosetIdx_eq_iff (H : Subgroup G) (g1 g2 : Fin G.order) :
    H.cosetIdx g1 = H.cosetIdx g2 ↔ H.mem (G.mul (G.inv g1) g2) = true := by
  constructor
  · intro hEq
    have h1 := congrArg H.cosetRep hEq
    rw [H.cosetRep_cosetIdx, H.cosetRep_cosetIdx] at h1
    exact (H.canonRep_eq_iff g1 g2).mp h1
  · intro hMem
    exact H.cosetRep_injective (by
      rw [H.cosetRep_cosetIdx, H.cosetRep_cosetIdx]
      exact (H.canonRep_eq_iff g1 g2).mpr hMem)

/-- **Lagrange's Theorem**: for every decidable subgroup `H` of `G`, `[G : H] * |H| = |G|`. -/
theorem index_mul_card (H : Subgroup G) : H.index * H.card = G.order := by
  change H.index * countFin H.mem = G.order
  have h1 : countFin (fun _ : Fin (H.index * countFin H.mem) => true) =
      countFin (fun _ : Fin G.order => true) := by
    let f : Fin (H.index * countFin H.mem) → Fin G.order := fun idx =>
      G.mul (H.cosetRep (fstIdx idx)) (enumFiltered H.mem (sndIdx idx))
    let g : Fin G.order → Fin (H.index * countFin H.mem) := fun x =>
      let i := H.cosetIdx x
      let hMem : H.mem (G.mul (G.inv (H.cosetRep i)) x) = true := by
        have hC := H.canonRep_mem_coset x
        rw [← H.cosetRep_cosetIdx x] at hC
        have hInv := H.mem_inv hC
        rw [G.inv_mul_rev, G.inv_inv] at hInv
        exact hInv
      pairIdx i (enumFilteredIdx H.mem (G.mul (G.inv (H.cosetRep i)) x) hMem)
    apply countFin_eq_of_bij f g (fun _ _ => rfl) (fun _ _ => rfl)
    · intro idx _
      dsimp only [f, g]
      have hIdx : H.cosetIdx (G.mul (H.cosetRep (fstIdx idx)) (enumFiltered H.mem (sndIdx idx))) =
          fstIdx idx := by
        have hEqIdx : H.cosetIdx (G.mul (H.cosetRep (fstIdx idx)) (enumFiltered H.mem (sndIdx idx))) =
            H.cosetIdx (H.cosetRep (fstIdx idx)) := by
          apply (H.cosetIdx_eq_iff _ _).mpr
          rw [G.inv_mul_rev, G.mul_assoc, G.inv_mul, G.mul_id]
          exact H.mem_inv (enumFiltered_mem H.mem (sndIdx idx))
        exact hEqIdx.trans (H.cosetIdx_cosetRep (fstIdx idx))
      have hElm : G.mul (G.inv (H.cosetRep (H.cosetIdx
          (G.mul (H.cosetRep (fstIdx idx)) (enumFiltered H.mem (sndIdx idx))))))
          (G.mul (H.cosetRep (fstIdx idx)) (enumFiltered H.mem (sndIdx idx))) =
          enumFiltered H.mem (sndIdx idx) := by
        rw [hIdx, ← G.mul_assoc, G.inv_mul, G.id_mul]
      have hVal : ∀ hM, (enumFilteredIdx H.mem (G.mul (G.inv (H.cosetRep (H.cosetIdx
          (G.mul (H.cosetRep (fstIdx idx)) (enumFiltered H.mem (sndIdx idx))))))
          (G.mul (H.cosetRep (fstIdx idx)) (enumFiltered H.mem (sndIdx idx)))) hM).val = (sndIdx idx).val := by
        intro hM
        have hE : enumFiltered H.mem (enumFilteredIdx H.mem _ hM) = enumFiltered H.mem (sndIdx idx) := by
          rw [enumFiltered_idx]; exact hElm
        exact congrArg Fin.val (enumFiltered_injective H.mem hE)
      conv_rhs => rw [← pairIdx_fst_snd idx]
      apply Fin.ext
      unfold pairIdx; dsimp only; rw [hVal, hIdx]
    · intro x _
      dsimp only [f, g]
      rw [fstIdx_pairIdx, sndIdx_pairIdx, enumFiltered_idx, ← G.mul_assoc, G.mul_inv, G.id_mul]
  rwa [countFin_true, countFin_true] at h1

/-- Explicit `FinGroup` structure on a decidable subgroup `H` (`order = H.card`). -/
@[expose] def toFinGroup (H : Subgroup G) : FinGroup where
  order := H.card
  order_pos := H.card_pos
  id := enumFilteredIdx H.mem G.id H.mem_id
  mul a b := enumFilteredIdx H.mem
    (G.mul (enumFiltered H.mem a) (enumFiltered H.mem b))
    (H.mem_mul (enumFiltered_mem H.mem a) (enumFiltered_mem H.mem b))
  inv a := enumFilteredIdx H.mem
    (G.inv (enumFiltered H.mem a))
    (H.mem_inv (enumFiltered_mem H.mem a))
  mul_assoc a b c := enumFiltered_injective H.mem (by
    rw [enumFiltered_idx, enumFiltered_idx, enumFiltered_idx, enumFiltered_idx, G.mul_assoc])
  id_mul a := enumFiltered_injective H.mem (by
    rw [enumFiltered_idx, enumFiltered_idx, G.id_mul])
  mul_id a := enumFiltered_injective H.mem (by
    rw [enumFiltered_idx, enumFiltered_idx, G.mul_id])
  mul_inv a := enumFiltered_injective H.mem (by
    rw [enumFiltered_idx, enumFiltered_idx, enumFiltered_idx, G.mul_inv])
  inv_mul a := enumFiltered_injective H.mem (by
    rw [enumFiltered_idx, enumFiltered_idx, enumFiltered_idx, G.inv_mul])

/-- Canonical injective inclusion `H.toFinGroup → G`. -/
def incl (H : Subgroup G) (a : Fin H.toFinGroup.order) : Fin G.order :=
  enumFiltered H.mem a

theorem incl_mem (H : Subgroup G) (a : Fin H.toFinGroup.order) : H.mem (H.incl a) = true :=
  enumFiltered_mem H.mem a

theorem incl_injective (H : Subgroup G) {a b : Fin H.toFinGroup.order}
    (h : H.incl a = H.incl b) : a = b :=
  enumFiltered_injective H.mem h

theorem incl_mul (H : Subgroup G) (a b : Fin H.toFinGroup.order) :
    H.incl (H.toFinGroup.mul a b) = G.mul (H.incl a) (H.incl b) :=
  enumFiltered_idx H.mem _ _

theorem incl_id (H : Subgroup G) : H.incl H.toFinGroup.id = G.id :=
  enumFiltered_idx H.mem G.id H.mem_id

theorem incl_inv (H : Subgroup G) (a : Fin H.toFinGroup.order) :
    H.incl (H.toFinGroup.inv a) = G.inv (H.incl a) :=
  enumFiltered_idx H.mem _ _

private theorem cosetMul_well (H : Subgroup G) (hNorm : H.Normal (Subgroup.top G))
    {a1 a2 b1 b2 : Fin G.order}
    (ha : H.mem (G.mul (G.inv a1) a2) = true) (hb : H.mem (G.mul (G.inv b1) b2) = true) :
    H.mem (G.mul (G.inv (G.mul a1 b1)) (G.mul a2 b2)) = true := by
  have hConj := hNorm.2 (G.inv b1) (G.mul (G.inv a1) a2) rfl ha
  have hEq : G.mul (G.inv (G.mul a1 b1)) (G.mul a2 b2) =
      G.mul (G.mul (G.inv b1) (G.mul (G.mul (G.inv a1) a2) (G.inv (G.inv b1))))
        (G.mul (G.inv b1) b2) := by
    rw [G.inv_mul_rev, G.inv_inv]
    calc G.mul (G.mul (G.inv b1) (G.inv a1)) (G.mul a2 b2)
        = G.mul (G.inv b1) (G.mul (G.mul (G.inv a1) a2) b2) := by
          rw [G.mul_assoc, G.mul_assoc (G.inv a1)]
      _ = G.mul (G.inv b1) (G.mul (G.mul (G.inv a1) a2) (G.mul (G.mul b1 (G.inv b1)) b2)) := by
          rw [G.mul_inv, G.id_mul]
      _ = G.mul (G.mul (G.inv b1) (G.mul (G.mul (G.inv a1) a2) b1)) (G.mul (G.inv b1) b2) := by
          rw [G.mul_assoc b1, ← G.mul_assoc (G.mul (G.inv a1) a2) b1, ← G.mul_assoc (G.inv b1)]
  rw [hEq]
  exact H.mem_mul hConj hb

private theorem cosetIdx_mul_rep (H : Subgroup G) (hNorm : H.Normal (Subgroup.top G))
    (x y : Fin G.order) :
    H.cosetIdx (G.mul (H.cosetRep (H.cosetIdx x)) (H.cosetRep (H.cosetIdx y))) =
      H.cosetIdx (G.mul x y) := by
  apply (H.cosetIdx_eq_iff _ _).mpr
  apply cosetMul_well H hNorm
  · have h1 := H.mem_inv (H.canonRep_mem_coset x)
    rw [← H.cosetRep_cosetIdx x, G.inv_mul_rev, G.inv_inv] at h1; exact h1
  · have h2 := H.mem_inv (H.canonRep_mem_coset y)
    rw [← H.cosetRep_cosetIdx y, G.inv_mul_rev, G.inv_inv] at h2; exact h2

private theorem cosetIdx_inv_rep (H : Subgroup G) (hNorm : H.Normal (Subgroup.top G))
    (x : Fin G.order) :
    H.cosetIdx (G.inv (H.cosetRep (H.cosetIdx x))) = H.cosetIdx (G.inv x) := by
  apply (H.cosetIdx_eq_iff _ _).mpr
  have h1 := H.canonRep_mem_coset x
  rw [← H.cosetRep_cosetIdx x] at h1
  have hConj := hNorm.2 x (G.mul (G.inv x) (H.cosetRep (H.cosetIdx x))) rfl h1
  have hEq : G.mul (G.inv (G.inv (H.cosetRep (H.cosetIdx x)))) (G.inv x) =
      G.mul x (G.mul (G.mul (G.inv x) (H.cosetRep (H.cosetIdx x))) (G.inv x)) := by
    rw [G.inv_inv, ← G.mul_assoc x, ← G.mul_assoc x, G.mul_inv, G.id_mul]
  rw [hEq]; exact hConj

/-- Quotient-free explicit quotient `FinGroup` `G / H` on `Fin H.index` for a normal subgroup `H ◁ G`. -/
@[expose] def quotientGroup (H : Subgroup G) (hNorm : H.Normal (Subgroup.top G)) : FinGroup where
  order := H.index
  order_pos := H.index_pos
  id := H.cosetIdx G.id
  mul i j := H.cosetIdx (G.mul (H.cosetRep i) (H.cosetRep j))
  inv i := H.cosetIdx (G.inv (H.cosetRep i))
  mul_assoc i j k := by
    calc H.cosetIdx (G.mul (H.cosetRep (H.cosetIdx (G.mul (H.cosetRep i) (H.cosetRep j)))) (H.cosetRep k))
        = H.cosetIdx (G.mul (H.cosetRep (H.cosetIdx (G.mul (H.cosetRep i) (H.cosetRep j))))
            (H.cosetRep (H.cosetIdx (H.cosetRep k)))) := by rw [H.cosetIdx_cosetRep k]
      _ = H.cosetIdx (G.mul (G.mul (H.cosetRep i) (H.cosetRep j)) (H.cosetRep k)) :=
          cosetIdx_mul_rep H hNorm _ _
      _ = H.cosetIdx (G.mul (H.cosetRep i) (G.mul (H.cosetRep j) (H.cosetRep k))) := by rw [G.mul_assoc]
      _ = H.cosetIdx (G.mul (H.cosetRep (H.cosetIdx (H.cosetRep i)))
            (H.cosetRep (H.cosetIdx (G.mul (H.cosetRep j) (H.cosetRep k))))) :=
          (cosetIdx_mul_rep H hNorm _ _).symm
      _ = H.cosetIdx (G.mul (H.cosetRep i)
            (H.cosetRep (H.cosetIdx (G.mul (H.cosetRep j) (H.cosetRep k))))) := by
          rw [H.cosetIdx_cosetRep i]
  id_mul i := by
    calc H.cosetIdx (G.mul (H.cosetRep (H.cosetIdx G.id)) (H.cosetRep i))
        = H.cosetIdx (G.mul (H.cosetRep (H.cosetIdx G.id)) (H.cosetRep (H.cosetIdx (H.cosetRep i)))) := by
          rw [H.cosetIdx_cosetRep i]
      _ = H.cosetIdx (G.mul G.id (H.cosetRep i)) := cosetIdx_mul_rep H hNorm _ _
      _ = i := by rw [G.id_mul, H.cosetIdx_cosetRep i]
  mul_id i := by
    calc H.cosetIdx (G.mul (H.cosetRep i) (H.cosetRep (H.cosetIdx G.id)))
        = H.cosetIdx (G.mul (H.cosetRep (H.cosetIdx (H.cosetRep i))) (H.cosetRep (H.cosetIdx G.id))) := by
          rw [H.cosetIdx_cosetRep i]
      _ = H.cosetIdx (G.mul (H.cosetRep i) G.id) := cosetIdx_mul_rep H hNorm _ _
      _ = i := by rw [G.mul_id, H.cosetIdx_cosetRep i]
  mul_inv i := by
    calc H.cosetIdx (G.mul (H.cosetRep i) (H.cosetRep (H.cosetIdx (G.inv (H.cosetRep i)))))
        = H.cosetIdx (G.mul (H.cosetRep (H.cosetIdx (H.cosetRep i)))
            (H.cosetRep (H.cosetIdx (G.inv (H.cosetRep i))))) := by rw [H.cosetIdx_cosetRep i]
      _ = H.cosetIdx (G.mul (H.cosetRep i) (G.inv (H.cosetRep i))) := cosetIdx_mul_rep H hNorm _ _
      _ = H.cosetIdx G.id := by rw [G.mul_inv]
  inv_mul i := by
    calc H.cosetIdx (G.mul (H.cosetRep (H.cosetIdx (G.inv (H.cosetRep i)))) (H.cosetRep i))
        = H.cosetIdx (G.mul (H.cosetRep (H.cosetIdx (G.inv (H.cosetRep i))))
            (H.cosetRep (H.cosetIdx (H.cosetRep i)))) := by rw [H.cosetIdx_cosetRep i]
      _ = H.cosetIdx (G.mul (G.inv (H.cosetRep i)) (H.cosetRep i)) := cosetIdx_mul_rep H hNorm _ _
      _ = H.cosetIdx G.id := by rw [G.inv_mul]

theorem quotientProj_mul (H : Subgroup G) (hNorm : H.Normal (Subgroup.top G)) (x y : Fin G.order) :
    H.cosetIdx (G.mul x y) = (H.quotientGroup hNorm).mul (H.cosetIdx x) (H.cosetIdx y) :=
  (cosetIdx_mul_rep H hNorm x y).symm

theorem quotientProj_eq_id_iff (H : Subgroup G) (hNorm : H.Normal (Subgroup.top G)) (x : Fin G.order) :
    H.cosetIdx x = (H.quotientGroup hNorm).id ↔ H.mem x = true :=
  (H.cosetIdx_eq_iff x G.id).trans
    ⟨fun h => by rw [G.mul_id] at h; have hI := H.mem_inv h; rwa [G.inv_inv] at hI,
     fun h => by rw [G.mul_id]; exact H.mem_inv h⟩

end Subgroup

/-! ## Section 2: `FinGroup` homomorphisms and solvable-group closure -/

set_option genInjectivity false in
/-- Explicit group homomorphism between finite groups `G1 → G2`. -/
structure FinGroupHom (G1 G2 : FinGroup) where
  /-- Underlying function `Fin G1.order → Fin G2.order`. -/
  toFun : Fin G1.order → Fin G2.order
  /-- Multiplication preservation `toFun (a * b) = toFun a * toFun b`. -/
  map_mul : ∀ a b, toFun (G1.mul a b) = G2.mul (toFun a) (toFun b)

namespace FinGroupHom

theorem map_id {G1 G2 : FinGroup} (φ : FinGroupHom G1 G2) : φ.toFun G1.id = G2.id := by
  have h := φ.map_mul G1.id G1.id
  rw [G1.id_mul] at h
  have h2 := congrArg (G2.mul (G2.inv (φ.toFun G1.id))) h
  rw [G2.inv_mul, ← G2.mul_assoc, G2.inv_mul, G2.id_mul] at h2
  exact h2.symm

theorem map_inv {G1 G2 : FinGroup} (φ : FinGroupHom G1 G2) (a : Fin G1.order) :
    φ.toFun (G1.inv a) = G2.inv (φ.toFun a) := by
  have h := φ.map_mul (G1.inv a) a
  rw [G1.inv_mul, φ.map_id] at h
  have h2 := congrArg (fun x => G2.mul x (G2.inv (φ.toFun a))) h
  rw [G2.id_mul, G2.mul_assoc, G2.mul_inv, G2.mul_id] at h2
  exact h2.symm

theorem map_comm {G1 G2 : FinGroup} (φ : FinGroupHom G1 G2) (a b : Fin G1.order) :
    φ.toFun (G1.comm a b) = G2.comm (φ.toFun a) (φ.toFun b) := by
  unfold FinGroup.comm
  rw [φ.map_mul, φ.map_mul, φ.map_mul, φ.map_inv, φ.map_inv]

/-- Canonical injective homomorphism `H.toFinGroup → G`. -/
def ofSubgroup {G : FinGroup} (H : Subgroup G) : FinGroupHom H.toFinGroup G where
  toFun := H.incl
  map_mul := H.incl_mul

/-- Canonical surjective homomorphism `G → G / H` for `H ◁ G`. -/
def quotientProj {G : FinGroup} (H : Subgroup G) (hNorm : H.Normal (Subgroup.top G)) :
    FinGroupHom G (H.quotientGroup hNorm) where
  toFun := H.cosetIdx
  map_mul := H.quotientProj_mul hNorm

end FinGroupHom

/-- Every member of `derivedAt G.regularAction k` is left-multiplication by an element of
`Subgroup.derivedSeries G k`. -/
theorem derivedAt_mem_derivedSeries (G : FinGroup) : (k : Nat) →
    ∀ {b : Bijection G.order G.order}, (derivedAt G.regularAction k).contains b →
      ∃ g : Fin G.order, (Subgroup.derivedSeries G k).mem g = true ∧ Bijection.Same (G.leftMul g) b
  | 0, _, ⟨g, hSame⟩ => ⟨g, by rw [Subgroup.derivedSeries_zero]; rfl, Bijection.same_symm hSame⟩
  | k + 1, _, hb => by
      induction hb with
      | identity => exact ⟨G.id, (Subgroup.derivedSeries G (k + 1)).mem_id, G.leftMul_id_same⟩
      | commutator hL hR =>
          obtain ⟨a, ha, hSa⟩ := derivedAt_mem_derivedSeries G k hL
          obtain ⟨b, hb, hSb⟩ := derivedAt_mem_derivedSeries G k hR
          have hCommMem : (Subgroup.derivedSeries G (k + 1)).mem (G.comm a b) = true := by
            rw [Subgroup.derivedSeries_succ]
            exact Subgroup.derivedSubgroup_commIn (Subgroup.derivedSeries G k) a b ha hb
          refine ⟨G.comm a b, hCommMem, ?_⟩
          intro x
          have hInvSame : ∀ (u : Bijection G.order G.order) (g : Fin G.order),
              Bijection.Same (G.leftMul g) u → ∀ y, u.reverse.forward y = G.mul (G.inv g) y := by
            intro u g hSu y
            have hInj : ∀ {p q}, u.forward p = u.forward q → p = q := fun hEq => by
              have h1 := congrArg u.backward hEq
              rw [u.backward_forward, u.backward_forward] at h1; exact h1
            apply hInj
            change u.forward (u.backward y) = u.forward (G.mul (G.inv g) y)
            rw [u.forward_backward, ← hSu (G.mul (G.inv g) y)]
            change y = G.mul g (G.mul (G.inv g) y)
            rw [← G.mul_assoc, G.mul_inv, G.id_mul]
          change G.mul (G.comm a b) x = (Bijection.commutator _ _).forward x
          unfold Bijection.commutator Bijection.comp; dsimp only
          rw [hInvSame _ b hSb, hInvSame _ a hSa, ← hSb, ← hSa]
          change G.mul (G.mul (G.inv b) (G.mul (G.inv a) (G.mul b a))) x =
            G.mul (G.inv b) (G.mul (G.inv a) (G.mul b (G.mul a x)))
          rw [G.mul_assoc, G.mul_assoc, G.mul_assoc]
      | reverse _ ih =>
          obtain ⟨a, ha, hSa⟩ := ih
          refine ⟨G.inv a, (Subgroup.derivedSeries G (k + 1)).mem_inv ha, ?_⟩
          intro x
          have hInj : ∀ {p q : Fin G.order}, (G.leftMul a).forward p = (G.leftMul a).forward q → p = q :=
            fun hEq => G.mul_left_cancel hEq
          apply hInj
          change G.mul a (G.mul (G.inv a) x) = _
          rw [← G.mul_assoc, G.mul_inv, G.id_mul, hSa]
          exact (Bijection.forward_backward _ x).symm
      | comp _ _ ihL ihR =>
          obtain ⟨a, ha, hSa⟩ := ihL
          obtain ⟨b, hb, hSb⟩ := ihR
          refine ⟨G.mul b a, (Subgroup.derivedSeries G (k + 1)).mem_mul hb ha, ?_⟩
          intro x
          change G.mul (G.mul b a) x = _
          rw [G.mul_assoc]
          change (G.leftMul b).forward ((G.leftMul a).forward x) = _
          rw [hSa, hSb]; rfl
      | same _ hSame ih =>
          obtain ⟨a, ha, hSa⟩ := ih
          exact ⟨a, ha, fun x => (hSa x).trans (hSame x)⟩

/-- Solvability of `G.regularAction` at depth `d` is equivalent to `derivedSeries G d = bot G`. -/
theorem FinGroup.derivedAt_trivial_iff_derivedSeries_bot (G : FinGroup) (d : Nat) :
    Action.Trivial (derivedAt G.regularAction d) ↔
      ∀ g : Fin G.order, (Subgroup.derivedSeries G d).mem g = true → g = G.id := by
  constructor
  · intro hTriv g hg
    have hBot := Subgroup.derivedSeries_eq_bot_of_trivial hTriv g
    rw [hg] at hBot
    exact of_decide_eq_true hBot.symm
  · intro hBot b hb
    obtain ⟨g, hg, hSame⟩ := derivedAt_mem_derivedSeries G d hb
    have hgId := hBot g hg
    subst hgId
    intro x
    rw [← hSame x]
    exact G.id_mul x

/-- Any group homomorphism `φ : G1 → G2` maps `derivedSeries G1 k` into `derivedSeries G2 k`. -/
theorem FinGroupHom.map_derivedSeries {G1 G2 : FinGroup} (φ : FinGroupHom G1 G2) :
    (k : Nat) → ∀ g : Fin G1.order,
      (Subgroup.derivedSeries G1 k).mem g = true →
        (Subgroup.derivedSeries G2 k).mem (φ.toFun g) = true
  | 0, _, _ => by rw [Subgroup.derivedSeries_zero]; rfl
  | k + 1, g, hg => by
      let pre : Subgroup G1 :=
        { mem := fun x => (Subgroup.derivedSeries G2 (k + 1)).mem (φ.toFun x)
          mem_id := by rw [φ.map_id]; exact (Subgroup.derivedSeries G2 (k + 1)).mem_id
          mem_mul := fun ha hb => by
            rw [φ.map_mul]; exact (Subgroup.derivedSeries G2 (k + 1)).mem_mul ha hb
          mem_inv := fun ha => by
            rw [φ.map_inv]; exact (Subgroup.derivedSeries G2 (k + 1)).mem_inv ha }
      have hSub : (Subgroup.derivedSeries G1 (k + 1)).Le pre := by
        rw [Subgroup.derivedSeries_succ]
        apply Subgroup.derivedSubgroup_le_of_commIn
        intro a b ha hb
        change (Subgroup.derivedSeries G2 (k + 1)).mem (φ.toFun (G1.comm a b)) = true
        rw [φ.map_comm, Subgroup.derivedSeries_succ]
        exact Subgroup.derivedSubgroup_commIn (Subgroup.derivedSeries G2 k)
          (φ.toFun a) (φ.toFun b) (φ.map_derivedSeries k a ha) (φ.map_derivedSeries k b hb)
      exact hSub g hg

/-- **Solvability passes to subgroups / injective images**: if `φ : G1 → G2` is injective and `G2`
is solvable at depth `d`, then `G1` is solvable at depth `d`. -/
theorem FinGroup.solvable_of_injective_hom {G1 G2 : FinGroup} (φ : FinGroupHom G1 G2)
    (hInj : ∀ {a b}, φ.toFun a = φ.toFun b → a = b)
    {d : Nat} (hSolv : Action.Trivial (derivedAt G2.regularAction d)) :
    Action.Trivial (derivedAt G1.regularAction d) := by
  have hSolv' := (FinGroup.derivedAt_trivial_iff_derivedSeries_bot G2 d).mp hSolv
  apply (FinGroup.derivedAt_trivial_iff_derivedSeries_bot G1 d).mpr
  intro g hg
  have h2 := hSolv' (φ.toFun g) (φ.map_derivedSeries d g hg)
  exact hInj (h2.trans φ.map_id.symm)

/-- **Solvability passes to quotients / surjective images**: if `φ : G1 → G2` is surjective and `G1`
is solvable at depth `d`, then `G2` is solvable at depth `d`. -/
theorem FinGroup.solvable_of_surjective_hom {G1 G2 : FinGroup} (φ : FinGroupHom G1 G2)
    (hSurj : ∀ y : Fin G2.order, ∃ x : Fin G1.order, φ.toFun x = y)
    {d : Nat} (hSolv : Action.Trivial (derivedAt G1.regularAction d)) :
    Action.Trivial (derivedAt G2.regularAction d) := by
  have hImage : ∀ (k : Nat) (y : Fin G2.order),
      (Subgroup.derivedSeries G2 k).mem y = true →
      ∃ x : Fin G1.order, (Subgroup.derivedSeries G1 k).mem x = true ∧ φ.toFun x = y := by
    intro k
    induction k with
    | zero =>
        intro y _
        obtain ⟨x, hx⟩ := hSurj y
        exact ⟨x, by rw [Subgroup.derivedSeries_zero]; rfl, hx⟩
    | succ k ih =>
        let imgSub : Subgroup G2 :=
          { mem := fun y => anyFin fun x : Fin G1.order =>
              (Subgroup.derivedSeries G1 (k + 1)).mem x && decide (φ.toFun x = y)
            mem_id := anyFin_eq_true.mpr ⟨G1.id, by
              rw [(Subgroup.derivedSeries G1 (k + 1)).mem_id, decide_eq_true φ.map_id]; rfl⟩
            mem_mul := fun {y1 y2} hy1 hy2 => by
              obtain ⟨x1, hx1⟩ := anyFin_eq_true.mp hy1
              obtain ⟨x2, hx2⟩ := anyFin_eq_true.mp hy2
              cases hm1 : (Subgroup.derivedSeries G1 (k + 1)).mem x1 with
              | false => rw [hm1] at hx1; exact Bool.noConfusion hx1
              | true =>
                  rw [hm1, Bool.true_and] at hx1
                  cases hm2 : (Subgroup.derivedSeries G1 (k + 1)).mem x2 with
                  | false => rw [hm2] at hx2; exact Bool.noConfusion hx2
                  | true =>
                      rw [hm2, Bool.true_and] at hx2
                      refine anyFin_eq_true.mpr ⟨G1.mul x1 x2, ?_⟩
                      rw [(Subgroup.derivedSeries G1 (k + 1)).mem_mul hm1 hm2, Bool.true_and,
                        φ.map_mul, of_decide_eq_true hx1, of_decide_eq_true hx2, decide_eq_true rfl]
            mem_inv := fun {y1} hy1 => by
              obtain ⟨x1, hx1⟩ := anyFin_eq_true.mp hy1
              cases hm1 : (Subgroup.derivedSeries G1 (k + 1)).mem x1 with
              | false => rw [hm1] at hx1; exact Bool.noConfusion hx1
              | true =>
                  rw [hm1, Bool.true_and] at hx1
                  refine anyFin_eq_true.mpr ⟨G1.inv x1, ?_⟩
                  rw [(Subgroup.derivedSeries G1 (k + 1)).mem_inv hm1, Bool.true_and,
                    φ.map_inv, of_decide_eq_true hx1, decide_eq_true rfl] }
        have hLe : (Subgroup.derivedSeries G2 (k + 1)).Le imgSub := by
          rw [Subgroup.derivedSeries_succ]
          apply Subgroup.derivedSubgroup_le_of_commIn
          intro a b ha hb
          obtain ⟨xa, hxaM, hxaE⟩ := ih a ha
          obtain ⟨xb, hxbM, hxbE⟩ := ih b hb
          refine anyFin_eq_true.mpr ⟨G1.comm xa xb, ?_⟩
          rw [Subgroup.derivedSeries_succ,
            Subgroup.derivedSubgroup_commIn (Subgroup.derivedSeries G1 k) xa xb hxaM hxbM,
            Bool.true_and, φ.map_comm, hxaE, hxbE, decide_eq_true rfl]
        intro y hy
        obtain ⟨x, hx⟩ := anyFin_eq_true.mp (hLe y hy)
        cases hm : (Subgroup.derivedSeries G1 (k + 1)).mem x with
        | false => rw [hm] at hx; exact Bool.noConfusion hx
        | true =>
            rw [hm, Bool.true_and] at hx
            exact ⟨x, hm, of_decide_eq_true hx⟩
  have hSolv' := (FinGroup.derivedAt_trivial_iff_derivedSeries_bot G1 d).mp hSolv
  apply (FinGroup.derivedAt_trivial_iff_derivedSeries_bot G2 d).mpr
  intro y hy
  obtain ⟨x, hxM, hxE⟩ := hImage d y hy
  rw [← hxE, hSolv' x hxM, φ.map_id]

/-- Every decidable subgroup of a solvable `FinGroup` is solvable. -/
theorem FinGroup.solvable_subgroup {G : FinGroup} (H : Subgroup G)
    {d : Nat} (hSolv : Action.Trivial (derivedAt G.regularAction d)) :
    Action.Trivial (derivedAt H.toFinGroup.regularAction d) :=
  FinGroup.solvable_of_injective_hom (FinGroupHom.ofSubgroup H) (fun h => H.incl_injective h) hSolv

/-- Every quotient `G / H` of a solvable `FinGroup` is solvable. -/
theorem FinGroup.solvable_quotient {G : FinGroup} (H : Subgroup G)
    (hNorm : H.Normal (Subgroup.top G))
    {d : Nat} (hSolv : Action.Trivial (derivedAt G.regularAction d)) :
    Action.Trivial (derivedAt (H.quotientGroup hNorm).regularAction d) :=
  FinGroup.solvable_of_surjective_hom (FinGroupHom.quotientProj H hNorm)
    (fun i => ⟨H.cosetRep i, H.cosetIdx_cosetRep i⟩) hSolv

/-- **Solvable-extension closure**: if `N ◁ G`, `N` is solvable at depth `d1`, and `G / N` is
solvable at depth `d2`, then `G` is solvable at depth `d2 + d1`. -/
theorem FinGroup.solvable_of_normal_extension {G : FinGroup} (N : Subgroup G)
    (hNorm : N.Normal (Subgroup.top G))
    {d1 d2 : Nat}
    (hN : Action.Trivial (derivedAt N.toFinGroup.regularAction d1))
    (hQ : Action.Trivial (derivedAt (N.quotientGroup hNorm).regularAction d2)) :
    Action.Trivial (derivedAt G.regularAction (d2 + d1)) := by
  have hN' := (FinGroup.derivedAt_trivial_iff_derivedSeries_bot N.toFinGroup d1).mp hN
  have hQ' := (FinGroup.derivedAt_trivial_iff_derivedSeries_bot (N.quotientGroup hNorm) d2).mp hQ
  apply (FinGroup.derivedAt_trivial_iff_derivedSeries_bot G (d2 + d1)).mpr
  have hStep0 : ∀ g, (Subgroup.derivedSeries G d2).mem g = true → N.mem g = true := by
    intro g hg
    have hProj := (FinGroupHom.quotientProj N hNorm).map_derivedSeries d2 g hg
    exact (N.quotientProj_eq_id_iff hNorm g).mp (hQ' _ hProj)
  have hStep : ∀ (k : Nat) (g : Fin G.order),
      (Subgroup.derivedSeries G (d2 + k)).mem g = true →
      ∃ n : Fin N.toFinGroup.order,
        (Subgroup.derivedSeries N.toFinGroup k).mem n = true ∧ N.incl n = g := by
    intro k
    induction k with
    | zero =>
        intro g hg
        have hMem := hStep0 g hg
        exact ⟨enumFilteredIdx N.mem g hMem, by rw [Subgroup.derivedSeries_zero]; rfl,
          enumFiltered_idx N.mem g hMem⟩
    | succ k ih =>
        let imgSub : Subgroup G :=
          { mem := fun g => anyFin fun n : Fin N.toFinGroup.order =>
              (Subgroup.derivedSeries N.toFinGroup (k + 1)).mem n && decide (N.incl n = g)
            mem_id := anyFin_eq_true.mpr ⟨N.toFinGroup.id, by
              rw [(Subgroup.derivedSeries N.toFinGroup (k + 1)).mem_id,
                decide_eq_true N.incl_id]; rfl⟩
            mem_mul := fun {g1 g2} hg1 hg2 => by
              obtain ⟨n1, hn1⟩ := anyFin_eq_true.mp hg1
              obtain ⟨n2, hn2⟩ := anyFin_eq_true.mp hg2
              cases hm1 : (Subgroup.derivedSeries N.toFinGroup (k + 1)).mem n1 with
              | false => rw [hm1] at hn1; exact Bool.noConfusion hn1
              | true =>
                  rw [hm1, Bool.true_and] at hn1
                  cases hm2 : (Subgroup.derivedSeries N.toFinGroup (k + 1)).mem n2 with
                  | false => rw [hm2] at hn2; exact Bool.noConfusion hn2
                  | true =>
                      rw [hm2, Bool.true_and] at hn2
                      refine anyFin_eq_true.mpr ⟨N.toFinGroup.mul n1 n2, ?_⟩
                      rw [(Subgroup.derivedSeries N.toFinGroup (k + 1)).mem_mul hm1 hm2,
                        Bool.true_and, N.incl_mul, of_decide_eq_true hn1, of_decide_eq_true hn2,
                        decide_eq_true rfl]
            mem_inv := fun {g1} hg1 => by
              obtain ⟨n1, hn1⟩ := anyFin_eq_true.mp hg1
              cases hm1 : (Subgroup.derivedSeries N.toFinGroup (k + 1)).mem n1 with
              | false => rw [hm1] at hn1; exact Bool.noConfusion hn1
              | true =>
                  rw [hm1, Bool.true_and] at hn1
                  refine anyFin_eq_true.mpr ⟨N.toFinGroup.inv n1, ?_⟩
                  rw [(Subgroup.derivedSeries N.toFinGroup (k + 1)).mem_inv hm1,
                    Bool.true_and, N.incl_inv, of_decide_eq_true hn1, decide_eq_true rfl] }
        have hLe : (Subgroup.derivedSeries G (d2 + (k + 1))).Le imgSub := by
          have hSucc : d2 + (k + 1) = (d2 + k) + 1 := (Nat.add_assoc d2 k 1).symm
          rw [hSucc, Subgroup.derivedSeries_succ]
          apply Subgroup.derivedSubgroup_le_of_commIn
          intro a b ha hb
          obtain ⟨na, hnaM, hnaE⟩ := ih a ha
          obtain ⟨nb, hnbM, hnbE⟩ := ih b hb
          refine anyFin_eq_true.mpr ⟨N.toFinGroup.comm na nb, ?_⟩
          have hCommEq : N.incl (N.toFinGroup.comm na nb) = G.comm a b := by
            have hMap := (FinGroupHom.ofSubgroup N).map_comm na nb
            change N.incl (N.toFinGroup.comm na nb) = G.comm (N.incl na) (N.incl nb) at hMap
            rw [hMap, hnaE, hnbE]
          rw [Subgroup.derivedSeries_succ,
            Subgroup.derivedSubgroup_commIn (Subgroup.derivedSeries N.toFinGroup k) na nb hnaM hnbM,
            Bool.true_and, hCommEq, decide_eq_true rfl]
        intro g hg
        obtain ⟨n, hn⟩ := anyFin_eq_true.mp (hLe g hg)
        cases hm : (Subgroup.derivedSeries N.toFinGroup (k + 1)).mem n with
        | false => rw [hm] at hn; exact Bool.noConfusion hn
        | true =>
            rw [hm, Bool.true_and] at hn
            exact ⟨n, hm, of_decide_eq_true hn⟩
  intro g hg
  obtain ⟨n, hnM, hnE⟩ := hStep d1 g hg
  rw [← hnE, hN' n hnM, N.incl_id]

/-! ## Section 3: Tower law, Stabilizer subgroup, Primitive Element Theorem, and Galois Correspondence -/

section GaloisCorrespondence

variable {K : Type*} [ExplicitField K] [DecidableEq K]

omit [DecidableEq K] in
private theorem sumFin_algElem_val {d m : Nat} {A : FinAlgebra K d}
    (f : Fin m → AlgElem A) (i : Fin d) :
    (sumFin f).val i = sumFin (fun j : Fin m => (f j).val i) := by
  induction m with
  | zero =>
      change (0 : AlgElem A).val i = 0
      rw [AlgElem.zero_val, vecZero_apply]
  | succ m ih =>
      rw [sumFin_succ, sumFin_succ, AlgElem.add_val, vecAdd_apply, ih]

private def finRangeList : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => ⟨0, Nat.zero_lt_succ n⟩ :: (finRangeList n).map Fin.succ

private theorem length_finRangeList : (n : Nat) → (finRangeList n).length = n
  | 0 => rfl
  | n + 1 => by
      change ((finRangeList n).map Fin.succ).length + 1 = n + 1
      rw [Purelib.Data.List.Map.length_map, length_finRangeList n]

private theorem mem_map_elim {α β : Type*} (f : α → β) :
    ∀ {xs : List α} {y : β}, y ∈ xs.map f → ∃ x ∈ xs, f x = y
  | [], _, h => nomatch h
  | a :: _, _, List.Mem.head _ => ⟨a, List.Mem.head _, rfl⟩
  | _ :: _, _, List.Mem.tail _ hIn =>
      let ⟨x, hx, hfx⟩ := mem_map_elim f hIn
      ⟨x, List.Mem.tail _ hx, hfx⟩

private theorem nodup_finRangeList : (n : Nat) → (finRangeList n).Nodup
  | 0 => List.Pairwise.nil
  | n + 1 => by
      apply List.pairwise_cons.mpr
      refine ⟨?_, Purelib.Data.List.Nodup.nodup_map_of_injective
        (fun _ _ h => Fin.ext (Nat.succ.inj (congrArg Fin.val h))) (nodup_finRangeList n)⟩
      intro y hy hEq
      obtain ⟨k, _, hk⟩ := mem_map_elim Fin.succ hy
      exact Nat.succ_ne_zero k.val (congrArg Fin.val (hk.trans hEq.symm))

private theorem dropWhile_map_scalar {N : Nat} (L : FinFieldExt K N) (cs : List K) :
    (cs.map (AlgElem.scalar (A := L.toFinAlgebra))).dropWhile (fun x => decide (x = 0)) =
      (cs.dropWhile (fun x => decide (x = 0))).map (AlgElem.scalar (A := L.toFinAlgebra)) := by
  induction cs with
  | nil => rfl
  | cons a rest ih =>
      by_cases ha : a = 0
      · subst ha
        have h1 : ((0 : K) :: rest).dropWhile (fun x => decide (x = 0)) =
            rest.dropWhile (fun x => decide (x = 0)) := by
          change (match decide ((0 : K) = 0) with | true => _ | false => _) = _
          rw [decide_eq_true rfl]
        have h2 : (AlgElem.scalar (A := L.toFinAlgebra) 0 ::
            rest.map (AlgElem.scalar (A := L.toFinAlgebra))).dropWhile (fun x => decide (x = 0)) =
            (rest.map (AlgElem.scalar (A := L.toFinAlgebra))).dropWhile (fun x => decide (x = 0)) := by
          rw [AlgElem.scalar_zero]
          change (match decide ((0 : AlgElem L.toFinAlgebra) = 0) with | true => _ | false => _) = _
          rw [decide_eq_true rfl]
        rw [List.map_cons, h2, ih, h1]
      · have hScNz : AlgElem.scalar (A := L.toFinAlgebra) a ≠ 0 := fun h0 =>
          ha (L.scalar_injective (h0.trans AlgElem.scalar_zero.symm))
        have h1 : (a :: rest).dropWhile (fun x => decide (x = 0)) = a :: rest := by
          change (match decide (a = 0) with | true => _ | false => _) = _
          rw [decide_eq_false ha]
        have h2 : (AlgElem.scalar (A := L.toFinAlgebra) a ::
            rest.map (AlgElem.scalar (A := L.toFinAlgebra))).dropWhile (fun x => decide (x = 0)) =
            AlgElem.scalar (A := L.toFinAlgebra) a ::
              rest.map (AlgElem.scalar (A := L.toFinAlgebra)) := by
          change (match decide (AlgElem.scalar (A := L.toFinAlgebra) a = 0) with
            | true => _ | false => _) = _
          rw [decide_eq_false hScNz]
        rw [List.map_cons, h2, h1, List.map_cons]

omit [DecidableEq K] in
private theorem one_ne_zero_of_fieldExt {d : Nat} (M : FinFieldExt K d) : (1 : K) ≠ 0 := by
  intro h10
  apply M.one_ne_zero
  apply vector_ext; intro i
  have h1 : (1 : AlgElem M.toFinAlgebra) = AlgElem.smul (1 : K) (1 : AlgElem M.toFinAlgebra) :=
    (AlgElem.one_smul _).symm
  have h2 := congrArg (fun x : AlgElem M.toFinAlgebra => x.val i) h1
  rw [AlgElem.smul_val, vecSmul_apply, h10, zero_mul] at h2
  exact h2.trans (vecZero_apply i).symm

/-- **Tower Law**: if a finite field extension `M` of degree `dM` embeds into `L` of degree `N`,
then `dM ∣ N` (with explicit cofactor `(computeRelativeBasis M L emb).deg`). -/
theorem finFieldExt_dim_dvd {dM N : Nat} (M : FinFieldExt K dM) (L : FinFieldExt K N)
    (emb : AlgEmbedding M.toFinAlgebra L.toFinAlgebra) :
    ∃ r : Nat, r * dM = N :=
  let rb := computeRelativeBasis M L emb
  ⟨rb.deg, rb.dim_eq⟩

theorem finFieldExt_dim_le {dM N : Nat} (M : FinFieldExt K dM) (L : FinFieldExt K N)
    (emb : AlgEmbedding M.toFinAlgebra L.toFinAlgebra) : dM ≤ N := by
  obtain ⟨r, hr⟩ := finFieldExt_dim_dvd M L emb
  cases r with
  | zero =>
      rw [Nat.zero_mul] at hr
      exfalso
      apply L.one_ne_zero
      apply vector_ext; intro i
      exact False.elim (Nat.not_lt_zero i.val (hr.symm ▸ i.isLt))
  | succ r' =>
      calc dM = 1 * dM := (Nat.one_mul dM).symm
      _ ≤ (r' + 1) * dM := Nat.mul_le_mul_right dM (Nat.succ_le_succ (Nat.zero_le r'))
      _ = N := hr

/-- Decidable stabilizer subgroup `Gal(L / M) ≤ G` fixing an embedded subfield `emb : M ↪ L`. -/
def AutoGroup.stabilizer {dM N : Nat} {M : FinFieldExt K dM} {L : FinFieldExt K N}
    (G : AutoGroup L) (emb : AlgEmbedding M.toFinAlgebra L.toFinAlgebra) :
    Subgroup G.toFinGroup :=
  have hFixAll : ∀ g : Fin G.order,
      (allFin fun i : Fin dM =>
        decide ((G.aut g).toFun (emb.toFun (AlgElem.basisVec i)) =
          emb.toFun (AlgElem.basisVec i))) = true ↔
      ∀ m : AlgElem M.toFinAlgebra, (G.aut g).toFun (emb.toFun m) = emb.toFun m := by
    intro g
    constructor
    · intro hAll m
      have hB := allFin_eq_true.mp hAll
      rw [AlgElem.eq_sumFin_basisVec m, emb.toAlgHom.map_sumFin, (G.aut g).map_sumFin]
      apply sumFin_congr; intro i
      rw [emb.toAlgHom.map_smul, (G.aut g).map_smul, of_decide_eq_true (hB i)]
    · intro hM
      exact allFin_eq_true.mpr fun i => decide_eq_true (hM (AlgElem.basisVec i))
  { mem := fun g => allFin fun i : Fin dM =>
      decide ((G.aut g).toFun (emb.toFun (AlgElem.basisVec i)) =
        emb.toFun (AlgElem.basisVec i))
    mem_id := (hFixAll G.id).mpr fun m => G.aut_id (emb.toFun m)
    mem_mul := fun {a b} ha hb => (hFixAll (G.mul a b)).mpr fun m => by
      rw [G.aut_mul, (hFixAll b).mp hb m, (hFixAll a).mp ha m]
    mem_inv := fun {a} ha => (hFixAll (G.inv a)).mpr fun m => by
      have h1 := (hFixAll a).mp ha m
      have h2 := congrArg (G.aut (G.inv a)).toFun h1
      rw [← G.aut_mul, G.inv_mul, G.aut_id] at h2
      exact h2.symm }

theorem AutoGroup.mem_stabilizer_iff {dM N : Nat} {M : FinFieldExt K dM} {L : FinFieldExt K N}
    (G : AutoGroup L) (emb : AlgEmbedding M.toFinAlgebra L.toFinAlgebra) (g : Fin G.order) :
    (G.stabilizer emb).mem g = true ↔
      ∀ m : AlgElem M.toFinAlgebra, (G.aut g).toFun (emb.toFun m) = emb.toFun m := by
  constructor
  · intro hAll m
    have hB := allFin_eq_true.mp hAll
    rw [AlgElem.eq_sumFin_basisVec m, emb.toAlgHom.map_sumFin, (G.aut g).map_sumFin]
    apply sumFin_congr; intro i
    rw [emb.toAlgHom.map_smul, (G.aut g).map_smul, of_decide_eq_true (hB i)]
  · intro hM
    exact allFin_eq_true.mpr fun i => decide_eq_true (hM (AlgElem.basisVec i))

/-- **Galois Correspondence (Direction 1)**: for every decidable subgroup `H ≤ G`, the stabilizer
of the fixed field `L^H` equals `H` identically. -/
theorem AutoGroup.fixedField_stabilizer_eq (hK : CharZeroField K) {N : Nat} {L : FinFieldExt K N}
    (G : AutoGroup L) (H : Subgroup G.toFinGroup) :
    ∀ g : Fin G.order, (G.stabilizer (G.fixedFieldIncl hK H)).mem g = H.mem g := by
  let S := G.stabilizer (G.fixedFieldIncl hK H)
  have hLe : H.Le S := fun g hg =>
    (G.mem_stabilizer_iff (G.fixedFieldIncl hK H) g).mpr fun x =>
      G.fixedFieldIncl_fixed hK H x g hg
  have hDimLe : G.fixedDim H ≤ G.fixedDim S := by
    let emb : AlgEmbedding (G.fixedField hK H).toFinAlgebra (G.fixedField hK S).toFinAlgebra :=
      { toFun := fun x => G.fixedFieldLift hK S ((G.fixedFieldIncl hK H).toFun x)
        map_one := by
          apply (G.fixedFieldIncl hK S).injective
          rw [G.fixedFieldIncl_lift hK S _ (fun g _ => by
              rw [(G.fixedFieldIncl hK H).map_one]; exact (G.aut g).map_one),
            (G.fixedFieldIncl hK H).map_one, (G.fixedFieldIncl hK S).map_one]
        map_add := fun x y => by
          apply (G.fixedFieldIncl hK S).injective
          have hFix : ∀ z, ∀ g, S.mem g = true →
              (G.aut g).toFun ((G.fixedFieldIncl hK H).toFun z) = (G.fixedFieldIncl hK H).toFun z :=
            fun z g hg => (G.mem_stabilizer_iff (G.fixedFieldIncl hK H) g).mp hg z
          rw [(G.fixedFieldIncl hK S).map_add, G.fixedFieldIncl_lift hK S _ (hFix (x + y)),
            G.fixedFieldIncl_lift hK S _ (hFix x), G.fixedFieldIncl_lift hK S _ (hFix y),
            (G.fixedFieldIncl hK H).map_add]
        map_mul := fun x y => by
          apply (G.fixedFieldIncl hK S).injective
          have hFix : ∀ z, ∀ g, S.mem g = true →
              (G.aut g).toFun ((G.fixedFieldIncl hK H).toFun z) = (G.fixedFieldIncl hK H).toFun z :=
            fun z g hg => (G.mem_stabilizer_iff (G.fixedFieldIncl hK H) g).mp hg z
          rw [(G.fixedFieldIncl hK S).map_mul, G.fixedFieldIncl_lift hK S _ (hFix (x * y)),
            G.fixedFieldIncl_lift hK S _ (hFix x), G.fixedFieldIncl_lift hK S _ (hFix y),
            (G.fixedFieldIncl hK H).map_mul]
        map_smul := fun c x => by
          apply (G.fixedFieldIncl hK S).injective
          have hFix : ∀ z, ∀ g, S.mem g = true →
              (G.aut g).toFun ((G.fixedFieldIncl hK H).toFun z) = (G.fixedFieldIncl hK H).toFun z :=
            fun z g hg => (G.mem_stabilizer_iff (G.fixedFieldIncl hK H) g).mp hg z
          rw [(G.fixedFieldIncl hK S).map_smul, G.fixedFieldIncl_lift hK S _ (hFix (AlgElem.smul c x)),
            G.fixedFieldIncl_lift hK S _ (hFix x), (G.fixedFieldIncl hK H).map_smul]
        injective := fun {x y} hEq => by
          apply (G.fixedFieldIncl hK H).injective
          have hFix : ∀ z, ∀ g, S.mem g = true →
              (G.aut g).toFun ((G.fixedFieldIncl hK H).toFun z) = (G.fixedFieldIncl hK H).toFun z :=
            fun z g hg => (G.mem_stabilizer_iff (G.fixedFieldIncl hK H) g).mp hg z
          have h1 := congrArg (G.fixedFieldIncl hK S).toFun hEq
          rwa [G.fixedFieldIncl_lift hK S _ (hFix x), G.fixedFieldIncl_lift hK S _ (hFix y)] at h1 }
    exact finFieldExt_dim_le (G.fixedField hK H) (G.fixedField hK S) emb
  have hArtH := G.artin_card_mul_fixedDim hK H
  have hArtS := G.artin_card_mul_fixedDim hK S
  have hCardLe : H.card ≤ S.card := countFin_mono hLe
  have hDimPos : 0 < G.fixedDim H := by
    cases hd : G.fixedDim H with
    | succ _ => exact Nat.zero_lt_succ _
    | zero =>
        rw [hd, Nat.mul_zero] at hArtH
        exfalso
        apply L.one_ne_zero
        apply vector_ext; intro i
        exact False.elim (Nat.not_lt_zero i.val (hArtH.symm ▸ i.isLt))
  have hCardEq : H.card = S.card := by
    by_cases hEq : H.card = S.card
    · exact hEq
    · exfalso
      have hLt : H.card < S.card := Nat.lt_of_le_of_ne hCardLe hEq
      have hMulLt : H.card * G.fixedDim H < S.card * G.fixedDim S :=
        Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hLt hDimPos)
          (Nat.mul_le_mul_left S.card hDimLe)
      omega0
  change countFin H.mem = countFin S.mem at hCardEq
  intro g
  cases hHg : H.mem g with
  | true => exact hLe g hHg
  | false =>
      cases hSg : S.mem g with
      | false => rfl
      | true =>
          exfalso
          have hLt := countFin_lt_of_extra hLe g hHg hSg
          omega0

/-- Deterministic two-element separation over a `CharZeroField K`: given `α, β ∈ L`,
constructs `c : K` such that `γ = α + c · β` has `g(γ) = γ ↔ g(α) = α ∧ g(β) = β`
for all `g ∈ G`. -/
def AutoGroup.separatePair (hK : CharZeroField K) {N : Nat} {L : FinFieldExt K N}
    (G : AutoGroup L) (α β : AlgElem L.toFinAlgebra) :
    { c : K // ∀ g : Fin G.order,
        (G.aut g).toFun (α + AlgElem.smul c β) = α + AlgElem.smul c β ↔
        (G.aut g).toFun α = α ∧ (G.aut g).toFun β = β } := by
  let isGood (k : Fin (G.order + 1)) : Bool :=
    allFin fun g : Fin G.order =>
      if decide ((G.aut g).toFun β = β) then true
      else decide ((G.aut g).toFun (α + AlgElem.smul (k.val : K) β) ≠ α + AlgElem.smul (k.val : K) β)
  have hExists : ∃ k : Fin (G.order + 1), isGood k = true := by
    by_cases hAny : anyFin isGood = true
    · exact anyFin_eq_true.mp hAny
    · exfalso
      have hBad : ∀ k : Fin (G.order + 1), ∃ g : Fin G.order,
          (G.aut g).toFun β ≠ β ∧
          (G.aut g).toFun (α + AlgElem.smul (k.val : K) β) = α + AlgElem.smul (k.val : K) β := by
        intro k
        have hF : isGood k = false := by
          cases h : isGood k with
          | false => rfl
          | true => exact False.elim (hAny (anyFin_eq_true.mpr ⟨k, h⟩))
        have hNotAll : ¬ (∀ g : Fin G.order,
            (if decide ((G.aut g).toFun β = β) then true
             else decide ((G.aut g).toFun (α + AlgElem.smul (k.val : K) β) ≠
               α + AlgElem.smul (k.val : K) β)) = true) := fun hAll => by
          have hT : isGood k = true := allFin_eq_true.mpr hAll
          rw [hT] at hF; exact Bool.noConfusion hF
        let badG (g : Fin G.order) : Bool :=
          !(if decide ((G.aut g).toFun β = β) then true
            else decide ((G.aut g).toFun (α + AlgElem.smul (k.val : K) β) ≠
              α + AlgElem.smul (k.val : K) β))
        cases hFind : findFin? badG with
        | some g =>
            have hT := findFin?_eq_some (p := badG) hFind
            dsimp only [badG] at hT
            by_cases hB : (G.aut g).toFun β = β
            · rw [decide_eq_true hB, ite_eq_left rfl] at hT; exact Bool.noConfusion hT
            · rw [decide_eq_false hB, ite_eq_right Bool.noConfusion] at hT
              by_cases hEq : (G.aut g).toFun (α + AlgElem.smul (k.val : K) β) =
                  α + AlgElem.smul (k.val : K) β
              · exact ⟨g, hB, hEq⟩
              · rw [decide_eq_true hEq] at hT; exact Bool.noConfusion hT
        | none =>
            exfalso
            apply hNotAll; intro g
            have hN := findFin?_eq_none (p := badG) hFind g
            dsimp only [badG] at hN
            cases hP : (if decide ((G.aut g).toFun β = β) then true
                else decide ((G.aut g).toFun (α + AlgElem.smul (k.val : K) β) ≠
                  α + AlgElem.smul (k.val : K) β)) with
            | true => rfl
            | false => rw [hP] at hN; exact Bool.noConfusion hN
      let witness (k : Fin (G.order + 1)) : Fin G.order :=
        match findFin? (fun g : Fin G.order =>
            !(decide ((G.aut g).toFun β = β)) &&
            decide ((G.aut g).toFun (α + AlgElem.smul (k.val : K) β) = α + AlgElem.smul (k.val : K) β)) with
        | some g => g
        | none => G.id
      have hWit : ∀ k : Fin (G.order + 1),
          (G.aut (witness k)).toFun β ≠ β ∧
          (G.aut (witness k)).toFun (α + AlgElem.smul (k.val : K) β) = α + AlgElem.smul (k.val : K) β := by
        intro k
        unfold witness
        cases hF : findFin? (fun g : Fin G.order =>
            !(decide ((G.aut g).toFun β = β)) &&
            decide ((G.aut g).toFun (α + AlgElem.smul (k.val : K) β) = α + AlgElem.smul (k.val : K) β)) with
        | some g =>
            have hT := findFin?_eq_some (p := fun g : Fin G.order =>
              !(decide ((G.aut g).toFun β = β)) &&
              decide ((G.aut g).toFun (α + AlgElem.smul (k.val : K) β) = α + AlgElem.smul (k.val : K) β)) hF
            cases h1 : decide ((G.aut g).toFun β = β) with
            | true => rw [h1] at hT; exact Bool.noConfusion hT
            | false =>
                rw [h1] at hT
                have h2 : decide ((G.aut g).toFun (α + AlgElem.smul (k.val : K) β) =
                    α + AlgElem.smul (k.val : K) β) = true := hT
                exact ⟨fun hB => by rw [decide_eq_true hB] at h1; exact Bool.noConfusion h1,
                  of_decide_eq_true h2⟩
        | none =>
            exfalso
            obtain ⟨g, hB, hE⟩ := hBad k
            have hN := findFin?_eq_none (p := fun g : Fin G.order =>
              !(decide ((G.aut g).toFun β = β)) &&
              decide ((G.aut g).toFun (α + AlgElem.smul (k.val : K) β) = α + AlgElem.smul (k.val : K) β)) hF g
            rw [decide_eq_false hB, decide_eq_true hE] at hN
            exact Bool.noConfusion hN
      obtain ⟨k1, k2, hLt, hSameG⟩ := fin_pigeonhole witness
      let g := witness k1
      have ⟨hBNe, hE1⟩ := hWit k1
      have ⟨_, hE2⟩ := hWit k2
      rw [← hSameG] at hE2
      rw [(G.aut g).map_add, (G.aut g).map_smul] at hE1 hE2
      have hScSub : ∀ (a b : K), AlgElem.scalar (A := L.toFinAlgebra) (a - b) =
          AlgElem.scalar a - AlgElem.scalar b := fun a b => by
        have h1 : AlgElem.scalar (A := L.toFinAlgebra) ((a - b) + b) =
            AlgElem.scalar (a - b) + AlgElem.scalar b := AlgElem.scalar_add _ _
        have h2 : (a - b) + b = a := by ring1
        rw [h2] at h1
        calc AlgElem.scalar (a - b)
            = (AlgElem.scalar (a - b) + AlgElem.scalar b) - AlgElem.scalar b := by ring1
          _ = AlgElem.scalar a - AlgElem.scalar b := by rw [← h1]
      have hSub : AlgElem.smul ((k1.val : K) - (k2.val : K)) ((G.aut g).toFun β - β) = 0 := by
        have hDiff : ((G.aut g).toFun α + AlgElem.smul (k1.val : K) ((G.aut g).toFun β)) -
            ((G.aut g).toFun α + AlgElem.smul (k2.val : K) ((G.aut g).toFun β)) =
            (α + AlgElem.smul (k1.val : K) β) - (α + AlgElem.smul (k2.val : K) β) := by
          rw [hE1, hE2]
        rw [← AlgElem.scalar_mul_eq_smul, ← AlgElem.scalar_mul_eq_smul,
          ← AlgElem.scalar_mul_eq_smul, ← AlgElem.scalar_mul_eq_smul] at hDiff
        rw [← AlgElem.scalar_mul_eq_smul, hScSub]
        calc (AlgElem.scalar (k1.val : K) - AlgElem.scalar (k2.val : K)) * ((G.aut g).toFun β - β)
            = ((G.aut g).toFun α + AlgElem.scalar (k1.val : K) * (G.aut g).toFun β -
                ((G.aut g).toFun α + AlgElem.scalar (k2.val : K) * (G.aut g).toFun β)) -
              ((α + AlgElem.scalar (k1.val : K) * β) - (α + AlgElem.scalar (k2.val : K) * β)) := by ring1
        _ = 0 := by rw [hDiff]; ring1
      have hKNe : ((k1.val : K) - (k2.val : K)) ≠ 0 := by
        intro hZ
        have hEqK : (k1.val : K) = (k2.val : K) := by
          calc (k1.val : K) = ((k1.val : K) - (k2.val : K)) + (k2.val : K) := by ring1
          _ = (k2.val : K) := by rw [hZ, zero_add]
        have hEqNat := natCast_injective_of_charZero hK hEqK
        omega0
      have hDiff0 : (G.aut g).toFun β - β = 0 := by
        have hSc0 : AlgElem.scalar (A := L.toFinAlgebra) ((k1.val : K) - (k2.val : K)) *
            ((G.aut g).toFun β - β) = 0 := by
          rwa [← AlgElem.scalar_mul_eq_smul] at hSub
        have hInv1 : ((k1.val : K) - (k2.val : K))⁻¹ * ((k1.val : K) - (k2.val : K)) = 1 := by
          rw [mul_comm]; exact ExplicitField.mul_inv_cancel _ hKNe
        calc (G.aut g).toFun β - β
            = AlgElem.scalar (((k1.val : K) - (k2.val : K))⁻¹ * ((k1.val : K) - (k2.val : K))) *
                ((G.aut g).toFun β - β) := by
              rw [hInv1, AlgElem.scalar_one, one_mul]
        _ = AlgElem.scalar ((k1.val : K) - (k2.val : K))⁻¹ *
              (AlgElem.scalar ((k1.val : K) - (k2.val : K)) * ((G.aut g).toFun β - β)) := by
              rw [AlgElem.scalar_mul, mul_assoc]
        _ = 0 := by rw [hSc0, mul_zero]
      exact hBNe (by calc (G.aut g).toFun β = ((G.aut g).toFun β - β) + β := by ring1
        _ = β := by rw [hDiff0, zero_add])
  let k0 : Fin (G.order + 1) :=
    match findFin? isGood with
    | some k => k
    | none => ⟨0, Nat.zero_lt_succ _⟩
  have hk0 : isGood k0 = true := by
    unfold k0
    cases hF : findFin? isGood with
    | some k => exact findFin?_eq_some (p := isGood) hF
    | none =>
        exfalso
        obtain ⟨k, hk⟩ := hExists
        rw [findFin?_eq_none (p := isGood) hF k] at hk; exact Bool.noConfusion hk
  refine ⟨(k0.val : K), fun g => ?_⟩
  constructor
  · intro hFix
    have hg := allFin_eq_true.mp hk0 g
    have hB : (G.aut g).toFun β = β := by
      by_cases hb : (G.aut g).toFun β = β
      · exact hb
      · rw [decide_eq_false hb, ite_eq_right Bool.noConfusion] at hg
        exact False.elim (of_decide_eq_true hg hFix)
    have hA : (G.aut g).toFun α = α := by
      rw [(G.aut g).map_add, (G.aut g).map_smul, hB] at hFix
      calc (G.aut g).toFun α
          = ((G.aut g).toFun α + AlgElem.smul (k0.val : K) β) - AlgElem.smul (k0.val : K) β := by ring1
      _ = (α + AlgElem.smul (k0.val : K) β) - AlgElem.smul (k0.val : K) β := by rw [hFix]
      _ = α := by ring1
    exact ⟨hA, hB⟩
  · rintro ⟨hA, hB⟩
    rw [(G.aut g).map_add, (G.aut g).map_smul, hA, hB]

/-- Construct a single element `θ ∈ M` whose stabilizer in `G` equals the full stabilizer
`G.stabilizer emb` of `emb : M ↪ L`. -/
def AutoGroup.separatingElem (hK : CharZeroField K) {dM N : Nat} {M : FinFieldExt K dM}
    {L : FinFieldExt K N} (G : AutoGroup L) (emb : AlgEmbedding M.toFinAlgebra L.toFinAlgebra) :
    { θ : AlgElem M.toFinAlgebra // ∀ g : Fin G.order,
        (G.aut g).toFun (emb.toFun θ) = emb.toFun θ ↔ (G.stabilizer emb).mem g = true } := by
  let rec go : (k : Nat) → k ≤ dM →
      { θ : AlgElem M.toFinAlgebra // ∀ g : Fin G.order,
          (G.aut g).toFun (emb.toFun θ) = emb.toFun θ ↔
          ∀ i : Fin dM, i.val < k →
            (G.aut g).toFun (emb.toFun (AlgElem.basisVec i)) = emb.toFun (AlgElem.basisVec i) }
    | 0, _ =>
        ⟨0, fun g => ⟨fun _ _ hi => False.elim (Nat.not_lt_zero _ hi),
          fun _ => by rw [emb.toAlgHom.map_zero, (G.aut g).map_zero]⟩⟩
    | k + 1, hk =>
        let prev := go k (Nat.le_of_succ_le hk)
        let b : AlgElem M.toFinAlgebra := AlgElem.basisVec ⟨k, hk⟩
        let sep := G.separatePair hK (emb.toFun prev.val) (emb.toFun b)
        ⟨prev.val + AlgElem.smul sep.val b, fun g => by
          rw [emb.toAlgHom.map_add, emb.toAlgHom.map_smul]
          refine (sep.property g).trans ?_
          constructor
          · rintro ⟨hPrev, hBk⟩ i hi
            by_cases hEq : i.val = k
            · have hiEq : i = ⟨k, hk⟩ := Fin.ext hEq
              rw [hiEq]; exact hBk
            · exact (prev.property g).mp hPrev i (by omega0)
          · intro hAll
            exact ⟨(prev.property g).mpr (fun i hi => hAll i (Nat.lt_succ_of_lt hi)),
              hAll ⟨k, hk⟩ (Nat.lt_succ_self k)⟩⟩
  let res := go dM (Nat.le_refl dM)
  refine ⟨res.val, fun g => (res.property g).trans ?_⟩
  refine (?_ : _ ↔ ∀ m, (G.aut g).toFun (emb.toFun m) = emb.toFun m).trans (G.mem_stabilizer_iff emb g).symm
  constructor
  · intro hB m
    rw [AlgElem.eq_sumFin_basisVec m, emb.toAlgHom.map_sumFin, (G.aut g).map_sumFin]
    apply sumFin_congr; intro i
    rw [emb.toAlgHom.map_smul, (G.aut g).map_smul, hB i i.isLt]
  · intro hM i _
    exact hM (AlgElem.basisVec i)

/-- Every element `θ` of a finite field extension `M` of degree `dM` over `K` satisfies a nonzero
polynomial `p ∈ K[X]` of degree at most `dM` (`p.degreeCount ≤ dM + 1`). -/
def annihilatingPoly {dM : Nat} (M : FinFieldExt K dM) (θ : AlgElem M.toFinAlgebra) :
    { p : DensePolynomial K // p.isZero = false ∧ p.degreeCount ≤ dM + 1 ∧ evalPolyAlg p θ = 0 } := by
  let A : Rectangular K dM (dM + 1) :=
    vectorOfFn fun i : Fin dM => vectorOfFn fun j : Fin (dM + 1) => (θ ^ j.val).val i
  have hWide : dM < dM + 1 := Nat.lt_succ_self dM
  let c : Vec K (dM + 1) := NormalForm.computeWideKernel A hWide
  have hKer := NormalForm.matrix_computeWideKernel A hWide
  have hCNz : c ≠ vectorOfFn (fun _ => 0) :=
    NormalForm.computeWideKernel_ne_zero A hWide (one_ne_zero_of_fieldExt M)
  let p : DensePolynomial K := polyOfAscCoeffs (fun j : Fin (dM + 1) => c j)
  have hEvalZero : evalPolyAlg p θ = 0 := by
    rw [evalPolyAlg_polyOfAscCoeffs]
    apply AlgElem.ext; intro i
    rw [sumFin_algElem_val, AlgElem.zero_val, vecZero_apply]
    have hRow := congrArg (fun v : Vec K dM => v i) hKer
    rw [Rectangular.apply_at, vectorOfFn_apply, vectorOfFn_apply] at hRow
    rw [← hRow]
    apply sumFin_congr; intro j
    rw [vectorOfFn_apply, AlgElem.scalar_mul_eq_smul, AlgElem.smul_val, vecSmul_apply, mul_comm]
  have hDegLe : p.degreeCount ≤ dM + 1 := by
    have hLen : p.coeffs.length = dM + 1 := by
      unfold p polyOfAscCoeffs; exact Purelib.Data.List.OfFn.Basic.length_ofFn
    exact Nat.le_trans (DensePolynomial.degreeCount_le_coeffs_length p) (Nat.le_of_eq hLen)
  have hNz : p.isZero = false := by
    cases hZ : p.isZero with
    | false => rfl
    | true =>
        exfalso
        apply hCNz
        apply vector_ext; intro j
        rw [vectorOfFn_apply]
        have hAllZ : ∀ (ls : List K), ls.dropWhile (fun x => decide (x = 0)) = [] →
            ∀ x ∈ ls, x = 0 := by
          intro ls
          induction ls with
          | nil => intro _ _ hM; exact nomatch hM
          | cons a rest ih =>
              intro hDrop x hM
              by_cases ha : a = 0
              · subst ha
                have hD : ((0 : K) :: rest).dropWhile (fun y => decide (y = 0)) =
                    rest.dropWhile (fun y => decide (y = 0)) := by
                  change (match decide ((0 : K) = 0) with | true => _ | false => _) = _
                  rw [decide_eq_true rfl]
                rw [hD] at hDrop
                cases hM with
                | head => rfl
                | tail _ hIn => exact ih hDrop x hIn
              · have hD : (a :: rest).dropWhile (fun y => decide (y = 0)) = a :: rest := by
                  change (match decide (a = 0) with | true => _ | false => _) = _
                  rw [decide_eq_false ha]
                rw [hD] at hDrop
                exact nomatch hDrop
        have hDropNil : p.coeffs.dropWhile (fun x => decide (x = 0)) = [] := by
          unfold DensePolynomial.isZero DensePolynomial.normalize at hZ
          cases hD : p.coeffs.dropWhile (fun x => decide (x = 0)) with
          | nil => rfl
          | cons _ _ => rw [hD] at hZ; exact Bool.noConfusion hZ
        have hMem : c j ∈ p.coeffs := by
          unfold p polyOfAscCoeffs
          have hOfFnMem : ∀ {n : Nat} (f : Fin n → K) (k : Fin n), f k ∈ List.ofFn f := by
            intro n f k
            induction n with
            | zero => exact Fin.elim0 k
            | succ n ih =>
                rw [Purelib.Data.List.OfFn.Basic.ofFn_succ]
                rcases k with ⟨v, hv⟩
                cases v with
                | zero => exact List.Mem.head _
                | succ m => exact List.Mem.tail _ (ih (fun r => f r.succ) ⟨m, Nat.lt_of_succ_lt_succ hv⟩)
          have hIn := hOfFnMem (fun i : Fin (dM + 1) => c ⟨dM + 1 - 1 - i.val, by omega0⟩)
            ⟨dM - j.val, by omega0⟩
          have hEqC : c ⟨dM + 1 - 1 - (dM - j.val), by omega0⟩ = c j :=
            congrArg c (Fin.ext (by have hJ := j.isLt; dsimp only; omega0))
          rwa [hEqC] at hIn
        exact hAllZ p.coeffs hDropNil (c j) hMem
  exact ⟨p, hNz, hDegLe, hEvalZero⟩

private theorem degreeCount_ge_of_orbit_roots {dM N : Nat}
    {M : FinFieldExt K dM} {L : FinFieldExt K N}
    (G : AutoGroup L) (emb : AlgEmbedding M.toFinAlgebra L.toFinAlgebra)
    (θ : AlgElem M.toFinAlgebra)
    (hSep : ∀ g : Fin G.order, (G.aut g).toFun (emb.toFun θ) = emb.toFun θ ↔
      (G.stabilizer emb).mem g = true)
    (q : DensePolynomial K) (hqNz : q.isZero = false) (hqRoot : evalPolyAlg q θ = 0) :
    (G.stabilizer emb).index < q.degreeCount := by
  let S := G.stabilizer emb
  let qL : DensePolynomial (AlgElem L.toFinAlgebra) := ⟨q.coeffs.map (AlgElem.scalar (A := L.toFinAlgebra))⟩
  have hqLNz : qL.isZero = false := by
    cases hZ : qL.isZero with
    | false => rfl
    | true =>
        exfalso
        have hDropNil : qL.coeffs.dropWhile (fun x => decide (x = 0)) = [] := by
          unfold DensePolynomial.isZero DensePolynomial.normalize at hZ
          cases hD : qL.coeffs.dropWhile (fun x => decide (x = 0)) with
          | nil => rfl
          | cons _ _ => rw [hD] at hZ; exact Bool.noConfusion hZ
        dsimp only [qL] at hDropNil
        rw [dropWhile_map_scalar L] at hDropNil
        cases hD : q.coeffs.dropWhile (fun x => decide (x = 0)) with
        | nil =>
            have hQZ : q.isZero = true := by unfold DensePolynomial.isZero DensePolynomial.normalize; rw [hD]; rfl
            rw [hQZ] at hqNz; exact Bool.noConfusion hqNz
        | cons _ _ => rw [hD] at hDropNil; exact nomatch hDropNil
  let rootsList : List (AlgElem L.toFinAlgebra) :=
    (finRangeList S.index).map fun i => (G.aut (S.cosetRep i)).toFun (emb.toFun θ)
  have hOrbInj : ∀ i j : Fin S.index,
      (G.aut (S.cosetRep i)).toFun (emb.toFun θ) = (G.aut (S.cosetRep j)).toFun (emb.toFun θ) → i = j := by
    intro i j hEq
    have hInv := congrArg (G.aut (G.inv (S.cosetRep i))).toFun hEq
    rw [← G.aut_mul, ← G.aut_mul, G.inv_mul, G.aut_id] at hInv
    have hMemS : S.mem (G.mul (G.inv (S.cosetRep i)) (S.cosetRep j)) = true := (hSep _).mp hInv.symm
    have hIdxEq := (S.cosetIdx_eq_iff (S.cosetRep i) (S.cosetRep j)).mpr hMemS
    rwa [S.cosetIdx_cosetRep, S.cosetIdx_cosetRep] at hIdxEq
  have hNodup : rootsList.Nodup :=
    Purelib.Data.List.Nodup.nodup_map_of_injective (fun _ _ h => hOrbInj _ _ h) (nodup_finRangeList S.index)
  have hZeros : ∀ r ∈ rootsList, qL.eval r = 0 := by
    intro r hr
    obtain ⟨i, _, rfl⟩ := mem_map_elim (fun i => (G.aut (S.cosetRep i)).toFun (emb.toFun θ)) hr
    have hEvalQ : qL.eval ((G.aut (S.cosetRep i)).toFun (emb.toFun θ)) =
        evalPolyAlg q ((G.aut (S.cosetRep i)).toFun (emb.toFun θ)) := by
      have hFold : ∀ (cs : List K) (acc : AlgElem L.toFinAlgebra) (x : AlgElem L.toFinAlgebra),
          (cs.map (AlgElem.scalar (A := L.toFinAlgebra))).foldl (fun a c => a * x + c) acc =
            cs.foldl (fun a c => a * x + AlgElem.scalar c) acc := by
        intro cs
        induction cs with
        | nil => intro _ _; rfl
        | cons c rest ih =>
            intro acc x
            rw [List.map_cons, List.foldl_cons, List.foldl_cons, ih]
      exact hFold q.coeffs 0 _
    rw [hEvalQ, ← evalPolyAlg_hom (G.aut (S.cosetRep i)), ← evalPolyAlg_hom emb.toAlgHom,
      hqRoot, emb.toAlgHom.map_zero, (G.aut (S.cosetRep i)).map_zero]
  have hLt := nodup_zeros_length_lt_degreeCount qL hqLNz rootsList hNodup hZeros
  have hLen : rootsList.length = S.index := by
    dsimp only [rootsList]
    rw [Purelib.Data.List.Map.length_map, length_finRangeList]
  have hDegEq : qL.degreeCount = q.degreeCount := by
    change ((q.coeffs.map (AlgElem.scalar (A := L.toFinAlgebra))).dropWhile (fun x => decide (x = 0))).length =
      (q.coeffs.dropWhile (fun x => decide (x = 0))).length
    rw [dropWhile_map_scalar L, Purelib.Data.List.Map.length_map]
  rwa [hLen, hDegEq] at hLt

/-- Any injective `K`-algebra homomorphism between two finite field extensions of equal degree
is an explicit `K`-algebra isomorphism (inverted via `NormalForm.compute`). -/
def algIso_of_injective_eq_dim {d1 d2 : Nat} (A1 : FinFieldExt K d1) (A2 : FinFieldExt K d2)
    (φ : AlgHom A1.toFinAlgebra A2.toFinAlgebra)
    (hInj : ∀ {x y}, φ.toFun x = φ.toFun y → x = y) (hDimEq : d1 = d2) :
    AlgIso A1.toFinAlgebra A2.toFinAlgebra := by
  let M : Rectangular K d2 d1 :=
    vectorOfFn fun i : Fin d2 => vectorOfFn fun j : Fin d1 => (φ.toFun (AlgElem.basisVec j)).val i
  let nf := NormalForm.compute M
  have hApply : ∀ v : Vec K d1, Rectangular.apply M v = (φ.toFun ⟨v⟩).val := by
    intro v
    apply vector_ext; intro i
    have hV : (⟨v⟩ : AlgElem A1.toFinAlgebra) = sumFin fun j : Fin d1 => AlgElem.smul (v j) (AlgElem.basisVec j) :=
      AlgElem.eq_sumFin_basisVec ⟨v⟩
    conv_rhs => rw [hV, φ.map_sumFin, sumFin_algElem_val]
    rw [Rectangular.apply_at]
    apply sumFin_congr; intro j
    rw [vectorOfFn_apply, vectorOfFn_apply, φ.map_smul, AlgElem.smul_val, vecSmul_apply, mul_comm]
  have hKer0 : nf.kernelDimension = 0 := by
    cases hk : nf.kernelDimension with
    | zero => rfl
    | succ k =>
        exfalso
        have hSubPos : 0 < d1 - nf.rank := by
          change d1 - nf.rank = k + 1 at hk; omega0
        let idx : Fin (d1 - nf.rank) := ⟨0, hSubPos⟩
        let v : Vec K d1 := nf.kernelVector (unitVector idx)
        have hvNz : v ≠ vectorOfFn (fun _ => 0) := by
          intro h0
          have hRead := nf.kernelCoordinates_kernelVector (unitVector (K := K) idx)
          change nf.kernelCoordinates v = unitVector idx at hRead
          rw [h0, nf.kernelCoordinates_zero] at hRead
          have hAt0 := congrArg (fun u : Vec K (d1 - nf.rank) => u idx) hRead
          rw [vectorOfFn_apply, unitVector_apply, ite_eq_left rfl] at hAt0
          exact one_ne_zero_of_fieldExt A1 hAt0.symm
        have hAv0 : Rectangular.apply M v = vectorOfFn (fun _ => 0) := nf.matrix_kernelVector _
        rw [hApply v] at hAv0
        have hEq0 : φ.toFun ⟨v⟩ = φ.toFun 0 := by
          rw [φ.map_zero]; exact AlgElem.ext_val hAv0
        exact hvNz (congrArg AlgElem.val (hInj hEq0))
  have hRankEq : nf.rank = d2 := by
    have h1 := nf.source_dimension
    change nf.kernelDimension + nf.rank = d1 at h1
    rw [hKer0, Nat.zero_add] at h1
    exact h1.trans hDimEq
  have hCok0 : d2 - nf.rank = 0 := by omega0
  let invFun : AlgElem A2.toFinAlgebra → AlgElem A1.toFinAlgebra :=
    fun y => ⟨nf.imagePreimage (nf.imageCoordinates y.val)⟩
  have hRight : ∀ y : AlgElem A2.toFinAlgebra, φ.toFun (invFun y) = y := by
    intro y
    apply AlgElem.ext_val
    dsimp only [invFun]
    rw [← hApply, nf.matrix_imagePreimage]
    apply nf.imageVector_coordinates
    apply vector_ext; intro i
    exact False.elim (Nat.not_lt_zero i.val (hCok0 ▸ i.isLt))
  have hLeft : ∀ x : AlgElem A1.toFinAlgebra, invFun (φ.toFun x) = x :=
    fun x => hInj (hRight (φ.toFun x))
  exact
    { toHom := φ
      invHom :=
        { toFun := invFun
          map_one := hInj (by rw [hRight, φ.map_one])
          map_add := fun a b => hInj (by rw [hRight, φ.map_add, hRight, hRight])
          map_mul := fun a b => hInj (by rw [hRight, φ.map_mul, hRight, hRight])
          map_smul := fun c a => hInj (by rw [hRight, φ.map_smul, hRight]) }
      left_inv := hLeft
      right_inv := hRight }

/-- The forward homomorphism of `algIso_of_injective_eq_dim` is the input homomorphism `φ`. -/
theorem algIso_of_injective_eq_dim_toHom {d1 d2 : Nat} (A1 : FinFieldExt K d1) (A2 : FinFieldExt K d2)
    (φ : AlgHom A1.toFinAlgebra A2.toFinAlgebra)
    (hInj : ∀ {x y}, φ.toFun x = φ.toFun y → x = y) (hDimEq : d1 = d2) :
    (algIso_of_injective_eq_dim A1 A2 φ hInj hDimEq).toHom = φ := by
  rfl

/-- **Galois Correspondence (Direction 2, Dimension Equality)**:
For any finite subfield `emb : M ↪ L` inside a Galois extension `(L, G)` over `CharZeroField K`,
`dM = G.fixedDim (G.stabilizer emb)`. -/
theorem AutoGroup.dim_eq_fixedDim_stabilizer (hK : CharZeroField K) {dM N : Nat}
    {M : FinFieldExt K dM} {L : FinFieldExt K N}
    (G : AutoGroup L) (hGal : G.IsGalois)
    (emb : AlgEmbedding M.toFinAlgebra L.toFinAlgebra) :
    dM = G.fixedDim (G.stabilizer emb) := by
  let S := G.stabilizer emb
  have hLe1 : dM ≤ G.fixedDim S := by
    let embS : AlgEmbedding M.toFinAlgebra (G.fixedField hK S).toFinAlgebra :=
      { toFun := fun m => G.fixedFieldLift hK S (emb.toFun m)
        map_one := by
          apply (G.fixedFieldIncl hK S).injective
          rw [G.fixedFieldIncl_lift hK S _ (fun g _ => by rw [emb.map_one]; exact (G.aut g).map_one),
            emb.map_one, (G.fixedFieldIncl hK S).map_one]
        map_add := fun x y => by
          apply (G.fixedFieldIncl hK S).injective
          have hF : ∀ z g, S.mem g = true → (G.aut g).toFun (emb.toFun z) = emb.toFun z :=
            fun z g hg => (G.mem_stabilizer_iff emb g).mp hg z
          rw [(G.fixedFieldIncl hK S).map_add, G.fixedFieldIncl_lift hK S _ (hF (x + y)),
            G.fixedFieldIncl_lift hK S _ (hF x), G.fixedFieldIncl_lift hK S _ (hF y), emb.map_add]
        map_mul := fun x y => by
          apply (G.fixedFieldIncl hK S).injective
          have hF : ∀ z g, S.mem g = true → (G.aut g).toFun (emb.toFun z) = emb.toFun z :=
            fun z g hg => (G.mem_stabilizer_iff emb g).mp hg z
          rw [(G.fixedFieldIncl hK S).map_mul, G.fixedFieldIncl_lift hK S _ (hF (x * y)),
            G.fixedFieldIncl_lift hK S _ (hF x), G.fixedFieldIncl_lift hK S _ (hF y), emb.map_mul]
        map_smul := fun c x => by
          apply (G.fixedFieldIncl hK S).injective
          have hF : ∀ z g, S.mem g = true → (G.aut g).toFun (emb.toFun z) = emb.toFun z :=
            fun z g hg => (G.mem_stabilizer_iff emb g).mp hg z
          rw [(G.fixedFieldIncl hK S).map_smul, G.fixedFieldIncl_lift hK S _ (hF (AlgElem.smul c x)),
            G.fixedFieldIncl_lift hK S _ (hF x), emb.map_smul]
        injective := fun {x y} hEq => by
          apply emb.injective
          have hF : ∀ z g, S.mem g = true → (G.aut g).toFun (emb.toFun z) = emb.toFun z :=
            fun z g hg => (G.mem_stabilizer_iff emb g).mp hg z
          have h1 := congrArg (G.fixedFieldIncl hK S).toFun hEq
          rwa [G.fixedFieldIncl_lift hK S _ (hF x), G.fixedFieldIncl_lift hK S _ (hF y)] at h1 }
    exact finFieldExt_dim_le M (G.fixedField hK S) embS
  have hIndexEq : S.index = G.fixedDim S := by
    have hOrd : G.order = N := AutoGroup.order_eq_of_isGalois hK G hGal
    have hLag := S.index_mul_card
    have hArt := G.artin_card_mul_fixedDim hK S
    rw [hOrd, Nat.mul_comm] at hLag
    exact Nat.eq_of_mul_eq_mul_left S.card_pos (hLag.trans hArt.symm)
  obtain ⟨θ, hSep⟩ := G.separatingElem hK emb
  obtain ⟨p, hpNz, hpDeg, hpRoot⟩ := annihilatingPoly M θ
  have hLt := degreeCount_ge_of_orbit_roots G emb θ hSep p hpNz hpRoot
  rw [hIndexEq] at hLt
  have hLe2 : G.fixedDim S ≤ dM := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hLt hpDeg)
  exact Nat.le_antisymm hLe1 hLe2

/-- **Galois Correspondence (Direction 2, Explicit Isomorphism)**:
Every embedded subfield `emb : M ↪ L` inside a Galois extension `(L, G)` is explicitly isomorphic
as a `K`-algebra to `G.fixedField hK (G.stabilizer emb)`. -/
def AutoGroup.fixedField_of_stabilizer_iso (hK : CharZeroField K) {dM N : Nat}
    {M : FinFieldExt K dM} {L : FinFieldExt K N}
    (G : AutoGroup L) (hGal : G.IsGalois)
    (emb : AlgEmbedding M.toFinAlgebra L.toFinAlgebra) :
    AlgIso M.toFinAlgebra (G.fixedField hK (G.stabilizer emb)).toFinAlgebra :=
  let S := G.stabilizer emb
  let embS : AlgEmbedding M.toFinAlgebra (G.fixedField hK S).toFinAlgebra :=
    { toFun := fun m => G.fixedFieldLift hK S (emb.toFun m)
      map_one := by
        apply (G.fixedFieldIncl hK S).injective
        rw [G.fixedFieldIncl_lift hK S _ (fun g _ => by rw [emb.map_one]; exact (G.aut g).map_one),
          emb.map_one, (G.fixedFieldIncl hK S).map_one]
      map_add := fun x y => by
        apply (G.fixedFieldIncl hK S).injective
        have hF : ∀ z g, S.mem g = true → (G.aut g).toFun (emb.toFun z) = emb.toFun z :=
          fun z g hg => (G.mem_stabilizer_iff emb g).mp hg z
        rw [(G.fixedFieldIncl hK S).map_add, G.fixedFieldIncl_lift hK S _ (hF (x + y)),
          G.fixedFieldIncl_lift hK S _ (hF x), G.fixedFieldIncl_lift hK S _ (hF y), emb.map_add]
      map_mul := fun x y => by
        apply (G.fixedFieldIncl hK S).injective
        have hF : ∀ z g, S.mem g = true → (G.aut g).toFun (emb.toFun z) = emb.toFun z :=
          fun z g hg => (G.mem_stabilizer_iff emb g).mp hg z
        rw [(G.fixedFieldIncl hK S).map_mul, G.fixedFieldIncl_lift hK S _ (hF (x * y)),
          G.fixedFieldIncl_lift hK S _ (hF x), G.fixedFieldIncl_lift hK S _ (hF y), emb.map_mul]
      map_smul := fun c x => by
        apply (G.fixedFieldIncl hK S).injective
        have hF : ∀ z g, S.mem g = true → (G.aut g).toFun (emb.toFun z) = emb.toFun z :=
          fun z g hg => (G.mem_stabilizer_iff emb g).mp hg z
        rw [(G.fixedFieldIncl hK S).map_smul, G.fixedFieldIncl_lift hK S _ (hF (AlgElem.smul c x)),
          G.fixedFieldIncl_lift hK S _ (hF x), emb.map_smul]
      injective := fun {x y} hEq => by
        apply emb.injective
        have hF : ∀ z g, S.mem g = true → (G.aut g).toFun (emb.toFun z) = emb.toFun z :=
          fun z g hg => (G.mem_stabilizer_iff emb g).mp hg z
        have h1 := congrArg (G.fixedFieldIncl hK S).toFun hEq
        rwa [G.fixedFieldIncl_lift hK S _ (hF x), G.fixedFieldIncl_lift hK S _ (hF y)] at h1 }
  algIso_of_injective_eq_dim M (G.fixedField hK S) embS.toAlgHom embS.injective
    (G.dim_eq_fixedDim_stabilizer hK hGal emb)

set_option genInjectivity false in
/-- Witness of a primitive element `θ ∈ M` with irreducible minimal polynomial `m` of degree `dM`
and explicit `K`-algebra isomorphism `K[X]/(m) ≃_K M`. -/
structure PrimitiveElement (hK : CharZeroField K) {dM : Nat} (M : FinFieldExt K dM) where
  /-- The primitive generator `θ ∈ M`. -/
  gen : AlgElem M.toFinAlgebra
  /-- Minimal polynomial `m ∈ K[X]` of `θ`. -/
  minPoly : DensePolynomial K
  /-- Nonzeroness of `minPoly`. -/
  minPoly_ne_zero : minPoly.isZero = false
  /-- Positive degree of `minPoly`. -/
  minPoly_deg_pos : 1 ≤ minPoly.natDegree
  /-- Irreducibility of `minPoly` over `K`. -/
  minPoly_irred : PolyIrreducible minPoly
  /-- Degree equality `minPoly.natDegree = dM`. -/
  minPoly_deg_eq : minPoly.natDegree = dM
  /-- Root equation `minPoly(θ) = 0` in `M`. -/
  eval_gen : evalPolyAlg minPoly gen = 0
  /-- Explicit `K`-algebra isomorphism `K[X]/(minPoly) ≃_K M`. -/
  iso : AlgIso (monogenicFieldExt hK minPoly minPoly_ne_zero minPoly_deg_pos minPoly_irred).toFinAlgebra
    M.toFinAlgebra

/-- **Constructive Primitive Element Theorem**:
Every subfield `emb : M ↪ L` of a finite Galois extension `(L, G)` over `CharZeroField K`
(in particular `L` itself when `emb = AlgEmbedding.id L.toFinAlgebra`) is generated over `K` by
a single explicitly constructed primitive element `θ ∈ M` with `K[X]/(m_θ) ≃_K M`. -/
def AutoGroup.primitive_element (hK : CharZeroField K) {dM N : Nat}
    {M : FinFieldExt K dM} {L : FinFieldExt K N}
    (G : AutoGroup L) (hGal : G.IsGalois)
    (emb : AlgEmbedding M.toFinAlgebra L.toFinAlgebra) :
    PrimitiveElement hK M := by
  let S := G.stabilizer emb
  obtain ⟨θ, hSep⟩ := G.separatingElem hK emb
  have hDimEq : dM = G.fixedDim S := G.dim_eq_fixedDim_stabilizer hK hGal emb
  have hIndexEq : S.index = dM := by
    have hOrd : G.order = N := AutoGroup.order_eq_of_isGalois hK G hGal
    have hLag := S.index_mul_card
    have hArt := G.artin_card_mul_fixedDim hK S
    rw [hOrd, Nat.mul_comm] at hLag
    have hEq := Nat.eq_of_mul_eq_mul_left S.card_pos (hLag.trans hArt.symm)
    exact hEq.trans hDimEq.symm
  have hNoSmaller : ∀ q : DensePolynomial K, q.isZero = false → evalPolyAlg q θ = 0 → dM ≤ q.natDegree := by
    intro q hqNz hqRoot
    have hLt := degreeCount_ge_of_orbit_roots G emb θ hSep q hqNz hqRoot
    rw [hIndexEq, ← DensePolynomial.natDegree_add_one_eq_degreeCount hqNz] at hLt
    exact Nat.le_of_lt_succ hLt
  obtain ⟨m, hmNz, hmDegLe, hmRoot⟩ := annihilatingPoly M θ
  have hmDegGe : dM ≤ m.natDegree := hNoSmaller m hmNz hmRoot
  have hmDegEq : m.natDegree = dM := by
    have h1 := DensePolynomial.natDegree_add_one_eq_degreeCount hmNz
    omega0
  have hdMPos : 1 ≤ dM := by
    rw [← hIndexEq]; exact S.index_pos
  have hmDegGe1 : 1 ≤ m.natDegree := hmDegEq ▸ hdMPos
  have hmIrred : PolyIrreducible m := by
    intro a b haNz hbNz hEq
    have hEqMul : ∀ x : K, m.eval x = (a * b).eval x := fun x =>
      (hEq x).trans (DensePolynomial.eval_mul a b x).symm
    have hNorm := charZero_normalize_eq_of_eval_eq hK hEqMul
    have hProdRoot : evalPolyAlg a θ * evalPolyAlg b θ = 0 := by
      rw [← evalPolyAlg_mul, ← evalPolyAlg_normalize (a * b), ← hNorm, evalPolyAlg_normalize, hmRoot]
    have hDegSum : a.natDegree + b.natDegree = dM := by
      have hD1 : m.natDegree = (a * b).natDegree := by
        rw [← DensePolynomial.natDegree_normalize m, hNorm, DensePolynomial.natDegree_normalize]
      rw [← hmDegEq, hD1, charZero_natDegree_mul haNz hbNz]
    by_cases ha0 : evalPolyAlg a θ = 0
    · right
      have haGe := hNoSmaller a haNz ha0
      omega0
    · left
      have hb0 : evalPolyAlg b θ = 0 := by
        calc evalPolyAlg b θ = (evalPolyAlg a θ)⁻¹ * (evalPolyAlg a θ * evalPolyAlg b θ) := by
              rw [← mul_assoc, mul_comm _ (evalPolyAlg a θ), ExplicitField.mul_inv_cancel _ ha0, one_mul]
        _ = 0 := by rw [hProdRoot, mul_zero]
      have hbGe := hNoSmaller b hbNz hb0
      omega0
  let E := monogenicFieldExt hK m hmNz hmDegGe1 hmIrred
  let φ : AlgHom E.toFinAlgebra M.toFinAlgebra := monogenicHom hK m hmNz hmDegGe1 hmIrred θ hmRoot
  have hInj : ∀ {x y : AlgElem E.toFinAlgebra}, φ.toFun x = φ.toFun y → x = y := by
    intro x y hEq
    by_cases hxy : x = y
    · exact hxy
    · exfalso
      have hSubNz : x - y ≠ 0 := fun h0 => hxy (by calc x = (x - y) + y := by ring1
        _ = y := by rw [h0, zero_add])
      have h1 : φ.toFun (x - y) = 0 := by rw [φ.map_sub, hEq]; ring1
      have hOne0 : (1 : AlgElem M.toFinAlgebra) = 0 := by
        calc (1 : AlgElem M.toFinAlgebra) = φ.toFun ((x - y) * (x - y)⁻¹) := by
              rw [ExplicitField.mul_inv_cancel _ hSubNz, φ.map_one]
        _ = φ.toFun (x - y) * φ.toFun (x - y)⁻¹ := φ.map_mul _ _
        _ = 0 := by rw [h1, zero_mul]
      exact M.one_ne_zero (congrArg AlgElem.val hOne0)
  exact
    { gen := θ
      minPoly := m
      minPoly_ne_zero := hmNz
      minPoly_deg_pos := hmDegGe1
      minPoly_irred := hmIrred
      minPoly_deg_eq := hmDegEq
      eval_gen := hmRoot
      iso := algIso_of_injective_eq_dim E M φ hInj hmDegEq }

/-! ### Normal subgroups ↔ Galois subextensions and quotient `AutoGroup` -/

/-- When `H ◁ G`, every automorphism `g ∈ G` restricts to an automorphism of `Fix_L(H)`,
inducing a faithful `AutoGroup (G.fixedField hK H)` whose underlying `FinGroup` is
`H.quotientGroup hNorm` (of order `[G : H]`). -/
def AutoGroup.quotientAutoGroup (hK : CharZeroField K) {N : Nat} {L : FinFieldExt K N}
    (G : AutoGroup L) (H : Subgroup G.toFinGroup) (hNorm : H.Normal (Subgroup.top G.toFinGroup)) :
    AutoGroup (G.fixedField hK H) :=
  have hPres : ∀ (g : Fin G.order) (x : AlgElem (G.fixedField hK H).toFinAlgebra) (h : Fin G.order),
      H.mem h = true →
      (G.aut h).toFun ((G.aut g).toFun ((G.fixedFieldIncl hK H).toFun x)) =
        (G.aut g).toFun ((G.fixedFieldIncl hK H).toFun x) := by
    intro g x h hh
    have hConj := hNorm.2 (G.inv g) h rfl hh
    have hFix := G.fixedFieldIncl_fixed hK H x (G.mul (G.inv g) (G.mul h (G.inv (G.inv g)))) hConj
    rw [G.inv_inv] at hFix
    have hStep := congrArg (G.aut g).toFun hFix
    rw [← G.aut_mul, ← G.mul_assoc g (G.inv g), G.mul_inv, G.id_mul, G.aut_mul] at hStep
    exact hStep
  let restr (g : Fin G.order) :
      AlgHom (G.fixedField hK H).toFinAlgebra (G.fixedField hK H).toFinAlgebra :=
    { toFun := fun x => G.fixedFieldLift hK H ((G.aut g).toFun ((G.fixedFieldIncl hK H).toFun x))
      map_one := by
        apply (G.fixedFieldIncl hK H).injective
        rw [G.fixedFieldIncl_lift hK H _ (hPres g 1), (G.fixedFieldIncl hK H).map_one, (G.aut g).map_one]
      map_add := fun x y => by
        apply (G.fixedFieldIncl hK H).injective
        rw [G.fixedFieldIncl_lift hK H _ (hPres g (x + y)), (G.fixedFieldIncl hK H).map_add,
          (G.fixedFieldIncl hK H).map_add, (G.aut g).map_add,
          G.fixedFieldIncl_lift hK H _ (hPres g x), G.fixedFieldIncl_lift hK H _ (hPres g y)]
      map_mul := fun x y => by
        apply (G.fixedFieldIncl hK H).injective
        rw [G.fixedFieldIncl_lift hK H _ (hPres g (x * y)), (G.fixedFieldIncl hK H).map_mul,
          (G.fixedFieldIncl hK H).map_mul, (G.aut g).map_mul,
          G.fixedFieldIncl_lift hK H _ (hPres g x), G.fixedFieldIncl_lift hK H _ (hPres g y)]
      map_smul := fun c x => by
        apply (G.fixedFieldIncl hK H).injective
        rw [G.fixedFieldIncl_lift hK H _ (hPres g (AlgElem.smul c x)), (G.fixedFieldIncl hK H).map_smul,
          (G.fixedFieldIncl hK H).map_smul, (G.aut g).map_smul,
          G.fixedFieldIncl_lift hK H _ (hPres g x)] }
  have hRestrCoset : ∀ {g1 g2 : Fin G.order}, H.mem (G.mul (G.inv g1) g2) = true →
      ∀ x, (restr g1).toFun x = (restr g2).toFun x := by
    intro g1 g2 hSame x
    apply (G.fixedFieldIncl hK H).injective
    rw [G.fixedFieldIncl_lift hK H _ (hPres g1 x), G.fixedFieldIncl_lift hK H _ (hPres g2 x)]
    have hFix := G.fixedFieldIncl_fixed hK H x (G.mul (G.inv g1) g2) hSame
    have hStep := congrArg (G.aut g1).toFun hFix
    rw [← G.aut_mul, ← G.mul_assoc, G.mul_inv, G.id_mul] at hStep
    exact hStep.symm
  { toFinGroup := H.quotientGroup hNorm
    aut := fun q => restr (H.cosetRep q)
    laws :=
      { aut_id := fun x => by
          change (restr (H.cosetRep (H.cosetIdx G.id))).toFun x = x
          have hSame : H.mem (G.mul (G.inv (H.cosetRep (H.cosetIdx G.id))) G.id) = true := by
            have h1 := H.mem_inv (H.canonRep_mem_coset G.id)
            rw [← H.cosetRep_cosetIdx G.id, G.inv_mul_rev, G.inv_inv] at h1
            exact h1
          rw [hRestrCoset hSame x]
          apply (G.fixedFieldIncl hK H).injective
          rw [G.fixedFieldIncl_lift hK H _ (hPres G.id x), G.aut_id]
        aut_mul := fun q1 q2 x => by
          change (restr (H.cosetRep (H.cosetIdx (G.mul (H.cosetRep q1) (H.cosetRep q2))))).toFun x =
            (restr (H.cosetRep q1)).toFun ((restr (H.cosetRep q2)).toFun x)
          have hSame : H.mem (G.mul (G.inv (H.cosetRep (H.cosetIdx (G.mul (H.cosetRep q1) (H.cosetRep q2)))))
              (G.mul (H.cosetRep q1) (H.cosetRep q2))) = true := by
            have h1 := H.mem_inv (H.canonRep_mem_coset (G.mul (H.cosetRep q1) (H.cosetRep q2)))
            rw [← H.cosetRep_cosetIdx, G.inv_mul_rev, G.inv_inv] at h1
            exact h1
          rw [hRestrCoset hSame x]
          apply (G.fixedFieldIncl hK H).injective
          rw [G.fixedFieldIncl_lift hK H _ (hPres (G.mul (H.cosetRep q1) (H.cosetRep q2)) x),
            G.fixedFieldIncl_lift hK H _ (hPres (H.cosetRep q1) _),
            G.fixedFieldIncl_lift hK H _ (hPres (H.cosetRep q2) x), G.aut_mul]
        faithful := fun q1 q2 hEq => by
          have hFixAll : ∀ x : AlgElem (G.fixedField hK H).toFinAlgebra,
              (G.aut (G.mul (G.inv (H.cosetRep q1)) (H.cosetRep q2))).toFun ((G.fixedFieldIncl hK H).toFun x) =
                (G.fixedFieldIncl hK H).toFun x := fun x => by
            have h1 := congrArg (G.fixedFieldIncl hK H).toFun (hEq x)
            rw [G.fixedFieldIncl_lift hK H _ (hPres (H.cosetRep q1) x),
              G.fixedFieldIncl_lift hK H _ (hPres (H.cosetRep q2) x)] at h1
            have h2 := congrArg (G.aut (G.inv (H.cosetRep q1))).toFun h1
            rw [← G.aut_mul, G.inv_mul, G.aut_id, ← G.aut_mul] at h2
            exact h2.symm
          have hInStab : (G.stabilizer (G.fixedFieldIncl hK H)).mem
              (G.mul (G.inv (H.cosetRep q1)) (H.cosetRep q2)) = true :=
            (G.mem_stabilizer_iff (G.fixedFieldIncl hK H) _).mpr hFixAll
          rw [G.fixedField_stabilizer_eq hK H] at hInStab
          have hIdx := (H.cosetIdx_eq_iff (H.cosetRep q1) (H.cosetRep q2)).mpr hInStab
          rwa [H.cosetIdx_cosetRep q1, H.cosetIdx_cosetRep q2] at hIdx } }

/-- The underlying finite group of `quotientAutoGroup` is `H.quotientGroup hNorm`. -/
theorem AutoGroup.quotientAutoGroup_toFinGroup (hK : CharZeroField K) {N : Nat} {L : FinFieldExt K N}
    (G : AutoGroup L) (H : Subgroup G.toFinGroup) (hNorm : H.Normal (Subgroup.top G.toFinGroup)) :
    (G.quotientAutoGroup hK H hNorm).toFinGroup = H.quotientGroup hNorm := by
  rfl

/-- **Normal Subgroup → Galois Subextension**: if `(L, G)` is Galois and `H ◁ G`, then
`Fix_L(H) / K` is Galois with `AutoGroup` `G.quotientAutoGroup hK H hNorm` (`≅ G / H`). -/
theorem AutoGroup.quotientAutoGroup_isGalois (hK : CharZeroField K) {N : Nat} {L : FinFieldExt K N}
    (G : AutoGroup L) (hGal : G.IsGalois)
    (H : Subgroup G.toFinGroup) (hNorm : H.Normal (Subgroup.top G.toFinGroup)) :
    (G.quotientAutoGroup hK H hNorm).IsGalois := by
  apply (AutoGroup.isGalois_iff_order_eq hK (G.quotientAutoGroup hK H hNorm)).mpr
  change H.index = G.fixedDim H
  have hOrd : G.order = N := AutoGroup.order_eq_of_isGalois hK G hGal
  have hLag := H.index_mul_card
  have hArt := G.artin_card_mul_fixedDim hK H
  rw [hOrd, Nat.mul_comm] at hLag
  exact Nat.eq_of_mul_eq_mul_left H.card_pos (hLag.trans hArt.symm)

/-- **Galois / Invariant Subextension → Normal Subgroup**: if every `g ∈ G` preserves the image
of `Fix_L(H)` inside `L`, then `H ◁ G`. -/
theorem AutoGroup.normal_of_fixedField_invariant (hK : CharZeroField K) {N : Nat} {L : FinFieldExt K N}
    (G : AutoGroup L) (H : Subgroup G.toFinGroup)
    (hInv : ∀ (g : Fin G.order) (x : AlgElem (G.fixedField hK H).toFinAlgebra),
      ∃ y : AlgElem (G.fixedField hK H).toFinAlgebra,
        (G.aut g).toFun ((G.fixedFieldIncl hK H).toFun x) = (G.fixedFieldIncl hK H).toFun y) :
    H.Normal (Subgroup.top G.toFinGroup) := by
  refine ⟨fun _ _ => rfl, fun g h _ hh => ?_⟩
  rw [← G.fixedField_stabilizer_eq hK H]
  apply (G.mem_stabilizer_iff (G.fixedFieldIncl hK H) _).mpr
  intro x
  obtain ⟨y, hy⟩ := hInv (G.inv g) x
  rw [G.aut_mul, G.aut_mul, hy, G.fixedFieldIncl_fixed hK H y h hh, ← hy,
    ← G.aut_mul, G.mul_inv, G.aut_id]

end GaloisCorrespondence

end Purelib.Algebra.Galois

end
