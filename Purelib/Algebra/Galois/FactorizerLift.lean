module

public import Mathlib.Algebra.Ring.Defs
public import Purelib.Algebra.Field.ExplicitField
public import Purelib.Algebra.Galois.CyclotomicRadical
public import Purelib.Algebra.Galois.ExplicitAlgebra
public import Purelib.Algebra.Galois.Factorizer
public import Purelib.Algebra.Galois.PolyNorm
public import Purelib.Algebra.Galois.SolvableSeries
public import Purelib.Algebra.Galois.TragerNorm
public import Purelib.Polynomial.Dense.Basic
import Purelib.Algebra.FiniteSum.Fin
public import Purelib.Algebra.Galois.Correspondence -- shake: keep
import Purelib.Algebra.Galois.NormalBasis
import Purelib.Algebra.Galois.RealRadical
import Purelib.Algebra.NatCast
import Purelib.Data.List.Map
import Purelib.Data.Vector.Basic
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Polynomial.Dense.Derivative
import Purelib.Polynomial.Dense.Division.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.GCD
import Purelib.Polynomial.Dense.RootBound
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Executable polynomial factorization lift across finite field extensions

Implements Trager's constructive factorization lift:
1. `tragerSplit` and `PolyFactorizer.liftMonogenic` lifting a `PolyFactorizer K`
   across any monogenic field extension `monogenicFieldExt hK m`.
2. `PolyFactorizer.liftFieldIso` transporting a factorizer across an explicit
   two-sided `RingMap` isomorphism between characteristic-zero fields.
3. Generalized `towerMonogenicHom` extending `AlgHom F A` across `towerFieldExt F (monogenicFieldExt m)`.
4. `PolyFactorizer.liftFinFieldExt` lifting a `PolyFactorizer K` to any finite
   field extension `E : FinFieldExt K d` over `CharZeroField K`.
-/

public section

namespace Purelib.Algebra.Galois

open Purelib.Algebra.Field (ExplicitField)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_succ sumFin_congr sumFin_add sumFin_ite_eq)
open Purelib.Data.List.Map (length_map)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply vector_ext)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Derivative
  (derivative derivative_normalize eval_derivative_mul derivative_natDegree_lt)
open Purelib.Polynomial.Dense.GCD
  (gcd leftCoefficient rightCoefficient gcd_eval_identity leftFactor rightFactor
   leftFactor_eval_identity rightFactor_eval_identity gcd_isZero_false)

/-! ## Private algebraic and polynomial helpers -/

private theorem field_inv_mul_cancel {K : Type*} [ExplicitField K] {a : K} (ha : a ≠ 0) :
    a⁻¹ * a = 1 :=
  (mul_comm a⁻¹ a).trans (ExplicitField.mul_inv_cancel a ha)

private theorem field_mul_eq_zero {K : Type*} [ExplicitField K] [DecidableEq K]
    {a b : K} (h : a * b = 0) : a = 0 ∨ b = 0 :=
  if ha : a = 0 then Or.inl ha
  else Or.inr (by
    calc b = (a⁻¹ * a) * b := by rw [field_inv_mul_cancel ha, one_mul]
      _ = a⁻¹ * (a * b) := by ring1
      _ = a⁻¹ * 0 := by rw [h]
      _ = 0 := mul_zero _)

private theorem mem_map_elim {α β : Type*} {f : α → β} {y : β} :
    {l : List α} → y ∈ l.map f → ∃ x : α, x ∈ l ∧ f x = y
  | [], h => False.elim (List.not_mem_nil h)
  | a :: rest, h => by
      rw [List.map_cons] at h
      cases h with
      | head => exact ⟨a, List.mem_cons_self, rfl⟩
      | tail _ h' =>
          obtain ⟨x, hxMem, hxEq⟩ := mem_map_elim h'
          exact ⟨x, List.mem_cons_of_mem a hxMem, hxEq⟩

private theorem decide_eq_true_direct {P : Prop} [Decidable P] (hP : P) : decide P = true := by
  cases h : decide P with
  | true => rfl
  | false => exact False.elim (of_decide_eq_false h hP)

private theorem decide_eq_false_direct {P : Prop} [Decidable P] (hP : ¬ P) : decide P = false := by
  cases h : decide P with
  | false => rfl
  | true => exact False.elim (hP (of_decide_eq_true h))

private theorem dropWhile_map_zero {F1 F2 : Type*} [ExplicitField F1] [DecidableEq F1]
    [ExplicitField F2] [DecidableEq F2]
    (f : F1 → F2) (hf0 : f 0 = 0) (hfInj : ∀ a : F1, f a = 0 → a = 0) :
    (cs : List F1) →
      (cs.map f).dropWhile (fun x => decide (x = 0)) =
        (cs.dropWhile (fun x => decide (x = 0))).map f
  | [] => rfl
  | a :: rest => by
      rw [List.map_cons]
      change (match decide (f a = 0) with
          | true => (rest.map f).dropWhile (fun x => decide (x = 0))
          | false => f a :: rest.map f) =
        (match decide (a = 0) with
          | true => rest.dropWhile (fun x => decide (x = 0))
          | false => a :: rest).map f
      by_cases ha : a = 0
      · subst ha
        rw [decide_eq_true_direct hf0, decide_eq_true_direct (rfl : (0 : F1) = 0)]
        exact dropWhile_map_zero f hf0 hfInj rest
      · have hfa : f a ≠ 0 := fun h0 => ha (hfInj a h0)
        rw [decide_eq_false_direct hfa, decide_eq_false_direct ha]; rfl

private theorem poly_const_one_props {K : Type*} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) :
    (DensePolynomial.constant (1 : K)).isZero = false ∧
    (DensePolynomial.constant (1 : K)).natDegree = 0 := by
  have h1 : (1 : K) ≠ 0 := one_ne_zero_of_charZero hK
  have hNorm : (DensePolynomial.constant (1 : K)).normalize = ⟨[1]⟩ := by
    unfold DensePolynomial.normalize DensePolynomial.constant
    dsimp only
    change (⟨match decide ((1 : K) = 0) with | true => [].dropWhile _ | false => [1]⟩ : DensePolynomial K) = ⟨[1]⟩
    rw [decide_eq_false_direct h1]
  exact ⟨by unfold DensePolynomial.isZero; rw [hNorm]; rfl,
    by unfold DensePolynomial.natDegree DensePolynomial.degreeCount; rw [hNorm]; rfl⟩

private theorem poly_isZero_scale_false {K : Type*} [ExplicitField K] [DecidableEq K]
    {c : K} {p : DensePolynomial K} (hc : c ≠ 0) (hp : p.isZero = false) :
    (DensePolynomial.scale c p).isZero = false := by
  have hLen : (DensePolynomial.scale c p).degreeCount = p.degreeCount := by
    unfold DensePolynomial.degreeCount
    rw [DensePolynomial.normalize_scale, DensePolynomial.scale_coeffs_of_ne_zero hc, length_map]
  cases hZ : (DensePolynomial.scale c p).isZero with
  | false => rfl
  | true =>
      exfalso
      have h0 := DensePolynomial.degreeCount_eq_zero_of_isZero hZ
      have hPos := DensePolynomial.degreeCount_pos_of_isZero_false hp
      omega0

private theorem poly_natDegree_scale {K : Type*} [ExplicitField K] [DecidableEq K]
    {c : K} {p : DensePolynomial K} (hc : c ≠ 0) :
    (DensePolynomial.scale c p).natDegree = p.natDegree := by
  unfold DensePolynomial.natDegree DensePolynomial.degreeCount
  rw [DensePolynomial.normalize_scale, DensePolynomial.scale_coeffs_of_ne_zero hc, length_map]

private theorem poly_isZero_of_eval_eq {K : Type*} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) {p q : DensePolynomial K} (hEv : ∀ x : K, p.eval x = q.eval x) :
    p.isZero = q.isZero := by
  unfold DensePolynomial.isZero
  rw [charZero_normalize_eq_of_eval_eq hK hEv]

private theorem poly_natDegree_of_eval_eq {K : Type*} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) {p q : DensePolynomial K} (hEv : ∀ x : K, p.eval x = q.eval x) :
    p.natDegree = q.natDegree := by
  unfold DensePolynomial.natDegree DensePolynomial.degreeCount
  rw [charZero_normalize_eq_of_eval_eq hK hEv]

private theorem poly_eval_eq_const_of_natDegree_zero {K : Type*} [ExplicitField K] [DecidableEq K]
    {p : DensePolynomial K} (hpNz : p.isZero = false) (hpDeg : p.natDegree = 0) :
    p.leadingCoeff ≠ 0 ∧ ∀ x : K, p.eval x = p.leadingCoeff := by
  have hLc := DensePolynomial.leadingCoeff_ne_zero hpNz
  have hCnt : p.degreeCount = 1 := by
    have h := DensePolynomial.natDegree_add_one_eq_degreeCount hpNz; omega0
  have hLen : p.normalize.coeffs.length = 1 := hCnt
  refine ⟨hLc, fun x => ?_⟩
  rw [← DensePolynomial.eval_normalize]
  cases hN : p.normalize.coeffs with
  | nil => rw [hN] at hLen; exact Nat.noConfusion hLen
  | cons a rest =>
      cases rest with
      | nil =>
          have hLcEq : p.leadingCoeff = a := by
            unfold DensePolynomial.leadingCoeff; rw [hN]; rfl
          rw [hLcEq]
          have hNormEq : p.normalize = ⟨[a]⟩ := by
            cases hP : p.normalize with
            | mk cs => rw [hP] at hN; change cs = [a] at hN; rw [hN]
          rw [hNormEq]
          change (0 * x + a) = a; ring1
      | cons _ _ =>
          rw [hN] at hLen; exact Nat.noConfusion (Nat.succ.inj hLen)

private theorem poly_isZero_mul_left_right {K : Type*} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) {p q : DensePolynomial K}
    (hp : p.isZero = false) (hq : q.isZero = false) :
    (p * q).isZero = false := by
  cases hZ : (p * q).isZero with
  | false => rfl
  | true =>
      exfalso
      have hMul0 : ∀ x : K, p.eval x = 0 ∨ q.eval x = 0 := fun x =>
        field_mul_eq_zero (by rw [← DensePolynomial.eval_mul]; exact DensePolynomial.eval_eq_zero_of_isZero hZ x)
      let rec collect : (m : Nat) →
          { lr : List K × List K //
              lr.1.Nodup ∧ lr.2.Nodup ∧
              (∀ x ∈ lr.1, ∃ k : Nat, k < m ∧ x = (k : K)) ∧
              (∀ x ∈ lr.2, ∃ k : Nat, k < m ∧ x = (k : K)) ∧
              (∀ x ∈ lr.1, p.eval x = 0) ∧ (∀ x ∈ lr.2, q.eval x = 0) ∧
              lr.1.length + lr.2.length = m }
        | 0 =>
            ⟨([], []), List.nodup_nil, List.nodup_nil,
              fun _ h => False.elim (List.not_mem_nil h),
              fun _ h => False.elim (List.not_mem_nil h),
              fun _ h => False.elim (List.not_mem_nil h),
              fun _ h => False.elim (List.not_mem_nil h), rfl⟩
        | m + 1 =>
            let res := collect m
            let l1 := res.val.1
            let l2 := res.val.2
            have hN1 : l1.Nodup := res.property.1
            have hN2 : l2.Nodup := res.property.2.1
            have hB1 : ∀ x ∈ l1, ∃ k : Nat, k < m ∧ x = (k : K) := res.property.2.2.1
            have hB2 : ∀ x ∈ l2, ∃ k : Nat, k < m ∧ x = (k : K) := res.property.2.2.2.1
            have hP1 : ∀ x ∈ l1, p.eval x = 0 := res.property.2.2.2.2.1
            have hP2 : ∀ x ∈ l2, q.eval x = 0 := res.property.2.2.2.2.2.1
            have hSum : l1.length + l2.length = m := res.property.2.2.2.2.2.2
            have hNotMem : ∀ (l : List K), (∀ x ∈ l, ∃ k : Nat, k < m ∧ x = (k : K)) → (m : K) ∉ l := by
              intro l hB hMem
              obtain ⟨k, hkLt, hEq⟩ := hB (m : K) hMem
              have hPos : 0 < m - k := Nat.sub_pos_of_lt hkLt
              have hAdd : k + (m - k) = m := Nat.add_sub_of_le (Nat.le_of_lt hkLt)
              have hCast : (k : K) + ((m - k : Nat) : K) = (m : K) := by
                rw [← Purelib.Algebra.NatCast.add, hAdd]
              have h0 : ((m - k : Nat) : K) = 0 := by
                calc ((m - k : Nat) : K) = ((k : K) + ((m - k : Nat) : K)) - (k : K) := by ring1
                  _ = (m : K) - (k : K) := by rw [hCast]
                  _ = 0 := by rw [← hEq]; ring1
              exact hK (m - k) hPos h0
            if hp0 : p.eval (m : K) = 0 then
              ⟨((m : K) :: l1, l2), ⟨List.Pairwise.cons (fun y hy hEq => hNotMem l1 hB1 (hEq ▸ hy)) hN1, hN2,
                fun x hx => by
                  cases hx with
                  | head => exact ⟨m, Nat.le_refl (m + 1), rfl⟩
                  | tail _ hm => obtain ⟨k, hk, he⟩ := hB1 x hm; exact ⟨k, Nat.le_succ_of_le hk, he⟩,
                fun x hx => by obtain ⟨k, hk, he⟩ := hB2 x hx; exact ⟨k, Nat.le_succ_of_le hk, he⟩,
                fun x hx => by
                  cases hx with
                  | head => exact hp0
                  | tail _ hm => exact hP1 x hm,
                hP2, by change (l1.length + 1) + l2.length = m + 1; rw [Nat.add_right_comm, hSum]⟩⟩
            else
              have hq0 : q.eval (m : K) = 0 := (hMul0 (m : K)).resolve_left hp0
              ⟨(l1, (m : K) :: l2), ⟨hN1, List.Pairwise.cons (fun y hy hEq => hNotMem l2 hB2 (hEq ▸ hy)) hN2,
                fun x hx => by obtain ⟨k, hk, he⟩ := hB1 x hx; exact ⟨k, Nat.le_succ_of_le hk, he⟩,
                fun x hx => by
                  cases hx with
                  | head => exact ⟨m, Nat.le_refl (m + 1), rfl⟩
                  | tail _ hm => obtain ⟨k, hk, he⟩ := hB2 x hm; exact ⟨k, Nat.le_succ_of_le hk, he⟩,
                hP1,
                fun x hx => by
                  cases hx with
                  | head => exact hq0
                  | tail _ hm => exact hP2 x hm,
                by change l1.length + (l2.length + 1) = m + 1; rw [← Nat.add_assoc, hSum]⟩⟩
      let res := collect (p.degreeCount + q.degreeCount)
      have hLt1 := Purelib.Polynomial.Dense.RootBound.Extensionality.nodup_zeros_length_lt_degreeCount
        p hp res.val.1 res.property.1 res.property.2.2.2.2.1
      have hLt2 := Purelib.Polynomial.Dense.RootBound.Extensionality.nodup_zeros_length_lt_degreeCount
        q hq res.val.2 res.property.2.1 res.property.2.2.2.2.2.1
      have hSum := res.property.2.2.2.2.2.2
      omega0

private theorem factorListProd_props {K : Type*} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) :
    (fs : List (DensePolynomial K)) →
    (∀ g ∈ fs, g.isZero = false) →
    (factorListProd fs).isZero = false ∧
    (factorListProd fs).natDegree = (fs.map DensePolynomial.natDegree).sum
  | [], _ => poly_const_one_props hK
  | g :: gs, hNz => by
      have hgNz : g.isZero = false := hNz g List.mem_cons_self
      have hRec := factorListProd_props hK gs (fun p hp => hNz p (List.mem_cons_of_mem g hp))
      change (g * factorListProd gs).isZero = false ∧
        (g * factorListProd gs).natDegree = g.natDegree + (gs.map DensePolynomial.natDegree).sum
      refine ⟨poly_isZero_mul_left_right hK hgNz hRec.1, ?_⟩
      rw [charZero_natDegree_mul hgNz hRec.1, hRec.2]

private theorem derivative_isZero_false_of_monic_pos {K : Type*} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) {p : DensePolynomial K}
    (hpNz : p.isZero = false) (hpDeg : 1 ≤ p.natDegree) (hpMon : p.leadingCoeff = 1) :
    (derivative p).isZero = false := by
  cases hZ : (derivative p).isZero with
  | false => rfl
  | true =>
      exfalso
      let k := p.natDegree
      let q : DensePolynomial K :=
        polyOfAscCoeffs fun i : Fin k =>
          if hlt : i.val + 1 < k then
            ((i.val + 1 : Nat) : K) * monicLowerCoeffs p k ⟨i.val + 1, hlt⟩
          else (k : K)
      have hEvQ : ∀ t : K, q.eval t = 0 := fun t => by
        have h0 := DensePolynomial.eval_eq_zero_of_isZero hZ t
        rw [eval_derivative_monic hK hpNz hpMon t] at h0
        dsimp only [q]; rw [eval_polyOfAscCoeffs]
        have hGen : ∀ (s : Nat) (hs : s + 1 = k),
            sumFin (fun i : Fin k =>
              (if hlt : i.val + 1 < k then
                ((i.val + 1 : Nat) : K) * monicLowerCoeffs p k ⟨i.val + 1, hlt⟩
              else (k : K)) * t ^ i.val) =
            (k : K) * t ^ (k - 1) +
              sumFin (fun i : Fin k => (i.val : K) * monicLowerCoeffs p k i * t ^ (i.val - 1)) := by
          intro s hs
          have hCast : ∀ (a b : Nat) (hab : a = b) (f1 : Fin a → K) (f2 : Fin b → K),
              (∀ i : Fin a, f1 i = f2 ⟨i.val, hab ▸ i.isLt⟩) → sumFin f1 = sumFin f2 := by
            intro a b hab; subst hab; intro _ _ hf; exact sumFin_congr hf
          have hSplitL : sumFin (fun i : Fin (s + 1) =>
                (if hlt : i.val + 1 < k then
                  ((i.val + 1 : Nat) : K) * monicLowerCoeffs p k ⟨i.val + 1, hlt⟩
                else (k : K)) * t ^ i.val) =
              sumFin (fun i : Fin s =>
                ((i.val + 1 : Nat) : K) * monicLowerCoeffs p k ⟨i.val + 1, by omega0⟩ * t ^ i.val) +
              (k : K) * t ^ s := by
            -- split last term of `Fin (s + 1)`
            have hLast : ∀ {m : Nat} (f : Fin (m + 1) → K),
                sumFin f = sumFin (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
                  f ⟨m, Nat.lt_succ_self m⟩ := by
              intro m
              induction m with
              | zero => intro f; rw [sumFin_succ]; change f 0 + 0 = 0 + f 0; ring1
              | succ m ihm =>
                  intro f
                  calc sumFin f = f 0 + sumFin (fun i : Fin (m + 1) => f i.succ) := sumFin_succ f
                    _ = f 0 + (sumFin (fun i : Fin m => f i.succ.castSucc) + f ⟨m + 1, Nat.lt_succ_self (m + 1)⟩) := by
                        rw [ihm (fun i => f i.succ)]; rfl
                    _ = (f 0 + sumFin (fun i : Fin m => f i.succ.castSucc)) + f ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ :=
                        (add_assoc _ _ _).symm
                    _ = sumFin (fun i : Fin (m + 1) => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
                        f ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ := by
                        congr 1; rw [sumFin_succ]; rfl
            rw [hLast]
            have hNotLt : ¬ (s + 1 < k) := by omega0
            rw [dite_eq_right hNotLt]
            congr 1; apply sumFin_congr; intro i
            have hLt : i.val + 1 < k := by omega0
            rw [dite_eq_left hLt]
          have hSplitR : sumFin (fun i : Fin (s + 1) =>
                (i.val : K) * monicLowerCoeffs p k ⟨i.val, by omega0⟩ * t ^ (i.val - 1)) =
              sumFin (fun i : Fin s =>
                ((i.val + 1 : Nat) : K) * monicLowerCoeffs p k ⟨i.val + 1, by omega0⟩ * t ^ i.val) := by
            rw [sumFin_succ]
            have hZ0 : ((0 : Fin (s + 1)).val : K) *
                monicLowerCoeffs p k ⟨(0 : Fin (s + 1)).val, by omega0⟩ *
                t ^ ((0 : Fin (s + 1)).val - 1) = 0 := by
              change ((0 : Nat) : K) * _ * _ = 0; rw [Nat.cast_zero, zero_mul, zero_mul]
            rw [hZ0, zero_add]; rfl
          have hCL := hCast k (s + 1) hs.symm
            (fun i : Fin k => (if hlt : i.val + 1 < k then
              ((i.val + 1 : Nat) : K) * monicLowerCoeffs p k ⟨i.val + 1, hlt⟩ else (k : K)) * t ^ i.val)
            (fun i : Fin (s + 1) => (if hlt : i.val + 1 < k then
              ((i.val + 1 : Nat) : K) * monicLowerCoeffs p k ⟨i.val + 1, hlt⟩ else (k : K)) * t ^ i.val)
            (fun _ => rfl)
          have hCR := hCast k (s + 1) hs.symm
            (fun i : Fin k => (i.val : K) * monicLowerCoeffs p k i * t ^ (i.val - 1))
            (fun i : Fin (s + 1) => (i.val : K) * monicLowerCoeffs p k ⟨i.val, by omega0⟩ * t ^ (i.val - 1))
            (fun _ => rfl)
          rw [hCL, hSplitL, hCR, hSplitR, show k - 1 = s from by omega0, add_comm]
        rw [hGen (k - 1) (by omega0)]; exact h0
      let v : Purelib.Data.Vector K k := vectorOfFn fun i : Fin k =>
        if hlt : i.val + 1 < k then
          ((i.val + 1 : Nat) : K) * monicLowerCoeffs p k ⟨i.val + 1, hlt⟩
        else (k : K)
      let z : Purelib.Data.Vector K k := vectorOfFn fun _ => 0
      have hEq : v = z := vecOfPoly_polyOfVec_eq hK k v z fun t => by
        unfold polyOfVec; rw [eval_polyOfAscCoeffs, eval_polyOfAscCoeffs]
        have hL : (sumFin fun i : Fin k => v i * t ^ i.val) = q.eval t := by
          dsimp only [q]; rw [eval_polyOfAscCoeffs]; apply sumFin_congr; intro i; rw [vectorOfFn_apply]
        have hR : (sumFin fun i : Fin k => z i * t ^ i.val) = 0 := by
          have hZSum : ∀ {m : Nat} (f : Fin m → K), (∀ i, f i = 0) → sumFin f = 0 := by
            intro m
            induction m with
            | zero => intro _ _; rfl
            | succ m ihm => intro f hf; rw [sumFin_succ, hf 0, ihm (fun i => f i.succ) (fun i => hf i.succ), add_zero]
          exact hZSum _ fun i => by rw [vectorOfFn_apply, zero_mul]
        rw [hL, hR, hEvQ t]
      have hTop := congrArg (fun w : Purelib.Data.Vector K k => w ⟨k - 1, by omega0⟩) hEq
      rw [vectorOfFn_apply, vectorOfFn_apply] at hTop
      have hNotLt : ¬ (k - 1 + 1 < k) := by omega0
      rw [dite_eq_right hNotLt] at hTop
      exact hK k hpDeg hTop

private def polyPow {K : Type*} [ExplicitField K] [DecidableEq K]
    (q : DensePolynomial K) : Nat → DensePolynomial K
  | 0 => DensePolynomial.constant 1
  | n + 1 => polyPow q n * q

private theorem eval_polyPow {K : Type*} [ExplicitField K] [DecidableEq K]
    (q : DensePolynomial K) (x : K) : (n : Nat) → (polyPow q n).eval x = (q.eval x) ^ n
  | 0 => by unfold polyPow; rw [DensePolynomial.eval_constant, pow_zero]
  | n + 1 => by unfold polyPow; rw [DensePolynomial.eval_mul, eval_polyPow q x n, pow_succ]

private theorem bezout_pow_coprime {K : Type*} [ExplicitField K] [DecidableEq K]
    (p q A B : DensePolynomial K)
    (hAB : ∀ x : K, A.eval x * p.eval x + B.eval x * q.eval x = 1) :
    (d : Nat) → ∃ Ad Bd : DensePolynomial K,
      ∀ x : K, Ad.eval x * p.eval x + Bd.eval x * (q.eval x) ^ d = 1
  | 0 => ⟨0, DensePolynomial.constant 1, fun x => by
      rw [DensePolynomial.eval_zero, DensePolynomial.eval_constant, zero_mul, zero_add, pow_zero, mul_one]⟩
  | d + 1 => by
      obtain ⟨Ad, Bd, hRec⟩ := bezout_pow_coprime p q A B hAB d
      refine ⟨A * Ad * p + A * Bd * polyPow q d + B * q * Ad, B * Bd, fun x => ?_⟩
      rw [DensePolynomial.eval_add, DensePolynomial.eval_add, DensePolynomial.eval_mul,
        DensePolynomial.eval_mul, DensePolynomial.eval_mul, DensePolynomial.eval_mul,
        DensePolynomial.eval_mul, DensePolynomial.eval_mul, DensePolynomial.eval_mul,
        eval_polyPow q x d, pow_succ]
      have h1 := hAB x; have h2 := hRec x
      calc (A.eval x * Ad.eval x * p.eval x + A.eval x * Bd.eval x * q.eval x ^ d +
              B.eval x * q.eval x * Ad.eval x) * p.eval x +
            B.eval x * Bd.eval x * (q.eval x ^ d * q.eval x)
          = (A.eval x * p.eval x + B.eval x * q.eval x) *
            (Ad.eval x * p.eval x + Bd.eval x * q.eval x ^ d) := by ring1
        _ = 1 * 1 := by rw [h1, h2]
        _ = 1 := one_mul 1

private theorem not_dvd_pow_of_coprime {K : Type*} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) {p q A B w : DensePolynomial K}
    (hAB : ∀ x : K, A.eval x * p.eval x + B.eval x * q.eval x = 1)
    (hpNz : p.isZero = false) (hpDeg : 1 ≤ p.natDegree) (d : Nat)
    (hDvd : ∀ x : K, (q.eval x) ^ d = p.eval x * w.eval x) : False := by
  obtain ⟨Ad, Bd, hPow⟩ := bezout_pow_coprime p q A B hAB d
  let r : DensePolynomial K := Ad + Bd * w
  have hUnit : ∀ x : K, (r * p).eval x = (DensePolynomial.constant (1 : K)).eval x := fun x => by
    rw [DensePolynomial.eval_mul, DensePolynomial.eval_constant]
    dsimp only [r]; rw [DensePolynomial.eval_add, DensePolynomial.eval_mul]
    calc (Ad.eval x + Bd.eval x * w.eval x) * p.eval x
        = Ad.eval x * p.eval x + Bd.eval x * (p.eval x * w.eval x) := by ring1
      _ = Ad.eval x * p.eval x + Bd.eval x * (q.eval x) ^ d := by rw [hDvd x]
      _ = 1 := hPow x
  have hrNz : r.isZero = false := by
    cases hZ : r.isZero with
    | false => rfl
    | true =>
        exfalso
        have h0 := hUnit 0
        rw [DensePolynomial.eval_mul, DensePolynomial.eval_eq_zero_of_isZero hZ, zero_mul,
          DensePolynomial.eval_constant] at h0
        exact one_ne_zero_of_charZero hK h0.symm
  have hDegEq := poly_natDegree_of_eval_eq hK hUnit
  rw [charZero_natDegree_mul hrNz hpNz, (poly_const_one_props hK).2] at hDegEq
  omega0

private theorem coprime_of_squarefree_mul {K : Type*} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) {N p1 q1 : DensePolynomial K}
    (hNNz : N.isZero = false) (hNSq : (gcd N (derivative N)).natDegree = 0)
    (hMul : ∀ x : K, N.eval x = p1.eval x * q1.eval x) :
    ∃ A B : DensePolynomial K, ∀ x : K, A.eval x * p1.eval x + B.eval x * q1.eval x = 1 := by
  let gD := gcd N (derivative N)
  have hGDNz : gD.isZero = false := gcd_isZero_false (Or.inl hNNz)
  have ⟨hLcNz, hGDEv⟩ := poly_eval_eq_const_of_natDegree_zero hGDNz hNSq
  have hNorm : N.normalize = (p1 * q1).normalize :=
    charZero_normalize_eq_of_eval_eq hK fun x => (hMul x).trans (DensePolynomial.eval_mul p1 q1 x).symm
  have hDerivEq : ∀ x : K,
      (derivative N).eval x = (derivative p1).eval x * q1.eval x + p1.eval x * (derivative q1).eval x := fun x => by
    have h1 : (derivative N).eval x = (derivative (p1 * q1)).eval x := by
      rw [← DensePolynomial.eval_normalize (derivative N), ← derivative_normalize,
        hNorm, derivative_normalize, DensePolynomial.eval_normalize]
    rw [h1, eval_derivative_mul]
  let U := leftCoefficient N (derivative N)
  let V := rightCoefficient N (derivative N)
  let cInv := gD.leadingCoeff⁻¹
  refine ⟨DensePolynomial.scale cInv (U * q1 + V * derivative q1),
    DensePolynomial.scale cInv (V * derivative p1), fun x => ?_⟩
  rw [DensePolynomial.eval_scale, DensePolynomial.eval_scale, DensePolynomial.eval_add,
    DensePolynomial.eval_mul, DensePolynomial.eval_mul, DensePolynomial.eval_mul]
  have hBez := gcd_eval_identity N (derivative N) x
  rw [hGDEv x, hMul x, hDerivEq x] at hBez
  calc cInv * (U.eval x * q1.eval x + V.eval x * (derivative q1).eval x) * p1.eval x +
        cInv * (V.eval x * (derivative p1).eval x) * q1.eval x
      = cInv * (U.eval x * (p1.eval x * q1.eval x) +
          V.eval x * ((derivative p1).eval x * q1.eval x + p1.eval x * (derivative q1).eval x)) := by ring1
    _ = cInv * gD.leadingCoeff := by rw [← hBez]
    _ = 1 := field_inv_mul_cancel hLcNz

private theorem eval_mapDensePoly_ringMap {R S : Type*} [CommRing R] [CommRing S]
    (φ : RingMap R S) (p : DensePolynomial R) (x : R) :
    (mapDensePoly φ.toFun p).eval (φ.toFun x) = φ.toFun (p.eval x) := by
  have hGo : ∀ (cs : List R) (acc : R),
      (cs.map φ.toFun).foldl (fun a c => a * φ.toFun x + c) (φ.toFun acc) =
        φ.toFun (cs.foldl (fun a c => a * x + c) acc) := by
    intro cs
    induction cs with
    | nil => intro _; rfl
    | cons c rest ih =>
        intro acc
        rw [List.map_cons]
        change (rest.map φ.toFun).foldl (fun a b => a * φ.toFun x + b) (φ.toFun acc * φ.toFun x + φ.toFun c) = _
        rw [← φ.map_mul, ← φ.map_add, ih (acc * x + c)]
        rfl
  change (p.coeffs.map φ.toFun).foldl (fun a c => a * φ.toFun x + c) 0 = _
  rw [← φ.map_zero, hGo p.coeffs 0]; rfl

/-! ## Section 1: Trager's executable splitter and `PolyFactorizer.liftMonogenic` -/

/-- Find the smallest `s ≤ bound` such that `polyNorm E (shiftPoly (s • α) g)` is squarefree,
certified by `exists_squarefree_norm_shift`. -/
private def findSquarefreeShift {K : Type u} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) (m : DensePolynomial K) (hNz : m.isZero = false)
    (hDeg : 1 ≤ m.natDegree) (hIrred : PolyIrreducible m)
    (g : DensePolynomial (AlgElem (monogenicFieldExt hK m hNz hDeg hIrred).toFinAlgebra))
    (bound : Nat)
    (hExists : ∃ s : Nat, s ≤ bound ∧
      (gcd (polyNorm (monogenicFieldExt hK m hNz hDeg hIrred)
              (shiftPoly (AlgElem.smul (s : K) (monogenicGen hK m hNz hDeg hIrred)) g))
           (derivative (polyNorm (monogenicFieldExt hK m hNz hDeg hIrred)
              (shiftPoly (AlgElem.smul (s : K) (monogenicGen hK m hNz hDeg hIrred)) g)))).natDegree = 0) :
    { s : Nat //
      (gcd (polyNorm (monogenicFieldExt hK m hNz hDeg hIrred)
              (shiftPoly (AlgElem.smul (s : K) (monogenicGen hK m hNz hDeg hIrred)) g))
           (derivative (polyNorm (monogenicFieldExt hK m hNz hDeg hIrred)
              (shiftPoly (AlgElem.smul (s : K) (monogenicGen hK m hNz hDeg hIrred)) g)))).natDegree = 0 } :=
  let rec go : (t : Nat) →
      (∃ s : Nat, s ≤ t ∧
        (gcd (polyNorm (monogenicFieldExt hK m hNz hDeg hIrred)
                (shiftPoly (AlgElem.smul (s : K) (monogenicGen hK m hNz hDeg hIrred)) g))
             (derivative (polyNorm (monogenicFieldExt hK m hNz hDeg hIrred)
                (shiftPoly (AlgElem.smul (s : K) (monogenicGen hK m hNz hDeg hIrred)) g)))).natDegree = 0) →
      { s : Nat //
        (gcd (polyNorm (monogenicFieldExt hK m hNz hDeg hIrred)
                (shiftPoly (AlgElem.smul (s : K) (monogenicGen hK m hNz hDeg hIrred)) g))
             (derivative (polyNorm (monogenicFieldExt hK m hNz hDeg hIrred)
                (shiftPoly (AlgElem.smul (s : K) (monogenicGen hK m hNz hDeg hIrred)) g)))).natDegree = 0 }
    | 0, hEx =>
        if h0 : (gcd (polyNorm (monogenicFieldExt hK m hNz hDeg hIrred)
                (shiftPoly (AlgElem.smul ((0 : Nat) : K) (monogenicGen hK m hNz hDeg hIrred)) g))
             (derivative (polyNorm (monogenicFieldExt hK m hNz hDeg hIrred)
                (shiftPoly (AlgElem.smul ((0 : Nat) : K) (monogenicGen hK m hNz hDeg hIrred)) g)))).natDegree = 0 then
          ⟨0, h0⟩
        else
          False.elim (Exists.elim hEx fun s hs =>
            have hs0 : s = 0 := Nat.eq_zero_of_le_zero hs.1
            h0 (hs0 ▸ hs.2))
    | t + 1, hEx =>
        if hT : (gcd (polyNorm (monogenicFieldExt hK m hNz hDeg hIrred)
                (shiftPoly (AlgElem.smul ((t + 1 : Nat) : K) (monogenicGen hK m hNz hDeg hIrred)) g))
             (derivative (polyNorm (monogenicFieldExt hK m hNz hDeg hIrred)
                (shiftPoly (AlgElem.smul ((t + 1 : Nat) : K)
                  (monogenicGen hK m hNz hDeg hIrred)) g)))).natDegree = 0 then
          ⟨t + 1, hT⟩
        else
          go t (Exists.elim hEx fun s hs =>
            if hEq : s = t + 1 then False.elim (hT (hEq ▸ hs.2))
            else ⟨s, Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hs.1 hEq), hs.2⟩)
  go bound hExists

/-- **Trager's constructive polynomial splitter** over `E = monogenicFieldExt hK m`:
given a positive-degree polynomial `f ∈ E[X]` and `facK : PolyFactorizer K`, either
produces a proper factorization `f = p₁ * p₂` (`1 ≤ deg p₁, deg p₂`) or certifies
`PolyIrreducible f`. -/
def tragerSplit {K : Type u} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) (facK : PolyFactorizer K)
    (m : DensePolynomial K) (hNz : m.isZero = false)
    (hDeg : 1 ≤ m.natDegree) (hIrred : PolyIrreducible m)
    (f : DensePolynomial (AlgElem (monogenicFieldExt hK m hNz hDeg hIrred).toFinAlgebra))
    (hfNz : f.isZero = false) (hfDeg : 1 ≤ f.natDegree) :
    PSum { p : DensePolynomial (AlgElem (monogenicFieldExt hK m hNz hDeg hIrred).toFinAlgebra) ×
               DensePolynomial (AlgElem (monogenicFieldExt hK m hNz hDeg hIrred).toFinAlgebra) //
             p.1.isZero = false ∧ p.2.isZero = false ∧
             1 ≤ p.1.natDegree ∧ 1 ≤ p.2.natDegree ∧
             p.1.natDegree + p.2.natDegree = f.natDegree ∧
             ∀ x : AlgElem (monogenicFieldExt hK m hNz hDeg hIrred).toFinAlgebra,
               f.eval x = p.1.eval x * p.2.eval x }
         (PolyIrreducible f) :=
  let E := monogenicFieldExt hK m hNz hDeg hIrred
  let hE := charZero_finFieldExt hK E
  let α := monogenicGen hK m hNz hDeg hIrred
  let fM := makeMonic f
  have hfMNz : fM.isZero = false := makeMonic_isZero_false hfNz
  have hfMDeg : fM.natDegree = f.natDegree := makeMonic_natDegree hfNz
  have hfMMon : fM.leadingCoeff = 1 := makeMonic_leadingCoeff hfNz
  have hfLcNz : f.leadingCoeff ≠ 0 := DensePolynomial.leadingCoeff_ne_zero hfNz
  have hfScale : ∀ x : AlgElem E.toFinAlgebra, f.eval x = f.leadingCoeff * fM.eval x := fun x => by
    rw [eval_makeMonic, ← mul_assoc, ExplicitField.mul_inv_cancel f.leadingCoeff hfLcNz, one_mul]
  let gD := gcd fM (derivative fM)
  if hgD0 : gD.natDegree = 0 then
    let n := m.natDegree * fM.natDegree
    let D := n * (n * n)
    let sRes := findSquarefreeShift hK m hNz hDeg hIrred fM D
      (exists_squarefree_norm_shift hK m hNz hDeg hIrred fM hfMNz (by omega0) hfMMon hgD0)
    let s : Nat := sRes.val
    let a : AlgElem E.toFinAlgebra := AlgElem.smul (s : K) α
    let f_s := shiftPoly a fM
    let N_s := polyNorm E f_s
    have hFsProps := shiftPoly_monic_degree hE a fM hfMNz hfMMon
    have hNsProps := polyNorm_monic_degree hK m hNz hDeg hIrred f_s hFsProps.1 hFsProps.2.2
    have hNsSq : (gcd N_s (derivative N_s)).natDegree = 0 := sRes.property
    let res := facK.factor N_s hNsProps.1
    match hFacs : res.factors with
    | [] =>
        False.elim (by
          have hSum := res.deg_sum; rw [hFacs] at hSum
          change 0 = N_s.natDegree at hSum
          have hPos : 1 ≤ N_s.natDegree := by
            rw [hNsProps.2.1, hFsProps.2.1, hfMDeg]; exact Nat.mul_le_mul hDeg hfDeg
          omega0)
    | [p] =>
        PSum.inr (by
          have hpMem : p ∈ res.factors := hFacs ▸ List.mem_cons_self
          have hpIrred : PolyIrreducible p := res.factors_irred p hpMem
          have hpNz : p.isZero = false := res.factors_nonzero p hpMem
          have hNsEqP : ∀ t : K, N_s.eval t = res.scalar * p.eval t := fun t => by
            have hEv := res.eval_eq t; rw [hFacs] at hEv
            rw [hEv, eval_factorListProd_cons, eval_factorListProd_nil, mul_one]
          intro u v huNz hvNz hUV
          by_cases hu0 : u.natDegree = 0
          · exact Or.inl hu0
          · by_cases hv0 : v.natDegree = 0
            · exact Or.inr hv0
            · exfalso
              have huDeg : 1 ≤ u.natDegree := by omega0
              have hvDeg : 1 ≤ v.natDegree := by omega0
              let uM := makeMonic u
              let vM := makeMonic v
              have huMNz := makeMonic_isZero_false huNz
              have hvMNz := makeMonic_isZero_false hvNz
              have huMMon := makeMonic_leadingCoeff huNz
              have hvMMon := makeMonic_leadingCoeff hvNz
              have huMDeg := makeMonic_natDegree huNz
              have hvMDeg := makeMonic_natDegree hvNz
              have hULcNz := DensePolynomial.leadingCoeff_ne_zero huNz
              have hVLcNz := DensePolynomial.leadingCoeff_ne_zero hvNz
              let c : AlgElem E.toFinAlgebra := f.leadingCoeff⁻¹ * (u.leadingCoeff * v.leadingCoeff)
              have hcNz : c ≠ 0 := fun h0 => by
                cases field_mul_eq_zero h0 with
                | inl hInv0 =>
                    have h10 : (1 : AlgElem E.toFinAlgebra) = 0 := by
                      rw [← field_inv_mul_cancel hfLcNz, hInv0, zero_mul]
                    exact one_ne_zero_of_charZero hE h10
                | inr hUV0 =>
                    cases field_mul_eq_zero hUV0 with
                    | inl hu0' => exact hULcNz hu0'
                    | inr hv0' => exact hVLcNz hv0'
              have hNormCNz : fieldExtNorm E c ≠ 0 := fun h0 => by
                have h1 : fieldExtNorm E (1 : AlgElem E.toFinAlgebra) = 1 := by
                  have hSc1 := fieldExtNorm_scalar E (1 : K)
                  rw [AlgElem.scalar_one, one_pow] at hSc1; exact hSc1
                have hProd : fieldExtNorm E c * fieldExtNorm E c⁻¹ = 1 := by
                  rw [← fieldExtNorm_mul, ExplicitField.mul_inv_cancel c hcNz, h1]
                rw [h0, zero_mul] at hProd
                exact one_ne_zero_of_charZero hK hProd.symm
              let u_s := shiftPoly a uM
              let v_s := shiftPoly a vM
              have huSProps := shiftPoly_monic_degree hE a uM huMNz huMMon
              have hvSProps := shiftPoly_monic_degree hE a vM hvMNz hvMMon
              have hNuProps := polyNorm_monic_degree hK m hNz hDeg hIrred u_s huSProps.1 huSProps.2.2
              have hNvProps := polyNorm_monic_degree hK m hNz hDeg hIrred v_s hvSProps.1 hvSProps.2.2
              have hFsEq : ∀ x : AlgElem E.toFinAlgebra, f_s.eval x = c * (u_s.eval x * v_s.eval x) := fun x => by
                dsimp only [f_s, u_s, v_s, c]
                rw [eval_shiftPoly, eval_shiftPoly, eval_shiftPoly, eval_makeMonic, eval_makeMonic,
                  eval_makeMonic, hUV (x - a)]
                have h1 := ExplicitField.mul_inv_cancel u.leadingCoeff hULcNz
                have h2 := ExplicitField.mul_inv_cancel v.leadingCoeff hVLcNz
                calc f.leadingCoeff⁻¹ * (u.eval (x - a) * v.eval (x - a))
                    = f.leadingCoeff⁻¹ * ((u.leadingCoeff * u.leadingCoeff⁻¹) * u.eval (x - a) *
                        ((v.leadingCoeff * v.leadingCoeff⁻¹) * v.eval (x - a))) := by
                      rw [h1, h2, one_mul, one_mul]
                  _ = _ := by ring1
              let qU := DensePolynomial.scale (res.scalar⁻¹ * fieldExtNorm E c) (polyNorm E u_s)
              let qV := polyNorm E v_s
              have hScNz : res.scalar⁻¹ * fieldExtNorm E c ≠ 0 := fun h0 => by
                cases field_mul_eq_zero h0 with
                | inl hR0 =>
                    have h10 : (1 : K) = 0 := by
                      rw [← field_inv_mul_cancel res.scalar_ne_zero, hR0, zero_mul]
                    exact one_ne_zero_of_charZero hK h10
                | inr hN0 => exact hNormCNz hN0
              have hqUNz : qU.isZero = false := poly_isZero_scale_false hScNz hNuProps.1
              have hqVNz : qV.isZero = false := hNvProps.1
              have hqUDeg : 1 ≤ qU.natDegree := by
                rw [poly_natDegree_scale hScNz, hNuProps.2.1, huSProps.2.1, huMDeg]
                exact Nat.mul_le_mul hDeg huDeg
              have hqVDeg : 1 ≤ qV.natDegree := by
                rw [hNvProps.2.1, hvSProps.2.1, hvMDeg]
                exact Nat.mul_le_mul hDeg hvDeg
              have hIrredCase := hpIrred qU qV hqUNz hqVNz fun t => by
                have hNt : N_s.eval t = fieldExtNorm E c * ((polyNorm E u_s).eval t * (polyNorm E v_s).eval t) := by
                  rw [eval_polyNorm hK E f_s t, hFsEq (AlgElem.scalar t),
                    fieldExtNorm_mul E c, fieldExtNorm_mul E (u_s.eval (AlgElem.scalar t)),
                    ← eval_polyNorm hK E u_s t, ← eval_polyNorm hK E v_s t]
                dsimp only [qU, qV]; rw [DensePolynomial.eval_scale]
                calc p.eval t = (res.scalar⁻¹ * res.scalar) * p.eval t := by
                        rw [field_inv_mul_cancel res.scalar_ne_zero, one_mul]
                  _ = res.scalar⁻¹ * (res.scalar * p.eval t) := by ring1
                  _ = res.scalar⁻¹ * N_s.eval t := by rw [← hNsEqP t]
                  _ = res.scalar⁻¹ * (fieldExtNorm E c * ((polyNorm E u_s).eval t * (polyNorm E v_s).eval t)) := by
                        rw [hNt]
                  _ = res.scalar⁻¹ * fieldExtNorm E c * (polyNorm E u_s).eval t * (polyNorm E v_s).eval t := by ring1
              cases hIrredCase with
              | inl hU0 => omega0
              | inr hV0 => omega0)
    | p :: q :: rest =>
        let p1 := p
        let q1 := DensePolynomial.scale res.scalar (factorListProd (q :: rest))
        have hp1Mem : p1 ∈ res.factors := hFacs ▸ List.mem_cons_self
        have hp1Nz : p1.isZero = false := res.factors_nonzero p1 hp1Mem
        have hp1Deg : 1 ≤ p1.natDegree := res.factors_pos_deg p1 hp1Mem
        have hQRProps : (factorListProd (q :: rest)).isZero = false ∧
            (factorListProd (q :: rest)).natDegree =
              ((q :: rest).map DensePolynomial.natDegree).sum :=
          factorListProd_props hK (q :: rest) fun r hr =>
            res.factors_nonzero r (hFacs ▸ List.mem_cons_of_mem p hr)
        have hq1Nz : q1.isZero = false := poly_isZero_scale_false res.scalar_ne_zero hQRProps.1
        have hq1Deg : 1 ≤ q1.natDegree := by
          rw [poly_natDegree_scale res.scalar_ne_zero, hQRProps.2]
          have hqMem : q ∈ res.factors := hFacs ▸ List.mem_cons_of_mem p List.mem_cons_self
          have hqPos := res.factors_pos_deg q hqMem
          change 1 ≤ q.natDegree + (rest.map DensePolynomial.natDegree).sum; omega0
        have hNsMul : ∀ t : K, N_s.eval t = p1.eval t * q1.eval t := fun t => by
          have hEv := res.eval_eq t; rw [hFacs] at hEv
          rw [hEv, eval_factorListProd_cons]
          dsimp only [p1, q1]; rw [DensePolynomial.eval_scale]; ring1
        have hCop : ∃ A B : DensePolynomial K, ∀ t : K, A.eval t * p1.eval t + B.eval t * q1.eval t = 1 :=
          coprime_of_squarefree_mul hK hNsProps.1 hNsSq hNsMul
        let p1E := mapDensePoly (AlgElem.scalar (A := E.toFinAlgebra)) p1
        let q1E := mapDensePoly (AlgElem.scalar (A := E.toFinAlgebra)) q1
        let h := gcd f_s p1E
        let kPoly := leftFactor f_s p1E
        have hhNz : h.isZero = false := gcd_isZero_false (Or.inl hFsProps.1)
        have hkPolyNz : kPoly.isZero = false := by
          cases hZ : kPoly.isZero with
          | false => rfl
          | true =>
              exfalso
              have h0 : ∀ x, f_s.eval x = (0 : DensePolynomial (AlgElem E.toFinAlgebra)).eval x := fun x => by
                rw [leftFactor_eval_identity f_s p1E x, DensePolynomial.eval_eq_zero_of_isZero hZ,
                  mul_zero, DensePolynomial.eval_zero]
              have hFZ := poly_isZero_of_eval_eq hE h0
              rw [hFsProps.1] at hFZ; exact Bool.noConfusion hFZ
        have hDegSumHK : h.natDegree + kPoly.natDegree = f_s.natDegree := by
          have hEq := poly_natDegree_of_eval_eq hE fun x =>
            (leftFactor_eval_identity f_s p1E x).trans (DensePolynomial.eval_mul h kPoly x).symm
          rw [charZero_natDegree_mul hhNz hkPolyNz] at hEq; exact hEq.symm
        have hhPos : 1 ≤ h.natDegree := by
          by_cases h0 : h.natDegree = 0
          · exfalso
            obtain ⟨A, B, hAB⟩ := hCop
            have ⟨hLcH, hHEv⟩ := poly_eval_eq_const_of_natDegree_zero hhNz h0
            have hNormDvd := polyNorm_divisible_by_self hK m hNz hDeg hIrred f_s hFsProps.1
              (by rw [hFsProps.2.1, hfMDeg]; exact hfDeg) hFsProps.2.2
            let wN := (DensePolynomial.divMod
              (mapDensePoly (AlgElem.scalar (A := E.toFinAlgebra)) N_s) f_s).quotient
            let U := leftCoefficient f_s p1E
            let V := rightCoefficient f_s p1E
            let w : DensePolynomial (AlgElem E.toFinAlgebra) :=
              DensePolynomial.scale h.leadingCoeff⁻¹ (U * q1E + V * wN)
            have hQ1Dvd : ∀ x : AlgElem E.toFinAlgebra, q1E.eval x = (f_s * w).eval x := fun x => by
              have hMapMul : (mapDensePoly (AlgElem.scalar (A := E.toFinAlgebra)) N_s).eval x =
                  p1E.eval x * q1E.eval x := by
                have hNormN : N_s.normalize = (p1 * q1).normalize :=
                  charZero_normalize_eq_of_eval_eq hK fun t =>
                    (hNsMul t).trans (DensePolynomial.eval_mul p1 q1 t).symm
                have h1 := evalPolyRing_id (mapDensePoly (AlgElem.scalar (A := E.toFinAlgebra)) N_s) x
                have h2 := evalPolyRing_mapDensePoly (AlgElem.scalarRingMap E.toFinAlgebra)
                  (RingMap.id _) N_s x
                have h3 := evalPolyRing_eval_congr hK (AlgElem.scalarRingMap E.toFinAlgebra) x
                  (fun t => (hNsMul t).trans (DensePolynomial.eval_mul p1 q1 t).symm)
                have h4 := evalPolyRing_mul hK (AlgElem.scalarRingMap E.toFinAlgebra) p1 q1 x
                have hP := (evalPolyRing_id p1E x).symm.trans
                  (evalPolyRing_mapDensePoly (AlgElem.scalarRingMap E.toFinAlgebra) (RingMap.id _) p1 x)
                have hQ := (evalPolyRing_id q1E x).symm.trans
                  (evalPolyRing_mapDensePoly (AlgElem.scalarRingMap E.toFinAlgebra) (RingMap.id _) q1 x)
                rw [← h1]
                change evalPolyRing (RingMap.id _)
                  (mapDensePoly (AlgElem.scalarRingMap E.toFinAlgebra).toFun N_s) x = _
                rw [h2]
                change evalPolyRing (AlgElem.scalarRingMap E.toFinAlgebra) N_s x = _
                rw [h3, h4, hP, hQ]; rfl
              have hBez := gcd_eval_identity f_s p1E x
              rw [hHEv x] at hBez
              have hDvdX : p1E.eval x * q1E.eval x = f_s.eval x * wN.eval x := by
                rw [← hMapMul]; exact hNormDvd x
              rw [DensePolynomial.eval_mul]
              dsimp only [w]
              rw [DensePolynomial.eval_scale, DensePolynomial.eval_add, DensePolynomial.eval_mul,
                DensePolynomial.eval_mul]
              calc q1E.eval x = (h.leadingCoeff⁻¹ * h.leadingCoeff) * q1E.eval x := by
                      rw [field_inv_mul_cancel hLcH, one_mul]
                _ = h.leadingCoeff⁻¹ * ((U.eval x * f_s.eval x + V.eval x * p1E.eval x) * q1E.eval x) := by
                      rw [hBez]; ring1
                _ = h.leadingCoeff⁻¹ * (U.eval x * f_s.eval x * q1E.eval x +
                      V.eval x * (p1E.eval x * q1E.eval x)) := by ring1
                _ = h.leadingCoeff⁻¹ * (U.eval x * f_s.eval x * q1E.eval x +
                      V.eval x * (f_s.eval x * wN.eval x)) := by rw [hDvdX]
                _ = f_s.eval x * (h.leadingCoeff⁻¹ * (U.eval x * q1E.eval x + V.eval x * wN.eval x)) := by ring1
            have hNormEq : ∀ t : K, (q1.eval t) ^ m.natDegree = p1.eval t * (q1 * polyNorm E w).eval t := fun t => by
              have hEvN : (polyNorm E q1E).eval t = (polyNorm E (f_s * w)).eval t := by
                rw [eval_polyNorm hK, eval_polyNorm hK, hQ1Dvd (AlgElem.scalar t)]
              rw [eval_polyNorm_mapScalar hK E q1 t, eval_polyNorm_mul hK E f_s w t, hNsMul t] at hEvN
              rw [DensePolynomial.eval_mul, hEvN]; ring1
            exact not_dvd_pow_of_coprime hK hAB hp1Nz hp1Deg m.natDegree hNormEq
          · omega0
        have hkPolyPos : 1 ≤ kPoly.natDegree := by
          by_cases h0 : kPoly.natDegree = 0
          · exfalso
            obtain ⟨A, B, hAB⟩ := hCop
            have ⟨hLcK, hKEv⟩ := poly_eval_eq_const_of_natDegree_zero hkPolyNz h0
            let w : DensePolynomial (AlgElem E.toFinAlgebra) :=
              DensePolynomial.scale kPoly.leadingCoeff⁻¹ (rightFactor f_s p1E)
            have hP1Dvd : ∀ x : AlgElem E.toFinAlgebra, p1E.eval x = (f_s * w).eval x := fun x => by
              have hL := leftFactor_eval_identity f_s p1E x
              have hR := rightFactor_eval_identity f_s p1E x
              rw [hKEv x] at hL
              rw [DensePolynomial.eval_mul]
              dsimp only [w]; rw [DensePolynomial.eval_scale]
              calc p1E.eval x = h.eval x * (rightFactor f_s p1E).eval x := hR
                _ = (h.eval x * kPoly.leadingCoeff) *
                      (kPoly.leadingCoeff⁻¹ * (rightFactor f_s p1E).eval x) := by
                    calc h.eval x * (rightFactor f_s p1E).eval x
                        = h.eval x * ((kPoly.leadingCoeff * kPoly.leadingCoeff⁻¹) *
                            (rightFactor f_s p1E).eval x) := by
                          rw [ExplicitField.mul_inv_cancel kPoly.leadingCoeff hLcK, one_mul]
                      _ = _ := by ring1
                _ = f_s.eval x * (kPoly.leadingCoeff⁻¹ * (rightFactor f_s p1E).eval x) := by rw [← hL]
            have hNormEq : ∀ t : K, (p1.eval t) ^ m.natDegree = q1.eval t * (p1 * polyNorm E w).eval t := fun t => by
              have hEvN : (polyNorm E p1E).eval t = (polyNorm E (f_s * w)).eval t := by
                rw [eval_polyNorm hK, eval_polyNorm hK, hP1Dvd (AlgElem.scalar t)]
              rw [eval_polyNorm_mapScalar hK E p1 t, eval_polyNorm_mul hK E f_s w t, hNsMul t] at hEvN
              rw [DensePolynomial.eval_mul, hEvN]; ring1
            have hBA : ∀ t : K, B.eval t * q1.eval t + A.eval t * p1.eval t = 1 := fun t => by
              rw [add_comm]; exact hAB t
            exact not_dvd_pow_of_coprime hK hBA hq1Nz hq1Deg m.natDegree hNormEq
          · omega0
        let u := shiftPoly (-a) h
        let v := DensePolynomial.scale f.leadingCoeff (shiftPoly (-a) kPoly)
        have huProps := shiftPoly_isZero_natDegree hE (-a) h
        have hkShiftProps := shiftPoly_isZero_natDegree hE (-a) kPoly
        PSum.inl ⟨(u, v),
          by rw [huProps.1]; exact hhNz,
          poly_isZero_scale_false hfLcNz (by rw [hkShiftProps.1]; exact hkPolyNz),
          by rw [huProps.2]; exact hhPos,
          by rw [poly_natDegree_scale hfLcNz, hkShiftProps.2]; exact hkPolyPos,
          by rw [huProps.2, poly_natDegree_scale hfLcNz, hkShiftProps.2, hDegSumHK, hFsProps.2.1, hfMDeg],
          fun x => by
            dsimp only [u, v]
            rw [DensePolynomial.eval_scale, eval_shiftPoly, eval_shiftPoly]
            have hX : x - -a = x + a := by ring1
            rw [hX]
            calc f.eval x = f.leadingCoeff * fM.eval x := hfScale x
              _ = f.leadingCoeff * f_s.eval (x + a) := by
                  dsimp only [f_s]; rw [eval_shiftPoly]; congr 2; ring1
              _ = f.leadingCoeff * (h.eval (x + a) * kPoly.eval (x + a)) := by
                  rw [leftFactor_eval_identity f_s p1E (x + a)]
              _ = h.eval (x + a) * (f.leadingCoeff * kPoly.eval (x + a)) := by ring1⟩
  else
    let hLeft := leftFactor fM (derivative fM)
    let p2 := DensePolynomial.scale f.leadingCoeff hLeft
    have hGDNz : gD.isZero = false := gcd_isZero_false (Or.inl hfMNz)
    have hDerivNz : (derivative fM).isZero = false :=
      derivative_isZero_false_of_monic_pos hE hfMNz (by omega0) hfMMon
    have hRightNz : (rightFactor fM (derivative fM)).isZero = false := by
      cases hZ : (rightFactor fM (derivative fM)).isZero with
      | false => rfl
      | true =>
          exfalso
          have h0 : ∀ x, (derivative fM).eval x = (0 : DensePolynomial (AlgElem E.toFinAlgebra)).eval x := fun x => by
            rw [rightFactor_eval_identity fM (derivative fM) x, DensePolynomial.eval_eq_zero_of_isZero hZ,
              mul_zero, DensePolynomial.eval_zero]
          have hDZ := poly_isZero_of_eval_eq hE h0
          rw [hDerivNz] at hDZ; exact Bool.noConfusion hDZ
    have hGDLe : gD.natDegree ≤ (derivative fM).natDegree := by
      have hEq := poly_natDegree_of_eval_eq hE fun x =>
        (rightFactor_eval_identity fM (derivative fM) x).trans
          (DensePolynomial.eval_mul gD (rightFactor fM (derivative fM)) x).symm
      rw [charZero_natDegree_mul hGDNz hRightNz] at hEq; omega0
    have hGDLt : gD.natDegree < fM.natDegree :=
      Nat.lt_of_le_of_lt hGDLe (derivative_natDegree_lt hfMNz (by omega0))
    have hLeftNz : hLeft.isZero = false := by
      cases hZ : hLeft.isZero with
      | false => rfl
      | true =>
          exfalso
          have h0 : ∀ x, fM.eval x = (0 : DensePolynomial (AlgElem E.toFinAlgebra)).eval x := fun x => by
            rw [leftFactor_eval_identity fM (derivative fM) x, DensePolynomial.eval_eq_zero_of_isZero hZ,
              mul_zero, DensePolynomial.eval_zero]
          have hFZ := poly_isZero_of_eval_eq hE h0
          rw [hfMNz] at hFZ; exact Bool.noConfusion hFZ
    have hDegSum : gD.natDegree + hLeft.natDegree = fM.natDegree := by
      have hEq := poly_natDegree_of_eval_eq hE fun x =>
        (leftFactor_eval_identity fM (derivative fM) x).trans (DensePolynomial.eval_mul gD hLeft x).symm
      rw [charZero_natDegree_mul hGDNz hLeftNz] at hEq; exact hEq.symm
    PSum.inl ⟨(gD, p2), hGDNz, poly_isZero_scale_false hfLcNz hLeftNz,
      by change 1 ≤ gD.natDegree; have : gD.natDegree ≠ 0 := hgD0; omega0,
      by rw [poly_natDegree_scale hfLcNz]; omega0,
      by rw [poly_natDegree_scale hfLcNz, hDegSum, hfMDeg],
      fun x => by
        dsimp only [p2]; rw [DensePolynomial.eval_scale, hfScale x, leftFactor_eval_identity fM (derivative fM) x]
        ring1⟩

/-! ## Section 2: `PolyFactorizer.liftMonogenic` and `PolyFactorizer.liftFieldIso` -/

/-- Lift a constructive polynomial factorizer from `K` to any monogenic finite field extension
`E = monogenicFieldExt hK m` via Trager's norm-shift algorithm. -/
def PolyFactorizer.liftMonogenic {K : Type u} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) (facK : PolyFactorizer K)
    (m : DensePolynomial K) (hNz : m.isZero = false)
    (hDeg : 1 ≤ m.natDegree) (hIrred : PolyIrreducible m) :
    PolyFactorizer (AlgElem (monogenicFieldExt hK m hNz hDeg hIrred).toFinAlgebra) where
  factor f hfNz :=
    factorFromSplitter (charZero_finFieldExt hK (monogenicFieldExt hK m hNz hDeg hIrred))
      (tragerSplit hK facK m hNz hDeg hIrred) f.natDegree f hfNz (Nat.le_refl _)

private theorem mapDensePoly_comp_id {A B : Type*} {φ : A → B} {ψ : B → A}
    (hId : ∀ x, ψ (φ x) = x) (p : DensePolynomial A) :
    mapDensePoly ψ (mapDensePoly φ p) = p := by
  cases p with
  | mk cs =>
      dsimp only [mapDensePoly]; congr 1
      induction cs with
      | nil => rfl
      | cons a rest ih => rw [List.map_cons, List.map_cons, hId a, ih]

private theorem mapDensePoly_isZero_eq {F1 F2 : Type*} [ExplicitField F1] [DecidableEq F1]
    [ExplicitField F2] [DecidableEq F2]
    (φ : RingMap F1 F2) (ψ : RingMap F2 F1)
    (hLeft : ∀ x, ψ.toFun (φ.toFun x) = x)
    (p : DensePolynomial F1) :
    (mapDensePoly φ.toFun p).isZero = p.isZero := by
  have hInj : ∀ a : F1, φ.toFun a = 0 → a = 0 := fun a ha => by
    calc a = ψ.toFun (φ.toFun a) := (hLeft a).symm
      _ = ψ.toFun 0 := by rw [ha]
      _ = 0 := ψ.map_zero
  unfold DensePolynomial.isZero DensePolynomial.normalize mapDensePoly
  dsimp only; rw [dropWhile_map_zero φ.toFun φ.map_zero hInj p.coeffs]
  cases p.coeffs.dropWhile (fun x => decide (x = 0)) with
  | nil => rfl
  | cons _ _ => rfl

private theorem mapDensePoly_natDegree_eq {F1 F2 : Type*} [ExplicitField F1] [DecidableEq F1]
    [ExplicitField F2] [DecidableEq F2]
    (φ : RingMap F1 F2) (ψ : RingMap F2 F1)
    (hLeft : ∀ x, ψ.toFun (φ.toFun x) = x)
    (p : DensePolynomial F1) :
    (mapDensePoly φ.toFun p).natDegree = p.natDegree := by
  have hInj : ∀ a : F1, φ.toFun a = 0 → a = 0 := fun a ha => by
    calc a = ψ.toFun (φ.toFun a) := (hLeft a).symm
      _ = ψ.toFun 0 := by rw [ha]
      _ = 0 := ψ.map_zero
  unfold DensePolynomial.natDegree DensePolynomial.degreeCount DensePolynomial.normalize mapDensePoly
  dsimp only; rw [dropWhile_map_zero φ.toFun φ.map_zero hInj p.coeffs, length_map]

/-- Transport a constructive `PolyFactorizer F1` across an explicit two-sided field
ring-map isomorphism `φ : F1 ≃ F2` (`ψ ∘ φ = id`, `φ ∘ ψ = id`). -/
def PolyFactorizer.liftFieldIso {F1 F2 : Type*} [ExplicitField F1] [DecidableEq F1]
    [ExplicitField F2] [DecidableEq F2]
    (φ : RingMap F1 F2) (ψ : RingMap F2 F1)
    (hLeft : ∀ x : F1, ψ.toFun (φ.toFun x) = x)
    (hRight : ∀ y : F2, φ.toFun (ψ.toFun y) = y)
    (fac1 : PolyFactorizer F1) : PolyFactorizer F2 where
  factor f hfNz :=
    let f1 := mapDensePoly ψ.toFun f
    have hf1Nz : f1.isZero = false := by
      rw [mapDensePoly_isZero_eq ψ φ hRight f]; exact hfNz
    let res := fac1.factor f1 hf1Nz
    { scalar := φ.toFun res.scalar
      scalar_ne_zero := fun h0 => res.scalar_ne_zero (by
        calc res.scalar = ψ.toFun (φ.toFun res.scalar) := (hLeft res.scalar).symm
          _ = ψ.toFun 0 := by rw [h0]
          _ = 0 := ψ.map_zero)
      factors := res.factors.map (mapDensePoly φ.toFun)
      factors_nonzero := fun g hg => by
        obtain ⟨g1, hg1Mem, rfl⟩ := mem_map_elim hg
        rw [mapDensePoly_isZero_eq φ ψ hLeft g1]; exact res.factors_nonzero g1 hg1Mem
      factors_pos_deg := fun g hg => by
        obtain ⟨g1, hg1Mem, rfl⟩ := mem_map_elim hg
        rw [mapDensePoly_natDegree_eq φ ψ hLeft g1]; exact res.factors_pos_deg g1 hg1Mem
      factors_irred := fun g hg => by
        obtain ⟨g1, hg1Mem, rfl⟩ := mem_map_elim hg
        intro u v huNz hvNz hUV
        let u1 := mapDensePoly ψ.toFun u
        let v1 := mapDensePoly ψ.toFun v
        have hu1Nz : u1.isZero = false := by rw [mapDensePoly_isZero_eq ψ φ hRight u]; exact huNz
        have hv1Nz : v1.isZero = false := by rw [mapDensePoly_isZero_eq ψ φ hRight v]; exact hvNz
        have hCase := res.factors_irred g1 hg1Mem u1 v1 hu1Nz hv1Nz fun x => by
          have hAt := hUV (φ.toFun x)
          rw [eval_mapDensePoly_ringMap φ g1 x] at hAt
          have hU : u1.eval x = ψ.toFun (u.eval (φ.toFun x)) := by
            have h := eval_mapDensePoly_ringMap ψ u (φ.toFun x); rw [hLeft x] at h; exact h
          have hV : v1.eval x = ψ.toFun (v.eval (φ.toFun x)) := by
            have h := eval_mapDensePoly_ringMap ψ v (φ.toFun x); rw [hLeft x] at h; exact h
          rw [hU, hV, ← ψ.map_mul, ← hAt, hLeft]
        cases hCase with
        | inl hU0 => rw [mapDensePoly_natDegree_eq ψ φ hRight u] at hU0; exact Or.inl hU0
        | inr hV0 => rw [mapDensePoly_natDegree_eq ψ φ hRight v] at hV0; exact Or.inr hV0
      eval_eq := fun y => by
        have hProd : ∀ (ls : List (DensePolynomial F1)),
            (factorListProd (ls.map (mapDensePoly φ.toFun))).eval y =
              φ.toFun ((factorListProd ls).eval (ψ.toFun y)) := by
          intro ls
          induction ls with
          | nil =>
              rw [List.map_nil, eval_factorListProd_nil, eval_factorListProd_nil, φ.map_one]
          | cons p ps ih =>
              rw [List.map_cons, eval_factorListProd_cons, eval_factorListProd_cons, ih, φ.map_mul]
              congr 1
              have h := eval_mapDensePoly_ringMap φ p (ψ.toFun y); rw [hRight y] at h; exact h
        rw [hProd res.factors, ← φ.map_mul, ← res.eval_eq (ψ.toFun y)]
        dsimp only [f1]; rw [eval_mapDensePoly_ringMap ψ f y, hRight]
      deg_sum := by
        have hMap : ∀ ls : List (DensePolynomial F1),
            ((ls.map (mapDensePoly φ.toFun)).map DensePolynomial.natDegree).sum =
              (ls.map DensePolynomial.natDegree).sum := by
          intro ls
          induction ls with
          | nil => rfl
          | cons p ps ih =>
              rw [List.map_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
                mapDensePoly_natDegree_eq φ ψ hLeft p, ih]
        rw [hMap res.factors, res.deg_sum, mapDensePoly_natDegree_eq ψ φ hRight f] }

/-! ## Section 3: Generalized `towerMonogenicHom` and `PolyFactorizer.liftFinFieldExt` -/

/-- Universal `K`-algebra homomorphism `towerFieldExt F (monogenicFieldExt m) → A` extending
`φ : AlgHom F A` by sending the monogenic generator `toTowerElem (monogenicGen m)` to any
root `β ∈ A` of `m` under `φ`. -/
def towerMonogenicHom {K : Type*} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) {dF dA : Nat} (F : FinFieldExt K dF)
    (m : DensePolynomial (AlgElem F.toFinAlgebra))
    (hNz : m.isZero = false) (hDeg : 1 ≤ m.natDegree) (hIrred : PolyIrreducible m)
    {A : FinAlgebra K dA} (φ : AlgHom F.toFinAlgebra A)
    (β : AlgElem A) (hRoot : evalPolyRing φ.ringMap m β = 0) :
    AlgHom (towerFieldExt F (monogenicFieldExt (charZero_finFieldExt hK F) m hNz hDeg hIrred)).toFinAlgebra A :=
  let hF := charZero_finFieldExt hK F
  let E := monogenicFieldExt hF m hNz hDeg hIrred
  let L := towerFieldExt F E
  have hMCount : m.degreeCount = m.natDegree + 1 :=
    (DensePolynomial.natDegree_add_one_eq_degreeCount hNz).symm
  have hRem : ∀ p : DensePolynomial (AlgElem F.toFinAlgebra),
      evalPolyRing φ.ringMap (polyOfVec (vecOfPoly m.natDegree (DensePolynomial.divMod p m).remainder)) β =
        evalPolyRing φ.ringMap p β := fun p => by
    have hRemDeg : (DensePolynomial.divMod p m).remainder.degreeCount ≤ m.natDegree := by
      have hLt := DensePolynomial.divMod_remainder_degreeCount_lt p m hNz
      rw [hMCount] at hLt; exact Nat.le_of_lt_succ hLt
    rw [evalPolyRing_eval_congr hF φ.ringMap β (eval_polyOfVec_vecOfPoly m.natDegree _ hRemDeg)]
    have hDivEq : ∀ t, ((DensePolynomial.divMod p m).remainder +
        m * (DensePolynomial.divMod p m).quotient).eval t = p.eval t := fun t => by
      rw [DensePolynomial.eval_add, DensePolynomial.eval_mul]
      exact DensePolynomial.divMod_eval_equation p m t
    have h2 := evalPolyRing_eval_congr hF φ.ringMap β hDivEq
    rw [evalPolyRing_add hF, evalPolyRing_mul hF, hRoot, zero_mul, add_zero] at h2
    exact h2
  have hFromAdd : ∀ x y : AlgElem L.toFinAlgebra, fromTowerElem (x + y) = fromTowerElem x + fromTowerElem y := by
    intro x y
    rw [← toTowerElem_fromTowerElem x, ← toTowerElem_fromTowerElem y, ← toTowerElem_add,
      fromTowerElem_toTowerElem, fromTowerElem_toTowerElem, fromTowerElem_toTowerElem]
  have hFromMul : ∀ x y : AlgElem L.toFinAlgebra, fromTowerElem (x * y) = fromTowerElem x * fromTowerElem y := by
    intro x y
    rw [← toTowerElem_fromTowerElem x, ← toTowerElem_fromTowerElem y, ← toTowerElem_mul,
      fromTowerElem_toTowerElem, fromTowerElem_toTowerElem, fromTowerElem_toTowerElem]
  { toFun := fun x => evalPolyRing φ.ringMap (polyOfVec (fromTowerElem x).val) β
    map_one := by
      have h1 : ∀ t, (polyOfVec (fromTowerElem (1 : AlgElem L.toFinAlgebra)).val).eval t =
          (DensePolynomial.constant (1 : AlgElem F.toFinAlgebra)).eval t := fun t => by
        rw [DensePolynomial.eval_constant]
        have hF1 : fromTowerElem (1 : AlgElem L.toFinAlgebra) = (1 : AlgElem E.toFinAlgebra) := by
          rw [← toTowerElem_one, fromTowerElem_toTowerElem]
        rw [hF1]; change (polyOfVec E.one).eval t = 1
        rw [monogenicFieldExt_one]; unfold polyOfVec; rw [eval_polyOfAscCoeffs]
        calc sumFin (fun i : Fin m.natDegree => (unitVec ⟨0, hDeg⟩) i * t ^ i.val)
            = sumFin (fun i : Fin m.natDegree => if i = ⟨0, hDeg⟩ then (1 : AlgElem F.toFinAlgebra) else 0) := by
              apply sumFin_congr; intro i; rw [unitVec_apply]
              by_cases hi : i = ⟨0, hDeg⟩
              · subst hi; rw [ite_eq_left rfl]; change (1 : AlgElem F.toFinAlgebra) * t ^ 0 = 1
                rw [pow_zero, mul_one]
              · rw [ite_eq_right hi, zero_mul]
          _ = 1 := sumFin_ite_eq ⟨0, hDeg⟩ _
      rw [evalPolyRing_eval_congr hF φ.ringMap β h1, evalPolyRing_constant, φ.ringMap.map_one]
    map_add := fun x y => by
      have hAdd : ∀ t, (polyOfVec (fromTowerElem (x + y)).val).eval t =
          (polyOfVec (fromTowerElem x).val + polyOfVec (fromTowerElem y).val).eval t := fun t => by
        rw [hFromAdd x y, DensePolynomial.eval_add]
        unfold polyOfVec; rw [eval_polyOfAscCoeffs, eval_polyOfAscCoeffs, eval_polyOfAscCoeffs, ← sumFin_add]
        apply sumFin_congr; intro i; rw [AlgElem.add_val, vecAdd_apply]; ring1
      rw [evalPolyRing_eval_congr hF φ.ringMap β hAdd, evalPolyRing_add hF]
    map_mul := fun x y => by
      rw [hFromMul x y, AlgElem.mul_val, monogenicFieldExt_mul, hRem, evalPolyRing_mul hF]
    map_smul := fun q x => by
      have hFSmul : fromTowerElem (AlgElem.smul q x) = AlgElem.smul (AlgElem.scalar q) (fromTowerElem x) := by
        have h1 : AlgElem.smul q x = (towerIncl F E).toFun (AlgElem.scalar q) * x := by
          rw [(towerIncl F E).map_scalar, AlgElem.scalar_mul_eq_smul]
        rw [h1, hFromMul, towerIncl_apply, fromTowerElem_toTowerElem, AlgElem.scalar_mul_eq_smul]
      have hSc : ∀ t, (polyOfVec (fromTowerElem (AlgElem.smul q x)).val).eval t =
          (DensePolynomial.scale (AlgElem.scalar q) (polyOfVec (fromTowerElem x).val)).eval t := fun t => by
        rw [hFSmul, DensePolynomial.eval_scale]
        unfold polyOfVec; rw [eval_polyOfAscCoeffs, eval_polyOfAscCoeffs]
        have hSumMul : ∀ {n : Nat} (c : AlgElem F.toFinAlgebra) (f : Fin n → AlgElem F.toFinAlgebra),
            c * sumFin f = sumFin fun i => c * f i := by
          intro n c
          induction n with
          | zero => intro _; exact mul_zero c
          | succ n ihn => intro f; rw [sumFin_succ, sumFin_succ, mul_add, ihn]
        rw [hSumMul]; apply sumFin_congr; intro i
        rw [AlgElem.smul_val, vecSmul_apply]; ring1
      rw [evalPolyRing_eval_congr hF φ.ringMap β hSc, evalPolyRing_scale hF]
      change φ.toFun (AlgElem.scalar q) * _ = _
      rw [φ.map_scalar, AlgElem.scalar_mul_eq_smul] }

/-- `towerMonogenicHom` restricts to `φ` on the base field `F`. -/
theorem towerMonogenicHom_incl {K : Type*} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) {dF dA : Nat} (F : FinFieldExt K dF)
    (m : DensePolynomial (AlgElem F.toFinAlgebra))
    (hNz : m.isZero = false) (hDeg : 1 ≤ m.natDegree) (hIrred : PolyIrreducible m)
    {A : FinAlgebra K dA} (φ : AlgHom F.toFinAlgebra A)
    (β : AlgElem A) (hRoot : evalPolyRing φ.ringMap m β = 0) (c : AlgElem F.toFinAlgebra) :
    (towerMonogenicHom hK F m hNz hDeg hIrred φ β hRoot).toFun
      ((towerIncl F (monogenicFieldExt (charZero_finFieldExt hK F) m hNz hDeg hIrred)).toFun c) =
      φ.toFun c := by
  let hF := charZero_finFieldExt hK F
  let E := monogenicFieldExt hF m hNz hDeg hIrred
  change evalPolyRing φ.ringMap (polyOfVec (fromTowerElem ((towerIncl F E).toFun c)).val) β = φ.toFun c
  rw [towerIncl_apply, fromTowerElem_toTowerElem]
  have hC : ∀ t, (polyOfVec (AlgElem.scalar (A := E.toFinAlgebra) c).val).eval t =
      (DensePolynomial.constant c).eval t := fun t => by
    rw [DensePolynomial.eval_constant]
    unfold polyOfVec; rw [eval_polyOfAscCoeffs]
    calc sumFin (fun i : Fin m.natDegree => (AlgElem.scalar (A := E.toFinAlgebra) c).val i * t ^ i.val)
        = sumFin (fun i : Fin m.natDegree => if i = ⟨0, hDeg⟩ then c else 0) := by
          apply sumFin_congr; intro i
          change (vecSmul c E.one) i * t ^ i.val = _
          rw [vecSmul_apply, monogenicFieldExt_one, unitVec_apply]
          by_cases hi : i = ⟨0, hDeg⟩
          · subst hi; rw [ite_eq_left rfl, mul_one]; change c * t ^ 0 = c; rw [pow_zero, mul_one]
          · rw [ite_eq_right hi, mul_zero, zero_mul, ite_eq_right hi]
      _ = c := sumFin_ite_eq ⟨0, hDeg⟩ _
  rw [evalPolyRing_eval_congr hF φ.ringMap β hC, evalPolyRing_constant]; rfl

/-- `towerMonogenicHom` sends the adjoined generator `toTowerElem (monogenicGen m)` to `β`. -/
theorem towerMonogenicHom_gen {K : Type*} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) {dF dA : Nat} (F : FinFieldExt K dF)
    (m : DensePolynomial (AlgElem F.toFinAlgebra))
    (hNz : m.isZero = false) (hDeg : 1 ≤ m.natDegree) (hIrred : PolyIrreducible m)
    {A : FinAlgebra K dA} (φ : AlgHom F.toFinAlgebra A)
    (β : AlgElem A) (hRoot : evalPolyRing φ.ringMap m β = 0) :
    (towerMonogenicHom hK F m hNz hDeg hIrred φ β hRoot).toFun
      (toTowerElem (monogenicGen (charZero_finFieldExt hK F) m hNz hDeg hIrred)) = β := by
  let hF := charZero_finFieldExt hK F
  let E := monogenicFieldExt hF m hNz hDeg hIrred
  let α := monogenicGen hF m hNz hDeg hIrred
  change evalPolyRing φ.ringMap (polyOfVec (fromTowerElem (toTowerElem α)).val) β = β
  rw [fromTowerElem_toTowerElem]
  let p := polyOfVec α.val
  let pX : DensePolynomial (AlgElem F.toFinAlgebra) := DensePolynomial.shift 1 (DensePolynomial.constant 1)
  have hDiffRoot : evalPolyAlg (p - pX) α = 0 := by
    rw [evalPolyAlg_sub, monogenic_eq_evalPolyAlg hF m hNz hDeg hIrred α,
      evalPolyAlg_shift, evalPolyAlg_constant, AlgElem.scalar_one, one_mul, pow_one, sub_self]
  let rem := (DensePolynomial.divMod (p - pX) m).remainder
  let q := (DensePolynomial.divMod (p - pX) m).quotient
  have hMCount : m.degreeCount = m.natDegree + 1 :=
    (DensePolynomial.natDegree_add_one_eq_degreeCount hNz).symm
  have hRemDeg : rem.degreeCount ≤ m.natDegree := by
    have hLt := DensePolynomial.divMod_remainder_degreeCount_lt (p - pX) m hNz
    rw [hMCount] at hLt; exact Nat.le_of_lt_succ hLt
  have hRem0 : ∀ t : AlgElem F.toFinAlgebra, rem.eval t = 0 := by
    have hRemEval : evalPolyAlg rem α = 0 := by
      have hNormEq := charZero_normalize_eq_of_eval_eq hF (p := rem + m * q) (q := p - pX) fun t => by
        rw [DensePolynomial.eval_add, DensePolynomial.eval_mul]
        exact DensePolynomial.divMod_eval_equation (p - pX) m t
      have hEq : evalPolyAlg (rem + m * q) α = evalPolyAlg (p - pX) α := by
        rw [← evalPolyAlg_normalize, ← evalPolyAlg_normalize (p - pX), hNormEq]
      rw [evalPolyAlg_add, evalPolyAlg_mul, evalPolyAlg_monogenicGen hF m hNz hDeg hIrred,
        zero_mul, add_zero, hDiffRoot] at hEq
      exact hEq
    have hVec0 : (⟨vecOfPoly m.natDegree rem⟩ : AlgElem E.toFinAlgebra) = 0 := by
      rw [← monogenic_eq_evalPolyAlg hF m hNz hDeg hIrred ⟨vecOfPoly m.natDegree rem⟩]
      have hNormCon := charZero_normalize_eq_of_eval_eq hF
        (p := polyOfVec (vecOfPoly m.natDegree rem)) (q := rem)
        (eval_polyOfVec_vecOfPoly m.natDegree rem hRemDeg)
      rw [← evalPolyAlg_normalize, hNormCon, evalPolyAlg_normalize, hRemEval]
    intro t
    rw [← eval_polyOfVec_vecOfPoly m.natDegree rem hRemDeg t]
    unfold polyOfVec; rw [eval_polyOfAscCoeffs]
    have hZSum : ∀ {n : Nat} (f : Fin n → AlgElem F.toFinAlgebra), (∀ i, f i = 0) → sumFin f = 0 := by
      intro n
      induction n with
      | zero => intro _ _; rfl
      | succ n ihn => intro f hf; rw [sumFin_succ, hf 0, ihn (fun i => f i.succ) (fun i => hf i.succ), add_zero]
    exact hZSum _ fun i => by
      have hi0 := congrArg (fun x : AlgElem E.toFinAlgebra => x.val i) hVec0
      rw [AlgElem.zero_val, vecZero_apply] at hi0
      change (vecOfPoly m.natDegree rem) i * t ^ i.val = 0
      rw [hi0, zero_mul]
  have hPEq : ∀ t : AlgElem F.toFinAlgebra, p.eval t = (pX + m * q).eval t := fun t => by
    have hDiv := DensePolynomial.divMod_eval_equation (p - pX) m t
    rw [hRem0 t, zero_add, DensePolynomial.eval_sub] at hDiv
    rw [DensePolynomial.eval_add, DensePolynomial.eval_mul]
    calc p.eval t = pX.eval t + (p.eval t - pX.eval t) := by ring1
      _ = pX.eval t + m.eval t * q.eval t := by rw [← hDiv]
  rw [evalPolyRing_eval_congr hF φ.ringMap β hPEq, evalPolyRing_add hF, evalPolyRing_mul hF,
    hRoot, zero_mul, add_zero]
  have hEvX : ∀ t : AlgElem F.toFinAlgebra,
      pX.eval t = (⟨[1, 0]⟩ : DensePolynomial (AlgElem F.toFinAlgebra)).eval t :=
    fun t => by
      dsimp only [pX]; rw [DensePolynomial.eval_shift, DensePolynomial.eval_constant, pow_one, one_mul]
      change t = (0 * t + 1) * t + 0; ring1
  rw [evalPolyRing_eval_congr hF φ.ringMap β hEvX]
  change (([1, 0] : List (AlgElem F.toFinAlgebra)).map φ.ringMap.toFun).foldl (fun a c => a * β + c) 0 = β
  rw [List.map_cons, List.map_cons, List.map_nil, φ.ringMap.map_one, φ.ringMap.map_zero]
  change (0 * β + 1) * β + 0 = β; ring1

/-- Uniqueness of `towerMonogenicHom`: two `K`-algebra homomorphisms out of
`towerFieldExt F (monogenicFieldExt m)` that agree on `towerIncl F E` and on
`toTowerElem (monogenicGen m)` are pointwise equal. -/
theorem towerMonogenicHom_ext {K : Type*} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) {dF dA : Nat} (F : FinFieldExt K dF)
    (m : DensePolynomial (AlgElem F.toFinAlgebra))
    (hNz : m.isZero = false) (hDeg : 1 ≤ m.natDegree) (hIrred : PolyIrreducible m)
    {A : FinAlgebra K dA}
    (ψ1 ψ2 : AlgHom (towerFieldExt F (monogenicFieldExt (charZero_finFieldExt hK F) m hNz hDeg hIrred)).toFinAlgebra A)
    (hBase : ∀ c : AlgElem F.toFinAlgebra,
      ψ1.toFun ((towerIncl F _).toFun c) = ψ2.toFun ((towerIncl F _).toFun c))
    (hGen : ψ1.toFun (toTowerElem (monogenicGen (charZero_finFieldExt hK F) m hNz hDeg hIrred)) =
      ψ2.toFun (toTowerElem (monogenicGen (charZero_finFieldExt hK F) m hNz hDeg hIrred)))
    (x : AlgElem (towerFieldExt F (monogenicFieldExt (charZero_finFieldExt hK F) m hNz hDeg hIrred)).toFinAlgebra) :
    ψ1.toFun x = ψ2.toFun x := by
  let hF := charZero_finFieldExt hK F
  let E := monogenicFieldExt hF m hNz hDeg hIrred
  let α := monogenicGen hF m hNz hDeg hIrred
  have hDecomp : x = sumFin fun i : Fin m.natDegree =>
      (towerIncl F E).toFun ((fromTowerElem x).val i) * (toTowerElem α) ^ i.val := by
    have hE := monogenic_eq_evalPolyAlg hF m hNz hDeg hIrred (fromTowerElem x)
    unfold polyOfVec at hE; rw [evalPolyAlg_polyOfAscCoeffs] at hE
    conv_lhs => rw [← toTowerElem_fromTowerElem x, ← hE, toTowerElem_sumFin]
    apply sumFin_congr; intro i
    rw [toTowerElem_mul, towerIncl_apply]
    congr 1
    have hPow : ∀ r : Nat, toTowerElem (α ^ r) = (toTowerElem α) ^ r := by
      intro r
      induction r with
      | zero => rw [pow_zero, pow_zero]; exact toTowerElem_one
      | succ r ihr => rw [pow_succ, pow_succ, toTowerElem_mul, ihr]
    exact hPow i.val
  have hHomPow : ∀ (ψ : AlgHom (towerFieldExt F E).toFinAlgebra A) (u : AlgElem (towerFieldExt F E).toFinAlgebra)
      (r : Nat), ψ.toFun (u ^ r) = (ψ.toFun u) ^ r := by
    intro ψ u r
    induction r with
    | zero => rw [pow_zero, pow_zero]; exact ψ.map_one
    | succ r ihr => rw [pow_succ, pow_succ, ψ.map_mul, ihr]
  have hHomSum : ∀ (ψ : AlgHom (towerFieldExt F E).toFinAlgebra A) {n : Nat}
      (f : Fin n → AlgElem (towerFieldExt F E).toFinAlgebra),
      ψ.toFun (sumFin f) = sumFin fun i => ψ.toFun (f i) := by
    intro ψ n
    induction n with
    | zero => intro _; exact ψ.map_zero
    | succ n ihn => intro f; rw [sumFin_succ, sumFin_succ, ψ.map_add, ihn]
  rw [hDecomp, hHomSum ψ1, hHomSum ψ2]
  apply sumFin_congr; intro i
  rw [ψ1.map_mul, ψ2.map_mul, hHomPow ψ1, hHomPow ψ2, hBase, hGen]

set_option genInjectivity false in
/-- Nominal intermediate state for lifting a `PolyFactorizer K` onto `E : FinFieldExt K d`
by adjoining the `d` basis vectors one at a time. -/
private structure LiftStage {K : Type u} [ExplicitField K] [DecidableEq K]
    {d : Nat} (E : FinFieldExt K d) (k : Nat) where
  dim : Nat
  field : FinFieldExt K dim
  hom : AlgHom field.toFinAlgebra E.toFinAlgebra
  fac : PolyFactorizer (AlgElem field.toFinAlgebra)
  pre : (i : Fin d) → i.val < k → AlgElem field.toFinAlgebra
  pre_spec : ∀ (i : Fin d) (hi : i.val < k), hom.toFun (pre i hi) = AlgElem.basisVec i

/-- Extract an irreducible factor `g` from `fs` satisfying `evalPolyRing φ g β = 0` when
`evalPolyRing φ (factorListProd fs) β = 0` in a field `E`. -/
private def findRootFactor {K : Type u} [ExplicitField K] [DecidableEq K]
    {dF dE : Nat} {F : FinFieldExt K dF} {E : FinFieldExt K dE}
    (hF : CharZeroField (AlgElem F.toFinAlgebra))
    (φ : AlgHom F.toFinAlgebra E.toFinAlgebra) (β : AlgElem E.toFinAlgebra) :
    (fs : List (DensePolynomial (AlgElem F.toFinAlgebra))) →
    evalPolyRing φ.ringMap (factorListProd fs) β = 0 →
    { g : DensePolynomial (AlgElem F.toFinAlgebra) // g ∈ fs ∧ evalPolyRing φ.ringMap g β = 0 }
  | [], h0 =>
      False.elim (by
        have h1 : evalPolyRing φ.ringMap (factorListProd []) β = 1 := by
          change evalPolyRing φ.ringMap (DensePolynomial.constant 1) β = 1
          rw [evalPolyRing_constant, φ.ringMap.map_one]
        rw [h1] at h0; exact E.one_ne_zero (congrArg AlgElem.val h0))
  | g :: gs, h0 =>
      if hg0 : evalPolyRing φ.ringMap g β = 0 then
        ⟨g, List.mem_cons_self, hg0⟩
      else
        have hGs0 : evalPolyRing φ.ringMap (factorListProd gs) β = 0 := by
          change evalPolyRing φ.ringMap (g * factorListProd gs) β = 0 at h0
          rw [evalPolyRing_mul hF] at h0
          exact (field_mul_eq_zero h0).resolve_left hg0
        let ⟨r, hrMem, hr0⟩ := findRootFactor hF φ β gs hGs0
        ⟨r, List.mem_cons_of_mem g hrMem, hr0⟩

/-- **Constructive factorization lift to arbitrary finite field extensions**:
given `facK : PolyFactorizer K` over `CharZeroField K` and any finite field extension
`E : FinFieldExt K d`, constructs an executable `PolyFactorizer (AlgElem E.toFinAlgebra)`. -/
def PolyFactorizer.liftFinFieldExt {K : Type u} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) (facK : PolyFactorizer K) {d : Nat} (E : FinFieldExt K d) :
    PolyFactorizer (AlgElem E.toFinAlgebra) :=
  let mX : DensePolynomial K := ⟨[1, 0]⟩
  have h1Nz : (1 : K) ≠ 0 := one_ne_zero_of_charZero hK
  have hMXNorm : mX.normalize = mX := by
    unfold DensePolynomial.normalize mX
    dsimp only
    change (⟨match decide ((1 : K) = 0) with | true => [0].dropWhile _ | false => [1, 0]⟩ : DensePolynomial K) =
      ⟨[1, 0]⟩
    rw [decide_eq_false_direct h1Nz]
  have hMXNz : mX.isZero = false := by unfold DensePolynomial.isZero; rw [hMXNorm]; rfl
  have hMXDegEq : mX.natDegree = 1 := by
    unfold DensePolynomial.natDegree DensePolynomial.degreeCount; rw [hMXNorm]; rfl
  have hMXDeg : 1 ≤ mX.natDegree := by omega0
  have hMXIrred : PolyIrreducible mX := fun u v huNz hvNz hUV => by
    have hEq := poly_natDegree_of_eval_eq hK fun x => (hUV x).trans (DensePolynomial.eval_mul u v x).symm
    rw [charZero_natDegree_mul huNz hvNz, hMXDegEq] at hEq
    by_cases hu0 : u.natDegree = 0
    · exact Or.inl hu0
    · exact Or.inr (by omega0)
  let F0 := monogenicFieldExt hK mX hMXNz hMXDeg hMXIrred
  have hF0Dim : mX.natDegree = 1 := hMXDegEq
  let idx0 : Fin mX.natDegree := ⟨0, hMXDeg⟩
  have hScalarF0 : ∀ (x : AlgElem F0.toFinAlgebra), AlgElem.scalar (x.val idx0) = x := fun x => by
    apply AlgElem.ext; intro i
    have hi0 : i = idx0 := Fin.ext (by omega0)
    subst hi0
    change (vecSmul (x.val idx0) F0.one) idx0 = x.val idx0
    rw [vecSmul_apply, monogenicFieldExt_one, unitVec_apply, ite_eq_left rfl, mul_one]
  have hValScalarF0 : ∀ c : K, (AlgElem.scalar (A := F0.toFinAlgebra) c).val idx0 = c := fun c => by
    change (vecSmul c F0.one) idx0 = c
    rw [vecSmul_apply, monogenicFieldExt_one, unitVec_apply, ite_eq_left rfl, mul_one]
  let scMap0 : RingMap K (AlgElem F0.toFinAlgebra) := AlgElem.scalarRingMap F0.toFinAlgebra
  let valMap0 : RingMap (AlgElem F0.toFinAlgebra) K :=
    { toFun := fun x => x.val idx0
      map_zero := by rw [AlgElem.zero_val, vecZero_apply]
      map_one := by change F0.one idx0 = 1; rw [monogenicFieldExt_one, unitVec_apply, ite_eq_left rfl]
      map_add := fun a b => by rw [AlgElem.add_val, vecAdd_apply]
      map_neg := fun a => by rw [AlgElem.neg_val, vecNeg_apply]
      map_mul := fun a b => by
        calc (a * b).val idx0
            = (AlgElem.scalar (a.val idx0) * AlgElem.scalar (b.val idx0)).val idx0 := by
                rw [hScalarF0 a, hScalarF0 b]
          _ = (AlgElem.scalar (A := F0.toFinAlgebra) (a.val idx0 * b.val idx0)).val idx0 := by
                rw [AlgElem.scalar_mul]
          _ = a.val idx0 * b.val idx0 := hValScalarF0 _ }
  let hom0 : AlgHom F0.toFinAlgebra E.toFinAlgebra :=
    { toFun := fun x => AlgElem.scalar (valMap0.toFun x)
      map_one := by rw [valMap0.map_one, AlgElem.scalar_one]
      map_add := fun a b => by rw [valMap0.map_add, AlgElem.scalar_add]
      map_mul := fun a b => by rw [valMap0.map_mul, AlgElem.scalar_mul]
      map_smul := fun c a => by
        have hS : valMap0.toFun (AlgElem.smul c a) = c * valMap0.toFun a := by
          change (AlgElem.smul c a).val idx0 = c * a.val idx0
          rw [AlgElem.smul_val, vecSmul_apply]
        rw [hS, AlgElem.scalar_mul, AlgElem.scalar_mul_eq_smul] }
  let fac0 : PolyFactorizer (AlgElem F0.toFinAlgebra) :=
    facK.liftFieldIso scMap0 valMap0 hValScalarF0 hScalarF0
  let buildStage : (k : Nat) → k ≤ d → LiftStage E k :=
    Nat.rec (motive := fun k => k ≤ d → LiftStage E k)
      (fun _ =>
        { dim := mX.natDegree
          field := F0
          hom := hom0
          fac := fac0
          pre := fun _ hi => False.elim (Nat.not_lt_zero _ hi)
          pre_spec := fun _ hi => False.elim (Nat.not_lt_zero _ hi) })
      (fun k rec hk =>
        let st := rec (Nat.le_of_succ_le hk)
        let hF := charZero_finFieldExt hK st.field
        let β : AlgElem E.toFinAlgebra := AlgElem.basisVec ⟨k, hk⟩
        let pAnn := annihilatingPoly E β
        let pF : DensePolynomial (AlgElem st.field.toFinAlgebra) :=
          mapDensePoly (AlgElem.scalar (A := st.field.toFinAlgebra)) pAnn.val
        have hpFNz : pF.isZero = false := by
          have hScInj : ∀ a : K, AlgElem.scalar (A := st.field.toFinAlgebra) a = 0 → a = 0 := fun a ha =>
            st.field.scalar_injective (by rw [AlgElem.scalar_zero]; exact ha)
          unfold DensePolynomial.isZero DensePolynomial.normalize pF mapDensePoly
          dsimp only; rw [dropWhile_map_zero _ AlgElem.scalar_zero hScInj pAnn.val.coeffs]
          have hAnnZ := pAnn.property.1
          unfold DensePolynomial.isZero DensePolynomial.normalize at hAnnZ
          cases hD : pAnn.val.coeffs.dropWhile (fun x => decide (x = 0)) with
          | nil => rw [hD] at hAnnZ; exact Bool.noConfusion hAnnZ
          | cons _ _ => rfl
        let res := st.fac.factor pF hpFNz
        have hPfRoot : evalPolyRing st.hom.ringMap pF β = 0 := by
          change evalPolyRing st.hom.ringMap
            (mapDensePoly (AlgElem.scalarRingMap st.field.toFinAlgebra).toFun pAnn.val) β = 0
          rw [evalPolyRing_mapDensePoly (AlgElem.scalarRingMap st.field.toFinAlgebra) st.hom.ringMap pAnn.val β]
          have hGo : ∀ (cs : List K) (acc : AlgElem E.toFinAlgebra),
              (cs.map (fun c => st.hom.toFun (AlgElem.scalar c))).foldl (fun a c => a * β + c) acc =
                cs.foldl (fun a c => a * β + AlgElem.scalar c) acc := by
            intro cs
            induction cs with
            | nil => intro _; rfl
            | cons c rest ih =>
                intro acc
                rw [List.map_cons]
                change (rest.map _).foldl (fun a b => a * β + b) (acc * β + st.hom.toFun (AlgElem.scalar c)) = _
                rw [st.hom.map_scalar, ih (acc * β + AlgElem.scalar c)]; rfl
          change (pAnn.val.coeffs.map (fun c => st.hom.toFun (AlgElem.scalar c))).foldl (fun a c => a * β + c) 0 = 0
          rw [hGo pAnn.val.coeffs 0]
          exact pAnn.property.2.2
        have hProdRoot : evalPolyRing st.hom.ringMap (factorListProd res.factors) β = 0 := by
          have hEv := evalPolyRing_eval_congr hF st.hom.ringMap β (fun x =>
            (res.eval_eq x).trans (DensePolynomial.eval_scale res.scalar (factorListProd res.factors) x).symm)
          rw [hPfRoot, evalPolyRing_scale hF] at hEv
          have hScNz : st.hom.ringMap.toFun res.scalar ≠ 0 := fun h0 => res.scalar_ne_zero
            (RingMap.injective_of_field st.hom.ringMap (fun h1 => E.one_ne_zero (congrArg AlgElem.val h1))
              (h0.trans st.hom.ringMap.map_zero.symm))
          exact (field_mul_eq_zero hEv.symm).resolve_left hScNz
        let rFac := findRootFactor hF st.hom β res.factors hProdRoot
        let mF := rFac.val
        have hmFNz : mF.isZero = false := res.factors_nonzero mF rFac.property.1
        have hmFDeg : 1 ≤ mF.natDegree := res.factors_pos_deg mF rFac.property.1
        have hmFIrred : PolyIrreducible mF := res.factors_irred mF rFac.property.1
        let M := monogenicFieldExt hF mF hmFNz hmFDeg hmFIrred
        let F' := towerFieldExt st.field M
        let hom' := towerMonogenicHom hK st.field mF hmFNz hmFDeg hmFIrred st.hom β rFac.property.2
        let facM := st.fac.liftMonogenic hF mF hmFNz hmFDeg hmFIrred
        let toT : RingMap (AlgElem M.toFinAlgebra) (AlgElem F'.toFinAlgebra) :=
          { toFun := toTowerElem
            map_zero := toTowerElem_zero
            map_one := toTowerElem_one
            map_add := toTowerElem_add
            map_neg := fun a => by
              have h := toTowerElem_add a (-a)
              rw [add_neg_cancel, toTowerElem_zero] at h
              calc toTowerElem (-a) = toTowerElem a + toTowerElem (-a) - toTowerElem a := by ring1
                _ = 0 - toTowerElem a := by rw [← h]
                _ = -toTowerElem a := by ring1
            map_mul := toTowerElem_mul }
        let fromT : RingMap (AlgElem F'.toFinAlgebra) (AlgElem M.toFinAlgebra) :=
          { toFun := fromTowerElem
            map_zero := by rw [← toTowerElem_zero, fromTowerElem_toTowerElem]
            map_one := by rw [← toTowerElem_one, fromTowerElem_toTowerElem]
            map_add := fun a b => by
              rw [← toTowerElem_fromTowerElem a, ← toTowerElem_fromTowerElem b, ← toTowerElem_add,
                fromTowerElem_toTowerElem, fromTowerElem_toTowerElem, fromTowerElem_toTowerElem]
            map_neg := fun a => by
              let b := -a
              have hAdd : fromTowerElem (a + b) = fromTowerElem a + fromTowerElem b := by
                rw [← toTowerElem_fromTowerElem a, ← toTowerElem_fromTowerElem b, ← toTowerElem_add,
                  fromTowerElem_toTowerElem, fromTowerElem_toTowerElem, fromTowerElem_toTowerElem]
              have hZero : a + b = 0 := add_neg_cancel a
              rw [hZero, ← toTowerElem_zero, fromTowerElem_toTowerElem] at hAdd
              calc fromTowerElem (-a) = fromTowerElem a + fromTowerElem b - fromTowerElem a := by ring1
                _ = 0 - fromTowerElem a := by rw [← hAdd]
                _ = -fromTowerElem a := by ring1
            map_mul := fun a b => by
              rw [← toTowerElem_fromTowerElem a, ← toTowerElem_fromTowerElem b, ← toTowerElem_mul,
                fromTowerElem_toTowerElem, fromTowerElem_toTowerElem, fromTowerElem_toTowerElem] }
        let fac' := facM.liftFieldIso toT fromT fromTowerElem_toTowerElem toTowerElem_fromTowerElem
        { dim := mF.natDegree * st.dim
          field := F'
          hom := hom'
          fac := fac'
          pre := fun i hi =>
            if hlt : i.val < k then (towerIncl st.field M).toFun (st.pre i hlt)
            else toTowerElem (monogenicGen hF mF hmFNz hmFDeg hmFIrred)
          pre_spec := fun i hi => by
            by_cases hlt : i.val < k
            · rw [dite_eq_left hlt]
              exact (towerMonogenicHom_incl hK st.field mF hmFNz hmFDeg hmFIrred st.hom β rFac.property.2 _).trans
                (st.pre_spec i hlt)
            · rw [dite_eq_right hlt]
              have hiEq : i = ⟨k, hk⟩ := Fin.ext (by change i.val = k; omega0)
              rw [hiEq]
              exact towerMonogenicHom_gen hK st.field mF hmFNz hmFDeg hmFIrred st.hom β rFac.property.2 })
  let st := buildStage d (Nat.le_refl d)
  let ψFun : AlgElem E.toFinAlgebra → AlgElem st.field.toFinAlgebra := fun x =>
    sumFin fun i : Fin d => AlgElem.smul (x.val i) (st.pre i i.isLt)
  have hRight : ∀ x : AlgElem E.toFinAlgebra, st.hom.toFun (ψFun x) = x := fun x => by
    have hHomSum : ∀ {n : Nat} (f : Fin n → AlgElem st.field.toFinAlgebra),
        st.hom.toFun (sumFin f) = sumFin fun i => st.hom.toFun (f i) := by
      intro n
      induction n with
      | zero => intro _; exact st.hom.map_zero
      | succ n ihn => intro f; rw [sumFin_succ, sumFin_succ, st.hom.map_add, ihn]
    dsimp only [ψFun]; rw [hHomSum]
    calc sumFin (fun i : Fin d => st.hom.toFun (AlgElem.smul (x.val i) (st.pre i i.isLt)))
        = sumFin (fun i : Fin d => AlgElem.smul (x.val i) (AlgElem.basisVec i)) := by
          apply sumFin_congr; intro i; rw [st.hom.map_smul, st.pre_spec i i.isLt]
      _ = x := (AlgElem.eq_sumFin_basisVec x).symm
  have hHomInj : ∀ a b : AlgElem st.field.toFinAlgebra, st.hom.toFun a = st.hom.toFun b → a = b :=
    fun _ _ hab => RingMap.injective_of_field st.hom.ringMap
      (fun h1 => E.one_ne_zero (congrArg AlgElem.val h1)) hab
  have hLeft : ∀ y : AlgElem st.field.toFinAlgebra, ψFun (st.hom.toFun y) = y := fun y =>
    hHomInj _ _ (hRight (st.hom.toFun y))
  let ψMap : RingMap (AlgElem E.toFinAlgebra) (AlgElem st.field.toFinAlgebra) :=
    { toFun := ψFun
      map_zero := hHomInj _ _ (by rw [hRight 0, st.hom.map_zero])
      map_one := hHomInj _ _ (by rw [hRight 1, st.hom.map_one])
      map_add := fun a b => hHomInj _ _ (by rw [hRight, st.hom.map_add, hRight, hRight])
      map_neg := fun a => hHomInj _ _ (by rw [hRight, st.hom.map_neg, hRight])
      map_mul := fun a b => hHomInj _ _ (by rw [hRight, st.hom.map_mul, hRight, hRight]) }
  st.fac.liftFieldIso st.hom.ringMap ψMap hLeft hRight

end Purelib.Algebra.Galois
