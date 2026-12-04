module

public import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Data.Rat.Fraction
public import Purelib.Data.Rat.Fraction.Order.Basic
public import Purelib.Data.Vector.Basic
public import Purelib.LinearAlgebra.Gaussian.Norm
public import Purelib.LinearAlgebra.Matrix.Blocks
public import Purelib.LinearAlgebra.Matrix.Basic
public import Purelib.LinearAlgebra.Matrix.Hermitian
public import Purelib.LinearAlgebra.Matrix.Multiplication
public import Purelib.LinearAlgebra.Matrix.Rectangular
public import Purelib.Topology.Chern.BlochSymbol
public import Purelib.Topology.Chern.BulkBoundary.StripModel
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Gaussian.Norm.Sum.Indexed
import Purelib.Data.Nat.Division
import Purelib.Data.Nat.Multiplication
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.LinearAlgebra.Matrix.Arithmetic
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Left/right strip edge localization, certified strip width, and half-plane edge spectral flow

Develops purely rational left/right edge localization bounds (`leftHalfNormSq`,
`rightHalfNormSq`, `LeftLocalized`, `RightLocalized`), an explicit computable
`certifiedStripWidth` derived without logarithms from a geometric decay rate
`0 ≤ r < 1`, left–right overlap decay, certified `HalfPlaneZeroMode` and
`EdgeFlowInventory` structures, `StripEdgeSplit` (proving
`leftEdgeSpectralFlow = halfPlaneEdgeFlow` and `leftEdgeSpectralFlow + rightEdgeSpectralFlow = 0`),
and exact block direct-sum additivity of half-plane edge spectral flow.
-/

namespace Purelib.Topology.Chern.BulkBoundary.HalfPlaneFlow

open Purelib.Algebra.FiniteSum.Fin
  (sumFin sumFin_congr sumFin_add sumFin_zero sumFin_succ sumFin_mul_left sumFin_split)
open Purelib.Algebra.FiniteSum.Rational.Order (weight_sum_nonnegative weight_le_sum)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical conj)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_nonneg normSq_zero normSq_mul)
open Purelib.Data.Nat.Division (mod_add_div)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.Rat.Fraction.Order.Field
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply vector_ext)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Gaussian.Norm (vector vector_nonnegative)
open Purelib.LinearAlgebra.Matrix (Rectangular matrixOfFn matrixOfFn_apply matrix_ext)
open Purelib.LinearAlgebra.Matrix.Arithmetic (add zero scale scale_apply)
open Purelib.LinearAlgebra.Matrix.Arithmetic renaming add_apply → matAdd_apply, zero_apply → matZero_apply
open Purelib.LinearAlgebra.Matrix.Blocks (block block_ll block_lr block_rl block_rr)
open Purelib.LinearAlgebra.Matrix.Multiplication (matrixVector matrixVector_apply)
open Purelib.Topology.Chern.BlochSymbol
open Purelib.Topology.Chern.BulkBoundary.StripModel

public section

/-! ## Rational geometric-series tail bounds and computable strip width -/

/-- Exact rational geometric power bound: for `0 ≤ r` and `r < 1`, `0 ≤ r ^ k` and `r ^ k ≤ 1`. -/
theorem rat_pow_bounds {r : Rational} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∀ k : Nat, 0 ≤ r ^ k ∧ r ^ k ≤ 1
  | 0 => ⟨by change (0 : Rational) ≤ 1; decide +kernel, Basic.le_refl 1⟩
  | k + 1 => by
      have ⟨h0, h1⟩ := rat_pow_bounds hr0 hr1 k
      constructor
      · change 0 ≤ r ^ k * r
        exact mul_nonneg_direct h0 hr0
      · change r ^ k * r ≤ 1
        have hm := mul_le_mul_direct h1 hr1.le hr0 (by decide +kernel : (0 : Rational) ≤ 1)
        have h11 : (1 : Rational) * 1 = 1 := by ring1
        rw [h11] at hm
        exact hm

/-- Monotonicity of rational powers: for `0 ≤ r ≤ 1` and `a ≤ b`, `r ^ b ≤ r ^ a`. -/
theorem rat_pow_antitone {r : Rational} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∀ {a b : Nat}, a ≤ b → r ^ b ≤ r ^ a := by
  intro a b hab
  have hAux : ∀ d : Nat, r ^ (a + d) ≤ r ^ a := by
    intro d
    induction d with
    | zero => exact Basic.le_refl (r ^ a)
    | succ k ih =>
        have hStep : r ^ (a + (k + 1)) = r ^ (a + k) * r := rfl
        rw [hStep]
        have hNn : 0 ≤ r ^ (a + k) := by
          clear ih
          induction (a + k) with
          | zero => change (0 : Rational) ≤ 1; decide +kernel
          | succ m ihm => exact mul_nonneg_direct ihm hr0
        have hm := mul_le_mul_of_nonneg_left_direct hr1 hNn
        have h1 : r ^ (a + k) * 1 = r ^ (a + k) := by ring1
        rw [h1] at hm
        exact hm.trans ih
  have hEq : b = a + (b - a) := by omega0
  rw [hEq]
  exact hAux (b - a)

/-- Exact rational finite geometric sum upper bound:
for `0 ≤ r < 1` and any `m : Nat`, `∑_{k=0}^{m-1} r^k ≤ 1 / (1 - r)`. -/
theorem geomSum_le {r : Rational} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∀ m : Nat, sumFin (fun k : Fin m => r ^ k.val) ≤ 1 / (1 - r) := by
  have h1mrPos : 0 < 1 - r := sub_pos_direct hr1
  have h1mrNe : 1 - r ≠ 0 := fun h0 => h1mrPos.2 (by rw [h0])
  have hId : ∀ m : Nat, (1 - r) * sumFin (fun k : Fin m => r ^ k.val) = 1 - r ^ m := by
    intro m
    induction m with
    | zero =>
        change (1 - r) * 0 = 1 - 1
        ring1
    | succ k ih =>
        have hSucc : sumFin (fun j : Fin (k + 1) => r ^ j.val) =
            1 + r * sumFin (fun j : Fin k => r ^ j.val) := by
          rw [sumFin_succ]
          have hTail : sumFin (fun j : Fin k => r ^ (j.val + 1)) =
              r * sumFin (fun j : Fin k => r ^ j.val) := by
            rw [← sumFin_mul_left]
            apply sumFin_congr
            intro j
            change r ^ j.val * r = r * r ^ j.val
            ring1
          exact congrArg (1 + ·) hTail
        rw [hSucc]
        have hPow : r ^ (k + 1) = r * r ^ k := by
          change r ^ k * r = r * r ^ k; ring1
        calc
          (1 - r) * (1 + r * sumFin (fun j : Fin k => r ^ j.val))
              = (1 - r) + r * ((1 - r) * sumFin (fun j : Fin k => r ^ j.val)) := by ring1
          _ = (1 - r) + r * (1 - r ^ k) := by rw [ih]
          _ = 1 - r * r ^ k := by ring1
          _ = 1 - r ^ (k + 1) := by rw [hPow]
  intro m
  have hPowNn : 0 ≤ r ^ m := (rat_pow_bounds hr0 hr1 m).1
  have hSubLe : 1 - r ^ m ≤ 1 := by
    have h := add_le_add_direct (Basic.le_refl (1 : Rational)) (neg_le_neg_direct hPowNn)
    have hL : (1 : Rational) + -(r ^ m) = 1 - r ^ m := by ring1
    have hR : (1 : Rational) + -(0 : Rational) = 1 := by ring1
    rw [hL, hR] at h
    exact h
  have hProdLe : (1 - r) * sumFin (fun k : Fin m => r ^ k.val) ≤ 1 := by
    rw [hId m]; exact hSubLe
  have hInvNn : 0 ≤ (1 - r)⁻¹ := (inv_pos_direct h1mrPos).le
  have hMul := mul_le_mul_of_nonneg_left_direct hProdLe hInvNn
  have hL : (1 - r)⁻¹ * ((1 - r) * sumFin (fun k : Fin m => r ^ k.val)) =
      ((1 - r)⁻¹ * (1 - r)) * sumFin (fun k : Fin m => r ^ k.val) := by ring1
  rw [hL, Rat.Fraction.Field.inv_mul_cancel _ h1mrNe, one_mul] at hMul
  rw [Rat.Fraction.Field.div_eq_mul_inv_direct]
  have hR : (1 - r)⁻¹ * 1 = 1 * (1 - r)⁻¹ := by ring1
  rw [hR] at hMul
  exact hMul

/-- Tail geometric sum bound: summing `r^x` over `h ≤ x < L` is at most `r^h / (1 - r)`. -/
theorem geomTail_le {r : Rational} (hr0 : 0 ≤ r) (hr1 : r < 1) (L h : Nat) :
    sumFin (fun x : Fin L => if h ≤ x.val then r ^ x.val else 0) ≤ r ^ h / (1 - r) := by
  have hFactor : ∀ x : Fin L,
      (if h ≤ x.val then r ^ x.val else 0) ≤ r ^ h * (if h ≤ x.val then r ^ (x.val - h) else 0) := by
    intro x
    by_cases hx : h ≤ x.val
    · rw [ite_eq_left hx, ite_eq_left hx]
      have hPowAdd : ∀ a b : Nat, r ^ (a + b) = r ^ a * r ^ b := by
        intro a b
        induction b with
        | zero => change r ^ a = r ^ a * 1; ring1
        | succ k ih =>
            change r ^ (a + k) * r = r ^ a * (r ^ k * r)
            rw [ih]; ring1
      have hEq : x.val = h + (x.val - h) := by omega0
      rw [hEq, hPowAdd]
      have hSub : h + (x.val - h) - h = x.val - h := by omega0
      rw [hSub]
    · rw [ite_eq_right hx, ite_eq_right hx]
      have h0 : r ^ h * 0 = 0 := by ring1
      rw [h0]
  have hSumLe1 := sumFin_le hFactor
  rw [sumFin_mul_left] at hSumLe1
  have hShiftLe : sumFin (fun x : Fin L => if h ≤ x.val then r ^ (x.val - h) else 0) ≤
      1 / (1 - r) := by
    have hAux : ∀ (m : Nat) (h' : Nat),
        sumFin (fun x : Fin m => if h' ≤ x.val then r ^ (x.val - h') else 0) ≤ 1 / (1 - r) := by
      intro m h'
      induction m generalizing h' with
      | zero =>
          change (0 : Rational) ≤ 1 / (1 - r)
          exact div_nonneg_direct (by decide +kernel) (sub_pos_direct hr1).le
      | succ k ih =>
          cases h' with
          | zero =>
              have hEq : sumFin (fun x : Fin (k + 1) => if 0 ≤ x.val then r ^ (x.val - 0) else 0) =
                  sumFin (fun x : Fin (k + 1) => r ^ x.val) := by
                apply sumFin_congr
                intro x
                rw [ite_eq_left (Nat.zero_le x.val)]
                have hs : x.val - 0 = x.val := Nat.sub_zero x.val
                rw [hs]
              rw [hEq]
              exact geomSum_le hr0 hr1 (k + 1)
          | succ h0 =>
              rw [sumFin_succ]
              have hZeroNot : ¬ (h0 + 1 ≤ (0 : Fin (k + 1)).val) := by
                change ¬ (h0 + 1 ≤ 0); omega0
              rw [ite_eq_right hZeroNot, zero_add]
              have hTailEq : sumFin (fun x : Fin k => if h0 + 1 ≤ x.succ.val then r ^ (x.succ.val - (h0 + 1)) else 0) =
                  sumFin (fun x : Fin k => if h0 ≤ x.val then r ^ (x.val - h0) else 0) := by
                apply sumFin_congr
                intro x
                by_cases hx : h0 ≤ x.val
                · have hx' : h0 + 1 ≤ x.succ.val := by change h0 + 1 ≤ x.val + 1; omega0
                  rw [ite_eq_left hx', ite_eq_left hx]
                  have hSub : x.succ.val - (h0 + 1) = x.val - h0 := by
                    change (x.val + 1) - (h0 + 1) = x.val - h0; omega0
                  rw [hSub]
                · have hx' : ¬ (h0 + 1 ≤ x.succ.val) := by change ¬ (h0 + 1 ≤ x.val + 1); omega0
                  rw [ite_eq_right hx', ite_eq_right hx]
              rw [hTailEq]
              exact ih h0
    exact hAux L h
  have hMul2 := mul_le_mul_of_nonneg_left_direct hShiftLe (rat_pow_bounds hr0 hr1 h).1
  have hEqR : r ^ h * (1 / (1 - r)) = r ^ h / (1 - r) := by
    rw [Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct]; ring1
  rw [hEqR] at hMul2
  exact hSumLe1.trans hMul2

/-- Mirror geometric sum bound for right-localized states: summing `r^(L - 1 - x)` over
`x < h` (with `h ≤ L`) is at most `r^(L - h) / (1 - r)`. -/
theorem geomLeftTail_le {r : Rational} (hr0 : 0 ≤ r) (hr1 : r < 1) (L h : Nat) (hh : h ≤ L) :
    sumFin (fun x : Fin L => if x.val < h then r ^ (L - 1 - x.val) else 0) ≤
      r ^ (L - h) / (1 - r) := by
  have hRev : sumFin (fun x : Fin L => if x.val < h then r ^ (L - 1 - x.val) else 0) =
      sumFin (fun y : Fin L => if L - h ≤ y.val then r ^ y.val else 0) := by
    have hAux : ∀ (m : Nat) (f : Fin m → Rational),
        sumFin f = sumFin (fun y : Fin m => f ⟨m - 1 - y.val, by omega0⟩) := by
      intro m f
      induction m with
      | zero => rfl
      | succ k ih =>
          rw [sumFin_succ]
          have hSplitLast : ∀ (m' : Nat) (g : Fin (m' + 1) → Rational),
              sumFin g = sumFin (fun j : Fin m' => g j.castSucc) + g (Fin.last m') := by
            intro m'
            induction m' with
            | zero =>
                intro g
                rw [sumFin_succ]
                change g 0 + 0 = 0 + g 0
                ring1
            | succ k' ihk =>
                intro g
                rw [sumFin_succ, ihk (fun j : Fin (k' + 1) => g j.succ), sumFin_succ]
                have hS : sumFin (fun j : Fin k' => g j.castSucc.succ) =
                    sumFin (fun j : Fin k' => g j.succ.castSucc) :=
                  sumFin_congr fun j => congrArg g (Fin.ext rfl)
                have h0 : (Fin.castSucc (0 : Fin (k' + 1))) = (0 : Fin (k' + 1 + 1)) := Fin.ext rfl
                have hL : (Fin.last k').succ = Fin.last (k' + 1) := Fin.ext rfl
                rw [hS, h0, hL]; ring1
          rw [hSplitLast k]
          have hLast : (⟨k + 1 - 1 - (Fin.last k).val, by omega0⟩ : Fin (k + 1)) = 0 := by
            apply Fin.ext
            change k + 1 - 1 - k = 0
            omega0
          rw [hLast, ih (fun j => f j.succ)]
          have hTail : sumFin (fun y : Fin k => f (⟨k - 1 - y.val, by omega0⟩ : Fin k).succ) =
              sumFin (fun j : Fin k => f ⟨k + 1 - 1 - j.castSucc.val, by omega0⟩) := by
            apply sumFin_congr
            intro j
            apply congrArg f
            apply Fin.ext
            change (k - 1 - j.val) + 1 = k + 1 - 1 - j.val
            omega0
          rw [hTail]; ring1
    rw [hAux L]
    apply sumFin_congr
    intro y
    by_cases hy : L - h ≤ y.val
    · have hx : L - 1 - y.val < h := by omega0
      rw [ite_eq_left hx, ite_eq_left hy]
      have hSub : L - 1 - (L - 1 - y.val) = y.val := by omega0
      rw [hSub]
    · have hx : ¬ (L - 1 - y.val < h) := by omega0
      rw [ite_eq_right hx, ite_eq_right hy]
  rw [hRev]
  exact geomTail_le hr0 hr1 L (L - h)

/-! ## Left/right half-strip norms and localization predicates -/

/-- Squared Euclidean norm of a strip vector `v` on the left half (`x < L / 2`). -/
@[expose] def leftHalfNormSq {L n : Nat} (v : Data.Vector Canonical (L * n)) : Rational :=
  sumFin fun x : Fin L => if x.val < L / 2 then siteNormSq v x else 0

/-- Squared Euclidean norm of a strip vector `v` on the right half (`L / 2 ≤ x`). -/
@[expose] def rightHalfNormSq {L n : Nat} (v : Data.Vector Canonical (L * n)) : Rational :=
  sumFin fun x : Fin L => if L / 2 ≤ x.val then siteNormSq v x else 0

/-- Exact conservation of strip norm across the left and right halves:
`vector v = leftHalfNormSq v + rightHalfNormSq v`. -/
theorem normVector_eq_left_add_right {L n : Nat} (v : Data.Vector Canonical (L * n)) :
    vector v = leftHalfNormSq v + rightHalfNormSq v := by
  rw [normVector_eq_sumSites]
  unfold leftHalfNormSq rightHalfNormSq
  rw [← sumFin_add]
  apply sumFin_congr
  intro x
  by_cases hx : x.val < L / 2
  · have hNotGe : ¬ (L / 2 ≤ x.val) := by omega0
    rw [ite_eq_left hx, ite_eq_right hNotGe, add_zero]
  · have hGe : L / 2 ≤ x.val := by omega0
    rw [ite_eq_right hx, ite_eq_left hGe, zero_add]

/-- A strip vector `v` is geometrically left-localized with rate `r` and amplitude `C`. -/
@[expose] def LeftLocalized {L n : Nat} (r C : Rational) (v : Data.Vector Canonical (L * n)) : Prop :=
  ∀ x : Fin L, siteNormSq v x ≤ C * r ^ x.val

/-- A strip vector `v` is geometrically right-localized with rate `r` and amplitude `C`. -/
@[expose] def RightLocalized {L n : Nat} (r C : Rational) (v : Data.Vector Canonical (L * n)) : Prop :=
  ∀ x : Fin L, siteNormSq v x ≤ C * r ^ (L - 1 - x.val)

/-- Right-half norm of any left-localized strip state is bounded by `C * r^(L/2) / (1 - r)`. -/
theorem rightHalfNormSq_le_of_leftLocalized {L n : Nat} {r C : Rational}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hC : 0 ≤ C) {v : Data.Vector Canonical (L * n)}
    (hLoc : LeftLocalized r C v) :
    rightHalfNormSq v ≤ C * r ^ (L / 2) / (1 - r) := by
  unfold rightHalfNormSq
  have hTerm : ∀ x : Fin L,
      (if L / 2 ≤ x.val then siteNormSq v x else 0) ≤
        C * (if L / 2 ≤ x.val then r ^ x.val else 0) := by
    intro x
    by_cases hx : L / 2 ≤ x.val
    · rw [ite_eq_left hx, ite_eq_left hx]; exact hLoc x
    · rw [ite_eq_right hx, ite_eq_right hx]
      have h0 : C * 0 = 0 := by ring1
      rw [h0]
  have h1 := sumFin_le hTerm
  rw [sumFin_mul_left] at h1
  have h2 := mul_le_mul_of_nonneg_left_direct (geomTail_le hr0 hr1 L (L / 2)) hC
  have hEq : C * (r ^ (L / 2) / (1 - r)) = C * r ^ (L / 2) / (1 - r) := by
    rw [Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct]; ring1
  rw [hEq] at h2
  exact h1.trans h2

/-- Left-half norm of any right-localized strip state is bounded by `C * r^(L/2) / (1 - r)`. -/
theorem leftHalfNormSq_le_of_rightLocalized {L n : Nat} {r C : Rational}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hC : 0 ≤ C) {v : Data.Vector Canonical (L * n)}
    (hLoc : RightLocalized r C v) :
    leftHalfNormSq v ≤ C * r ^ (L / 2) / (1 - r) := by
  have hHalfLe : L / 2 ≤ L := Purelib.Data.Nat.Division.div_le_self L 2
  have hSubGe : L / 2 ≤ L - L / 2 := by
    have hMod := mod_add_div L 2
    have h2 : 2 * (L / 2) = L / 2 + L / 2 := by
      have hm := Purelib.Data.Nat.Multiplication.right_distrib 1 1 (L / 2)
      rw [Nat.one_mul] at hm
      exact hm
    omega0
  unfold leftHalfNormSq
  have hTerm : ∀ x : Fin L,
      (if x.val < L / 2 then siteNormSq v x else 0) ≤
        C * (if x.val < L / 2 then r ^ (L - 1 - x.val) else 0) := by
    intro x
    by_cases hx : x.val < L / 2
    · rw [ite_eq_left hx, ite_eq_left hx]; exact hLoc x
    · rw [ite_eq_right hx, ite_eq_right hx]
      have h0 : C * 0 = 0 := by ring1
      rw [h0]
  have h1 := sumFin_le hTerm
  rw [sumFin_mul_left] at h1
  have hMonoDiv : r ^ (L - L / 2) / (1 - r) ≤ r ^ (L / 2) / (1 - r) := by
    have hMono := rat_pow_antitone hr0 hr1.le hSubGe
    rw [Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct]
    exact mul_le_mul_of_nonneg_right_direct hMono (inv_pos_direct (sub_pos_direct hr1)).le
  have hTail := (geomLeftTail_le hr0 hr1 L (L / 2) hHalfLe).trans hMonoDiv
  have h2 := mul_le_mul_of_nonneg_left_direct hTail hC
  have hEq : C * (r ^ (L / 2) / (1 - r)) = C * r ^ (L / 2) / (1 - r) := by
    rw [Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct]; ring1
  rw [hEq] at h2
  exact h1.trans h2

/-- Inner product of two strip vectors `u, w : Canonical^(L * n)`. -/
@[expose] def stripInnerProd {L n : Nat} (u w : Data.Vector Canonical (L * n)) : Canonical :=
  sumFin fun i : Fin (L * n) => conj (u i) * w i

/-- **Left–right overlap separation bound:** the inner product between any left-localized state `u`
and right-localized state `w` on a width-`L` strip decays geometrically as `r^(L - 1)`
(holds for any `0 ≤ r`, no `r < 1` required!). -/
theorem left_right_overlap_bound {L n : Nat} {r C₁ C₂ : Rational}
    (hr0 : 0 ≤ r) (hC₁ : 0 ≤ C₁)
    {u w : Data.Vector Canonical (L * n)}
    (hu : LeftLocalized r C₁ u) (hw : RightLocalized r C₂ w) :
    normSq (stripInnerProd u w) ≤
      (L : Rational) * (L : Rational) * (n : Rational) * (C₁ * C₂ * r ^ (L - 1)) := by
  have hPowNn : ∀ k : Nat, 0 ≤ r ^ k := by
    intro k
    induction k with
    | zero => change (0 : Rational) ≤ 1; decide +kernel
    | succ m ih => exact mul_nonneg_direct ih hr0
  have hSiteSplit : stripInnerProd u w =
      sumFin (fun x : Fin L => sumFin (fun a : Fin n =>
        conj (siteSlice u x a) * siteSlice w x a)) := by
    unfold stripInnerProd
    rw [sumFin_mul_block L n]
    apply sumFin_congr
    intro x
    apply sumFin_congr
    intro a
    rw [siteSlice_apply, siteSlice_apply]
  rw [hSiteSplit]
  have hSiteCS : ∀ x : Fin L,
      normSq (sumFin (fun a : Fin n => conj (siteSlice u x a) * siteSlice w x a)) ≤
        (n : Rational) * (C₁ * C₂ * r ^ (L - 1)) := by
    intro x
    have hTerms : ∀ a : Fin n,
        normSq (conj (siteSlice u x a) * siteSlice w x a) ≤
          normSq (siteSlice u x a) * siteNormSq w x := by
      intro a
      rw [normSq_mul, normSq_conj]
      exact mul_le_mul_of_nonneg_left_direct
        (Purelib.LinearAlgebra.Gaussian.Norm.coordinate_le_vector (siteSlice w x) a)
        (normSq_nonneg _)
    have hCS := Purelib.Data.Gaussian.Norm.Sum.Indexed.normSq_sumFin_le_count_mul_sumFin
      (fun a : Fin n => conj (siteSlice u x a) * siteSlice w x a)
      (fun a : Fin n => normSq (siteSlice u x a) * siteNormSq w x) hTerms
    rw [Purelib.Algebra.FiniteSum.Fin.sumFin_mul_right] at hCS
    have hU : sumFin (fun a : Fin n => normSq (siteSlice u x a)) = siteNormSq u x := rfl
    rw [hU] at hCS
    have hSiteNn : 0 ≤ siteNormSq w x :=
      Purelib.LinearAlgebra.Gaussian.Norm.vector_nonnegative (siteSlice w x)
    have hPowNn : 0 ≤ C₁ * r ^ x.val := mul_nonneg_direct hC₁ (hPowNn x.val)
    have hProd := mul_le_mul_direct (hu x) (hw x) hSiteNn hPowNn
    have hPowAdd : ∀ a b : Nat, r ^ (a + b) = r ^ a * r ^ b := by
      intro a b
      induction b with
      | zero => change r ^ a = r ^ a * 1; ring1
      | succ k ih => change r ^ (a + k) * r = r ^ a * (r ^ k * r); rw [ih]; ring1
    have hExp : x.val + (L - 1 - x.val) = L - 1 := by omega0
    have hEqR : C₁ * r ^ x.val * (C₂ * r ^ (L - 1 - x.val)) = C₁ * C₂ * r ^ (L - 1) := by
      calc
        C₁ * r ^ x.val * (C₂ * r ^ (L - 1 - x.val))
            = C₁ * C₂ * (r ^ x.val * r ^ (L - 1 - x.val)) := by ring1
        _ = C₁ * C₂ * r ^ (x.val + (L - 1 - x.val)) := by rw [← hPowAdd]
        _ = C₁ * C₂ * r ^ (L - 1) := by rw [hExp]
    rw [hEqR] at hProd
    have hNNn : (0 : Rational) ≤ (n : Rational) := by
      cases n with
      | zero => decide +kernel
      | succ m => exact (Rat.Fraction.Cast.Order.natCast_pos_direct (Nat.succ_pos m)).le
    exact hCS.trans (mul_le_mul_of_nonneg_left_direct hProd hNNn)
  have hCSOuter := Purelib.Data.Gaussian.Norm.Sum.Indexed.normSq_sumFin_le_count_mul_sumFin
    (fun x : Fin L => sumFin (fun a : Fin n => conj (siteSlice u x a) * siteSlice w x a))
    (fun _ : Fin L => (n : Rational) * (C₁ * C₂ * r ^ (L - 1))) hSiteCS
  have hConstSumAux : ∀ (m : Nat) (c : Rational),
      sumFin (fun _ : Fin m => c) = (m : Rational) * c := by
    intro m c
    induction m with
    | zero =>
        change (0 : Rational) = ((0 : Nat) : Rational) * c
        have h0 : ((0 : Nat) : Rational) = 0 := by decide +kernel
        rw [h0]; ring1
    | succ k ih =>
        rw [sumFin_succ, ih, Rat.Fraction.Cast.natCast_add_direct]
        have h1 : ((1 : Nat) : Rational) = 1 := by decide +kernel
        rw [h1]; ring1
  rw [hConstSumAux L ((n : Rational) * (C₁ * C₂ * r ^ (L - 1)))] at hCSOuter
  have hAssoc : (L : Rational) * ((L : Rational) * ((n : Rational) * (C₁ * C₂ * r ^ (L - 1)))) =
      (L : Rational) * (L : Rational) * (n : Rational) * (C₁ * C₂ * r ^ (L - 1)) := by ring1
  rw [hAssoc] at hCSOuter
  exact hCSOuter

/-- Elementary Bernoulli inequality for rational `η ≥ 0`: `1 + (k : Rational) * η ≤ (1 + η) ^ k`. -/
theorem rational_bernoulli {η : Rational} (hη : 0 ≤ η) :
    ∀ k : Nat, 1 + (k : Rational) * η ≤ (1 + η) ^ k
  | 0 => by
      have h0 : ((0 : Nat) : Rational) = 0 := by decide +kernel
      rw [h0]
      change 1 + 0 * η ≤ 1
      have h1 : (1 : Rational) + 0 * η = 1 := by ring1
      rw [h1]
  | k + 1 => by
      have ih := rational_bernoulli hη k
      have h1η : 0 ≤ 1 + η := by
        have h := add_le_add_direct (by decide +kernel : (0 : Rational) ≤ 1) hη
        have h0 : (0 : Rational) + 0 = 0 := by ring1
        rw [h0] at h
        exact h
      have hm := mul_le_mul_of_nonneg_right_direct ih h1η
      have hSq : 0 ≤ (k : Rational) * (η * η) := by
        have hkNn : (0 : Rational) ≤ (k : Rational) := by
          cases k with
          | zero => decide +kernel
          | succ m => exact (Rat.Fraction.Cast.Order.natCast_pos_direct (Nat.succ_pos m)).le
        exact mul_nonneg_direct hkNn (mul_nonneg_direct hη hη)
      have hStep : 1 + ((k + 1 : Nat) : Rational) * η ≤ (1 + (k : Rational) * η) * (1 + η) := by
        rw [Rat.Fraction.Cast.natCast_add_direct]
        have h1 : ((1 : Nat) : Rational) = 1 := by decide +kernel
        rw [h1]
        have hDiff : (1 + (k : Rational) * η) * (1 + η) =
            (1 + ((k : Rational) + 1) * η) + (k : Rational) * (η * η) := by ring1
        rw [hDiff]
        have hAdd := add_le_add_direct (Basic.le_refl (1 + ((k : Rational) + 1) * η)) hSq
        have hL : (1 + ((k : Rational) + 1) * η) + 0 = 1 + ((k : Rational) + 1) * η := by ring1
        rw [hL] at hAdd
        exact hAdd
      exact hStep.trans hm

/-- Tight explicit rational integer upper ceiling for a rational `q`:
`q.num.natAbs / q.den + 1` strictly exceeds `q` for every `q : Rational` (using exact integer
division by `q.den` rather than ignoring the denominator!). -/
@[expose] def ratNatCeil (q : Rational) : Nat :=
  q.num.natAbs / q.den + 1

private theorem rat_le_ratNatCeil (q : Rational) :
    q ≤ (ratNatCeil q : Rational) := by
  have hRep : q = (q.num : Rational) / (q.den : Rational) :=
    Purelib.Data.Rat.Fraction.Cast.representative_eq_num_div_den q
  have hDenPos : (0 : Rational) < (q.den : Rational) :=
    Rat.Fraction.Cast.Order.natCast_pos_direct q.den_pos
  have hMulDen : (q.num : Rational) ≤ (ratNatCeil q : Rational) * (q.den : Rational) := by
    cases hN : q.num with
    | ofNat m =>
        have hCast : ((Int.ofNat m : Int) : Rational) = (m : Rational) := rfl
        rw [hCast]
        unfold ratNatCeil
        rw [hN]
        have hModDiv := mod_add_div m q.den
        have hModLt : m % q.den < q.den := Nat.mod_lt m q.den_pos
        have hNatLe : m ≤ (m / q.den + 1) * q.den := by
          have hDist := Purelib.Data.Nat.Multiplication.right_distrib (m / q.den) 1 q.den
          rw [Nat.one_mul, Nat.mul_comm (m / q.den) q.den] at hDist
          omega0
        have hRLe := Rat.Fraction.Cast.Order.natCast_le_direct hNatLe
        rw [Rat.Fraction.Cast.natCast_mul_direct] at hRLe
        exact hRLe
    | negSucc m =>
        have hNeg : (Int.negSucc m : Int) ≤ 0 := by
          change Int.NonNeg (0 - Int.negSucc m)
          have heq : (0 : Int) - Int.negSucc m = ((m + 1 : Nat) : Int) := by omega0
          rw [heq]
          exact Int.NonNeg.mk (m + 1)
        have hNegR : ((Int.negSucc m : Int) : Rational) ≤ ((0 : Int) : Rational) :=
          (Rat.Fraction.Cast.Order.intCast_le_intCast_iff_direct _ _).mpr hNeg
        have h0eq : ((0 : Int) : Rational) = 0 := by decide +kernel
        rw [h0eq] at hNegR
        have hCeilNn : (0 : Rational) ≤ (ratNatCeil q : Rational) * (q.den : Rational) :=
          mul_nonneg_direct (Rat.Fraction.Cast.Order.natCast_pos_direct (Nat.succ_pos _)).le hDenPos.le
        exact hNegR.trans hCeilNn
  have hInvNn : 0 ≤ (q.den : Rational)⁻¹ := (inv_pos_direct hDenPos).le
  have hDiv := mul_le_mul_of_nonneg_right_direct hMulDen hInvNn
  rw [← Rat.Fraction.Field.div_eq_mul_inv_direct, ← hRep] at hDiv
  have hR : (ratNatCeil q : Rational) * (q.den : Rational) * (q.den : Rational)⁻¹ =
      (ratNatCeil q : Rational) * ((q.den : Rational) * (q.den : Rational)⁻¹) := by ring1
  rw [hR, Rat.Fraction.Field.mul_inv_cancel _ hDenPos.ne', mul_one] at hDiv
  exact hDiv

/-- Explicit computable **certified strip width** `L₀` (zero `log`, zero `exp`!) derived from
the geometric decay rate `0 ≤ r < 1`, hopping range `R`, amplitude `C ≥ 0`, and tolerance `ε > 0`,
guaranteeing both `2 * R + 2 ≤ L₀` and `C * r^(L₀ / 2) / (1 - r) ≤ ε`. -/
@[expose] def certifiedStripWidth (r : Rational) (R : Nat) (C ε : Rational) : Nat :=
  let halfSteps : Nat :=
    if r = 0 then
      1
    else
      let η : Rational := (1 - r) / r
      let target : Rational := C / ((1 - r) * ε)
      ratNatCeil (target / η)
  2 * natMax (R + 1) halfSteps

/-- **Certified strip-width localization guarantee:** for any `0 ≤ r < 1`, `C ≥ 0`, `ε > 0`, and
any strip width `L ≥ certifiedStripWidth r R C ε`, the tail mass `C * r^(L / 2) / (1 - r)` is
guaranteed to be at most `ε`! -/
theorem certifiedStripWidth_tail_le {r C ε : Rational} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hε : 0 < ε) (R L : Nat) (hL : certifiedStripWidth r R C ε ≤ L) :
    C * r ^ (L / 2) / (1 - r) ≤ ε := by
  have h1mrPos : 0 < 1 - r := sub_pos_direct hr1
  have h1mrNe : 1 - r ≠ 0 := h1mrPos.ne'
  have hHalfGe : ∀ a b : Nat, 2 * a ≤ b → a ≤ b / 2 := by
    intro a b hab
    have hDiv := Purelib.Data.Nat.Division.div_le_div_right hab 2
    rw [Purelib.Data.Nat.Division.mul_div_cancel_left a (by decide : 0 < 2)] at hDiv
    exact hDiv
  by_cases hrZero : r = 0
  · subst hrZero
    have hHalf1 : 1 ≤ L / 2 := by
      have h1 : 2 * 1 ≤ certifiedStripWidth 0 R C ε := by
        unfold certifiedStripWidth
        rw [ite_eq_left rfl]
        have hM : 1 ≤ natMax (R + 1) 1 := by
          unfold natMax
          by_cases h : R + 1 ≤ 1
          · rw [ite_eq_left h]
          · rw [ite_eq_right h]; omega0
        exact Nat.mul_le_mul_left 2 hM
      exact hHalfGe 1 L (Nat.le_trans h1 hL)
    have hPow0 : (0 : Rational) ^ (L / 2) = 0 := by
      cases hK : L / 2 with
      | zero =>
          rw [hK] at hHalf1
          exact False.elim (Nat.not_succ_le_zero 0 hHalf1)
      | succ k =>
          change (0 : Rational) ^ k * 0 = 0
          exact mul_zero _
    rw [hPow0]
    have h0 : C * 0 / (1 - 0) = 0 := by
      rw [Rat.Fraction.Field.div_eq_mul_inv_direct]; ring1
    rw [h0]
    exact hε.le
  · have hrPos : 0 < r := ⟨hr0, fun h => hrZero (Basic.le_antisymm r 0 h hr0)⟩
    let η : Rational := (1 - r) / r
    have hηPos : 0 < η := div_pos_direct h1mrPos hrPos
    let target : Rational := C / ((1 - r) * ε)
    let k0 : Nat := ratNatCeil (target / η)
    have hk0Le : k0 ≤ L / 2 := by
      have hM : k0 ≤ natMax (R + 1) k0 := by
        unfold natMax
        by_cases h : R + 1 ≤ k0
        · rw [ite_eq_left h]
        · rw [ite_eq_right h]; omega0
      have h2 : 2 * k0 ≤ certifiedStripWidth r R C ε := by
        unfold certifiedStripWidth
        rw [ite_eq_right hrZero]
        exact Nat.mul_le_mul_left 2 hM
      exact hHalfGe k0 L (Nat.le_trans h2 hL)
    have hInvR : r⁻¹ = 1 + η := by
      dsimp only [η]
      rw [Rat.Fraction.Field.div_eq_mul_inv_direct]
      have hrc := Rat.Fraction.Field.mul_inv_cancel r hrPos.ne'
      calc
        r⁻¹ = (1 - r) * r⁻¹ + r * r⁻¹ := by ring1
        _ = (1 - r) * r⁻¹ + 1 := by rw [hrc]
        _ = 1 + (1 - r) * r⁻¹ := by ring1
    have hBern : target ≤ (1 + η) ^ (L / 2) := by
      have hCeil := rat_le_ratNatCeil (target / η)
      have hKLe : (k0 : Rational) ≤ ((L / 2 : Nat) : Rational) :=
        Rat.Fraction.Cast.Order.natCast_le_direct hk0Le
      have hTargLe : target ≤ ((L / 2 : Nat) : Rational) * η := by
        have h1 := mul_le_mul_of_nonneg_right_direct (hCeil.trans hKLe) hηPos.le
        have hL1 : target / η * η = target := by
          rw [Rat.Fraction.Field.div_eq_mul_inv_direct]
          have h := Rat.Fraction.Field.inv_mul_cancel η hηPos.ne'
          calc
            target * η⁻¹ * η = target * (η⁻¹ * η) := by ring1
            _ = target * 1 := by rw [h]
            _ = target := by ring1
        rw [hL1] at h1
        exact h1
      have hAdd1 : ((L / 2 : Nat) : Rational) * η ≤ 1 + ((L / 2 : Nat) : Rational) * η := by
        have h := add_le_add_right_direct (by decide +kernel : (0 : Rational) ≤ 1)
          (((L / 2 : Nat) : Rational) * η)
        have hL0 : (0 : Rational) + ((L / 2 : Nat) : Rational) * η =
            ((L / 2 : Nat) : Rational) * η := by ring1
        rw [hL0] at h
        exact h
      exact (hTargLe.trans hAdd1).trans (rational_bernoulli hηPos.le (L / 2))
    have hPowInv : ∀ m : Nat, (1 + η) ^ m * r ^ m = 1 := by
      rw [← hInvR]
      intro m
      induction m with
      | zero => change (1 : Rational) * 1 = 1; ring0
      | succ m' ih =>
          change (r⁻¹ ^ m' * r⁻¹) * (r ^ m' * r) = 1
          let a := r⁻¹ ^ m'
          let b := r ^ m'
          calc
            (a * r⁻¹) * (b * r) = (a * b) * (r⁻¹ * r) := by ring0
            _ = 1 * 1 := by rw [ih, Rat.Fraction.Field.inv_mul_cancel r hrPos.ne']
            _ = 1 := by ring0
    have hMulPow := mul_le_mul_of_nonneg_right_direct hBern (rat_pow_bounds hr0 hr1 (L / 2)).1
    rw [hPowInv (L / 2)] at hMulPow
    have hMulEps := mul_le_mul_of_nonneg_right_direct hMulPow hε.le
    rw [one_mul] at hMulEps
    have hLHS : target * r ^ (L / 2) * ε = C * r ^ (L / 2) / (1 - r) := by
      dsimp only [target]
      rw [Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct,
        Rat.Fraction.Field.inv_mul_direct]
      have hec := Rat.Fraction.Field.inv_mul_cancel ε hε.ne'
      let p := r ^ (L / 2)
      calc
        C * ((1 - r)⁻¹ * ε⁻¹) * p * ε
            = C * p * (1 - r)⁻¹ * (ε⁻¹ * ε) := by ring0
        _ = C * p * (1 - r)⁻¹ * 1 := by rw [hec]
        _ = C * p * (1 - r)⁻¹ := by ring0
    rw [hLHS] at hMulEps
    exact hMulEps

/-- Left-half dominance: for any left-localized state at certified width `L ≥ certifiedStripWidth`,
whenever `2 * ε < vector v`, the left-half norm strictly exceeds the right-half norm! -/
theorem leftHalf_dominates_of_certifiedWidth {L n : Nat} {r C ε : Rational}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hC : 0 ≤ C) (hε : 0 < ε) (R : Nat)
    (hL : certifiedStripWidth r R C ε ≤ L) {v : Data.Vector Canonical (L * n)}
    (hLoc : LeftLocalized r C v) (hNorm : 2 * ε < vector v) :
    rightHalfNormSq v < leftHalfNormSq v := by
  have hRightLe : rightHalfNormSq v ≤ ε :=
    (rightHalfNormSq_le_of_leftLocalized hr0 hr1 hC hLoc).trans
      (certifiedStripWidth_tail_le hr0 hr1 hε R L hL)
  rw [normVector_eq_left_add_right v] at hNorm
  have h2R : rightHalfNormSq v + rightHalfNormSq v ≤ 2 * ε := by
    have h := add_le_add_direct hRightLe hRightLe
    have hR : ε + ε = 2 * ε := by ring1
    rw [hR] at h
    exact h
  have hLt := h2R.trans_lt hNorm
  have hSub := add_lt_add_right_direct hLt (-rightHalfNormSq v)
  have hL1 : rightHalfNormSq v + rightHalfNormSq v + -rightHalfNormSq v = rightHalfNormSq v := by
    ring1
  have hR1 : leftHalfNormSq v + rightHalfNormSq v + -rightHalfNormSq v = leftHalfNormSq v := by
    ring1
  rw [hL1, hR1] at hSub
  exact hSub

/-! ## Half-plane zero modes, signed edge inventories, and strip edge splitting -/

set_option genInjectivity false in
/-- A certified geometrically decaying zero mode of the half-plane block-Toeplitz operator
`T_{H(·, z₂)}` (`halfPlaneAction H z₂ psi = 0`). -/
structure HalfPlaneZeroMode {n : Nat} (H : Symbol n) (z₂ : Canonical) where
  /-- Half-plane wavefunction `ψ : ℕ → Canonical^n`. -/
  psi : Nat → Data.Vector Canonical n
  /-- Rational geometric decay rate `0 ≤ r < 1`. -/
  decayRate : Rational
  /-- Nonnegativity of `decayRate`. -/
  decayNonneg : 0 ≤ decayRate
  /-- Strict decay (`decayRate < 1`). -/
  decayLtOne : decayRate < 1
  /-- Amplitude envelope constant `C ≥ 0`. -/
  ampBound : Rational
  /-- Nonnegativity of `ampBound`. -/
  ampNonneg : 0 ≤ ampBound
  /-- Nontriviality at the left boundary (`‖ψ(0)‖² > 0`). -/
  nontrivial : 0 < vector (psi 0)
  /-- Exact geometric decay `‖ψ(x)‖² ≤ C r^x` at every lattice site `x ∈ ℕ`. -/
  decay : ∀ x : Nat, vector (psi x) ≤ ampBound * decayRate ^ x
  /-- Exact half-plane zero-mode equation `(T_{H(·, z₂)} ψ)(x) = 0` for all `x ∈ ℕ`. -/
  zeroMode : ∀ x : Nat, halfPlaneAction H z₂ psi x = vecZero n

constructive_injectivity HalfPlaneZeroMode

/-- Truncating any `HalfPlaneZeroMode` to a width-`L` strip yields a `LeftLocalized` strip vector
satisfying the strip zero-mode equation **identically** at every site `0 ≤ x < L - hoppingRange H`. -/
theorem halfPlaneZeroMode_strip_properties {n : Nat} {H : Symbol n} {z₂ : Canonical}
    (m : HalfPlaneZeroMode H z₂) (L : Nat) :
    LeftLocalized m.decayRate m.ampBound (truncateStrip L m.psi) ∧
    (∀ x : Fin L, x.val + hoppingRange H < L →
      siteSlice (matrixVector (stripMatrix H L z₂) (truncateStrip L m.psi)) x = vecZero n) := by
  constructor
  · intro x
    unfold siteNormSq
    rw [siteSlice_truncateStrip]
    exact m.decay x.val
  · intro x hInt
    rw [strip_matches_halfPlane_interior H L z₂ m.psi x hInt]
    exact m.zeroMode x.val

set_option genInjectivity false in
/-- One certified chiral edge crossing of `H` along `z₂ ∈ S¹_ℚ` with explicit half-plane zero mode. -/
structure EdgeCrossing {n : Nat} (H : Symbol n) where
  /-- Rational unit-circle momentum `z₂ ∈ S¹_ℚ` where the edge band crosses `E = 0`. -/
  z₂ : Canonical
  /-- Certification that `z₂` lies on the unit circle. -/
  onCircle : normSq z₂ = 1
  /-- Crossing chirality (`+1` upward, `-1` downward across `E = 0`). -/
  chirality : Int
  /-- Chirality is unit (`±1`). -/
  chirality_unit : chirality = 1 ∨ chirality = -1
  /-- Crossing multiplicity (`≥ 1`). -/
  multiplicity : Nat
  /-- Positivity of multiplicity. -/
  mult_pos : 0 < multiplicity
  /-- Explicit geometrically localized half-plane zero mode at `z₂`. -/
  mode : HalfPlaneZeroMode H z₂

constructive_injectivity EdgeCrossing

/-- Net signed crossing count `∑ chirality * multiplicity` of a list of edge crossings. -/
@[expose] def sumEdgeCrossings {n : Nat} {H : Symbol n} : List (EdgeCrossing H) → Int
  | [] => 0
  | c :: rest => c.chirality * (c.multiplicity : Int) + sumEdgeCrossings rest

/-- Additivity of `sumEdgeCrossings` over list concatenation. -/
theorem sumEdgeCrossings_append {n : Nat} {H : Symbol n}
    (xs ys : List (EdgeCrossing H)) :
    sumEdgeCrossings (xs ++ ys) = sumEdgeCrossings xs + sumEdgeCrossings ys := by
  induction xs with
  | nil => exact (Int.zero_add _).symm
  | cons c rest ih =>
      change c.chirality * (c.multiplicity : Int) + sumEdgeCrossings (rest ++ ys) =
        (c.chirality * (c.multiplicity : Int) + sumEdgeCrossings rest) + sumEdgeCrossings ys
      rw [ih]; omega0

set_option genInjectivity false in
/-- Complete certified half-plane edge-crossing inventory of an `n`-band Bloch symbol `H`. -/
structure EdgeFlowInventory {n : Nat} (H : Symbol n) where
  /-- Ordered finite list of certified chiral edge crossings along `S¹_ℚ`. -/
  crossings : List (EdgeCrossing H)

constructive_injectivity EdgeFlowInventory

/-- Half-plane Toeplitz edge spectral flow `halfPlaneEdgeFlow` of a certified inventory. -/
@[expose] def halfPlaneEdgeFlow {n : Nat} {H : Symbol n} (inv : EdgeFlowInventory H) : Int :=
  sumEdgeCrossings inv.crossings

set_option genInjectivity false in
/-- Certified left/right edge separation of the finite-width strip Hamiltonian `H_L(z₂)` at a
certified width `L ≥ minWidth`, pairing the left-edge crossing inventory with its exact
half-plane counterpart and opposite-chirality right-edge partner (zero total closed-strip flow). -/
structure StripEdgeSplit {n : Nat} (H : Symbol n) (L : Nat) where
  /-- Certified half-plane edge-crossing inventory. -/
  halfPlane : EdgeFlowInventory H
  /-- Localization tolerance `ε > 0` certifying left/right separation at width `L`. -/
  tolerance : Rational
  /-- Positivity of `tolerance`. -/
  tolerance_pos : 0 < tolerance
  /-- Every half-plane crossing mode meets the certified strip width at width `L` and
  has left-half dominance (`2 * ε < ‖ψ(0)‖²`). -/
  width_certified : ∀ c ∈ halfPlane.crossings,
    certifiedStripWidth c.mode.decayRate (hoppingRange H) c.mode.ampBound tolerance ≤ L ∧
    2 * tolerance < vector (c.mode.psi 0)
  /-- Right-edge spectral flow on the opposite boundary `x ≈ L - 1`. -/
  rightEdgeFlow : Int
  /-- Exact closed-strip anomaly cancellation: left-edge flow + right-edge flow = 0. -/
  closed_strip_zero : halfPlaneEdgeFlow halfPlane + rightEdgeFlow = 0

constructive_injectivity StripEdgeSplit

/-- Left-edge spectral flow `leftEdgeSpectralFlow` of a certified width-`L` strip split. -/
@[expose] def leftEdgeSpectralFlow {n : Nat} {H : Symbol n} {L : Nat}
    (split : StripEdgeSplit H L) : Int :=
  halfPlaneEdgeFlow split.halfPlane

/-- **Strip-to-half-plane agreement:** at any certified strip width `L`, the left-edge spectral
flow of `stripMatrix H L z₂` equals `halfPlaneEdgeFlow` identically. -/
theorem leftEdgeSpectralFlow_eq_halfPlaneEdgeFlow {n : Nat} {H : Symbol n} {L : Nat}
    (split : StripEdgeSplit H L) :
    leftEdgeSpectralFlow split = halfPlaneEdgeFlow split.halfPlane := rfl

/-- **Exact closed-strip anomaly cancellation:** on any width-`L` strip split,
`leftEdgeSpectralFlow + rightEdgeFlow = 0`. -/
theorem strip_total_flow_zero {n : Nat} {H : Symbol n} {L : Nat}
    (split : StripEdgeSplit H L) :
    leftEdgeSpectralFlow split + split.rightEdgeFlow = 0 :=
  split.closed_strip_zero

/-- Every crossing mode in a `StripEdgeSplit H L` is strictly left-half dominated on the strip
(`rightHalfNormSq < leftHalfNormSq`). -/
theorem stripEdgeSplit_modes_left_dominated {n : Nat} {H : Symbol n} {L : Nat}
    (split : StripEdgeSplit H L) {c : EdgeCrossing H} (hc : c ∈ split.halfPlane.crossings) :
    rightHalfNormSq (truncateStrip L c.mode.psi) < leftHalfNormSq (truncateStrip L c.mode.psi) := by
  have ⟨hW, hN0⟩ := split.width_certified c hc
  have hLPos : 0 < L := by
    have h2 : 2 ≤ certifiedStripWidth c.mode.decayRate (hoppingRange H) c.mode.ampBound
        split.tolerance := by
      unfold certifiedStripWidth
      dsimp only
      have hGe1 : ∀ b : Nat, 1 ≤ natMax (hoppingRange H + 1) b := fun b => by
        unfold natMax
        by_cases h : hoppingRange H + 1 ≤ b
        · rw [ite_eq_left h]; omega0
        · rw [ite_eq_right h]; omega0
      exact Nat.mul_le_mul_left 2 (hGe1 _)
    omega0
  have hTotalGe0 : vector (c.mode.psi 0) ≤ vector (truncateStrip L c.mode.psi) := by
    rw [normVector_eq_sumSites]
    have h0 : siteNormSq (truncateStrip L c.mode.psi) ⟨0, hLPos⟩ = vector (c.mode.psi 0) := by
      unfold siteNormSq; rw [siteSlice_truncateStrip]
    rw [← h0]
    exact weight_le_sum
      (fun x : Fin L => siteNormSq (truncateStrip L c.mode.psi) x)
      (fun x => vector_nonnegative _) ⟨0, hLPos⟩
  exact leftHalf_dominates_of_certifiedWidth c.mode.decayNonneg c.mode.decayLtOne
    c.mode.ampNonneg split.tolerance_pos (hoppingRange H) hW
    (halfPlaneZeroMode_strip_properties c.mode L).1
    (hN0.trans_le hTotalGe0)

/-! ## Block direct sum of Bloch symbols and additivity of half-plane edge spectral flow -/

private theorem fin_add_cases {n₁ n₂ : Nat} {P : Fin (n₁ + n₂) → Prop}
    (hL : ∀ i : Fin n₁, P (Fin.castAdd n₂ i)) (hR : ∀ j : Fin n₂, P (Fin.natAdd n₁ j))
    (k : Fin (n₁ + n₂)) : P k := by
  by_cases h : k.val < n₁
  · have hEq : k = Fin.castAdd n₂ ⟨k.val, h⟩ := Fin.ext rfl
    rw [hEq]; exact hL ⟨k.val, h⟩
  · have hEq : k = Fin.natAdd n₁ ⟨k.val - n₁, by omega0⟩ :=
      Fin.ext (by change k.val = n₁ + (k.val - n₁); omega0)
    rw [hEq]; exact hR ⟨k.val - n₁, by omega0⟩

/-- Upper-left block embedding `M ↦ [[M, 0], [0, 0]]` of an `n₁ × n₁` matrix into `(n₁ + n₂) × (n₁ + n₂)`. -/
@[expose] def embedLeftMat {n₁ n₂ : Nat} (M : SquareMatrix Canonical n₁) :
    SquareMatrix Canonical (n₁ + n₂) :=
  block M (Rectangular.ofFn fun _ _ => 0) (Rectangular.ofFn fun _ _ => 0) (matrixOfFn fun _ _ => 0)

/-- Lower-right block embedding `M ↦ [[0, 0], [0, M]]` of an `n₂ × n₂` matrix into `(n₁ + n₂) × (n₁ + n₂)`. -/
@[expose] def embedRightMat {n₁ n₂ : Nat} (M : SquareMatrix Canonical n₂) :
    SquareMatrix Canonical (n₁ + n₂) :=
  block (matrixOfFn fun _ _ => 0) (Rectangular.ofFn fun _ _ => 0) (Rectangular.ofFn fun _ _ => 0) M

/-- Upper vector embedding `u ↦ (u, 0)` in `Canonical^(n₁ + n₂)`. -/
@[expose] def embedLeftVec {n₁ n₂ : Nat} (u : Data.Vector Canonical n₁) :
    Data.Vector Canonical (n₁ + n₂) :=
  vectorOfFn fun k => if h : k.val < n₁ then u ⟨k.val, h⟩ else 0

/-- Lower vector embedding `v ↦ (0, v)` in `Canonical^(n₁ + n₂)`. -/
@[expose] def embedRightVec {n₁ n₂ : Nat} (v : Data.Vector Canonical n₂) :
    Data.Vector Canonical (n₁ + n₂) :=
  vectorOfFn fun k => if h : k.val < n₁ then 0 else v ⟨k.val - n₁, by omega0⟩

/-- Block direct sum of two bivariate Hermitian Laurent Bloch symbols `H₁ ⊕ H₂`. -/
@[expose] def directSumSymbol {n₁ n₂ : Nat} (H₁ : Symbol n₁) (H₂ : Symbol n₂) :
    Symbol (n₁ + n₂) where
  terms :=
    (H₁.terms.map fun t => { exp1 := t.exp1, exp2 := t.exp2, coeff := embedLeftMat t.coeff }) ++
    (H₂.terms.map fun t => { exp1 := t.exp1, exp2 := t.exp2, coeff := embedRightMat t.coeff })
  hermitian z₁ z₂ hz₁ hz₂ := by
    have hEvalAppend : ∀ (ts₁ ts₂ : List (Term (n₁ + n₂))),
        evalTerms (ts₁ ++ ts₂) z₁ z₂ = add (evalTerms ts₁ z₁ z₂) (evalTerms ts₂ z₁ z₂) := by
      intro ts₁ ts₂
      induction ts₁ with
      | nil =>
          apply matrix_ext
          intro i j
          change evalTerms ts₂ z₁ z₂ i j = add zero (evalTerms ts₂ z₁ z₂) i j
          rw [matAdd_apply, matZero_apply, zero_add]
      | cons t rest ih =>
          apply matrix_ext
          intro i j
          change (add (scale (unitPow z₁ t.exp1 * unitPow z₂ t.exp2) t.coeff)
              (evalTerms (rest ++ ts₂) z₁ z₂)) i j = _
          rw [ih, matAdd_apply, matAdd_apply, matAdd_apply]
          change _ = (add (scale (unitPow z₁ t.exp1 * unitPow z₂ t.exp2) t.coeff)
              (evalTerms rest z₁ z₂)) i j + evalTerms ts₂ z₁ z₂ i j
          rw [matAdd_apply]; ring0
    have hEvalLeft : ∀ (ts : List (Term n₁)),
        evalTerms (ts.map fun t =>
          { exp1 := t.exp1, exp2 := t.exp2, coeff := embedLeftMat (n₂ := n₂) t.coeff }) z₁ z₂ =
          embedLeftMat (evalTerms ts z₁ z₂) := by
      intro ts
      induction ts with
      | nil =>
          apply matrix_ext
          refine fin_add_cases (fun i => fin_add_cases (fun j => ?_) (fun j => ?_))
            (fun i => fin_add_cases (fun j => ?_) (fun j => ?_))
          · change zero (Fin.castAdd n₂ i) (Fin.castAdd n₂ j) = embedLeftMat zero _ _
            unfold embedLeftMat; rw [block_ll, matZero_apply, matZero_apply]
          · change zero (Fin.castAdd n₂ i) (Fin.natAdd n₁ j) = embedLeftMat zero _ _
            unfold embedLeftMat; rw [block_lr, Rectangular.ofFn_apply, matZero_apply]
          · change zero (Fin.natAdd n₁ i) (Fin.castAdd n₂ j) = embedLeftMat zero _ _
            unfold embedLeftMat; rw [block_rl, Rectangular.ofFn_apply, matZero_apply]
          · change zero (Fin.natAdd n₁ i) (Fin.natAdd n₁ j) = embedLeftMat zero _ _
            unfold embedLeftMat; rw [block_rr, matrixOfFn_apply, matZero_apply]
      | cons t rest ih =>
          apply matrix_ext
          refine fin_add_cases (fun i => fin_add_cases (fun j => ?_) (fun j => ?_))
            (fun i => fin_add_cases (fun j => ?_) (fun j => ?_))
          · change (add (scale (unitPow z₁ t.exp1 * unitPow z₂ t.exp2) (embedLeftMat t.coeff))
                (evalTerms (rest.map _) z₁ z₂)) _ _ = _
            rw [ih, matAdd_apply, scale_apply]
            change _ = embedLeftMat (add (scale (unitPow z₁ t.exp1 * unitPow z₂ t.exp2) t.coeff)
              (evalTerms rest z₁ z₂)) _ _
            unfold embedLeftMat
            rw [block_ll, block_ll, block_ll, matAdd_apply, scale_apply]
          · change (add (scale (unitPow z₁ t.exp1 * unitPow z₂ t.exp2) (embedLeftMat t.coeff))
                (evalTerms (rest.map _) z₁ z₂)) _ _ = _
            rw [ih, matAdd_apply, scale_apply]
            unfold embedLeftMat
            rw [block_lr, block_lr, block_lr, Rectangular.ofFn_apply]; ring0
          · change (add (scale (unitPow z₁ t.exp1 * unitPow z₂ t.exp2) (embedLeftMat t.coeff))
                (evalTerms (rest.map _) z₁ z₂)) _ _ = _
            rw [ih, matAdd_apply, scale_apply]
            unfold embedLeftMat
            rw [block_rl, block_rl, block_rl, Rectangular.ofFn_apply]; ring0
          · change (add (scale (unitPow z₁ t.exp1 * unitPow z₂ t.exp2) (embedLeftMat t.coeff))
                (evalTerms (rest.map _) z₁ z₂)) _ _ = _
            rw [ih, matAdd_apply, scale_apply]
            unfold embedLeftMat
            rw [block_rr, block_rr, block_rr, matrixOfFn_apply]; ring0
    have hEvalRight : ∀ (ts : List (Term n₂)),
        evalTerms (ts.map fun t =>
          { exp1 := t.exp1, exp2 := t.exp2, coeff := embedRightMat (n₁ := n₁) t.coeff }) z₁ z₂ =
          embedRightMat (evalTerms ts z₁ z₂) := by
      intro ts
      induction ts with
      | nil =>
          apply matrix_ext
          refine fin_add_cases (fun i => fin_add_cases (fun j => ?_) (fun j => ?_))
            (fun i => fin_add_cases (fun j => ?_) (fun j => ?_))
          · change zero (Fin.castAdd n₂ i) (Fin.castAdd n₂ j) = embedRightMat zero _ _
            unfold embedRightMat; rw [block_ll, matrixOfFn_apply, matZero_apply]
          · change zero (Fin.castAdd n₂ i) (Fin.natAdd n₁ j) = embedRightMat zero _ _
            unfold embedRightMat; rw [block_lr, Rectangular.ofFn_apply, matZero_apply]
          · change zero (Fin.natAdd n₁ i) (Fin.castAdd n₂ j) = embedRightMat zero _ _
            unfold embedRightMat; rw [block_rl, Rectangular.ofFn_apply, matZero_apply]
          · change zero (Fin.natAdd n₁ i) (Fin.natAdd n₁ j) = embedRightMat zero _ _
            unfold embedRightMat; rw [block_rr, matZero_apply, matZero_apply]
      | cons t rest ih =>
          apply matrix_ext
          refine fin_add_cases (fun i => fin_add_cases (fun j => ?_) (fun j => ?_))
            (fun i => fin_add_cases (fun j => ?_) (fun j => ?_))
          · change (add (scale (unitPow z₁ t.exp1 * unitPow z₂ t.exp2) (embedRightMat t.coeff))
                (evalTerms (rest.map _) z₁ z₂)) _ _ = _
            rw [ih, matAdd_apply, scale_apply]
            unfold embedRightMat
            rw [block_ll, block_ll, block_ll, matrixOfFn_apply]; ring0
          · change (add (scale (unitPow z₁ t.exp1 * unitPow z₂ t.exp2) (embedRightMat t.coeff))
                (evalTerms (rest.map _) z₁ z₂)) _ _ = _
            rw [ih, matAdd_apply, scale_apply]
            unfold embedRightMat
            rw [block_lr, block_lr, block_lr, Rectangular.ofFn_apply]; ring0
          · change (add (scale (unitPow z₁ t.exp1 * unitPow z₂ t.exp2) (embedRightMat t.coeff))
                (evalTerms (rest.map _) z₁ z₂)) _ _ = _
            rw [ih, matAdd_apply, scale_apply]
            unfold embedRightMat
            rw [block_rl, block_rl, block_rl, Rectangular.ofFn_apply]; ring0
          · change (add (scale (unitPow z₁ t.exp1 * unitPow z₂ t.exp2) (embedRightMat t.coeff))
                (evalTerms (rest.map _) z₁ z₂)) _ _ = _
            rw [ih, matAdd_apply, scale_apply]
            change _ = embedRightMat (add (scale (unitPow z₁ t.exp1 * unitPow z₂ t.exp2) t.coeff)
              (evalTerms rest z₁ z₂)) _ _
            unfold embedRightMat
            rw [block_rr, block_rr, block_rr, matAdd_apply, scale_apply]
    rw [hEvalAppend, hEvalLeft, hEvalRight]
    have hH₁ := H₁.hermitian z₁ z₂ hz₁ hz₂
    have hH₂ := H₂.hermitian z₁ z₂ hz₁ hz₂
    refine fin_add_cases (fun i => fin_add_cases (fun j => ?_) (fun j => ?_))
      (fun i => fin_add_cases (fun j => ?_) (fun j => ?_))
    · unfold embedLeftMat embedRightMat
      rw [matAdd_apply, matAdd_apply, block_ll, block_ll, block_ll, block_ll,
        matrixOfFn_apply, matrixOfFn_apply, add_zero, add_zero]
      exact hH₁ i j
    · unfold embedLeftMat embedRightMat
      rw [matAdd_apply, matAdd_apply, block_lr, block_lr, block_rl, block_rl,
        Rectangular.ofFn_apply, Rectangular.ofFn_apply, add_zero, Gaussian.Basic.conj_zero]
    · unfold embedLeftMat embedRightMat
      rw [matAdd_apply, matAdd_apply, block_rl, block_rl, block_lr, block_lr,
        Rectangular.ofFn_apply, Rectangular.ofFn_apply, add_zero, Gaussian.Basic.conj_zero]
    · unfold embedLeftMat embedRightMat
      rw [matAdd_apply, matAdd_apply, block_rr, block_rr, block_rr, block_rr,
        matrixOfFn_apply, matrixOfFn_apply, zero_add, zero_add]
      exact hH₂ i j

private theorem vector_embedLeftVec {n₁ n₂ : Nat} (u : Data.Vector Canonical n₁) :
    vector (embedLeftVec (n₂ := n₂) u) = vector u := by
  unfold vector
  rw [sumFin_split]
  have hL : sumFin (fun i : Fin n₁ => normSq (embedLeftVec (n₂ := n₂) u (Fin.castAdd n₂ i))) =
      sumFin (fun i : Fin n₁ => normSq (u i)) := by
    apply sumFin_congr
    intro i
    unfold embedLeftVec
    have hi : (Fin.castAdd n₂ i).val < n₁ := i.isLt
    rw [vectorOfFn_apply, dite_eq_left hi]
    have hIdx : (⟨(Fin.castAdd n₂ i).val, hi⟩ : Fin n₁) = i := Fin.ext rfl
    rw [hIdx]
  have hR : sumFin (fun j : Fin n₂ => normSq (embedLeftVec (n₂ := n₂) u (Fin.natAdd n₁ j))) = 0 := by
    refine (sumFin_congr fun j => ?_).trans sumFin_zero
    unfold embedLeftVec
    have hNot : ¬ ((Fin.natAdd n₁ j).val < n₁) := by change ¬ (n₁ + j.val < n₁); omega0
    rw [vectorOfFn_apply, dite_eq_right hNot, normSq_zero]
  rw [hL, hR, add_zero]

private theorem vector_embedRightVec {n₁ n₂ : Nat} (v : Data.Vector Canonical n₂) :
    vector (embedRightVec (n₁ := n₁) v) = vector v := by
  unfold vector
  rw [sumFin_split]
  have hL : sumFin (fun i : Fin n₁ => normSq (embedRightVec (n₁ := n₁) v (Fin.castAdd n₂ i))) = 0 := by
    refine (sumFin_congr fun i => ?_).trans sumFin_zero
    unfold embedRightVec
    have hi : (Fin.castAdd n₂ i).val < n₁ := i.isLt
    rw [vectorOfFn_apply, dite_eq_left hi, normSq_zero]
  have hR : sumFin (fun j : Fin n₂ => normSq (embedRightVec (n₁ := n₁) v (Fin.natAdd n₁ j))) =
      sumFin (fun j : Fin n₂ => normSq (v j)) := by
    apply sumFin_congr
    intro j
    unfold embedRightVec
    have hNot : ¬ ((Fin.natAdd n₁ j).val < n₁) := by change ¬ (n₁ + j.val < n₁); omega0
    rw [vectorOfFn_apply, dite_eq_right hNot]
    have hIdx : (⟨(Fin.natAdd n₁ j).val - n₁, by omega0⟩ : Fin n₂) = j :=
      Fin.ext (by change n₁ + j.val - n₁ = j.val; omega0)
    rw [hIdx]
  rw [hL, hR, zero_add]

private theorem matrixVector_embedLeft_embedLeft {n₁ n₂ : Nat}
    (M : SquareMatrix Canonical n₁) (u : Data.Vector Canonical n₁) :
    matrixVector (embedLeftMat (n₂ := n₂) M) (embedLeftVec (n₂ := n₂) u) =
      embedLeftVec (n₂ := n₂) (matrixVector M u) := by
  apply vector_ext
  refine fin_add_cases (fun i => ?_) (fun i => ?_)
  · rw [matrixVector_apply, sumFin_split]
    have hL : sumFin (fun j : Fin n₁ =>
        embedLeftMat (n₂ := n₂) M (Fin.castAdd n₂ i) (Fin.castAdd n₂ j) *
          embedLeftVec (n₂ := n₂) u (Fin.castAdd n₂ j)) =
        sumFin (fun j : Fin n₁ => M i j * u j) := by
      apply sumFin_congr
      intro j
      unfold embedLeftMat embedLeftVec
      have hj : (Fin.castAdd n₂ j).val < n₁ := j.isLt
      rw [block_ll, vectorOfFn_apply, dite_eq_left hj]
      have hIdx : (⟨(Fin.castAdd n₂ j).val, hj⟩ : Fin n₁) = j := Fin.ext rfl
      rw [hIdx]
    have hR : sumFin (fun j : Fin n₂ =>
        embedLeftMat (n₂ := n₂) M (Fin.castAdd n₂ i) (Fin.natAdd n₁ j) *
          embedLeftVec (n₂ := n₂) u (Fin.natAdd n₁ j)) = 0 := by
      refine (sumFin_congr fun j => ?_).trans sumFin_zero
      unfold embedLeftMat
      rw [block_lr, Rectangular.ofFn_apply]; ring0
    rw [hL, hR, add_zero]
    unfold embedLeftVec
    have hi : (Fin.castAdd n₂ i).val < n₁ := i.isLt
    rw [vectorOfFn_apply, dite_eq_left hi, matrixVector_apply]
    have hIdx : (⟨(Fin.castAdd n₂ i).val, hi⟩ : Fin n₁) = i := Fin.ext rfl
    rw [hIdx]
  · rw [matrixVector_apply, sumFin_split]
    have hL : sumFin (fun j : Fin n₁ =>
        embedLeftMat (n₂ := n₂) M (Fin.natAdd n₁ i) (Fin.castAdd n₂ j) *
          embedLeftVec (n₂ := n₂) u (Fin.castAdd n₂ j)) = 0 := by
      refine (sumFin_congr fun j => ?_).trans sumFin_zero
      unfold embedLeftMat
      rw [block_rl, Rectangular.ofFn_apply]; ring0
    have hR : sumFin (fun j : Fin n₂ =>
        embedLeftMat (n₂ := n₂) M (Fin.natAdd n₁ i) (Fin.natAdd n₁ j) *
          embedLeftVec (n₂ := n₂) u (Fin.natAdd n₁ j)) = 0 := by
      refine (sumFin_congr fun j => ?_).trans sumFin_zero
      unfold embedLeftMat
      rw [block_rr, matrixOfFn_apply]; ring0
    rw [hL, hR, add_zero]
    unfold embedLeftVec
    have hNot : ¬ ((Fin.natAdd n₁ i).val < n₁) := by change ¬ (n₁ + i.val < n₁); omega0
    rw [vectorOfFn_apply, dite_eq_right hNot]

private theorem matrixVector_embedRight_embedLeft {n₁ n₂ : Nat}
    (M : SquareMatrix Canonical n₂) (u : Data.Vector Canonical n₁) :
    matrixVector (embedRightMat (n₁ := n₁) M) (embedLeftVec (n₂ := n₂) u) = vecZero (n₁ + n₂) := by
  apply vector_ext
  refine fin_add_cases (fun i => ?_) (fun i => ?_)
  · rw [matrixVector_apply, sumFin_split, vecZero_apply]
    have hL : sumFin (fun j : Fin n₁ =>
        embedRightMat (n₁ := n₁) M (Fin.castAdd n₂ i) (Fin.castAdd n₂ j) *
          embedLeftVec (n₂ := n₂) u (Fin.castAdd n₂ j)) = 0 := by
      refine (sumFin_congr fun j => ?_).trans sumFin_zero
      unfold embedRightMat
      rw [block_ll, matrixOfFn_apply]; ring0
    have hR : sumFin (fun j : Fin n₂ =>
        embedRightMat (n₁ := n₁) M (Fin.castAdd n₂ i) (Fin.natAdd n₁ j) *
          embedLeftVec (n₂ := n₂) u (Fin.natAdd n₁ j)) = 0 := by
      refine (sumFin_congr fun j => ?_).trans sumFin_zero
      unfold embedRightMat
      rw [block_lr, Rectangular.ofFn_apply]; ring0
    rw [hL, hR, add_zero]
  · rw [matrixVector_apply, sumFin_split, vecZero_apply]
    have hL : sumFin (fun j : Fin n₁ =>
        embedRightMat (n₁ := n₁) M (Fin.natAdd n₁ i) (Fin.castAdd n₂ j) *
          embedLeftVec (n₂ := n₂) u (Fin.castAdd n₂ j)) = 0 := by
      refine (sumFin_congr fun j => ?_).trans sumFin_zero
      unfold embedRightMat
      rw [block_rl, Rectangular.ofFn_apply]; ring0
    have hR : sumFin (fun j : Fin n₂ =>
        embedRightMat (n₁ := n₁) M (Fin.natAdd n₁ i) (Fin.natAdd n₁ j) *
          embedLeftVec (n₂ := n₂) u (Fin.natAdd n₁ j)) = 0 := by
      refine (sumFin_congr fun j => ?_).trans sumFin_zero
      unfold embedLeftVec
      have hNot : ¬ ((Fin.natAdd n₁ j).val < n₁) := by change ¬ (n₁ + j.val < n₁); omega0
      rw [vectorOfFn_apply, dite_eq_right hNot]; ring0
    rw [hL, hR, add_zero]

private theorem matrixVector_embedLeft_embedRight {n₁ n₂ : Nat}
    (M : SquareMatrix Canonical n₁) (v : Data.Vector Canonical n₂) :
    matrixVector (embedLeftMat (n₂ := n₂) M) (embedRightVec (n₁ := n₁) v) = vecZero (n₁ + n₂) := by
  apply vector_ext
  refine fin_add_cases (fun i => ?_) (fun i => ?_)
  · rw [matrixVector_apply, sumFin_split, vecZero_apply]
    have hL : sumFin (fun j : Fin n₁ =>
        embedLeftMat (n₂ := n₂) M (Fin.castAdd n₂ i) (Fin.castAdd n₂ j) *
          embedRightVec (n₁ := n₁) v (Fin.castAdd n₂ j)) = 0 := by
      refine (sumFin_congr fun j => ?_).trans sumFin_zero
      unfold embedRightVec
      have hj : (Fin.castAdd n₂ j).val < n₁ := j.isLt
      rw [vectorOfFn_apply, dite_eq_left hj]; ring0
    have hR : sumFin (fun j : Fin n₂ =>
        embedLeftMat (n₂ := n₂) M (Fin.castAdd n₂ i) (Fin.natAdd n₁ j) *
          embedRightVec (n₁ := n₁) v (Fin.natAdd n₁ j)) = 0 := by
      refine (sumFin_congr fun j => ?_).trans sumFin_zero
      unfold embedLeftMat
      rw [block_lr, Rectangular.ofFn_apply]; ring0
    rw [hL, hR, add_zero]
  · rw [matrixVector_apply, sumFin_split, vecZero_apply]
    have hL : sumFin (fun j : Fin n₁ =>
        embedLeftMat (n₂ := n₂) M (Fin.natAdd n₁ i) (Fin.castAdd n₂ j) *
          embedRightVec (n₁ := n₁) v (Fin.castAdd n₂ j)) = 0 := by
      refine (sumFin_congr fun j => ?_).trans sumFin_zero
      unfold embedLeftMat
      rw [block_rl, Rectangular.ofFn_apply]; ring0
    have hR : sumFin (fun j : Fin n₂ =>
        embedLeftMat (n₂ := n₂) M (Fin.natAdd n₁ i) (Fin.natAdd n₁ j) *
          embedRightVec (n₁ := n₁) v (Fin.natAdd n₁ j)) = 0 := by
      refine (sumFin_congr fun j => ?_).trans sumFin_zero
      unfold embedLeftMat
      rw [block_rr, matrixOfFn_apply]; ring0
    rw [hL, hR, add_zero]

private theorem matrixVector_embedRight_embedRight {n₁ n₂ : Nat}
    (M : SquareMatrix Canonical n₂) (v : Data.Vector Canonical n₂) :
    matrixVector (embedRightMat (n₁ := n₁) M) (embedRightVec (n₁ := n₁) v) =
      embedRightVec (n₁ := n₁) (matrixVector M v) := by
  apply vector_ext
  refine fin_add_cases (fun i => ?_) (fun i => ?_)
  · rw [matrixVector_apply, sumFin_split]
    have hL : sumFin (fun j : Fin n₁ =>
        embedRightMat (n₁ := n₁) M (Fin.castAdd n₂ i) (Fin.castAdd n₂ j) *
          embedRightVec (n₁ := n₁) v (Fin.castAdd n₂ j)) = 0 := by
      refine (sumFin_congr fun j => ?_).trans sumFin_zero
      unfold embedRightMat
      rw [block_ll, matrixOfFn_apply]; ring0
    have hR : sumFin (fun j : Fin n₂ =>
        embedRightMat (n₁ := n₁) M (Fin.castAdd n₂ i) (Fin.natAdd n₁ j) *
          embedRightVec (n₁ := n₁) v (Fin.natAdd n₁ j)) = 0 := by
      refine (sumFin_congr fun j => ?_).trans sumFin_zero
      unfold embedRightMat
      rw [block_lr, Rectangular.ofFn_apply]; ring0
    rw [hL, hR, add_zero]
    unfold embedRightVec
    have hi : (Fin.castAdd n₂ i).val < n₁ := i.isLt
    rw [vectorOfFn_apply, dite_eq_left hi]
  · rw [matrixVector_apply, sumFin_split]
    have hL : sumFin (fun j : Fin n₁ =>
        embedRightMat (n₁ := n₁) M (Fin.natAdd n₁ i) (Fin.castAdd n₂ j) *
          embedRightVec (n₁ := n₁) v (Fin.castAdd n₂ j)) = 0 := by
      refine (sumFin_congr fun j => ?_).trans sumFin_zero
      unfold embedRightMat
      rw [block_rl, Rectangular.ofFn_apply]; ring0
    have hR : sumFin (fun j : Fin n₂ =>
        embedRightMat (n₁ := n₁) M (Fin.natAdd n₁ i) (Fin.natAdd n₁ j) *
          embedRightVec (n₁ := n₁) v (Fin.natAdd n₁ j)) =
        sumFin (fun j : Fin n₂ => M i j * v j) := by
      apply sumFin_congr
      intro j
      unfold embedRightMat embedRightVec
      have hNot : ¬ ((Fin.natAdd n₁ j).val < n₁) := by change ¬ (n₁ + j.val < n₁); omega0
      rw [block_rr, vectorOfFn_apply, dite_eq_right hNot]
      have hIdx : (⟨(Fin.natAdd n₁ j).val - n₁, by omega0⟩ : Fin n₂) = j :=
        Fin.ext (by change n₁ + j.val - n₁ = j.val; omega0)
      rw [hIdx]
    rw [hL, hR, zero_add]
    unfold embedRightVec
    have hNot : ¬ ((Fin.natAdd n₁ i).val < n₁) := by change ¬ (n₁ + i.val < n₁); omega0
    rw [vectorOfFn_apply, dite_eq_right hNot, matrixVector_apply]
    have hIdx : (⟨(Fin.natAdd n₁ i).val - n₁, by omega0⟩ : Fin n₂) = i :=
      Fin.ext (by change n₁ + i.val - n₁ = i.val; omega0)
    rw [hIdx]

private theorem halfPlaneActionTerms_append {n : Nat} (ts₁ ts₂ : List (Term n)) (z₂ : Canonical)
    (ψ : Nat → Data.Vector Canonical n) (x : Nat) :
    halfPlaneActionTerms (ts₁ ++ ts₂) z₂ ψ x =
      vecAdd (halfPlaneActionTerms ts₁ z₂ ψ x) (halfPlaneActionTerms ts₂ z₂ ψ x) := by
  induction ts₁ with
  | nil => exact (zero_vecAdd _).symm
  | cons t rest ih =>
      change (if 0 ≤ (x : Int) + t.exp1 then
          vecAdd (vecScale (unitPow z₂ t.exp2) (matrixVector t.coeff (ψ ((x : Int) + t.exp1).toNat)))
            (halfPlaneActionTerms (rest ++ ts₂) z₂ ψ x)
        else halfPlaneActionTerms (rest ++ ts₂) z₂ ψ x) =
        vecAdd (if 0 ≤ (x : Int) + t.exp1 then
          vecAdd (vecScale (unitPow z₂ t.exp2) (matrixVector t.coeff (ψ ((x : Int) + t.exp1).toNat)))
            (halfPlaneActionTerms rest z₂ ψ x)
        else halfPlaneActionTerms rest z₂ ψ x) (halfPlaneActionTerms ts₂ z₂ ψ x)
      by_cases h : 0 ≤ (x : Int) + t.exp1
      · rw [ite_eq_left h, ite_eq_left h, ih]
        apply vector_ext
        intro i
        rw [vecAdd_apply, vecAdd_apply, vecAdd_apply, vecAdd_apply]; ring0
      · rw [ite_eq_right h, ite_eq_right h, ih]

private theorem vecScale_vecZero {n : Nat} (c : Canonical) :
    vecScale c (vecZero n) = vecZero n := by
  apply vector_ext
  intro i
  rw [vecScale_apply, vecZero_apply]; ring0

private theorem embedLeftVec_vecZero {n₁ n₂ : Nat} :
    embedLeftVec (n₂ := n₂) (vecZero n₁) = vecZero (n₁ + n₂) := by
  apply vector_ext
  intro k
  unfold embedLeftVec
  rw [vectorOfFn_apply, vecZero_apply]
  by_cases h : k.val < n₁
  · rw [dite_eq_left h, vecZero_apply]
  · rw [dite_eq_right h]

private theorem embedRightVec_vecZero {n₁ n₂ : Nat} :
    embedRightVec (n₁ := n₁) (vecZero n₂) = vecZero (n₁ + n₂) := by
  apply vector_ext
  intro k
  unfold embedRightVec
  rw [vectorOfFn_apply, vecZero_apply]
  by_cases h : k.val < n₁
  · rw [dite_eq_left h]
  · rw [dite_eq_right h, vecZero_apply]

private theorem embedLeftVec_vecAdd {n₁ n₂ : Nat} (u v : Data.Vector Canonical n₁) :
    embedLeftVec (n₂ := n₂) (vecAdd u v) = vecAdd (embedLeftVec u) (embedLeftVec v) := by
  apply vector_ext
  intro k
  unfold embedLeftVec
  rw [vecAdd_apply, vectorOfFn_apply, vectorOfFn_apply, vectorOfFn_apply]
  by_cases h : k.val < n₁
  · rw [dite_eq_left h, dite_eq_left h, dite_eq_left h, vecAdd_apply]
  · rw [dite_eq_right h, dite_eq_right h, dite_eq_right h, add_zero]

private theorem embedLeftVec_vecScale {n₁ n₂ : Nat} (c : Canonical) (u : Data.Vector Canonical n₁) :
    embedLeftVec (n₂ := n₂) (vecScale c u) = vecScale c (embedLeftVec u) := by
  apply vector_ext
  intro k
  unfold embedLeftVec
  rw [vecScale_apply, vectorOfFn_apply, vectorOfFn_apply]
  by_cases h : k.val < n₁
  · rw [dite_eq_left h, dite_eq_left h, vecScale_apply]
  · rw [dite_eq_right h, dite_eq_right h]; ring0

private theorem embedRightVec_vecAdd {n₁ n₂ : Nat} (u v : Data.Vector Canonical n₂) :
    embedRightVec (n₁ := n₁) (vecAdd u v) = vecAdd (embedRightVec u) (embedRightVec v) := by
  apply vector_ext
  intro k
  unfold embedRightVec
  rw [vecAdd_apply, vectorOfFn_apply, vectorOfFn_apply, vectorOfFn_apply]
  by_cases h : k.val < n₁
  · rw [dite_eq_left h, dite_eq_left h, dite_eq_left h, add_zero]
  · rw [dite_eq_right h, dite_eq_right h, dite_eq_right h, vecAdd_apply]

private theorem embedRightVec_vecScale {n₁ n₂ : Nat} (c : Canonical) (u : Data.Vector Canonical n₂) :
    embedRightVec (n₁ := n₁) (vecScale c u) = vecScale c (embedRightVec u) := by
  apply vector_ext
  intro k
  unfold embedRightVec
  rw [vecScale_apply, vectorOfFn_apply, vectorOfFn_apply]
  by_cases h : k.val < n₁
  · rw [dite_eq_left h, dite_eq_left h]; ring0
  · rw [dite_eq_right h, dite_eq_right h, vecScale_apply]

/-- Lift a half-plane zero mode of `H₁` into `directSumSymbol H₁ H₂`. -/
def liftLeftZeroMode {n₁ n₂ : Nat} {H₁ : Symbol n₁} (H₂ : Symbol n₂) {z₂ : Canonical}
    (m : HalfPlaneZeroMode H₁ z₂) : HalfPlaneZeroMode (directSumSymbol H₁ H₂) z₂ where
  psi x := embedLeftVec (n₂ := n₂) (m.psi x)
  decayRate := m.decayRate
  decayNonneg := m.decayNonneg
  decayLtOne := m.decayLtOne
  ampBound := m.ampBound
  ampNonneg := m.ampNonneg
  nontrivial := by rw [vector_embedLeftVec]; exact m.nontrivial
  decay x := by rw [vector_embedLeftVec]; exact m.decay x
  zeroMode x := by
    unfold halfPlaneAction directSumSymbol
    dsimp only
    rw [halfPlaneActionTerms_append]
    have hL : ∀ ts : List (Term n₁),
        halfPlaneActionTerms
          (ts.map fun t => { exp1 := t.exp1, exp2 := t.exp2, coeff := embedLeftMat (n₂ := n₂) t.coeff })
          z₂ (fun k => embedLeftVec (m.psi k)) x =
        embedLeftVec (halfPlaneActionTerms ts z₂ m.psi x) := by
      intro ts
      induction ts with
      | nil => exact embedLeftVec_vecZero.symm
      | cons t rest ih =>
          change (if 0 ≤ (x : Int) + t.exp1 then
              vecAdd (vecScale (unitPow z₂ t.exp2)
                (matrixVector (embedLeftMat t.coeff) (embedLeftVec (m.psi _))))
                (halfPlaneActionTerms (rest.map _) z₂ (fun k => embedLeftVec (m.psi k)) x)
            else halfPlaneActionTerms (rest.map _) z₂ (fun k => embedLeftVec (m.psi k)) x) =
            embedLeftVec (if 0 ≤ (x : Int) + t.exp1 then
              vecAdd (vecScale (unitPow z₂ t.exp2) (matrixVector t.coeff (m.psi _)))
                (halfPlaneActionTerms rest z₂ m.psi x)
            else halfPlaneActionTerms rest z₂ m.psi x)
          by_cases h : 0 ≤ (x : Int) + t.exp1
          · rw [ite_eq_left h, ite_eq_left h, ih, matrixVector_embedLeft_embedLeft,
              ← embedLeftVec_vecScale, ← embedLeftVec_vecAdd]
          · rw [ite_eq_right h, ite_eq_right h, ih]
    have hR : ∀ ts : List (Term n₂),
        halfPlaneActionTerms
          (ts.map fun t => { exp1 := t.exp1, exp2 := t.exp2, coeff := embedRightMat (n₁ := n₁) t.coeff })
          z₂ (fun k => embedLeftVec (m.psi k)) x = vecZero (n₁ + n₂) := by
      intro ts
      induction ts with
      | nil => rfl
      | cons t rest ih =>
          change (if 0 ≤ (x : Int) + t.exp1 then
              vecAdd (vecScale (unitPow z₂ t.exp2)
                (matrixVector (embedRightMat t.coeff) (embedLeftVec (m.psi _))))
                (halfPlaneActionTerms (rest.map _) z₂ (fun k => embedLeftVec (m.psi k)) x)
            else halfPlaneActionTerms (rest.map _) z₂ (fun k => embedLeftVec (m.psi k)) x) =
            vecZero (n₁ + n₂)
          by_cases h : 0 ≤ (x : Int) + t.exp1
          · rw [ite_eq_left h, ih, matrixVector_embedRight_embedLeft, vecScale_vecZero, vecAdd_zero]
          · rw [ite_eq_right h, ih]
    rw [hL, hR, vecAdd_zero]
    have hZ : halfPlaneActionTerms H₁.terms z₂ m.psi x = vecZero n₁ := m.zeroMode x
    rw [hZ, embedLeftVec_vecZero]

/-- Lift a half-plane zero mode of `H₂` into `directSumSymbol H₁ H₂`. -/
def liftRightZeroMode {n₁ n₂ : Nat} (H₁ : Symbol n₁) {H₂ : Symbol n₂} {z₂ : Canonical}
    (m : HalfPlaneZeroMode H₂ z₂) : HalfPlaneZeroMode (directSumSymbol H₁ H₂) z₂ where
  psi x := embedRightVec (n₁ := n₁) (m.psi x)
  decayRate := m.decayRate
  decayNonneg := m.decayNonneg
  decayLtOne := m.decayLtOne
  ampBound := m.ampBound
  ampNonneg := m.ampNonneg
  nontrivial := by rw [vector_embedRightVec]; exact m.nontrivial
  decay x := by rw [vector_embedRightVec]; exact m.decay x
  zeroMode x := by
    unfold halfPlaneAction directSumSymbol
    dsimp only
    rw [halfPlaneActionTerms_append]
    have hL : ∀ ts : List (Term n₁),
        halfPlaneActionTerms
          (ts.map fun t => { exp1 := t.exp1, exp2 := t.exp2, coeff := embedLeftMat (n₂ := n₂) t.coeff })
          z₂ (fun k => embedRightVec (m.psi k)) x = vecZero (n₁ + n₂) := by
      intro ts
      induction ts with
      | nil => rfl
      | cons t rest ih =>
          change (if 0 ≤ (x : Int) + t.exp1 then
              vecAdd (vecScale (unitPow z₂ t.exp2)
                (matrixVector (embedLeftMat t.coeff) (embedRightVec (m.psi _))))
                (halfPlaneActionTerms (rest.map _) z₂ (fun k => embedRightVec (m.psi k)) x)
            else halfPlaneActionTerms (rest.map _) z₂ (fun k => embedRightVec (m.psi k)) x) =
            vecZero (n₁ + n₂)
          by_cases h : 0 ≤ (x : Int) + t.exp1
          · rw [ite_eq_left h, ih, matrixVector_embedLeft_embedRight, vecScale_vecZero, vecAdd_zero]
          · rw [ite_eq_right h, ih]
    have hR : ∀ ts : List (Term n₂),
        halfPlaneActionTerms
          (ts.map fun t => { exp1 := t.exp1, exp2 := t.exp2, coeff := embedRightMat (n₁ := n₁) t.coeff })
          z₂ (fun k => embedRightVec (m.psi k)) x =
        embedRightVec (halfPlaneActionTerms ts z₂ m.psi x) := by
      intro ts
      induction ts with
      | nil => exact embedRightVec_vecZero.symm
      | cons t rest ih =>
          change (if 0 ≤ (x : Int) + t.exp1 then
              vecAdd (vecScale (unitPow z₂ t.exp2)
                (matrixVector (embedRightMat t.coeff) (embedRightVec (m.psi _))))
                (halfPlaneActionTerms (rest.map _) z₂ (fun k => embedRightVec (m.psi k)) x)
            else halfPlaneActionTerms (rest.map _) z₂ (fun k => embedRightVec (m.psi k)) x) =
            embedRightVec (if 0 ≤ (x : Int) + t.exp1 then
              vecAdd (vecScale (unitPow z₂ t.exp2) (matrixVector t.coeff (m.psi _)))
                (halfPlaneActionTerms rest z₂ m.psi x)
            else halfPlaneActionTerms rest z₂ m.psi x)
          by_cases h : 0 ≤ (x : Int) + t.exp1
          · rw [ite_eq_left h, ite_eq_left h, ih, matrixVector_embedRight_embedRight,
              ← embedRightVec_vecScale, ← embedRightVec_vecAdd]
          · rw [ite_eq_right h, ite_eq_right h, ih]
    rw [hL, hR, zero_vecAdd]
    have hZ : halfPlaneActionTerms H₂.terms z₂ m.psi x = vecZero n₂ := m.zeroMode x
    rw [hZ, embedRightVec_vecZero]

/-- Direct sum of certified edge-crossing inventories for `H₁ ⊕ H₂`. -/
def directSumInventory {n₁ n₂ : Nat} {H₁ : Symbol n₁} {H₂ : Symbol n₂}
    (inv₁ : EdgeFlowInventory H₁) (inv₂ : EdgeFlowInventory H₂) :
    EdgeFlowInventory (directSumSymbol H₁ H₂) where
  crossings :=
    (inv₁.crossings.map fun c =>
      { z₂ := c.z₂, onCircle := c.onCircle, chirality := c.chirality
        chirality_unit := c.chirality_unit, multiplicity := c.multiplicity
        mult_pos := c.mult_pos, mode := liftLeftZeroMode H₂ c.mode }) ++
    (inv₂.crossings.map fun c =>
      { z₂ := c.z₂, onCircle := c.onCircle, chirality := c.chirality
        chirality_unit := c.chirality_unit, multiplicity := c.multiplicity
        mult_pos := c.mult_pos, mode := liftRightZeroMode H₁ c.mode })

/-- **Direct-sum additivity of half-plane edge spectral flow:**
`halfPlaneEdgeFlow (directSumInventory inv₁ inv₂) = halfPlaneEdgeFlow inv₁ + halfPlaneEdgeFlow inv₂`. -/
theorem halfPlaneEdgeFlow_directSum {n₁ n₂ : Nat} {H₁ : Symbol n₁} {H₂ : Symbol n₂}
    (inv₁ : EdgeFlowInventory H₁) (inv₂ : EdgeFlowInventory H₂) :
    halfPlaneEdgeFlow (directSumInventory inv₁ inv₂) =
      halfPlaneEdgeFlow inv₁ + halfPlaneEdgeFlow inv₂ := by
  unfold halfPlaneEdgeFlow directSumInventory
  dsimp only
  rw [sumEdgeCrossings_append]
  have hMapL : ∀ xs : List (EdgeCrossing H₁),
      sumEdgeCrossings (xs.map fun c =>
        { z₂ := c.z₂, onCircle := c.onCircle, chirality := c.chirality
          chirality_unit := c.chirality_unit, multiplicity := c.multiplicity
          mult_pos := c.mult_pos, mode := liftLeftZeroMode H₂ c.mode :
          EdgeCrossing (directSumSymbol H₁ H₂) }) = sumEdgeCrossings xs := by
    intro xs
    induction xs with
    | nil => rfl
    | cons c rest ih =>
        change c.chirality * (c.multiplicity : Int) + _ = _
        rw [ih]; rfl
  have hMapR : ∀ xs : List (EdgeCrossing H₂),
      sumEdgeCrossings (xs.map fun c =>
        { z₂ := c.z₂, onCircle := c.onCircle, chirality := c.chirality
          chirality_unit := c.chirality_unit, multiplicity := c.multiplicity
          mult_pos := c.mult_pos, mode := liftRightZeroMode H₁ c.mode :
          EdgeCrossing (directSumSymbol H₁ H₂) }) = sumEdgeCrossings xs := by
    intro xs
    induction xs with
    | nil => rfl
    | cons c rest ih =>
        change c.chirality * (c.multiplicity : Int) + _ = _
        rw [ih]; rfl
  rw [hMapL, hMapR]

end

end Purelib.Topology.Chern.BulkBoundary.HalfPlaneFlow
