module

public import Purelib.LinearAlgebra.SpectralFlow.Computation
public import Purelib.LinearAlgebra.SpectralFlow.Crossings.HigherOrder
public import Purelib.Data.Rat.Rounding.Floor
import Purelib.Data.Rat.Geometric.Depth
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box.Monotonicity
import Purelib.Tactic.Ring
import Purelib.Tactic.QuotientFreeOmega
meta import Purelib.Elab.ConstructiveInjectivity

/-! Constructive termination and sufficiency theorem for executable spectral flow preparation. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow

open Purelib.Data
open Rat.Fraction (Rational)
open Rat.Fraction.Order
open Rat.Fraction.Order.Arithmetic
open Rat.Fraction.Order.Field
open Rat.Rounding.Floor (ceilNat le_natCast_ceilNat_of_nonneg)
open Purelib.Algebra.FiniteSum.Rational.Order (weight_sum_nonnegative)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix.Hermitian
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.LinearAlgebra.Matrix.Determinant
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian
open Purelib.LinearAlgebra.SpectralFlow.Crossings

/-! ## 1. Quantitative contraction bounds and closed-form depth budgets -/

/-- Quotient-free `a ≤ Nat.max a b`. -/
private theorem nat_le_max_left (a b : Nat) : a ≤ Nat.max a b := by
  change a ≤ if a ≤ b then b else a
  by_cases h : a ≤ b
  · rw [ite_eq_left h]; exact h
  · rw [ite_eq_right h]

/-- Quotient-free `b ≤ Nat.max a b`. -/
private theorem nat_le_max_right (a b : Nat) : b ≤ Nat.max a b := by
  change b ≤ if a ≤ b then b else a
  by_cases h : a ≤ b
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]; omega0

/-- Closed-form clear-cut subdivision depth guaranteeing contraction of `width` down to `cellWidth`
under the worst-case cut ratio `(deg + 3) / (deg + 4)`. -/
@[expose] def sufficientSearchDepth (deg : Nat) (width cellWidth : Rational) : Nat :=
  (deg + 3) * ceilNat (width / cellWidth) + 1

/-- Closed-form halving depth guaranteeing `width / 2^d ≤ radius` for join neighborhood refinement. -/
@[expose] def sufficientJoinDepth (width radius : Rational) : Nat :=
  ceilNat (width / radius)

/-- Rational Bernoulli inequality: `1 + d * r ≤ (1 + r)^d` for every rational `0 ≤ r` and `d : Nat`. -/
theorem rat_bernoulli (r : Rational) (rNonneg : 0 ≤ r) :
    ∀ d : Nat, 1 + (d : Rational) * r ≤ (1 + r) ^ d
  | 0 => by
      have hL : (1 : Rational) + ((0 : Nat) : Rational) * r = 1 := by
        change 1 + 0 * r = 1; ring1
      rw [hL, pow_zero]
  | k + 1 => by
      have ih := rat_bernoulli r rNonneg k
      have onePlusRNonneg : (0 : Rational) ≤ 1 + r := by
        have h := add_le_add_direct (by decide : (0 : Rational) ≤ 1) rNonneg
        exact (show (0 : Rational) = 0 + 0 by ring1).trans_le h
      have step := mul_le_mul_of_nonneg_right_direct ih onePlusRNonneg
      have sqNonneg : (0 : Rational) ≤ (k : Rational) * (r * r) :=
        mul_nonneg_direct (Rat.Fraction.Cast.Order.natCast_le_direct (Nat.zero_le k))
          (mul_nonneg_direct rNonneg rNonneg)
      have lowerStep : 1 + ((k + 1 : Nat) : Rational) * r ≤ (1 + (k : Rational) * r) * (1 + r) := by
        have castStep : ((k + 1 : Nat) : Rational) = (k : Rational) + 1 :=
          Rat.Fraction.Cast.natCast_add_direct k 1
        rw [castStep]
        have h := add_le_add_direct (Basic.le_refl (1 + ((k : Rational) + 1) * r)) sqNonneg
        exact (show 1 + ((k : Rational) + 1) * r = (1 + ((k : Rational) + 1) * r) + 0 by ring1).trans_le
          (h.trans_eq (by ring1))
      have powStep : (1 + r) ^ k * (1 + r) = (1 + r) ^ (k + 1) := by rw [pow_succ]
      exact lowerStep.trans (step.trans_eq powStep)

/-- Exponential dominance `d + 1 ≤ 2^d` over `Rational`. -/
theorem rat_two_pow_ge (d : Nat) : ((d + 1 : Nat) : Rational) ≤ (2 : Rational) ^ d := by
  have h := rat_bernoulli 1 (by decide : (0 : Rational) ≤ 1) d
  have h2 : (1 : Rational) + 1 = 2 := by decide
  rw [h2, mul_one] at h
  have castStep : ((d + 1 : Nat) : Rational) = 1 + (d : Rational) :=
    (Rat.Fraction.Cast.natCast_add_direct d 1).trans (by ring1)
  rw [castStep]
  exact h

/-- Power monotonicity for a rational contraction factor `0 ≤ q ≤ 1`: larger exponent yields smaller value. -/
theorem rat_pow_antitone {q : Rational} (qNonneg : 0 ≤ q) (qLeOne : q ≤ 1) :
    ∀ {a b : Nat}, a ≤ b → q ^ b ≤ q ^ a
  | a, b, hLe => by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hLe
      induction k with
      | zero => rw [Nat.add_zero]
      | succ m ih =>
          have hStep : q ^ (a + (m + 1)) = q ^ (a + m) * q := by
            have eqIdx : a + (m + 1) = (a + m) + 1 := by omega0
            rw [eqIdx, pow_succ]
          rw [hStep]
          have powNonneg : 0 ≤ q ^ (a + m) := pow_nonneg_direct qNonneg (a + m)
          have h1 := mul_le_mul_of_nonneg_left_direct qLeOne powNonneg
          rw [mul_one] at h1
          exact h1.trans (ih (Nat.le_add_right a m))

/-- Quantitative contraction bound for `sufficientSearchDepth`: for any `d ≥ sufficientSearchDepth deg width cellWidth`,
`((deg + 3) / (deg + 4))^d * width ≤ cellWidth`. -/
theorem contraction_le_of_sufficientSearchDepth (deg : Nat) {width cellWidth : Rational}
    (wNonneg : 0 ≤ width) (cPos : 0 < cellWidth) {d : Nat}
    (hd : sufficientSearchDepth deg width cellWidth ≤ d) :
    (((deg + 3 : Nat) : Rational) / ((deg + 4 : Nat) : Rational)) ^ d * width ≤ cellWidth := by
  let a : Rational := ((deg + 3 : Nat) : Rational)
  let b : Rational := ((deg + 4 : Nat) : Rational)
  have aPos : 0 < a := Rat.Fraction.Cast.Order.natCast_pos_direct (Nat.zero_lt_succ _)
  have bPos : 0 < b := Rat.Fraction.Cast.Order.natCast_pos_direct (Nat.zero_lt_succ _)
  have aLeB : a ≤ b := (Rat.Fraction.Cast.Order.natCast_lt_direct (by omega0 : deg + 3 < deg + 4)).le
  let q : Rational := a / b
  have qPos : 0 < q := div_pos_direct aPos bPos
  have qLeOne : q ≤ 1 := by
    unfold q
    rw [Rat.Fraction.Field.div_eq_mul_inv_direct]
    have h := mul_le_mul_of_nonneg_right_direct aLeB (inv_pos_direct bPos).le
    rw [Rat.Fraction.Field.mul_inv_cancel b bPos.ne.symm] at h
    exact h
  let d0 := sufficientSearchDepth deg width cellWidth
  have mono : q ^ d ≤ q ^ d0 := rat_pow_antitone qPos.le qLeOne hd
  have stepMono : q ^ d * width ≤ q ^ d0 * width := mul_le_mul_of_nonneg_right_direct mono wNonneg
  -- Lower bound `(b / a)^d0 = (1 + 1/a)^d0 ≥ 1 + d0 / a ≥ width / cellWidth`
  have rNonneg : 0 ≤ a⁻¹ := (inv_pos_direct aPos).le
  have bern := rat_bernoulli a⁻¹ rNonneg d0
  have onePlusEq : 1 + a⁻¹ = b / a := by
    have bEq : b = a + 1 := by
      unfold a b
      exact Rat.Fraction.Cast.natCast_add_direct (deg + 3) 1
    rw [bEq, Rat.Fraction.Field.div_eq_mul_inv_direct]
    calc
      1 + a⁻¹ = a * a⁻¹ + 1 * a⁻¹ := by rw [Rat.Fraction.Field.mul_inv_cancel a aPos.ne.symm, one_mul]
      _ = (a + 1) * a⁻¹ := by ring1
  rw [onePlusEq] at bern
  have ratioNonneg : 0 ≤ width / cellWidth :=
    mul_nonneg_direct wNonneg (inv_pos_direct cPos).le |>.trans_eq (Rat.Fraction.Field.div_eq_mul_inv_direct _ _).symm
  have ceilGe : width / cellWidth ≤ ((ceilNat (width / cellWidth) : Nat) : Rational) :=
    le_natCast_ceilNat_of_nonneg ratioNonneg
  have d0Ge : ((ceilNat (width / cellWidth) : Nat) : Rational) ≤ (d0 : Rational) * a⁻¹ := by
    have hProd : ((deg + 3 : Nat) : Rational) * ((ceilNat (width / cellWidth) : Nat) : Rational) ≤ (d0 : Rational) := by
      unfold d0 sufficientSearchDepth
      have hNat : (deg + 3) * ceilNat (width / cellWidth) < (deg + 3) * ceilNat (width / cellWidth) + 1 :=
        Nat.lt_succ_self _
      have hCast := (Rat.Fraction.Cast.Order.natCast_lt_direct hNat).le
      have hMul : (((deg + 3) * ceilNat (width / cellWidth) : Nat) : Rational) =
          ((deg + 3 : Nat) : Rational) * ((ceilNat (width / cellWidth) : Nat) : Rational) :=
        Rat.Fraction.Cast.natCast_mul_direct (deg + 3) (ceilNat (width / cellWidth))
      rw [← hMul]
      exact hCast
    have hMul := mul_le_mul_of_nonneg_right_direct hProd rNonneg
    have hL : a * ((ceilNat (width / cellWidth) : Nat) : Rational) * a⁻¹ =
        ((ceilNat (width / cellWidth) : Nat) : Rational) := by
      calc
        a * ((ceilNat (width / cellWidth) : Nat) : Rational) * a⁻¹ =
            ((ceilNat (width / cellWidth) : Nat) : Rational) * (a * a⁻¹) := by ring1
        _ = ((ceilNat (width / cellWidth) : Nat) : Rational) * 1 := by
            rw [Rat.Fraction.Field.mul_inv_cancel a aPos.ne.symm]
        _ = ((ceilNat (width / cellWidth) : Nat) : Rational) := mul_one _
    change a * ((ceilNat (width / cellWidth) : Nat) : Rational) * a⁻¹ ≤ _ at hMul
    rw [hL] at hMul
    exact hMul
  have invLower : width / cellWidth ≤ (b / a) ^ d0 := by
    have h1 : (d0 : Rational) * a⁻¹ ≤ 1 + (d0 : Rational) * a⁻¹ := by
      have h := add_le_add_direct (by decide : (0 : Rational) ≤ 1) (Basic.le_refl ((d0 : Rational) * a⁻¹))
      rwa [zero_add] at h
    exact ceilGe.trans (d0Ge.trans (h1.trans bern))
  -- Multiply both sides of `width / cellWidth ≤ (b / a)^d0` by `q^d0 * cellWidth`
  have prodOne : ∀ k : Nat, q ^ k * (b / a) ^ k = 1 := by
    intro k
    induction k with
    | zero => rw [pow_zero, pow_zero, mul_one]
    | succ m ih =>
        rw [pow_succ, pow_succ]
        have baseOne : q * (b / a) = 1 := by
          unfold q
          rw [Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct]
          calc
            a * b⁻¹ * (b * a⁻¹) = (a * a⁻¹) * (b⁻¹ * b) := by ring1
            _ = 1 * 1 := by
                rw [Rat.Fraction.Field.mul_inv_cancel a aPos.ne.symm,
                  Rat.Fraction.Field.inv_mul_cancel b bPos.ne.symm]
            _ = 1 := mul_one 1
        calc
          q ^ m * q * ((b / a) ^ m * (b / a)) = (q ^ m * (b / a) ^ m) * (q * (b / a)) := by ring1
          _ = 1 * 1 := by rw [ih, baseOne]
          _ = 1 := mul_one 1
  have factorNonneg : 0 ≤ q ^ d0 * cellWidth := mul_nonneg_direct (pow_nonneg_direct qPos.le d0) cPos.le
  have scaled := mul_le_mul_of_nonneg_left_direct invLower factorNonneg
  have lhsEq : q ^ d0 * cellWidth * (width / cellWidth) = q ^ d0 * width := by
    rw [Rat.Fraction.Field.div_eq_mul_inv_direct]
    calc
      q ^ d0 * cellWidth * (width * cellWidth⁻¹) = q ^ d0 * width * (cellWidth * cellWidth⁻¹) := by ring1
      _ = q ^ d0 * width * 1 := by rw [Rat.Fraction.Field.mul_inv_cancel cellWidth cPos.ne.symm]
      _ = q ^ d0 * width := mul_one _
  have rhsEq : q ^ d0 * cellWidth * (b / a) ^ d0 = cellWidth := by
    calc
      q ^ d0 * cellWidth * (b / a) ^ d0 = (q ^ d0 * (b / a) ^ d0) * cellWidth := by ring1
      _ = 1 * cellWidth := by rw [prodOne d0]
      _ = cellWidth := one_mul _
  rw [lhsEq, rhsEq] at scaled
  exact stepMono.trans scaled

/-- Quantitative halving bound for `sufficientJoinDepth`: for any `d ≥ sufficientJoinDepth width radius`,
`width / 2^d ≤ radius`. -/
theorem halving_le_of_sufficientJoinDepth {width radius : Rational}
    (wNonneg : 0 ≤ width) (rPos : 0 < radius) {d : Nat}
    (hd : sufficientJoinDepth width radius ≤ d) :
    width / (2 : Rational) ^ d ≤ radius := by
  have ratioNonneg : 0 ≤ width / radius :=
    mul_nonneg_direct wNonneg (inv_pos_direct rPos).le |>.trans_eq (Rat.Fraction.Field.div_eq_mul_inv_direct _ _).symm
  have ceilGe : width / radius ≤ ((ceilNat (width / radius) : Nat) : Rational) :=
    le_natCast_ceilNat_of_nonneg ratioNonneg
  have dGe : ((ceilNat (width / radius) : Nat) : Rational) ≤ ((d + 1 : Nat) : Rational) :=
    (Rat.Fraction.Cast.Order.natCast_lt_direct (by unfold sufficientJoinDepth at hd; omega0)).le
  have powGe : width / radius ≤ (2 : Rational) ^ d :=
    ceilGe.trans (dGe.trans (rat_two_pow_ge d))
  have powPos : (0 : Rational) < (2 : Rational) ^ d := pow_pos_direct (by decide : (0 : Rational) < 2) d
  have invPowPos : (0 : Rational) < ((2 : Rational) ^ d)⁻¹ := inv_pos_direct powPos
  have h1 := mul_le_mul_of_nonneg_right_direct powGe (mul_nonneg_direct rPos.le invPowPos.le)
  have lhsEq : width / radius * (radius * ((2 : Rational) ^ d)⁻¹) = width / (2 : Rational) ^ d := by
    rw [Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct]
    calc
      width * radius⁻¹ * (radius * ((2 : Rational) ^ d)⁻¹) =
          width * (radius⁻¹ * radius) * ((2 : Rational) ^ d)⁻¹ := by ring1
      _ = width * 1 * ((2 : Rational) ^ d)⁻¹ := by rw [Rat.Fraction.Field.inv_mul_cancel radius rPos.ne.symm]
      _ = width * ((2 : Rational) ^ d)⁻¹ := by ring1
  have rhsEq : (2 : Rational) ^ d * (radius * ((2 : Rational) ^ d)⁻¹) = radius := by
    calc
      (2 : Rational) ^ d * (radius * ((2 : Rational) ^ d)⁻¹) =
          radius * ((2 : Rational) ^ d * ((2 : Rational) ^ d)⁻¹) := by ring1
      _ = radius * 1 := by rw [Rat.Fraction.Field.mul_inv_cancel _ powPos.ne.symm]
      _ = radius := mul_one _
  rw [lhsEq, rhsEq] at h1
  exact h1

/-- Both subintervals produced by `findClearCut` for a nonzero polynomial shrink by at most `(deg + 3) / (deg + 4)`. -/
theorem findClearCut_shrinks (detPoly : Poly) (nonzero : detPoly.isZero = false)
    (lower upper : Rational) (lt : lower < upper) :
    ∃ res : {mid : Rational // lower < mid ∧ mid < upper ∧ detPoly.eval ⟨mid, 0⟩ ≠ 0},
      findClearCut detPoly lower upper lt = some res ∧
      res.1 - lower ≤
        (((detPoly.natDegree + 3 : Nat) : Rational) / ((detPoly.natDegree + 4 : Nat) : Rational)) *
          (upper - lower) ∧
      upper - res.1 ≤
        (((detPoly.natDegree + 3 : Nat) : Rational) / ((detPoly.natDegree + 4 : Nat) : Rational)) *
          (upper - lower) := by
  obtain ⟨res, hCut, hLow, hHigh⟩ := findClearCut_eq_some_of_nonzero detPoly nonzero lower upper lt
  have diffPos : 0 < upper - lower := sub_pos_direct lt
  let d4 : Rational := ((detPoly.natDegree + 4 : Nat) : Rational)
  let d3 : Rational := ((detPoly.natDegree + 3 : Nat) : Rational)
  have d4Pos : 0 < d4 := Rat.Fraction.Cast.Order.natCast_pos_direct (Nat.zero_lt_succ _)
  have d4Eq : d3 + 1 = d4 := by
    unfold d3 d4
    exact (Rat.Fraction.Cast.natCast_add_direct (detPoly.natDegree + 3) 1).symm
  have halfLeRatio : (1 : Rational) / 2 ≤ d3 / d4 := by
    have hNat : 2 ≤ detPoly.natDegree + 2 := by omega0
    have hMul : d4 ≤ 2 * d3 := by
      have hC : ((detPoly.natDegree + 4 : Nat) : Rational) ≤ ((2 * (detPoly.natDegree + 3) : Nat) : Rational) :=
        Rat.Fraction.Cast.Order.natCast_le_direct (by omega0)
      have hPush : ((2 * (detPoly.natDegree + 3) : Nat) : Rational) = 2 * d3 := by
        unfold d3
        exact Rat.Fraction.Cast.natCast_mul_direct 2 (detPoly.natDegree + 3)
      rw [hPush] at hC
      exact hC
    have twoPos : (0 : Rational) < 2 := by decide
    have hScaled := mul_le_mul_of_nonneg_right_direct hMul
      (mul_nonneg_direct (inv_pos_direct twoPos).le (inv_pos_direct d4Pos).le)
    have hL : d4 * ((2 : Rational)⁻¹ * d4⁻¹) = (1 : Rational) / 2 := by
      rw [Rat.Fraction.Field.div_eq_mul_inv_direct]
      calc
        d4 * ((2 : Rational)⁻¹ * d4⁻¹) = (d4 * d4⁻¹) * (2 : Rational)⁻¹ := by ring1
        _ = 1 * (2 : Rational)⁻¹ := by rw [Rat.Fraction.Field.mul_inv_cancel d4 d4Pos.ne.symm]
    have hR : 2 * d3 * ((2 : Rational)⁻¹ * d4⁻¹) = d3 / d4 := by
      rw [Rat.Fraction.Field.div_eq_mul_inv_direct]
      calc
        2 * d3 * ((2 : Rational)⁻¹ * d4⁻¹) = (2 * (2 : Rational)⁻¹) * (d3 * d4⁻¹) := by ring1
        _ = 1 * (d3 * d4⁻¹) := by rw [Rat.Fraction.Field.mul_inv_cancel 2 twoPos.ne.symm]
        _ = d3 * d4⁻¹ := one_mul _
    rw [hL, hR] at hScaled
    exact hScaled
  have leftShrink : res.1 - lower ≤ (d3 / d4) * (upper - lower) := by
    have h1 : res.1 - lower ≤ (upper - lower) / 2 := by
      have h := add_le_add_direct hHigh (Basic.le_refl (-lower))
      exact (show res.1 - lower = res.1 + -lower by ring1).trans_le (h.trans_eq (by ring1))
    have h2 : (upper - lower) / 2 = ((1 : Rational) / 2) * (upper - lower) := by
      rw [Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct]; ring1
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right_direct halfLeRatio diffPos.le)
  have rightShrink : upper - res.1 ≤ (d3 / d4) * (upper - lower) := by
    have hNeg := neg_le_neg_direct hLow
    have h1 := add_le_add_direct (Basic.le_refl upper) hNeg
    have h2 : upper - res.1 ≤ (upper - lower) - (upper - lower) / d4 :=
      (show upper - res.1 = upper + -res.1 by ring1).trans_le (h1.trans_eq (by ring1))
    have hEq : (upper - lower) - (upper - lower) / d4 = (d3 / d4) * (upper - lower) := by
      rw [Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct]
      calc
        (upper - lower) - (upper - lower) * d4⁻¹ = (upper - lower) * (1 - d4⁻¹) := by ring1
        _ = (upper - lower) * (d4 * d4⁻¹ - 1 * d4⁻¹) := by
            rw [Rat.Fraction.Field.mul_inv_cancel d4 d4Pos.ne.symm, one_mul]
        _ = (upper - lower) * ((d4 - 1) * d4⁻¹) := by ring1
        _ = (d3 * d4⁻¹) * (upper - lower) := by rw [← d4Eq]; ring1
    rw [hEq] at h2
    exact h2
  exact ⟨res, hCut, leftShrink, rightShrink⟩

/-! ## 2. Explicit finite regularity witnesses for pieces, joins, and paths -/

/-- Helper: an `EndpointClear` certificate at `t` directly implies `det(H(t)) ≠ 0`. -/
theorem determinant_ne_zero_of_endpointClear {n : Nat} {piece : RawPiece n}
    {hermitian : CoefficientHermitian piece} (t : Rational)
    (clear : Diagonalization.EndpointClear (piece.prepareAt hermitian t).diagonalization) :
    Laplace.scalarDeterminant n (piece.eval t) ≠ 0 := by
  have hClear := endpointClear_outcome_eq (piece.prepareAt hermitian t) clear
  have zeroBound : piece.variationSlope (parameterBox t t (Basic.le_refl t)) * (t - t) ^ 2 <
      clear.inverse.inertiaRadiusSq := by
    have h0 : piece.variationSlope (parameterBox t t (Basic.le_refl t)) * (t - t) ^ 2 = 0 := by ring1
    rw [h0]
    exact clear.inverse.inertiaRadiusSq_pos (piece.eval_hermitian hermitian t)
  let cert : IntervalClearance piece hermitian t t (Basic.le_refl t) :=
    .direct (Basic.le_refl t) t ⟨Basic.le_refl t, Basic.le_refl t⟩ (piece.prepareAt hermitian t)
      clear hClear zeroBound
  exact cert.determinant_ne_zero_at t ⟨Basic.le_refl t, Basic.le_refl t⟩

set_option genInjectivity false in
/-- Explicit finite transversality and local-resolution witness for one Hermitian polynomial piece at a
fixed `clearanceBudget`.

Retains the piece's nonzero determinant proof, positive resolution width `cellWidth > 0`, absence of
nontransverse obstructions across all subintervals, and the finite local resolution guarantee that every
subinterval of width `≤ cellWidth` with clear endpoints is certified either directly as gap-clear or as a
single transverse crossing cell. -/
structure TransversePieceWitness {n : Nat} (clearanceBudget : Nat)
    (piece : RawPiece n) (hermitian : CoefficientHermitian piece) where
  /-- The determinant polynomial of `piece` is not identically zero. -/
  detNonzero : piece.determinant.isZero = false
  /-- Positive resolution width below which every clear-endpoint subinterval resolves locally. -/
  cellWidth : Rational
  /-- Positivity of `cellWidth`. -/
  cellWidth_pos : 0 < cellWidth
  /-- No subinterval of `piece` produces a nontransverse obstruction. -/
  noObstruction : ∀ (l u : Rational) (ord : l ≤ u),
    piece.start ≤ l → u ≤ piece.stop →
    ∀ sL sU sOrd sIn f obs,
      tryFactorsOnInterval piece hermitian l u ord clearanceBudget
        (extractRealSquarefreeFactors piece.determinant) ≠ .obstructed sL sU sOrd sIn f obs
  /-- Every clear-endpoint subinterval of width `≤ cellWidth` resolves in one local step (either
  directly gap-clear or via `tryFactorsOnInterval`). -/
  localResolution : ∀ (l u : Rational) (ord : l ≤ u),
    piece.start ≤ l → u ≤ piece.stop → u - l ≤ cellWidth →
    Laplace.scalarDeterminant n (piece.eval l) ≠ 0 →
    Laplace.scalarDeterminant n (piece.eval u) ≠ 0 →
    (∃ cert, certifyIntervalClearance piece hermitian 0 l u ord = .certified cert) ∨
    (∃ seg, tryFactorsOnInterval piece hermitian l u ord clearanceBudget
      (extractRealSquarefreeFactors piece.determinant) = .certified seg)

constructive_injectivity TransversePieceWitness

namespace TransversePieceWitness

/-- Computable sufficient subdivision depth for this piece. -/
@[expose] def requiredSearchDepth {n : Nat} {clearanceBudget : Nat}
    {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    (w : TransversePieceWitness clearanceBudget piece hermitian) : Nat :=
  sufficientSearchDepth piece.determinant.natDegree (piece.stop - piece.start) w.cellWidth

/-- Core inductive resolution proof: `resolvePieceSegment` certifies `[l, u]` whenever
`((deg + 3) / (deg + 4))^depth * (u - l) ≤ w.cellWidth`. -/
theorem resolve_of_contraction {n : Nat} {clearanceBudget : Nat}
    {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    (w : TransversePieceWitness clearanceBudget piece hermitian) :
    ∀ (depth : Nat) (l u : Rational) (ord : l ≤ u),
      piece.start ≤ l → u ≤ piece.stop →
      Laplace.scalarDeterminant n (piece.eval l) ≠ 0 →
      Laplace.scalarDeterminant n (piece.eval u) ≠ 0 →
      (((piece.determinant.natDegree + 3 : Nat) : Rational) /
        ((piece.determinant.natDegree + 4 : Nat) : Rational)) ^ depth * (u - l) ≤ w.cellWidth →
      ∃ seg : PieceSegment piece hermitian l u ord,
        resolvePieceSegment piece hermitian piece.determinant
          (extractRealSquarefreeFactors piece.determinant) clearanceBudget depth l u ord = .certified seg
  | 0, l, u, ord, lGe, uLe, lClear, uClear, hWidth => by
      rw [pow_zero, one_mul] at hWidth
      rcases w.localResolution l u ord lGe uLe hWidth lClear uClear with ⟨cert, hC⟩ | ⟨seg, hF⟩
      · exact ⟨.clear ord cert, resolvePieceSegment_eq_certified_of_clear0 piece hermitian
          piece.determinant (extractRealSquarefreeFactors piece.determinant) clearanceBudget 0 l u ord cert hC⟩
      · exact match hC0 : certifyIntervalClearance piece hermitian 0 l u ord with
          | .certified cert =>
              ⟨.clear ord cert, resolvePieceSegment_eq_certified_of_clear0 piece hermitian
                piece.determinant (extractRealSquarefreeFactors piece.determinant) clearanceBudget 0 l u ord cert hC0⟩
          | .singular _ _ _ _ _ _ =>
              ⟨seg, resolvePieceSegment_eq_certified_of_factors piece hermitian
                piece.determinant (extractRealSquarefreeFactors piece.determinant) clearanceBudget 0 l u ord
                (fun _ h => by rw [hC0] at h; cases h) seg hF⟩
          | .inconclusive _ _ =>
              ⟨seg, resolvePieceSegment_eq_certified_of_factors piece hermitian
                piece.determinant (extractRealSquarefreeFactors piece.determinant) clearanceBudget 0 l u ord
                (fun _ h => by rw [hC0] at h; cases h) seg hF⟩
  | nextDepth + 1, l, u, ord, lGe, uLe, lClear, uClear, hWidth => by
      by_cases hLt : l < u
      · obtain ⟨⟨mid, lLt, mLt, midPolyNe⟩, hCut, hLeftShrink, hRightShrink⟩ :=
          findClearCut_shrinks piece.determinant w.detNonzero l u hLt
        have midDetNe : Laplace.scalarDeterminant n (piece.eval mid) ≠ 0 := by
          intro h0
          apply midPolyNe
          rw [piece.eval_determinant mid]
          exact h0
        let q : Rational := ((piece.determinant.natDegree + 3 : Nat) : Rational) /
          ((piece.determinant.natDegree + 4 : Nat) : Rational)
        have qPos : 0 < q := div_pos_direct
          (Rat.Fraction.Cast.Order.natCast_pos_direct (Nat.zero_lt_succ _))
          (Rat.Fraction.Cast.Order.natCast_pos_direct (Nat.zero_lt_succ _))
        have hLeftWidth := (Rat.Geometric.Depth.contracted_width_le qPos.le nextDepth hLeftShrink).trans hWidth
        have hRightWidth := (Rat.Geometric.Depth.contracted_width_le qPos.le nextDepth hRightShrink).trans hWidth
        obtain ⟨leftSeg, hLeft⟩ := w.resolve_of_contraction nextDepth l mid lLt.le lGe
          (mLt.le.trans uLe) lClear midDetNe hLeftWidth
        obtain ⟨rightSeg, hRight⟩ := w.resolve_of_contraction nextDepth mid u mLt.le
          (lGe.trans lLt.le) uLe midDetNe uClear hRightWidth
        exact resolvePieceSegment_step_subdivide piece hermitian piece.determinant
          (extractRealSquarefreeFactors piece.determinant) clearanceBudget nextDepth l u hLt
          (w.noObstruction l u hLt.le lGe uLe) mid lLt mLt midPolyNe hCut leftSeg rightSeg hLeft hRight
      · have hEq : l = u := Basic.le_antisymm l u ord (le_of_not_gt_direct hLt)
        have hZeroWidth : u - l ≤ w.cellWidth := by
          rw [hEq, sub_self]
          exact w.cellWidth_pos.le
        rcases w.localResolution l u ord lGe uLe hZeroWidth lClear uClear with ⟨cert, hC⟩ | ⟨seg, hF⟩
        · exact ⟨.clear ord cert, resolvePieceSegment_eq_certified_of_clear0 piece hermitian
            piece.determinant (extractRealSquarefreeFactors piece.determinant) clearanceBudget
            (nextDepth + 1) l u ord cert hC⟩
        · exact match hC0 : certifyIntervalClearance piece hermitian 0 l u ord with
            | .certified cert =>
                ⟨.clear ord cert, resolvePieceSegment_eq_certified_of_clear0 piece hermitian
                  piece.determinant (extractRealSquarefreeFactors piece.determinant) clearanceBudget
                  (nextDepth + 1) l u ord cert hC0⟩
            | .singular _ _ _ _ _ _ =>
                ⟨seg, resolvePieceSegment_eq_certified_of_factors piece hermitian
                  piece.determinant (extractRealSquarefreeFactors piece.determinant) clearanceBudget
                  (nextDepth + 1) l u ord
                  (fun _ h => by rw [hC0] at h; cases h) seg hF⟩
            | .inconclusive _ _ =>
                ⟨seg, resolvePieceSegment_eq_certified_of_factors piece hermitian
                  piece.determinant (extractRealSquarefreeFactors piece.determinant) clearanceBudget
                  (nextDepth + 1) l u ord
                  (fun _ h => by rw [hC0] at h; cases h) seg hF⟩

/-- Piece-level constructive termination: at any `depth ≥ w.requiredSearchDepth`, `resolvePieceSegment`
certifies any clear-endpoint subinterval `[l, u] ⊆ [piece.start, piece.stop]`. -/
theorem resolve_subinterval {n : Nat} {clearanceBudget : Nat}
    {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    (w : TransversePieceWitness clearanceBudget piece hermitian)
    {depth : Nat} (hd : w.requiredSearchDepth ≤ depth)
    (l u : Rational) (ord : l ≤ u) (lGe : piece.start ≤ l) (uLe : u ≤ piece.stop)
    (lClear : Laplace.scalarDeterminant n (piece.eval l) ≠ 0)
    (uClear : Laplace.scalarDeterminant n (piece.eval u) ≠ 0) :
    ∃ seg : PieceSegment piece hermitian l u ord,
      resolvePieceSegment piece hermitian piece.determinant
        (extractRealSquarefreeFactors piece.determinant) clearanceBudget depth l u ord = .certified seg := by
  have subWidthLe : u - l ≤ piece.stop - piece.start := by
    have hNeg := neg_le_neg_direct lGe
    have h := add_le_add_direct uLe hNeg
    exact (show u - l = u + -l by ring1).trans_le (h.trans_eq (by ring1))
  have totalNonneg : 0 ≤ piece.stop - piece.start := by
    have h := sub_nonneg_direct ord
    exact h.trans subWidthLe
  have qNonneg : (0 : Rational) ≤ ((piece.determinant.natDegree + 3 : Nat) : Rational) /
      ((piece.determinant.natDegree + 4 : Nat) : Rational) :=
    (div_pos_direct (Rat.Fraction.Cast.Order.natCast_pos_direct (Nat.zero_lt_succ _))
      (Rat.Fraction.Cast.Order.natCast_pos_direct (Nat.zero_lt_succ _))).le
  have hBound := contraction_le_of_sufficientSearchDepth piece.determinant.natDegree totalNonneg
    w.cellWidth_pos hd
  have hSubBound := (mul_le_mul_of_nonneg_left_direct subWidthLe (pow_nonneg_direct qNonneg depth)).trans hBound
  exact w.resolve_of_contraction depth l u ord lGe uLe lClear uClear hSubBound

end TransversePieceWitness

set_option genInjectivity false in
/-- Explicit finite regularity witness for a singular transverse join between `leftPiece` and `rightPiece`
at a fixed `clearanceBudget`. -/
structure TransverseJoinWitness {n : Nat} (clearanceBudget : Nat)
    (leftPiece rightPiece : RawPiece n)
    (leftHerm : CoefficientHermitian leftPiece) (rightHerm : CoefficientHermitian rightPiece)
    (joinTime : leftPiece.stop = rightPiece.start)
    (joinEntries : ∀ r c, leftPiece.eval leftPiece.stop r c = rightPiece.eval rightPiece.start r c) where
  /-- Positive neighborhood radius below which `tryJoinMask` certifies the transverse join model. -/
  joinRadius : Rational
  /-- Positivity of `joinRadius`. -/
  joinRadius_pos : 0 < joinRadius
  /-- No principal mask reports a join obstruction on any valid pair of cuts `(lCut, rCut)`. -/
  noObstruction : ∀ (lCut rCut : Rational) (lGe : leftPiece.start ≤ lCut) (lLt : lCut < leftPiece.stop)
    (rGt : rightPiece.start < rCut) (rLe : rCut ≤ rightPiece.stop),
    ∀ m ∈ orderedNonemptyMasks n, ∀ obs,
      tryJoinMask leftPiece rightPiece leftHerm rightHerm joinTime joinEntries
        lCut rCut lGe lLt rGt rLe clearanceBudget m ≠ .obstructed obs
  /-- Whenever both cuts lie within `joinRadius` of the join, some principal mask certifies the join model. -/
  localTransverse : ∀ (lCut rCut : Rational) (lGe : leftPiece.start ≤ lCut) (lLt : lCut < leftPiece.stop)
    (rGt : rightPiece.start < rCut) (rLe : rCut ≤ rightPiece.stop),
    leftPiece.stop - lCut ≤ joinRadius → rCut - rightPiece.start ≤ joinRadius →
    ∃ m ∈ orderedNonemptyMasks n, ∃ model,
      tryJoinMask leftPiece rightPiece leftHerm rightHerm joinTime joinEntries
        lCut rCut lGe lLt rGt rLe clearanceBudget m = .transverse model

constructive_injectivity TransverseJoinWitness

namespace TransverseJoinWitness

/-- Computable sufficient halving depth for this singular join. -/
@[expose] def requiredJoinDepth {n : Nat} {clearanceBudget : Nat}
    {leftPiece rightPiece : RawPiece n}
    {leftHerm : CoefficientHermitian leftPiece} {rightHerm : CoefficientHermitian rightPiece}
    {joinTime : leftPiece.stop = rightPiece.start}
    {joinEntries : ∀ r c, leftPiece.eval leftPiece.stop r c = rightPiece.eval rightPiece.start r c}
    (jw : TransverseJoinWitness clearanceBudget leftPiece rightPiece leftHerm rightHerm joinTime joinEntries) : Nat :=
  Nat.max (sufficientJoinDepth (leftPiece.stop - leftPiece.start) jw.joinRadius)
    (sufficientJoinDepth (rightPiece.stop - rightPiece.start) jw.joinRadius)

/-- Core inductive resolution proof for `resolveJoinCrossing` via neighborhood halving. -/
theorem resolve_of_halving {n : Nat} {clearanceBudget : Nat}
    {leftPiece rightPiece : RawPiece n}
    {leftHerm : CoefficientHermitian leftPiece} {rightHerm : CoefficientHermitian rightPiece}
    {joinTime : leftPiece.stop = rightPiece.start}
    {joinEntries : ∀ r c, leftPiece.eval leftPiece.stop r c = rightPiece.eval rightPiece.start r c}
    (jw : TransverseJoinWitness clearanceBudget leftPiece rightPiece leftHerm rightHerm joinTime joinEntries) :
    ∀ (refineBudget : Nat) (lCut rCut : Rational)
      (lGe : leftPiece.start ≤ lCut) (lLt : lCut < leftPiece.stop)
      (rGt : rightPiece.start < rCut) (rLe : rCut ≤ rightPiece.stop),
      (leftPiece.stop - lCut) / (2 : Rational) ^ refineBudget ≤ jw.joinRadius →
      (rCut - rightPiece.start) / (2 : Rational) ^ refineBudget ≤ jw.joinRadius →
      ∃ model,
        resolveJoinCrossing leftPiece rightPiece leftHerm rightHerm joinTime joinEntries
          clearanceBudget refineBudget lCut rCut lGe lLt rGt rLe = .transverse model ∧
        lCut ≤ model.cuts.leftCut ∧ model.cuts.rightCut ≤ rCut
  | 0, lCut, rCut, lGe, lLt, rGt, rLe, hL, hR => by
      have hL1 : leftPiece.stop - lCut ≤ jw.joinRadius := by
        rw [pow_zero, Rat.Fraction.Field.div_eq_mul_inv_direct] at hL
        have hInv1 : (1 : Rational)⁻¹ = 1 := by decide
        rw [hInv1, mul_one] at hL
        exact hL
      have hR1 : rCut - rightPiece.start ≤ jw.joinRadius := by
        rw [pow_zero, Rat.Fraction.Field.div_eq_mul_inv_direct] at hR
        have hInv1 : (1 : Rational)⁻¹ = 1 := by decide
        rw [hInv1, mul_one] at hR
        exact hR
      exact resolveJoinCrossing_of_mask leftPiece rightPiece leftHerm rightHerm joinTime joinEntries
        clearanceBudget 0 lCut rCut lGe lLt rGt rLe
        (jw.noObstruction lCut rCut lGe lLt rGt rLe)
        (jw.localTransverse lCut rCut lGe lLt rGt rLe hL1 hR1)
  | nextBudget + 1, lCut, rCut, lGe, lLt, rGt, rLe, hL, hR => by
      apply resolveJoinCrossing_step leftPiece rightPiece leftHerm rightHerm joinTime joinEntries
        clearanceBudget nextBudget lCut rCut lGe lLt rGt rLe
        (jw.noObstruction lCut rCut lGe lLt rGt rLe)
      intro nLGe nLLt nRGt nRLe
      have hLNext : (leftPiece.stop - (lCut + leftPiece.stop) / 2) / (2 : Rational) ^ nextBudget ≤ jw.joinRadius := by
        have hHalf : leftPiece.stop - (lCut + leftPiece.stop) / 2 = (leftPiece.stop - lCut) / 2 := by
          rw [Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct]
          have h2 : (1 : Rational) - (2 : Rational)⁻¹ = (2 : Rational)⁻¹ := by decide
          calc
            leftPiece.stop - (lCut + leftPiece.stop) * (2 : Rational)⁻¹ =
                leftPiece.stop * (1 - (2 : Rational)⁻¹) - lCut * (2 : Rational)⁻¹ := by ring1
            _ = leftPiece.stop * (2 : Rational)⁻¹ - lCut * (2 : Rational)⁻¹ := by rw [h2]
            _ = (leftPiece.stop - lCut) * (2 : Rational)⁻¹ := by ring1
        have hPow : ((leftPiece.stop - lCut) / 2) / (2 : Rational) ^ nextBudget =
            (leftPiece.stop - lCut) / (2 : Rational) ^ (nextBudget + 1) := by
          rw [pow_succ, Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct,
            Rat.Fraction.Field.div_eq_mul_inv_direct]
          have powPos : (0 : Rational) < (2 : Rational) ^ nextBudget :=
            pow_pos_direct (by decide : (0 : Rational) < 2) nextBudget
          have twoPos : (0 : Rational) < 2 := by decide
          have invProd : ((2 : Rational) ^ nextBudget * 2)⁻¹ = ((2 : Rational) ^ nextBudget)⁻¹ * (2 : Rational)⁻¹ := by
            have pNe : (2 : Rational) ^ nextBudget * 2 ≠ 0 := (mul_pos_direct powPos twoPos).ne.symm
            have hCancel : ((2 : Rational) ^ nextBudget * 2) *
                (((2 : Rational) ^ nextBudget)⁻¹ * (2 : Rational)⁻¹) = 1 := by
              calc
                ((2 : Rational) ^ nextBudget * 2) * (((2 : Rational) ^ nextBudget)⁻¹ * (2 : Rational)⁻¹) =
                    ((2 : Rational) ^ nextBudget * ((2 : Rational) ^ nextBudget)⁻¹) * (2 * (2 : Rational)⁻¹) := by ring1
                _ = 1 * 1 := by
                    rw [Rat.Fraction.Field.mul_inv_cancel _ powPos.ne.symm,
                      Rat.Fraction.Field.mul_inv_cancel 2 twoPos.ne.symm]
                _ = 1 := mul_one 1
            have hMul := congrArg (((2 : Rational) ^ nextBudget * 2)⁻¹ * ·) hCancel
            rw [← mul_assoc, Rat.Fraction.Field.inv_mul_cancel _ pNe, one_mul, mul_one] at hMul
            exact hMul.symm
          rw [invProd]
          ring1
        rw [hHalf, hPow]
        exact hL
      have hRNext : ((rightPiece.start + rCut) / 2 - rightPiece.start) / (2 : Rational) ^ nextBudget ≤
          jw.joinRadius := by
        have hHalf : (rightPiece.start + rCut) / 2 - rightPiece.start = (rCut - rightPiece.start) / 2 := by
          rw [Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct]
          have h2 : (2 : Rational)⁻¹ - 1 = -((2 : Rational)⁻¹) := by decide
          calc
            (rightPiece.start + rCut) * (2 : Rational)⁻¹ - rightPiece.start =
                rCut * (2 : Rational)⁻¹ + rightPiece.start * ((2 : Rational)⁻¹ - 1) := by ring1
            _ = rCut * (2 : Rational)⁻¹ + rightPiece.start * -((2 : Rational)⁻¹) := by rw [h2]
            _ = (rCut - rightPiece.start) * (2 : Rational)⁻¹ := by ring1
        have hPow : ((rCut - rightPiece.start) / 2) / (2 : Rational) ^ nextBudget =
            (rCut - rightPiece.start) / (2 : Rational) ^ (nextBudget + 1) := by
          rw [pow_succ, Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct,
            Rat.Fraction.Field.div_eq_mul_inv_direct]
          have powPos : (0 : Rational) < (2 : Rational) ^ nextBudget :=
            pow_pos_direct (by decide : (0 : Rational) < 2) nextBudget
          have twoPos : (0 : Rational) < 2 := by decide
          have invProd : ((2 : Rational) ^ nextBudget * 2)⁻¹ = ((2 : Rational) ^ nextBudget)⁻¹ * (2 : Rational)⁻¹ := by
            have pNe : (2 : Rational) ^ nextBudget * 2 ≠ 0 := (mul_pos_direct powPos twoPos).ne.symm
            have hCancel : ((2 : Rational) ^ nextBudget * 2) *
                (((2 : Rational) ^ nextBudget)⁻¹ * (2 : Rational)⁻¹) = 1 := by
              calc
                ((2 : Rational) ^ nextBudget * 2) * (((2 : Rational) ^ nextBudget)⁻¹ * (2 : Rational)⁻¹) =
                    ((2 : Rational) ^ nextBudget * ((2 : Rational) ^ nextBudget)⁻¹) * (2 * (2 : Rational)⁻¹) := by ring1
                _ = 1 * 1 := by
                    rw [Rat.Fraction.Field.mul_inv_cancel _ powPos.ne.symm,
                      Rat.Fraction.Field.mul_inv_cancel 2 twoPos.ne.symm]
                _ = 1 := mul_one 1
            have hMul := congrArg (((2 : Rational) ^ nextBudget * 2)⁻¹ * ·) hCancel
            rw [← mul_assoc, Rat.Fraction.Field.inv_mul_cancel _ pNe, one_mul, mul_one] at hMul
            exact hMul.symm
          rw [invProd]
          ring1
        rw [hHalf, hPow]
        exact hR
      exact jw.resolve_of_halving nextBudget _ _ nLGe nLLt nRGt nRLe hLNext hRNext

/-- Join-level constructive termination at any `refineBudget ≥ jw.requiredJoinDepth`. -/
theorem resolve_cuts {n : Nat} {clearanceBudget : Nat}
    {leftPiece rightPiece : RawPiece n}
    {leftHerm : CoefficientHermitian leftPiece} {rightHerm : CoefficientHermitian rightPiece}
    {joinTime : leftPiece.stop = rightPiece.start}
    {joinEntries : ∀ r c, leftPiece.eval leftPiece.stop r c = rightPiece.eval rightPiece.start r c}
    (jw : TransverseJoinWitness clearanceBudget leftPiece rightPiece leftHerm rightHerm joinTime joinEntries)
    {refineBudget : Nat} (hb : jw.requiredJoinDepth ≤ refineBudget)
    (lCut rCut : Rational) (lGe : leftPiece.start ≤ lCut) (lLt : lCut < leftPiece.stop)
    (rGt : rightPiece.start < rCut) (rLe : rCut ≤ rightPiece.stop) :
    ∃ model,
      resolveJoinCrossing leftPiece rightPiece leftHerm rightHerm joinTime joinEntries
        clearanceBudget refineBudget lCut rCut lGe lLt rGt rLe = .transverse model ∧
      lCut ≤ model.cuts.leftCut ∧ model.cuts.rightCut ≤ rCut := by
  have powPos : (0 : Rational) < (2 : Rational) ^ refineBudget :=
    pow_pos_direct (by decide : (0 : Rational) < 2) refineBudget
  have lWidthLe : leftPiece.stop - lCut ≤ leftPiece.stop - leftPiece.start := by
    have h := add_le_add_direct (Basic.le_refl leftPiece.stop) (neg_le_neg_direct lGe)
    exact (show leftPiece.stop - lCut = leftPiece.stop + -lCut by ring1).trans_le (h.trans_eq (by ring1))
  have rWidthLe : rCut - rightPiece.start ≤ rightPiece.stop - rightPiece.start := by
    have h := add_le_add_direct rLe (Basic.le_refl (-rightPiece.start))
    exact (show rCut - rightPiece.start = rCut + -rightPiece.start by ring1).trans_le (h.trans_eq (by ring1))
  have lTotalNonneg : 0 ≤ leftPiece.stop - leftPiece.start := (sub_pos_direct lLt).le.trans lWidthLe
  have rTotalNonneg : 0 ≤ rightPiece.stop - rightPiece.start := (sub_pos_direct rGt).le.trans rWidthLe
  have hLB : (leftPiece.stop - leftPiece.start) / (2 : Rational) ^ refineBudget ≤ jw.joinRadius :=
    halving_le_of_sufficientJoinDepth lTotalNonneg jw.joinRadius_pos ((nat_le_max_left _ _).trans hb)
  have hRB : (rightPiece.stop - rightPiece.start) / (2 : Rational) ^ refineBudget ≤ jw.joinRadius :=
    halving_le_of_sufficientJoinDepth rTotalNonneg jw.joinRadius_pos ((nat_le_max_right _ _).trans hb)
  have hL : (leftPiece.stop - lCut) / (2 : Rational) ^ refineBudget ≤ jw.joinRadius := by
    rw [Rat.Fraction.Field.div_eq_mul_inv_direct]
    have h := mul_le_mul_of_nonneg_right_direct lWidthLe (inv_pos_direct powPos).le
    rw [← Rat.Fraction.Field.div_eq_mul_inv_direct] at h
    exact h.trans hLB
  have hR : (rCut - rightPiece.start) / (2 : Rational) ^ refineBudget ≤ jw.joinRadius := by
    rw [Rat.Fraction.Field.div_eq_mul_inv_direct]
    have h := mul_le_mul_of_nonneg_right_direct rWidthLe (inv_pos_direct powPos).le
    rw [← Rat.Fraction.Field.div_eq_mul_inv_direct] at h
    exact h.trans hRB
  exact jw.resolve_of_halving refineBudget lCut rCut lGe lLt rGt rLe hL hR

end TransverseJoinWitness

set_option genInjectivity false in
/-- Complete inductive regularity witness along every piece and join of a checked chain. -/
inductive TransversePathWitnessFrom {n : Nat} (clearanceBudget : Nat) :
    {piece : RawPiece n} → {tail : List (RawPiece n)} → Chain (piece :: tail) → Type where
  /-- Single final piece with a `TransversePieceWitness`. -/
  | single {piece : RawPiece n} {ordered : piece.start < piece.stop} {hermitian : CoefficientHermitian piece}
      (pieceWitness : TransversePieceWitness clearanceBudget piece hermitian) :
      TransversePathWitnessFrom clearanceBudget (Chain.single ordered hermitian)
  /-- Clear join followed by a witness for the tail chain. -/
  | clearJoin {piece next : RawPiece n} {tail : List (RawPiece n)}
      {ordered : piece.start < piece.stop} {hermitian : CoefficientHermitian piece}
      {bounds : piece.stop = next.start}
      {entries : ∀ r c, piece.eval piece.stop r c = next.eval next.start r c}
      {rest : Chain (next :: tail)}
      (pieceWitness : TransversePieceWitness clearanceBudget piece hermitian)
      (joinClear : Diagonalization.EndpointClear (piece.prepareAt hermitian piece.stop).diagonalization)
      (joinClear_eq : (piece.prepareAt hermitian piece.stop).outcome = .clear joinClear)
      (tailWitness : TransversePathWitnessFrom clearanceBudget rest) :
      TransversePathWitnessFrom clearanceBudget (Chain.cons ordered hermitian bounds entries rest)
  /-- Singular transverse join with an explicit `TransverseJoinWitness`, followed by a tail witness. -/
  | singularJoin {piece next : RawPiece n} {tail : List (RawPiece n)}
      {ordered : piece.start < piece.stop} {hermitian : CoefficientHermitian piece}
      {bounds : piece.stop = next.start}
      {entries : ∀ r c, piece.eval piece.stop r c = next.eval next.start r c}
      {rest : Chain (next :: tail)}
      (pieceWitness : TransversePieceWitness clearanceBudget piece hermitian)
      (joinIdx : Fin n) (joinZero : (piece.prepareAt hermitian piece.stop).diagonalization.diagonal joinIdx joinIdx = 0)
      (joinSing_eq : (piece.prepareAt hermitian piece.stop).outcome = .singular joinIdx joinZero)
      (joinWitness : TransverseJoinWitness clearanceBudget piece next hermitian rest.headHermitian bounds entries)
      (tailWitness : TransversePathWitnessFrom clearanceBudget rest) :
      TransversePathWitnessFrom clearanceBudget (Chain.cons ordered hermitian bounds entries rest)

constructive_injectivity TransversePathWitnessFrom

namespace TransversePathWitnessFrom

/-- Extract the head piece's determinant non-vanishing proof. -/
theorem headDetNonzero {n : Nat} {clearanceBudget : Nat}
    {piece : RawPiece n} {tail : List (RawPiece n)} {chain : Chain (piece :: tail)} :
    TransversePathWitnessFrom clearanceBudget chain → piece.determinant.isZero = false
  | .single pw => pw.detNonzero
  | .clearJoin pw _ _ _ => pw.detNonzero
  | .singularJoin pw _ _ _ _ _ => pw.detNonzero

/-- Every piece in the chain has a nonzero determinant polynomial. -/
theorem allDetNonzero {n : Nat} {clearanceBudget : Nat}
    {piece : RawPiece n} {tail : List (RawPiece n)} {chain : Chain (piece :: tail)}
    (w : TransversePathWitnessFrom clearanceBudget chain) :
    ∀ p ∈ piece :: tail, p.determinant.isZero = false := by
  induction w with
  | single pw =>
      intro p hp
      cases hp with
      | head => exact pw.detNonzero
      | tail _ hNil => cases hNil
  | clearJoin pw _ _ _ ihTail =>
      intro p hp
      cases hp with
      | head => exact pw.detNonzero
      | tail _ hMem => exact ihTail p hMem
  | singularJoin pw _ _ _ _ _ ihTail =>
      intro p hp
      cases hp with
      | head => exact pw.detNonzero
      | tail _ hMem => exact ihTail p hMem

/-- Computable maximum search depth required across all pieces of the chain. -/
@[expose] def requiredSearchDepth {n : Nat} {clearanceBudget : Nat} :
    {piece : RawPiece n} → {tail : List (RawPiece n)} → {chain : Chain (piece :: tail)} →
    TransversePathWitnessFrom clearanceBudget chain → Nat
  | _, _, _, .single pw => pw.requiredSearchDepth
  | _, _, _, .clearJoin pw _ _ tw => Nat.max pw.requiredSearchDepth tw.requiredSearchDepth
  | _, _, _, .singularJoin pw _ _ _ _ tw => Nat.max pw.requiredSearchDepth tw.requiredSearchDepth

/-- Computable maximum join refinement depth required across all singular joins of the chain. -/
@[expose] def requiredJoinDepth {n : Nat} {clearanceBudget : Nat} :
    {piece : RawPiece n} → {tail : List (RawPiece n)} → {chain : Chain (piece :: tail)} →
    TransversePathWitnessFrom clearanceBudget chain → Nat
  | _, _, _, .single _ => 0
  | _, _, _, .clearJoin _ _ _ tw => tw.requiredJoinDepth
  | _, _, _, .singularJoin _ _ _ _ jw tw => Nat.max jw.requiredJoinDepth tw.requiredJoinDepth

/-- Constructive existence of a `ChainResolutionPlan` for any `request` meeting the witness budgets. -/
theorem exists_plan {n : Nat} {clearanceBudget : Nat}
    {piece : RawPiece n} {tail : List (RawPiece n)} {chain : Chain (piece :: tail)}
    (w : TransversePathWitnessFrom clearanceBudget chain)
    (request : FlowRequest) (hBudget : request.clearanceBudget = clearanceBudget)
    (hDepth : w.requiredSearchDepth ≤ request.searchDepth)
    (hJoin : w.requiredJoinDepth ≤ request.joinRefineBudget)
    (startPoint : Rational) (startGe : piece.start ≤ startPoint) (startLt : startPoint < piece.stop)
    (startDetNe : Laplace.scalarDeterminant n (piece.eval startPoint) ≠ 0)
    (endDetNe : Laplace.scalarDeterminant n (chain.lastPiece.eval chain.lastPiece.stop) ≠ 0) :
    Nonempty (ChainResolutionPlan request chain startPoint startGe startLt) := by
  induction w generalizing startPoint with
  | @single p ord herm pw =>
      have hD : pw.requiredSearchDepth ≤ request.searchDepth := hDepth
      obtain ⟨seg, segEq⟩ := pw.resolve_subinterval hD startPoint p.stop startLt.le startGe (Basic.le_refl _)
        startDetNe endDetNe
      rw [← hBudget] at segEq
      exact ⟨.single startGe startLt pw.detNonzero seg segEq⟩
  | @clearJoin p nxt tl ord herm bounds entries rest pw jClear jEq tw ihTail =>
      have hDHead : pw.requiredSearchDepth ≤ request.searchDepth := (nat_le_max_left _ _).trans hDepth
      have hDTail : tw.requiredSearchDepth ≤ request.searchDepth := (nat_le_max_right _ _).trans hDepth
      have joinDetNeP : Laplace.scalarDeterminant n (p.eval p.stop) ≠ 0 :=
        determinant_ne_zero_of_endpointClear p.stop jClear
      have joinDetNeNxt : Laplace.scalarDeterminant n (nxt.eval nxt.start) ≠ 0 := by
        have eqMat : p.eval p.stop = nxt.eval nxt.start := SquareMatrix.matrix_ext (fun r c => entries r c)
        rw [← eqMat]; exact joinDetNeP
      obtain ⟨headSeg, headEq⟩ := pw.resolve_subinterval hDHead startPoint p.stop startLt.le startGe
        (Basic.le_refl _) startDetNe joinDetNeP
      rw [← hBudget] at headEq
      obtain ⟨tailPlan⟩ := ihTail hDTail hJoin nxt.start (Basic.le_refl _) (chainHeadOrdered rest)
        joinDetNeNxt endDetNe
      exact ⟨.clearJoin startGe startLt ⟨pw.detNonzero, jClear, jEq, headSeg, headEq⟩ tailPlan⟩
  | @singularJoin p nxt tl ord herm bounds entries rest pw jIdx jZero jEq jw tw ihTail =>
      have hDHead : pw.requiredSearchDepth ≤ request.searchDepth := (nat_le_max_left _ _).trans hDepth
      have hDTail : tw.requiredSearchDepth ≤ request.searchDepth := (nat_le_max_right _ _).trans hDepth
      have hJHead : jw.requiredJoinDepth ≤ request.joinRefineBudget := (nat_le_max_left _ _).trans hJoin
      have hJTail : tw.requiredJoinDepth ≤ request.joinRefineBudget := (nat_le_max_right _ _).trans hJoin
      have nxtDetNe : nxt.determinant.isZero = false := tw.headDetNonzero
      obtain ⟨⟨lCut, sLtL, lLtStop, lCutNe⟩, lCutEq, _, _⟩ :=
        findClearCut_eq_some_of_nonzero p.determinant pw.detNonzero startPoint p.stop startLt
      obtain ⟨⟨rCut, startLtR, rLtStop, rCutNe⟩, rCutEq, _, _⟩ :=
        findClearCut_eq_some_of_nonzero nxt.determinant nxtDetNe nxt.start nxt.stop (chainHeadOrdered rest)
      obtain ⟨joinModel, joinEq, lCutLeModel, modelLeRCut⟩ :=
        jw.resolve_cuts hJHead lCut rCut (startGe.trans sLtL.le) lLtStop startLtR rLtStop.le
      rw [← hBudget] at joinEq
      have startLeCut : startPoint ≤ joinModel.cuts.leftCut := sLtL.le.trans lCutLeModel
      have rightCutLtStop : joinModel.cuts.rightCut < nxt.stop := modelLeRCut.trans_lt rLtStop
      obtain ⟨leftCutDetNe, rightCutDetNe⟩ := joinModel.cuts_regular
      obtain ⟨headSeg, headEq⟩ := pw.resolve_subinterval hDHead startPoint joinModel.cuts.leftCut startLeCut
        startGe joinModel.cuts.leftCut_lt.le startDetNe leftCutDetNe
      rw [← hBudget] at headEq
      obtain ⟨tailPlan⟩ := ihTail hDTail hJTail joinModel.cuts.rightCut joinModel.cuts.rightCut_gt.le rightCutLtStop
        rightCutDetNe endDetNe
      let lCutW : ClearCutWitness p.determinant startPoint p.stop startLt :=
        ⟨lCut, sLtL, lLtStop, lCutNe, lCutEq⟩
      let rCutW : ClearCutWitness nxt.determinant nxt.start nxt.stop (chainHeadOrdered rest) :=
        ⟨rCut, startLtR, rLtStop, rCutNe, rCutEq⟩
      let joinRes : SingularJoinResolution request herm rest.headHermitian bounds entries
          startPoint startGe startLt (chainHeadOrdered rest) :=
        ⟨pw.detNonzero, jIdx, jZero, jEq, lCutW, rCutW, joinModel, joinEq, startLeCut, rightCutLtStop⟩
      exact ⟨.singularJoin startGe startLt ⟨nxtDetNe, joinRes, headSeg, headEq⟩ tailPlan⟩

end TransversePathWitnessFrom

set_option genInjectivity false in
/-- Complete finite transversality witness for a checked piecewise-polynomial Hermitian matrix path.

Packages chain validation, both clear endpoint certificates, and an inductive regularity witness across
all pieces and joins, from which `sufficientRequest` computes an explicit finite `FlowRequest` guaranteed
to make `SpectralFlow.prepare` return `.success`. -/
structure TransversePathWitness {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    (chain : Chain (piece :: tail)) where
  /-- Uniform clearance budget used across all pieces and joins. -/
  clearanceBudget : Nat
  /-- Start endpoint clear certificate. -/
  startClear : Diagonalization.EndpointClear chain.prepareStart.diagonalization
  /-- End endpoint clear certificate. -/
  endClear : Diagonalization.EndpointClear chain.prepareEnd.diagonalization
  /-- Piece-by-piece and join-by-join regularity witness along `chain`. -/
  path : TransversePathWitnessFrom clearanceBudget chain

constructive_injectivity TransversePathWitness

namespace TransversePathWitness

/-- Computable sufficient `FlowRequest` derived directly from a `TransversePathWitness`. -/
@[expose] def sufficientRequest {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {chain : Chain (piece :: tail)} (w : TransversePathWitness chain) : FlowRequest where
  clearanceBudget := w.clearanceBudget
  searchDepth := w.path.requiredSearchDepth
  joinRefineBudget := w.path.requiredJoinDepth

/-- Constructive sufficiency / termination theorem for `SpectralFlow.prepare`:
for any checked Hermitian path carrying a `TransversePathWitness`, running `SpectralFlow.prepare` with
any request meeting `w.sufficientRequest` (in particular `w.sufficientRequest` itself) provably returns
`.success` — never `.invalidPath`, `.singularStart`, `.singularEnd`, `.identicallySingular`,
`.obstructedInterior`, `.obstructedJoin`, or `.inconclusive`. -/
theorem prepare_succeeds_of_witness {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {chain : Chain (piece :: tail)} (w : TransversePathWitness chain)
    (request : FlowRequest)
    (hBudget : request.clearanceBudget = w.clearanceBudget)
    (hDepth : w.path.requiredSearchDepth ≤ request.searchDepth)
    (hJoin : w.path.requiredJoinDepth ≤ request.joinRefineBudget) :
    ∃ inv : PathInventory chain,
      prepare (piece :: tail) request =
        .success chain rfl chain.prepareStart w.startClear
          (endpointClear_outcome_eq chain.prepareStart w.startClear)
          chain.prepareEnd w.endClear
          (endpointClear_outcome_eq chain.prepareEnd w.endClear) inv := by
  have startDetNe : Laplace.scalarDeterminant n (piece.eval piece.start) ≠ 0 :=
    determinant_ne_zero_of_endpointClear piece.start w.startClear
  have endDetNe : Laplace.scalarDeterminant n (chain.lastPiece.eval chain.lastPiece.stop) ≠ 0 :=
    determinant_ne_zero_of_endpointClear chain.lastPiece.stop w.endClear
  obtain ⟨plan⟩ := w.path.exists_plan request hBudget hDepth hJoin piece.start (Basic.le_refl _)
    (chainHeadOrdered chain) startDetNe endDetNe
  exact ⟨plan.inventory,
    prepare_eq_success_of_plan chain request w.path.allDetNonzero
      w.startClear w.endClear plan⟩

/-- Specialization of `prepare_succeeds_of_witness` at the canonical `w.sufficientRequest`. -/
theorem prepare_succeeds_at_sufficientRequest {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {chain : Chain (piece :: tail)} (w : TransversePathWitness chain) :
    ∃ inv : PathInventory chain,
      prepare (piece :: tail) w.sufficientRequest =
        .success chain rfl chain.prepareStart w.startClear
          (endpointClear_outcome_eq chain.prepareStart w.startClear)
          chain.prepareEnd w.endClear
          (endpointClear_outcome_eq chain.prepareEnd w.endClear) inv :=
  w.prepare_succeeds_of_witness w.sufficientRequest rfl (Nat.le_refl _) (Nat.le_refl _)

end TransversePathWitness

/-! ## 3. Direct constructor from uniform clearance bounds (gap + Lipschitz slope) -/

/-- Sufficient local cell width derived from a uniform inverse-gap lower bound and the piece's Lipschitz slope. -/
@[expose] def uniformClearanceWidth {n : Nat} (piece : RawPiece n) (ordered : piece.start ≤ piece.stop)
    (gap : Rational) : Rational :=
  min 1 (gap / (2 * piece.variationSlope (parameterBox piece.start piece.stop ordered) + 1))

/-- The local cell width derived from a positive uniform gap is strictly positive. -/
theorem uniformClearanceWidth_pos {n : Nat} (piece : RawPiece n) (ordered : piece.start ≤ piece.stop)
    {gap : Rational} (gapPos : 0 < gap) : 0 < uniformClearanceWidth piece ordered gap := by
  let slope := piece.variationSlope (parameterBox piece.start piece.stop ordered)
  have slopeNonneg : 0 ≤ slope := by
    unfold slope RawPiece.variationSlope
    exact weight_sum_nonnegative _ fun r =>
      weight_sum_nonnegative _ fun c =>
        (Purelib.Polynomial.Dense.Gaussian.Bounds.Box.denseLipschitzBound_pos _ _).le
  have denomPos : 0 < 2 * slope + 1 := by
    have h1 : (0 : Rational) ≤ 2 * slope := mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) slopeNonneg
    have h2 := add_lt_add_left_direct (by decide : (0 : Rational) < 1) (2 * slope)
    rw [add_zero] at h2
    exact h1.trans_lt h2
  exact Basic.lt_min (by decide : (0 : Rational) < 1) (div_pos_direct gapPos denomPos)

/-- Under a uniform gap lower bound, every subinterval of width at most `uniformClearanceWidth` passes zero-budget
direct interval clearance. -/
theorem uniformClearance_direct {n : Nat} (piece : RawPiece n) (hermitian : CoefficientHermitian piece)
    (ordered : piece.start ≤ piece.stop) {gap : Rational} (gapPos : 0 < gap)
    (uniformClear : ∀ t : Rational, piece.start ≤ t ∧ t ≤ piece.stop →
      ∃ clear : Diagonalization.EndpointClear (piece.prepareAt hermitian t).diagonalization,
        gap ≤ clear.inverse.inertiaRadiusSq)
    {l u : Rational} (ord : l ≤ u) (lGe : piece.start ≤ l) (uLe : u ≤ piece.stop)
    (wLe : u - l ≤ uniformClearanceWidth piece ordered gap) :
    ∃ cert : IntervalClearance piece hermitian l u ord,
      certifyIntervalClearance piece hermitian 0 l u ord = .certified cert := by
  let fullBox := parameterBox piece.start piece.stop ordered
  let slope := piece.variationSlope fullBox
  have slopeNonneg : 0 ≤ slope := by
    unfold slope RawPiece.variationSlope
    exact weight_sum_nonnegative _ fun r =>
      weight_sum_nonnegative _ fun c =>
        (Purelib.Polynomial.Dense.Gaussian.Bounds.Box.denseLipschitzBound_pos _ _).le
  have denomPos : 0 < 2 * slope + 1 := by
    have h1 : (0 : Rational) ≤ 2 * slope := mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) slopeNonneg
    have h2 := add_lt_add_left_direct (by decide : (0 : Rational) < 1) (2 * slope)
    rw [add_zero] at h2
    exact h1.trans_lt h2
  obtain ⟨clearL, hGapL⟩ := uniformClear l ⟨lGe, ord.trans uLe⟩
  have hOutL := endpointClear_outcome_eq (piece.prepareAt hermitian l) clearL
  have subRefines : (parameterBox l u ord).Refines fullBox :=
    ⟨lGe, uLe, Basic.le_refl _, Basic.le_refl _⟩
  have slopeLe : piece.variationSlope (parameterBox l u ord) ≤ slope := by
    unfold slope RawPiece.variationSlope
    exact sumFin_le fun r => sumFin_le fun c =>
      Purelib.Polynomial.Dense.Gaussian.Bounds.Box.Monotonicity.denseLipschitzBound_le_of_refines
        (piece.entries r c) subRefines
  have wLe1 : u - l ≤ 1 := wLe.trans (Basic.min_le_left _ _)
  have wLeFrac : u - l ≤ gap / (2 * slope + 1) := wLe.trans (Basic.min_le_right _ _)
  have wNonneg : 0 ≤ u - l := sub_nonneg_direct ord
  have wSqLe : (u - l) ^ 2 ≤ gap / (2 * slope + 1) := by
    rw [pow_two]
    have h1 := mul_le_mul_of_nonneg_left_direct wLe1 wNonneg
    rw [mul_one] at h1
    exact h1.trans wLeFrac
  have varLtGap : piece.variationSlope (parameterBox l u ord) * (u - l) ^ 2 < gap := by
    have h1 : piece.variationSlope (parameterBox l u ord) * (u - l) ^ 2 ≤ slope * (gap / (2 * slope + 1)) :=
      (mul_le_mul_of_nonneg_right_direct slopeLe (sq_nonneg_direct (u - l))).trans
        (mul_le_mul_of_nonneg_left_direct wSqLe slopeNonneg)
    have h2 : slope / (2 * slope + 1) < 1 := by
      have sLt : slope < 2 * slope + 1 := by
        have h0 : 0 < slope + 1 := by
          have h := add_lt_add_left_direct (by decide : (0 : Rational) < 1) slope
          rw [add_zero] at h
          exact slopeNonneg.trans_lt h
        have h := add_lt_add_left_direct h0 slope
        rw [add_zero] at h
        exact h.trans_eq (by ring1)
      have h := mul_lt_mul_of_pos_right_direct sLt (inv_pos_direct denomPos)
      rw [Rat.Fraction.Field.mul_inv_cancel _ denomPos.ne.symm,
        ← Rat.Fraction.Field.div_eq_mul_inv_direct] at h
      exact h
    have h3 : slope * (gap / (2 * slope + 1)) = (slope / (2 * slope + 1)) * gap := by
      rw [Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct]
      ring1
    rw [h3] at h1
    have h4 := mul_lt_mul_of_pos_right_direct h2 gapPos
    rw [one_mul] at h4
    exact h1.trans_lt h4
  have varLtRad : piece.variationSlope (parameterBox l u ord) * (u - l) ^ 2 < clearL.inverse.inertiaRadiusSq :=
    varLtGap.trans_le hGapL
  exact ⟨.direct ord l ⟨Basic.le_refl _, ord⟩ (piece.prepareAt hermitian l) clearL hOutL varLtRad,
    certifyIntervalClearance_eq_direct_left piece hermitian 0 l u ord clearL hOutL varLtRad⟩

/-- Under a uniform gap lower bound, the determinant polynomial is not identically zero. -/
theorem detNonzero_of_uniformClearance {n : Nat} (piece : RawPiece n) (hermitian : CoefficientHermitian piece)
    (ordered : piece.start ≤ piece.stop) {gap : Rational}
    (uniformClear : ∀ t : Rational, piece.start ≤ t ∧ t ≤ piece.stop →
      ∃ clear : Diagonalization.EndpointClear (piece.prepareAt hermitian t).diagonalization,
        gap ≤ clear.inverse.inertiaRadiusSq) :
    piece.determinant.isZero = false := by
  obtain ⟨clear0, _⟩ := uniformClear piece.start ⟨Basic.le_refl _, ordered⟩
  have hDetNe := determinant_ne_zero_of_endpointClear piece.start clear0
  cases hZ : piece.determinant.isZero with
  | false => rfl
  | true =>
      exfalso
      apply hDetNe
      rw [← piece.eval_determinant piece.start]
      exact DensePolynomial.eval_eq_zero_of_isZero hZ ⟨piece.start, 0⟩

/-- Constructive finite bisection: under a uniform gap lower bound on `[piece.start, piece.stop]`,
the Hermitian `signCounts` are identical at every two rational parameters of the piece. -/
theorem signCounts_eq_of_uniformClearance {n : Nat} (piece : RawPiece n) (hermitian : CoefficientHermitian piece)
    (ordered : piece.start ≤ piece.stop) {gap : Rational} (gapPos : 0 < gap)
    (uniformClear : ∀ t : Rational, piece.start ≤ t ∧ t ≤ piece.stop →
      ∃ clear : Diagonalization.EndpointClear (piece.prepareAt hermitian t).diagonalization,
        gap ≤ clear.inverse.inertiaRadiusSq)
    {a b : Rational} (ha : piece.start ≤ a ∧ a ≤ piece.stop) (hb : piece.start ≤ b ∧ b ≤ piece.stop) :
    (Diagonalization.build (piece.eval a) (piece.eval_hermitian hermitian a)).signCounts =
      (Diagonalization.build (piece.eval b) (piece.eval_hermitian hermitian b)).signCounts := by
  let width := uniformClearanceWidth piece ordered gap
  have widthPos : 0 < width := uniformClearanceWidth_pos piece ordered gapPos
  have bisect : ∀ (k : Nat) (l u : Rational), l ≤ u → piece.start ≤ l → u ≤ piece.stop →
      (u - l) / (2 : Rational) ^ k ≤ width →
      (Diagonalization.build (piece.eval l) (piece.eval_hermitian hermitian l)).signCounts =
        (Diagonalization.build (piece.eval u) (piece.eval_hermitian hermitian u)).signCounts := by
    intro k
    induction k with
    | zero =>
        intro l u ord lGe uLe hW
        have hW0 : u - l ≤ width := by
          rw [pow_zero, Rat.Fraction.Field.div_eq_mul_inv_direct] at hW
          have hInv1 : (1 : Rational)⁻¹ = 1 := by decide
          rw [hInv1, mul_one] at hW
          exact hW
        obtain ⟨cert, _⟩ := uniformClearance_direct piece hermitian ordered gapPos uniformClear ord lGe uLe hW0
        exact cert.signCounts_endpoints.symm
    | succ k ih =>
        intro l u ord lGe uLe hW
        let m : Rational := (l + u) / 2
        have twoPos : (0 : Rational) < 2 := by decide
        have halfPos : (0 : Rational) < (2 : Rational)⁻¹ := inv_pos_direct twoPos
        have lLeM : l ≤ m := by
          have hAdd := add_le_add_direct (Basic.le_refl l) ord
          have hScaled := mul_le_mul_of_nonneg_right_direct hAdd halfPos.le
          have hL : (l + l) * (2 : Rational)⁻¹ = l := by
            calc
              (l + l) * (2 : Rational)⁻¹ = l * (2 * (2 : Rational)⁻¹) := by ring1
              _ = l * 1 := by rw [Rat.Fraction.Field.mul_inv_cancel 2 twoPos.ne.symm]
              _ = l := mul_one _
          rw [hL, ← Rat.Fraction.Field.div_eq_mul_inv_direct] at hScaled
          exact hScaled
        have mLeU : m ≤ u := by
          have hAdd := add_le_add_direct ord (Basic.le_refl u)
          have hScaled := mul_le_mul_of_nonneg_right_direct hAdd halfPos.le
          have hR : (u + u) * (2 : Rational)⁻¹ = u := by
            calc
              (u + u) * (2 : Rational)⁻¹ = u * (2 * (2 : Rational)⁻¹) := by ring1
              _ = u * 1 := by rw [Rat.Fraction.Field.mul_inv_cancel 2 twoPos.ne.symm]
              _ = u := mul_one _
          rw [hR, ← Rat.Fraction.Field.div_eq_mul_inv_direct] at hScaled
          exact hScaled
        have invProd : ((2 : Rational) ^ k * 2)⁻¹ = ((2 : Rational) ^ k)⁻¹ * (2 : Rational)⁻¹ := by
          have powPos : (0 : Rational) < (2 : Rational) ^ k := pow_pos_direct twoPos k
          have pNe : (2 : Rational) ^ k * 2 ≠ 0 := (mul_pos_direct powPos twoPos).ne.symm
          have hCancel : ((2 : Rational) ^ k * 2) * (((2 : Rational) ^ k)⁻¹ * (2 : Rational)⁻¹) = 1 := by
            calc
              ((2 : Rational) ^ k * 2) * (((2 : Rational) ^ k)⁻¹ * (2 : Rational)⁻¹) =
                  ((2 : Rational) ^ k * ((2 : Rational) ^ k)⁻¹) * (2 * (2 : Rational)⁻¹) := by ring1
              _ = 1 * 1 := by
                  rw [Rat.Fraction.Field.mul_inv_cancel _ powPos.ne.symm,
                    Rat.Fraction.Field.mul_inv_cancel 2 twoPos.ne.symm]
              _ = 1 := mul_one 1
          have hMul := congrArg (((2 : Rational) ^ k * 2)⁻¹ * ·) hCancel
          rw [← mul_assoc, Rat.Fraction.Field.inv_mul_cancel _ pNe, one_mul, mul_one] at hMul
          exact hMul.symm
        have stepHalf : (u - l) / 2 / (2 : Rational) ^ k = (u - l) / (2 : Rational) ^ (k + 1) := by
          rw [pow_succ, Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct,
            Rat.Fraction.Field.div_eq_mul_inv_direct, invProd]
          ring1
        have hLeftHalf : m - l = (u - l) / 2 := by
          unfold m
          rw [Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct]
          have h2 : (2 : Rational)⁻¹ - 1 = -((2 : Rational)⁻¹) := by decide
          calc
            (l + u) * (2 : Rational)⁻¹ - l = u * (2 : Rational)⁻¹ + l * ((2 : Rational)⁻¹ - 1) := by ring1
            _ = u * (2 : Rational)⁻¹ + l * -((2 : Rational)⁻¹) := by rw [h2]
            _ = (u - l) * (2 : Rational)⁻¹ := by ring1
        have hRightHalf : u - m = (u - l) / 2 := by
          unfold m
          rw [Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct]
          have h2 : (1 : Rational) - (2 : Rational)⁻¹ = (2 : Rational)⁻¹ := by decide
          calc
            u - (l + u) * (2 : Rational)⁻¹ = u * (1 - (2 : Rational)⁻¹) - l * (2 : Rational)⁻¹ := by ring1
            _ = u * (2 : Rational)⁻¹ - l * (2 : Rational)⁻¹ := by rw [h2]
            _ = (u - l) * (2 : Rational)⁻¹ := by ring1
        have hLeft := ih l m lLeM lGe (mLeU.trans uLe) (by rw [hLeftHalf, stepHalf]; exact hW)
        have hRight := ih m u mLeU (lGe.trans lLeM) uLe (by rw [hRightHalf, stepHalf]; exact hW)
        exact hLeft.trans hRight
  rcases Basic.le_total a b with hLe | hGe
  · exact bisect (sufficientJoinDepth (b - a) width) a b hLe ha.1 hb.2
      (halving_le_of_sufficientJoinDepth (sub_nonneg_direct hLe) widthPos (Nat.le_refl _))
  · exact (bisect (sufficientJoinDepth (a - b) width) b a hGe hb.1 ha.2
      (halving_le_of_sufficientJoinDepth (sub_nonneg_direct hGe) widthPos (Nat.le_refl _))).symm

/-- Build a `TransversePieceWitness` directly from an explicit uniform action-gap lower bound `g > 0`
on a clear piece (where `det(H(t)) ≠ 0` everywhere on `[piece.start, piece.stop]`), deriving
`detNonzero` and `cellWidth` directly from `g` and `piece.variationSlope`. -/
def TransversePieceWitness.ofUniformClearance {n : Nat} (clearanceBudget : Nat)
    (piece : RawPiece n) (hermitian : CoefficientHermitian piece)
    (ordered : piece.start ≤ piece.stop)
    (gap : Rational) (gapPos : 0 < gap)
    (uniformClear : ∀ t : Rational, piece.start ≤ t ∧ t ≤ piece.stop →
      ∃ clear : Diagonalization.EndpointClear (piece.prepareAt hermitian t).diagonalization,
        gap ≤ clear.inverse.inertiaRadiusSq)
    (noObstruction : ∀ (l u : Rational) (ord : l ≤ u),
      piece.start ≤ l → u ≤ piece.stop →
      ∀ sL sU sOrd sIn f obs,
        tryFactorsOnInterval piece hermitian l u ord clearanceBudget
          (extractRealSquarefreeFactors piece.determinant) ≠ .obstructed sL sU sOrd sIn f obs) :
    TransversePieceWitness clearanceBudget piece hermitian where
  detNonzero := detNonzero_of_uniformClearance piece hermitian ordered uniformClear
  cellWidth := uniformClearanceWidth piece ordered gap
  cellWidth_pos := uniformClearanceWidth_pos piece ordered gapPos
  noObstruction := noObstruction
  localResolution := fun _ _ ord lGe uLe wLe _ _ =>
    Or.inl (uniformClearance_direct piece hermitian ordered gapPos uniformClear ord lGe uLe wLe)

/-! ## 4. Sufficiency and termination for higher-order isolated crossings (`prepareIsolated`) -/

set_option genInjectivity false in
/-- Explicit finite higher-order regularity witness for a single Hermitian polynomial piece at a fixed
`clearanceBudget`, allowing arbitrary finite-order isolated crossings and tangencies. -/
structure IsolatedPieceWitness {n : Nat} (clearanceBudget : Nat)
    (piece : RawPiece n) (hermitian : CoefficientHermitian piece) where
  /-- The determinant polynomial is not identically zero. -/
  detNonzero : piece.determinant.isZero = false
  /-- Positive cell-width threshold below which every clear-endpoint subinterval resolves locally. -/
  cellWidth : Rational
  /-- Positivity of `cellWidth`. -/
  cellWidth_pos : 0 < cellWidth
  /-- Every clear-endpoint subinterval `[l, u] ⊆ [piece.start, piece.stop]` with `u - l ≤ cellWidth`
  either passes zero-budget clearance or resolves via `tryFactorsIsolated`. -/
  localResolution : ∀ (l u : Rational) (ord : l ≤ u),
    piece.start ≤ l → u ≤ piece.stop → u - l ≤ cellWidth →
    Laplace.scalarDeterminant n (piece.eval l) ≠ 0 →
    Laplace.scalarDeterminant n (piece.eval u) ≠ 0 →
    (∃ cert, certifyIntervalClearance piece hermitian 0 l u ord = .certified cert) ∨
    (∃ seg, tryFactorsIsolated piece hermitian l u ord clearanceBudget
      (extractRealSquarefreeFactors piece.determinant) = .certified seg)

constructive_injectivity IsolatedPieceWitness

namespace IsolatedPieceWitness

/-- Computable sufficient search depth for a piece carrying an `IsolatedPieceWitness`. -/
@[expose] def requiredSearchDepth {n : Nat} {clearanceBudget : Nat}
    {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    (w : IsolatedPieceWitness clearanceBudget piece hermitian) : Nat :=
  sufficientSearchDepth piece.determinant.natDegree (piece.stop - piece.start) w.cellWidth

/-- Core inductive resolution proof for `resolveIsolatedSegment`: certifies `[l, u]` whenever
`((deg + 3) / (deg + 4))^depth * (u - l) ≤ w.cellWidth`. -/
theorem resolve_of_contraction {n : Nat} {clearanceBudget : Nat}
    {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    (w : IsolatedPieceWitness clearanceBudget piece hermitian) :
    ∀ (depth : Nat) (l u : Rational) (ord : l ≤ u),
      piece.start ≤ l → u ≤ piece.stop →
      Laplace.scalarDeterminant n (piece.eval l) ≠ 0 →
      Laplace.scalarDeterminant n (piece.eval u) ≠ 0 →
      (((piece.determinant.natDegree + 3 : Nat) : Rational) /
        ((piece.determinant.natDegree + 4 : Nat) : Rational)) ^ depth * (u - l) ≤ w.cellWidth →
      ∃ seg : IsolatedSegment piece hermitian l u ord,
        resolveIsolatedSegment piece hermitian piece.determinant
          (extractRealSquarefreeFactors piece.determinant) clearanceBudget depth l u ord = .certified seg
  | 0, l, u, ord, lGe, uLe, lClear, uClear, hWidth => by
      rw [pow_zero, one_mul] at hWidth
      rcases w.localResolution l u ord lGe uLe hWidth lClear uClear with ⟨cert, hC⟩ | ⟨seg, hF⟩
      · exact ⟨.clear ord cert, resolveIsolatedSegment_eq_certified_of_clear0 piece hermitian
          piece.determinant (extractRealSquarefreeFactors piece.determinant) clearanceBudget 0 l u ord cert hC⟩
      · exact match hC0 : certifyIntervalClearance piece hermitian 0 l u ord with
          | .certified cert =>
              ⟨.clear ord cert, resolveIsolatedSegment_eq_certified_of_clear0 piece hermitian
                piece.determinant (extractRealSquarefreeFactors piece.determinant) clearanceBudget 0 l u ord cert hC0⟩
          | .singular _ _ _ _ _ _ =>
              ⟨seg, resolveIsolatedSegment_eq_certified_of_factors piece hermitian
                piece.determinant (extractRealSquarefreeFactors piece.determinant) clearanceBudget 0 l u ord
                (fun _ h => by rw [hC0] at h; cases h) seg hF⟩
          | .inconclusive _ _ =>
              ⟨seg, resolveIsolatedSegment_eq_certified_of_factors piece hermitian
                piece.determinant (extractRealSquarefreeFactors piece.determinant) clearanceBudget 0 l u ord
                (fun _ h => by rw [hC0] at h; cases h) seg hF⟩
  | nextDepth + 1, l, u, ord, lGe, uLe, lClear, uClear, hWidth => by
      by_cases hLt : l < u
      · obtain ⟨⟨mid, lLt, mLt, midPolyNe⟩, hCut, hLeftShrink, hRightShrink⟩ :=
          findClearCut_shrinks piece.determinant w.detNonzero l u hLt
        have midDetNe : Laplace.scalarDeterminant n (piece.eval mid) ≠ 0 := by
          intro h0
          apply midPolyNe
          rw [piece.eval_determinant mid]
          exact h0
        let q : Rational := ((piece.determinant.natDegree + 3 : Nat) : Rational) /
          ((piece.determinant.natDegree + 4 : Nat) : Rational)
        have qPos : 0 < q := div_pos_direct
          (Rat.Fraction.Cast.Order.natCast_pos_direct (Nat.zero_lt_succ _))
          (Rat.Fraction.Cast.Order.natCast_pos_direct (Nat.zero_lt_succ _))
        have hLeftWidth := (Rat.Geometric.Depth.contracted_width_le qPos.le nextDepth hLeftShrink).trans hWidth
        have hRightWidth := (Rat.Geometric.Depth.contracted_width_le qPos.le nextDepth hRightShrink).trans hWidth
        obtain ⟨leftSeg, hLeft⟩ := w.resolve_of_contraction nextDepth l mid lLt.le lGe
          (mLt.le.trans uLe) lClear midDetNe hLeftWidth
        obtain ⟨rightSeg, hRight⟩ := w.resolve_of_contraction nextDepth mid u mLt.le
          (lGe.trans lLt.le) uLe midDetNe uClear hRightWidth
        exact resolveIsolatedSegment_step_subdivide piece hermitian piece.determinant
          (extractRealSquarefreeFactors piece.determinant) clearanceBudget nextDepth l u hLt
          mid lLt mLt midPolyNe hCut leftSeg rightSeg hLeft hRight
      · have hEq : l = u := Basic.le_antisymm l u ord (le_of_not_gt_direct hLt)
        have hZeroWidth : u - l ≤ w.cellWidth := by
          rw [hEq, sub_self]
          exact w.cellWidth_pos.le
        rcases w.localResolution l u ord lGe uLe hZeroWidth lClear uClear with ⟨cert, hC⟩ | ⟨seg, hF⟩
        · exact ⟨.clear ord cert, resolveIsolatedSegment_eq_certified_of_clear0 piece hermitian
            piece.determinant (extractRealSquarefreeFactors piece.determinant) clearanceBudget
            (nextDepth + 1) l u ord cert hC⟩
        · exact match hC0 : certifyIntervalClearance piece hermitian 0 l u ord with
            | .certified cert =>
                ⟨.clear ord cert, resolveIsolatedSegment_eq_certified_of_clear0 piece hermitian
                  piece.determinant (extractRealSquarefreeFactors piece.determinant) clearanceBudget
                  (nextDepth + 1) l u ord cert hC0⟩
            | .singular _ _ _ _ _ _ =>
                ⟨seg, resolveIsolatedSegment_eq_certified_of_factors piece hermitian
                  piece.determinant (extractRealSquarefreeFactors piece.determinant) clearanceBudget
                  (nextDepth + 1) l u ord
                  (fun _ h => by rw [hC0] at h; cases h) seg hF⟩
            | .inconclusive _ _ =>
                ⟨seg, resolveIsolatedSegment_eq_certified_of_factors piece hermitian
                  piece.determinant (extractRealSquarefreeFactors piece.determinant) clearanceBudget
                  (nextDepth + 1) l u ord
                  (fun _ h => by rw [hC0] at h; cases h) seg hF⟩

/-- Piece-level constructive termination for `resolveIsolatedSegment` at any `depth ≥ w.requiredSearchDepth`. -/
theorem resolve_subinterval {n : Nat} {clearanceBudget : Nat}
    {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    (w : IsolatedPieceWitness clearanceBudget piece hermitian)
    {depth : Nat} (hd : w.requiredSearchDepth ≤ depth)
    (l u : Rational) (ord : l ≤ u) (lGe : piece.start ≤ l) (uLe : u ≤ piece.stop)
    (lClear : Laplace.scalarDeterminant n (piece.eval l) ≠ 0)
    (uClear : Laplace.scalarDeterminant n (piece.eval u) ≠ 0) :
    ∃ seg : IsolatedSegment piece hermitian l u ord,
      resolveIsolatedSegment piece hermitian piece.determinant
        (extractRealSquarefreeFactors piece.determinant) clearanceBudget depth l u ord = .certified seg := by
  have subWidthLe : u - l ≤ piece.stop - piece.start := by
    have hNeg := neg_le_neg_direct lGe
    have h := add_le_add_direct uLe hNeg
    exact (show u - l = u + -l by ring1).trans_le (h.trans_eq (by ring1))
  have totalNonneg : 0 ≤ piece.stop - piece.start := (sub_nonneg_direct ord).trans subWidthLe
  have qNonneg : (0 : Rational) ≤ ((piece.determinant.natDegree + 3 : Nat) : Rational) /
      ((piece.determinant.natDegree + 4 : Nat) : Rational) :=
    (div_pos_direct (Rat.Fraction.Cast.Order.natCast_pos_direct (Nat.zero_lt_succ _))
      (Rat.Fraction.Cast.Order.natCast_pos_direct (Nat.zero_lt_succ _))).le
  have hBound := contraction_le_of_sufficientSearchDepth piece.determinant.natDegree totalNonneg
    w.cellWidth_pos hd
  have hSubBound := (mul_le_mul_of_nonneg_left_direct subWidthLe (pow_nonneg_direct qNonneg depth)).trans hBound
  exact w.resolve_of_contraction depth l u ord lGe uLe lClear uClear hSubBound

/-- Build an `IsolatedPieceWitness` directly from an explicit uniform action-gap lower bound `gap > 0`
on a clear piece (deriving `detNonzero` automatically and requiring no `noObstruction` hypothesis). -/
def ofUniformClearance {n : Nat} (clearanceBudget : Nat)
    (piece : RawPiece n) (hermitian : CoefficientHermitian piece)
    (ordered : piece.start ≤ piece.stop)
    (gap : Rational) (gapPos : 0 < gap)
    (uniformClear : ∀ t : Rational, piece.start ≤ t ∧ t ≤ piece.stop →
      ∃ clear : Diagonalization.EndpointClear (piece.prepareAt hermitian t).diagonalization,
        gap ≤ clear.inverse.inertiaRadiusSq) :
    IsolatedPieceWitness clearanceBudget piece hermitian where
  detNonzero := detNonzero_of_uniformClearance piece hermitian ordered uniformClear
  cellWidth := uniformClearanceWidth piece ordered gap
  cellWidth_pos := uniformClearanceWidth_pos piece ordered gapPos
  localResolution := fun _ _ ord lGe uLe wLe _ _ =>
    Or.inl (uniformClearance_direct piece hermitian ordered gapPos uniformClear ord lGe uLe wLe)

end IsolatedPieceWitness

set_option genInjectivity false in
/-- Complete inductive isolated-crossing regularity witness along every piece and join of a checked chain. -/
inductive IsolatedPathWitnessFrom {n : Nat} (clearanceBudget : Nat) :
    {piece : RawPiece n} → {tail : List (RawPiece n)} → Chain (piece :: tail) → Type where
  /-- Single final piece with an `IsolatedPieceWitness`. -/
  | single {piece : RawPiece n} {ordered : piece.start < piece.stop} {hermitian : CoefficientHermitian piece}
      (pieceWitness : IsolatedPieceWitness clearanceBudget piece hermitian) :
      IsolatedPathWitnessFrom clearanceBudget (Chain.single ordered hermitian)
  /-- Clear join followed by a witness for the tail chain. -/
  | clearJoin {piece next : RawPiece n} {tail : List (RawPiece n)}
      {ordered : piece.start < piece.stop} {hermitian : CoefficientHermitian piece}
      {bounds : piece.stop = next.start}
      {entries : ∀ r c, piece.eval piece.stop r c = next.eval next.start r c}
      {rest : Chain (next :: tail)}
      (pieceWitness : IsolatedPieceWitness clearanceBudget piece hermitian)
      (joinClear : Diagonalization.EndpointClear (piece.prepareAt hermitian piece.stop).diagonalization)
      (joinClear_eq : (piece.prepareAt hermitian piece.stop).outcome = .clear joinClear)
      (tailWitness : IsolatedPathWitnessFrom clearanceBudget rest) :
      IsolatedPathWitnessFrom clearanceBudget (Chain.cons ordered hermitian bounds entries rest)
  /-- Singular transverse join with an explicit `TransverseJoinWitness`, followed by a tail witness. -/
  | singularJoin {piece next : RawPiece n} {tail : List (RawPiece n)}
      {ordered : piece.start < piece.stop} {hermitian : CoefficientHermitian piece}
      {bounds : piece.stop = next.start}
      {entries : ∀ r c, piece.eval piece.stop r c = next.eval next.start r c}
      {rest : Chain (next :: tail)}
      (pieceWitness : IsolatedPieceWitness clearanceBudget piece hermitian)
      (joinIdx : Fin n) (joinZero : (piece.prepareAt hermitian piece.stop).diagonalization.diagonal joinIdx joinIdx = 0)
      (joinSing_eq : (piece.prepareAt hermitian piece.stop).outcome = .singular joinIdx joinZero)
      (joinWitness : TransverseJoinWitness clearanceBudget piece next hermitian rest.headHermitian bounds entries)
      (tailWitness : IsolatedPathWitnessFrom clearanceBudget rest) :
      IsolatedPathWitnessFrom clearanceBudget (Chain.cons ordered hermitian bounds entries rest)

constructive_injectivity IsolatedPathWitnessFrom

namespace IsolatedPathWitnessFrom

/-- Extract the head piece's determinant non-vanishing proof. -/
theorem headDetNonzero {n : Nat} {clearanceBudget : Nat}
    {piece : RawPiece n} {tail : List (RawPiece n)} {chain : Chain (piece :: tail)} :
    IsolatedPathWitnessFrom clearanceBudget chain → piece.determinant.isZero = false
  | .single pw => pw.detNonzero
  | .clearJoin pw _ _ _ => pw.detNonzero
  | .singularJoin pw _ _ _ _ _ => pw.detNonzero

/-- Computable maximum search depth required across all pieces of the chain. -/
@[expose] def requiredSearchDepth {n : Nat} {clearanceBudget : Nat} :
    {piece : RawPiece n} → {tail : List (RawPiece n)} → {chain : Chain (piece :: tail)} →
    IsolatedPathWitnessFrom clearanceBudget chain → Nat
  | _, _, _, .single pw => pw.requiredSearchDepth
  | _, _, _, .clearJoin pw _ _ tw => Nat.max pw.requiredSearchDepth tw.requiredSearchDepth
  | _, _, _, .singularJoin pw _ _ _ _ tw => Nat.max pw.requiredSearchDepth tw.requiredSearchDepth

/-- Computable maximum join refinement depth required across all singular joins of the chain. -/
@[expose] def requiredJoinDepth {n : Nat} {clearanceBudget : Nat} :
    {piece : RawPiece n} → {tail : List (RawPiece n)} → {chain : Chain (piece :: tail)} →
    IsolatedPathWitnessFrom clearanceBudget chain → Nat
  | _, _, _, .single _ => 0
  | _, _, _, .clearJoin _ _ _ tw => tw.requiredJoinDepth
  | _, _, _, .singularJoin _ _ _ _ jw tw => Nat.max jw.requiredJoinDepth tw.requiredJoinDepth

/-- Constructive existence of an `IsolatedChainResolutionPlan` for any `request` meeting the witness budgets. -/
theorem exists_plan {n : Nat} {clearanceBudget : Nat}
    {piece : RawPiece n} {tail : List (RawPiece n)} {chain : Chain (piece :: tail)}
    (w : IsolatedPathWitnessFrom clearanceBudget chain)
    (request : FlowRequest) (hBudget : request.clearanceBudget = clearanceBudget)
    (hDepth : w.requiredSearchDepth ≤ request.searchDepth)
    (hJoin : w.requiredJoinDepth ≤ request.joinRefineBudget)
    (startPoint : Rational) (startGe : piece.start ≤ startPoint) (startLt : startPoint < piece.stop)
    (startDetNe : Laplace.scalarDeterminant n (piece.eval startPoint) ≠ 0)
    (endDetNe : Laplace.scalarDeterminant n (chain.lastPiece.eval chain.lastPiece.stop) ≠ 0) :
    Nonempty (IsolatedChainResolutionPlan request chain startPoint startGe startLt) := by
  induction w generalizing startPoint with
  | @single p ord herm pw =>
      have hD : pw.requiredSearchDepth ≤ request.searchDepth := hDepth
      obtain ⟨seg, segEq⟩ := pw.resolve_subinterval hD startPoint p.stop startLt.le startGe (Basic.le_refl _)
        startDetNe endDetNe
      rw [← hBudget] at segEq
      exact ⟨.single startGe startLt pw.detNonzero seg segEq⟩
  | @clearJoin p nxt tl ord herm bounds entries rest pw jClear jEq tw ihTail =>
      have hDHead : pw.requiredSearchDepth ≤ request.searchDepth := (nat_le_max_left _ _).trans hDepth
      have hDTail : tw.requiredSearchDepth ≤ request.searchDepth := (nat_le_max_right _ _).trans hDepth
      have joinDetNeP : Laplace.scalarDeterminant n (p.eval p.stop) ≠ 0 :=
        determinant_ne_zero_of_endpointClear p.stop jClear
      have joinDetNeNxt : Laplace.scalarDeterminant n (nxt.eval nxt.start) ≠ 0 := by
        have eqMat : p.eval p.stop = nxt.eval nxt.start := SquareMatrix.matrix_ext (fun r c => entries r c)
        rw [← eqMat]; exact joinDetNeP
      obtain ⟨headSeg, headEq⟩ := pw.resolve_subinterval hDHead startPoint p.stop startLt.le startGe
        (Basic.le_refl _) startDetNe joinDetNeP
      rw [← hBudget] at headEq
      obtain ⟨tailPlan⟩ := ihTail hDTail hJoin nxt.start (Basic.le_refl _) (chainHeadOrdered rest)
        joinDetNeNxt endDetNe
      exact ⟨.clearJoin startGe startLt ⟨pw.detNonzero, jClear, jEq, headSeg, headEq⟩ tailPlan⟩
  | @singularJoin p nxt tl ord herm bounds entries rest pw jIdx jZero jEq jw tw ihTail =>
      have hDHead : pw.requiredSearchDepth ≤ request.searchDepth := (nat_le_max_left _ _).trans hDepth
      have hDTail : tw.requiredSearchDepth ≤ request.searchDepth := (nat_le_max_right _ _).trans hDepth
      have hJHead : jw.requiredJoinDepth ≤ request.joinRefineBudget := (nat_le_max_left _ _).trans hJoin
      have hJTail : tw.requiredJoinDepth ≤ request.joinRefineBudget := (nat_le_max_right _ _).trans hJoin
      have nxtDetNe : nxt.determinant.isZero = false := tw.headDetNonzero
      obtain ⟨⟨lCut, sLtL, lLtStop, lCutNe⟩, lCutEq, _, _⟩ :=
        findClearCut_eq_some_of_nonzero p.determinant pw.detNonzero startPoint p.stop startLt
      obtain ⟨⟨rCut, startLtR, rLtStop, rCutNe⟩, rCutEq, _, _⟩ :=
        findClearCut_eq_some_of_nonzero nxt.determinant nxtDetNe nxt.start nxt.stop (chainHeadOrdered rest)
      obtain ⟨joinModel, joinEq, lCutLeModel, modelLeRCut⟩ :=
        jw.resolve_cuts hJHead lCut rCut (startGe.trans sLtL.le) lLtStop startLtR rLtStop.le
      rw [← hBudget] at joinEq
      have startLeCut : startPoint ≤ joinModel.cuts.leftCut := sLtL.le.trans lCutLeModel
      have rightCutLtStop : joinModel.cuts.rightCut < nxt.stop := modelLeRCut.trans_lt rLtStop
      obtain ⟨leftCutDetNe, rightCutDetNe⟩ := joinModel.cuts_regular
      obtain ⟨headSeg, headEq⟩ := pw.resolve_subinterval hDHead startPoint joinModel.cuts.leftCut startLeCut
        startGe joinModel.cuts.leftCut_lt.le startDetNe leftCutDetNe
      rw [← hBudget] at headEq
      obtain ⟨tailPlan⟩ := ihTail hDTail hJTail joinModel.cuts.rightCut joinModel.cuts.rightCut_gt.le rightCutLtStop
        rightCutDetNe endDetNe
      let lCutW : ClearCutWitness p.determinant startPoint p.stop startLt :=
        ⟨lCut, sLtL, lLtStop, lCutNe, lCutEq⟩
      let rCutW : ClearCutWitness nxt.determinant nxt.start nxt.stop (chainHeadOrdered rest) :=
        ⟨rCut, startLtR, rLtStop, rCutNe, rCutEq⟩
      let joinRes : SingularJoinResolution request herm rest.headHermitian bounds entries
          startPoint startGe startLt (chainHeadOrdered rest) :=
        ⟨pw.detNonzero, jIdx, jZero, jEq, lCutW, rCutW, joinModel, joinEq, startLeCut, rightCutLtStop⟩
      exact ⟨.singularJoin startGe startLt ⟨joinRes, headSeg, headEq⟩ tailPlan⟩

end IsolatedPathWitnessFrom

set_option genInjectivity false in
/-- Complete finite isolated-crossing regularity witness for a checked piecewise-polynomial Hermitian path.

Allows arbitrary finite-order isolated crossings and tangencies (`t²`, `t³`, mixed-order blocks) and
computes an explicit finite `FlowRequest` guaranteed to make `prepareIsolated` return `.success`. -/
structure IsolatedPathWitness {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    (chain : Chain (piece :: tail)) where
  /-- Uniform clearance budget used across all pieces and joins. -/
  clearanceBudget : Nat
  /-- Start endpoint clear certificate. -/
  startClear : Diagonalization.EndpointClear chain.prepareStart.diagonalization
  /-- End endpoint clear certificate. -/
  endClear : Diagonalization.EndpointClear chain.prepareEnd.diagonalization
  /-- Piece-by-piece and join-by-join higher-order regularity witness along `chain`. -/
  path : IsolatedPathWitnessFrom clearanceBudget chain

constructive_injectivity IsolatedPathWitness

namespace IsolatedPathWitness

/-- Computable sufficient `FlowRequest` derived directly from an `IsolatedPathWitness`. -/
@[expose] def sufficientRequest {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {chain : Chain (piece :: tail)} (w : IsolatedPathWitness chain) : FlowRequest where
  clearanceBudget := w.clearanceBudget
  searchDepth := w.path.requiredSearchDepth
  joinRefineBudget := w.path.requiredJoinDepth

/-- Constructive sufficiency / termination theorem for `prepareIsolated`:
for any checked Hermitian path carrying an `IsolatedPathWitness`, running `prepareIsolated` with any
request meeting `w.sufficientRequest` returns `.success` with an `IsolatedPathInventory` whose
`signedFlow` equals the exact endpoint negative-inertia jump. -/
theorem prepareIsolated_succeeds_of_witness {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {chain : Chain (piece :: tail)} (w : IsolatedPathWitness chain)
    (request : FlowRequest)
    (hBudget : request.clearanceBudget = w.clearanceBudget)
    (hDepth : w.path.requiredSearchDepth ≤ request.searchDepth)
    (hJoin : w.path.requiredJoinDepth ≤ request.joinRefineBudget) :
    ∃ inv : IsolatedPathInventory chain,
      prepareIsolated (piece :: tail) request =
        .success chain rfl chain.prepareStart w.startClear
          (endpointClear_outcome_eq chain.prepareStart w.startClear)
          chain.prepareEnd w.endClear
          (endpointClear_outcome_eq chain.prepareEnd w.endClear) inv ∧
      inv.signedFlow =
        ((Diagonalization.build (piece.eval piece.start)
            (piece.eval_hermitian chain.headHermitian piece.start)).signCounts.negative : Int) -
          ((Diagonalization.build (chain.lastPiece.eval chain.lastPiece.stop)
            (chain.lastPiece.eval_hermitian chain.lastHermitian chain.lastPiece.stop)).signCounts.negative : Int) := by
  have startDetNe : Laplace.scalarDeterminant n (piece.eval piece.start) ≠ 0 :=
    determinant_ne_zero_of_endpointClear piece.start w.startClear
  have endDetNe : Laplace.scalarDeterminant n (chain.lastPiece.eval chain.lastPiece.stop) ≠ 0 :=
    determinant_ne_zero_of_endpointClear chain.lastPiece.stop w.endClear
  obtain ⟨plan⟩ := w.path.exists_plan request hBudget hDepth hJoin piece.start (Basic.le_refl _)
    (chainHeadOrdered chain) startDetNe endDetNe
  exact ⟨plan.inventory,
    prepareIsolated_eq_success_of_plan chain request w.startClear w.endClear plan,
    plan.inventory.signedFlow_eq_inertia_diff⟩

/-- Specialization of `prepareIsolated_succeeds_of_witness` at the canonical `w.sufficientRequest`. -/
theorem prepareIsolated_succeeds_at_sufficientRequest {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {chain : Chain (piece :: tail)} (w : IsolatedPathWitness chain) :
    ∃ inv : IsolatedPathInventory chain,
      prepareIsolated (piece :: tail) w.sufficientRequest =
        .success chain rfl chain.prepareStart w.startClear
          (endpointClear_outcome_eq chain.prepareStart w.startClear)
          chain.prepareEnd w.endClear
          (endpointClear_outcome_eq chain.prepareEnd w.endClear) inv ∧
      inv.signedFlow =
        ((Diagonalization.build (piece.eval piece.start)
            (piece.eval_hermitian chain.headHermitian piece.start)).signCounts.negative : Int) -
          ((Diagonalization.build (chain.lastPiece.eval chain.lastPiece.stop)
            (chain.lastPiece.eval_hermitian chain.lastHermitian chain.lastPiece.stop)).signCounts.negative : Int) :=
  w.prepareIsolated_succeeds_of_witness w.sufficientRequest rfl (Nat.le_refl _) (Nat.le_refl _)

end IsolatedPathWitness

end Purelib.LinearAlgebra.SpectralFlow
