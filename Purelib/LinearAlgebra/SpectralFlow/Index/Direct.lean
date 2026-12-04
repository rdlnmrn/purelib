module

public import Purelib.LinearAlgebra.SpectralFlow.Suspension
public import Purelib.LinearAlgebra.SpectralFlow.Crossings.HigherOrder
public import Purelib.Polynomial.Laurent.Matrix
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Sum.Indexed
import Purelib.Data.Gaussian.Power
import Purelib.Data.Int.Arithmetic
import Purelib.Data.Int.Order
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.LinearAlgebra.Matrix.Determinant.Operations
import Purelib.Polynomial.Clearance.Circle
import Purelib.Polynomial.Winding.Circle.Comparison
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Direct non-diagonalized matrix Laurent suspension bridge

Constructs the coupled `n × n` matrix Laurent suspension symbol
`S_{A, B}(z) = ((B - A + 2 I)/4) z + (A + B)/2 + ((B - A - 2 I)/4) z⁻¹`
directly from endpoint-clear Hermitian matrices `(A, B)` without pre-diagonalizing
`A` or `B`. On `z = x + i y ∈ S¹`, `S_{A, B}(z) = ((1 - x)/2) A + ((1 + x)/2) B + i y I`
retains a uniform positive action gap and determinant clearance on the entire rational
unit circle, yielding a complete `MatrixComparison (directSuspensionSymbol A B)` whose
matrix Toeplitz boundary index equals `-suspensionWinding`, `-signedFlow` (both
transverse and higher-order isolated), and `-(negInertia(A) - negInertia(B))`.
-/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Index.Direct

open Purelib.Data
open Rat.Fraction (Rational)
open Rat.Fraction.Order
open Rat.Fraction.Order.Arithmetic
open Rat.Fraction.Order.Field
open Gaussian.Basic (Canonical conj)
open Gaussian.Basic.Canonical (normSq_zero)
open Gaussian.Norm.Basic (normSq)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_add sumFin_mul_left)
open Purelib.Algebra.FiniteSum.Rational.Order (weight_le_sum)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix (matrixOfFn matrixOfFn_apply)
open Purelib.LinearAlgebra.Matrix.Multiplication (matrixVector matrixVector_apply scaleIdentity scaleIdentity_apply)
open Purelib.LinearAlgebra.Matrix.Determinant.Laplace
open Purelib.LinearAlgebra.Matrix.Hermitian
open Purelib.LinearAlgebra.Matrix.Hermitian.Diagonalization (EndpointClear)
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.LinearAlgebra.Gaussian
open Purelib.LinearAlgebra.SpectralFlow
open Purelib.LinearAlgebra.SpectralFlow.Suspension
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Laurent.Basic (LaurentPolynomial)
open Purelib.Polynomial.Laurent.Matrix
open Purelib.Polynomial.Clearance.Circle (Certificate)
open Purelib.RationalFunctions.Curve.Canonical.Circle
open Purelib.Data.Int.Arithmetic (eq_of_mul_eq_mul_left)
open Purelib.Polynomial.Winding.Circle.Comparison (raw_eq_of_positiveDot raw_eq_of_close)

/-! ## Elementary rational and unit-circle helpers -/

/-- Division by a positive rational preserves weak inequality. -/
private theorem div_le_div_right_pos {a b d : Rational} (h : a ≤ b) (hd : 0 < d) :
    a / d ≤ b / d := by
  rw [Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct]
  exact mul_le_mul_of_nonneg_right_direct h (inv_pos_direct hd).le

/-- Any rational unit-circle point `z` (`z.normSq = 1`) satisfies `-1 ≤ z.re ≤ 1` and `z.im^2 ≤ 1`. -/
private theorem unit_coords_bounds {z : Canonical} (hUnit : z.normSq = 1) :
    (-1 : Rational) ≤ z.re ∧ z.re ≤ 1 ∧ z.im ^ 2 ≤ 1 := by
  have hXY : z.re ^ 2 + z.im ^ 2 = 1 := by
    change z.re * z.re + z.im * z.im = 1 at hUnit
    rw [pow_two, pow_two]; exact hUnit
  have hYSqLe : z.im ^ 2 ≤ 1 := by
    have h := add_le_add_direct (sq_nonneg_direct z.re) (Basic.le_refl (z.im ^ 2))
    rw [zero_add, hXY] at h; exact h
  have hXSqLe : z.re ^ 2 ≤ 1 := by
    have h := add_le_add_direct (Basic.le_refl (z.re ^ 2)) (sq_nonneg_direct z.im)
    rw [add_zero, hXY] at h; exact h
  refine ⟨?_, ?_, hYSqLe⟩
  · cases Basic.le_total (-1 : Rational) z.re with
    | inl h => exact h
    | inr h =>
        have h1 : (1 : Rational) ≤ -z.re := by have := neg_le_neg_direct h; rwa [neg_neg] at this
        have h1Sq : (1 : Rational) ≤ z.re ^ 2 := by
          have hm := mul_le_mul_direct h1 h1 (by decide : (0 : Rational) ≤ 1)
            ((by decide : (0 : Rational) ≤ 1).trans h1)
          have hEq : (-z.re) * (-z.re) = z.re ^ 2 := by ring1
          rw [one_mul, hEq] at hm; exact hm
        have hEq1 : z.re ^ 2 = 1 := Basic.le_antisymm (z.re ^ 2) 1 hXSqLe h1Sq
        have hZero : (-z.re - 1) * (-z.re + 1) = 0 := by
          calc (-z.re - 1) * (-z.re + 1) = z.re ^ 2 - 1 := by ring1
            _ = 1 - 1 := by rw [hEq1]
            _ = 0 := by ring1
        have hPosP : 0 < -z.re + 1 :=
          (by decide : (0 : Rational) < 1 + 1).trans_le (add_le_add_direct h1 (Basic.le_refl (1 : Rational)))
        have hZ1 : -z.re - 1 = 0 :=
          Rat.Fraction.Field.mul_right_cancel_of_ne hPosP.ne.symm (hZero.trans (zero_mul _).symm)
        have hEq : z.re = -1 := by
          calc z.re = -((-z.re - 1) + 1) := by ring1
            _ = -(0 + 1) := by rw [hZ1]
            _ = -1 := by ring1
        rw [hEq]
  · cases Basic.le_total z.re 1 with
    | inl h => exact h
    | inr h =>
        have h1Sq : (1 : Rational) ≤ z.re ^ 2 := by
          have hm := mul_le_mul_direct h h (by decide : (0 : Rational) ≤ 1)
            ((by decide : (0 : Rational) ≤ 1).trans h)
          rwa [one_mul, ← pow_two] at hm
        have hEq1 : z.re ^ 2 = 1 := Basic.le_antisymm (z.re ^ 2) 1 hXSqLe h1Sq
        have hZero : (z.re - 1) * (z.re + 1) = 0 := by
          calc (z.re - 1) * (z.re + 1) = z.re ^ 2 - 1 := by ring1
            _ = 1 - 1 := by rw [hEq1]
            _ = 0 := by ring1
        have hPosP : 0 < z.re + 1 :=
          (by decide : (0 : Rational) < 1 + 1).trans_le (add_le_add_direct h (Basic.le_refl (1 : Rational)))
        have hZ1 : z.re - 1 = 0 :=
          Rat.Fraction.Field.mul_right_cancel_of_ne hPosP.ne.symm (hZero.trans (zero_mul _).symm)
        have hEq : z.re = 1 := by
          calc z.re = (z.re - 1) + 1 := by ring1
            _ = 0 + 1 := by rw [hZ1]
            _ = 1 := by ring1
        rw [hEq]

/-- On `S¹`, both affine weights `(1 - z.re)/2` and `(1 + z.re)/2` have quadrance at most `1`. -/
private theorem unit_mix_weights_le_one {z : Canonical} (hUnit : z.normSq = 1) :
    normSq (⟨(1 - z.re) / 2, 0⟩ : Canonical) ≤ 1 ∧ normSq (⟨(1 + z.re) / 2, 0⟩ : Canonical) ≤ 1 := by
  have ⟨hLo, hHi, _⟩ := unit_coords_bounds hUnit
  constructor
  · rw [Gaussian.Norm.Basic.normSq_eq_canonical]
    change (1 - z.re) / 2 * ((1 - z.re) / 2) + 0 * 0 ≤ 1
    rw [mul_zero, add_zero]
    have h0 : 0 ≤ (1 - z.re) / 2 := div_nonneg_direct (sub_nonneg_direct hHi) (by decide)
    have h1 : (1 - z.re) / 2 ≤ 1 := by
      have hNeg : -z.re ≤ 1 := by have := neg_le_neg_direct hLo; rwa [neg_neg] at this
      have h2 : 1 - z.re ≤ 2 := (add_le_add_direct (Basic.le_refl (1 : Rational)) hNeg).trans_eq (by ring1)
      exact (div_le_div_right_pos h2 (by decide : (0 : Rational) < 2)).trans_eq (by decide)
    exact (mul_le_mul_direct h1 h1 h0 (by decide : (0 : Rational) ≤ 1)).trans_eq (one_mul 1)
  · rw [Gaussian.Norm.Basic.normSq_eq_canonical]
    change (1 + z.re) / 2 * ((1 + z.re) / 2) + 0 * 0 ≤ 1
    rw [mul_zero, add_zero]
    have h0 : 0 ≤ (1 + z.re) / 2 := by
      have h := add_le_add_direct (Basic.le_refl (1 : Rational)) hLo
      rw [show (1 : Rational) + -1 = 0 by decide] at h
      exact div_nonneg_direct h (by decide)
    have h1 : (1 + z.re) / 2 ≤ 1 := by
      have h2 : 1 + z.re ≤ 2 := (add_le_add_direct (Basic.le_refl (1 : Rational)) hHi).trans_eq (by ring1)
      exact (div_le_div_right_pos h2 (by decide : (0 : Rational) < 2)).trans_eq (by decide)
    exact (mul_le_mul_direct h1 h1 h0 (by decide : (0 : Rational) ≤ 1)).trans_eq (one_mul 1)

/-! ## Direct coupled matrix Laurent suspension symbol -/

/-- Entry `(r, c)` of the direct non-diagonalized suspension matrix Laurent symbol
`S_{A, B}(z) = ((B - A + 2 I)/4) z + (A + B)/2 + ((B - A - 2 I)/4) z⁻¹`. -/
@[expose] def directSuspensionEntry {n : Nat} (A B : SquareMatrix Canonical n) (r c : Fin n) :
    LaurentPolynomial :=
  let idRC : Canonical := if r = c then 1 else 0
  let q14 : Canonical := ⟨(1 : Rational) / 4, 0⟩
  let q12 : Canonical := ⟨(1 : Rational) / 2, 0⟩
  let c1 : Canonical := q14 * (B r c - A r c + (⟨2, 0⟩ : Canonical) * idRC)
  let c0 : Canonical := q12 * (A r c + B r c)
  let cm1 : Canonical := q14 * (B r c - A r c - (⟨2, 0⟩ : Canonical) * idRC)
  ⟨[⟨c1, .nonnegative 1⟩, ⟨c0, .nonnegative 0⟩, ⟨cm1, .negative 0⟩]⟩

/-- Direct coupled `n × n` matrix Laurent suspension symbol built directly from `(A, B)`
without pre-diagonalizing either endpoint. -/
@[expose] def directSuspensionSymbol {n : Nat} (A B : SquareMatrix Canonical n) : MatrixLaurent n :=
  ⟨matrixOfFn (directSuspensionEntry A B)⟩

/-- Real affine mixture `((1 - x)/2) A + ((1 + x)/2) B` appearing as the Hermitian real part of
`directSuspensionSymbol A B` on the unit circle `z = x + i y`. -/
@[expose] def mixMatrix {n : Nat} (A B : SquareMatrix Canonical n) (x : Rational) : SquareMatrix Canonical n :=
  matrixOfFn fun r c => ⟨(1 - x) / 2, 0⟩ * A r c + ⟨(1 + x) / 2, 0⟩ * B r c

/-- Entrywise readback of `mixMatrix`. -/
theorem mixMatrix_apply {n : Nat} (A B : SquareMatrix Canonical n) (x : Rational) (r c : Fin n) :
    mixMatrix A B x r c = ⟨(1 - x) / 2, 0⟩ * A r c + ⟨(1 + x) / 2, 0⟩ * B r c :=
  matrixOfFn_apply _ r c

/-- `mixMatrix A B x` is Hermitian for every real rational `x` whenever `A` and `B` are Hermitian. -/
theorem mixMatrix_hermitian {n : Nat} {A B : SquareMatrix Canonical n}
    (hA : IsHermitian A) (hB : IsHermitian B) (x : Rational) :
    IsHermitian (mixMatrix A B x) := by
  intro r c
  rw [mixMatrix_apply, mixMatrix_apply]
  have hcA : A r c = conj (A c r) := hA r c
  have hcB : B r c = conj (B c r) := hB r c
  rw [hcA, hcB]
  apply Gaussian.Basic.ext
  · change ((1 - x) / 2 * (A c r).re - 0 * -(A c r).im) + ((1 + x) / 2 * (B c r).re - 0 * -(B c r).im) =
      ((1 - x) / 2 * (A c r).re - 0 * (A c r).im) + ((1 + x) / 2 * (B c r).re - 0 * (B c r).im)
    ring1
  · change ((1 - x) / 2 * -(A c r).im + 0 * (A c r).re) + ((1 + x) / 2 * -(B c r).im + 0 * (B c r).re) =
      -(((1 - x) / 2 * (A c r).im + 0 * (A c r).re) + ((1 + x) / 2 * (B c r).im + 0 * (B c r).re))
    ring1

/-- On every rational unit-circle point `z = x + i y` (`z.normSq = 1`),
`(directSuspensionSymbol A B).eval z = shifted (mixMatrix A B z.re) ⟨0, -z.im⟩`
(`= ((1 - x)/2) A + ((1 + x)/2) B + i y I`). -/
theorem eval_directSuspensionSymbol_unit {n : Nat} (A B : SquareMatrix Canonical n)
    {z : Canonical} (hUnit : z.normSq = 1) :
    (directSuspensionSymbol A B).eval z = shifted (mixMatrix A B z.re) ⟨0, -z.im⟩ := by
  have hInv : z⁻¹ = conj z :=
    inv_eq_conj_of_unit ((Gaussian.Norm.Basic.normSq_eq_canonical z).trans hUnit)
  apply SquareMatrix.matrix_ext; intro r c
  rw [MatrixLaurent.eval_apply]
  unfold directSuspensionSymbol shifted
  rw [matrixOfFn_apply, SquareMatrix.add_apply, mixMatrix_apply, scaleIdentity_apply]
  change (⟨(1 : Rational) / 4, 0⟩ * (B r c - A r c + (⟨2, 0⟩ : Canonical) * (if r = c then 1 else 0))) * z ^ 1 +
      ((⟨(1 : Rational) / 2, 0⟩ * (A r c + B r c)) * z ^ 0 +
      ((⟨(1 : Rational) / 4, 0⟩ *
        (B r c - A r c - (⟨2, 0⟩ : Canonical) * (if r = c then 1 else 0))) * (z ^ 1)⁻¹ + 0)) = _
  rw [pow_one, pow_zero, hInv]
  by_cases hrc : r = c
  · rw [ite_eq_left hrc, ite_eq_left hrc]
    apply Gaussian.Basic.ext
    · change ((((1 : Rational) / 4 * ((B r c).re - (A r c).re + (2 * 1 - 0 * 0)) -
          0 * ((B r c).im - (A r c).im + (2 * 0 + 0 * 1))) * z.re -
          ((1 : Rational) / 4 * ((B r c).im - (A r c).im + (2 * 0 + 0 * 1)) +
          0 * ((B r c).re - (A r c).re + (2 * 1 - 0 * 0))) * z.im) +
        ((((1 : Rational) / 2 * ((A r c).re + (B r c).re) - 0 * ((A r c).im + (B r c).im)) * 1 -
          ((1 : Rational) / 2 * ((A r c).im + (B r c).im) + 0 * ((A r c).re + (B r c).re)) * 0) +
        ((((1 : Rational) / 4 * ((B r c).re - (A r c).re - (2 * 1 - 0 * 0)) -
          0 * ((B r c).im - (A r c).im - (2 * 0 + 0 * 1))) * z.re -
          ((1 : Rational) / 4 * ((B r c).im - (A r c).im - (2 * 0 + 0 * 1)) +
          0 * ((B r c).re - (A r c).re - (2 * 1 - 0 * 0))) * (-z.im)) + 0))) =
        (((1 - z.re) / 2 * (A r c).re - 0 * (A r c).im) +
         ((1 + z.re) / 2 * (B r c).re - 0 * (B r c).im)) + (-0)
      rw [Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct,
        Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct]
      have h42 : (4 : Rational)⁻¹ * 2 = (2 : Rational)⁻¹ := by decide
      calc
        _ = ((4 : Rational)⁻¹ * 2) * (z.re * ((B r c).re - (A r c).re)) +
              (2 : Rational)⁻¹ * ((A r c).re + (B r c).re) := by ring1
        _ = (2 : Rational)⁻¹ * (z.re * ((B r c).re - (A r c).re)) +
              (2 : Rational)⁻¹ * ((A r c).re + (B r c).re) := by rw [h42]
        _ = _ := by ring1
    · change ((((1 : Rational) / 4 * ((B r c).re - (A r c).re + (2 * 1 - 0 * 0)) -
          0 * ((B r c).im - (A r c).im + (2 * 0 + 0 * 1))) * z.im +
          ((1 : Rational) / 4 * ((B r c).im - (A r c).im + (2 * 0 + 0 * 1)) +
          0 * ((B r c).re - (A r c).re + (2 * 1 - 0 * 0))) * z.re) +
        ((((1 : Rational) / 2 * ((A r c).re + (B r c).re) - 0 * ((A r c).im + (B r c).im)) * 0 +
          ((1 : Rational) / 2 * ((A r c).im + (B r c).im) + 0 * ((A r c).re + (B r c).re)) * 1) +
        ((((1 : Rational) / 4 * ((B r c).re - (A r c).re - (2 * 1 - 0 * 0)) -
          0 * ((B r c).im - (A r c).im - (2 * 0 + 0 * 1))) * (-z.im) +
          ((1 : Rational) / 4 * ((B r c).im - (A r c).im - (2 * 0 + 0 * 1)) +
          0 * ((B r c).re - (A r c).re - (2 * 1 - 0 * 0))) * z.re) + 0))) =
        (((1 - z.re) / 2 * (A r c).im + 0 * (A r c).re) +
         ((1 + z.re) / 2 * (B r c).im + 0 * (B r c).re)) + (-(-z.im))
      rw [Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct,
        Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct]
      have h42 : (4 : Rational)⁻¹ * 2 = (2 : Rational)⁻¹ := by decide
      have h44 : (4 : Rational)⁻¹ * 4 = 1 := by decide
      calc
        _ = ((4 : Rational)⁻¹ * 4) * z.im +
              ((4 : Rational)⁻¹ * 2) * (z.re * ((B r c).im - (A r c).im)) +
              (2 : Rational)⁻¹ * ((A r c).im + (B r c).im) := by ring1
        _ = 1 * z.im + (2 : Rational)⁻¹ * (z.re * ((B r c).im - (A r c).im)) +
              (2 : Rational)⁻¹ * ((A r c).im + (B r c).im) := by rw [h44, h42]
        _ = _ := by ring1
  · rw [ite_eq_right hrc, ite_eq_right hrc]
    apply Gaussian.Basic.ext
    · change ((((1 : Rational) / 4 * ((B r c).re - (A r c).re + (2 * 0 - 0 * 0)) -
          0 * ((B r c).im - (A r c).im + (2 * 0 + 0 * 0))) * z.re -
          ((1 : Rational) / 4 * ((B r c).im - (A r c).im + (2 * 0 + 0 * 0)) +
          0 * ((B r c).re - (A r c).re + (2 * 0 - 0 * 0))) * z.im) +
        ((((1 : Rational) / 2 * ((A r c).re + (B r c).re) - 0 * ((A r c).im + (B r c).im)) * 1 -
          ((1 : Rational) / 2 * ((A r c).im + (B r c).im) + 0 * ((A r c).re + (B r c).re)) * 0) +
        ((((1 : Rational) / 4 * ((B r c).re - (A r c).re - (2 * 0 - 0 * 0)) -
          0 * ((B r c).im - (A r c).im - (2 * 0 + 0 * 0))) * z.re -
          ((1 : Rational) / 4 * ((B r c).im - (A r c).im - (2 * 0 + 0 * 0)) +
          0 * ((B r c).re - (A r c).re - (2 * 0 - 0 * 0))) * (-z.im)) + 0))) =
        (((1 - z.re) / 2 * (A r c).re - 0 * (A r c).im) +
         ((1 + z.re) / 2 * (B r c).re - 0 * (B r c).im)) + 0
      rw [Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct,
        Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct]
      have h42 : (4 : Rational)⁻¹ * 2 = (2 : Rational)⁻¹ := by decide
      calc
        _ = ((4 : Rational)⁻¹ * 2) * (z.re * ((B r c).re - (A r c).re)) +
              (2 : Rational)⁻¹ * ((A r c).re + (B r c).re) := by ring1
        _ = (2 : Rational)⁻¹ * (z.re * ((B r c).re - (A r c).re)) +
              (2 : Rational)⁻¹ * ((A r c).re + (B r c).re) := by rw [h42]
        _ = _ := by ring1
    · change ((((1 : Rational) / 4 * ((B r c).re - (A r c).re + (2 * 0 - 0 * 0)) -
          0 * ((B r c).im - (A r c).im + (2 * 0 + 0 * 0))) * z.im +
          ((1 : Rational) / 4 * ((B r c).im - (A r c).im + (2 * 0 + 0 * 0)) +
          0 * ((B r c).re - (A r c).re + (2 * 0 - 0 * 0))) * z.re) +
        ((((1 : Rational) / 2 * ((A r c).re + (B r c).re) - 0 * ((A r c).im + (B r c).im)) * 0 +
          ((1 : Rational) / 2 * ((A r c).im + (B r c).im) + 0 * ((A r c).re + (B r c).re)) * 1) +
        ((((1 : Rational) / 4 * ((B r c).re - (A r c).re - (2 * 0 - 0 * 0)) -
          0 * ((B r c).im - (A r c).im - (2 * 0 + 0 * 0))) * (-z.im) +
          ((1 : Rational) / 4 * ((B r c).im - (A r c).im - (2 * 0 + 0 * 0)) +
          0 * ((B r c).re - (A r c).re - (2 * 0 - 0 * 0))) * z.re) + 0))) =
        (((1 - z.re) / 2 * (A r c).im + 0 * (A r c).re) +
         ((1 + z.re) / 2 * (B r c).im + 0 * (B r c).re)) + 0
      rw [Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct,
        Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct]
      have h42 : (4 : Rational)⁻¹ * 2 = (2 : Rational)⁻¹ := by decide
      calc
        _ = ((4 : Rational)⁻¹ * 2) * (z.re * ((B r c).im - (A r c).im)) +
              (2 : Rational)⁻¹ * ((A r c).im + (B r c).im) := by ring1
        _ = (2 : Rational)⁻¹ * (z.re * ((B r c).im - (A r c).im)) +
              (2 : Rational)⁻¹ * ((A r c).im + (B r c).im) := by rw [h42]
        _ = _ := by ring1

/-! ## Uniform whole-circle action gap and determinant lower bound -/

/-- Operator-norm quadrance bound: `‖M v‖² ≤ n * Norm.matrix M * ‖v‖²`. -/
theorem vector_matrixVector_le {n : Nat} (M : SquareMatrix Canonical n) (v : Data.Vector Canonical n) :
    Norm.vector (matrixVector M v) ≤ (n : Rational) * Norm.matrix M * Norm.vector v := by
  have hRow (r : Fin n) :
      normSq (matrixVector M v r) ≤ (n : Rational) * Norm.vector (M r) * Norm.vector v := by
    rw [matrixVector_apply]
    have hTerms (c : Fin n) : normSq (M r c * v c) ≤ Norm.vector (M r) * normSq (v c) := by
      rw [Gaussian.Norm.Basic.normSq_mul]
      exact mul_le_mul_of_nonneg_right_direct (Norm.coordinate_le_vector (M r) c)
        (Gaussian.Norm.Basic.normSq_nonneg (v c))
    have hSum := Gaussian.Norm.Sum.Indexed.normSq_sumFin_le_count_mul_sumFin
      (fun c : Fin n => M r c * v c) (fun c => Norm.vector (M r) * normSq (v c)) hTerms
    have hFact : sumFin (fun c : Fin n => Norm.vector (M r) * normSq (v c)) =
        Norm.vector (M r) * Norm.vector v := by
      change sumFin (fun c : Fin n => Norm.vector (M r) * normSq (v c)) =
        Norm.vector (M r) * sumFin (fun c : Fin n => normSq (v c))
      exact sumFin_mul_left (Norm.vector (M r)) (fun c : Fin n => normSq (v c))
    rw [hFact] at hSum
    exact hSum.trans_eq (by ring1)
  have hSumAll : sumFin (fun r : Fin n => normSq (matrixVector M v r)) ≤
      sumFin (fun r : Fin n => (n : Rational) * Norm.vector (M r) * Norm.vector v) :=
    sumFin_le hRow
  have hPull : sumFin (fun r : Fin n => (n : Rational) * Norm.vector (M r) * Norm.vector v) =
      (n : Rational) * Norm.matrix M * Norm.vector v := by
    have hCongr : sumFin (fun r : Fin n => (n : Rational) * Norm.vector (M r) * Norm.vector v) =
        sumFin (fun r : Fin n => ((n : Rational) * Norm.vector v) * Norm.vector (M r)) :=
      sumFin_congr fun r => by ring1
    rw [hCongr, sumFin_mul_left]
    change ((n : Rational) * Norm.vector v) * Norm.matrix M = _
    ring1
  exact hSumAll.trans_eq hPull

/-- Reverse triangle inequality for vector quadrance:
`Norm.vector u ≤ 2 * Norm.vector (u + w) + 2 * Norm.vector w`. -/
private theorem vector_norm_le_two_add {n : Nat} (u w : Data.Vector Canonical n) :
    Norm.vector u ≤
      2 * Norm.vector (Data.Vector.Basic.vectorOfFn fun i => u i + w i) + 2 * Norm.vector w := by
  have hCoord (i : Fin n) : normSq (u i) ≤ 2 * normSq (u i + w i) + 2 * normSq (w i) := by
    have hEq : u i = (u i + w i) + (-w i) := by ring1
    have h2 := normSq_add_le_two (u i + w i) (-w i)
    have hNeg : normSq (-w i) = normSq (w i) := by
      rw [Gaussian.Norm.Basic.normSq_eq_canonical, Gaussian.Norm.Basic.normSq_eq_canonical]
      change (-(w i).re) * (-(w i).re) + (-(w i).im) * (-(w i).im) =
        (w i).re * (w i).re + (w i).im * (w i).im
      ring1
    rw [← hEq, hNeg] at h2
    exact h2
  have hSum : sumFin (fun i : Fin n => normSq (u i)) ≤
      sumFin (fun i : Fin n => 2 * normSq (u i + w i) + 2 * normSq (w i)) :=
    sumFin_le hCoord
  have hRhs : sumFin (fun i : Fin n => 2 * normSq (u i + w i) + 2 * normSq (w i)) =
      2 * Norm.vector (Data.Vector.Basic.vectorOfFn fun i => u i + w i) + 2 * Norm.vector w := by
    rw [sumFin_add, sumFin_mul_left, sumFin_mul_left]
    have hCong : sumFin (fun i : Fin n => normSq (u i + w i)) =
        sumFin (fun i : Fin n => normSq (Data.Vector.Basic.vectorOfFn (fun j => u j + w j) i)) :=
      sumFin_congr fun i => by rw [Data.Vector.Basic.vectorOfFn_apply]
    rw [hCong]; rfl
  exact hSum.trans_eq hRhs

/-- Uniform positive action-gap floor for `directSuspensionSymbol A B` on the entire rational
unit circle from endpoint action gaps `gA, gB > 0` and operator-norm bounds `cA, cB ≥ 0`. -/
@[expose] def directGapOfBounds (gA gB cA cB : Rational) : Rational :=
  min (min (gA / 16) (gA / (4 * (1 + cB)))) (min (gB / 16) (gB / (4 * (1 + cA))))

/-- `directGapOfBounds` is strictly positive whenever `gA, gB > 0` and `cA, cB ≥ 0`. -/
theorem directGapOfBounds_pos {gA gB cA cB : Rational}
    (gAPos : 0 < gA) (gBPos : 0 < gB) (cANonneg : 0 ≤ cA) (cBNonneg : 0 ≤ cB) :
    0 < directGapOfBounds gA gB cA cB := by
  have minPos : ∀ (a b : Rational), 0 < a → 0 < b → 0 < min a b := fun a b ha hb => by
    cases Basic.le_total a b with
    | inl h => rw [Basic.min_eq_left h]; exact ha
    | inr h => rw [Basic.min_eq_right h]; exact hb
  have h1cB : (0 : Rational) < 1 + cB := by
    have h := add_le_add_direct (Basic.le_refl (1 : Rational)) cBNonneg
    rw [add_zero] at h; exact (by decide : (0 : Rational) < 1).trans_le h
  have h1cA : (0 : Rational) < 1 + cA := by
    have h := add_le_add_direct (Basic.le_refl (1 : Rational)) cANonneg
    rw [add_zero] at h; exact (by decide : (0 : Rational) < 1).trans_le h
  unfold directGapOfBounds
  exact minPos _ _
    (minPos _ _ (div_pos_direct gAPos (by decide)) (div_pos_direct gAPos (mul_pos_direct (by decide) h1cB)))
    (minPos _ _ (div_pos_direct gBPos (by decide)) (div_pos_direct gBPos (mul_pos_direct (by decide) h1cA)))

/-- Core half-circle coercive inequality: whenever `α ≥ 1/2`, `0 ≤ β`, `2 * β ≤ y^2`, `y^2 ≤ 1`,
`gP * ‖v‖² ≤ ‖P v‖²`, `‖Q v‖² ≤ cQ * ‖v‖²`, and `g ≤ min(gP/16, gP/(4*(1+cQ)))`,
`g * ‖v‖² ≤ ‖(α P + β Q) v‖² + y^2 * ‖v‖²`. -/
private theorem halfCircle_action_gap {n : Nat}
    (P Q : SquareMatrix Canonical n) {gP cQ g α β y : Rational}
    (gPPos : 0 < gP) (cQNonneg : 0 ≤ cQ)
    (hAlpha : (1 : Rational) / 2 ≤ α) (hBetaNonneg : 0 ≤ β)
    (h2Beta : 2 * β ≤ y ^ 2) (hYSqLe : y ^ 2 ≤ 1)
    (hG1 : g ≤ gP / 16) (hG2 : g ≤ gP / (4 * (1 + cQ)))
    (gapP : ∀ v, gP * Norm.vector v ≤ Norm.vector (matrixVector P v))
    (boundQ : ∀ v, Norm.vector (matrixVector Q v) ≤ cQ * Norm.vector v)
    (v : Data.Vector Canonical n) :
    g * Norm.vector v ≤
      Norm.vector (Data.Vector.Basic.vectorOfFn fun i =>
        ⟨α, 0⟩ * matrixVector P v i + ⟨β, 0⟩ * matrixVector Q v i) + y ^ 2 * Norm.vector v := by
  let mixV : Data.Vector Canonical n := Data.Vector.Basic.vectorOfFn fun i =>
    ⟨α, 0⟩ * matrixVector P v i + ⟨β, 0⟩ * matrixVector Q v i
  change g * Norm.vector v ≤ Norm.vector mixV + y ^ 2 * Norm.vector v
  have vNonneg : 0 ≤ Norm.vector v := Norm.vector_nonnegative v
  cases Basic.le_total g (y ^ 2) with
  | inl hGy =>
      have h1 := mul_le_mul_of_nonneg_right_direct hGy vNonneg
      have h2 := add_le_add_direct (Norm.vector_nonnegative mixV) h1
      rwa [zero_add] at h2
  | inr hYg =>
      let u : Data.Vector Canonical n := Data.Vector.Basic.vectorOfFn fun i => ⟨α, 0⟩ * matrixVector P v i
      let w : Data.Vector Canonical n := Data.Vector.Basic.vectorOfFn fun i => ⟨β, 0⟩ * matrixVector Q v i
      have hSame : (Data.Vector.Basic.vectorOfFn fun i => u i + w i) = mixV := by
        apply Data.Vector.Basic.vector_ext; intro i
        rw [Data.Vector.Basic.vectorOfFn_apply, Data.Vector.Basic.vectorOfFn_apply,
          Data.Vector.Basic.vectorOfFn_apply, Data.Vector.Basic.vectorOfFn_apply]
      have hRev := vector_norm_le_two_add u w
      rw [hSame] at hRev
      have hNormScale : ∀ (s : Rational) (x : Data.Vector Canonical n),
          Norm.vector (Data.Vector.Basic.vectorOfFn fun i => (⟨s, 0⟩ : Canonical) * x i) =
            s ^ 2 * Norm.vector x := fun s x => by
        unfold Norm.vector
        have hC : sumFin (fun i : Fin n => normSq (Data.Vector.Basic.vectorOfFn
            (fun j => (⟨s, 0⟩ : Canonical) * x j) i)) =
            sumFin (fun i : Fin n => s ^ 2 * normSq (x i)) := by
          apply sumFin_congr; intro i
          rw [Data.Vector.Basic.vectorOfFn_apply, Gaussian.Norm.Basic.normSq_mul,
            Gaussian.Norm.Basic.normSq_eq_canonical ⟨s, 0⟩]
          change (s * s + 0 * 0) * normSq (x i) = s ^ 2 * normSq (x i)
          ring1
        rw [hC, sumFin_mul_left]
      have hUNorm : Norm.vector u = α ^ 2 * Norm.vector (matrixVector P v) := hNormScale α (matrixVector P v)
      have hWNorm : Norm.vector w = β ^ 2 * Norm.vector (matrixVector Q v) := hNormScale β (matrixVector Q v)
      have hAlphaSq : (1 : Rational) / 4 ≤ α ^ 2 := by
        have h0 : (0 : Rational) ≤ (1 : Rational) / 2 := by decide
        have h := mul_le_mul_direct hAlpha hAlpha h0 (h0.trans hAlpha)
        have hL : (1 : Rational) / 2 * ((1 : Rational) / 2) = (1 : Rational) / 4 := by decide
        rw [hL, ← pow_two] at h; exact h
      have hULow : (gP / 4) * Norm.vector v ≤ Norm.vector u := by
        rw [hUNorm]
        have h1 := mul_le_mul_of_nonneg_right_direct hAlphaSq (Norm.vector_nonnegative (matrixVector P v))
        have h2 := mul_le_mul_of_nonneg_left_direct (gapP v) (by decide : (0 : Rational) ≤ (1 : Rational) / 4)
        have hEq : (gP / 4) * Norm.vector v = (1 : Rational) / 4 * (gP * Norm.vector v) := by
          rw [Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct]; ring1
        rw [hEq]; exact h2.trans h1
      have hBetaSq : 4 * β ^ 2 ≤ y ^ 2 := by
        have h4 : (2 * β) * (2 * β) ≤ y ^ 2 * y ^ 2 :=
          mul_le_mul_direct h2Beta h2Beta (mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) hBetaNonneg)
            (sq_nonneg_direct y)
        have hY4 : y ^ 2 * y ^ 2 ≤ y ^ 2 := by
          have h := mul_le_mul_of_nonneg_left_direct hYSqLe (sq_nonneg_direct y)
          rwa [mul_one] at h
        have hEq : 4 * β ^ 2 = (2 * β) * (2 * β) := by ring1
        rw [hEq]; exact h4.trans hY4
      have h4Beta : 4 * β ^ 2 ≤ gP / (4 * (1 + cQ)) := hBetaSq.trans (hYg.trans hG2)
      have h1cQPos : (0 : Rational) < 1 + cQ := by
        have h := add_le_add_direct (Basic.le_refl (1 : Rational)) cQNonneg
        rw [add_zero] at h; exact (by decide : (0 : Rational) < 1).trans_le h
      have h4BetaCQ : 4 * β ^ 2 * cQ ≤ gP / 4 := by
        have hMul := mul_le_mul_of_nonneg_right_direct h4Beta cQNonneg
        have hFrac : gP / (4 * (1 + cQ)) * cQ ≤ gP / 4 := by
          have hCLe : cQ ≤ 1 + cQ := by
            have h := add_le_add_direct (by decide : (0 : Rational) ≤ 1) (Basic.le_refl cQ)
            rwa [zero_add] at h
          have hDPos : (0 : Rational) < 4 * (1 + cQ) := mul_pos_direct (by decide) h1cQPos
          have hInvNonneg : 0 ≤ (4 * (1 + cQ))⁻¹ := (inv_pos_direct hDPos).le
          rw [Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct]
          have hStep := mul_le_mul_of_nonneg_left_direct hCLe (mul_nonneg_direct gPPos.le hInvNonneg)
          have hCancelInv : (4 * (1 + cQ))⁻¹ * (1 + cQ) = (4 : Rational)⁻¹ := by
            apply Rat.Fraction.Field.mul_right_cancel_of_ne (by decide : (4 : Rational) ≠ 0)
            calc
              (4 * (1 + cQ))⁻¹ * (1 + cQ) * 4 = (4 * (1 + cQ))⁻¹ * (4 * (1 + cQ)) := by ring1
              _ = 1 := Rat.Fraction.Field.inv_mul_cancel _ hDPos.ne.symm
              _ = (4 : Rational)⁻¹ * 4 := (Rat.Fraction.Field.inv_mul_cancel 4 (by decide)).symm
          have hCancel : gP * (4 * (1 + cQ))⁻¹ * (1 + cQ) = gP * (4 : Rational)⁻¹ := by
            calc
              gP * (4 * (1 + cQ))⁻¹ * (1 + cQ) = gP * ((4 * (1 + cQ))⁻¹ * (1 + cQ)) := by ring1
              _ = gP * (4 : Rational)⁻¹ := by rw [hCancelInv]
          exact hStep.trans_eq hCancel
        exact hMul.trans hFrac
      have hWUpper : 2 * Norm.vector w ≤ (gP / 8) * Norm.vector v := by
        rw [hWNorm]
        have h1 := mul_le_mul_of_nonneg_left_direct (boundQ v) (sq_nonneg_direct β)
        have h2 := mul_le_mul_of_nonneg_left_direct h1 (by decide : (0 : Rational) ≤ 2)
        have hHalfCQ : 2 * β ^ 2 * cQ ≤ gP / 8 := by
          have h := mul_le_mul_of_nonneg_left_direct h4BetaCQ (by decide : (0 : Rational) ≤ (1 : Rational) / 2)
          have hL : (1 : Rational) / 2 * (4 * β ^ 2 * cQ) = 2 * β ^ 2 * cQ := by
            rw [Rat.Fraction.Field.div_eq_mul_inv_direct]
            have hc : (2 : Rational)⁻¹ * 4 = 2 := by decide
            calc
              1 * (2 : Rational)⁻¹ * (4 * β ^ 2 * cQ) = ((2 : Rational)⁻¹ * 4) * (β ^ 2 * cQ) := by ring1
              _ = 2 * (β ^ 2 * cQ) := by rw [hc]
              _ = 2 * β ^ 2 * cQ := by ring1
          have hR : (1 : Rational) / 2 * (gP / 4) = gP / 8 := by
            rw [Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct,
              Rat.Fraction.Field.div_eq_mul_inv_direct]
            have hc : (2 : Rational)⁻¹ * (4 : Rational)⁻¹ = (8 : Rational)⁻¹ := by decide
            calc
              1 * (2 : Rational)⁻¹ * (gP * (4 : Rational)⁻¹) = gP * ((2 : Rational)⁻¹ * (4 : Rational)⁻¹) := by ring1
              _ = gP * (8 : Rational)⁻¹ := by rw [hc]
          rwa [hL, hR] at h
        have h3 := mul_le_mul_of_nonneg_right_direct hHalfCQ vNonneg
        exact (h2.trans_eq (by ring1)).trans h3
      have hMain : (gP / 8) * Norm.vector v ≤ 2 * Norm.vector mixV := by
        have hSum8 : (gP / 8) * Norm.vector v + (gP / 8) * Norm.vector v = (gP / 4) * Norm.vector v := by
          rw [Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct]
          have hc : (8 : Rational)⁻¹ + (8 : Rational)⁻¹ = (4 : Rational)⁻¹ := by decide
          calc
            gP * (8 : Rational)⁻¹ * Norm.vector v + gP * (8 : Rational)⁻¹ * Norm.vector v =
                gP * ((8 : Rational)⁻¹ + (8 : Rational)⁻¹) * Norm.vector v := by ring1
            _ = gP * (4 : Rational)⁻¹ * Norm.vector v := by rw [hc]
        have hComb : (gP / 8) * Norm.vector v + 2 * Norm.vector w ≤
            2 * Norm.vector mixV + 2 * Norm.vector w := by
          have hL : (gP / 8) * Norm.vector v + 2 * Norm.vector w ≤ (gP / 4) * Norm.vector v :=
            (add_le_add_direct (Basic.le_refl ((gP / 8) * Norm.vector v)) hWUpper).trans_eq hSum8
          exact (hL.trans hULow).trans hRev
        have hCancel := add_le_add_direct hComb (Basic.le_refl (-(2 * Norm.vector w)))
        exact (by ring1 : (gP / 8) * Norm.vector v =
            (gP / 8) * Norm.vector v + 2 * Norm.vector w + -(2 * Norm.vector w)).trans_le
          (hCancel.trans_eq (by ring1))
      have hDiv2 : (gP / 16) * Norm.vector v ≤ Norm.vector mixV := by
        have h := mul_le_mul_of_nonneg_left_direct hMain (by decide : (0 : Rational) ≤ (1 : Rational) / 2)
        have hL : (1 : Rational) / 2 * ((gP / 8) * Norm.vector v) = (gP / 16) * Norm.vector v := by
          rw [Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct,
            Rat.Fraction.Field.div_eq_mul_inv_direct]
          have hc : (2 : Rational)⁻¹ * (8 : Rational)⁻¹ = (16 : Rational)⁻¹ := by decide
          calc
            1 * (2 : Rational)⁻¹ * (gP * (8 : Rational)⁻¹ * Norm.vector v) =
                gP * ((2 : Rational)⁻¹ * (8 : Rational)⁻¹) * Norm.vector v := by ring1
            _ = gP * (16 : Rational)⁻¹ * Norm.vector v := by rw [hc]
        have hR : (1 : Rational) / 2 * (2 * Norm.vector mixV) = Norm.vector mixV := by
          rw [Rat.Fraction.Field.div_eq_mul_inv_direct]
          have hc : (2 : Rational)⁻¹ * 2 = 1 := by decide
          calc
            1 * (2 : Rational)⁻¹ * (2 * Norm.vector mixV) = ((2 : Rational)⁻¹ * 2) * Norm.vector mixV := by ring1
            _ = 1 * Norm.vector mixV := by rw [hc]
            _ = Norm.vector mixV := one_mul _
        rwa [hL, hR] at h
      have hGStep := (mul_le_mul_of_nonneg_right_direct hG1 vNonneg).trans hDiv2
      have hAddY := add_le_add_direct hGStep (mul_nonneg_direct (sq_nonneg_direct y) vNonneg)
      rwa [add_zero] at hAddY

/-- Whole-circle uniform determinant lower bound for `directSuspensionSymbol A B` directly from
Hermitian endpoint action gaps `gA, gB > 0` and operator-norm upper bounds `cA, cB ≥ 0`
(no diagonalization of `A` or `B`). -/
theorem directSuspension_det_lower_of_bounds {n : Nat} {A B : SquareMatrix Canonical n}
    (hA : IsHermitian A) (hB : IsHermitian B)
    {gA gB cA cB : Rational} (gAPos : 0 < gA) (gBPos : 0 < gB)
    (cANonneg : 0 ≤ cA) (cBNonneg : 0 ≤ cB)
    (gapA : ∀ v, gA * Norm.vector v ≤ Norm.vector (matrixVector A v))
    (gapB : ∀ v, gB * Norm.vector v ≤ Norm.vector (matrixVector B v))
    (boundA : ∀ v, Norm.vector (matrixVector A v) ≤ cA * Norm.vector v)
    (boundB : ∀ v, Norm.vector (matrixVector B v) ≤ cB * Norm.vector v)
    {z : Canonical} (hUnit : z.normSq = 1) :
    (directGapOfBounds gA gB cA cB) ^ n ≤
      normSq ((directSuspensionSymbol A B).detSymbol.eval z) := by
  have hz : z ≠ 0 := by
    intro h0; rw [h0, normSq_zero] at hUnit
    exact (by decide : (0 : Rational) ≠ 1) hUnit
  rw [(directSuspensionSymbol A B).eval_detSymbol z hz, eval_directSuspensionSymbol_unit A B hUnit]
  let g := directGapOfBounds gA gB cA cB
  have gPos : 0 < g := directGapOfBounds_pos gAPos gBPos cANonneg cBNonneg
  let M := mixMatrix A B z.re
  have hM : IsHermitian M := mixMatrix_hermitian hA hB z.re
  have gramHerm : IsHermitian (gram (shifted M ⟨0, -z.im⟩)) := by
    apply (isHermitian_iff_adjoint _).mpr
    unfold gram; rw [adjoint_mul, adjoint_adjoint]
  have hXY : z.re ^ 2 + z.im ^ 2 = 1 := by
    change z.re * z.re + z.im * z.im = 1 at hUnit
    rw [pow_two, pow_two]; exact hUnit
  have ⟨hXLo, hXHi, hYSqLe⟩ := unit_coords_bounds hUnit
  have hCoercive : ∀ v : Data.Vector Canonical n,
      g * Norm.vector v ≤ (quadraticForm (gram (shifted M ⟨0, -z.im⟩)) v).re := by
    intro v
    rw [quadraticForm_gram_re]
    have sameVec : Norm.vector (matrixVector (shifted M ⟨0, -z.im⟩) v) =
        Norm.vector (Data.Vector.Basic.vectorOfFn fun idx =>
          matrixVector M v idx - (⟨0, -z.im⟩ : Canonical) * v idx) := by
      apply Norm.vector_congr; intro idx
      rw [shifted_matrixVector_apply, Data.Vector.Basic.vectorOfFn_apply]
    rw [sameVec]
    have realPair : (Vector.Dot.dot (conjugateVector v) (matrixVector M v)).im = 0 :=
      quadraticForm_im_zero hM v
    rw [vector_norm_sub_imaginary v (matrixVector M v) realPair (-z.im)]
    have hNegSq : (-z.im) ^ 2 = z.im ^ 2 := by ring1
    rw [hNegSq]
    have hMV : matrixVector M v = Data.Vector.Basic.vectorOfFn fun i =>
        ⟨(1 - z.re) / 2, 0⟩ * matrixVector A v i + ⟨(1 + z.re) / 2, 0⟩ * matrixVector B v i := by
      apply Data.Vector.Basic.vector_ext; intro r
      rw [Data.Vector.Basic.vectorOfFn_apply, matrixVector_apply, matrixVector_apply, matrixVector_apply]
      have hEntry : sumFin (fun c : Fin n => M r c * v c) =
          sumFin (fun c : Fin n =>
            ⟨(1 - z.re) / 2, 0⟩ * (A r c * v c) + ⟨(1 + z.re) / 2, 0⟩ * (B r c * v c)) := by
        apply sumFin_congr; intro c
        unfold M; rw [mixMatrix_apply]; ring1
      rw [hEntry, sumFin_add, sumFin_mul_left, sumFin_mul_left]
    rw [hMV]
    have hAlphaNonneg : 0 ≤ (1 - z.re) / 2 :=
      div_nonneg_direct (sub_nonneg_direct hXHi) (by decide)
    have hBetaNonneg : 0 ≤ (1 + z.re) / 2 := by
      have h := add_le_add_direct (Basic.le_refl (1 : Rational)) hXLo
      rw [show (1 : Rational) + -1 = 0 by decide] at h
      exact div_nonneg_direct h (by decide)
    have hProd : (1 - z.re) * (1 + z.re) = z.im ^ 2 := by
      calc (1 - z.re) * (1 + z.re) = 1 - z.re ^ 2 := by ring1
        _ = (z.re ^ 2 + z.im ^ 2) - z.re ^ 2 := by rw [hXY]
        _ = z.im ^ 2 := by ring1
    cases Basic.le_total z.re 0 with
    | inl hXLe0 =>
        have h1mX : (1 : Rational) ≤ 1 - z.re := by
          have h := neg_le_neg_direct hXLe0
          rw [_root_.neg_zero] at h
          have h2 := add_le_add_direct (Basic.le_refl (1 : Rational)) h
          rw [add_zero] at h2; exact h2.trans_eq (by ring1)
        have hAlpha : (1 : Rational) / 2 ≤ (1 - z.re) / 2 :=
          div_le_div_right_pos h1mX (by decide)
        have h2Beta : 2 * ((1 + z.re) / 2) ≤ z.im ^ 2 := by
          have h2Eq : 2 * ((1 + z.re) / 2) = 1 + z.re := by
            rw [Rat.Fraction.Field.div_eq_mul_inv_direct]
            calc 2 * ((1 + z.re) * (2 : Rational)⁻¹) = (1 + z.re) * (2 * (2 : Rational)⁻¹) := by ring1
              _ = (1 + z.re) * 1 := by rw [Rat.Fraction.Field.mul_inv_cancel 2 (by decide)]
              _ = 1 + z.re := mul_one _
          rw [h2Eq]
          have h1pXNonneg : 0 ≤ 1 + z.re := by
            have h := add_le_add_direct (Basic.le_refl (1 : Rational)) hXLo
            rwa [show (1 : Rational) + -1 = 0 by decide] at h
          have hM1 := mul_le_mul_of_nonneg_right_direct h1mX h1pXNonneg
          rw [one_mul, hProd] at hM1; exact hM1
        have hG1 : g ≤ gA / 16 := (Basic.min_le_left _ _).trans (Basic.min_le_left _ _)
        have hG2 : g ≤ gA / (4 * (1 + cB)) := (Basic.min_le_left _ _).trans (Basic.min_le_right _ _)
        exact halfCircle_action_gap A B gAPos cBNonneg hAlpha hBetaNonneg h2Beta hYSqLe hG1 hG2 gapA boundB v
    | inr hXGe0 =>
        have h1pX : (1 : Rational) ≤ 1 + z.re := by
          have h := add_le_add_direct (Basic.le_refl (1 : Rational)) hXGe0
          rwa [add_zero] at h
        have hBeta : (1 : Rational) / 2 ≤ (1 + z.re) / 2 :=
          div_le_div_right_pos h1pX (by decide)
        have h2Alpha : 2 * ((1 - z.re) / 2) ≤ z.im ^ 2 := by
          have h2Eq : 2 * ((1 - z.re) / 2) = 1 - z.re := by
            rw [Rat.Fraction.Field.div_eq_mul_inv_direct]
            calc 2 * ((1 - z.re) * (2 : Rational)⁻¹) = (1 - z.re) * (2 * (2 : Rational)⁻¹) := by ring1
              _ = (1 - z.re) * 1 := by rw [Rat.Fraction.Field.mul_inv_cancel 2 (by decide)]
              _ = 1 - z.re := mul_one _
          rw [h2Eq]
          have hM1 := mul_le_mul_of_nonneg_left_direct h1pX (sub_nonneg_direct hXHi)
          rw [mul_one, hProd] at hM1; exact hM1
        have hG1 : g ≤ gB / 16 := (Basic.min_le_right _ _).trans (Basic.min_le_left _ _)
        have hG2 : g ≤ gB / (4 * (1 + cA)) := (Basic.min_le_right _ _).trans (Basic.min_le_right _ _)
        have hSwap : Norm.vector (Data.Vector.Basic.vectorOfFn fun i =>
              ⟨(1 - z.re) / 2, 0⟩ * matrixVector A v i + ⟨(1 + z.re) / 2, 0⟩ * matrixVector B v i) =
            Norm.vector (Data.Vector.Basic.vectorOfFn fun i =>
              ⟨(1 + z.re) / 2, 0⟩ * matrixVector B v i + ⟨(1 - z.re) / 2, 0⟩ * matrixVector A v i) := by
          apply Norm.vector_congr; intro i
          rw [Data.Vector.Basic.vectorOfFn_apply, Data.Vector.Basic.vectorOfFn_apply]; ring1
        rw [hSwap]
        exact halfCircle_action_gap B A gBPos cANonneg hBeta hAlphaNonneg h2Alpha hYSqLe hG1 hG2 gapB boundA v
  have detBound := coercive_determinant_lower g gPos (gram (shifted M ⟨0, -z.im⟩)) gramHerm hCoercive
  rw [scalarDeterminant_gram_re] at detBound
  exact detBound

/-- Default whole-circle `MatrixComparison (directSuspensionSymbol A B)` constructed directly from
Hermitian endpoint action gaps `gA, gB > 0` (without diagonalizing `A` or `B`). -/
def prepareDirectComparison {n : Nat} (A B : SquareMatrix Canonical n)
    (hA : IsHermitian A) (hB : IsHermitian B)
    (gA gB : Rational) (gAPos : 0 < gA) (gBPos : 0 < gB)
    (gapA : ∀ v, gA * Norm.vector v ≤ Norm.vector (matrixVector A v))
    (gapB : ∀ v, gB * Norm.vector v ≤ Norm.vector (matrixVector B v)) :
    MatrixComparison (directSuspensionSymbol A B) :=
  let cA : Rational := (n : Rational) * Norm.matrix A
  let cB : Rational := (n : Rational) * Norm.matrix B
  have hNN : (0 : Rational) ≤ (n : Rational) := Rat.Fraction.Cast.Order.natCast_le_direct (Nat.zero_le n)
  have cANonneg : 0 ≤ cA := mul_nonneg_direct hNN (Norm.matrix_nonnegative A)
  have cBNonneg : 0 ≤ cB := mul_nonneg_direct hNN (Norm.matrix_nonnegative B)
  MatrixComparison.ofDetBound (directSuspensionSymbol A B)
    ((directGapOfBounds gA gB cA cB) ^ n)
    (pow_pos_direct (directGapOfBounds_pos gAPos gBPos cANonneg cBNonneg) n)
    (fun _ hUnit => directSuspension_det_lower_of_bounds hA hB gAPos gBPos cANonneg cBNonneg
      gapA gapB (vector_matrixVector_le A) (vector_matrixVector_le B) hUnit)

/-- `directSuspensionSymbol` index does not depend on the choice of `MatrixComparison`. -/
theorem directComparison_index_irrel {n : Nat} {A B : SquareMatrix Canonical n}
    (c1 c2 : MatrixComparison (directSuspensionSymbol A B)) :
    c1.index = c2.index :=
  MatrixComparison.index_eq_of_det_eval_eq c2 c1 (fun _ _ => rfl)

/-! ## Homotopy invariance under simultaneous `GapPath` endpoint deformations -/

/-- Exact rational upper bound `N : Nat` (`1 ≤ N`) with `a ≤ (N : Rational)`. -/
private def ratNatCeil (a : Rational) : Nat :=
  match a.num with
  | .ofNat k => k + 1
  | .negSucc _ => 1

private theorem ratNatCeil_pos (a : Rational) : 0 < ratNatCeil a := by
  unfold ratNatCeil
  cases a.num with
  | ofNat _ => exact Nat.succ_pos _
  | negSucc _ => exact Nat.succ_pos 0

private theorem rat_le_ratNatCeil (a : Rational) : a ≤ ((ratNatCeil a : Nat) : Rational) := by
  change a.num * ((ratNatCeil a : Rational).den : Int) ≤ (ratNatCeil a : Rational).num * (a.den : Int)
  rw [Rat.Fraction.Cast.natCast_eq_fromInt]
  change a.num * 1 ≤ (ratNatCeil a : Int) * (a.den : Int)
  rw [Purelib.Data.Int.Arithmetic.mul_one]
  unfold ratNatCeil
  cases hNum : a.num with
  | ofNat k =>
      dsimp only
      have hDen : 0 < a.den := a.den_pos
      cases hD : a.den with
      | zero => rw [hD] at hDen; exact False.elim (Nat.lt_irrefl 0 hDen)
      | succ r =>
          change (k : Int) ≤ (((k + 1) * (r + 1) : Nat) : Int)
          apply Purelib.Data.Int.Order.natCast_le_iff.mpr
          have hStep : k + 1 ≤ (k + 1) * (r + 1) := by
            clear hD hDen
            induction r with
            | zero => rw [Nat.mul_one]
            | succ s ih =>
                rw [Nat.mul_succ]
                exact Nat.le_trans ih (Nat.le_add_right _ _)
          exact Nat.le_trans (Nat.le_succ k) hStep
  | negSucc k =>
      dsimp only
      apply Purelib.Data.Int.Order.le_intro (k + 1 + a.den)
      change Int.negSucc k + ((k + 1 + a.den : Nat) : Int) = (1 : Int) * (a.den : Int)
      rw [Int.natCast_add, Int.natCast_add, Int.negSucc_eq]
      ring1

/-- Entrywise bound on `(directSuspensionSymbol A B).eval z` for `z ∈ S¹`. -/
private theorem directSuspension_entry_bound {n : Nat} {A B : SquareMatrix Canonical n}
    {valA valB : Rational} (hVA : 0 ≤ valA) (hVB : 0 ≤ valB)
    (hA : ∀ r c, normSq (A r c) ≤ valA) (hB : ∀ r c, normSq (B r c) ≤ valB)
    {z : Canonical} (hUnit : z.normSq = 1) (r c : Fin n) :
    normSq ((directSuspensionSymbol A B).eval z r c) ≤ 2 * (2 * valA + 2 * valB) + 2 := by
  rw [eval_directSuspensionSymbol_unit A B hUnit]
  have ⟨_, _, hYSqLe⟩ := unit_coords_bounds hUnit
  have ⟨hAlphaLe, hBetaLe⟩ := unit_mix_weights_le_one hUnit
  have hMixLe : normSq (mixMatrix A B z.re r c) ≤ 2 * valA + 2 * valB := by
    rw [mixMatrix_apply]
    have h2 := normSq_add_le_two (⟨(1 - z.re) / 2, 0⟩ * A r c) (⟨(1 + z.re) / 2, 0⟩ * B r c)
    have t1 : normSq (⟨(1 - z.re) / 2, 0⟩ * A r c) ≤ valA := by
      rw [Gaussian.Norm.Basic.normSq_mul]
      exact (mul_le_mul_direct hAlphaLe (hA r c) (Gaussian.Norm.Basic.normSq_nonneg _)
        (by decide : (0 : Rational) ≤ 1)).trans_eq (one_mul _)
    have t2 : normSq (⟨(1 + z.re) / 2, 0⟩ * B r c) ≤ valB := by
      rw [Gaussian.Norm.Basic.normSq_mul]
      exact (mul_le_mul_direct hBetaLe (hB r c) (Gaussian.Norm.Basic.normSq_nonneg _)
        (by decide : (0 : Rational) ≤ 1)).trans_eq (one_mul _)
    exact h2.trans (add_le_add_direct
      (mul_le_mul_of_nonneg_left_direct t1 (by decide : (0 : Rational) ≤ 2))
      (mul_le_mul_of_nonneg_left_direct t2 (by decide : (0 : Rational) ≤ 2)))
  unfold shifted
  rw [SquareMatrix.add_apply, scaleIdentity_apply]
  by_cases hrc : r = c
  · rw [ite_eq_left hrc]
    have h2 := normSq_add_le_two (mixMatrix A B z.re r c) (-(⟨0, -z.im⟩ : Canonical))
    have hNegY : normSq (-(⟨0, -z.im⟩ : Canonical)) = z.im ^ 2 := by
      rw [Gaussian.Norm.Basic.normSq_eq_canonical]
      change (-0) * (-0) + (-(-z.im)) * (-(-z.im)) = z.im ^ 2; ring1
    rw [hNegY] at h2
    exact (h2.trans (add_le_add_direct
      (mul_le_mul_of_nonneg_left_direct hMixLe (by decide : (0 : Rational) ≤ 2))
      (mul_le_mul_of_nonneg_left_direct hYSqLe (by decide : (0 : Rational) ≤ 2)))).trans_eq (by ring1)
  · rw [ite_eq_right hrc, add_zero]
    have hM0Nonneg : 0 ≤ 2 * valA + 2 * valB := addNonneg
      (mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) hVA)
      (mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) hVB)
    have hExtra : 0 ≤ (2 * valA + 2 * valB) + 2 := addNonneg hM0Nonneg (by decide : (0 : Rational) ≤ 2)
    have h1 := add_le_add_direct (Basic.le_refl (2 * valA + 2 * valB)) hExtra
    rw [add_zero] at h1
    exact hMixLe.trans (h1.trans_eq (by ring1))

/-- Entrywise difference bound on `(directSuspensionSymbol A2 B2).eval z - (directSuspensionSymbol A1 B1).eval z`
for `z ∈ S¹`. -/
private theorem directSuspension_entry_diff_bound {n : Nat}
    {A1 B1 A2 B2 : SquareMatrix Canonical n} {dA dB : Rational}
    (hDiffA : ∀ r c, normSq (A2 r c - A1 r c) ≤ dA)
    (hDiffB : ∀ r c, normSq (B2 r c - B1 r c) ≤ dB)
    {z : Canonical} (hUnit : z.normSq = 1) (r c : Fin n) :
    normSq ((directSuspensionSymbol A2 B2).eval z r c - (directSuspensionSymbol A1 B1).eval z r c) ≤
      2 * dA + 2 * dB := by
  rw [eval_directSuspensionSymbol_unit A2 B2 hUnit, eval_directSuspensionSymbol_unit A1 B1 hUnit]
  unfold shifted
  rw [SquareMatrix.add_apply, SquareMatrix.add_apply, mixMatrix_apply, mixMatrix_apply]
  have hSub :
      (⟨(1 - z.re) / 2, 0⟩ * A2 r c + ⟨(1 + z.re) / 2, 0⟩ * B2 r c +
          (scaleIdentity (-(⟨0, -z.im⟩ : Canonical)) : SquareMatrix Canonical n) r c) -
      (⟨(1 - z.re) / 2, 0⟩ * A1 r c + ⟨(1 + z.re) / 2, 0⟩ * B1 r c +
          (scaleIdentity (-(⟨0, -z.im⟩ : Canonical)) : SquareMatrix Canonical n) r c) =
      ⟨(1 - z.re) / 2, 0⟩ * (A2 r c - A1 r c) + ⟨(1 + z.re) / 2, 0⟩ * (B2 r c - B1 r c) := by
    ring1
  rw [hSub]
  have ⟨hAlphaLe, hBetaLe⟩ := unit_mix_weights_le_one hUnit
  have h2 := normSq_add_le_two
    (⟨(1 - z.re) / 2, 0⟩ * (A2 r c - A1 r c))
    (⟨(1 + z.re) / 2, 0⟩ * (B2 r c - B1 r c))
  have t1 : normSq (⟨(1 - z.re) / 2, 0⟩ * (A2 r c - A1 r c)) ≤ dA := by
    rw [Gaussian.Norm.Basic.normSq_mul]
    exact (mul_le_mul_direct hAlphaLe (hDiffA r c) (Gaussian.Norm.Basic.normSq_nonneg _)
      (by decide : (0 : Rational) ≤ 1)).trans_eq (one_mul _)
  have t2 : normSq (⟨(1 + z.re) / 2, 0⟩ * (B2 r c - B1 r c)) ≤ dB := by
    rw [Gaussian.Norm.Basic.normSq_mul]
    exact (mul_le_mul_direct hBetaLe (hDiffB r c) (Gaussian.Norm.Basic.normSq_nonneg _)
      (by decide : (0 : Rational) ≤ 1)).trans_eq (one_mul _)
  exact h2.trans (add_le_add_direct
    (mul_le_mul_of_nonneg_left_direct t1 (by decide : (0 : Rational) ≤ 2))
    (mul_le_mul_of_nonneg_left_direct t2 (by decide : (0 : Rational) ≤ 2)))

/-- Operator-norm bound from an entrywise bound `∀ r c, normSq (M r c) ≤ val`:
`‖M v‖² ≤ n * (n * n * val) * ‖v‖²`. -/
private theorem vector_matrixVector_le_of_entry {n : Nat} (M : SquareMatrix Canonical n)
    {val : Rational} (hM : ∀ r c, normSq (M r c) ≤ val) (v : Data.Vector Canonical n) :
    Norm.vector (matrixVector M v) ≤ (n : Rational) * ((n : Rational) * ((n : Rational) * val)) * Norm.vector v := by
  have hMat : Norm.matrix M ≤ (n : Rational) * ((n : Rational) * val) := by
    unfold Norm.matrix Norm.vector
    have hRow (r : Fin n) : sumFin (fun c : Fin n => normSq (M r c)) ≤ (n : Rational) * val := by
      have h : sumFin (fun c : Fin n => normSq (M r c)) ≤ sumFin (fun _ : Fin n => val) :=
        sumFin_le (fun c => hM r c)
      rwa [sumFin_const_rat] at h
    have hAll : sumFin (fun r : Fin n => sumFin (fun c : Fin n => normSq (M r c))) ≤
        sumFin (fun _ : Fin n => (n : Rational) * val) :=
      sumFin_le hRow
    rwa [sumFin_const_rat] at hAll
  have hNN : (0 : Rational) ≤ (n : Rational) := Rat.Fraction.Cast.Order.natCast_le_direct (Nat.zero_le n)
  exact (vector_matrixVector_le M v).trans
    (mul_le_mul_of_nonneg_right_direct (mul_le_mul_of_nonneg_left_direct hMat hNN) (Norm.vector_nonnegative v))

/-- Simultaneous uniform-gap Lipschitz homotopy preserves `directSuspensionSymbol` boundary index. -/
private theorem directSuspension_deform_pair {n : Nat}
    (HA HB : Rational → SquareMatrix Canonical n)
    (gA gB valA valB lipA lipB : Rational)
    (gAPos : 0 < gA) (gBPos : 0 < gB)
    (valANonneg : 0 ≤ valA) (valBNonneg : 0 ≤ valB)
    (lipANonneg : 0 ≤ lipA) (lipBNonneg : 0 ≤ lipB)
    (hHermA : ∀ u, (0 : Rational) ≤ u ∧ u ≤ 1 → IsHermitian (HA u))
    (hHermB : ∀ u, (0 : Rational) ≤ u ∧ u ≤ 1 → IsHermitian (HB u))
    (hGapA : ∀ u, (0 : Rational) ≤ u ∧ u ≤ 1 → ∀ v, gA * Norm.vector v ≤ Norm.vector (matrixVector (HA u) v))
    (hGapB : ∀ u, (0 : Rational) ≤ u ∧ u ≤ 1 → ∀ v, gB * Norm.vector v ≤ Norm.vector (matrixVector (HB u) v))
    (hValA : ∀ u, (0 : Rational) ≤ u ∧ u ≤ 1 → ∀ r c, normSq (HA u r c) ≤ valA)
    (hValB : ∀ u, (0 : Rational) ≤ u ∧ u ≤ 1 → ∀ r c, normSq (HB u r c) ≤ valB)
    (hLipA : ∀ u1 u2, (0 : Rational) ≤ u1 ∧ u1 ≤ 1 → (0 : Rational) ≤ u2 ∧ u2 ≤ 1 →
      ∀ r c, normSq (HA u2 r c - HA u1 r c) ≤ lipA * (u2 - u1) ^ 2)
    (hLipB : ∀ u1 u2, (0 : Rational) ≤ u1 ∧ u1 ≤ 1 → (0 : Rational) ≤ u2 ∧ u2 ≤ 1 →
      ∀ r c, normSq (HB u2 r c - HB u1 r c) ≤ lipB * (u2 - u1) ^ 2)
    (comp0 : MatrixComparison (directSuspensionSymbol (HA 0) (HB 0)))
    (comp1 : MatrixComparison (directSuspensionSymbol (HA 1) (HB 1))) :
    comp0.index = comp1.index := by
  have hNN : (0 : Rational) ≤ (n : Rational) := Rat.Fraction.Cast.Order.natCast_le_direct (Nat.zero_le n)
  let cA : Rational := (n : Rational) * ((n : Rational) * ((n : Rational) * valA))
  let cB : Rational := (n : Rational) * ((n : Rational) * ((n : Rational) * valB))
  have cANonneg : 0 ≤ cA := mul_nonneg_direct hNN (mul_nonneg_direct hNN (mul_nonneg_direct hNN valANonneg))
  have cBNonneg : 0 ≤ cB := mul_nonneg_direct hNN (mul_nonneg_direct hNN (mul_nonneg_direct hNN valBNonneg))
  let margin : Rational := (directGapOfBounds gA gB cA cB) ^ n
  have marginPos : 0 < margin := pow_pos_direct (directGapOfBounds_pos gAPos gBPos cANonneg cBNonneg) n
  let E : Rational := 2 * (2 * valA + 2 * valB) + 2
  have ENonneg : 0 ≤ E := addNonneg
    (mul_nonneg_direct (by decide : (0 : Rational) ≤ 2)
      (addNonneg (mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) valANonneg)
        (mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) valBNonneg)))
    (by decide : (0 : Rational) ≤ 2)
  let L : Rational := detDiffBound n E * (2 * lipA + 2 * lipB)
  have LNonneg : 0 ≤ L := mul_nonneg_direct (detDiffBound_nonneg n ENonneg)
    (addNonneg (mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) lipANonneg)
      (mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) lipBNonneg))
  let N : Nat := ratNatCeil (16 * L / margin)
  have hNPos : 0 < N := ratNatCeil_pos (16 * L / margin)
  have hNRatPos : (0 : Rational) < (N : Rational) :=
    Rat.Fraction.Cast.Order.natCast_lt_direct hNPos
  have hStepBound : L * ((1 : Rational) / (N : Rational)) ^ 2 ≤ margin / 16 := by
    have hGe : 16 * L / margin ≤ (N : Rational) := rat_le_ratNatCeil (16 * L / margin)
    have h1LeN : (1 : Rational) ≤ (N : Rational) := Rat.Fraction.Cast.Order.natCast_le_direct hNPos
    have hInvSq : ((1 : Rational) / (N : Rational)) ^ 2 ≤ (1 : Rational) / (N : Rational) := by
      have hInvLe1 : (1 : Rational) / (N : Rational) ≤ 1 := by
        have h := div_le_div_right_pos h1LeN hNRatPos
        rw [Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct,
          Rat.Fraction.Field.mul_inv_cancel _ hNRatPos.ne.symm] at h
        rwa [Rat.Fraction.Field.div_eq_mul_inv_direct]
      have h0 : 0 ≤ (1 : Rational) / (N : Rational) := div_nonneg_direct (by decide) hNRatPos.le
      rw [pow_two]
      exact (mul_le_mul_of_nonneg_left_direct hInvLe1 h0).trans_eq (mul_one _)
    have h1 := mul_le_mul_of_nonneg_left_direct hInvSq LNonneg
    have hMul := mul_le_mul_of_nonneg_right_direct hGe marginPos.le
    rw [Rat.Fraction.Field.div_eq_mul_inv_direct, mul_assoc,
      Rat.Fraction.Field.inv_mul_cancel _ marginPos.ne.symm, mul_one] at hMul
    have h2 : L * ((1 : Rational) / (N : Rational)) ≤ margin / 16 := by
      have hDivN := mul_le_mul_of_nonneg_right_direct hMul (inv_pos_direct hNRatPos).le
      have hDiv16 := mul_le_mul_of_nonneg_right_direct hDivN (by decide : (0 : Rational) ≤ (16 : Rational)⁻¹)
      have hL : 16 * L * (N : Rational)⁻¹ * (16 : Rational)⁻¹ = L * ((1 : Rational) / (N : Rational)) := by
        rw [Rat.Fraction.Field.div_eq_mul_inv_direct]
        have hc : (16 : Rational) * (16 : Rational)⁻¹ = 1 := by decide
        calc
          16 * L * (N : Rational)⁻¹ * (16 : Rational)⁻¹ = (16 * (16 : Rational)⁻¹) * (L * (N : Rational)⁻¹) := by ring1
          _ = 1 * (L * (N : Rational)⁻¹) := by rw [hc]
          _ = L * (1 * (N : Rational)⁻¹) := by ring1
      have hR : (N : Rational) * margin * (N : Rational)⁻¹ * (16 : Rational)⁻¹ = margin / 16 := by
        rw [Rat.Fraction.Field.div_eq_mul_inv_direct]
        calc
          (N : Rational) * margin * (N : Rational)⁻¹ * (16 : Rational)⁻¹ =
              ((N : Rational) * (N : Rational)⁻¹) * (margin * (16 : Rational)⁻¹) := by ring1
          _ = 1 * (margin * (16 : Rational)⁻¹) := by rw [Rat.Fraction.Field.mul_inv_cancel _ hNRatPos.ne.symm]
          _ = margin * (16 : Rational)⁻¹ := one_mul _
      rwa [hL, hR] at hDiv16
    exact h1.trans h2
  let certAt (u : Rational) (hu : (0 : Rational) ≤ u ∧ u ≤ 1) :
      Certificate (directSuspensionSymbol (HA u) (HB u)).detPoly :=
    { bound := margin
      positive := marginPos
      lower := fun z hUnit => by
        have hz : z ≠ 0 := by
          intro h0; rw [h0, normSq_zero] at hUnit
          exact (by decide : (0 : Rational) ≠ 1) hUnit
        have hPow1 : normSq (z ^ (n * (directSuspensionSymbol (HA u) (HB u)).poleBound)) = 1 := by
          rw [Gaussian.Power.normSq_pow, Gaussian.Norm.Basic.normSq_eq_canonical z, hUnit, one_pow]
        rw [(directSuspensionSymbol (HA u) (HB u)).eval_detPoly z hz,
          ← (directSuspensionSymbol (HA u) (HB u)).eval_detSymbol z hz,
          Gaussian.Norm.Basic.normSq_mul, hPow1, one_mul]
        exact directSuspension_det_lower_of_bounds (hHermA u hu) (hHermB u hu) gAPos gBPos cANonneg cBNonneg
          (hGapA u hu) (hGapB u hu)
          (vector_matrixVector_le_of_entry (HA u) (hValA u hu))
          (vector_matrixVector_le_of_entry (HB u) (hValB u hu)) hUnit }
  let gridPt (k : Nat) : Rational := (k : Rational) / (N : Rational)
  let rawWindingAt (u : Rational) : Int :=
    Winding.Circle.raw (Boundary.Substitutions.prepare (directSuspensionSymbol (HA u) (HB u)).detPoly) -
      4 * ((n * (directSuspensionSymbol (HA u) (HB u)).poleBound : Nat) : Int)
  have gridMem (k : Nat) (hk : k ≤ N) : (0 : Rational) ≤ gridPt k ∧ gridPt k ≤ 1 := by
    unfold gridPt
    constructor
    · exact div_nonneg_direct (Rat.Fraction.Cast.Order.natCast_le_direct (Nat.zero_le k)) hNRatPos.le
    · have hLe : (k : Rational) ≤ (N : Rational) := Rat.Fraction.Cast.Order.natCast_le_direct hk
      have h := div_le_div_right_pos hLe hNRatPos
      rw [Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct,
        Rat.Fraction.Field.mul_inv_cancel _ hNRatPos.ne.symm] at h
      rwa [Rat.Fraction.Field.div_eq_mul_inv_direct]
  have gridStep (k : Nat) (hk : k + 1 ≤ N) :
      rawWindingAt (gridPt (k + 1)) = rawWindingAt (gridPt k) := by
    have hk0 := gridMem k (Nat.le_of_succ_le hk)
    have hk1 := gridMem (k + 1) hk
    let F0 := directSuspensionSymbol (HA (gridPt k)) (HB (gridPt k))
    let F1 := directSuspensionSymbol (HA (gridPt (k + 1))) (HB (gridPt (k + 1)))
    let s0 := DensePolynomial.shift (n * F1.poleBound) F0.detPoly
    let s1 := DensePolynomial.shift (n * F0.poleBound) F1.detPoly
    have hClose : (certAt (gridPt k) hk0).shift (n * F1.poleBound) |>.Close s1 := by
      intro z hUnit
      have hz : z ≠ 0 := by
        intro h0; rw [h0, normSq_zero] at hUnit
        exact (by decide : (0 : Rational) ≠ 1) hUnit
      change normSq (s1.eval z - s0.eval z) ≤ margin / 16
      unfold s0 s1
      rw [DensePolynomial.eval_shift, DensePolynomial.eval_shift, F0.eval_detPoly z hz, F1.eval_detPoly z hz]
      have hFact :
          z ^ (n * F1.poleBound) * scalarDeterminant n (F1.eval z) * z ^ (n * F0.poleBound) -
          z ^ (n * F0.poleBound) * scalarDeterminant n (F0.eval z) * z ^ (n * F1.poleBound) =
          (z ^ (n * F0.poleBound) * z ^ (n * F1.poleBound)) *
            (scalarDeterminant n (F1.eval z) - scalarDeterminant n (F0.eval z)) := by
        ring1
      rw [hFact, Gaussian.Norm.Basic.normSq_mul, Gaussian.Norm.Basic.normSq_mul]
      have hP0 : normSq (z ^ (n * F0.poleBound)) = 1 := by
        rw [Gaussian.Power.normSq_pow, Gaussian.Norm.Basic.normSq_eq_canonical z, hUnit, one_pow]
      have hP1 : normSq (z ^ (n * F1.poleBound)) = 1 := by
        rw [Gaussian.Power.normSq_pow, Gaussian.Norm.Basic.normSq_eq_canonical z, hUnit, one_pow]
      rw [hP0, hP1, one_mul, one_mul]
      have hDiffStep : gridPt (k + 1) - gridPt k = (1 : Rational) / (N : Rational) := by
        unfold gridPt
        rw [Rat.Fraction.Cast.natCast_add_direct k 1,
          Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct,
          Rat.Fraction.Field.div_eq_mul_inv_direct]
        change ((k : Rational) + 1) * (N : Rational)⁻¹ - (k : Rational) * (N : Rational)⁻¹ =
          1 * (N : Rational)⁻¹
        ring1
      have hDiffDet := scalarDeterminant_diff_normSq_le n (F0.eval z) (F1.eval z)
        ENonneg
        (mul_nonneg_direct
          (addNonneg (mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) lipANonneg)
            (mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) lipBNonneg))
          (sq_nonneg_direct ((1 : Rational) / (N : Rational))))
        (directSuspension_entry_bound valANonneg valBNonneg (hValA _ hk0) (hValB _ hk0) hUnit)
        (directSuspension_entry_bound valANonneg valBNonneg (hValA _ hk1) (hValB _ hk1) hUnit)
        (fun r c => by
          have hED := directSuspension_entry_diff_bound
            (hLipA (gridPt k) (gridPt (k + 1)) hk0 hk1)
            (hLipB (gridPt k) (gridPt (k + 1)) hk0 hk1) hUnit r c
          rw [hDiffStep] at hED
          exact hED.trans_eq (by ring1))
      exact (hDiffDet.trans_eq (by unfold L; ring1)).trans hStepBound
    have hRawClose := raw_eq_of_close ((certAt (gridPt k) hk0).shift (n * F1.poleBound))
      (Boundary.Substitutions.prepare s0) (Boundary.Substitutions.prepare s1) hClose
    have hSh0 := Winding.Circle.raw_shift (certAt (gridPt k) hk0)
      (Boundary.Substitutions.prepare F0.detPoly) (n * F1.poleBound) (Boundary.Substitutions.prepare s0)
    have hSh1 := Winding.Circle.raw_shift (certAt (gridPt (k + 1)) hk1)
      (Boundary.Substitutions.prepare F1.detPoly) (n * F0.poleBound) (Boundary.Substitutions.prepare s1)
    unfold rawWindingAt
    change Winding.Circle.raw (Boundary.Substitutions.prepare F1.detPoly) - 4 * ((n * F1.poleBound : Nat) : Int) =
      Winding.Circle.raw (Boundary.Substitutions.prepare F0.detPoly) - 4 * ((n * F0.poleBound : Nat) : Int)
    have hEqSh : Winding.Circle.raw (Boundary.Substitutions.prepare F1.detPoly) + 4 * ((n * F0.poleBound : Nat) : Int) =
        Winding.Circle.raw (Boundary.Substitutions.prepare F0.detPoly) + 4 * ((n * F1.poleBound : Nat) : Int) := by
      rw [← hSh1, hRawClose, hSh0]
    omega0
  have hInd : ∀ k : Nat, k ≤ N → rawWindingAt (gridPt k) = rawWindingAt (gridPt 0) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ m ih => exact (gridStep m hk).trans (ih (Nat.le_of_succ_le hk))
  have hRawEq := hInd N (Nat.le_refl N)
  have hPt0 : gridPt 0 = 0 := by
    unfold gridPt; rw [Rat.Fraction.Field.div_eq_mul_inv_direct]; exact zero_mul _
  have hPtN : gridPt N = 1 := by
    unfold gridPt; rw [Rat.Fraction.Field.div_eq_mul_inv_direct]
    exact Rat.Fraction.Field.mul_inv_cancel _ hNRatPos.ne.symm
  rw [hPt0, hPtN] at hRawEq
  have hW0 := detCircle_winding_eq_detPoly_raw comp0.detPolyCert comp0.detNormalized
    comp0.detPaths comp0.detClearance comp0.detCircle
  have hW1 := detCircle_winding_eq_detPoly_raw comp1.detPolyCert comp1.detNormalized
    comp1.detPaths comp1.detClearance comp1.detCircle
  rw [comp0.index_eq_neg_winding_det, comp1.index_eq_neg_winding_det]
  apply congrArg Neg.neg
  unfold MatrixComparison.detWinding
  apply eq_of_mul_eq_mul_left (by decide : (4 : Int) ≠ 0)
  rw [hW0, hW1]
  exact hRawEq.symm

/-- Any single `GapPath A1 A2` on the left endpoint preserves the direct suspension boundary index. -/
theorem directSuspension_deform_left_step {n : Nat} {A1 A2 B : SquareMatrix Canonical n}
    (path : GapPath A1 A2) (hB : IsHermitian B)
    {gB : Rational} (gBPos : 0 < gB)
    (gapB : ∀ v, gB * Norm.vector v ≤ Norm.vector (matrixVector B v))
    (comp1 : MatrixComparison (directSuspensionSymbol A1 B))
    (comp2 : MatrixComparison (directSuspensionSymbol A2 B)) :
    comp1.index = comp2.index := by
  obtain ⟨H, g, val, lip, h0, h1, gPos, valNonneg, lipNonneg, hHerm, hGap, hVal, hLip⟩ := path.exists_path
  have matBLe (r c : Fin n) : normSq (B r c) ≤ Norm.matrix B :=
    (Norm.coordinate_le_vector (B r) c).trans
      (weight_le_sum (fun i => Norm.vector (B i)) (fun i => Norm.vector_nonnegative (B i)) r)
  have hEq := directSuspension_deform_pair H (fun _ => B) g gB val (Norm.matrix B) lip 0
    gPos gBPos valNonneg (Norm.matrix_nonnegative B) lipNonneg (Basic.le_refl 0)
    hHerm (fun _ _ => hB) hGap (fun _ _ => gapB) hVal (fun _ _ => matBLe)
    hLip (fun _ _ _ _ r c => by
      rw [sub_self, Gaussian.Norm.Basic.normSq_zero, zero_mul])
    (by rw [h0]; exact comp1) (by rw [h1]; exact comp2)
  have hC1 : (by rw [h0]; exact comp1 : MatrixComparison (directSuspensionSymbol (H 0) B)).index = comp1.index := by
    cases h0; rfl
  have hC2 : (by rw [h1]; exact comp2 : MatrixComparison (directSuspensionSymbol (H 1) B)).index = comp2.index := by
    cases h1; rfl
  exact hC1.symm.trans (hEq.trans hC2)

/-- Any single `GapPath B1 B2` on the right endpoint preserves the direct suspension boundary index. -/
theorem directSuspension_deform_right_step {n : Nat} {A B1 B2 : SquareMatrix Canonical n}
    (path : GapPath B1 B2) (hA : IsHermitian A)
    {gA : Rational} (gAPos : 0 < gA)
    (gapA : ∀ v, gA * Norm.vector v ≤ Norm.vector (matrixVector A v))
    (comp1 : MatrixComparison (directSuspensionSymbol A B1))
    (comp2 : MatrixComparison (directSuspensionSymbol A B2)) :
    comp1.index = comp2.index := by
  obtain ⟨H, g, val, lip, h0, h1, gPos, valNonneg, lipNonneg, hHerm, hGap, hVal, hLip⟩ := path.exists_path
  have matALe (r c : Fin n) : normSq (A r c) ≤ Norm.matrix A :=
    (Norm.coordinate_le_vector (A r) c).trans
      (weight_le_sum (fun i => Norm.vector (A i)) (fun i => Norm.vector_nonnegative (A i)) r)
  have hEq := directSuspension_deform_pair (fun _ => A) H gA g (Norm.matrix A) val 0 lip
    gAPos gPos (Norm.matrix_nonnegative A) valNonneg (Basic.le_refl 0) lipNonneg
    (fun _ _ => hA) hHerm (fun _ _ => gapA) hGap (fun _ _ => matALe) hVal
    (fun _ _ _ _ r c => by
      rw [sub_self, Gaussian.Norm.Basic.normSq_zero, zero_mul]) hLip
    (by rw [h0]; exact comp1) (by rw [h1]; exact comp2)
  have hC1 : (by rw [h0]; exact comp1 : MatrixComparison (directSuspensionSymbol A (H 0))).index = comp1.index := by
    cases h0; rfl
  have hC2 : (by rw [h1]; exact comp2 : MatrixComparison (directSuspensionSymbol A (H 1))).index = comp2.index := by
    cases h1; rfl
  exact hC1.symm.trans (hEq.trans hC2)

/-- Extract Hermitian property and a positive action gap at the right endpoint of any `GapHomotopic` chain. -/
private theorem gapHomotopic_target_data {n : Nat} {P Q : SquareMatrix Canonical n}
    (hPQ : GapHomotopic P Q) (hP : IsHermitian P)
    (hG : ∃ gP, 0 < gP ∧ ∀ v, gP * Norm.vector v ≤ Norm.vector (matrixVector P v)) :
    IsHermitian Q ∧ (∃ gQ, 0 < gQ ∧ ∀ v, gQ * Norm.vector v ≤ Norm.vector (matrixVector Q v)) := by
  induction hPQ with
  | refl _ => exact ⟨hP, hG⟩
  | step p =>
      obtain ⟨F, g, _, _, _, h1, gPos, _, _, hFh, hFg, _, _⟩ := p.exists_path
      exact ⟨h1 ▸ hFh 1 ⟨by decide, Basic.le_refl 1⟩,
        ⟨g, gPos, fun v => by rw [← h1]; exact hFg 1 ⟨by decide, Basic.le_refl 1⟩ v⟩⟩
  | trans _ _ ih1 ih2 =>
      obtain ⟨hM, hGM⟩ := ih1 hP hG
      exact ih2 hM hGM

/-- Any `GapHomotopic` chain on the left endpoint preserves the direct suspension boundary index. -/
theorem directSuspension_homotopic_left {n : Nat} {A1 A2 B : SquareMatrix Canonical n}
    (hom : GapHomotopic A1 A2) (hA1 : IsHermitian A1) (hB : IsHermitian B)
    {gA1 gB : Rational} (gA1Pos : 0 < gA1) (gBPos : 0 < gB)
    (gapA1 : ∀ v, gA1 * Norm.vector v ≤ Norm.vector (matrixVector A1 v))
    (gapB : ∀ v, gB * Norm.vector v ≤ Norm.vector (matrixVector B v))
    (comp1 : MatrixComparison (directSuspensionSymbol A1 B))
    (comp2 : MatrixComparison (directSuspensionSymbol A2 B)) :
    comp1.index = comp2.index := by
  induction hom generalizing gA1 with
  | refl _ => exact directComparison_index_irrel comp1 comp2
  | step path => exact directSuspension_deform_left_step path hB gBPos gapB comp1 comp2
  | @trans X Y Z hXY hYZ ihXY ihYZ =>
      obtain ⟨hY, gY, gYPos, gapY⟩ := gapHomotopic_target_data hXY hA1 ⟨gA1, gA1Pos, gapA1⟩
      let compY := prepareDirectComparison Y B hY hB gY gB gYPos gBPos gapY gapB
      exact (ihXY hA1 gA1Pos gapA1 comp1 compY).trans (ihYZ hY gYPos gapY compY comp2)

/-- Any `GapHomotopic` chain on the right endpoint preserves the direct suspension boundary index. -/
theorem directSuspension_homotopic_right {n : Nat} {A B1 B2 : SquareMatrix Canonical n}
    (hom : GapHomotopic B1 B2) (hA : IsHermitian A) (hB1 : IsHermitian B1)
    {gA gB1 : Rational} (gAPos : 0 < gA) (gB1Pos : 0 < gB1)
    (gapA : ∀ v, gA * Norm.vector v ≤ Norm.vector (matrixVector A v))
    (gapB1 : ∀ v, gB1 * Norm.vector v ≤ Norm.vector (matrixVector B1 v))
    (comp1 : MatrixComparison (directSuspensionSymbol A B1))
    (comp2 : MatrixComparison (directSuspensionSymbol A B2)) :
    comp1.index = comp2.index := by
  induction hom generalizing gB1 with
  | refl _ => exact directComparison_index_irrel comp1 comp2
  | step path => exact directSuspension_deform_right_step path hA gAPos gapA comp1 comp2
  | @trans X Y Z hXY hYZ ihXY ihYZ =>
      obtain ⟨hY, gY, gYPos, gapY⟩ := gapHomotopic_target_data hXY hB1 ⟨gB1, gB1Pos, gapB1⟩
      let compY := prepareDirectComparison A Y hA hY gA gY gAPos gYPos gapA gapY
      exact (ihXY hB1 gB1Pos gapB1 comp1 compY).trans (ihYZ hY gYPos gapY compY comp2)

/-! ## Exact boundary index on sign-diagonal matrices -/

/-- Exact determinant of a 1×1 scalar matrix. -/
private theorem scalarDeterminant_one (M : SquareMatrix Canonical 1) :
    scalarDeterminant 1 M = M 0 0 := by
  have hDiag : M = scalarDiag (fun _ : Fin 1 => M 0 0) := by
    apply SquareMatrix.matrix_ext; intro r c
    match r, c with
    | ⟨0, _⟩, ⟨0, _⟩ => unfold scalarDiag; rw [matrixOfFn_apply, ite_eq_left rfl]; rfl
  rw [hDiag, scalarDeterminant_scalarDiag]
  change M 0 0 * 1 = M 0 0
  exact mul_one _

/-- Scaling both vectors by a unit-circle power `z^k` preserves their real inner product. -/
private theorem realDot_mul_unit_pow (k : Nat) (z w1 w2 : Canonical) (hUnit : z.normSq = 1) :
    (z ^ k * w1).re * (z ^ k * w2).re + (z ^ k * w1).im * (z ^ k * w2).im =
      w1.re * w2.re + w1.im * w2.im := by
  have hP1 : (z ^ k).normSq = 1 := by
    rw [← Gaussian.Norm.Basic.normSq_eq_canonical, Gaussian.Power.normSq_pow,
      Gaussian.Norm.Basic.normSq_eq_canonical z, hUnit, one_pow]
  have hZ : (z ^ k).re * (z ^ k).re + (z ^ k).im * (z ^ k).im = 1 := hP1
  calc
    (z ^ k * w1).re * (z ^ k * w2).re + (z ^ k * w1).im * (z ^ k * w2).im =
        ((z ^ k).re * (z ^ k).re + (z ^ k).im * (z ^ k).im) * (w1.re * w2.re + w1.im * w2.im) := by
          simp only [Gaussian.Basic.mul_re, Gaussian.Basic.mul_im]; ring1
    _ = 1 * (w1.re * w2.re + w1.im * w2.im) := by rw [hZ]
    _ = w1.re * w2.re + w1.im * w2.im := one_mul _

/-- Exact 1×1 direct suspension boundary index for all 4 `(a, b) : Bool × Bool` sign transitions. -/
private theorem directSuspension_sign1_index (a b : Bool)
    (comp : MatrixComparison (directSuspensionSymbol (signMatrix fun _ : Fin 1 => a) (signMatrix fun _ : Fin 1 => b))) :
    comp.index = -((boolNegCount (fun _ : Fin 1 => a) : Int) - (boolNegCount (fun _ : Fin 1 => b) : Int)) := by
  let F := directSuspensionSymbol (signMatrix fun _ : Fin 1 => a) (signMatrix fun _ : Fin 1 => b)
  change comp.index = _
  rw [comp.index_eq_neg_winding_det]
  apply congrArg Neg.neg
  have hW := detCircle_winding_eq_detPoly_raw comp.detPolyCert comp.detNormalized
    comp.detPaths comp.detClearance comp.detCircle
  unfold MatrixComparison.detWinding
  apply eq_of_mul_eq_mul_left (by decide : (4 : Int) ≠ 0)
  rw [hW]
  have hDet1 : ∀ z : Canonical, z.normSq = 1 →
      F.detPoly.eval z = z ^ (1 * F.poleBound) * (shifted (mixMatrix (signMatrix fun _ : Fin 1 => a)
        (signMatrix fun _ : Fin 1 => b) z.re) ⟨0, -z.im⟩ 0 0) := by
    intro z hUnit
    have hz : z ≠ 0 := by
      intro h0; rw [h0, normSq_zero] at hUnit
      exact (by decide : (0 : Rational) ≠ 1) hUnit
    rw [F.eval_detPoly z hz, eval_directSuspensionSymbol_unit _ _ hUnit, scalarDeterminant_one]
  have hEntry : ∀ z : Canonical, z.normSq = 1 →
      shifted (mixMatrix (signMatrix fun _ : Fin 1 => a)
        (signMatrix fun _ : Fin 1 => b) z.re) ⟨0, -z.im⟩ 0 0 =
        match a, b with
        | false, false => ⟨1, z.im⟩
        | false, true => -conj z
        | true, false => z
        | true, true => ⟨-1, z.im⟩ := by
    intro z _
    unfold shifted signMatrix
    rw [SquareMatrix.add_apply, mixMatrix_apply, matrixOfFn_apply, matrixOfFn_apply,
      scaleIdentity_apply, ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl]
    cases a <;> cases b
    · apply Gaussian.Basic.ext
      · change ((1 - z.re) / 2 * 1 - 0 * 0) + ((1 + z.re) / 2 * 1 - 0 * 0) + (-0) = 1
        rw [Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct]
        have hc : (2 : Rational)⁻¹ * 2 = 1 := by decide
        calc
          _ = ((2 : Rational)⁻¹ * 2) := by ring1
          _ = 1 := hc
      · change ((1 - z.re) / 2 * 0 + 0 * 1) + ((1 + z.re) / 2 * 0 + 0 * 1) + (-(-z.im)) = z.im
        ring1
    · apply Gaussian.Basic.ext
      · change ((1 - z.re) / 2 * 1 - 0 * 0) + ((1 + z.re) / 2 * (-1) - 0 * 0) + (-0) = -z.re
        rw [Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct]
        have hc : (2 : Rational)⁻¹ * 2 = 1 := by decide
        calc
          _ = -(((2 : Rational)⁻¹ * 2) * z.re) := by ring1
          _ = -(1 * z.re) := by rw [hc]
          _ = -z.re := by ring1
      · change ((1 - z.re) / 2 * 0 + 0 * 1) + ((1 + z.re) / 2 * 0 + 0 * (-1)) + (-(-z.im)) = -(-z.im)
        ring1
    · apply Gaussian.Basic.ext
      · change ((1 - z.re) / 2 * (-1) - 0 * 0) + ((1 + z.re) / 2 * 1 - 0 * 0) + (-0) = z.re
        rw [Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct]
        have hc : (2 : Rational)⁻¹ * 2 = 1 := by decide
        calc
          _ = ((2 : Rational)⁻¹ * 2) * z.re := by ring1
          _ = 1 * z.re := by rw [hc]
          _ = z.re := one_mul _
      · change ((1 - z.re) / 2 * 0 + 0 * (-1)) + ((1 + z.re) / 2 * 0 + 0 * 1) + (-(-z.im)) = z.im
        ring1
    · apply Gaussian.Basic.ext
      · change ((1 - z.re) / 2 * (-1) - 0 * 0) + ((1 + z.re) / 2 * (-1) - 0 * 0) + (-0) = -1
        rw [Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct]
        have hc : (2 : Rational)⁻¹ * 2 = 1 := by decide
        calc
          _ = -((2 : Rational)⁻¹ * 2) := by ring1
          _ = -1 := by rw [hc]
      · change ((1 - z.re) / 2 * 0 + 0 * (-1)) + ((1 + z.re) / 2 * 0 + 0 * (-1)) + (-(-z.im)) = z.im
        ring1
  set p := 1 * F.poleBound
  cases a <;> cases b
  · -- (false, false): z^p * (1 + i y), positive dot with z^p * 1
    let ref := DensePolynomial.shift p (DensePolynomial.constant (1 : Canonical))
    have hEq := raw_eq_of_positiveDot ((Certificate.constant 1 (by decide)).shift p) comp.detPolyCert
      (Boundary.Substitutions.prepare ref) (Boundary.Substitutions.prepare F.detPoly) (fun z hUnit => by
        rw [hDet1 z hUnit, hEntry z hUnit]
        have hRef : ref.eval z = z ^ p * 1 := by
          unfold ref; rw [DensePolynomial.eval_shift, DensePolynomial.eval_constant, mul_comm]
        rw [hRef, realDot_mul_unit_pow p z 1 ⟨1, z.im⟩ hUnit]
        change 0 < (1 : Rational) * 1 + 0 * z.im
        exact (by ring1 : (1 : Rational) * 1 + 0 * z.im = 1).symm ▸ (by decide : (0 : Rational) < 1))
    have hRefRaw := Winding.Circle.raw_shift (Certificate.constant 1 (by decide))
      (Boundary.Substitutions.prepare (DensePolynomial.constant 1)) p (Boundary.Substitutions.prepare ref)
    rw [Winding.Circle.raw_constant 1, zero_add] at hRefRaw
    rw [hEq, hRefRaw]
    change 4 * (p : Int) - 4 * (p : Int) = 4 * ((0 : Int) - 0)
    ring1
  · -- (false, true): z * F.detPoly = z^p * (z * (-conj z)) = z^p * (-1)
    let lhs := DensePolynomial.shift 1 F.detPoly
    let ref := DensePolynomial.shift p (DensePolynomial.constant (-1 : Canonical))
    have hEq := raw_eq_of_positiveDot ((Certificate.constant (-1) (by decide)).shift p) (comp.detPolyCert.shift 1)
      (Boundary.Substitutions.prepare ref) (Boundary.Substitutions.prepare lhs) (fun z hUnit => by
        rw [DensePolynomial.eval_shift, DensePolynomial.eval_shift, DensePolynomial.eval_constant,
          hDet1 z hUnit, hEntry z hUnit, pow_one]
        have hZC : z * conj z = 1 := by
          change z * Canonical.conj z = 1
          rw [Gaussian.Basic.Canonical.mul_conj, hUnit]; rfl
        have hL : z ^ p * (-conj z) * z = z ^ p * (-1) := by
          calc z ^ p * (-conj z) * z = z ^ p * (-(z * conj z)) := by ring1
            _ = z ^ p * (-1) := by rw [hZC]
        rw [hL, mul_comm (-1 : Canonical) (z ^ p), realDot_mul_unit_pow p z (-1) (-1) hUnit]
        decide)
    have hShL := Winding.Circle.raw_shift comp.detPolyCert
      (Boundary.Substitutions.prepare F.detPoly) 1 (Boundary.Substitutions.prepare lhs)
    have hRefRaw := Winding.Circle.raw_shift (Certificate.constant (-1) (by decide))
      (Boundary.Substitutions.prepare (DensePolynomial.constant (-1))) p (Boundary.Substitutions.prepare ref)
    rw [Winding.Circle.raw_constant (-1), zero_add] at hRefRaw
    have hRaw : Winding.Circle.raw (Boundary.Substitutions.prepare F.detPoly) + 4 * ((1 : Nat) : Int) =
        4 * (p : Int) := by
      rw [← hShL, hEq, hRefRaw]
    change Winding.Circle.raw (Boundary.Substitutions.prepare F.detPoly) - 4 * (p : Int) = 4 * ((0 : Int) - 1)
    omega0
  · -- (true, false): F.detPoly = z^p * z = z^(p+1)
    let ref := DensePolynomial.shift (p + 1) (DensePolynomial.constant (1 : Canonical))
    have hEq := raw_eq_of_positiveDot ((Certificate.constant 1 (by decide)).shift (p + 1)) comp.detPolyCert
      (Boundary.Substitutions.prepare ref) (Boundary.Substitutions.prepare F.detPoly) (fun z hUnit => by
        rw [hDet1 z hUnit, hEntry z hUnit]
        have hRef : ref.eval z = z ^ p * z := by
          unfold ref; rw [DensePolynomial.eval_shift, DensePolynomial.eval_constant, one_mul, pow_succ]
        rw [hRef, realDot_mul_unit_pow p z z z hUnit]
        change 0 < z.normSq; rw [hUnit]; decide)
    have hRefRaw := Winding.Circle.raw_shift (Certificate.constant 1 (by decide))
      (Boundary.Substitutions.prepare (DensePolynomial.constant 1)) (p + 1) (Boundary.Substitutions.prepare ref)
    rw [Winding.Circle.raw_constant 1, zero_add] at hRefRaw
    rw [hEq, hRefRaw]
    change 4 * ((p + 1 : Nat) : Int) - 4 * (p : Int) = 4 * ((1 : Int) - 0)
    omega0
  · -- (true, true): z^p * (-1 + i y), positive dot with z^p * (-1)
    let ref := DensePolynomial.shift p (DensePolynomial.constant (-1 : Canonical))
    have hEq := raw_eq_of_positiveDot ((Certificate.constant (-1) (by decide)).shift p) comp.detPolyCert
      (Boundary.Substitutions.prepare ref) (Boundary.Substitutions.prepare F.detPoly) (fun z hUnit => by
        rw [hDet1 z hUnit, hEntry z hUnit]
        have hRef : ref.eval z = z ^ p * (-1) := by
          unfold ref; rw [DensePolynomial.eval_shift, DensePolynomial.eval_constant, mul_comm]
        rw [hRef, realDot_mul_unit_pow p z (-1) ⟨-1, z.im⟩ hUnit]
        change 0 < (-1 : Rational) * (-1) + 0 * z.im
        exact (by ring1 : (-1 : Rational) * (-1) + 0 * z.im = 1).symm ▸ (by decide : (0 : Rational) < 1))
    have hRefRaw := Winding.Circle.raw_shift (Certificate.constant (-1) (by decide))
      (Boundary.Substitutions.prepare (DensePolynomial.constant (-1))) p (Boundary.Substitutions.prepare ref)
    rw [Winding.Circle.raw_constant (-1), zero_add] at hRefRaw
    rw [hEq, hRefRaw]
    change 4 * (p : Int) - 4 * (p : Int) = 4 * ((1 : Int) - 1)
    ring1

/-- Exact boundary index of `directSuspensionSymbol (signMatrix sA) (signMatrix sB)` for any
dimension `n` and sign vectors `sA, sB : Fin n → Bool`. -/
theorem directSuspension_signMatrix_index : {n : Nat} → (sA sB : Fin n → Bool) →
    (comp : MatrixComparison (directSuspensionSymbol (signMatrix sA) (signMatrix sB))) →
    comp.index = -((boolNegCount sA : Int) - (boolNegCount sB : Int))
  | 0, sA, sB, comp => by
      have hDet1 : ∀ z : Canonical, z.normSq = 1 →
          (directSuspensionSymbol (signMatrix sA) (signMatrix sB)).detSymbol.eval z =
            (MatrixLaurent.identity 0).detSymbol.eval z := by
        intro z hUnit
        have hz : z ≠ 0 := by
          intro h0; rw [h0, normSq_zero] at hUnit
          exact (by decide : (0 : Rational) ≠ 1) hUnit
        rw [(directSuspensionSymbol _ _).eval_detSymbol z hz, (MatrixLaurent.identity 0).eval_detSymbol z hz]
        rfl
      have hIdCert : Certificate (MatrixLaurent.identity 0).detPoly :=
        { bound := 1, positive := by decide, lower := fun z hUnit => by
            have hz : z ≠ 0 := by
              intro h0; rw [h0, normSq_zero] at hUnit
              exact (by decide : (0 : Rational) ≠ 1) hUnit
            rw [(MatrixLaurent.identity 0).eval_detPoly z hz, ← (MatrixLaurent.identity 0).eval_detSymbol z hz,
              (MatrixLaurent.identity 0).eval_detSymbol z hz, MatrixLaurent.eval_identity,
              scalarDeterminant_identity]
            change 1 ≤ normSq (z ^ (0 * (MatrixLaurent.identity 0).poleBound) * 1)
            rw [Nat.zero_mul, pow_zero, one_mul, Gaussian.Norm.Basic.normSq_one] }
      have hIdComp := MatrixComparison.prepare (MatrixLaurent.identity 0) hIdCert
      rw [MatrixComparison.index_eq_of_det_eval_eq hIdComp comp hDet1]
      unfold MatrixComparison.index MatrixComparison.totalInsideCount
      rfl
  | k + 1, sA, sB, comp => by
      let headA : Fin 1 → Bool := fun _ => sA 0
      let headB : Fin 1 → Bool := fun _ => sB 0
      let tailA : Fin k → Bool := fun i => sA i.succ
      let tailB : Fin k → Bool := fun i => sB i.succ
      let FHead := directSuspensionSymbol (signMatrix headA) (signMatrix headB)
      let FTail := directSuspensionSymbol (signMatrix tailA) (signMatrix tailB)
      let compHead := prepareDirectComparison (signMatrix headA) (signMatrix headB)
        (signMatrix_hermitian headA) (signMatrix_hermitian headB)
        1 1 (by decide) (by decide) (signMatrix_gap headA) (signMatrix_gap headB)
      let compTail := prepareDirectComparison (signMatrix tailA) (signMatrix tailB)
        (signMatrix_hermitian tailA) (signMatrix_hermitian tailB)
        1 1 (by decide) (by decide) (signMatrix_gap tailA) (signMatrix_gap tailB)
      let compDS := MatrixComparison.directSum compHead compTail
      have hDetEq : ∀ z : Canonical, z.normSq = 1 →
          (directSuspensionSymbol (signMatrix sA) (signMatrix sB)).detSymbol.eval z =
            (FHead.directSum FTail).detSymbol.eval z := by
        intro z hUnit
        have hz : z ≠ 0 := by
          intro h0; rw [h0, normSq_zero] at hUnit
          exact (by decide : (0 : Rational) ≠ 1) hUnit
        rw [(directSuspensionSymbol (signMatrix sA) (signMatrix sB)).eval_detSymbol z hz,
          MatrixLaurent.eval_detSymbol_directSum FHead FTail z hz,
          FHead.eval_detSymbol z hz, FTail.eval_detSymbol z hz,
          eval_directSuspensionSymbol_unit (signMatrix sA) (signMatrix sB) hUnit,
          eval_directSuspensionSymbol_unit (signMatrix headA) (signMatrix headB) hUnit,
          eval_directSuspensionSymbol_unit (signMatrix tailA) (signMatrix tailB) hUnit]
        let diagEntry : {m : Nat} → (Fin m → Bool) → (Fin m → Bool) → Fin m → Canonical :=
          fun fA fB i =>
            ⟨(1 - z.re) / 2, 0⟩ * (if fA i then (-1 : Canonical) else 1) +
            ⟨(1 + z.re) / 2, 0⟩ * (if fB i then (-1 : Canonical) else 1) + (-(⟨0, -z.im⟩ : Canonical))
        have hDiagEq : ∀ {m : Nat} (fA fB : Fin m → Bool),
            shifted (mixMatrix (signMatrix fA) (signMatrix fB) z.re) ⟨0, -z.im⟩ =
              scalarDiag (diagEntry fA fB) := by
          intro m fA fB
          apply SquareMatrix.matrix_ext; intro r c
          unfold shifted signMatrix scalarDiag diagEntry
          rw [SquareMatrix.add_apply, mixMatrix_apply, matrixOfFn_apply, matrixOfFn_apply,
            scaleIdentity_apply, matrixOfFn_apply]
          by_cases hrc : r = c
          · subst hrc; rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl]
          · rw [ite_eq_right hrc, ite_eq_right hrc, ite_eq_right hrc, ite_eq_right hrc]; ring1
        rw [hDiagEq sA sB, hDiagEq headA headB, hDiagEq tailA tailB,
          scalarDeterminant_scalarDiag, scalarDeterminant_scalarDiag, scalarDeterminant_scalarDiag]
        change diagEntry sA sB 0 * prodFin (fun i : Fin k => diagEntry sA sB i.succ) =
          (diagEntry headA headB 0 * 1) * prodFin (fun i : Fin k => diagEntry tailA tailB i)
        rw [mul_one]
      have hEq1 := MatrixComparison.index_eq_of_det_eval_eq compDS comp hDetEq
      have hEq2 := MatrixComparison.directSum_index compHead compTail compDS
      have hH := directSuspension_sign1_index (sA 0) (sB 0) compHead
      have hT := directSuspension_signMatrix_index tailA tailB compTail
      rw [hEq1, hEq2, hH, hT]
      have hNegA : boolNegCount sA = boolNegCount tailA + if sA 0 then 1 else 0 := rfl
      have hNegB : boolNegCount sB = boolNegCount tailB + if sB 0 then 1 else 0 := rfl
      have hHeadA : boolNegCount headA = if sA 0 then 1 else 0 := by
        unfold headA boolNegCount; cases sA 0 <;> rfl
      have hHeadB : boolNegCount headB = if sB 0 then 1 else 0 := by
        unfold headB boolNegCount; cases sB 0 <;> rfl
      rw [hNegA, hNegB, hHeadA, hHeadB]
      omega0

/-! ## Retained direct non-diagonalized suspension model and main index theorems -/

/-- Every `IsolatedPathInventoryFrom` has zero Hermitian nullity at its start point. -/
private theorem isolated_start_zero_eq_zero {n : Nat} :
    {piece : RawPiece n} → {tail : List (RawPiece n)} → {chain : Chain (piece :: tail)} →
    {startPoint : Rational} → {startGe : piece.start ≤ startPoint} → {startLt : startPoint < piece.stop} →
    IsolatedPathInventoryFrom chain startPoint startGe startLt →
    (Diagonalization.build (piece.eval startPoint)
      (piece.eval_hermitian chain.headHermitian startPoint)).signCounts.zero = 0
  | _, _, .single _ _, _, _, _, .single _ _ seg => seg.start_zero_eq_zero
  | _, _, .cons _ _ _ _ _, _, _, _, .clearJoin _ _ headSeg _ => headSeg.start_zero_eq_zero
  | _, _, .cons _ _ _ _ _, _, _, _, .singularJoin _ _ _ _ _ headSeg _ => headSeg.start_zero_eq_zero

/-- Every `IsolatedPathInventoryFrom` has zero Hermitian nullity at its final endpoint. -/
private theorem isolated_stop_zero_eq_zero {n : Nat}
    {piece : RawPiece n} {tail : List (RawPiece n)} {chain : Chain (piece :: tail)}
    {startPoint : Rational} {startGe : piece.start ≤ startPoint} {startLt : startPoint < piece.stop}
    (inv : IsolatedPathInventoryFrom chain startPoint startGe startLt) :
    (Diagonalization.build (chain.lastPiece.eval chain.lastPiece.stop)
      (chain.lastPiece.eval_hermitian chain.lastHermitian chain.lastPiece.stop)).signCounts.zero = 0 := by
  induction inv with
  | single _ _ seg => exact seg.stop_zero_eq_zero
  | clearJoin _ _ _ _ ih => exact ih
  | singularJoin _ _ _ _ _ _ _ ih => exact ih

set_option genInjectivity false in
/-- Retained direct non-diagonalized matrix Laurent suspension model for endpoint-clear
Hermitian matrices `(A, B)`. Built directly from `(A, B)` without pre-diagonalizing `A` or `B`. -/
structure DirectSuspensionModel {n : Nat} (A B : SquareMatrix Canonical n) : Type 1 where
  /-- Complete matrix Laurent–Toeplitz comparison for `directSuspensionSymbol A B`. -/
  comparison : MatrixComparison (directSuspensionSymbol A B)

constructive_injectivity DirectSuspensionModel

namespace DirectSuspensionModel

/-- Signed matrix Toeplitz boundary index of the direct non-diagonalized suspension symbol. -/
@[expose] def boundaryIndex {n : Nat} {A B : SquareMatrix Canonical n}
    (m : DirectSuspensionModel A B) : Int :=
  m.comparison.index

/-- Independently computed unit-circle winding of `det(directSuspensionSymbol A B)`. -/
@[expose] def detWinding {n : Nat} {A B : SquareMatrix Canonical n}
    (m : DirectSuspensionModel A B) : Int :=
  m.comparison.detWinding

/-- Construct a `DirectSuspensionModel A B` directly from Hermitian endpoint action gaps
`gA, gB > 0` without diagonalizing `A` or `B`. -/
def prepare {n : Nat} (A B : SquareMatrix Canonical n)
    (hA : IsHermitian A) (hB : IsHermitian B)
    (gA gB : Rational) (gAPos : 0 < gA) (gBPos : 0 < gB)
    (gapA : ∀ v, gA * Norm.vector v ≤ Norm.vector (matrixVector A v))
    (gapB : ∀ v, gB * Norm.vector v ≤ Norm.vector (matrixVector B v)) :
    DirectSuspensionModel A B :=
  ⟨prepareDirectComparison A B hA hB gA gB gAPos gBPos gapA gapB⟩

/-- Construct a `DirectSuspensionModel` for the endpoints of a Hermitian `Chain` from action gaps. -/
def prepareOfChain {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    (chain : Chain (piece :: tail))
    (gA gB : Rational) (gAPos : 0 < gA) (gBPos : 0 < gB)
    (gapA : ∀ v, gA * Norm.vector v ≤ Norm.vector (matrixVector (piece.eval piece.start) v))
    (gapB : ∀ v, gB * Norm.vector v ≤ Norm.vector (matrixVector (chain.lastPiece.eval chain.lastPiece.stop) v)) :
    DirectSuspensionModel (piece.eval piece.start) (chain.lastPiece.eval chain.lastPiece.stop) :=
  prepare (piece.eval piece.start) (chain.lastPiece.eval chain.lastPiece.stop)
    (piece.eval_hermitian chain.headHermitian piece.start)
    (chain.lastPiece.eval_hermitian chain.lastHermitian chain.lastPiece.stop)
    gA gB gAPos gBPos gapA gapB

/-- The direct boundary index equals `-detWinding`. -/
theorem boundaryIndex_eq_neg_detWinding {n : Nat} {A B : SquareMatrix Canonical n}
    (m : DirectSuspensionModel A B) :
    m.boundaryIndex = -m.detWinding :=
  m.comparison.index_eq_neg_winding_det

/-- **Direct non-diagonalized inertia theorem:**
for any endpoint-clear Hermitian matrices `(A, B)`, the matrix Toeplitz boundary index of
`directSuspensionSymbol A B` equals `-(negInertia(A) - negInertia(B))`. -/
theorem boundaryIndex_eq_neg_inertia_diff {n : Nat} {A B : SquareMatrix Canonical n}
    (hA : IsHermitian A) (hB : IsHermitian B)
    {gA gB : Rational} (gAPos : 0 < gA) (gBPos : 0 < gB)
    (gapA : ∀ v, gA * Norm.vector v ≤ Norm.vector (matrixVector A v))
    (gapB : ∀ v, gB * Norm.vector v ≤ Norm.vector (matrixVector B v))
    (m : DirectSuspensionModel A B) :
    m.boundaryIndex =
      -(((Diagonalization.build A hA).signCounts.negative : Int) -
        ((Diagonalization.build B hB).signCounts.negative : Int)) := by
  let sA := diagSigns (Diagonalization.build A hA)
  let sB := diagSigns (Diagonalization.build B hB)
  have homA : GapHomotopic A (signMatrix sA) := gapHomotopic_to_signMatrix A hA gAPos gapA
  have homB : GapHomotopic B (signMatrix sB) := gapHomotopic_to_signMatrix B hB gBPos gapB
  let compMid := prepareDirectComparison (signMatrix sA) B
    (signMatrix_hermitian sA) hB 1 gB (by decide) gBPos (signMatrix_gap sA) gapB
  let compSign := prepareDirectComparison (signMatrix sA) (signMatrix sB)
    (signMatrix_hermitian sA) (signMatrix_hermitian sB)
    1 1 (by decide) (by decide) (signMatrix_gap sA) (signMatrix_gap sB)
  have h1 := directSuspension_homotopic_left homA hA hB gAPos gBPos gapA gapB m.comparison compMid
  have h2 := directSuspension_homotopic_right homB (signMatrix_hermitian sA) hB
    (by decide) gBPos (signMatrix_gap sA) gapB compMid compSign
  have h3 := directSuspension_signMatrix_index sA sB compSign
  unfold boundaryIndex
  rw [h1, h2, h3, boolNegCount_diagSigns, boolNegCount_diagSigns]

/-- **Direct non-diagonalized suspension-winding bridge:**
`m.boundaryIndex = -suspensionWinding chain ...`. -/
theorem boundaryIndex_eq_neg_suspensionWinding {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    (chain : Chain (piece :: tail))
    (gA gB : Rational) (gAPos : 0 < gA) (gBPos : 0 < gB)
    (gapA : ∀ v, gA * Norm.vector v ≤ Norm.vector (matrixVector (piece.eval piece.start) v))
    (gapB : ∀ v, gB * Norm.vector v ≤ Norm.vector (matrixVector (chain.lastPiece.eval chain.lastPiece.stop) v))
    (ε : Rational) (εPos : 0 < ε)
    (m : DirectSuspensionModel (piece.eval piece.start) (chain.lastPiece.eval chain.lastPiece.stop)) :
    m.boundaryIndex = -suspensionWinding chain gA gB gAPos gBPos gapA gapB ε εPos := by
  rw [boundaryIndex_eq_neg_inertia_diff
        (piece.eval_hermitian chain.headHermitian piece.start)
        (chain.lastPiece.eval_hermitian chain.lastHermitian chain.lastPiece.stop)
        gAPos gBPos gapA gapB m,
      suspensionWinding_eq_inertia_diff chain gA gB gAPos gBPos gapA gapB ε εPos]

/-- **Direct non-diagonalized spectral-flow bridge (transverse `PathInventory`):**
`m.boundaryIndex = -inv.signedFlow`. -/
theorem boundaryIndex_eq_neg_signedFlow {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {chain : Chain (piece :: tail)} (inv : PathInventory chain)
    (m : DirectSuspensionModel (piece.eval piece.start) (chain.lastPiece.eval chain.lastPiece.stop)) :
    m.boundaryIndex = -inv.signedFlow := by
  have hA := piece.eval_hermitian chain.headHermitian piece.start
  have hB := chain.lastPiece.eval_hermitian chain.lastHermitian chain.lastPiece.stop
  have clearA := inv.startClear.inverse
  have clearB := inv.endClear.inverse
  rw [boundaryIndex_eq_neg_inertia_diff hA hB clearA.actionGap_pos clearB.actionGap_pos
        clearA.actionGap_lower clearB.actionGap_lower m,
      inv.signedFlow_eq_inertia_diff]

/-- **Direct non-diagonalized spectral-flow bridge (higher-order `IsolatedPathInventory`):**
`m.boundaryIndex = -inv.signedFlow`. -/
theorem boundaryIndex_eq_neg_isolatedSignedFlow {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {chain : Chain (piece :: tail)} (inv : IsolatedPathInventory chain)
    (m : DirectSuspensionModel (piece.eval piece.start) (chain.lastPiece.eval chain.lastPiece.stop)) :
    m.boundaryIndex = -inv.signedFlow := by
  have hA := piece.eval_hermitian chain.headHermitian piece.start
  have hB := chain.lastPiece.eval_hermitian chain.lastHermitian chain.lastPiece.stop
  have clearA := (Crossings.endpointClearOfZeroNullity _ (isolated_start_zero_eq_zero inv)).inverse
  have clearB := (Crossings.endpointClearOfZeroNullity _ (isolated_stop_zero_eq_zero inv)).inverse
  rw [boundaryIndex_eq_neg_inertia_diff hA hB clearA.actionGap_pos clearB.actionGap_pos
        clearA.actionGap_lower clearB.actionGap_lower m,
      inv.signedFlow_eq_inertia_diff]

/-- Construct a `DirectSuspensionModel` directly from any certified `PathInventory`
(deriving endpoint action gaps from its endpoint nondegeneracy). -/
def prepareOfInventory {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {chain : Chain (piece :: tail)} (inv : PathInventory chain) :
    DirectSuspensionModel (piece.eval piece.start) (chain.lastPiece.eval chain.lastPiece.stop) :=
  let clearA := inv.startClear.inverse
  let clearB := inv.endClear.inverse
  prepareOfChain chain clearA.actionGap clearB.actionGap clearA.actionGap_pos clearB.actionGap_pos
    clearA.actionGap_lower clearB.actionGap_lower

/-- Construct a `DirectSuspensionModel` directly from any certified `IsolatedPathInventory`. -/
def prepareOfIsolatedInventory {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {chain : Chain (piece :: tail)} (inv : IsolatedPathInventory chain) :
    DirectSuspensionModel (piece.eval piece.start) (chain.lastPiece.eval chain.lastPiece.stop) :=
  let clearA := (Crossings.endpointClearOfZeroNullity _ (isolated_start_zero_eq_zero inv)).inverse
  let clearB := (Crossings.endpointClearOfZeroNullity _ (isolated_stop_zero_eq_zero inv)).inverse
  prepareOfChain chain clearA.actionGap clearB.actionGap clearA.actionGap_pos clearB.actionGap_pos
    clearA.actionGap_lower clearB.actionGap_lower

end DirectSuspensionModel

end Purelib.LinearAlgebra.SpectralFlow.Index.Direct
