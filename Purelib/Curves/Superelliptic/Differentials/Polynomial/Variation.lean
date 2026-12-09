module

public import Purelib.Curves.Superelliptic.Differentials.Polynomial
public import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Gaussian.Norm.Sum.Indexed
import Purelib.Data.Gaussian.Power
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Rational.Box.Bounds
import Purelib.Polynomial.Dense.Gaussian.Arithmetic
public import Purelib.Polynomial.Dense.Gaussian.Substitution.Composition
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Fraction

/-!
# Bivariate variation of the original cleared differential rows

The same saved row polynomials control displacement in the base point.
The supplied original cleared polynomial at the reference point controls
displacement in the sheet value. The finite sum bound retains every proper
denominator occurrence and all cross terms.
-/

namespace Purelib.Curves.Superelliptic.Curve.RowPolynomials

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial
open Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian
open Substitution.Composition (compose eval_compose)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Algebra.FiniteSum.Fin
open Purelib.Algebra.FiniteSum.Rational.Order (weight_sum_nonnegative)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {coefficients : GaussianVector curve.differentialDimension}

/-- The base-point variation multiplier for the same saved rows and two boxes.

The source-box quadrance is bound once outside the finite row callback.
Each original proper-denominator occurrence contributes its own row slope
and its original complementary sheet power, including empty or zero rows.
-/
@[expose] public def xVariationBound (rows : curve.RowPolynomials coefficients)
    (baseBox sourceBox : Box) : Fraction.Rational :=
  let count := sheets - 1
  let radiusSq := sourceBox.normSqBound
  (count : Fraction.Rational) * sumFin (fun denominator : Fin count =>
    Bounds.Box.denseLipschitzBound (rows.val denominator) baseBox *
      radiusSq ^ (count - (denominator.val + 1)))

/-- The multiplier reads precisely the original row slopes and complementary powers. -/
public theorem xVariationBound_eq (rows : curve.RowPolynomials coefficients) (baseBox sourceBox : Box) :
    rows.xVariationBound baseBox sourceBox =
      ((sheets - 1 : Nat) : Fraction.Rational) * sumFin (fun denominator : Fin (sheets - 1) =>
        Bounds.Box.denseLipschitzBound (rows.val denominator) baseBox *
          sourceBox.normSqBound ^ (sheets - 1 - (denominator.val + 1))) := rfl

/-- The same retained base-point variation multiplier is nonnegative, including an empty row family. -/
public theorem xVariationBound_nonneg (rows : curve.RowPolynomials coefficients) (baseBox sourceBox : Box) :
    0 ≤ rows.xVariationBound baseBox sourceBox := by
  rewrite [rows.xVariationBound_eq baseBox sourceBox]
  apply Order.Arithmetic.mul_nonneg_direct
  · exact Fraction.Cast.Order.natCast_le_direct (Nat.zero_le (sheets - 1))
  · apply weight_sum_nonnegative
    intro denominator
    exact Order.Arithmetic.mul_nonneg_direct
      (Bounds.Box.denseLipschitzBound_pos (rows.val denominator) baseBox).le
      (Order.Arithmetic.pow_nonneg_direct sourceBox.normSqBound_nonneg _)

/-- The cleared evaluation is the same original saved-row sum at its exact complementary powers. -/
public theorem cleared_eval_saved (rows : curve.RowPolynomials coefficients) (point sheet : Canonical) :
    (curve.clearedPolynomial coefficients rows point).eval sheet =
      sumFin (fun denominator : Fin (sheets - 1) =>
        (rows.val denominator).eval point * sheet ^ (sheets - 1 - (denominator.val + 1))) := by
  apply (curve.clearedPolynomial_eval coefficients rows point sheet).trans
  apply sumFin_congr
  intro denominator
  exact congrArg (fun polynomial : CoefficientPolynomial =>
    polynomial.eval point * sheet ^ (sheets - 1 - (denominator.val + 1)))
      (rows.row_eq denominator).symm

/-- The original saved-row reciprocal sum gives the cleared value after multiplying by the common sheet power. -/
public theorem cleared_eq_reciprocal (rows : curve.RowPolynomials coefficients)
    (point root : Canonical) (nonzero : root ≠ 0) :
    (curve.clearedPolynomial coefficients rows point).eval root =
      (sumFin fun row => (rows.val row).eval point * (root⁻¹) ^ (row.val + 1)) *
        root ^ (sheets - 1) := by
  rw [rows.cleared_eval_saved, ← sumFin_mul_right]
  apply sumFin_congr
  intro row
  have difference := Nat.sub_add_cancel (Nat.succ_le_of_lt row.isLt)
  have power :=
    (congrArg (fun exponent => root ^ exponent) difference.symm).trans
      (pow_add root (sheets - 1 - (row.val + 1)) (row.val + 1))
  have cancel : (root⁻¹) ^ (row.val + 1) * root ^ (row.val + 1) = 1 := by
    rw [← Gaussian.Power.inv_pow root nonzero]
    exact Canonical.inv_mul_cancel _ (Gaussian.Power.pow_ne_zero_direct root nonzero _)
  change _ = _ * root ^ (sheets - 1)
  rw [power]
  calc
    _ = (rows.val row).eval point * (root ^ (sheets - 1 - (row.val + 1)) * 1) :=
      congrArg _ (mul_one _).symm
    _ = _ := by rw [← cancel]; ring1

/-- Specialize the cleared numerator to a polynomial base coordinate in the branch parameter.

The original denominator order supplies the descending coefficients of the
cleared expression. One Horner fold composes every saved row with the same
base polynomial and appends it at the corresponding power of the parameter.
-/
public def composeCleared (rows : curve.RowPolynomials coefficients) (base : CoefficientPolynomial) :
    CoefficientPolynomial :=
  (List.ofFn rows.val).foldl
    (fun accumulator row => DensePolynomial.shift 1 accumulator + compose row base) 0

/-- Readback of `composeCleared` as its original Horner composition fold. -/
public theorem composeCleared_eq (rows : curve.RowPolynomials coefficients) (base : CoefficientPolynomial) :
    rows.composeCleared base =
      (List.ofFn rows.val).foldl
        (fun accumulator row => DensePolynomial.shift 1 accumulator + compose row base) 0 := by
  rfl

/-- Evaluate the same Horner fold after composing each saved row with the common base polynomial. -/
private theorem eval_composeCleared_fold (base : CoefficientPolynomial) (sheet : Canonical) :
    ∀ (rows : List CoefficientPolynomial) (accumulator : CoefficientPolynomial),
      (rows.foldl (fun acc row => DensePolynomial.shift 1 acc + compose row base) accumulator).eval sheet =
      (rows.map fun row => row.eval (base.eval sheet)).foldl
        (fun value coefficient => value * sheet + coefficient) (accumulator.eval sheet)
  | [], _ => rfl
  | row :: rest, accumulator => by
      have step : (DensePolynomial.shift 1 accumulator + compose row base).eval sheet =
          accumulator.eval sheet * sheet + row.eval (base.eval sheet) :=
        (DensePolynomial.eval_add _ _ sheet).trans
          (congrArg₂ (· + ·) (Arithmetic.eval_shift_one accumulator sheet) (eval_compose row base sheet))
      exact (eval_composeCleared_fold base sheet rest
        (DensePolynomial.shift 1 accumulator + compose row base)).trans
        (congrArg ((rest.map fun row => row.eval (base.eval sheet)).foldl
          (fun value coefficient => value * sheet + coefficient)) step)

/-- The specialized polynomial reads the original cleared numerator at the modeled base and the same parameter. -/
public theorem composeCleared_eval (rows : curve.RowPolynomials coefficients)
    (base : CoefficientPolynomial) (sheet : Canonical) :
    (rows.composeCleared base).eval sheet =
      (curve.clearedPolynomial coefficients rows (base.eval sheet)).eval sheet := by
  have read := eval_composeCleared_fold base sheet (List.ofFn rows.val) 0
  rw [Data.List.OfFn.Basic.map_ofFn, DensePolynomial.eval_zero] at read
  exact read.trans (congrArg (DensePolynomial.evalCoeffs sheet)
    (curve.clearedPolynomial_saved_coeffs coefficients rows (base.eval sheet))).symm

/-- Base-point variation of the original ordered rows with a common powered parameter. -/
private theorem eval_x_variation_of_power (rows : curve.RowPolynomials coefficients) (baseBox : Box)
    (point anchor sheet : Canonical) (pointInside : baseBox.Contains point)
    (anchorInside : baseBox.Contains anchor) (radius : Fraction.Rational)
    (sheetBound : Norm.Basic.normSq sheet ≤ radius) (power : Fin (sheets - 1) → Nat) :
    Norm.Basic.normSq
      (sumFin (fun row : Fin (sheets - 1) => (rows.val row).eval point * sheet ^ power row) -
        sumFin (fun row : Fin (sheets - 1) => (rows.val row).eval anchor * sheet ^ power row)) ≤
      (((sheets - 1 : Nat) : Fraction.Rational) * sumFin (fun row : Fin (sheets - 1) =>
        Bounds.Box.denseLipschitzBound (rows.val row) baseBox * radius ^ power row)) *
          Norm.Basic.normSq (point - anchor) := by
  have bounded (denominator : Fin (sheets - 1)) :
      Norm.Basic.normSq
        ((rows.val denominator).eval point * sheet ^ (power denominator) -
          (rows.val denominator).eval anchor * sheet ^ (power denominator)) ≤
        (Bounds.Box.denseLipschitzBound (rows.val denominator) baseBox *
          radius ^ (power denominator)) *
            Norm.Basic.normSq (point - anchor) := by
    let exponent := power denominator
    have rowBound := Bounds.Box.normSq_eval_sub_eval_le_denseLipschitzBound
      (rows.val denominator) pointInside anchorInside
    have powerBound : Norm.Basic.normSq (sheet ^ exponent) ≤ radius ^ exponent :=
      (Power.normSq_pow sheet exponent).trans_le
        (Order.Arithmetic.pow_le_pow_direct (Norm.Basic.normSq_nonneg sheet)
          sheetBound exponent)
    have difference :
        (rows.val denominator).eval point * sheet ^ exponent -
            (rows.val denominator).eval anchor * sheet ^ exponent =
          ((rows.val denominator).eval point - (rows.val denominator).eval anchor) * sheet ^ exponent := by
      ring1
    calc
      _ = Norm.Basic.normSq
          (((rows.val denominator).eval point - (rows.val denominator).eval anchor) * sheet ^ exponent) :=
        congrArg Norm.Basic.normSq difference
      _ = Norm.Basic.normSq ((rows.val denominator).eval point - (rows.val denominator).eval anchor) *
          Norm.Basic.normSq (sheet ^ exponent) := Norm.Basic.normSq_mul _ _
      _ ≤ (Bounds.Box.denseLipschitzBound (rows.val denominator) baseBox *
            Norm.Basic.normSq (point - anchor)) * radius ^ exponent :=
        Order.Arithmetic.mul_le_mul_direct rowBound powerBound
          (Norm.Basic.normSq_nonneg (sheet ^ exponent))
          (Order.Arithmetic.mul_nonneg_direct
            (Bounds.Box.denseLipschitzBound_pos (rows.val denominator) baseBox).le
            (Norm.Basic.normSq_nonneg (point - anchor)))
      _ = (Bounds.Box.denseLipschitzBound (rows.val denominator) baseBox *
            radius ^ (power denominator)) *
              Norm.Basic.normSq (point - anchor) := by
        change (Bounds.Box.denseLipschitzBound (rows.val denominator) baseBox *
          Norm.Basic.normSq (point - anchor)) * radius ^ exponent =
            (Bounds.Box.denseLipschitzBound (rows.val denominator) baseBox *
              radius ^ exponent) * Norm.Basic.normSq (point - anchor)
        ring1
  have estimate := Norm.Sum.Indexed.normSq_sumFin_sub_le_count_mul_sumFin
    (fun denominator : Fin (sheets - 1) =>
      (rows.val denominator).eval point * sheet ^ (power denominator))
    (fun denominator : Fin (sheets - 1) =>
      (rows.val denominator).eval anchor * sheet ^ (power denominator))
    (fun denominator : Fin (sheets - 1) =>
      (Bounds.Box.denseLipschitzBound (rows.val denominator) baseBox *
        radius ^ (power denominator)) * Norm.Basic.normSq (point - anchor))
    bounded
  apply estimate.trans_eq
  calc
    _ = ((sheets - 1 : Nat) : Fraction.Rational) *
        (sumFin (fun denominator : Fin (sheets - 1) =>
          Bounds.Box.denseLipschitzBound (rows.val denominator) baseBox *
            radius ^ (power denominator)) *
              Norm.Basic.normSq (point - anchor)) :=
      congrArg (((sheets - 1 : Nat) : Fraction.Rational) * ·)
        (sumFin_mul_right (fun denominator : Fin (sheets - 1) =>
          Bounds.Box.denseLipschitzBound (rows.val denominator) baseBox *
            radius ^ (power denominator))
              (Norm.Basic.normSq (point - anchor)))
    _ = (((sheets - 1 : Nat) : Fraction.Rational) *
        sumFin (fun denominator : Fin (sheets - 1) =>
          Bounds.Box.denseLipschitzBound (rows.val denominator) baseBox *
            radius ^ (power denominator))) *
              Norm.Basic.normSq (point - anchor) := (Fraction.Field.mul_assoc _ _ _).symm

/-- Base-point variation at one fixed sheet retains every original row occurrence. -/
private theorem eval_x_variation (rows : curve.RowPolynomials coefficients) (baseBox sourceBox : Box)
    (point anchor sheet : Canonical) (pointInside : baseBox.Contains point)
    (anchorInside : baseBox.Contains anchor) (sheetInside : sourceBox.Contains sheet) :
    Norm.Basic.normSq
      (sumFin (fun denominator : Fin (sheets - 1) =>
          (rows.val denominator).eval point * sheet ^ (sheets - 1 - (denominator.val + 1))) -
        sumFin (fun denominator : Fin (sheets - 1) =>
          (rows.val denominator).eval anchor * sheet ^ (sheets - 1 - (denominator.val + 1)))) ≤
      rows.xVariationBound baseBox sourceBox * Norm.Basic.normSq (point - anchor) := by
  exact (eval_x_variation_of_power rows baseBox point anchor sheet pointInside anchorInside sourceBox.normSqBound
    (sourceBox.normSq_le_normSqBound sheetInside) (fun row => sheets - 1 - (row.val + 1))).trans_eq
      (congrArg (· * Norm.Basic.normSq (point - anchor)) (rows.xVariationBound_eq baseBox sourceBox).symm)

/-- The original reciprocal rows vary by a finite base-point Lipschitz bound at one fixed inverse sheet.

The same reciprocal reading multiplies each row at both bases. Its
positive denominator exponents determine the actual powered bounds.
-/
public theorem reciprocal_x_variation (rows : curve.RowPolynomials coefficients) (baseBox : Box)
    (point anchor inverse : Canonical) (pointInside : baseBox.Contains point)
    (anchorInside : baseBox.Contains anchor) (radius : Fraction.Rational)
    (inverseBound : Norm.Basic.normSq inverse ≤ radius) :
    Norm.Basic.normSq
      (sumFin (fun row => (rows.val row).eval point * inverse ^ (row.val + 1)) -
        sumFin (fun row => (rows.val row).eval anchor * inverse ^ (row.val + 1))) ≤
      (((sheets - 1 : Nat) : Fraction.Rational) * sumFin (fun row =>
        Bounds.Box.denseLipschitzBound (rows.val row) baseBox * radius ^ (row.val + 1))) *
          Norm.Basic.normSq (point - anchor) :=
  eval_x_variation_of_power rows baseBox point anchor inverse pointInside anchorInside radius inverseBound
    (fun row => row.val + 1)

/-- Compare the specialized numerator to the paid base point on the same branch parameter.

Both base readings lie in the same base box. The original saved-row
variation multiplier pays the discrepancy using the parameter's box and
the actual base model error.
-/
public theorem composeCleared_error (rows : curve.RowPolynomials coefficients) (base : CoefficientPolynomial)
    (baseBox sourceBox : Box) {paid sheet : Canonical} (paidInside : baseBox.Contains paid)
    (modelInside : baseBox.Contains (base.eval sheet)) (sheetInside : sourceBox.Contains sheet) :
    Norm.Basic.normSq
      ((curve.clearedPolynomial coefficients rows paid).eval sheet - (rows.composeCleared base).eval sheet) ≤
      rows.xVariationBound baseBox sourceBox * Norm.Basic.normSq (paid - base.eval sheet) := by
  exact (congrArg₂ (fun actual model => Norm.Basic.normSq (actual - model))
    (rows.cleared_eval_saved paid sheet)
    ((rows.composeCleared_eval base sheet).trans (rows.cleared_eval_saved (base.eval sheet) sheet))).trans_le
    (rows.eval_x_variation baseBox sourceBox paid (base.eval sheet) sheet paidInside modelInside sheetInside)

/-- Both variables of the original cleared row expression obey the supplied cached multipliers.

The supplied reference polynomial is the same original cleared polynomial
at the supplied anchor. Both base points lie in the original base box and
both sheet readings in the original source box. Splitting through the
reference polynomial at the new sheet preserves all bivariate cross terms.
-/
public theorem eval_variation (rows : curve.RowPolynomials coefficients) (baseBox sourceBox : Box)
    (reference : CoefficientPolynomial) (point anchor sheet anchorSheet : Canonical)
    (reference_eq : reference = curve.clearedPolynomial coefficients rows anchor)
    (A LH : Fraction.Rational) (A_eq : A = rows.xVariationBound baseBox sourceBox)
    (LH_eq : LH = Bounds.Box.denseLipschitzBound reference sourceBox)
    (pointInside : baseBox.Contains point) (anchorInside : baseBox.Contains anchor)
    (sheetInside : sourceBox.Contains sheet) (anchorSheetInside : sourceBox.Contains anchorSheet) :
    Norm.Basic.normSq
      (sumFin (fun denominator : Fin (sheets - 1) =>
          (rows.val denominator).eval point * sheet ^ (sheets - 1 - (denominator.val + 1))) -
        reference.eval anchorSheet) ≤
      2 * (A * Norm.Basic.normSq (point - anchor) + LH * Norm.Basic.normSq (sheet - anchorSheet)) := by
  have referenceAt : reference.eval sheet = sumFin (fun denominator : Fin (sheets - 1) =>
      (rows.val denominator).eval anchor * sheet ^ (sheets - 1 - (denominator.val + 1))) :=
    (congrArg (fun polynomial : CoefficientPolynomial => polynomial.eval sheet) reference_eq).trans
      (rows.cleared_eval_saved anchor sheet)
  have spatial := ((congrArg (fun value : Canonical => Norm.Basic.normSq
      (sumFin (fun denominator : Fin (sheets - 1) =>
        (rows.val denominator).eval point * sheet ^ (sheets - 1 - (denominator.val + 1))) - value))
          referenceAt).trans_le
      (rows.eval_x_variation baseBox sourceBox point anchor sheet pointInside anchorInside sheetInside)).trans_eq
        (congrArg (· * Norm.Basic.normSq (point - anchor)) A_eq.symm)
  have vertical := (Bounds.Box.normSq_eval_sub_eval_le_denseLipschitzBound reference
    sheetInside anchorSheetInside).trans_eq
      (congrArg (· * Norm.Basic.normSq (sheet - anchorSheet)) LH_eq.symm)
  exact (Norm.Bounds.normSq_sub_le_via
    (sumFin (fun denominator : Fin (sheets - 1) =>
      (rows.val denominator).eval point * sheet ^ (sheets - 1 - (denominator.val + 1))))
    (reference.eval sheet) (reference.eval anchorSheet)).trans
      (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Order.Arithmetic.add_le_add_direct spatial vertical) (by decide))

/-- The same bound applies to the original cleared polynomial's scalar evaluation.

Only its original saved-row evaluation readback transports the preceding
bound. No second row computation, polynomial construction or comparison
argument is introduced by this scalar proof.
-/
public theorem cleared_eval_variation (rows : curve.RowPolynomials coefficients) (baseBox sourceBox : Box)
    (reference : CoefficientPolynomial) (point anchor sheet anchorSheet : Canonical)
    (reference_eq : reference = curve.clearedPolynomial coefficients rows anchor)
    (A LH : Fraction.Rational) (A_eq : A = rows.xVariationBound baseBox sourceBox)
    (LH_eq : LH = Bounds.Box.denseLipschitzBound reference sourceBox)
    (pointInside : baseBox.Contains point) (anchorInside : baseBox.Contains anchor)
    (sheetInside : sourceBox.Contains sheet) (anchorSheetInside : sourceBox.Contains anchorSheet) :
    Norm.Basic.normSq
      ((curve.clearedPolynomial coefficients rows point).eval sheet - reference.eval anchorSheet) ≤
      2 * (A * Norm.Basic.normSq (point - anchor) + LH * Norm.Basic.normSq (sheet - anchorSheet)) :=
  (congrArg (fun value : Canonical => Norm.Basic.normSq (value - reference.eval anchorSheet))
    (rows.cleared_eval_saved point sheet)).trans_le
      (rows.eval_variation baseBox sourceBox reference point anchor sheet anchorSheet reference_eq A LH A_eq LH_eq
        pointInside anchorInside sheetInside anchorSheetInside)

end Purelib.Curves.Superelliptic.Curve.RowPolynomials
