module

import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Primitive.Remainder
public import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Boundary.Energy
public import Purelib.Curves.Superelliptic.Differentials.FacePrimitives.Canonical.Reference
import Purelib.Polynomial.Dense.Gaussian.Bounds.Coefficients.Envelope.Majorant
public import Purelib.Polynomial.Dense.Gaussian.Bounds.Coefficients.Envelope.Antiderivative
public import Purelib.Polynomial.Dense.Gaussian.PowerSum
public import Purelib.RootIsolation.Power.Mesh.EnergyLoss
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Approximation.Rational.Geometric.Search.FirstAccepted
import Purelib.Data.Gaussian.Power.Bounds
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
-- Unfold `BoundaryPrimitive.valueCeiling` and `PowerSum.derivativeBound` for envelope majorization.
import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Boundary.Energy
import Purelib.Polynomial.Dense.Gaussian.PowerSum
import Purelib.Tactic.Ring

/-! # Coefficient-independent envelope bounds for normalized differential vectors -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Algebra.FiniteSum.Rational.Order (weight_le_sum weight_sum_nonnegative)
open Purelib.Algebra.FiniteSum.Rational.Order.Positivity (sumFin_mono)
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_nonneg)
open Purelib.Data.Gaussian.Power.Bounds.ApproximationQuotientVariation (powerSlope powerSlope_nonnegative)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial
open Dense.Gaussian
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Dense.Gaussian.Bounds.Coefficients (Envelope)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget
open Curve.RowPolynomials (BoundaryPrimitive)
open Curve.RowPolynomials.FaceEvaluation.AlignedInversePreparation.CanonicalPrimitive
  (leafTolerance leafTolerance_positive)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {coefficients : GaussianVector curve.differentialDimension}

/-- Uniform normalized upper bound for the reciprocal variation multiplier on a box. -/
public def uniformVariationBound (curve : Curve sheets DegreeShape) (box : Box) (radius : Rational) : Rational :=
  ((sheets - 1 : Nat) : Rational) * sumFin (fun row : Fin (sheets - 1) =>
    (curve.normalizedRowEnvelope row).valueMajorant box * powerSlope radius (row.val + 1))

/-- The uniform variation bound is nonnegative whenever the radius is nonnegative. -/
public theorem uniformVariationBound_nonnegative (curve : Curve sheets DegreeShape) (box : Box)
    {radius : Rational} (nonnegative : 0 ≤ radius) :
    0 ≤ uniformVariationBound curve box radius :=
  Arithmetic.mul_nonneg_direct (Rat.Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _))
    (weight_sum_nonnegative _ fun row =>
      Arithmetic.mul_nonneg_direct ((curve.normalizedRowEnvelope row).valueMajorant_positive box).le
        (powerSlope_nonnegative nonnegative (row.val + 1)))

/-- Every normalized coefficient vector's variation multiplier fits the uniform bound. -/
public theorem variationBound_le_uniform (rows : curve.RowPolynomials coefficients)
    (bounded : ∀ index, normSq (coefficients index) ≤ 2) (box : Box)
    {radius : Rational} (nonnegative : 0 ≤ radius) :
    PowerSum.variationBound rows.val box radius ≤ uniformVariationBound curve box radius := by
  apply Arithmetic.mul_le_mul_of_nonneg_left_direct _ (Rat.Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _))
  apply sumFin_mono
  intro row
  exact Arithmetic.mul_le_mul_of_nonneg_right_direct
    ((rows.normalizedRowEnvelope_fits bounded row).valueMajorant_le box)
    (powerSlope_nonnegative nonnegative (row.val + 1))

/-- Uniform normalized upper bound for the mixed value ceiling on a box. -/
public def uniformValueCeiling (curve : Curve sheets DegreeShape) (box : Box) (inverseUpper : Rational) : Rational :=
  ((sheets - 1 : Nat) : Rational) * sumFin (fun row : Fin (sheets - 1) =>
    (curve.normalizedRowEnvelope row).valueMajorant box * inverseUpper ^ (row.val + 1))

/-- Every normalized coefficient vector's mixed value ceiling fits the uniform bound. -/
public theorem valueCeiling_le_uniform {degree : Nat.Positive.RootDegree}
    {curve : Curve degree.value DegreeShape} {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients)
    (bounded : ∀ index, normSq (coefficients index) ≤ 2) (box : Box)
    {inverseUpper : Rational} (nonnegative : 0 ≤ inverseUpper) :
    BoundaryPrimitive.valueCeiling rows box inverseUpper ≤ uniformValueCeiling curve box inverseUpper := by
  apply Arithmetic.mul_le_mul_of_nonneg_left_direct _ (Rat.Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _))
  apply sumFin_mono
  intro row
  exact Arithmetic.mul_le_mul_of_nonneg_right_direct
    ((rows.normalizedRowEnvelope_fits bounded row).valueMajorant_le box)
    (Arithmetic.pow_nonneg_direct nonnegative (row.val + 1))

/-- Uniform normalized upper bound for one row's derivative ceiling on a box. -/
private def uniformRowDerivativeBound (curve : Curve sheets DegreeShape) (box : Box)
    (radius inverseDerivative : Rational) (row : Fin (sheets - 1)) : Rational :=
  2 * ((curve.normalizedRowEnvelope row).derivativeEnvelope.valueMajorant box * radius ^ (row.val + 1) +
    (curve.normalizedRowEnvelope row).valueMajorant box *
      ((normSq ((row.val : Canonical) + 1) * radius ^ row.val) * inverseDerivative))

/-- Uniform normalized upper bound for the complete mixed derivative ceiling on a box. -/
public def uniformDerivativeBound (curve : Curve sheets DegreeShape) (box : Box)
    (radius inverseDerivative : Rational) : Rational :=
  ((sheets - 1 : Nat) : Rational) * sumFin (uniformRowDerivativeBound curve box radius inverseDerivative)

/-- Every normalized coefficient vector's mixed derivative ceiling fits the uniform bound. -/
public theorem derivativeBound_le_uniform (rows : curve.RowPolynomials coefficients)
    (bounded : ∀ index, normSq (coefficients index) ≤ 2) (box : Box)
    {radius inverseDerivative : Rational} (radiusNonneg : 0 ≤ radius) (derivNonneg : 0 ≤ inverseDerivative) :
    PowerSum.derivativeBound rows.val box radius inverseDerivative ≤
      uniformDerivativeBound curve box radius inverseDerivative := by
  apply Arithmetic.mul_le_mul_of_nonneg_left_direct _ (Rat.Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _))
  apply sumFin_mono
  intro row
  have rowFit := rows.normalizedRowEnvelope_fits bounded row
  have factorNonneg : 0 ≤ (normSq ((row.val : Canonical) + 1) * radius ^ row.val) * inverseDerivative :=
    Arithmetic.mul_nonneg_direct
      (Arithmetic.mul_nonneg_direct (normSq_nonneg _) (Arithmetic.pow_nonneg_direct radiusNonneg row.val))
      derivNonneg
  have first := Arithmetic.mul_le_mul_of_nonneg_right_direct
    (rowFit.derivative.valueMajorant_le box) (Arithmetic.pow_nonneg_direct radiusNonneg (row.val + 1))
  have second := Arithmetic.mul_le_mul_of_nonneg_right_direct
    (rowFit.valueMajorant_le box) factorNonneg
  exact Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct first second) (by decide)

/-- Monotonicity of a cell energy-loss request's selected depth in its coefficient and derivative bounds. -/
public theorem energyLossRequest_stage_le {box : Box} {degree : Nat.Positive.RootDegree}
    {firstCoeff lastCoeff firstDeriv lastDeriv requested : Rational} {floor : Nat}
    (firstCoeffNonneg : 0 ≤ firstCoeff) (coeffLe : firstCoeff ≤ lastCoeff)
    (derivLe : firstDeriv ≤ lastDeriv) (positive : 0 < requested)
    (first : Mesh.EnergyLossRequest box degree firstCoeff firstDeriv requested floor)
    (last : Mesh.EnergyLossRequest box degree lastCoeff lastDeriv requested floor) :
    first.2.stage ≤ last.2.stage := by
  have scaleMono : Mesh.energyLossScale box degree firstCoeff ≤ Mesh.energyLossScale box degree lastCoeff :=
    Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_right_direct (Arithmetic.mul_le_mul_of_nonneg_left_direct coeffLe (by decide)) 3)
      (Arithmetic.mul_nonneg_direct (Rat.Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _))
        box.diagonalSq_nonneg)
  have firstScaleNonneg : 0 ≤ Mesh.energyLossScale box degree firstCoeff :=
    Arithmetic.mul_nonneg_direct
      (Arithmetic.mul_nonneg_direct (Rat.Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _))
        box.diagonalSq_nonneg)
      (add_nonneg (Arithmetic.mul_nonneg_direct (by decide) firstCoeffNonneg) (by decide))
  have firstDenomPos : 0 < 1 + Mesh.energyLossScale box degree firstCoeff :=
    Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide) firstScaleNonneg
  have fracLe :
      requested / (1 + Mesh.energyLossScale box degree lastCoeff) ≤
        requested / (1 + Mesh.energyLossScale box degree firstCoeff) :=
    Field.div_le_div_of_nonneg_left_direct positive.le firstDenomPos
      (Arithmetic.add_le_add_direct (Basic.le_refl 1) scaleMono)
  have epsLe : last.1.val ≤ first.1.val :=
    last.1.property.1.trans_le
      ((Basic.min_le_min (Basic.le_refl _) fracLe).trans_eq first.1.property.1.symm)
  have targetLe : last.1.val ^ 2 / 2 ≤ first.1.val ^ 2 / 2 :=
    Field.divide_mono (Arithmetic.pow_le_pow_direct last.1.property.2.1.le epsLe 2) (by decide)
  have slopeLe : 4 * firstDeriv * box.diagonalSq ≤ 4 * lastDeriv * box.diagonalSq :=
    Arithmetic.mul_le_mul_of_nonneg_right_direct
      (Arithmetic.mul_le_mul_of_nonneg_left_direct derivLe (by decide)) box.diagonalSq_nonneg
  exact first.2.stage_le_of_dominates last.2 (Nat.le_refl floor) slopeLe targetLe

/-- Common tolerance chosen from a finite vector of nonnegative slopes. -/
public def prepareUniformTolerance {count : Nat} (slope : Fin count → Rational)
    (nonnegative : ∀ index, 0 ≤ slope index) (epsilon : Rational) (epsilonPositive : 0 < epsilon) :
    {tolerance : Rational // 0 < tolerance ∧
      ∀ (index : Fin count) (actual : Rational), 0 ≤ actual → actual ≤ slope index →
        tolerance ≤ leafTolerance (epsilon ^ 2 / 2) actual ∧ actual * tolerance ≤ epsilon ^ 2 / 2} := by
  let common := sumFin slope
  let target := epsilon ^ 2 / 2
  let tolerance := leafTolerance target common
  have commonNonneg := weight_sum_nonnegative slope nonnegative
  have targetPos : 0 < target := Field.div_pos_direct (Arithmetic.pow_pos_direct epsilonPositive 2) (by decide)
  have tolPos : 0 < tolerance := leafTolerance_positive targetPos commonNonneg
  have quarterPos : (0 : Rational) < 4 := by decide
  have quarterNonneg := (Field.div_pos_direct targetPos quarterPos).le
  have denomPos : 0 < 1 + common := Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide) commonNonneg
  have commonLe : common ≤ 1 + common :=
    (show common = 0 + common by ring1).trans_le (Arithmetic.add_le_add_right_direct (by decide) common)
  have weighted : common * tolerance ≤ target / 4 :=
    (Rat.Fraction.Field.mul_comm _ _).trans_le
      ((Arithmetic.mul_le_mul_of_nonneg_left_direct commonLe tolPos.le).trans_eq
        (Rat.Fraction.Field.div_mul_cancel_of_ne _ _ denomPos.ne'))
  have quarterLe : target / 4 ≤ target :=
    (Field.div_le_iff_pos quarterPos).mpr ((Rat.Fraction.Field.mul_one_direct _).symm.trans_le
      (Arithmetic.mul_le_mul_of_nonneg_left_direct (by decide : (1 : Rational) ≤ 4) targetPos.le))
  refine ⟨tolerance, tolPos, fun index actual actualNonneg actualLe => ?_⟩
  have boundLe : actual ≤ common := actualLe.trans (weight_le_sum slope nonnegative index)
  have localPos : 0 < 1 + actual := Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide) actualNonneg
  exact ⟨Field.div_le_div_of_nonneg_left_direct quarterNonneg localPos
      (Arithmetic.add_le_add_direct (Basic.le_refl _) boundLe),
    (Arithmetic.mul_le_mul_of_nonneg_right_direct boundLe tolPos.le).trans (weighted.trans quarterLe)⟩

end Purelib.Curves.Superelliptic.Periods.HigherDegree
