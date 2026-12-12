module

public import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Seam.Comparison
public import Purelib.Curves.Superelliptic.Differentials.FacePrimitives.Canonical.Reference
import Purelib.Polynomial.Dense.Gaussian.PowerSum.Variation
import Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy.Triangle.Payment
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Tactic.Ring

/-! # The original whole-leaf primitive request also pays its same-source seam comparison -/

namespace Purelib.Curves.Superelliptic.Curve.RowPolynomials

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Dense.Gaussian.PowerSum (variationBound_mono_radius)
open Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy (paid_epsilon_sq_le)
open FaceEvaluation.AlignedInversePreparation.CanonicalPrimitive (leafTolerance leafTolerance_positive)

variable {degree : Nat.Positive.RootDegree} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {box : Box}
  {firstBound lastBound firstFloor lastFloor tolerance : Rational}

/-- A seam between models on the same original clearance uses at most the saved primitive request's multiplier. -/
public theorem SeamCoefficientPayment.bound_le_primitive
    (comparison : rows.SeamCoefficientPayment box firstBound lastBound firstFloor lastFloor tolerance)
    (paid : rows.PrimitivePayment box firstBound) (same : lastBound = firstBound) :
    comparison.bound ≤ paid.2.2.val := by
  have first : 1 + 4 / firstBound ≤ paid.2.1.val :=
    (Basic.le_max_left _ _).trans_eq paid.2.1.property.1.symm
  have last : 1 + 4 / lastBound ≤ paid.2.1.val :=
    (congrArg (fun value : Rational => 1 + 4 / value) same).trans_le first
  have radius : comparison.radius ≤ paid.2.1.val :=
    comparison.1.property.1.trans_le (Basic.max_le first last)
  exact comparison.2.1.property.1.trans_le
    ((variationBound_mono_radius rows.val box comparison.1.property.2 radius).trans_eq paid.2.2.property.1.symm)

/-- The original whole-leaf request is a positive same-sheet model tolerance before refining the mesh.

The old coarse primitive already pays this request or a smaller one.
A fine primitive prepared to the same tolerance on its original source
clearance meets the comparison margin at the same retained sample point.
-/
public theorem SeamCoefficientPayment.paid_leaf_model_budget
    (comparison : rows.SeamCoefficientPayment box firstBound lastBound firstFloor lastFloor tolerance)
    (paid : rows.PrimitivePayment box firstBound) (sameClearance : lastBound = firstBound)
    {epsilon lower quadrance : Rational} (quadrancePositive : 0 < quadrance) (epsilonPositive : 0 < epsilon)
    (readingLower : lower ≤ quadrance) (energyPaid : epsilon * (2 * quadrance + 3) < lower / 4)
    (afforded : tolerance ≤ leafTolerance (epsilon ^ 2 / 2) paid.2.2.val)
    (tolerancePositive : 0 < tolerance) :
    12 * comparison.bound * tolerance ≤ quadrance / 64 := by
  let target := epsilon ^ 2 / 2
  let bound := paid.2.2.val
  let request := leafTolerance target bound
  have boundNonnegative := paid.2.2.property.2
  have targetPositive : 0 < target :=
    Field.div_pos_direct (Arithmetic.pow_pos_direct epsilonPositive 2) (by decide)
  have requestPositive : 0 < request := leafTolerance_positive targetPositive boundNonnegative
  have denominator : 0 < 1 + bound :=
    Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide) boundNonnegative
  have larger : bound ≤ 1 + bound :=
    (show bound = 0 + bound by ring1).trans_le (Arithmetic.add_le_add_right_direct (by decide) bound)
  have multiplied : request * (1 + bound) = target / 4 :=
    Fraction.Field.div_mul_cancel_of_ne _ _ denominator.ne'
  have weightedLocal : comparison.bound * tolerance ≤ target / 4 :=
    (Arithmetic.mul_le_mul_of_nonneg_right_direct
      (comparison.bound_le_primitive paid sameClearance) tolerancePositive.le).trans
      ((Arithmetic.mul_le_mul_of_nonneg_left_direct afforded boundNonnegative).trans
        ((Fraction.Field.mul_comm bound request).trans_le
          ((Arithmetic.mul_le_mul_of_nonneg_left_direct larger requestPositive.le).trans_eq multiplied)))
  have budget : comparison.bound * tolerance ≤ target :=
    weightedLocal.trans ((show target / 4 = target * (4 : Rational)⁻¹ from rfl).trans_le
      ((Arithmetic.mul_le_mul_of_nonneg_left_direct (by decide : (4 : Rational)⁻¹ ≤ 1)
        targetPositive.le).trans_eq (Fraction.Field.mul_one_direct target)))
  have epsilonBound := paid_epsilon_sq_le quadrancePositive readingLower epsilonPositive energyPaid
  have targetScale : 12 * target = 6 * epsilon ^ 2 :=
    (show 12 * (epsilon ^ 2 / 2) = 6 * ((epsilon ^ 2 / 2) * 2) by ring1).trans
      (congrArg (fun value => 6 * value) (Fraction.Field.div_mul_cancel_of_ne _ _ (by decide)))
  have scaleRead : 6 * (quadrance / 384) = quadrance / 64 := by
    have divisor := (Fraction.Cast.Order.natCast_pos_direct (by decide : 0 < (384 : Nat))).ne'
    have second := Fraction.Field.div_mul_cancel_of_ne quadrance 64
      (Fraction.Cast.Order.natCast_pos_direct (by decide : 0 < (64 : Nat))).ne'
    apply Fraction.Field.mul_right_cancel_of_ne divisor
    calc
      _ = 6 * ((quadrance / 384) * 384) := by ring1
      _ = 6 * quadrance := congrArg (fun value => 6 * value)
        (Fraction.Field.div_mul_cancel_of_ne quadrance 384 divisor)
      _ = 6 * ((quadrance / 64) * 64) := congrArg (fun value => 6 * value) second.symm
      _ = _ := by ring1
  exact (Fraction.Field.mul_assoc 12 comparison.bound tolerance).trans_le
    (((Arithmetic.mul_le_mul_of_nonneg_left_direct budget (by decide)).trans_eq targetScale).trans
      ((Arithmetic.mul_le_mul_of_nonneg_left_direct epsilonBound (by decide)).trans_eq scaleRead))

end Purelib.Curves.Superelliptic.Curve.RowPolynomials
