module

public import Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Signed primitive pullback at two finite coordinate observations

A source increment and its oppositely oriented target increment are
compared at their actual endpoint observations. The tangent defect and
the coefficient defect retain the chosen finite coordinate and coefficient
readings. The source coefficient error stays in the final estimate.
-/

namespace Purelib.Integration.Polynomial.Gaussian.Cell.Primitive

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_mul normSq_nonneg)
open Purelib.Data.Gaussian.Norm.Bounds (normSq_add_le_two normSq_sub_le_via normSq_sub_symm)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)

variable {sourceCoefficient targetCoefficient : CoefficientPolynomial} {sourceBox targetBox : Box}

/-- A finite pair bounds the target primitive's tangent remainder with its actual observed displacement defect. -/
public theorem pullback_pair_increment_bound (primitive : DensePrimitive targetCoefficient targetBox)
    {first last : Canonical} (firstInside : targetBox.Contains first) (lastInside : targetBox.Contains last)
    (displacement tangent : Canonical) :
    normSq (primitive.value.eval last - primitive.value.eval first -
      (targetCoefficient.eval first * tangent) * displacement) ≤
      2 * (primitive.remainderBound * normSq (last - first) ^ 2 +
        normSq (targetCoefficient.eval first) * normSq (last - first - tangent * displacement)) := by
  let diagonal := last - first
  let coefficient := targetCoefficient.eval first
  let remainder := primitive.value.eval last - primitive.value.eval first - coefficient * diagonal
  let defect := coefficient * (diagonal - tangent * displacement)
  have split :
      primitive.value.eval last - primitive.value.eval first - (coefficient * tangent) * displacement =
        remainder + defect := by
    dsimp only [remainder, defect, diagonal]
    ring1
  have firstBound := primitive.increment_bound firstInside lastInside
  have defectNorm := normSq_mul coefficient (diagonal - tangent * displacement)
  change normSq (primitive.value.eval last - primitive.value.eval first -
    (coefficient * tangent) * displacement) ≤ _
  rw [split]
  exact (normSq_add_le_two remainder defect).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_direct firstBound defectNorm.le) (by decide))

/-- The finite signed pullback error keeps both measured defects and the original source density error. -/
@[expose] public def signedPullbackError
    (source : DensePrimitive sourceCoefficient sourceBox) (target : DensePrimitive targetCoefficient targetBox)
    (sourceStart sourceStop targetStart targetStop tangent reading : Canonical) (widthError : Rational) : Rational :=
  let displacement := sourceStop - sourceStart
  let targetDisplacement := targetStart - targetStop
  let targetDensity := targetCoefficient.eval targetStop
  4 * (source.remainderBound * normSq displacement ^ 2 + widthError * normSq displacement) +
    4 * (normSq (reading - targetDensity * tangent) * normSq displacement +
      2 * (target.remainderBound * normSq targetDisplacement ^ 2 +
        normSq targetDensity * normSq (targetDisplacement - tangent * displacement)))

/-- Compare the sum of a source increment and an oppositely directed target increment.

The target's native stop corresponds to the source start, so the target
polynomial and tangent are read at that stop. Both measured defects use
the source-forward orientation. The source density error retains its
original bound and is multiplied by the same source displacement.
-/
public theorem signed_pullback_pair_error_le
    (source : DensePrimitive sourceCoefficient sourceBox) (target : DensePrimitive targetCoefficient targetBox)
    {sourceStart sourceStop targetStart targetStop : Canonical}
    (sourceStartInside : sourceBox.Contains sourceStart) (sourceStopInside : sourceBox.Contains sourceStop)
    (targetStartInside : targetBox.Contains targetStart) (targetStopInside : targetBox.Contains targetStop)
    (tangent reading : Canonical) (widthError : Rational)
    (width : normSq (reading - sourceCoefficient.eval sourceStart) ≤ widthError) :
    normSq ((source.value.eval sourceStop - source.value.eval sourceStart) +
        (target.value.eval targetStop - target.value.eval targetStart)) ≤
      signedPullbackError source target sourceStart sourceStop targetStart targetStop tangent reading widthError := by
  let displacement := sourceStop - sourceStart
  let targetDisplacement := targetStart - targetStop
  let targetDensity := targetCoefficient.eval targetStop
  let sourceIncrement := source.value.eval sourceStop - source.value.eval sourceStart
  let targetIncrement := target.value.eval targetStart - target.value.eval targetStop
  let sourceLinear := reading * displacement
  let targetLinear := (targetDensity * tangent) * displacement
  have width' := (normSq_sub_symm (sourceCoefficient.eval sourceStart) reading).trans_le width
  have sourceError := source.increment_bound_of_coefficient_error sourceStartInside sourceStopInside width'
  have targetError := pullback_pair_increment_bound target targetStopInside targetStartInside displacement tangent
  have linear : normSq (sourceLinear - targetLinear) =
      normSq (reading - targetDensity * tangent) * normSq displacement := by
    have difference : sourceLinear - targetLinear = (reading - targetDensity * tangent) * displacement := by
      dsimp only [sourceLinear, targetLinear]
      ring1
    exact (congrArg normSq difference).trans (normSq_mul _ _)
  have intermediate := (normSq_sub_le_via sourceLinear targetLinear targetIncrement).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_direct linear.le ((normSq_sub_symm targetLinear targetIncrement).trans_le targetError))
      (by decide))
  have estimate := (normSq_sub_le_via sourceIncrement sourceLinear targetIncrement).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_direct sourceError intermediate) (by decide))
  have signed : (source.value.eval sourceStop - source.value.eval sourceStart) +
      (target.value.eval targetStop - target.value.eval targetStart) = sourceIncrement - targetIncrement := by
    dsimp only [sourceIncrement, targetIncrement]
    ring1
  rw [signed]
  apply estimate.trans_eq
  unfold signedPullbackError
  ring1

end Purelib.Integration.Polynomial.Gaussian.Cell.Primitive
