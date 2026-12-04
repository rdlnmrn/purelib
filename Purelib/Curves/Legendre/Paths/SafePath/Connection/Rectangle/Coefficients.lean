module

public import Purelib.Curves.Legendre.Paths.SafePath.Connection.Rectangle.Orientation
public import Purelib.Curves.Legendre.Periods.Jets.Connection.Exchange.Bounds
import Purelib.Curves.Legendre.PicardFuchs.Clearance.Increment
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Rational.Box.Bounds
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Tactic.Ring

/-! # A common connection coefficient bound on the original rectangle -/

public section

namespace Purelib.Curves.Legendre.Paths.SafePath.Connection.Rectangle

open Purelib.Curves.Legendre.Periods.Jets.Connection
open Purelib.Curves.Legendre.PicardFuchs.Clearance (ParameterClearance)
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Geometry.Rational
open Purelib.LinearAlgebra.Gaussian

variable {box : Box} (zero : Box.OutsideSide.Prepared box 0) (one : Box.OutsideSide.Prepared box 1)

/-- Bound the matrix ceiling of every actual parameter in the same box.

The two prepared outside margins supply the same increment budget and
positive denominator floor everywhere in the rectangle. The box's
original quadrance ceiling pays the varying parameter contribution.
-/
def matrixCeilingOnBox : Rational :=
  4 * ((2 * (box.normSqBound + min zero.margin one.margin / 4) + 1) *
    (4 * (zero.margin / 4) * (one.margin / 4))⁻¹)

/-- Every local matrix ceiling is paid by the same rectangle-wide bound. -/
theorem matrixCeiling_le_onBox {parameter : Canonical} (inside : box.Contains parameter) :
    matrixCeiling (clearance zero one inside) ≤ matrixCeilingOnBox zero one :=
  matrixCeiling_le_of_quadrance (clearance zero one inside) (Box.normSq_le_normSqBound inside)

/-- The rectangle-wide matrix ceiling is nonnegative. -/
theorem matrixCeilingOnBox_nonnegative : 0 ≤ matrixCeilingOnBox zero one :=
  (matrixCeiling_nonnegative (clearance zero one box.contains_anchor)).trans
    (matrixCeiling_le_onBox zero one box.contains_anchor)

/-- The original connection matrix at each parameter uses that one common box bound. -/
theorem matrix_le_onBox {parameter : Canonical} (inside : box.Contains parameter) :
    Norm.matrix (matrix parameter) ≤ matrixCeilingOnBox zero one := by
  let retained := clearance zero one inside
  have atBase := matrix_le retained 0 (Norm.Basic.normSq_zero.trans_le retained.incrementBound_positive.le)
  rw [Basic.add_zero] at atBase
  exact atBase.trans (matrixCeiling_le_onBox zero one inside)

/-- Both retained full axis directions use one directional matrix ceiling for the same rectangle. -/
def directionalCeiling : Rational := box.diagonalSq * matrixCeilingOnBox zero one

/-- The common directional matrix ceiling is nonnegative. -/
theorem directionalCeiling_nonnegative : 0 ≤ directionalCeiling zero one :=
  mul_nonneg_direct box.diagonalSq_nonneg (matrixCeilingOnBox_nonnegative zero one)

/-- Every actual square-grid step uses a direction paid by the box's exact diagonal. -/
theorem stepData_direction_le {steps : Nat} (positive : 0 < steps) (progress : Fin (steps * steps + 1))
    (step : Fin (steps + steps)) : normSq (stepData box progress step).2 ≤ box.diagonalSq := by
  have checked := step_quadrance_le box steps progress step
  rw [point_succ, show ∀ (base movement : Canonical), base + movement - base = movement by
    intro base movement
    ring1, Scale.normSq_scale, stepData_squareWidth] at checked
  exact le_of_mul_le_mul_right_direct
    ((Field.mul_comm _ _).trans_le (checked.trans_eq (Field.mul_comm _ _)))
    (pow_pos_direct (width_positive positive) 2)

/-- A direction paid by the box diagonal uses the common coefficient ceiling at every original box point. -/
private theorem directionalCoefficient_le {parameter direction : Canonical} (inside : box.Contains parameter)
    (bounded : normSq direction ≤ box.diagonalSq) :
    Norm.matrix (alongMatrix parameter direction) ≤ directionalCeiling zero one :=
  (alongMatrix_norm parameter direction).trans_le
    (mul_le_mul_direct bounded (matrix_le_onBox zero one inside)
      (Norm.matrix_nonnegative _) box.diagonalSq_nonneg)

/-- Each original sampled directional coefficient is bounded by the fixed pre-refinement ceiling. -/
theorem stepCoefficient_le {steps : Nat} (positive : 0 < steps)
    (progress : Fin (steps * steps + 1)) (step : Fin (steps + steps)) :
    Norm.matrix (alongMatrix (point box progress step.castSucc) (stepData box progress step).2) ≤
      directionalCeiling zero one :=
  directionalCoefficient_le zero one (point_inside box positive positive progress step.castSucc)
    (stepData_direction_le positive progress step)

namespace Orientation

/-- Every signed step uses the same original box ceiling, since its direction keeps the original quadrance. -/
theorem stepCoefficient_le (orientation : Orientation) {steps : Nat} (positive : 0 < steps)
    (progress : Fin (steps * steps + 1)) (step : Fin (steps + steps)) :
    Norm.matrix (alongMatrix (orientation.point box progress step.castSucc)
      (orientation.stepData box progress step).2) ≤ directionalCeiling zero one :=
  directionalCoefficient_le zero one (orientation.point_inside box positive positive progress step.castSucc)
    ((orientation.onVector_normSq _).trans_le (stepData_direction_le positive progress step))

end Orientation

/-- The two actual box margins and the box matrix ceiling give one coefficient charge for all exchanges. -/
def exchangeCeiling : Rational :=
  4 * matrixMixedDifferenceFactor zero.margin one.margin +
    16 * matrixDifferenceFactor zero.margin one.margin * matrixCeilingOnBox zero one

/-- Every cell's local exchange factor on the original box is paid by that same coefficient charge. -/
theorem eulerExchangeFactor_le_onBox {parameter : Canonical} (inside : box.Contains parameter) :
    eulerExchangeFactor (clearance zero one inside) ≤ exchangeCeiling zero one := by
  have variationNonnegative : 0 ≤ matrixDifferenceFactor zero.margin one.margin :=
    mul_nonneg_direct (by decide +kernel) (add_le_add_direct (sq_nonneg_direct _) (sq_nonneg_direct _))
  unfold eulerExchangeFactor exchangeCeiling
  exact add_le_add_direct (Order.Basic.le_refl _)
    (mul_le_mul_of_nonneg_left_direct (matrixCeiling_le_onBox zero one inside)
      (mul_nonneg_direct (by decide +kernel) variationNonnegative))

end Purelib.Curves.Legendre.Paths.SafePath.Connection.Rectangle

end
