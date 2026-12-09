module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.NativeStep.ParameterChord.Allowance
public import Purelib.Geometry.Rational.Affine.Segment.Directions
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Gaussian.Norm.Components.Maximum
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Separate native parameter movement from the paid observation tails -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.ComponentPoint.NativeStep.PaidParameterChord

open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Data
open Gaussian.Basic (Canonical)
open Gaussian.Norm.Basic (normSq)
open Rat.Fraction (Rational)
open Rat.Fraction.Order
open Purelib.Geometry.Rational.Affine.Segment.ForwardDirection (coordinateLength)
open Purelib.RootIsolation.Power.Frame (Move)
open Purelib.RootIsolation.Power.Frame.Preparation (Budget)

/-- A squared tolerance which pays both native residuals within the allotted coordinate error. -/
public def movementTolerance (radius error : Rational) : Rational := error ^ 2 / (6 + 512 * radius ^ 2)

/-- The same radius scaling has a positive denominator. -/
private theorem denominator_pos (radius : Rational) : 0 < 6 + 512 * radius ^ 2 := by
  have nonnegative := Arithmetic.mul_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 512)
    (Arithmetic.sq_nonneg_direct radius)
  exact (show (0 : Rational) < 6 by decide).trans_le
    ((show (6 : Rational) = 6 + 0 by ring1).trans_le (Arithmetic.add_le_add_direct (Basic.le_refl _) nonnegative))

/-- A positive coordinate error gives a positive finite comparison request. -/
public theorem movementTolerance_pos (radius : Rational) {error : Rational} (positive : 0 < error) :
    0 < movementTolerance radius error := Field.div_pos_direct (Arithmetic.pow_pos_direct positive 2)
      (denominator_pos radius)

/-- The actual selected tolerance pays exactly the sum of the three scaled residual charges. -/
private theorem movementTolerance_pay (radius error : Rational) :
    (6 + 512 * radius ^ 2) * movementTolerance radius error = error ^ 2 := by
  unfold movementTolerance
  rw [Rat.Fraction.Field.mul_comm]
  exact Rat.Fraction.Field.div_mul_cancel_of_ne _ _ (denominator_pos radius).ne'

/-- A Gaussian quadrance ceiling bounds the sum of the two coordinate lengths. -/
public theorem coordinateLength_le_twice (value : Canonical) {bound : Rational}
    (nonnegative : 0 ≤ bound) (squared : normSq value ≤ bound ^ 2) : coordinateLength value ≤ 2 * bound := by
  open Gaussian.Norm.Components in
  have each := Arithmetic.nonnegative_le_of_sq_le_sq nonnegative ((maximum_sq_le_normSq value).trans squared)
  have length := Arithmetic.add_le_add_direct
    ((abs_re_le_maximum value).trans each) ((abs_im_le_maximum value).trans each)
  exact length.trans_eq (by ring1)

/-- Normalizing the reciprocal displacement by the retained inverse margin leaves one affine radius factor. -/
private theorem spatial_sq_le (radius distance : Rational) (positive : 0 < radius) :
    512 * radius ^ 2 * (2 * (radius ^ 2)⁻¹ * distance) ^ 2 ≤ (64 * radius⁻¹ * distance) ^ 2 := by
  have squarePositive := Arithmetic.pow_pos_direct positive 2
  have cancel := Rat.Fraction.Field.inv_mul_cancel (radius ^ 2) squarePositive.ne'
  let span := 32 * radius⁻¹ * distance
  have scale : 512 * radius ^ 2 * (2 * (radius ^ 2)⁻¹ * distance) ^ 2 = 2 * span ^ 2 := by
    calc
      _ = 2 * span ^ 2 * ((radius ^ 2)⁻¹ * radius ^ 2) := by
        dsimp only [span]
        rw [Rat.Fraction.Field.inv_pow_direct]
        ring1
      _ = 2 * span ^ 2 := by rw [cancel, Rat.Fraction.Field.mul_one_direct]
  have constant := Arithmetic.mul_le_mul_of_nonneg_right_direct (by decide : (2 : Rational) ≤ 2 ^ 2)
    (Arithmetic.sq_nonneg_direct span)
  have doubled : 2 * span = 64 * radius⁻¹ * distance := by dsimp only [span]; ring1
  have regroup : (2 : Rational) ^ 2 * span ^ 2 = (64 * radius⁻¹ * distance) ^ 2 :=
    (Rat.Fraction.Field.mul_pow_direct 2 span 2).symm.trans (congrArg (· ^ 2) doubled)
  exact scale.trans_le (constant.trans_eq regroup)

/-- The scalar charge distributes over the spatial displacement and the held requested remainder. -/
private theorem split_charge (factor spatial allowance : Rational) :
    factor * (spatial + allowance) + 6 * allowance = factor * spatial + (6 + factor) * allowance := by
  ring1

variable {lower upper : Rational} {degree : Nat.Positive.RootDegree} {budget : Budget lower upper degree}
  {firstParameter lastParameter : Canonical}
  {firstLower : lower ≤ normSq firstParameter} {lastLower : lower ≤ normSq lastParameter}

set_option cleanup.letToHave false in
/-- Read the coordinate movement of the original selected parameter programs at a paid observation stage.

The affine span divides by the actual outer radius. The remainder is
controlled by the independently chosen tolerance and the same native
source and continued residual searches.
-/
public theorem gap_coordinateLength_le
    (firstFibre : Budget.FibreAt budget firstParameter firstLower)
    (lastFibre : Budget.FibreAt budget lastParameter lastLower)
    (move : Move firstFibre.frame lastFibre.frame) (index : Fin degree.value)
    {firstInput lastInput : GeometricApproximation}
    {firstStart sourceStart continuedStart lastStart : Nat}
    (radius distance error : Rational) (radiusPositive : 0 < radius)
    (distanceNonnegative : 0 ≤ distance) (errorNonnegative : 0 ≤ error)
    (marginRead : (Budget.FibreAt.inverseSeparation firstFibre index).margin = (1 / 8) * (radius ^ 2)⁻¹)
    (qBound : normSq (firstParameter - lastParameter) ≤ (2 * (radius ^ 2)⁻¹ * distance) ^ 2)
    (paid : PaidParameterChord firstInput lastInput firstFibre lastFibre move index (movementTolerance radius error)
      firstStart sourceStart continuedStart lastStart) (stage : Nat) (later : paid.2.CoveredAt stage) :
    coordinateLength (firstInput.sample stage - lastInput.sample stage) ≤ 2 * (64 * radius⁻¹ * distance + error) := by
  let allowance := movementTolerance radius error
  let firstTail := quarterRadius (firstFibre.frame.owners index).2.residualScale stage
  let lastTail := quarterRadius (move.row index).continued.2.residualScale stage
  let displacement := normSq (firstParameter - lastParameter)
  let margin := (Budget.FibreAt.inverseSeparation firstFibre index).margin
  let spatial := 64 * radius⁻¹ * distance
  have firstPaid : firstTail ≤ allowance / 2 :=
    (paid.2.sourceRequest.later_accurate later.2.1).le.trans (Basic.min_le_right _ _)
  have lastPaid : lastTail ≤ allowance / 2 := (paid.2.continuedRequest.later_accurate later.2.2.1).le
  have halfSum : allowance / 2 + allowance / 2 = allowance :=
    (show allowance / 2 + allowance / 2 = (allowance / 2) * 2 by ring1).trans
      (Rat.Fraction.Field.div_mul_cancel_of_ne allowance 2 (by decide))
  have tails : firstTail + lastTail ≤ allowance :=
    (Arithmetic.add_le_add_direct firstPaid lastPaid).trans_eq halfSum
  have raw := PaidParameterChord.gap_le firstFibre lastFibre move index paid stage stage stage stage
    later.1 later.2.1 later.2.2.1 later.2.2.2
  have marginInverse : margin⁻¹ = 8 * radius ^ 2 := by
    change ((Budget.FibreAt.inverseSeparation firstFibre index).margin)⁻¹ = _
    have squarePositive := Arithmetic.pow_pos_direct radiusPositive 2
    have inverseNonzero := (Field.inv_pos_direct squarePositive).ne'
    have restored : ((radius ^ 2)⁻¹)⁻¹ = radius ^ 2 :=
      Rat.Fraction.Field.mul_right_cancel_of_ne (c := (radius ^ 2)⁻¹) inverseNonzero
        ((Rat.Fraction.Field.inv_mul_cancel _ inverseNonzero).trans
          (Rat.Fraction.Field.mul_inv_cancel _ squarePositive.ne').symm)
    rw [marginRead, Rat.Fraction.Field.inv_mul_direct, restored]
    exact congrArg (· * radius ^ 2) (by decide : ((1 / 8 : Rational))⁻¹ = 8)
  have scale : 2 * (allowance + 2 * (16 * (displacement + firstTail + lastTail) / margin + allowance)) =
      512 * radius ^ 2 * (displacement + (firstTail + lastTail)) + 6 * allowance := by
    rw [Rat.Fraction.Field.div_eq_mul_inv_direct, marginInverse]
    ring1
  have factorNonnegative := Arithmetic.mul_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 512)
    (Arithmetic.sq_nonneg_direct radius)
  have replaced := Arithmetic.add_le_add_right_direct
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct qBound tails) factorNonnegative)
    (6 * allowance)
  let qScaled := (2 * (radius ^ 2)⁻¹ * distance) ^ 2
  let factor := 512 * radius ^ 2
  have paidCharge : factor * (qScaled + allowance) + 6 * allowance = factor * qScaled + error ^ 2 :=
    (split_charge factor qScaled allowance).trans
      (congrArg (fun value : Rational => factor * qScaled + value) (movementTolerance_pay radius error))
  let gap := firstInput.sample stage - lastInput.sample stage
  have paidSquared : normSq gap ≤ factor * qScaled + error ^ 2 :=
    (raw.trans_eq scale).trans (replaced.trans_eq paidCharge)
  have spatialPaid : factor * qScaled ≤ spatial ^ 2 := spatial_sq_le radius distance radiusPositive
  have squared : normSq gap ≤ spatial ^ 2 + error ^ 2 :=
    paidSquared.trans (Arithmetic.add_le_add_right_direct spatialPaid (error ^ 2))
  have spatialNonnegative := Arithmetic.mul_nonneg_direct
    (Arithmetic.mul_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 64) (Field.inv_pos_direct radiusPositive).le)
    distanceNonnegative
  have totalNonnegative : 0 ≤ spatial + error :=
    (show (0 : Rational) = 0 + 0 by ring1).trans_le (Arithmetic.add_le_add_direct spatialNonnegative errorNonnegative)
  have cross := Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 2)
    (Arithmetic.mul_nonneg_direct spatialNonnegative errorNonnegative)
  have totalSq : spatial ^ 2 + error ^ 2 ≤ (spatial + error) ^ 2 :=
    (show spatial ^ 2 + error ^ 2 = 0 + (spatial ^ 2 + error ^ 2) by ring1).trans_le
      ((Arithmetic.add_le_add_right_direct cross (spatial ^ 2 + error ^ 2)).trans_eq (by ring1))
  exact coordinateLength_le_twice _ totalNonnegative (squared.trans totalSq)

end BoundaryGrid.ComponentPoint.NativeStep.PaidParameterChord
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
