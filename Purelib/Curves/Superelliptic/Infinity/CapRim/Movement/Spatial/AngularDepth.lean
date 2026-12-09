module

import Purelib.Curves.Superelliptic.Infinity.CapRim.Movement.Spatial.Depth
public import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field

/-! # Relative angular depth and common endpoint observation of the original rim -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourcePayments

open Purelib.Data.Rat.Geometric.QuarterRadius
  (quarterRadius quarterRadius_antitone quarterRadius_eq_mul_pow quarterRadius_pos)
open Purelib.Approximation.Rational.Geometric.Search
  (firstQuarterBelow firstQuarterBelow_accurate firstQuarterBelow_ge)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order

/-- Choose the native extra depth to pay the strict relative angle and the original absolute chord budget.

The angular coefficient is a common positive floor for the original
signed sources. Its fixed coefficient cap is multiplied by the squared
dyadic width. The original chord-depth selector preserves this payment
when it advances the caller's spatial floor.
-/
public def prepareRimAngularDepth
    (angular coefficient maximum : Rational)
    (angularPositive : 0 < angular) (coefficientNonnegative : 0 ≤ coefficient)
    (maximumPositive : 0 < maximum) (minimum : Nat) :
    {depth : Nat // minimum ≤ depth ∧
      coefficient * quarterRadius 1 depth < (angular / 4) ^ 2 ∧
      quarterRadius ((1024 : Rational) ^ 2) depth < (maximum / 2) ^ 2 ∧
      quarterRadius 1 depth < maximum / 2} := by
  let target := (angular / 4) ^ 2
  let angularDepth := firstQuarterBelow coefficient minimum target
  let chord := prepareRimChordDepth maximum maximumPositive angularDepth
  have targetPositive : 0 < target :=
    Arithmetic.pow_pos_direct (Field.div_pos_direct angularPositive (by decide)) 2
  have paid := firstQuarterBelow_accurate coefficient coefficientNonnegative minimum target targetPositive
  have later := quarterRadius_antitone coefficientNonnegative chord.property.1
  have factored : coefficient * quarterRadius 1 chord.val = quarterRadius coefficient chord.val := by
    rw [quarterRadius_eq_mul_pow 1, Purelib.Data.Rat.Fraction.Field.one_mul, quarterRadius_eq_mul_pow]
  exact ⟨chord.val, (firstQuarterBelow_ge _ _ _).trans chord.property.1,
    factored.trans_lt (later.trans_lt paid), chord.property.2⟩

/-- Choose a common observation stage paying the original endpoint errors at fourth order.

The scale bounds the original geometric endpoint error scales on the
whole finite rim. Every later stage preserves the target, so the
installed native movement and join may keep their own stage floors.
-/
public def prepareRimAngularObservation (scale : Rational) (nonnegative : 0 ≤ scale) (depth minimum : Nat) :
    {stage : Nat // minimum ≤ stage ∧
      ∀ later : Nat, stage ≤ later → quarterRadius scale later < (quarterRadius 1 depth) ^ 2} := by
  let target := (quarterRadius 1 depth) ^ 2
  let stage := firstQuarterBelow scale minimum target
  have positive : 0 < target := Arithmetic.pow_pos_direct (quarterRadius_pos (by decide) depth) 2
  have paid := firstQuarterBelow_accurate scale nonnegative minimum target positive
  exact ⟨stage, firstQuarterBelow_ge _ _ _, fun later order =>
    (quarterRadius_antitone nonnegative order).trans_lt paid⟩

end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
