module

import Purelib.Data.Rat.Fraction.Order.Field

import Purelib.Data.Rat.Fraction.Order.Arithmetic

import Purelib.Data.Rat.Fraction.Cast.Order

import Purelib.RootIsolation.Power.Unit.Radius

import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Coordinates.Rotation

import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Nat.Positive
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Field
public import Purelib.Geometry.Gaussian.UnitCircle.Quarter
import Purelib.Geometry.Gaussian.UnitCircle.Stereographic
public import Purelib.RootIsolation.Power.Unit.Circuit.Subdivision
import Purelib.RootIsolation.Power.Unit.Clearance
import Mathlib.Algebra.Ring.Defs
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.Ring

open Purelib.Geometry.Gaussian.UnitCircle

open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Geometry.Gaussian.UnitCircle.Quarter (UnitCircuitQuarter)

open Purelib.Data.Gaussian.Norm.Basic (normSq)

open Purelib.Data

open Purelib

open Purelib.Data.Rat

open Purelib.RootIsolation

section
@[expose] public section

/-!
# Finite monodromy for `Z^d - w`

This file specializes finite owner monodromy to the displayed power family.
The first layer records the exact off-zero Bézout identity.  It is uniform in
the displayed positive degree and uses only finite dense-polynomial
calculations:

`-w⁻¹ (Z^d-w) + (w⁻¹ d⁻¹ Z) (Z^d-w)' = 1`.

The later layers use that identity to carry every owner around one explicit
rational circuit of the parameter and to calculate the resulting finite
permutation.
-/

namespace Purelib.RootIsolation.Power.Unit.Circuit.Point

open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic renaming Canonical -> Gaussian

/-- The `index`th rational parameter vertex on a selected quarter. -/
def unitCircuitPoint (quarter :
  UnitCircuitQuarter) (degree : RootDegree)
    (degreeAtLeastTwo : 2 ≤ degree.value) (index : Nat) : Gaussian :=
  Quarter.unitCircuitMultiplier quarter *
    Stereographic.unitQuarterPoint (Subdivision.unitCircuitParameter
      degree degreeAtLeastTwo index)
end Purelib.RootIsolation.Power.Unit.Circuit.Point

end

public section

namespace Purelib.RootIsolation.Power.Unit.Circuit.Point

/-- The original positive unit circuit starts at the exact Gaussian identity. -/
theorem first_zero (degree : Data.Nat.Positive.RootDegree) (atLeastTwo : 2 ≤ degree.value) :
    unitCircuitPoint .first degree atLeastTwo 0 = 1 := by
  rewrite [unitCircuitPoint, Subdivision.unitCircuitParameter_zero degree atLeastTwo,
    Stereographic.unitQuarterPoint_zero]
  exact Gaussian.Basic.mul_one 1

/-- Every original quarter starts at its own exact Gaussian quarter multiplier. -/
theorem quarter_zero (quarter : Quarter.UnitCircuitQuarter)
    (degree : Data.Nat.Positive.RootDegree) (atLeastTwo : 2 ≤ degree.value) :
    unitCircuitPoint quarter degree atLeastTwo 0 = Quarter.unitCircuitMultiplier quarter := by
  rewrite [unitCircuitPoint, Subdivision.unitCircuitParameter_zero degree atLeastTwo,
    Stereographic.unitQuarterPoint_zero]
  exact Data.Gaussian.Basic.mul_one _

end Purelib.RootIsolation.Power.Unit.Circuit.Point

end

section
@[expose] public section

/-!
# Finite monodromy for `Z^d - w`

This file specializes finite owner monodromy to the displayed power family.
The first layer records the exact off-zero Bézout identity.  It is uniform in
the displayed positive degree and uses only finite dense-polynomial
calculations:

`-w⁻¹ (Z^d-w) + (w⁻¹ d⁻¹ Z) (Z^d-w)' = 1`.

The later layers use that identity to carry every owner around one explicit
rational circuit of the parameter and to calculate the resulting finite
permutation.
-/

namespace Purelib.RootIsolation.Power.Unit.Circuit.Point

open Purelib.Data.Gaussian

/-- Consecutive quarter-circuit point differences equal the fixed quarter multiplier times the original stereographic
difference. -/
private theorem unitCircuitPoint_difference
    (quarter : UnitCircuitQuarter) (degree : RootDegree)
    (degreeAtLeastTwo : 2 ≤ degree.value) (index : Nat) :
    unitCircuitPoint quarter degree degreeAtLeastTwo index -
        unitCircuitPoint quarter degree degreeAtLeastTwo (index + 1) =
      Quarter.unitCircuitMultiplier quarter *
        (Stereographic.unitQuarterPoint
            (Subdivision.unitCircuitParameter degree degreeAtLeastTwo index) -
          Stereographic.unitQuarterPoint
            (Subdivision.unitCircuitParameter degree degreeAtLeastTwo (index + 1))) := by
  apply Basic.ext <;>
    simp only [unitCircuitPoint, Basic.mul_re, Basic.mul_im,
      Basic.sub_re, Basic.sub_im] <;> ring1
end Purelib.RootIsolation.Power.Unit.Circuit.Point

end

section
@[expose] public section

/-!
# Finite monodromy for `Z^d - w`

This file specializes finite owner monodromy to the displayed power family.
The first layer records the exact off-zero Bézout identity.  It is uniform in
the displayed positive degree and uses only finite dense-polynomial
calculations:

`-w⁻¹ (Z^d-w) + (w⁻¹ d⁻¹ Z) (Z^d-w)' = 1`.

The later layers use that identity to carry every owner around one explicit
rational circuit of the parameter and to calculate the resulting finite
permutation.
-/

namespace Purelib.RootIsolation.Power.Unit.Circuit.Point

open Purelib.Data.Gaussian

/-- Every retained rational quarter-circuit point has quadrance one. -/
theorem unitCircuitPoint_unit (quarter :
  UnitCircuitQuarter)
    (degree : RootDegree) (degreeAtLeastTwo : 2 ≤ degree.value)
    (index : Nat) :
    normSq (unitCircuitPoint quarter degree degreeAtLeastTwo index) = 1 := by
  rw [unitCircuitPoint, Norm.Basic.normSq_mul,
    Quarter.unitCircuitMultiplier_unit,
    Stereographic.unitQuarterPoint_unit, Fraction.Field.one_mul]
end Purelib.RootIsolation.Power.Unit.Circuit.Point

end

section
@[expose] public section

/-!
# Finite monodromy for `Z^d - w`

This file specializes finite owner monodromy to the displayed power family.
The first layer records the exact off-zero Bézout identity.  It is uniform in
the displayed positive degree and uses only finite dense-polynomial
calculations:

`-w⁻¹ (Z^d-w) + (w⁻¹ d⁻¹ Z) (Z^d-w)' = 1`.

The later layers use that identity to carry every owner around one explicit
rational circuit of the parameter and to calculate the resulting finite
permutation.
-/

namespace Purelib.RootIsolation.Power.Unit.Circuit.Point

open Purelib.Data.Gaussian

/-- The quarter-specific rotation carries each retained point to the same diagonally rotated stereographic point. -/
theorem unitCircuitRotation_mul_point
    (quarter : UnitCircuitQuarter) (degree : RootDegree)
    (degreeAtLeastTwo : 2 ≤ degree.value) (index : Nat) :
    Quarter.unitCircuitRotation quarter *
        unitCircuitPoint quarter degree degreeAtLeastTwo index =
      ⟨1, -1⟩ *
        Stereographic.unitQuarterPoint
          (Subdivision.unitCircuitParameter degree degreeAtLeastTwo index) := by
  unfold unitCircuitPoint
  rw [← Basic.mul_assoc,
    Quarter.unitCircuitRotation_mul_multiplier]
end Purelib.RootIsolation.Power.Unit.Circuit.Point

end

section
@[expose] public section

/-!
# Finite monodromy for `Z^d - w`

This file specializes finite owner monodromy to the displayed power family.
The first layer records the exact off-zero Bézout identity.  It is uniform in
the displayed positive degree and uses only finite dense-polynomial
calculations:

`-w⁻¹ (Z^d-w) + (w⁻¹ d⁻¹ Z) (Z^d-w)' = 1`.

The later layers use that identity to carry every owner around one explicit
rational circuit of the parameter and to calculate the resulting finite
permutation.
-/

namespace Purelib.RootIsolation.Power.Unit.Circuit.Point

open Purelib.Data.Gaussian

/-- Every retained rotated quarter vertex has real coordinate at least one. -/
theorem unitCircuitRotatedPoint_real_ge_one
    (quarter : UnitCircuitQuarter) (degree : RootDegree)
    (degreeAtLeastTwo : 2 ≤ degree.value) {index : Nat}
    (indexBound : index ≤ Subdivision.unitCircuitStepCount degree degreeAtLeastTwo) :
    1 ≤ (Quarter.unitCircuitRotation quarter *
      unitCircuitPoint quarter degree degreeAtLeastTwo index).re := by
  rw [unitCircuitRotation_mul_point]
  rw [Gaussian.Coordinates.Rotation.diagonalRotation_real]
  exact Stereographic.unitQuarterPoint_re_add_im_ge_one
    (Subdivision.unitCircuitParameter_nonnegative degree degreeAtLeastTwo index)
    (Subdivision.unitCircuitParameter_le_one degree degreeAtLeastTwo indexBound)
end Purelib.RootIsolation.Power.Unit.Circuit.Point

end

section
@[expose] public section

/-!
# Finite monodromy for `Z^d - w`

This file specializes finite owner monodromy to the displayed power family.
The first layer records the exact off-zero Bézout identity.  It is uniform in
the displayed positive degree and uses only finite dense-polynomial
calculations:

`-w⁻¹ (Z^d-w) + (w⁻¹ d⁻¹ Z) (Z^d-w)' = 1`.

The later layers use that identity to carry every owner around one explicit
rational circuit of the parameter and to calculate the resulting finite
permutation.
-/

namespace Purelib.RootIsolation.Power.Unit.Circuit.Point

open Purelib.Data.Gaussian

/-- Consecutive retained quarter-circuit points satisfy the strict one-over-128 lift margin. -/
theorem unitCircuitSubdivision_liftMargin
    (quarter : UnitCircuitQuarter) (degree : RootDegree)
    (degreeAtLeastTwo : 2 ≤ degree.value) (index : Nat) :
    normSq (unitCircuitPoint quarter degree degreeAtLeastTwo index -
        unitCircuitPoint quarter degree degreeAtLeastTwo (index + 1)) <
      (1 / 128 : Fraction.Rational) := by
  rw [unitCircuitPoint_difference, Norm.Basic.normSq_mul,
    Quarter.unitCircuitMultiplier_unit, Fraction.Field.one_mul]
  exact Subdivision.unitQuarterSubdivision_liftMargin degree degreeAtLeastTwo index
end Purelib.RootIsolation.Power.Unit.Circuit.Point

end

section
@[expose] public section

/-!
# Finite monodromy for `Z^d - w`

This file specializes finite owner monodromy to the displayed power family.
The first layer records the exact off-zero Bézout identity.  It is uniform in
the displayed positive degree and uses only finite dense-polynomial
calculations:

`-w⁻¹ (Z^d-w) + (w⁻¹ d⁻¹ Z) (Z^d-w)' = 1`.

The later layers use that identity to carry every owner around one explicit
rational circuit of the parameter and to calculate the resulting finite
permutation.
-/

namespace Purelib.RootIsolation.Power.Unit.Circuit.Point

open Purelib.Data.Gaussian

/-- Consecutive retained quarter-circuit points have squared distance below the uniform robust clearance. -/
theorem unitCircuitSubdivision_small
    (quarter : UnitCircuitQuarter) (degree : RootDegree)
    (degreeAtLeastTwo : 2 ≤ degree.value) (index : Nat) :
    normSq (unitCircuitPoint quarter degree degreeAtLeastTwo index -
        unitCircuitPoint quarter degree degreeAtLeastTwo (index + 1)) <
      Clearance.uniformRobustClearance degree degreeAtLeastTwo := by
  rw [unitCircuitPoint_difference, Norm.Basic.normSq_mul,
    Quarter.unitCircuitMultiplier_unit, Fraction.Field.one_mul]
  exact Subdivision.unitQuarterSubdivision_small degree degreeAtLeastTwo index
end Purelib.RootIsolation.Power.Unit.Circuit.Point

end

public section

namespace Purelib.RootIsolation.Power.Unit.Circuit.Point

open Purelib.Data.Gaussian

/-- Consecutive original circuit points pay a quarter of the squared original move budget.

The original quarter multiplier has quadrance one. The sharper parameter
bound applies to the same retained point word, including its original
quarter and natural index; no circuit is reconstructed or refined.
-/
theorem unitCircuitSubdivision_budget_sq
    (quarter : UnitCircuitQuarter) (degree : RootDegree)
    (atLeastTwo : 2 ≤ degree.value) (index : Nat) :
    normSq (unitCircuitPoint quarter degree atLeastTwo index -
      unitCircuitPoint quarter degree atLeastTwo (index + 1)) <
        Budget.unitCircuitMoveBudget degree atLeastTwo ^ 2 / 4 := by
  rewrite [unitCircuitPoint_difference, Norm.Basic.normSq_mul,
    Quarter.unitCircuitMultiplier_unit, Fraction.Field.one_mul]
  exact Subdivision.unitQuarterSubdivision_budget_sq degree atLeastTwo index

/-- The unchanged circuit step pays its same original source owner's squared-radius product allowance.

The original minimum supplies both the robust boundary clearance and the
fixed one-over-128 lift margin. The sharper squared-budget estimate and
clearance upper bound therefore pay this same source radius directly.
-/
theorem unitCircuitSubdivision_radius_sq
    (quarter : UnitCircuitQuarter) (degree : RootDegree)
    (atLeastTwo : 2 ≤ degree.value) (index : Nat) :
    normSq (unitCircuitPoint quarter degree atLeastTwo index -
      unitCircuitPoint quarter degree atLeastTwo (index + 1)) <
        Radius.unitRobustRadius (unitCircuitPoint_unit quarter degree atLeastTwo index)
          degree atLeastTwo ^ 2 / (512 * 128 * 4) := by
  let radius := Radius.unitRobustRadius (unitCircuitPoint_unit quarter degree atLeastTwo index)
    degree atLeastTwo
  let budget := Budget.unitCircuitMoveBudget degree atLeastTwo
  have first : budget ≤ radius ^ 2 / 512 :=
    (Budget.unitCircuitMoveBudget_le_clearance degree atLeastTwo).trans
      (Clearance.uniformRobustClearance_le_radius_sq
        (unitCircuitPoint_unit quarter degree atLeastTwo index) degree atLeastTwo)
  have second : budget ≤ 1 / 128 := Budget.unitCircuitMoveBudget_le_liftMargin degree atLeastTwo
  have product := Fraction.Order.Arithmetic.mul_le_mul_direct first second
    (Budget.unitCircuitMoveBudget_pos degree atLeastTwo).le
    (Fraction.Order.Field.div_nonneg_direct
      (Fraction.Order.Arithmetic.sq_nonneg_direct radius)
      (Fraction.Cast.Order.natCast_pos_direct (n := 512) (by decide)).le)
  have quarterPaid := Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_right_direct product
    (show (0 : Fraction.Rational) ≤ (4 : Fraction.Rational)⁻¹ by decide)
  have paid : budget ^ 2 / 4 ≤ radius ^ 2 / (512 * 128 * 4) :=
    ((Fraction.Field.div_eq_mul_inv_direct (budget ^ 2) (4 : Fraction.Rational)).trans
      (congrArg (fun value : Fraction.Rational => value * (4 : Fraction.Rational)⁻¹)
        (show budget ^ 2 = budget * budget by ring1))).trans_le
      (quarterPaid.trans_eq (by
        change (radius ^ 2 * (512 : Fraction.Rational)⁻¹) *
          (1 * (128 : Fraction.Rational)⁻¹) * (4 : Fraction.Rational)⁻¹ =
            radius ^ 2 * ((512 : Fraction.Rational) * 128 * 4)⁻¹
        rewrite [Fraction.Field.inv_mul_direct, Fraction.Field.inv_mul_direct]
        ring1))
  exact (unitCircuitSubdivision_budget_sq quarter degree atLeastTwo index).trans_le paid

end Purelib.RootIsolation.Power.Unit.Circuit.Point

end

public section

namespace Purelib.RootIsolation.Power.Unit.Circuit.Point

open Purelib.Data.Gaussian

/-- A different original quarter multiplier has nonpositive real projection onto the selected quarter axis. -/
private theorem multiplier_other_nonpositive (quarter target : UnitCircuitQuarter) (different : quarter ≠ target) :
    (Basic.conj (Quarter.unitCircuitMultiplier quarter) * Quarter.unitCircuitMultiplier target).re ≤ 0 := by
  cases quarter <;> cases target
  all_goals first | exact (different rfl).elim | decide

/-- A source before a quarter's final step can equal only that quarter's own boundary multiplier.

The original index gives a parameter strictly below one. Its rotated
real coordinate is therefore positive, whereas all three other original
quarter multipliers have nonpositive projection onto that same axis.
-/
theorem source_multiplier_eq (quarter target : UnitCircuitQuarter) (degree : RootDegree)
    (two : 2 ≤ degree.value) (index : Nat) (bounded : index < Subdivision.unitCircuitStepCount degree two)
    (reading : unitCircuitPoint quarter degree two index = Quarter.unitCircuitMultiplier target) :
    target = quarter := by
  let steps := Subdivision.unitCircuitStepCount degree two
  let parameter := Subdivision.unitCircuitParameter degree two index
  have denominatorPositive : (0 : Fraction.Rational) < (steps : Fraction.Rational) :=
    Fraction.Cast.Order.natCast_pos_direct (n := steps) (Subdivision.unitCircuitStepCount_pos degree two)
  have parameterBefore : parameter < 1 :=
    Eq.mpr (congrArg (fun value : Fraction.Rational => value < 1)
      (Subdivision.unitCircuitParameter_eq degree two index))
        ((Fraction.Order.Field.div_lt_iff_pos denominatorPositive).mpr
          ((Fraction.Cast.Order.natCast_lt_direct (m := index) (n := steps) bounded).trans_eq
            (Fraction.Field.one_mul _).symm))
  have positive := Stereographic.unitQuarterPoint_re_pos
    (Subdivision.unitCircuitParameter_nonnegative degree two index) parameterBefore
  have realRead : (Basic.conj (Quarter.unitCircuitMultiplier quarter) *
      unitCircuitPoint quarter degree two index).re = (Stereographic.unitQuarterPoint parameter).re := by
    cases quarter <;>
      simp only [-eq_self, -iff_self, unitCircuitPoint, Quarter.unitCircuitMultiplier, Basic.conj,
        Basic.mul_re, Basic.mul_im] <;> ring1
  have observedPositive : 0 < (Basic.conj (Quarter.unitCircuitMultiplier quarter) *
      unitCircuitPoint quarter degree two index).re :=
    Eq.mpr (congrArg (fun value : Fraction.Rational => 0 < value) realRead) positive
  have targetPositive := observedPositive.trans_eq
    (congrArg (fun value : Basic.Canonical => (Basic.conj (Quarter.unitCircuitMultiplier quarter) * value).re) reading)
  by_cases same : quarter = target
  · exact same.symm
  · exact (targetPositive.not_ge (multiplier_other_nonpositive quarter target same)).elim

end Purelib.RootIsolation.Power.Unit.Circuit.Point

end

public section

namespace Purelib.RootIsolation.Power.Unit.Circuit.Point

open Purelib.Data.Gaussian

/-- A retained quarter point equals its own corner multiplier only at the original zero index.

Unrotating the same scalar point preserves its stereographic imaginary
coordinate. Clearing the original denominator then forces the original
rational clock, and hence its actual natural numerator index, to be zero.
-/
theorem multiplier_index_zero (quarter : UnitCircuitQuarter) (degree : RootDegree)
    (two : 2 ≤ degree.value) (index : Nat)
    (reading : unitCircuitPoint quarter degree two index = Quarter.unitCircuitMultiplier quarter) :
    index = 0 := by
  let parameter := Subdivision.unitCircuitParameter degree two index
  have imaginaryRead : (Basic.conj (Quarter.unitCircuitMultiplier quarter) *
      unitCircuitPoint quarter degree two index).im = (Stereographic.unitQuarterPoint parameter).im := by
    cases quarter <;>
      simp only [-eq_self, -iff_self, unitCircuitPoint, Quarter.unitCircuitMultiplier, Basic.conj,
        Basic.mul_re, Basic.mul_im] <;> ring1
  have originalZero : (Basic.conj (Quarter.unitCircuitMultiplier quarter) *
      Quarter.unitCircuitMultiplier quarter).im = 0 := by
    cases quarter <;> decide
  have imaginaryZero : (Stereographic.unitQuarterPoint parameter).im = 0 :=
    imaginaryRead.symm.trans
      ((congrArg (fun value : Basic.Canonical =>
        (Basic.conj (Quarter.unitCircuitMultiplier quarter) * value).im) reading).trans originalZero)
  have cleared := congrArg Basic.im (Stereographic.unitQuarterPoint_mul_denominator parameter)
  change (Stereographic.unitQuarterPoint parameter).re * 0 +
      (Stereographic.unitQuarterPoint parameter).im * (parameter ^ 2 + 1) = 2 * parameter at cleared
  have twiceZero : (2 : Fraction.Rational) * parameter = 0 :=
    cleared.symm.trans (by rewrite [imaginaryZero]; ring1)
  have parameterZero : parameter = 0 :=
    Fraction.mul_left_cancel_of_nonzero (by decide : (2 : Fraction.Rational) ≠ 0)
      (twiceZero.trans (Fraction.Field.mul_zero_direct 2).symm)
  let count := Subdivision.unitCircuitStepCount degree two
  have countPositive : (0 : Fraction.Rational) < (count : Fraction.Rational) :=
    Fraction.Cast.Order.natCast_pos_direct (n := count) (Subdivision.unitCircuitStepCount_pos degree two)
  have quotientZero : (index : Fraction.Rational) / (count : Fraction.Rational) = 0 :=
    (Subdivision.unitCircuitParameter_eq degree two index).symm.trans parameterZero
  have numeratorZero : (index : Fraction.Rational) = 0 :=
    (Fraction.Field.div_mul_cancel_of_ne (index : Fraction.Rational) (count : Fraction.Rational)
      countPositive.ne').symm.trans
        ((congrArg (fun value : Fraction.Rational => value * (count : Fraction.Rational)) quotientZero).trans
          (Fraction.Field.zero_mul_direct (count : Fraction.Rational)))
  exact Fraction.Cast.Order.natCast_injective_direct (right := 0) numeratorZero

end Purelib.RootIsolation.Power.Unit.Circuit.Point

end
