module

public import Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Waist.Coordinates
import Purelib.Geometry.Gaussian.UnitCircle.Stereographic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! One rational turn formed by joining the four stereographic quarters. -/

public section

namespace Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Twist

open Purelib
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)
open Purelib.Geometry.Gaussian.UnitCircle.Quarter (UnitCircuitQuarter)

/-- Select one original rational quarter and its affine time for one complete unit phase circuit. -/
def phaseChart (position : Fraction.Rational) : UnitCircuitQuarter × Fraction.Rational :=
  if position ≤ 1 / 4 then ⟨.first, 4 * position⟩
  else if position ≤ 1 / 2 then ⟨.second, 4 * position - 1⟩
  else if position ≤ 3 / 4 then ⟨.third, 4 * position - 2⟩
  else ⟨.fourth, 4 * position - 3⟩

/-- The scalar index of an original phase quarter, in its traversal order. -/
@[expose] def phaseQuarterIndex : UnitCircuitQuarter → Nat
  | .first => 0
  | .second => 1
  | .third => 2
  | .fourth => 3

/-- The actual phase selection reads the original interval and the corresponding affine time.

The lower endpoint belongs to the preceding quarter, except for the
initial quarter. The time equation follows the same selected branch.
-/
theorem phaseChart_read (position : Fraction.Rational) (within : position ≤ 1) :
    let chart := phaseChart position
    let index := phaseQuarterIndex chart.1
    (index = 0 ∨ (index : Fraction.Rational) / 4 < position) ∧
      position ≤ ((index + 1 : Nat) : Fraction.Rational) / 4 ∧
      chart.2 = 4 * position - (index : Fraction.Rational) := by
  unfold phaseChart
  by_cases first : position ≤ 1 / 4
  · rewrite [ite_eq_left first]
    exact ⟨Or.inl rfl, first, by change 4 * position = 4 * position - 0; ring1⟩
  · have pastFirst := Order.Arithmetic.lt_of_not_ge_direct first
    by_cases second : position ≤ 1 / 2
    · rewrite [ite_eq_right first, ite_eq_left second]
      change (1 = 0 ∨ (1 : Fraction.Rational) / 4 < position) ∧
        position ≤ (2 : Fraction.Rational) / 4 ∧ 4 * position - 1 = 4 * position - 1
      exact ⟨Or.inr pastFirst, second.trans_eq (by decide +kernel), rfl⟩
    · have pastSecond := Order.Arithmetic.lt_of_not_ge_direct second
      by_cases third : position ≤ 3 / 4
      · rewrite [ite_eq_right first, ite_eq_right second, ite_eq_left third]
        change (2 = 0 ∨ (2 : Fraction.Rational) / 4 < position) ∧
          position ≤ (3 : Fraction.Rational) / 4 ∧ 4 * position - 2 = 4 * position - 2
        exact ⟨Or.inr ((show (2 : Fraction.Rational) / 4 = 1 / 2 by decide +kernel).trans_lt pastSecond),
          third, rfl⟩
      · rewrite [ite_eq_right first, ite_eq_right second, ite_eq_right third]
        change (3 = 0 ∨ (3 : Fraction.Rational) / 4 < position) ∧
          position ≤ (4 : Fraction.Rational) / 4 ∧ 4 * position - 3 = 4 * position - 3
        exact ⟨Or.inr (Order.Arithmetic.lt_of_not_ge_direct third), within.trans_eq (by decide +kernel), rfl⟩

/-- Read the exact certified unit vertex on the selected original waist quarter and its retained affine time. -/
def phase (position : Fraction.Rational) : UnitVertex :=
  let chart := phaseChart position
  Waist.direction chart.1 chart.2

/-- The phase uses the SAME original quarter and affine time selected by its finite rational comparison. -/
theorem phase_chart (position : Fraction.Rational) :
    phase position = Waist.direction (phaseChart position).1 (phaseChart position).2 := by rfl

/-- The original chart selector retains its exact quarter times at all five cardinal positions.

At an internal seam the earlier quarter retains time one. Its original
joined endpoint is also the next quarter's time zero; the first and final
positions retain their two original outer roles.
-/
theorem phaseChart_cardinals :
    phaseChart 0 = (.first, 0) ∧ phaseChart (1 / 4) = (.first, 1) ∧
      phaseChart (1 / 2) = (.second, 1) ∧ phaseChart (3 / 4) = (.third, 1) ∧
      phaseChart 1 = (.fourth, 1) := by
  decide +kernel

/-- Scaling an actual rational interval to a quarter phase keeps its affine time in the unit interval. -/
private theorem chart_bounds {lower upper position offset : Fraction.Rational}
    (inside : lower ≤ position ∧ position ≤ upper)
    (first : 4 * lower - offset = 0) (last : 4 * upper - offset = 1) :
    0 ≤ 4 * position - offset ∧ 4 * position - offset ≤ 1 := by
  have lowerBound := Order.Arithmetic.sub_le_sub_right_direct
    (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct inside.1
      (by decide +kernel : (0 : Fraction.Rational) ≤ 4)) offset
  have upperBound := Order.Arithmetic.sub_le_sub_right_direct
    (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct inside.2
      (by decide +kernel : (0 : Fraction.Rational) ≤ 4)) offset
  rewrite [first] at lowerBound
  rewrite [last] at upperBound
  exact ⟨lowerBound, upperBound⟩

/-- Every admitted phase position selects an actual unit-interval time in its original retained rational quarter. -/
theorem phaseChart_inside (position : Fraction.Rational) (inside : 0 ≤ position ∧ position ≤ 1) :
    0 ≤ (phaseChart position).2 ∧ (phaseChart position).2 ≤ 1 := by
  by_cases first : position ≤ 1 / 4
  · unfold phaseChart
    rewrite [ite_eq_left first]
    have actual := chart_bounds (offset := 0) ⟨inside.1, first⟩
      (by ring1 : (4 : Fraction.Rational) * 0 - 0 = 0)
      (by decide +kernel : (4 : Fraction.Rational) * (1 / 4) - 0 = 1)
    exact Eq.mp (congrArg (fun time : Fraction.Rational => 0 ≤ time ∧ time ≤ 1)
      (by change 4 * position - 0 = 4 * position; ring1)) actual
  · by_cases second : position ≤ 1 / 2
    · unfold phaseChart
      rewrite [ite_eq_right first, ite_eq_left second]
      exact chart_bounds
        ⟨(Fraction.Order.Basic.le_total (1 / 4) position).resolve_right first, second⟩
        (by decide +kernel : (4 : Fraction.Rational) * (1 / 4) - 1 = 0)
        (by decide +kernel : (4 : Fraction.Rational) * (1 / 2) - 1 = 1)
    · by_cases third : position ≤ 3 / 4
      · unfold phaseChart
        rewrite [ite_eq_right first, ite_eq_right second, ite_eq_left third]
        exact chart_bounds
          ⟨(Fraction.Order.Basic.le_total (1 / 2) position).resolve_right second, third⟩
          (by decide +kernel : (4 : Fraction.Rational) * (1 / 2) - 2 = 0)
          (by decide +kernel : (4 : Fraction.Rational) * (3 / 4) - 2 = 1)
      · unfold phaseChart
        rewrite [ite_eq_right first, ite_eq_right second, ite_eq_right third]
        exact chart_bounds
          ⟨(Fraction.Order.Basic.le_total (3 / 4) position).resolve_right third, inside.2⟩
          (by decide +kernel : (4 : Fraction.Rational) * (3 / 4) - 3 = 0)
          (by decide +kernel : (4 : Fraction.Rational) * 1 - 3 = 1)

/-- The actual phase begins at the original first quarter's initial unit vertex. -/
theorem phase_zero : phase 0 = Waist.direction .first 0 := by
  rw [phase_chart, phaseChart_cardinals.1]

/-- The first retained rational phase seam is the actual first-to-second quarter join. -/
theorem phase_first_join : phase (1 / 4) = Waist.direction .second 0 := by
  rw [phase_chart, phaseChart_cardinals.2.1]
  exact Waist.directions_join.1

/-- The second retained rational phase seam is the actual second-to-third quarter join. -/
theorem phase_second_join : phase (1 / 2) = Waist.direction .third 0 := by
  rw [phase_chart, phaseChart_cardinals.2.2.1]
  exact Waist.directions_join.2.1

/-- The third retained rational phase seam is the actual third-to-fourth quarter join. -/
theorem phase_third_join : phase (3 / 4) = Waist.direction .fourth 0 := by
  rw [phase_chart, phaseChart_cardinals.2.2.2.1]
  exact Waist.directions_join.2.2.1

/-- The actual first closed phase quarter uses its original affine time. -/
theorem phase_first_chart (time : Fraction.Rational) (upper : time ≤ 1 / 4) :
    phase time = Waist.direction .first (4 * time) := by
  unfold phase phaseChart
  rewrite [ite_eq_left upper]
  rfl

/-- The actual second closed quarter retains the original first cardinal join. -/
theorem phase_second_chart (time : Fraction.Rational) (inside : 1 / 4 ≤ time ∧ time ≤ 1 / 2) :
    phase time = Waist.direction .second (4 * time - 1) := by
  by_cases first : time ≤ 1 / 4
  · have same : time = 1 / 4 := first.antisymm inside.1
    rewrite [same, phase_first_join]
    exact congrArg (Waist.direction .second) (by decide +kernel)
  · unfold phase phaseChart
    rewrite [ite_eq_right first, ite_eq_left inside.2]
    rfl

/-- The actual third closed quarter retains the original second cardinal join. -/
theorem phase_third_chart (time : Fraction.Rational) (inside : 1 / 2 ≤ time ∧ time ≤ 3 / 4) :
    phase time = Waist.direction .third (4 * time - 2) := by
  have notFirst : ¬ time ≤ 1 / 4 := fun first =>
    (by decide +kernel : ¬ (1 / 2 : Fraction.Rational) ≤ 1 / 4) (inside.1.trans first)
  by_cases second : time ≤ 1 / 2
  · have same : time = 1 / 2 := second.antisymm inside.1
    rewrite [same, phase_second_join]
    exact congrArg (Waist.direction .third) (by decide +kernel)
  · unfold phase phaseChart
    rewrite [ite_eq_right notFirst, ite_eq_right second, ite_eq_left inside.2]
    rfl

/-- The actual fourth closed chart retains the original third cardinal join for every time at least `3 / 4`. -/
theorem phase_fourth_chart (time : Fraction.Rational) (lower : 3 / 4 ≤ time) :
    phase time = Waist.direction .fourth (4 * time - 3) := by
  have notFirst : ¬ time ≤ 1 / 4 := fun first =>
    (by decide +kernel : ¬ (3 / 4 : Fraction.Rational) ≤ 1 / 4) (lower.trans first)
  have notSecond : ¬ time ≤ 1 / 2 := fun second =>
    (by decide +kernel : ¬ (3 / 4 : Fraction.Rational) ≤ 1 / 2) (lower.trans second)
  by_cases third : time ≤ 3 / 4
  · have same : time = 3 / 4 := third.antisymm lower
    rewrite [same, phase_third_join]
    exact congrArg (Waist.direction .fourth) (by decide +kernel)
  · unfold phase phaseChart
    rewrite [ite_eq_right notFirst, ite_eq_right notSecond, ite_eq_right third]
    rfl

/-- The complete original phase returns to the first quarter's identical initial unit vertex. -/
theorem phase_one : phase 1 = Waist.direction .first 0 := by
  rw [phase_chart, phaseChart_cardinals.2.2.2.2]
  exact Waist.directions_join.2.2.2

/-- The common original initial phase is exactly the Gaussian multiplicative identity. -/
private theorem first_value : (Waist.direction .first 0).value = (1 : Canonical) := by
  rewrite [Waist.direction_value, Geometry.Gaussian.UnitCircle.Stereographic.unitQuarterPoint_zero]
  exact Data.Gaussian.Basic.mul_one 1

/-- The original phase is exactly one on the inner radial endpoint. -/
theorem phase_zero_value : (phase 0).value = (1 : Canonical) :=
  (congrArg UnitVertex.value phase_zero).trans first_value

/-- The same original phase is exactly one on the outer radial endpoint after the full circuit. -/
theorem phase_one_value : (phase 1).value = (1 : Canonical) :=
  (congrArg UnitVertex.value phase_one).trans first_value

end Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Twist

end
