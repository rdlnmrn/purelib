module

import Purelib.Geometry.Rational.Plane.Turn.Direction.Orientation
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic

/-!
# Half-open rational turning-order regressions

The four axes, coincident rays, antipodal rays and both sides of the positive
real cut use the actual normalized pair comparison. A same-parameter rotation
preserves determinant signs while moving a pair across the fixed cut.
-/

namespace TestPurelib.Geometry.Rational.TurningOrder

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Algebra.Quadratic
open Purelib.Geometry.Rational.Plane.Turn (Direction)

/-- The positive imaginary-axis direction in its original parameter two. -/
private def quarter : Direction (2 : Rational) := Direction.ofPair ⟨0, 1⟩ (by
  intro zero
  exact (by decide : (1 : Rational) ≠ 0) (congrArg Pair.im zero))

/-- A direction in the first quadrant after the positive real cut. -/
private def afterCut : Direction (2 : Rational) := Direction.ofPair ⟨1, 1⟩ (by
  intro zero
  exact (by decide : (1 : Rational) ≠ 0) (congrArg Pair.re zero))

/-- A direction in the last quadrant before the positive real cut. -/
private def beforeCut : Direction (2 : Rational) := Direction.ofPair ⟨1, -1⟩ (by
  intro zero
  exact (by decide : (1 : Rational) ≠ 0) (congrArg Pair.re zero))

/-- The positive real axis is included at the start of the first half. -/
theorem positive_real_included : (Direction.one : Direction (2 : Rational)).Upper :=
  Direction.upper_one

/-- The positive imaginary axis belongs to the first half. -/
theorem positive_imaginary_included : quarter.Upper := by decide

/-- The negative real axis belongs to the second half. -/
theorem negative_real_excluded : ¬ (Direction.one : Direction (2 : Rational)).opposite.Upper :=
  Direction.not_upper_opposite_one

/-- The negative imaginary axis belongs to the second half. -/
theorem negative_imaginary_excluded : ¬ quarter.conjugate.Upper := by decide

/-- The four original axes have their complete strict order at the positive-real cut. -/
theorem axes_order : Direction.Before Direction.one quarter ∧
    Direction.Before quarter Direction.one.opposite ∧
      Direction.Before Direction.one.opposite quarter.conjugate := by
  constructor
  · decide
  · constructor <;> decide

/-- Both sides of the cut occur in their correct first and last quadrants. -/
theorem cut_sides : Direction.Before Direction.one afterCut ∧
    Direction.Before afterCut quarter ∧
      Direction.Before quarter.conjugate beforeCut := by
  constructor
  · decide
  · constructor <;> decide

/-- The last-quadrant direction does not precede the included initial ray. -/
theorem terminal_cut : ¬ Direction.Before beforeCut Direction.one :=
  Direction.not_before_one beforeCut

/-- Antipodal imaginary-axis rays have zero determinant and remain strictly ordered. -/
theorem antipodal_order : Direction.cross quarter quarter.opposite = 0 ∧
    Direction.Before quarter quarter.opposite := by
  constructor <;> decide

/-- Coincident original rays do not acquire a strict cut comparison. -/
theorem coincident_order : ¬ Direction.Before afterCut afterCut :=
  Direction.before_irrefl afterCut

/-- Positive rescaling remains coincident with the original directed ray at the cut. -/
theorem scaled_coincident :
    ¬ Direction.Before afterCut
      (Direction.ofPair (Pair.scale 3 afterCut.value)
        (Direction.scale_nonzero 3 (by decide) afterCut.value afterCut.nonzero)) := by
  rewrite [Direction.ofPair_scale 3 (by decide) afterCut.value afterCut.nonzero,
    Direction.ofPair_value afterCut]
  exact Direction.before_irrefl afterCut

/-- A rotation across the cut changes the strict cut comparison for the original rays. -/
theorem rotating_across_cut : Direction.Before Direction.one quarter.conjugate ∧
    ¬ Direction.Before (Direction.multiply (by decide) quarter Direction.one)
      (Direction.multiply (by decide) quarter quarter.conjugate) := by
  constructor
  · decide
  · rewrite [Direction.multiply_one, Direction.multiply_conjugate]
    exact Direction.not_before_one quarter

/-- The determinant of those same rotated original rays retains its negative sign. -/
theorem rotating_preserves_sign :
    Direction.cross Direction.one quarter.conjugate = -1 ∧
      Direction.cross (Direction.multiply (by decide) quarter Direction.one)
        (Direction.multiply (by decide) quarter quarter.conjugate) = -1 := by
  constructor
  · decide
  · rewrite [Direction.multiply_one, Direction.multiply_conjugate]
    decide

end TestPurelib.Geometry.Rational.TurningOrder
