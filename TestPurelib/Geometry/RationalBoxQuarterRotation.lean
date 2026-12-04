module

import Purelib.Geometry.Rational.Box.QuarterRotation

/-! # Exact original-box quarter rotation regressions -/

namespace TestPurelib.Geometry.RationalBoxQuarterRotation

open Purelib.Geometry.Rational
open Purelib.Geometry.Plane
open Purelib.Data.Rat.Fraction (Rational)

/-- A nondegenerate original box with distinct horizontal and vertical widths. -/
def sample : Box := ⟨-2, 3, -1, 1, by decide, by decide⟩

/-- All four rotated boxes retain the actual original endpoints in the correct order. -/
example :
    let a := Box.QuarterRotation.rotate 0 sample
    let b := Box.QuarterRotation.rotate 1 sample
    let c := Box.QuarterRotation.rotate 2 sample
    let d := Box.QuarterRotation.rotate 3 sample
    (a.xLower, a.xUpper, a.yLower, a.yUpper) = (-2, 3, -1, 1) ∧
    (b.xLower, b.xUpper, b.yLower, b.yUpper) = (-1, 1, -2, 3) ∧
    (c.xLower, c.xUpper, c.yLower, c.yUpper) = (-3, 2, -1, 1) ∧
    (d.xLower, d.xUpper, d.yLower, d.yUpper) = (-1, 1, -3, 2) := by decide

/-- The same original corner has the four displayed quarter-rotated coordinates. -/
example :
    let point : Point Rational := ⟨3, 1⟩
    ((Quadrant.rotate 0 point).x, (Quadrant.rotate 0 point).y) = (3, 1) ∧
    ((Quadrant.rotate 1 point).x, (Quadrant.rotate 1 point).y) = (-1, 3) ∧
    ((Quadrant.rotate 2 point).x, (Quadrant.rotate 2 point).y) = (-3, -1) ∧
    ((Quadrant.rotate 3 point).x, (Quadrant.rotate 3 point).y) = (1, -3) := by decide

/-- An original axis point is carried to a closed member for every quarter. -/
example (q : Quadrant) :
    (Box.QuarterRotation.rotate q sample).Contains
      ⟨(Quadrant.rotate q (⟨0, 1⟩ : Point Rational)).x,
        (Quadrant.rotate q (⟨0, 1⟩ : Point Rational)).y⟩ :=
  (Box.QuarterRotation.contains_rotate q sample ⟨0, 1⟩).mpr (by decide)

/-- The other original axis is included in every rotated closed box. -/
example (q : Quadrant) :
    (Box.QuarterRotation.rotate q sample).Contains
      ⟨(Quadrant.rotate q (⟨3, 0⟩ : Point Rational)).x,
        (Quadrant.rotate q (⟨3, 0⟩ : Point Rational)).y⟩ :=
  (Box.QuarterRotation.contains_rotate q sample ⟨3, 0⟩).mpr (by decide)

/-- An exact point box remains a point box after an odd quarter turn. -/
example :
    let pointBox : Box := ⟨1, 1, 0, 0, le_rfl, le_rfl⟩
    let image := Box.QuarterRotation.rotate 1 pointBox
    (image.xLower, image.xUpper, image.yLower, image.yUpper) = (0, 0, 1, 1) := by decide

/-- The original box is recovered after its indexed inverse rotation. -/
example (q : Quadrant) : Box.QuarterRotation.unrotate q (Box.QuarterRotation.rotate q sample) = sample :=
  Box.QuarterRotation.unrotate_rotate q sample


/-- The sample retains exact content under every quarter rotation. -/
example (q : Quadrant) :
    Box.Content.boxContent (Box.QuarterRotation.rotate q sample) = 10 :=
  (Box.QuarterRotation.content q sample).trans (by decide)

/-- A point box on an original axis intersects the sample after any quarter rotation. -/
example (q : Quadrant) :
    ¬ (Box.QuarterRotation.rotate q sample).Separated
      (Box.QuarterRotation.rotate q ⟨3, 3, 0, 0, le_rfl, le_rfl⟩) :=
  (Box.QuarterRotation.not_separated_iff q sample ⟨3, 3, 0, 0, le_rfl, le_rfl⟩).mpr (by decide)

end TestPurelib.Geometry.RationalBoxQuarterRotation
