module

import Purelib.Geometry.Triangles.Containment.Boundary
import Purelib.Tactic.Ring

/-! Ordinary-import checks for original supporting triangle sides. -/

namespace TestPurelib.Geometry.TriangleContainmentBoundary

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Triangles.Crossing (side)
open Purelib.Geometry.Triangles.LiesOnTriangle

private def a : Point Rational := ⟨0, 0⟩
private def b : Point Rational := ⟨2, 0⟩
private def c : Point Rational := ⟨0, 2⟩
private def ab : Point Rational := ⟨1, 0⟩
private def bc : Point Rational := ⟨1, 1⟩
private def ca : Point Rational := ⟨0, 1⟩

private def abWeights : Weights ab a b c :=
  ⟨⟨1 / 2, by decide⟩, ⟨1 / 2, by decide⟩, ⟨0, by decide⟩, by decide, by decide⟩
private def bcWeights : Weights bc a b c :=
  ⟨⟨0, by decide⟩, ⟨1 / 2, by decide⟩, ⟨1 / 2, by decide⟩, by decide, by decide⟩
private def caWeights : Weights ca a b c :=
  ⟨⟨1 / 2, by decide⟩, ⟨0, by decide⟩, ⟨1 / 2, by decide⟩, by decide, by decide⟩

/-- The original first cyclic side is selected from the general theorem. -/
private theorem firstSide : StrictSide ab a b a b := by
  have found := abWeights.strict_side_of_supporting_line (lineFirst := a) (lineLast := b) 1 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  rcases found with on | on | on
  · exact on
  · exact False.elim ((by decide : side c a b ≠ 0) on.second_on)
  · exact False.elim ((by decide : side c a b ≠ 0) on.first_on)

/-- The original second cyclic side is selected from the general theorem. -/
private theorem secondSide : StrictSide bc b c b c := by
  have found := bcWeights.strict_side_of_supporting_line (lineFirst := b) (lineLast := c) 1 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  rcases found with on | on | on
  · exact False.elim ((by decide : side a b c ≠ 0) on.first_on)
  · exact on
  · exact False.elim ((by decide : side a b c ≠ 0) on.second_on)

/-- The original third cyclic side is selected from the general theorem. -/
private theorem thirdSide : StrictSide ca c a c a := by
  have found := caWeights.strict_side_of_supporting_line (lineFirst := c) (lineLast := a) 1 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  rcases found with on | on | on
  · exact False.elim ((by decide : side b c a ≠ 0) on.second_on)
  · exact False.elim ((by decide : side b c a ≠ 0) on.first_on)
  · exact on

/-- Reversal retains each of the three original side positions. -/
example : StrictSide ab b a a b ∧ StrictSide bc c b b c ∧ StrictSide ca a c c a :=
  ⟨firstSide.reverse, secondSide.reverse, thirdSide.reverse⟩

/-- The opposite line orientation is also accepted for each original side. -/
example : (StrictSide ab a b b a ∨ StrictSide ab b c b a ∨ StrictSide ab c a b a) ∧
    (StrictSide bc a b c b ∨ StrictSide bc b c c b ∨ StrictSide bc c a c b) ∧
    (StrictSide ca a b a c ∨ StrictSide ca b c a c ∨ StrictSide ca c a a c) :=
  ⟨abWeights.strict_side_of_supporting_line (-1) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide),
    bcWeights.strict_side_of_supporting_line (-1) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide),
    caWeights.strict_side_of_supporting_line (-1) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)⟩

/-- A vertex does not satisfy the required original nonvertex premise. -/
example : ¬ (a ≠ a) := fun h => h rfl

/-- The first endpoint cannot itself have a strict parameter on the noncollapsed side. -/
example : ¬ StrictSide a a b a b := by
  intro segment
  obtain ⟨t, positive, _, reading⟩ := segment.parameter
  have xReading := congrArg Point.x reading
  change (1 - t) * 0 + t * 2 = 0 at xReading
  have product : (2 : Rational) * t = 0 := by
    calc
      _ = (1 - t) * 0 + t * 2 := by ring1
      _ = 0 := xReading
  have zero := Purelib.Algebra.Field.ExplicitField.eq_zero_of_mul_eq_zero_left
    (show (2 : Rational) ≠ 0 by decide) product
  rewrite [zero] at positive
  exact positive.2 (le_refl 0)

/-- A repeated original vertex violates the required nonzero-area premise. -/
example : ¬ (side c a a ≠ 0) := by decide

/-- A collapsed supporting line violates the required line-direction premise. -/
example : ¬ (a ≠ a) := fun h => h rfl

end TestPurelib.Geometry.TriangleContainmentBoundary
