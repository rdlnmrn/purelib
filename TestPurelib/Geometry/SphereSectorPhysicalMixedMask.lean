module

import Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid.MixedMask
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Boundary
meta import Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid.MixedMask
meta import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Boundary
meta import Purelib.Data.Rat.Fraction

/-! Ordinary-import tests for mixed original rational sector boxes. -/

namespace TestPurelib.Geometry.SphereSectorPhysicalMixedMask

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged
open Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid.MixedMask

/-- A square with points on both sides of the circle in the first quadrant. -/
private def circle : Box := ⟨1 / 2, 1, 0, 1 / 2, by decide, by decide⟩

/-- A square crossing the vertical axis within the disk. -/
private def axis : Box := ⟨-1 / 2, 1 / 2, 0, 1 / 2, by decide, by decide⟩

/-- A small box wholly in the first sector. -/
private def inside : Box := ⟨0, 1 / 2, 0, 1 / 2, by decide, by decide⟩

/-- A box wholly outside the first quadrant. -/
private def outside : Box := ⟨-1, -1 / 2, 0, 1 / 2, by decide, by decide⟩

/-- A vertical box touching the circle at one endpoint. -/
private def circleTouch : Box := ⟨1, 1, 0, 1 / 2, by decide, by decide⟩

/-- A vertical box crossing the axis despite having zero width. -/
private def collapsedAxis : Box := ⟨0, 0, -1 / 2, 1 / 2, by decide, by decide⟩

/-- A single point on the unit circle. -/
private def circlePoint : Box := ⟨1, 1, 0, 0, by decide, by decide⟩

/-- The original mixed box is used directly as a tagged mesh leaf. -/
private def circleLeaf : Mesh circle := .leaf ⟨⟨1, 0⟩, by decide⟩

/-- The selector agrees with actual rational witnesses on arbitrary inputs. -/
example (quarter box) : selected quarter box = true ↔
    (∃ point, Inside box quarter point) ∧ ∃ point, Outside box quarter point :=
  selected_iff quarter box

/-- The original selected-content operation consumes the fixed-quarter box selector. -/
example : circleLeaf.selectedContent (selected 0) =
    Purelib.Geometry.Rational.Box.Content.boxContent circle := by decide

/-- info: (true, true, false, false, true, true, false, false) -/
#guard_msgs in
#eval (selected 0 circle, selected 0 axis, selected 0 inside, selected 0 outside,
  selected 0 circleTouch, selected 0 collapsedAxis, selected 0 circlePoint, selected 0 inside)

/-- info: (true, true, true, true) -/
#guard_msgs in
#eval (selected 0 axis, selected 1 axis, selected 2 axis, selected 3 axis)

/-- info: (true, true, true, true) -/
#guard_msgs in
#eval ((search circle 0).isSome, (search axis 0).isSome,
  (search circleTouch 0).isSome, (search circlePoint 0).isNone)

/-- The selected candidates retain their exact original rational coordinates and exit kind. -/
private def circleWitnessReadback : Bool :=
  match search circle 0 with
  | none => false
  | some witness => witness.insidePoint.re == (1 / 2 : Rational) &&
      witness.insidePoint.im == (0 : Rational) && witness.outsidePoint.re == (1 : Rational) &&
      witness.outsidePoint.im == (1 / 2 : Rational) && !witness.quadrantExit

/-- Axis crossing is reported separately from the disk exit. -/
private def axisWitnessReadback : Bool :=
  match search axis 0 with
  | none => false
  | some witness => witness.insidePoint.re == (0 : Rational) &&
      witness.insidePoint.im == (0 : Rational) && witness.outsidePoint.re == (-1 / 2 : Rational) &&
      witness.outsidePoint.im == (0 : Rational) && witness.quadrantExit

/-- info: (true, true) -/
#guard_msgs in
#eval (circleWitnessReadback, axisWitnessReadback)

end TestPurelib.Geometry.SphereSectorPhysicalMixedMask
