module

import Purelib.Geometry.Triangles.Containment.ExteriorStability
meta import Purelib.Geometry.Triangles.Containment.ExteriorStability

/-! Ordinary-import checks for original-triangle exterior clearances. -/

namespace TestPurelib.Geometry.TriangleExteriorStability

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Triangles
open Purelib.Geometry.Triangles.LiesOnTriangle

/-- First original vertex. -/
private def a : Point Rational := ⟨0, 0⟩
/-- Second original vertex. -/
private def b : Point Rational := ⟨1, 0⟩
/-- Third original vertex. -/
private def c : Point Rational := ⟨0, 1⟩
/-- Query beyond the first edge. -/
private def q : Point Rational := ⟨2, 0⟩

/-- The query lies on the extension of the original first edge. -/
private theorem outsideForward : ¬ LiesOnTriangle q a b c := by
  intro member
  have valid := candidate_valid q a b c (by decide) member
  have bad : ¬ (0 : Rational) ≤ -1 := by decide
  apply bad
  exact valid.1

/-- The same query remains outside when the vertex orientation is reversed. -/
private theorem outsideReverse : ¬ LiesOnTriangle q a c b := by
  intro member
  have valid := candidate_valid q a c b (by decide) member
  have bad : ¬ (0 : Rational) ≤ -1 := by decide
  apply bad
  exact valid.1

/-- Both orientation-specific computations retain the expected positive rational radius. -/
private def radiusReadbacks : List Bool :=
  [(exteriorClearance q a b c (by decide) outsideForward).val == (1 / 12 : Rational),
   (exteriorClearance q a c b (by decide) outsideReverse).val == (1 / 12 : Rational)]

/-- info: [true, true] -/
#guard_msgs in
#eval radiusReadbacks

/-- The two original orientations return positive radii for the edge-line extension. -/
example : 0 < (exteriorClearance q a b c (by decide) outsideForward).val ∧
    0 < (exteriorClearance q a c b (by decide) outsideReverse).val :=
  ⟨(exteriorClearance q a b c (by decide) outsideForward).property.1,
    (exteriorClearance q a c b (by decide) outsideReverse).property.1⟩

/-- Each returned radius excludes every nearby point from its own original triangle. -/
example (p : Point Rational)
    (hx : Purelib.Data.Rat.Fraction.abs (p.x - q.x) <
      (exteriorClearance q a b c (by decide) outsideForward).val)
    (hy : Purelib.Data.Rat.Fraction.abs (p.y - q.y) <
      (exteriorClearance q a b c (by decide) outsideForward).val) :
    ¬ LiesOnTriangle p a b c :=
  (exteriorClearance q a b c (by decide) outsideForward).property.2 p hx hy

/-- The reversed orientation has its own computed all-point exclusion. -/
example (p : Point Rational)
    (hx : Purelib.Data.Rat.Fraction.abs (p.x - q.x) <
      (exteriorClearance q a c b (by decide) outsideReverse).val)
    (hy : Purelib.Data.Rat.Fraction.abs (p.y - q.y) <
      (exteriorClearance q a c b (by decide) outsideReverse).val) :
    ¬ LiesOnTriangle p a c b :=
  (exteriorClearance q a c b (by decide) outsideReverse).property.2 p hx hy

end TestPurelib.Geometry.TriangleExteriorStability
