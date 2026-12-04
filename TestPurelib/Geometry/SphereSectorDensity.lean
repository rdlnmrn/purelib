module

import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Density

/-! # Ordinary-import clients of the original sphere density bound -/

namespace TestPurelib.Geometry.SphereSectorDensity

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Metric (Field Connection Curvature)
open Purelib.Geometry.Rational (Box)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Space.Sphere.Stereographic.Sector

/-- The original density bound applies to any actual rational chart point. -/
example (point : Point Rational) :
    0 ≤ density.eval (Point.environment point) ∧ density.eval (Point.environment point) ≤ 4 :=
  density_magnitude point

/-- The bound also includes a square corner outside the unit disk. -/
example : density.eval (Point.environment (⟨1, 1⟩ : Point Rational)) ≤ 4 :=
  density_le_four _

/-- The origin reads the maximum original density. -/
example : density.eval (Point.environment (⟨0, 0⟩ : Point Rational)) = 4 := by
  rewrite [density_eval]
  decide

/-- A unit-axis point reads the original density one. -/
example : density.eval (Point.environment (⟨1, 0⟩ : Point Rational)) = 1 := by
  rewrite [density_eval]
  decide

/-- The opposite square corner has the actual original density four ninths. -/
example : density.eval (Point.environment (⟨-1, -1⟩ : Point Rational)) = 4 / 9 := by
  rewrite [density_eval]
  decide

/-- An ordinary client can pay the variation of arbitrary original square points. -/
example (first last : Point Rational)
    (fxl : -1 ≤ first.x) (fxu : first.x ≤ 1) (fyl : -1 ≤ first.y) (fyu : first.y ≤ 1)
    (lxl : -1 ≤ last.x) (lxu : last.x ≤ 1) (lyl : -1 ≤ last.y) (lyu : last.y ≤ 1) :
    (density.eval (Point.environment first) - density.eval (Point.environment last)) ^ 2 ≤
      1351680 * ((first.x - last.x) ^ 2 + (first.y - last.y) ^ 2) :=
  density_difference_signed_square first last fxl fxu fyl fyu lxl lxu lyl lyu

/-- The actual closed unit grid square, with its original endpoint witnesses. -/
def gridSquare : Box := ⟨0, 1, 0, 1, by decide, by decide⟩

/-- Every indexed quadrant pays the two opposite closed grid corners. -/
example (index : Quadrant) :
    (density.eval (Point.environment (Quadrant.rotate index (⟨0, 0⟩ : Point Rational))) -
      density.eval (Point.environment (Quadrant.rotate index (⟨1, 1⟩ : Point Rational)))) ^ 2 ≤
      1351680 * (2 * (1 / (1 : Rational)) ^ 2) := by
  exact density_quadrant_grid index gridSquare 1 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (⟨0, 0⟩ : Canonical) (⟨1, 1⟩ : Canonical) (by decide) (by decide)

/-- The same bound handles arbitrary points in an actual original grid square. -/
example (index : Quadrant) (box : Box) (n : Nat)
    (xl : -1 ≤ box.xLower) (xu : box.xUpper ≤ 1) (yl : -1 ≤ box.yLower) (yu : box.yUpper ≤ 1)
    (wx : box.widthX = 1 / (n : Rational)) (wy : box.widthY = 1 / (n : Rational))
    (first last : Canonical) (a : box.Contains first) (b : box.Contains last) :
    (density.eval (Point.environment (Quadrant.rotate index (⟨first.re, first.im⟩ : Point Rational))) -
      density.eval (Point.environment (Quadrant.rotate index (⟨last.re, last.im⟩ : Point Rational)))) ^ 2 ≤
      1351680 * (2 * (1 / (n : Rational)) ^ 2) :=
  density_quadrant_grid index box n xl xu yl yu wx wy first last a b

/-- The actual negative curvature coefficient pays the same four-quadrant boundary case. -/
example {partials : Field.Expressions metric} {expressions : Connection.Expressions metric partials}
    {curvatureExpressions : Curvature.Expressions expressions}
    (scaled : Connection.Scaled curvatureExpressions densityFactor.factorization) (index : Quadrant) :
    let p := Quadrant.rotate index (⟨0, 0⟩ : Point Rational)
    let q := Quadrant.rotate index (⟨1, 1⟩ : Point Rational)
    (-scaled.curvatureCoefficient.eval (Point.environment p) -
      -scaled.curvatureCoefficient.eval (Point.environment q)) ^ 2 ≤
      1351680 * (2 * (1 / (1 : Rational)) ^ 2) :=
  curvature_density_quadrant_grid scaled index gridSquare 1 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (⟨0, 0⟩ : Canonical) (⟨1, 1⟩ : Canonical) (by decide) (by decide)

end TestPurelib.Geometry.SphereSectorDensity
