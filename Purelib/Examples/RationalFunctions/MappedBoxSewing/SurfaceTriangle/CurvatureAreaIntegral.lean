module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.CurvatureArea

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.CurvatureSource

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.SurfaceReference
import Purelib.Geometry.Plane.Point.Affine

import Purelib.Geometry.Surfaces.Triangulation.Face.Planar
import Purelib.Topology.Surface.Triangulation.Quadrilateral
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Base
import Purelib.Geometry.Plane.Metric.Connection.Scaled
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Metric.Field
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.Geometry.Rational.Box.Polynomial.Integral
import Purelib.Geometry.Surfaces.Triangulation.Face
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Data.Gaussian.Basic
import Purelib.Polynomial.Multivariate.Rational.Partial

/-!
# Local positive frame density on the original radial chart
The original chart and pullback caches remain private in their parent, whose
bodies are needed for the actual finite determinant identity. The same signed
Jacobian is positive on the retained unit box and negative on another admitted
component of this same source metric. A local factor constructs the original
parameter map and frame there without asserting a positive global extension.
The retained scalar, map and frame caches are built once outside readers.
-/
open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct)

namespace Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

namespace Jacobian.Boundary.SurfaceReference.Triangle.CurvatureArea

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Metric
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Family)
open Purelib.Geometry.Surfaces.Triangulation (FaceData)
open Purelib.Data.Vector.Basic (vectorOfFn_apply)
open Purelib.Geometry.Plane.Point

/-- Each original native triangle vertex remains in the same local signed-density domain. -/
private theorem vertex_domain (corner : Fin 3) : domain (input.points corner) := by
  have native := congrArg (fun data => data.points corner) (reference.inputs_eq 1)
  rewrite [native, FaceData.ofPlanar_points]
  dsimp only [SurfaceReference.positions]
  rewrite [vectorOfFn_apply]
  dsimp only [Jacobian.starts]
  rewrite [vectorOfFn_apply]
  exact source_inside _ 0 (by decide) (by decide)

/-- Genuine barycentric membership keeps the whole original source triangle in its local metric domain.

The original three vertex-domain receipts and the retained nonnegative
weights bound each actual coordinate. No extension of the signed density
outside its original domain and no inverse of the radial Jacobian is used.
-/
private theorem triangle_domain (point : Point Rational)
    (member : Purelib.Geometry.Triangles.LiesOnTriangle point
      (input.points 0) (input.points 1) (input.points 2)) : domain point := by
  obtain ⟨a, b, c, firstLower, secondLower, thirdLower, normalized, original⟩ := member
  have weighted (x y z : Rational)
      (first : 0 ≤ x ∧ x ≤ 1) (second : 0 ≤ y ∧ y ≤ 1) (third : 0 ≤ z ∧ z ≤ 1) :
      0 ≤ a * x + b * y + c * z ∧ a * x + b * y + c * z ≤ 1 := by
    constructor
    · have bound := Arithmetic.add_le_add_direct
        (Arithmetic.add_le_add_direct (Arithmetic.mul_nonneg_direct firstLower first.1)
          (Arithmetic.mul_nonneg_direct secondLower second.1))
        (Arithmetic.mul_nonneg_direct thirdLower third.1)
      exact (show (0 : Rational) = 0 + 0 + 0 by ring1).trans_le bound
    · have bound := Arithmetic.add_le_add_direct
        (Arithmetic.add_le_add_direct
          (Arithmetic.mul_le_mul_of_nonneg_left_direct first.2 firstLower)
          (Arithmetic.mul_le_mul_of_nonneg_left_direct second.2 secondLower))
        (Arithmetic.mul_le_mul_of_nonneg_left_direct third.2 thirdLower)
      exact bound.trans_eq ((show a * 1 + b * 1 + c * 1 = a + b + c by ring1).trans normalized)
  have first := vertex_domain 0
  have second := vertex_domain 1
  have third := vertex_domain 2
  have realPart := weighted _ _ _ ⟨first.1, first.2.1⟩ ⟨second.1, second.2.1⟩ ⟨third.1, third.2.1⟩
  have imaginaryPart := weighted _ _ _ ⟨first.2.2.1, first.2.2.2⟩
    ⟨second.2.2.1, second.2.2.2⟩ ⟨third.2.2.1, third.2.2.2⟩
  rewrite [← original]
  exact ⟨realPart.1, realPart.2, imaginaryPart.1, imaginaryPart.2⟩

/-- The same saved radial region is in the original native metric domain at every unit-square sample. -/
private theorem source_domain (point : Point Rational) (inside : Box.unit.Contains ⟨point.x, point.y⟩) :
    domain (region.eval point) := triangle_domain _ (region_contains point inside)

/-- The actual native area samples admit the original source metric and its locally positive signed density. -/
private theorem source_density (point : Point Rational) (inside : Box.unit.Contains ⟨point.x, point.y⟩) :
    sourceMetric.Admitted (region.eval point) ∧
      sourceDensity.Defined (Point.environment (region.eval point)) ∧
        0 < sourceDensity.eval (Point.environment (region.eval point)) := by
  have inside := source_domain point inside
  have admitted := CurvatureSource.source_admitted
    (⟨(region.eval point).x, (region.eval point).y⟩ : Canonical) inside
  exact ⟨admitted, localFactor.density_defined _ admitted inside,
    localFactor.density_positive _ admitted inside⟩

/-- The retained native source metric has zero signed curvature at the same genuine triangle samples. -/
private theorem source_coefficient_zero (point : Point Rational)
    (inside : Box.unit.Contains ⟨point.x, point.y⟩) :
    sourceScaled.curvatureCoefficient.eval (Point.environment (region.eval point)) = 0 :=
  CurvatureSource.coefficient_zero (⟨(region.eval point).x, (region.eval point).y⟩ : Canonical)
    (source_domain point inside)

/-- The original area programme integrates native signed curvature on its same retained triangle region.

Local source-metric meaning is derived at the actual region samples. The
original family, programme, model samples and residual payments are retained,
with the true radial determinant and its collapsed edge left unchanged.
The separately retained mapped target area is not relabelled as a source.
-/
private theorem source_integrates : Family.Integrates family
    (fun point => -sourceScaled.curvatureCoefficient.eval
      (Point.environment (region.eval ⟨point.re, point.im⟩)) *
        regionExpressions.determinant.eval (Point.environment (⟨point.re, point.im⟩ : Point Rational)))
    0 program := by
  refine ⟨integrates_zero.nonnegative, integrates_zero.scale_le, integrates_zero.sample, ?_⟩
  intro depth point inside
  have zero := source_coefficient_zero (⟨point.re, point.im⟩ : Point Rational) inside
  have integral : -sourceScaled.curvatureCoefficient.eval
      (Point.environment (region.eval ⟨point.re, point.im⟩)) *
        regionExpressions.determinant.eval (Point.environment (⟨point.re, point.im⟩ : Point Rational)) = 0 := by
    rewrite [zero]
    ring1
  change (-sourceScaled.curvatureCoefficient.eval
    (Point.environment (region.eval ⟨point.re, point.im⟩)) *
      regionExpressions.determinant.eval (Point.environment (⟨point.re, point.im⟩ : Point Rational)) - _) ^ 2 ≤ _
  rewrite [integral]
  exact integrates_zero.residual depth point inside

end Jacobian.Boundary.SurfaceReference.Triangle.CurvatureArea

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
