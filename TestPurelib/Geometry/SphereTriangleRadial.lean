module

import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle.Radial
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Gaussian.Cast

/-!
# Actual rational triangle contraction and original primitive adoption

The original triangle is covered by rational square coordinates, including
the center and the point with two half coordinates. The same original
homotopy certificate is supplied to the actual density readback. The cap
and triangle chord owners agree without a unit-circle radial inverse.
-/

namespace TestPurelib.Geometry.SphereTriangleRadial

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data
open Purelib.Data.Gaussian.RationalEmbedding
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Space.Sphere.Stereographic.Sector

/-- The original rational midpoint of the two unit-axis triangle vertices. -/
private def middle : Point Rational := ⟨1 / 2, 1 / 2⟩

/-- The original affine triangle constructor verifies actual midpoint membership. -/
private theorem middle_contains : Triangle.Contains 0 middle := by
  have original := Triangle.parameterize_contains 0 (1 / 2) (1 / 2)
    (by decide) (by decide) (by decide)
  rewrite [Triangle.parameterize_readback, Quadrant.rotate_zero] at original
  exact original

/-- The actual inverse uses rational scale one and rational chord time one half. -/
example : Triangle.Radial.coordinates 0 middle = (⟨1, 1 / 2⟩ : Point Rational) := by
  change (⟨1 / 2 + 1 / 2, if (1 / 2 : Rational) + 1 / 2 = 0 then 0 else
    (1 / 2) / (1 / 2 + 1 / 2)⟩ : Point Rational) = ⟨1, 1 / 2⟩
  decide

/-- The same original midpoint is recovered by its actual constructed square preimage. -/
example : Triangle.Radial.parameterize 0 (Triangle.Radial.coordinates 0 middle).x
    (Triangle.Radial.coordinates 0 middle).y = middle :=
  (Triangle.Radial.covers 0 middle middle_contains).2.2.2.2

/-- Every original triangle point has a same-owner preimage with both original unit-interval bounds. -/
example (index : Quadrant) (point : Point Rational) (inside : Triangle.Contains index point) :
    0 ≤ (Triangle.Radial.coordinates index point).x ∧ (Triangle.Radial.coordinates index point).x ≤ 1 ∧
      0 ≤ (Triangle.Radial.coordinates index point).y ∧ (Triangle.Radial.coordinates index point).y ≤ 1 ∧
        Triangle.Radial.parameterize index (Triangle.Radial.coordinates index point).x
          (Triangle.Radial.coordinates index point).y = point := Triangle.Radial.covers index point inside

/-- The center requires no division witness or zero-excluding path preparation. -/
example (index : Quadrant) : Triangle.Radial.parameterize index 0 0 = (⟨0, 0⟩ : Point Rational) :=
  Triangle.Radial.parameterize_zero index 0

/-- Both nonzero original parameters are read back from the same actual contracted triangle point. -/
example (index : Quadrant) (scale time : Rational) (nonzero : scale ≠ 0) :
    Triangle.Radial.coordinates index (Triangle.Radial.parameterize index scale time) = ⟨scale, time⟩ :=
  Triangle.Radial.coordinates_parameterize index scale time nonzero

/-- The exact same original chord is retained by the triangle and the actual cap boundary. -/
example (boundaries : Boundaries) (index : Quadrant) (time : Rational) :
    Triangle.Radial.parameterize index 1 time = Cap.parameterize boundaries index time 1 :=
  Triangle.Radial.chord_agreement boundaries index time

/-- Cache the existing actual rational homotopy primitive and derivative once for the original chord point. -/
private def certificate (index : Quadrant) (time : Rational) :=
  Primitive.Homotopy.certificate (Triangle.Radial.chord index time)

/-- The same supplied original derivative cache admits actual contracted sphere density at every scale. -/
example (index : Quadrant) (scale time : Rational) :
    (certificate index time).computation.differentiated.eval (Gaussian.Cast.Path.ofCoordinate scale) =
      PolynomialEmbedding.coordinate
        (scale * density.eval (Point.environment (Triangle.Radial.parameterize index scale time))) :=
  Triangle.Radial.certificate_derivative index scale time (certificate index time)

end TestPurelib.Geometry.SphereTriangleRadial
