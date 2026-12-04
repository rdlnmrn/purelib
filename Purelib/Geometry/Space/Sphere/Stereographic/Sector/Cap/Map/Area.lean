module

public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Map.Differential
public import Purelib.Geometry.Polygons.SignedArea.Basic
import Purelib.Geometry.Plane.Point.Affine
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

/-!
# Chord polygon of a cap-map parameter rectangle

These four actual mapped corners define a finite oriented chord polygon. Its
shoelace area does not identify the enclosed polygon with the curved cap image.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Map

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Polygons.SignedArea
open Purelib.RationalFunctions.Curve.RationalCurve

variable {boundaries : Boundaries} {index : Quadrant}

/-- The ordered actual images of the four corners of the supplied rectangle. -/
@[expose] def rectangleVertices (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (a b c d : Rational) : List (Point Rational) :=
  [(ofPrepared prepared).eval ⟨a, c⟩, (ofPrepared prepared).eval ⟨b, c⟩,
    (ofPrepared prepared).eval ⟨b, d⟩, (ofPrepared prepared).eval ⟨a, d⟩]

/-- The original map is defined at all four original rectangle corners. -/
theorem rectangle_defined (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (a b c d : Rational) :
    (ofPrepared prepared).Defined ⟨a, c⟩ ∧ (ofPrepared prepared).Defined ⟨b, c⟩ ∧
      (ofPrepared prepared).Defined ⟨b, d⟩ ∧ (ofPrepared prepared).Defined ⟨a, d⟩ :=
  ⟨defined prepared _, defined prepared _, defined prepared _, defined prepared _⟩

/-- The doubled shoelace area is the scale-square difference times the original arc chord determinant.

The formula retains the supplied preparation and both original time endpoints.
It also holds for collapsed edges and intervals of zero or reversed width.
-/
theorem rectangle_double_signed_area (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (a b c d : Rational) :
    Basic.polygonDoubleSignedArea (rectangleVertices prepared a b c d) =
      (b * b - a * a) * Determinant.positionDeterminant
        (Point.Vector.displacement (Quadrant.axis index) (Radial.arcPoint prepared c))
        (Point.Vector.displacement (Quadrant.axis index) (Radial.arcPoint prepared d)) := by
  dsimp only [rectangleVertices]
  rewrite [eval, eval, eval, eval]
  dsimp only [parameterize, Affine.affineCombination, Radial.arcPoint_eq,
    Point.Vector.displacement, Basic.polygonDoubleSignedArea,
    Basic.polygonDoubleSignedAreaAux, Determinant.positionDeterminant]
  ring1

/-- The actual chord polygon's oriented area is half its exact shoelace sum. -/
theorem rectangle_signed_area (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (a b c d : Rational) :
    Basic.polygonSignedArea (rectangleVertices prepared a b c d) =
      ((b * b - a * a) * Determinant.positionDeterminant
        (Point.Vector.displacement (Quadrant.axis index) (Radial.arcPoint prepared c))
        (Point.Vector.displacement (Quadrant.axis index) (Radial.arcPoint prepared d))) / 2 := by
  change Basic.polygonDoubleSignedArea (rectangleVertices prepared a b c d) / 2 = _
  rewrite [rectangle_double_signed_area]
  rfl

/-- The first quarter-circle coordinate, displaced from its original axis, has a cleared numerator. -/
private theorem circle_first_displacement (time : Rational) :
    (1 - time ^ 2) / (time ^ 2 + 1) - 1 = (-2 * time ^ 2) / (time ^ 2 + 1) := by
  have nonzero := Purelib.RationalFunctions.Curve.Canonical.Circle.denominator_real_nonzero time
  have cancel := Fraction.Field.mul_inv_cancel (time ^ 2 + 1) nonzero
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  calc
    _ = (1 - time ^ 2) * (time ^ 2 + 1)⁻¹ - (time ^ 2 + 1) * (time ^ 2 + 1)⁻¹ := by
      rewrite [cancel]
      rfl
    _ = _ := by ring1

/-- The two original arc displacements have their exact rational secant determinant. -/
theorem arc_displacement_determinant (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (c d : Rational) :
    Determinant.positionDeterminant
        (Point.Vector.displacement (Quadrant.axis index) (Radial.arcPoint prepared c))
        (Point.Vector.displacement (Quadrant.axis index) (Radial.arcPoint prepared d)) =
      (4 * c * d * (d - c)) / ((c ^ 2 + 1) * (d ^ 2 + 1)) := by
  rewrite [Radial.arcPoint_eq, Radial.arcPoint_eq, boundaries.arc_coordinates, boundaries.arc_coordinates]
  have indices : ∀ i : Quadrant, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  rcases indices index with rfl | rfl | rfl | rfl <;>
    simp only [-eq_self, -iff_self, Quadrant.axis, Quadrant.rotate_zero, Quadrant.rotate_one,
      Quadrant.rotate_two, Quadrant.rotate_three, Point.Vector.displacement,
      Determinant.positionDeterminant] <;>
    simp only [Fraction.Field.div_eq_mul_inv_direct,
      Fraction.Field.inv_mul_direct] <;>
    have hc := circle_first_displacement c <;>
    have hd := circle_first_displacement d <;>
    simp only [Fraction.Field.div_eq_mul_inv_direct] at hc hd <;>
    calc
      _ = ((1 - c ^ 2) * (c ^ 2 + 1)⁻¹ - 1) * (2 * d * (d ^ 2 + 1)⁻¹) -
          ((1 - d ^ 2) * (d ^ 2 + 1)⁻¹ - 1) * (2 * c * (c ^ 2 + 1)⁻¹) := by ring1
      _ = _ := by rewrite [hc, hd]; ring1

/-- The actual corner polygon area reads the original endpoint secant kernel. -/
theorem rectangle_area_kernel (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (a b c d : Rational) :
    Basic.polygonSignedArea (rectangleVertices prepared a b c d) =
      ((b - a) * (d - c)) *
        ((2 * (a + b) * c * d) / ((c ^ 2 + 1) * (d ^ 2 + 1))) := by
  rewrite [rectangle_signed_area, arc_displacement_determinant]
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  have twoInv : (2 : Rational) * 2⁻¹ = 1 := by decide
  calc
    _ = (((b - a) * (d - c)) *
        (2 * (a + b) * c * d * ((c ^ 2 + 1) * (d ^ 2 + 1))⁻¹)) * (2 * 2⁻¹) := by ring1
    _ = _ := by rewrite [twoInv]; ring1

/-- The computed endpoint coefficient comparing the chord polygon with the original lower-left Jacobian. -/
@[expose] def rectangleDiscrepancyCoefficient (a b c d : Rational) : Rational :=
  (2 * (a + b) * c * d) / ((c ^ 2 + 1) * (d ^ 2 + 1)) -
    (a * (4 * c ^ 2)) / ((c ^ 2 + 1) * (c ^ 2 + 1))

/-- The actual chord area minus the actual lower-left Jacobian weight factors through the original rectangle content.

The determinant is read from the supplied original map-expression bank. The
identity remains valid for collapsed boundaries and either zero-width interval.
-/
theorem rectangle_area_discrepancy (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (expressions : RationalMap.Expressions (ofPrepared prepared)) (a b c d : Rational) :
    Basic.polygonSignedArea (rectangleVertices prepared a b c d) -
        expressions.determinant.eval (Point.environment ⟨a, c⟩) * ((b - a) * (d - c)) =
      ((b - a) * (d - c)) * rectangleDiscrepancyCoefficient a b c d := by
  rewrite [rectangle_area_kernel, determinant_eval, Differential.jacobian_kernel]
  dsimp only [rectangleDiscrepancyCoefficient]
  ring1

/-- An explicit computed absolute discrepancy for the original four corners and lower-left determinant.

All factors are finite rational computations on the original endpoints. This
is a chord-polygon comparison and makes no assertion about the curved image.
-/
theorem rectangle_area_discrepancy_bound (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (expressions : RationalMap.Expressions (ofPrepared prepared)) (a b c d : Rational) :
    Fraction.abs
      (Basic.polygonSignedArea (rectangleVertices prepared a b c d) -
        expressions.determinant.eval (Point.environment ⟨a, c⟩) * ((b - a) * (d - c))) =
      (Fraction.abs (b - a) * Fraction.abs (d - c)) *
        Fraction.abs (rectangleDiscrepancyCoefficient a b c d) := by
  rewrite [rectangle_area_discrepancy, Bounds.Abs.abs_mul_direct,
    Bounds.Abs.abs_mul_direct]
  rfl

/-- The computed endpoint payment bounds the absolute discrepancy of the actual polygon and Jacobian weight. -/
theorem rectangle_area_discrepancy_le (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (expressions : RationalMap.Expressions (ofPrepared prepared)) (a b c d : Rational) :
    Fraction.abs
      (Basic.polygonSignedArea (rectangleVertices prepared a b c d) -
        expressions.determinant.eval (Point.environment ⟨a, c⟩) * ((b - a) * (d - c))) ≤
      (Fraction.abs (b - a) * Fraction.abs (d - c)) *
        Fraction.abs (rectangleDiscrepancyCoefficient a b c d) := by
  rewrite [rectangle_area_discrepancy_bound]
  exact Fraction.Order.Basic.le_refl _

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Map
