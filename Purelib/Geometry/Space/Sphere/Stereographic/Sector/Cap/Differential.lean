module

public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap
public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Radial
public import Purelib.RationalFunctions.Curve.Affine
import Purelib.Geometry.Plane.Point.Determinant
import Purelib.Tactic.Ring

/-!
# Genuine partials and orientation of the original chord cap

The original supplied quarter-arc preparation retains its same differential
cache. Actual affine segment and affine-image rational curves give both
coordinate partial readbacks. Their ordered Jacobian is computed from
those exact original readings, including its genuine boundary degeneracy.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Differential

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve
open Purelib.RationalFunctions.Curve.Canonical

variable {boundaries : Boundaries} {index : Quadrant}

/-- The original scale-coordinate curve joins the fixed original axis to the same retained quarter-arc point. -/
@[expose] def scaleCurve (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (time : Rational) : RationalCurve :=
  let original := prepared.position 1 time
  Line.segment (Sector.base index) ⟨original.re, original.im⟩

/-- The angular-coordinate curve retains an actual affine image of the same original stored arc coefficients. -/
@[expose] def timeCurve (_prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (scale : Rational) : RationalCurve :=
  (boundaries.curve index 1).affine (Gaussian.Cast.Path.ofCoordinate scale)
    (Gaussian.Cast.Path.ofCoordinate (1 - scale) * Sector.base index)

/-- The actual scale curve reads the same original chord parameterization. -/
theorem scaleCurve_point (prepared : Turning.Prepared (boundaries.curve index 1) 0 1) (scale time : Rational) :
    (⟨((scaleCurve prepared time).point scale).re,
      ((scaleCurve prepared time).point scale).im⟩ : Point Rational) = parameterize boundaries index scale time := by
  dsimp only [scaleCurve]
  rewrite [Line.segment_point]
  change _ = Affine.affineCombination (1 - scale) (Quadrant.axis index) scale (Radial.arcPoint prepared time)
  apply Point.ext <;> dsimp only [Sector.base, Affine.affineCombination, Radial.arcPoint] <;> ring1

/-- The actual affine-image curve reads that same original chord parameterization on its original domain. -/
theorem timeCurve_point (prepared : Turning.Prepared (boundaries.curve index 1) 0 1) (scale time : Rational) :
    (⟨((timeCurve prepared scale).point time).re,
      ((timeCurve prepared scale).point time).im⟩ : Point Rational) = parameterize boundaries index scale time := by
  dsimp only [timeCurve]
  rewrite [affine_point _ _ _ _ (boundaries.defined index 1 time)]
  change _ = Affine.affineCombination (1 - scale) (Quadrant.axis index) scale (Radial.arcPoint prepared time)
  apply Point.ext <;> dsimp only [Affine.affineCombination, Radial.arcPoint, Turning.Prepared.position, Sector.base] <;>
    simp only [Gaussian.Basic.add_re, Gaussian.Basic.add_im, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im,
      Gaussian.Cast.Path.ofCoordinate] <;> ring1

/-- The scale partial reads the original displacement from the fixed original axis to the retained arc point. -/
@[expose] def scalePartial (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (time : Rational) : Point Rational :=
  Point.Vector.displacement (Quadrant.axis index) (Radial.arcPoint prepared time)

/-- The time partial reads scale times the same original stored quotient-rule arc tangent. -/
@[expose] def timePartial (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (scale time : Rational) : Point Rational := Point.Vector.scale scale (Radial.arcTangent prepared time)

/-- Any supplied original scale-curve derivative cache gives this actual scale partial. -/
theorem scalePartial_readback (prepared : Turning.Prepared (boundaries.curve index 1) 0 1) (scale time : Rational)
    (differential : RationalCurve.Differential (scaleCurve prepared time)) :
    (⟨(differential.tangent scale).re, (differential.tangent scale).im⟩ : Point Rational) =
      scalePartial prepared time := by
  have tangent := Line.segment_tangent (Sector.base index)
    ⟨(prepared.position 1 time).re, (prepared.position 1 time).im⟩ differential scale
  apply Eq.trans (congrArg (fun original : Canonical => (⟨original.re, original.im⟩ : Point Rational)) tangent)
  dsimp only [scalePartial, Point.Vector.displacement, Radial.arcPoint, Sector.base]
  rfl

/-- Any supplied original affine-image derivative cache gives the time partial from the same original arc cache. -/
theorem timePartial_readback (prepared : Turning.Prepared (boundaries.curve index 1) 0 1) (scale time : Rational)
    (differential : RationalCurve.Differential (timeCurve prepared scale)) :
    (⟨(differential.tangent time).re, (differential.tangent time).im⟩ : Point Rational) =
      timePartial prepared scale time := by
  have tangent := prepared.differential.tangent_affine (Gaussian.Cast.Path.ofCoordinate scale)
    (Gaussian.Cast.Path.ofCoordinate (1 - scale) * Sector.base index) differential time
  apply Eq.trans (congrArg (fun original : Canonical => (⟨original.re, original.im⟩ : Point Rational)) tangent)
  apply Point.ext <;> dsimp only [timePartial, Point.Vector.scale, Radial.arcTangent, Turning.Prepared.tangent] <;>
    simp only [Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Cast.Path.ofCoordinate] <;> ring1

/-- Read the actual ordered chord-cap Jacobian from its original displacement and retained original arc tangent. -/
@[expose] def jacobian (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (scale time : Rational) : Matrix Rational :=
  let first := scalePartial prepared time
  let second := timePartial prepared scale time
  ⟨first.x, second.x, first.y, second.y⟩

/-- Both supplied original coordinate-curve derivative caches read the same actual ordered cap Jacobian. -/
theorem jacobian_readback (prepared : Turning.Prepared (boundaries.curve index 1) 0 1) (scale time : Rational)
    (first : RationalCurve.Differential (scaleCurve prepared time))
    (second : RationalCurve.Differential (timeCurve prepared scale)) :
    jacobian prepared scale time =
      ⟨(first.tangent scale).re, (second.tangent time).re, (first.tangent scale).im, (second.tangent time).im⟩ := by
  have firstReading := scalePartial_readback prepared scale time first
  have secondReading := timePartial_readback prepared scale time second
  dsimp only [jacobian]
  rewrite [← firstReading, ← secondReading]
  rfl

/-- The actual ordered cap Jacobian retains its original chord displacement and same cached original arc tangent. -/
theorem jacobian_determinant (prepared : Turning.Prepared (boundaries.curve index 1) 0 1) (scale time : Rational) :
    (jacobian prepared scale time).determinant =
      scale * Determinant.positionDeterminant (scalePartial prepared time) (Radial.arcTangent prepared time) := by
  dsimp only [jacobian, Matrix.determinant, timePartial, Point.Vector.scale, Determinant.positionDeterminant]
  ring1

/-- The supplied original arc tangent gives the exact axis determinant after its denominator is cleared. -/
theorem axis_determinant (prepared : Turning.Prepared (boundaries.curve index 1) 0 1) (time : Rational) :
    Determinant.positionDeterminant (Quadrant.axis index) (Radial.arcTangent prepared time) *
        ((time ^ 2 + 1) * (time ^ 2 + 1)) = 2 * (1 - time ^ 2) := by
  have fromEquation (curve : RationalCurve) (same : curve = Circle.circle (Sector.base index))
      (original : RationalCurve.Differential curve) :
      original.tangent time * ⟨(time ^ 2 + 1) * (time ^ 2 + 1), 0⟩ =
        Sector.base index * ⟨-(4 * time), 2 * (1 - time ^ 2)⟩ := by
    cases same
    exact Circle.tangent_denominator_square _ original time
  have actual := fromEquation _ (boundaries.arc_curve index) prepared.differential
  let tangent := prepared.differential.tangent time
  let denominator := (time ^ 2 + 1) * (time ^ 2 + 1)
  have first := congrArg Gaussian.Basic.re actual
  have second := congrArg Gaussian.Basic.im actual
  change tangent.re * denominator - tangent.im * 0 =
    (Quadrant.axis index).x * (-(4 * time)) - (Quadrant.axis index).y * (2 * (1 - time ^ 2)) at first
  change tangent.re * 0 + tangent.im * denominator =
    (Quadrant.axis index).x * (2 * (1 - time ^ 2)) + (Quadrant.axis index).y * (-(4 * time)) at second
  change ((Quadrant.axis index).x * tangent.im - tangent.re * (Quadrant.axis index).y) * denominator = _
  calc
    _ = (Quadrant.axis index).x * (tangent.re * 0 + tangent.im * denominator) -
        (Quadrant.axis index).y * (tangent.re * denominator - tangent.im * 0) := by ring1
    _ = ((Quadrant.axis index).x * (Quadrant.axis index).x +
        (Quadrant.axis index).y * (Quadrant.axis index).y) * (2 * (1 - time ^ 2)) := by
      rewrite [first, second]
      ring1
    _ = _ := by rewrite [Quadrant.axis_radius, Fraction.Field.one_mul]; rfl

/-- The genuine cap Jacobian clears to the original positive chord factor, with its actual boundary zeros. -/
theorem jacobian_product (prepared : Turning.Prepared (boundaries.curve index 1) 0 1) (scale time : Rational) :
    (jacobian prepared scale time).determinant * ((time ^ 2 + 1) * (time ^ 2 + 1)) = scale * (4 * time ^ 2) := by
  have axis := axis_determinant prepared time
  have arc := (Radial.arc_determinant prepared time).trans (Radial.arc_eta prepared time)
  have denominator := Circle.denominator_real_nonzero time
  have order : 1 + time ^ 2 = time ^ 2 + 1 := by ring1
  rewrite [order] at arc
  have arcProduct : Determinant.positionDeterminant (Radial.arcPoint prepared time) (Radial.arcTangent prepared time) *
      ((time ^ 2 + 1) * (time ^ 2 + 1)) = 2 * (time ^ 2 + 1) := by
    rewrite [arc]
    calc
      _ = ((2 / (time ^ 2 + 1)) * (time ^ 2 + 1)) * (time ^ 2 + 1) := by ring1
      _ = _ := by rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ denominator]; rfl
  rewrite [jacobian_determinant]
  have difference : Determinant.positionDeterminant (scalePartial prepared time) (Radial.arcTangent prepared time) =
      Determinant.positionDeterminant (Radial.arcPoint prepared time) (Radial.arcTangent prepared time) -
        Determinant.positionDeterminant (Quadrant.axis index) (Radial.arcTangent prepared time) := by
    dsimp only [scalePartial, Point.Vector.displacement, Determinant.positionDeterminant]
    ring1
  rewrite [difference]
  calc
    _ = scale * (Determinant.positionDeterminant (Radial.arcPoint prepared time) (Radial.arcTangent prepared time) *
          ((time ^ 2 + 1) * (time ^ 2 + 1)) -
        Determinant.positionDeterminant (Quadrant.axis index) (Radial.arcTangent prepared time) *
          ((time ^ 2 + 1) * (time ^ 2 + 1))) := by ring1
    _ = _ := by rewrite [arcProduct, axis]; ring1

/-- The genuine ordered cap Jacobian reads its actual rational chord kernel. -/
theorem jacobian_kernel (prepared : Turning.Prepared (boundaries.curve index 1) 0 1) (scale time : Rational) :
    (jacobian prepared scale time).determinant =
      (scale * (4 * time ^ 2)) / ((time ^ 2 + 1) * (time ^ 2 + 1)) := by
  have denominator := Circle.denominator_real_nonzero time
  have square := Fraction.Field.mul_ne_zero_direct denominator denominator
  apply Fraction.Field.mul_right_cancel_of_ne square
  rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ square]
  exact jacobian_product prepared scale time

/-- The actual cap Jacobian vanishes at the fixed original axis, where its two-dimensional map degenerates. -/
theorem jacobian_initial (prepared : Turning.Prepared (boundaries.curve index 1) 0 1) (scale : Rational) :
    (jacobian prepared scale 0).determinant = 0 := by
  rewrite [jacobian_kernel]
  have zero : (0 : Rational) ^ 2 = 0 := by decide
  rewrite [zero, Fraction.Field.mul_zero_direct, Fraction.Field.mul_zero_direct, Fraction.Field.zero_div_direct]
  rfl

/-- The actual cap Jacobian vanishes at zero chord scale. -/
theorem jacobian_zero (prepared : Turning.Prepared (boundaries.curve index 1) 0 1) (time : Rational) :
    (jacobian prepared 0 time).determinant = 0 := by
  rewrite [jacobian_kernel, Fraction.Field.zero_mul_direct, Fraction.Field.zero_div_direct]
  rfl

/-- The actual cap Jacobian is positive in its nondegenerate original scale and angular directions. -/
theorem jacobian_positive (prepared : Turning.Prepared (boundaries.curve index 1) 0 1) (scale time : Rational)
    (scalePositive : 0 < scale) (timePositive : 0 < time) : 0 < (jacobian prepared scale time).determinant := by
  have square := Arithmetic.mul_pos_direct timePositive timePositive
  have timeSquare : 0 < time ^ 2 := by rewrite [pow_two]; exact square
  have numerator := Arithmetic.mul_pos_direct scalePositive
    (Arithmetic.mul_pos_direct (by decide : (0 : Rational) < 4) timeSquare)
  have product := jacobian_product prepared scale time
  have denominator := Arithmetic.add_pos_of_nonneg_of_pos_direct
    (Arithmetic.sq_nonneg_direct time) (by decide : (0 : Rational) < 1)
  apply Arithmetic.pos_of_mul_pos_right_direct
    (left := (time ^ 2 + 1) * (time ^ 2 + 1)) _
    (Arithmetic.mul_pos_direct denominator denominator).le
  rewrite [Fraction.Field.mul_comm _ (jacobian prepared scale time).determinant, product]
  exact numerator

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Differential
