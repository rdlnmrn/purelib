module

import Purelib.Geometry.Plane.Metric.Positive
public import Purelib.Geometry.Plane.Metric.Pullback
public import Purelib.Geometry.Rational.Plane.Turn.Differential
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# Turning forms in the original rational Gram coordinates

The original position and tangent determine a rational alternating quotient.
Any nonzero retained metric base gives the same quotient through its actual
quadratic-pair turn. Its quadratic parameter remains the Gram determinant.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Gram

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction
open Purelib.Geometry.Rational.Plane.Turn
open Point.Determinant (positionDeterminant)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Point.Vector (transform)

/-- Divide the original coordinate determinant by the same position's retained metric quadrance.

This is total rational division. Geometric nonvanishing and cancellation
require evidence about the same original form and position separately.
-/
@[expose] def turningForm (form : Gram Rational) (position tangent : Point Rational) : Rational :=
  positionDeterminant position tangent / form.quadrance position

/-- An actual scaled Gram pullback multiplies the original turning form by its determinant divided by its scale.

The retained matrix acts on both original vectors, and its actual target
pullback equals the displayed scaled source matrix. The identity uses total
rational division; positive scale and orientation are supplied separately
when this algebraic covariance is used for oriented geometric paths.
-/
theorem turningForm_similarity (source target : Gram Rational) (map : Matrix2 Rational) (scale : Rational)
    (similarity : (target.pullback map).matrix = Matrix2.scalarScale scale source.matrix)
    (position tangent : Point Rational) :
    target.turningForm (transform map position) (transform map tangent) =
      (map.determinant / scale) * source.turningForm position tangent := by
  have quadrance : target.quadrance (transform map position) = scale * source.quadrance position := by
    calc
      _ = (target.pullback map).quadrance position := (target.pullback_quadrance map position).symm
      _ = _ := by
        dsimp only [Gram.quadrance, Gram.pairing]
        rewrite [similarity]
        dsimp only [Matrix2.scalarScale]
        ring1
  dsimp only [turningForm]
  rewrite [Point.Vector.transform_determinant, quadrance, Field.div_mul_div_direct]
  rfl

/-- Every nonzero original metric base realizes the same turning form in the original determinant parameter.

Both quadratic pairs are the actual metric turns from that same base.
Their numerator and norm share its positive quadrance, which cancels
without normalizing the position, tangent or Gram determinant.
-/
theorem turningForm_eq_eta (form : Gram Rational) (positive : form.Positive)
    (base position tangent : Point Rational) (baseNonzero : base ≠ ⟨0, 0⟩) :
    form.turningForm position tangent = Differential.eta (form.turn base position) (form.turn base tangent) := by
  dsimp only [turningForm, Differential.eta]
  rewrite [Field.mul_comm (form.turn base position).im (form.turn base tangent).re,
    form.turn_determinant, form.turn_norm]
  exact (Field.mul_div_mul_left_direct _ _ _ (form.quadrance_pos positive base baseNonzero).ne').symm

/-- Scaling the actual tangent scales the original metric turning form by that same rational factor. -/
theorem turningForm_tangent_scale (form : Gram Rational) (position tangent : Point Rational) (factor : Rational) :
    form.turningForm position (Point.Vector.scale factor tangent) = factor * form.turningForm position tangent := by
  dsimp only [turningForm, positionDeterminant, Point.Vector.scale]
  rewrite [Field.div_eq_mul_inv_direct, Field.div_eq_mul_inv_direct]
  ring1

/-- A radial tangent has zero original metric turning form, including total division at the origin. -/
theorem turningForm_radial (form : Gram Rational) (position : Point Rational) (factor : Rational) :
    form.turningForm position (Point.Vector.scale factor position) = 0 := by
  have numerator : positionDeterminant position (Point.Vector.scale factor position) = 0 := by
    dsimp only [positionDeterminant, Point.Vector.scale]
    ring1
  change positionDeterminant position (Point.Vector.scale factor position) / form.quadrance position = 0
  rewrite [numerator]
  exact Field.zero_div_direct _

end Purelib.Geometry.Plane.Metric.Gram
