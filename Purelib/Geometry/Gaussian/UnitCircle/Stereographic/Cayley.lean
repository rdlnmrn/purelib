module

public import Purelib.Geometry.Gaussian.UnitCircle.Stereographic.Tangent
public import Purelib.Geometry.Projective.Line.Matrix
public import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Algebra.Field.ExplicitField
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-! # The rational Cayley matrix on homogeneous circle parameters -/

public section

namespace Purelib.Geometry.Gaussian.UnitCircle.Stereographic.Cayley

open Purelib.Data.Gaussian
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Geometry.Projective
open Purelib.LinearAlgebra.Coordinates2
open Purelib.Algebra.Field
open Tangent (denominator point_mul_denominator denominator_ne_zero)

/-- The Cayley matrix sends a real parameter pair to conjugate Gaussian coordinates. -/
@[expose] def matrix : Matrix Basic.Canonical :=
  ⟨Constants.imaginaryUnit, 1, -Constants.imaginaryUnit, 1⟩

/-- Apply the Cayley matrix before taking any affine quotient. -/
@[expose] def image (p q : Rational) : Line.GaussianLine :=
  Line.Matrix.act matrix ⟨RationalEmbedding.realPoint p, RationalEmbedding.realPoint q⟩

private theorem coordinates (p q : Rational) : image p q = ⟨⟨q, p⟩, ⟨q, -p⟩⟩ := by
  apply Line.Proj.ext <;> apply Basic.ext <;>
    simp only [image, matrix, Line.Matrix.act, Constants.imaginaryUnit, RationalEmbedding.realPoint,
      Basic.add_re, Basic.add_im, Basic.mul_re, Basic.mul_im, Basic.neg_re, Basic.neg_im,
      Basic.one_re, Basic.one_im] <;> ring1

/-- Subtracting a chart parameter acts diagonally in Cayley coordinates, including at infinity. -/
theorem image_shift (x p q : Rational) :
    image (p - x * q) (q + x * p) =
      ⟨(image p q).p * denominator x, (image p q).q * Basic.conj (denominator x)⟩ := by
  rw [coordinates, coordinates]
  apply Line.Proj.ext <;> apply Basic.ext <;>
    simp only [denominator, Basic.conj, Basic.mul_re, Basic.mul_im] <;> ring1

private theorem affine_coordinates (x : Rational) :
    image x 1 = ⟨Basic.conj (denominator x), denominator x⟩ := by
  rw [coordinates]
  apply Line.Proj.ext
  · apply Basic.ext
    · rfl
    · change x = - -x
      ring1
  · rfl

/-- Real homogeneous coordinates with a nonzero second coordinate recover the affine circle point. -/
theorem affine_reading (p q : Rational) (hq : q ≠ 0) :
    (image p q).p / (image p q).q = unitQuarterPoint (p / q) := by
  let t := p / q
  have scaled : t * q = p := Fraction.Field.div_mul_cancel_of_ne _ _ hq
  have factors : image p q =
      ⟨Basic.conj (denominator t) * RationalEmbedding.realPoint q,
        denominator t * RationalEmbedding.realPoint q⟩ := by
    rw [coordinates]
    apply Line.Proj.ext <;> apply Basic.ext <;>
      simp only [denominator, Basic.conj, RationalEmbedding.realPoint, Basic.mul_re, Basic.mul_im] <;>
      (try rw [← scaled]) <;> ring1
  have nz : RationalEmbedding.realPoint q ≠ 0 := fun zero => hq (congrArg Basic.re zero)
  rw [factors]
  apply ExplicitField.eq_of_mul_eq_mul_right (Field.mul_ne_zero_direct (denominator_ne_zero t) nz)
  rw [ExplicitField.div_mul_cancel _ (Field.mul_ne_zero_direct (denominator_ne_zero t) nz),
    ← mul_assoc, point_mul_denominator]

/-- Every pair of rational circle points has an exact relative factor, even at a pole of the real chart. -/
theorem relative (x y : Rational) :
    unitQuarterPoint y = unitQuarterPoint x *
      ((image (y - x) (1 + x * y)).p / (image (y - x) (1 + x * y)).q) := by
  have factors := image_shift x y 1
  rw [Fraction.Field.mul_one_direct, affine_coordinates] at factors
  rw [factors]
  have nz : denominator y * Basic.conj (denominator x) ≠ 0 :=
    Field.mul_ne_zero_direct (denominator_ne_zero y) (Basic.Canonical.conj_ne_zero (denominator_ne_zero x))
  apply ExplicitField.eq_of_mul_eq_mul_right nz
  calc
    _ = (unitQuarterPoint y * denominator y) * Basic.conj (denominator x) := by ring1
    _ = Basic.conj (denominator y) * (unitQuarterPoint x * denominator x) := by
      rw [point_mul_denominator, point_mul_denominator]
    _ = unitQuarterPoint x * (Basic.conj (denominator y) * denominator x) := by ring1
    _ = _ := by rw [mul_assoc, ExplicitField.div_mul_cancel _ nz]

/-- An affine relative parameter suffices exactly when its real denominator is nonzero. -/
theorem relative_affine {x y : Rational} (finite : 1 + x * y ≠ 0) :
    unitQuarterPoint y = unitQuarterPoint x * unitQuarterPoint ((y - x) / (1 + x * y)) := by
  exact (relative x y).trans (congrArg (unitQuarterPoint x * ·) (affine_reading _ _ finite))

end Purelib.Geometry.Gaussian.UnitCircle.Stereographic.Cayley
