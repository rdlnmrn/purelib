module

public import Purelib.Algebra.Quadratic.Pair.Norm.Positive
public import Purelib.Algebra.Quadratic.Pair.Parameter
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# The invariant turning differential

The actual position and tangent retain the same original quadratic parameter.
Their alternating coordinate product divided by the original positive norm
is the turning form. Tangent scaling, radial terms and variable position
scaling are checked by finite coordinate identities.
-/

public section

namespace Purelib.Geometry.Rational.Plane.Turn.Differential

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction

variable {parameter : Rational}

/-- Read the turning form from the actual original position and tangent in one original quadratic parameter.

The denominator is the original norm `r²+D s²`. The total field division is
defined everywhere; geometric cancellation and nonvanishing laws separately
require the original positive parameter and nonzero original position.
-/
@[expose] def eta (position tangent : Pair Rational parameter) : Rational :=
  (position.re * tangent.im - position.im * tangent.re) / position.norm

/-- The original turning denominator is nonzero at every original nonzero position in a positive parameter. -/
theorem denominator_nonzero (positive : 0 < parameter) (position : Pair Rational parameter)
    (nonzero : position ≠ 0) : position.norm ≠ 0 := (Pair.norm_pos positive position nonzero).ne'

/-- Scaling the actual tangent scales the same original turning differential. -/
theorem tangent_scale (factor : Rational) (position tangent : Pair Rational parameter) :
    eta position (Pair.scale factor tangent) = factor * eta position tangent := by
  dsimp only [eta, Pair.scale]
  simp only [Field.div_eq_mul_inv_direct]
  ring1

/-- Conjugating the actual position and tangent reverses the sign of the original turning form. -/
theorem conjugate (position tangent : Pair Rational parameter) :
    eta position.conjugate tangent.conjugate = -eta position tangent := by
  dsimp only [eta]
  rewrite [Pair.norm_conjugate]
  dsimp only [Pair.conjugate]
  simp only [Field.div_eq_mul_inv_direct]
  ring1

/-- An original retained parameter map scales the turning differential by its same imaginary-coordinate factor.

The map preserves the actual denominator norm and changes the alternating
coordinate product by its retained factor. This identity requires no square
root and uses the map's original source and target parameter equation.
-/
theorem parameterMap {target : Rational} (change : Pair.ParameterMap Rational parameter target)
    (position tangent : Pair Rational parameter) :
    eta (change.apply position) (change.apply tangent) = change.factor * eta position tangent := by
  dsimp only [eta]
  rewrite [change.apply_norm]
  dsimp only [Pair.ParameterMap.apply]
  simp only [Field.div_eq_mul_inv_direct]
  ring1

/-- A purely radial actual tangent has zero original turning differential. -/
theorem radial (factor : Rational) (position : Pair Rational parameter) :
    eta position (Pair.scale factor position) = 0 := by
  dsimp only [eta, Pair.scale]
  have numerator : position.re * (factor * position.im) - position.im * (factor * position.re) = 0 := by ring1
  rewrite [numerator, Field.zero_div_direct]
  rfl

/-- Adding an actual radial tangent preserves the same original turning differential. -/
theorem add_radial (factor : Rational) (position tangent : Pair Rational parameter) :
    eta position (tangent + Pair.scale factor position) = eta position tangent := by
  dsimp only [eta]
  change (position.re * (tangent.im + factor * position.im) -
    position.im * (tangent.re + factor * position.re)) / position.norm = _
  have numerator : position.re * (tangent.im + factor * position.im) -
      position.im * (tangent.re + factor * position.re) = position.re * tangent.im - position.im * tangent.re := by
    ring1
  rewrite [numerator]
  rfl

/-- Multiplying the actual position and tangent by the same nonzero quadratic pair preserves the turning form.

Both products use the original positive square parameter. The multiplicative
norm and alternating product share the same original factor norm, which is
nonzero and cancels from the actual quotient.
-/
theorem multiply (positive : 0 < parameter) (factor position tangent : Pair Rational parameter)
    (factorNonzero : factor ≠ 0) (positionNonzero : position ≠ 0) :
    eta (factor * position) (factor * tangent) = eta position tangent := by
  have originalNorm := denominator_nonzero positive position positionNonzero
  have productNorm := denominator_nonzero positive (factor * position)
    (Pair.mul_ne_zero_of_pos_parameter positive factor position factorNonzero positionNonzero)
  apply Field.div_eq_div_of_cross_mul productNorm originalNorm
  rewrite [Pair.norm_mul]
  dsimp only [Pair.multiply, Pair.norm]
  change ((factor.re * position.re - parameter * factor.im * position.im) *
      (factor.re * tangent.im + factor.im * tangent.re) -
      (factor.re * position.im + factor.im * position.re) *
      (factor.re * tangent.re - parameter * factor.im * tangent.im)) *
      (position.re * position.re + parameter * position.im * position.im) = _
  ring1

/-- Adding two actual tangent variations adds their readings in the same original turning form. -/
theorem tangent_add (position first second : Pair Rational parameter) :
    eta position (first + second) = eta position first + eta position second := by
  dsimp only [eta]
  simp only [Pair.add_re, Pair.add_im, Field.div_eq_mul_inv_direct]
  ring1

/-- The actual product-rule variation adds the two original nonzero turning coefficients.

Both positions retain the original positive quadratic parameter. The two
actual derivative terms are the finite product rule, with no integral,
angle, logarithm or winding hypothesis.
-/
theorem product_derivative (positive : 0 < parameter)
    (factor position factorDerivative tangent : Pair Rational parameter)
    (factorNonzero : factor ≠ 0) (positionNonzero : position ≠ 0) :
    eta (factor * position) (factorDerivative * position + factor * tangent) =
      eta factor factorDerivative + eta position tangent := by
  rewrite [tangent_add, multiply positive factor position tangent factorNonzero positionNonzero]
  have positionCommute : factor * position = position * factor := by
    apply Pair.ext <;> simp only [Pair.mul_re, Pair.mul_im] <;> ring1
  have tangentCommute : factorDerivative * position = position * factorDerivative := by
    apply Pair.ext <;> simp only [Pair.mul_re, Pair.mul_im] <;> ring1
  rewrite [positionCommute, tangentCommute,
    multiply positive position factor factorDerivative positionNonzero factorNonzero]
  rfl

/-- A genuine moving conjugate axis subtracts its original angular coefficient from the field's turning.

The displayed position and tangent are the actual conjugate-axis product
and its full product-rule derivative. Both original nonzero positions
remain explicit; constant-axis and radial scaling are separate operations.
-/
theorem conjugate_axis (positive : 0 < parameter)
    (axis position axisDerivative tangent : Pair Rational parameter)
    (axisNonzero : axis ≠ 0) (positionNonzero : position ≠ 0) :
    eta (axis.conjugate * position) (axisDerivative.conjugate * position + axis.conjugate * tangent) =
      eta position tangent - eta axis axisDerivative := by
  have originalNorm := denominator_nonzero positive axis axisNonzero
  have conjugateNonzero : axis.conjugate ≠ 0 := by
    intro zero
    have same := Pair.norm_conjugate axis
    rewrite [zero] at same
    apply originalNorm
    exact same.symm.trans (by change (0 : Rational) * 0 + parameter * 0 * 0 = 0; ring1)
  have actual := product_derivative positive axis.conjugate position axisDerivative.conjugate tangent
    conjugateNonzero positionNonzero
  rewrite [conjugate] at actual
  exact actual.trans (by ring1)

/-- The genuine negative-conjugate-square variation multiplies the original turning form by minus two.

The supplied tangent is transformed by the actual quadratic product rule.
The original positive norm is nonzero and its same square cancels from
the resulting quotient. No winding, angle value or period is a premise.
-/
theorem negativeConjugateSquare (positive : 0 < parameter) (position tangent : Pair Rational parameter)
    (nonzero : position ≠ 0) :
    eta (-(position.conjugate * position.conjugate))
      (-(tangent.conjugate * position.conjugate + position.conjugate * tangent.conjugate)) =
        -2 * eta position tangent := by
  have originalNorm := denominator_nonzero positive position nonzero
  have norm : (-(position.conjugate * position.conjugate)).norm = position.norm * position.norm := by
    dsimp only [Pair.norm]
    simp only [Pair.neg_re, Pair.neg_im, Pair.mul_re, Pair.mul_im]
    dsimp only [Pair.conjugate]
    ring1
  have imageNorm : (-(position.conjugate * position.conjugate)).norm ≠ 0 :=
    norm.symm ▸ Field.mul_ne_zero_direct originalNorm originalNorm
  have scalar : -2 * eta position tangent =
      (-2 * (position.re * tangent.im - position.im * tangent.re)) / position.norm := by
    dsimp only [eta]
    simp only [-eq_self, -iff_self, Field.div_eq_mul_inv_direct]
    ring1
  rewrite [scalar]
  dsimp only [eta]
  apply Field.div_eq_div_of_cross_mul imageNorm originalNorm
  rewrite [norm]
  simp only [Pair.neg_re, Pair.neg_im, Pair.mul_re, Pair.mul_im, Pair.add_re, Pair.add_im]
  dsimp only [Pair.conjugate, Pair.norm]
  ring1

/-- An actual variable scalar normalization, with its original radial derivative term, preserves the turning form.

The displayed transformed position and tangent are the finite chain rule for
scaling by a scalar with the supplied derivative. The scalar is nonzero;
positive scaling is additionally needed when comparing the original rays.
-/
theorem scale_radial (positive : 0 < parameter) (position tangent : Pair Rational parameter)
    (positionNonzero : position ≠ 0) (factor derivative : Rational) (factorNonzero : factor ≠ 0) :
    eta (Pair.scale factor position) (Pair.scale factor tangent + Pair.scale derivative position) =
      eta position tangent := by
  have originalNorm := denominator_nonzero positive position positionNonzero
  have scaledNorm : (Pair.scale factor position).norm ≠ 0 := by
    rewrite [Pair.norm_scale]
    exact Field.mul_ne_zero_direct (Field.mul_ne_zero_direct factorNonzero factorNonzero) originalNorm
  apply Field.div_eq_div_of_cross_mul scaledNorm originalNorm
  dsimp only [Pair.scale, Pair.norm]
  change (factor * position.re * (factor * tangent.im + derivative * position.im) -
      factor * position.im * (factor * tangent.re + derivative * position.re)) *
      (position.re * position.re + parameter * position.im * position.im) = _
  ring1

/-- A scalar factorization of the actual product and its full derivative identifies the two turning rates.

Both nonzero factors and the nonzero physical position retain the same
positive quadratic parameter. The two supplied equalities concern the
actual product and its product-rule tangent; the scalar derivative remains
an explicit radial term and its nonzero scale cancels from the turning form.
-/
theorem product_scale_derivative (positive : 0 < parameter)
    (factor position factorDerivative tangent physical physicalTangent : Pair Rational parameter)
    (factorNonzero : factor ≠ 0) (positionNonzero : position ≠ 0) (physicalNonzero : physical ≠ 0)
    (scale derivative : Rational) (scaleNonzero : scale ≠ 0)
    (positionOriginal : factor * position = Pair.scale scale physical)
    (tangentOriginal : factorDerivative * position + factor * tangent =
      Pair.scale scale physicalTangent + Pair.scale derivative physical) :
    eta factor factorDerivative + eta position tangent = eta physical physicalTangent := by
  have actual := product_derivative positive factor position factorDerivative tangent factorNonzero positionNonzero
  rewrite [positionOriginal, tangentOriginal] at actual
  exact actual.symm.trans (scale_radial positive physical physicalTangent physicalNonzero scale derivative scaleNonzero)

/-- The actual affine slope chart pulls the turning form back to its original rational tangent kernel. -/
theorem slope (coordinate tangent : Rational) :
    eta (⟨1, coordinate⟩ : Pair Rational parameter) ⟨0, tangent⟩ = tangent / (1 + parameter * coordinate ^ 2) := by
  dsimp only [eta, Pair.norm]
  have numerator : (1 : Rational) * tangent - coordinate * 0 = tangent := by ring1
  have denominator : (1 : Rational) * 1 + parameter * coordinate * coordinate =
      1 + parameter * coordinate ^ 2 := by ring1
  rewrite [numerator, denominator]
  rfl

/-- A nonzero actual first coordinate pulls the original turning form back to its genuine slope-chart kernel.

The original position, tangent and positive quadratic parameter remain
unchanged. The displayed slope variation is the exact quotient rule;
all cancellation uses the same original nonzero first coordinate and norm.
-/
theorem coordinate_ratio (positive : 0 < parameter) (position tangent : Pair Rational parameter)
    (pivotNonzero : position.re ≠ 0) :
    eta position tangent =
      ((position.re * tangent.im - position.im * tangent.re) / position.re ^ 2) /
        (1 + parameter * (position.im / position.re) ^ 2) := by
  have positionNonzero : position ≠ 0 := by
    intro zero
    exact pivotNonzero (congrArg Pair.re zero)
  have normNonzero := denominator_nonzero positive position positionNonzero
  have squaredNonzero := Field.mul_ne_zero_direct pivotNonzero pivotNonzero
  have cancel := Field.div_mul_cancel_of_ne position.im position.re pivotNonzero
  have normalized : 1 + parameter * (position.im / position.re) ^ 2 =
      position.norm / (position.re * position.re) := by
    apply Field.mul_right_cancel_of_ne squaredNonzero
    calc
      _ = position.re * position.re + parameter *
          ((position.im / position.re * position.re) * (position.im / position.re * position.re)) := by ring1
      _ = position.norm := by
        rewrite [cancel]
        dsimp only [Pair.norm]
        ring1
      _ = _ := (Field.div_mul_cancel_of_ne position.norm (position.re * position.re) squaredNonzero).symm
  have chartNonzero : position.norm / (position.re * position.re) ≠ 0 := by
    intro zero
    have same := Field.div_mul_cancel_of_ne position.norm (position.re * position.re) squaredNonzero
    rewrite [zero, Field.zero_mul_direct] at same
    exact normNonzero same.symm
  dsimp only [eta]
  rewrite [normalized, pow_two]
  apply Field.div_eq_div_of_cross_mul normNonzero chartNonzero
  rewrite [Field.div_eq_mul_inv_direct, Field.div_eq_mul_inv_direct]
  ring1

end Purelib.Geometry.Rational.Plane.Turn.Differential
