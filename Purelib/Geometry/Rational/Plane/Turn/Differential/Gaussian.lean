module

public import Purelib.Geometry.Rational.Plane.Turn.Differential
public import Purelib.Data.Gaussian.Constants
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# Gaussian coordinates of the parameter-one turning form

The original total Gaussian quotient reads the same alternating coordinate
product as the quadratic turning form at parameter one. Real parameter
Jacobians and the exact imaginary projection preserve that same coefficient.
-/

public section

namespace Purelib.Geometry.Rational.Plane.Turn.Differential.Gaussian

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction

/-- The original Gaussian logarithmic quotient has the parameter-one turning coefficient as its imaginary part.

Both quotients use the same squared-norm denominator. Total division makes
the coordinate identity valid also at zero; geometric nonvanishing remains
a separate condition on the original position.
-/
theorem quotient_imaginary (position tangent : Canonical) :
    (tangent / position).im = eta (⟨position.re, position.im⟩ : Pair Rational 1)
      ⟨tangent.re, tangent.im⟩ := by
  change tangent.re * (-position.im / position.normSq) + tangent.im * (position.re / position.normSq) = _
  dsimp only [eta, Pair.norm, Canonical.normSq]
  simp only [Purelib.Data.Rat.Fraction.one_mul, Field.div_eq_mul_inv_direct]
  ring1

/-- The actual real parameter Jacobian scales the same Gaussian angular coefficient. -/
theorem quotient_imaginary_tangent (position tangent : Canonical) (jacobian : Rational) :
    ((tangent / position) * (⟨jacobian, 0⟩ : Canonical)).im =
      jacobian * eta (⟨position.re, position.im⟩ : Pair Rational 1) ⟨tangent.re, tangent.im⟩ := by
  change (tangent / position).re * 0 + (tangent / position).im * jacobian = _
  rewrite [quotient_imaginary]
  ring1

/-- The same projected original logarithmic coefficient is the real parameter-one turning pullback. -/
theorem quotient_imaginary_projection (position tangent : Canonical) (jacobian : Rational) :
    Constants.inverseTwoI * (((tangent / position) * (⟨jacobian, 0⟩ : Canonical)) -
      Canonical.conj ((tangent / position) * (⟨jacobian, 0⟩ : Canonical))) =
        (⟨jacobian * eta (⟨position.re, position.im⟩ : Pair Rational 1)
          ⟨tangent.re, tangent.im⟩, 0⟩ : Canonical) := by
  rewrite [Constants.inverseTwoI_conjugate_difference, quotient_imaginary_tangent]
  rfl

end Purelib.Geometry.Rational.Plane.Turn.Differential.Gaussian
