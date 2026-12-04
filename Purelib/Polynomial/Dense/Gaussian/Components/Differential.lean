module

public import Purelib.Polynomial.Dense.Gaussian.Components
public import Purelib.Polynomial.Dense.Gaussian.Derivative
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# Actual derivatives of original Gaussian coordinate tables

The original real and imaginary coefficient projections commute with the
same finite value/derivative Horner scan along the real parameter axis.
Their actual rational derivative readings therefore recover the corresponding
original Gaussian derivative coordinates, without differentiating a pointwise
assumed equality or fitting coefficients from observations.
-/

public section

namespace Purelib.Polynomial.Dense.Gaussian.Components

open Purelib.Data
open Purelib.Polynomial
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)

/-- Project both actual Gaussian Horner jet coordinates to the same rational real-coordinate scan. -/
private theorem fold_jet_real (point : Rational) (coefficients : List Canonical)
    (rational : Rational × Rational) (gaussian : Canonical × Canonical)
    (first : rational.1 = gaussian.1.re) (second : rational.2 = gaussian.2.re) :
    (coefficients.map (fun coefficient => coefficient.re)).foldl (Dense.Derivative.evalDerivativeStep point) rational =
      let jet := coefficients.foldl (Dense.Derivative.evalDerivativeStep (⟨point, 0⟩ : Canonical)) gaussian
      (jet.1.re, jet.2.re) := by
  induction coefficients generalizing rational gaussian with
  | nil => exact Prod.ext first second
  | cons coefficient remaining induction =>
      dsimp only [List.map_cons, List.foldl_cons]
      apply induction
      · change rational.1 * point + coefficient.re = (gaussian.1 * (⟨point, 0⟩ : Canonical) + coefficient).re
        rewrite [Gaussian.Basic.add_re, Gaussian.Basic.mul_re, first]
        ring1
      · change rational.2 * point + rational.1 = (gaussian.2 * (⟨point, 0⟩ : Canonical) + gaussian.1).re
        rewrite [Gaussian.Basic.add_re, Gaussian.Basic.mul_re, first, second]
        ring1

/-- Project both actual Gaussian Horner jet coordinates to the same rational imaginary-coordinate scan. -/
private theorem fold_jet_imaginary (point : Rational) (coefficients : List Canonical)
    (rational : Rational × Rational) (gaussian : Canonical × Canonical)
    (first : rational.1 = gaussian.1.im) (second : rational.2 = gaussian.2.im) :
    (coefficients.map (fun coefficient => coefficient.im)).foldl (Dense.Derivative.evalDerivativeStep point) rational =
      let jet := coefficients.foldl (Dense.Derivative.evalDerivativeStep (⟨point, 0⟩ : Canonical)) gaussian
      (jet.1.im, jet.2.im) := by
  induction coefficients generalizing rational gaussian with
  | nil => exact Prod.ext first second
  | cons coefficient remaining induction =>
      dsimp only [List.map_cons, List.foldl_cons]
      apply induction
      · change rational.1 * point + coefficient.im = (gaussian.1 * (⟨point, 0⟩ : Canonical) + coefficient).im
        rewrite [Gaussian.Basic.add_im, Gaussian.Basic.mul_im, first]
        ring1
      · change rational.2 * point + rational.1 = (gaussian.2 * (⟨point, 0⟩ : Canonical) + gaussian.1).im
        rewrite [Gaussian.Basic.add_im, Gaussian.Basic.mul_im, first, second]
        ring1

/-- The actual rational derivative of the original real-coordinate coefficient table reads the Gaussian derivative. -/
theorem realPart_derivative_eval (polynomial : DensePolynomial Canonical) (point : Rational) :
    (Dense.Derivative.derivative (realPart polynomial)).eval point =
      ((Gaussian.Derivative.derivative polynomial).eval (⟨point, 0⟩ : Canonical)).re := by
  rewrite [Dense.Derivative.eval_derivative]
  have original := fold_jet_real point polynomial.coeffs (0, 0) (0, 0) rfl rfl
  change Dense.Derivative.evalDerivativeCoeffs point (realPart polynomial).coeffs =
    ((Dense.Derivative.evalDerivativeCoeffs (⟨point, 0⟩ : Canonical) polynomial.coeffs).1.re,
      (Dense.Derivative.evalDerivativeCoeffs (⟨point, 0⟩ : Canonical) polynomial.coeffs).2.re) at original
  change _ = ((Dense.Derivative.derivative polynomial).eval (⟨point, 0⟩ : Canonical)).re
  rewrite [Dense.Derivative.eval_derivative]
  exact congrArg Prod.snd original

/-- The actual rational derivative of the original imaginary-coordinate table reads the Gaussian derivative. -/
theorem imagPart_derivative_eval (polynomial : DensePolynomial Canonical) (point : Rational) :
    (Dense.Derivative.derivative (imagPart polynomial)).eval point =
      ((Gaussian.Derivative.derivative polynomial).eval (⟨point, 0⟩ : Canonical)).im := by
  rewrite [Dense.Derivative.eval_derivative]
  have original := fold_jet_imaginary point polynomial.coeffs (0, 0) (0, 0) rfl rfl
  change Dense.Derivative.evalDerivativeCoeffs point (imagPart polynomial).coeffs =
    ((Dense.Derivative.evalDerivativeCoeffs (⟨point, 0⟩ : Canonical) polynomial.coeffs).1.im,
      (Dense.Derivative.evalDerivativeCoeffs (⟨point, 0⟩ : Canonical) polynomial.coeffs).2.im) at original
  change _ = ((Dense.Derivative.derivative polynomial).eval (⟨point, 0⟩ : Canonical)).im
  rewrite [Dense.Derivative.eval_derivative]
  exact congrArg Prod.snd original

end Purelib.Polynomial.Dense.Gaussian.Components
