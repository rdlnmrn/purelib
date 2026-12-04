module

public import Purelib.Polynomial.Dense.Rational.Pair.Path.Quadratic
public import Purelib.Polynomial.Dense.Derivative
public import Purelib.Data.Vector.Basic
public import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.Tactic.Ring
import Purelib.Polynomial.Dense.Rational.Extensionality

/-!
# Retained derivatives of original polynomial edges

Both original coordinate derivative tables are computed once before the
finite cache vector is formed. Tangent evaluation consumes supplied tables.
The actual negative conjugate-square image has the genuine dense product
derivative of the same original edge, with both input caches retained.
-/

public section

namespace Purelib.Polynomial.Dense.Rational.Pair.Path.Basic.PolynomialEdge

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense
open Purelib.Algebra.Quadratic (Pair)

/-- Compute both actual original coordinate derivatives before retaining their same finite table bank. -/
@[expose] def derivatives (edge : PolynomialEdge) : VectorData (DensePolynomial Rational) 2 :=
  let real := Derivative.derivative edge.realPart
  let imaginary := Derivative.derivative edge.imagPart
  vectorOfFn (fun direction => if direction.val = 0 then real else imaginary)

/-- Read a tangent using the same supplied original dense derivative caches. -/
@[expose] def tangent (partials : VectorData (DensePolynomial Rational) 2) (parameter time : Rational) :
    Pair Rational parameter := ⟨(partials.get 0).eval time, (partials.get 1).eval time⟩

/-- The supplied original derivative bank reads both genuine coordinate derivatives at the same original parameter. -/
theorem tangent_readback (edge : PolynomialEdge) (partials : VectorData (DensePolynomial Rational) 2)
    (same : partials = edge.derivatives) (parameter time : Rational) :
    tangent partials parameter time =
      ⟨(Derivative.derivative edge.realPart).eval time, (Derivative.derivative edge.imagPart).eval time⟩ := by
  cases same
  dsimp only [tangent, derivatives]
  rewrite [vectorOfFn_apply, vectorOfFn_apply, ite_eq_left (by decide), ite_eq_right (by decide)]
  rfl

/-- The actual quadratic image tangent follows the dense product rule on the same supplied source and target caches.

Both original edge and actual image derivative banks remain supplied
inputs. Their construction equalities identify actual retained tables;
the pointwise reader never constructs derivatives or a second edge.
-/
theorem negativeConjugateSquare_tangent (edge : PolynomialEdge)
    (partials imagePartials : VectorData (DensePolynomial Rational) 2)
    (same : partials = edge.derivatives) (imageSame : imagePartials = edge.negativeConjugateSquare.derivatives)
    (time : Rational) :
    tangent imagePartials 1 time =
      ⟨2 * (edge.imagPart.eval time * (tangent partials 1 time).im -
          edge.realPart.eval time * (tangent partials 1 time).re),
        2 * ((tangent partials 1 time).re * edge.imagPart.eval time +
          edge.realPart.eval time * (tangent partials 1 time).im)⟩ := by
  rewrite [tangent_readback _ _ imageSame, tangent_readback _ _ same]
  change
    (⟨(Derivative.derivative (edge.imagPart * edge.imagPart - edge.realPart * edge.realPart)).eval time,
      (Derivative.derivative (edge.realPart * edge.imagPart + edge.realPart * edge.imagPart)).eval time⟩ :
      Pair Rational 1) = _
  simp only [-eq_self, -iff_self, Derivative.eval_derivative_sub, Derivative.eval_derivative_add,
    Derivative.eval_derivative_mul]
  apply Pair.ext <;> dsimp only <;> ring1

/-- The supplied derivative banks obey the polynomial product rule under actual normalized coordinate scaling.

The original source and scaled edges, the scalar factor polynomial and both
actual derivative caches stay supplied. Normalized coordinate equations
identify their finite coefficient arrays, including retained leading zeros.
-/
theorem tangent_scale (edge scaled : PolynomialEdge) (factor : DensePolynomial Rational)
    (partials scaledPartials : VectorData (DensePolynomial Rational) 2)
    (partialsOriginal : partials = edge.derivatives)
    (scaledPartialsOriginal : scaledPartials = scaled.derivatives)
    (realOriginal : scaled.realPart.normalize = (factor * edge.realPart).normalize)
    (imaginaryOriginal : scaled.imagPart.normalize = (factor * edge.imagPart).normalize)
    (parameter time : Rational) :
    tangent scaledPartials parameter time =
      Pair.scale (factor.eval time) (tangent partials parameter time) +
        Pair.scale ((Derivative.derivative factor).eval time)
          (⟨edge.realPart.eval time, edge.imagPart.eval time⟩ : Pair Rational parameter) := by
  have realDerivative : Derivative.derivative scaled.realPart =
      Derivative.derivative (factor * edge.realPart) :=
    (Derivative.derivative_normalize scaled.realPart).symm.trans
      ((congrArg Derivative.derivative realOriginal).trans
        (Derivative.derivative_normalize (factor * edge.realPart)))
  have imaginaryDerivative : Derivative.derivative scaled.imagPart =
      Derivative.derivative (factor * edge.imagPart) :=
    (Derivative.derivative_normalize scaled.imagPart).symm.trans
      ((congrArg Derivative.derivative imaginaryOriginal).trans
        (Derivative.derivative_normalize (factor * edge.imagPart)))
  rewrite [tangent_readback _ _ scaledPartialsOriginal,
    tangent_readback _ _ partialsOriginal, realDerivative, imaginaryDerivative,
    Derivative.eval_derivative_mul, Derivative.eval_derivative_mul]
  apply Pair.ext
  · change (Derivative.derivative factor).eval time * edge.realPart.eval time +
        factor.eval time * (Derivative.derivative edge.realPart).eval time =
      factor.eval time * (Derivative.derivative edge.realPart).eval time +
        (Derivative.derivative factor).eval time * edge.realPart.eval time
    ring1
  · change (Derivative.derivative factor).eval time * edge.imagPart.eval time +
        factor.eval time * (Derivative.derivative edge.imagPart).eval time =
      factor.eval time * (Derivative.derivative edge.imagPart).eval time +
        (Derivative.derivative factor).eval time * edge.imagPart.eval time
    ring1

/-- Endpoint-only restriction retains the same complete original coordinate derivative table bank. -/
theorem derivatives_restrict (edge : PolynomialEdge) (first last : Rational) :
    (edge.restrict first last).derivatives = edge.derivatives := by rfl

end Purelib.Polynomial.Dense.Rational.Pair.Path.Basic.PolynomialEdge

namespace Purelib.Polynomial.Dense.Rational.Pair.Path.Basic.PolynomialEdge

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense

/-- Actual affine values on a proper rational interval identify the same retained coordinate tangent bank.

Finite coefficient extensionality identifies the normalized coordinate
tables with their displayed affine polynomials. Their original derivative
normalization and Horner laws then read the actual endpoint difference;
no derivative cache, path, scan or endpoint programme is constructed.
-/
theorem tangent_of_affine_values (edge : PolynomialEdge)
    (partials : VectorData (DensePolynomial Rational) 2) (original : partials = edge.derivatives)
    (parameter : Rational) (first last : Pair Rational parameter)
    (lower upper : Rational) (proper : lower < upper)
    (values : ∀ point : Rational, lower < point → point < upper →
      (⟨edge.realPart.eval point, edge.imagPart.eval point⟩ : Pair Rational parameter) =
        ⟨first.re + point * (last.re - first.re), first.im + point * (last.im - first.im)⟩)
    (time : Rational) : tangent partials parameter time = ⟨last.re - first.re, last.im - first.im⟩ := by
  have constant (value point : Rational) :
      (Derivative.derivative (DensePolynomial.constant value)).eval point = 0 := by
    rewrite [Derivative.eval_derivative]
    change (0 : Rational) * point + 0 = 0
    ring1
  have scalar (polynomial : DensePolynomial Rational) (start finish : Rational)
      (readback : ∀ point : Rational, lower < point → point < upper →
        polynomial.eval point = start + point * (finish - start)) :
      (Derivative.derivative polynomial).eval time = finish - start := by
    let affine := DensePolynomial.constant start + DensePolynomial.shift 1 (DensePolynomial.constant (finish - start))
    have normalized : polynomial.normalize = affine.normalize := by
      apply Rational.Extensionality.rational_normalized_eq_of_eval_eq_on_interval
        (DensePolynomial.normalize_normalize _) (DensePolynomial.normalize_normalize _) proper
      intro point after before
      rewrite [DensePolynomial.eval_normalize, DensePolynomial.eval_normalize, readback point after before]
      dsimp only [affine]
      rewrite [DensePolynomial.eval_add, DensePolynomial.eval_shift, DensePolynomial.eval_constant,
        DensePolynomial.eval_constant]
      ring1
    have derivative := (Derivative.derivative_normalize polynomial).symm.trans
      ((congrArg Derivative.derivative normalized).trans (Derivative.derivative_normalize affine))
    rewrite [derivative]
    dsimp only [affine]
    rewrite [Derivative.eval_derivative_add, Derivative.eval_derivative_shift_one,
      constant, constant, DensePolynomial.eval_constant]
    ring1
  rewrite [tangent_readback edge partials original]
  exact Pair.ext
    (scalar edge.realPart first.re last.re (fun point after before => congrArg Pair.re (values point after before)))
    (scalar edge.imagPart first.im last.im (fun point after before => congrArg Pair.im (values point after before)))

end Purelib.Polynomial.Dense.Rational.Pair.Path.Basic.PolynomialEdge
