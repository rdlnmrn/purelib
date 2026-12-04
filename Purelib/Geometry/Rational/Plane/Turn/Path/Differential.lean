module

public import Purelib.Geometry.Rational.Plane.Turn.Path
public import Purelib.Geometry.Rational.Plane.Turn.Differential
public import Purelib.Polynomial.Dense.Rational.Pair.Path.Differential
import Purelib.Tactic.Ring
import Purelib.Polynomial.Dense.Rational.Pair.Path.LinearImage
import Purelib.Polynomial.Dense.Rational.Extensionality
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Rational.Substitution.Affine

/-!
# Genuine turning pullbacks on original polynomial paths

The actual original path value and supplied coordinate derivative caches
determine its turning-form pullback. Dense product derivatives give the
negative-conjugate-square factor independently of any path scan or winding.
-/

public section

namespace Purelib.Geometry.Rational.Plane.Turn.Path

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Rational
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)

/-- Evaluate the turning form on the same original polynomial path and supplied actual derivative caches. -/
@[expose] def turning (edge : PolynomialEdge) (partials : VectorData (DensePolynomial Rational) 2)
    (parameter time : Rational) : Rational :=
  Differential.eta (value edge parameter time) (PolynomialEdge.tangent partials parameter time)

/-- Equal polynomial path readings give equal tangents in their original derivative caches.

Both paths and their derivative banks remain supplied. Equality at every
rational parameter identifies the normalized coordinate tables by a finite
evaluation grid, so their retained derivatives have the same reading.
-/
theorem tangent_eq_of_values (source target : PolynomialEdge)
    (sourcePartials targetPartials : VectorData (DensePolynomial Rational) 2)
    (sourceOriginal : sourcePartials = source.derivatives)
    (targetOriginal : targetPartials = target.derivatives) (parameter : Rational)
    (values : ∀ time : Rational, value source parameter time = value target parameter time)
    (time : Rational) :
    PolynomialEdge.tangent sourcePartials parameter time =
      PolynomialEdge.tangent targetPartials parameter time := by
  have coordinate (left right : DensePolynomial Rational)
      (readback : ∀ point : Rational, left.eval point = right.eval point) :
      Derivative.derivative left = Derivative.derivative right := by
    have normalized : left.normalize = right.normalize := by
      apply Extensionality.rational_normalized_eq_of_eval_eq
        (DensePolynomial.normalize_normalize _) (DensePolynomial.normalize_normalize _)
      intro point
      rewrite [DensePolynomial.eval_normalize, DensePolynomial.eval_normalize]
      exact readback point
    exact (Derivative.derivative_normalize left).symm.trans
      ((congrArg Derivative.derivative normalized).trans (Derivative.derivative_normalize right))
  have real := coordinate source.realPart target.realPart (fun point => congrArg Pair.re (values point))
  have imaginary := coordinate source.imagPart target.imagPart (fun point => congrArg Pair.im (values point))
  rewrite [PolynomialEdge.tangent_readback _ _ sourceOriginal,
    PolynomialEdge.tangent_readback _ _ targetOriginal, real, imaginary]
  rfl

/-- The same supplied quadratic-image derivatives give minus twice the actual original path turning form.

The original source and image derivative caches are inputs with their
defining equations. Actual dense product differentiation supplies the
image tangent; the original nonzero source value permits norm cancellation.
-/
theorem negativeConjugateSquare_turning (edge : PolynomialEdge)
    (partials imagePartials : VectorData (DensePolynomial Rational) 2)
    (same : partials = edge.derivatives) (imageSame : imagePartials = edge.negativeConjugateSquare.derivatives)
    (time : Rational) (nonzero : value edge 1 time ≠ 0) :
    turning edge.negativeConjugateSquare imagePartials 1 time = -2 * turning edge partials 1 time := by
  have position : value edge.negativeConjugateSquare 1 time =
      -((value edge 1 time).conjugate * (value edge 1 time).conjugate) := by
    apply Pair.ext
    all_goals
      dsimp only [value]
      simp only [edge.negativeConjugateSquare_real, edge.negativeConjugateSquare_imaginary]
      simp only [Pair.neg_re, Pair.neg_im, Pair.mul_re, Pair.mul_im]
      dsimp only [Pair.conjugate]
      ring1
  have tangent : PolynomialEdge.tangent imagePartials 1 time =
      -((PolynomialEdge.tangent partials 1 time).conjugate * (value edge 1 time).conjugate +
        (value edge 1 time).conjugate * (PolynomialEdge.tangent partials 1 time).conjugate) := by
    rewrite [PolynomialEdge.negativeConjugateSquare_tangent edge partials imagePartials same imageSame]
    apply Pair.ext
    all_goals
      dsimp only [value]
      simp only [Pair.neg_re, Pair.neg_im, Pair.mul_re, Pair.mul_im, Pair.add_re, Pair.add_im]
      dsimp only [Pair.conjugate]
      ring1
  dsimp only [turning]
  rewrite [position, tangent]
  exact Differential.negativeConjugateSquare (by decide) _ _ nonzero

/-- Genuine polynomial scaling preserves the turning differential on the supplied original paths.

Equality of the entire coordinate polynomials is derived from the actual
whole-time value identity by a finite rational evaluation grid. Their
retained formal derivatives then obey the product rule. Nonzero source and
factor values permit the radial term to cancel at the selected time.
-/
theorem turning_scale_of_values (edge scaled : PolynomialEdge)
    (factor : DensePolynomial Rational)
    (partials scaledPartials : VectorData (DensePolynomial Rational) 2)
    (partialsOriginal : partials = edge.derivatives)
    (scaledPartialsOriginal : scaledPartials = scaled.derivatives)
    (parameter : Rational) (positive : 0 < parameter)
    (values : ∀ time : Rational, value scaled parameter time =
      Pair.scale (factor.eval time) (value edge parameter time))
    (time : Rational) (nonzero : value edge parameter time ≠ 0)
    (factorNonzero : factor.eval time ≠ 0) :
    turning scaled scaledPartials parameter time = turning edge partials parameter time := by
  have realOriginal : scaled.realPart.normalize = (factor * edge.realPart).normalize := by
    apply Extensionality.rational_normalized_eq_of_eval_eq
      (DensePolynomial.normalize_normalize _) (DensePolynomial.normalize_normalize _)
    intro point
    rewrite [DensePolynomial.eval_normalize, DensePolynomial.eval_normalize, DensePolynomial.eval_mul]
    exact congrArg Pair.re (values point)
  have imaginaryOriginal : scaled.imagPart.normalize = (factor * edge.imagPart).normalize := by
    apply Extensionality.rational_normalized_eq_of_eval_eq
      (DensePolynomial.normalize_normalize _) (DensePolynomial.normalize_normalize _)
    intro point
    rewrite [DensePolynomial.eval_normalize, DensePolynomial.eval_normalize, DensePolynomial.eval_mul]
    exact congrArg Pair.im (values point)
  have tangent := PolynomialEdge.tangent_scale edge scaled factor partials scaledPartials
    partialsOriginal scaledPartialsOriginal realOriginal imaginaryOriginal parameter time
  dsimp only [turning]
  rewrite [values time, tangent]
  exact Differential.scale_radial positive _ _ nonzero _ _ factorNonzero

/-- Cross-cleared polynomial paths retain their actual signed affine turning pullback.

Equality is required only on one proper rational interval. Finite
coefficient extensionality identifies the two polynomial products, whose
original product and affine-substitution derivative rules retain both
radial terms. Nonzero original positions and clearing factors permit
cancellation at the selected time; the affine speed may have either sign.
-/
theorem turning_affine_of_cross_scaled_values (source target : PolynomialEdge)
    (sourceFactor targetFactor : DensePolynomial Rational)
    (sourcePartials targetPartials : VectorData (DensePolynomial Rational) 2)
    (sourceOriginal : sourcePartials = source.derivatives)
    (targetOriginal : targetPartials = target.derivatives)
    (parameter : Rational) (positive : 0 < parameter)
    (origin slope first last : Rational) (proper : first < last)
    (values : ∀ point : Rational, first < point → point < last →
      Pair.scale (targetFactor.eval point) (value target parameter point) =
        Pair.scale (sourceFactor.eval point) (value source parameter (origin + slope * point)))
    (time : Rational)
    (sourceNonzero : value source parameter (origin + slope * time) ≠ 0)
    (targetNonzero : value target parameter time ≠ 0)
    (sourceFactorNonzero : sourceFactor.eval time ≠ 0)
    (targetFactorNonzero : targetFactor.eval time ≠ 0) :
    turning target targetPartials parameter time =
      slope * turning source sourcePartials parameter (origin + slope * time) := by
  have realOriginal : (targetFactor * target.realPart).normalize =
      (sourceFactor * Substitution.Affine.subst source.realPart origin slope).normalize := by
    apply Extensionality.rational_normalized_eq_of_eval_eq_on_interval
      (DensePolynomial.normalize_normalize _) (DensePolynomial.normalize_normalize _) proper
    intro point lower upper
    rewrite [DensePolynomial.eval_normalize, DensePolynomial.eval_normalize,
      DensePolynomial.eval_mul, DensePolynomial.eval_mul, Substitution.Affine.subst_eval]
    exact congrArg Pair.re (values point lower upper)
  have imaginaryOriginal : (targetFactor * target.imagPart).normalize =
      (sourceFactor * Substitution.Affine.subst source.imagPart origin slope).normalize := by
    apply Extensionality.rational_normalized_eq_of_eval_eq_on_interval
      (DensePolynomial.normalize_normalize _) (DensePolynomial.normalize_normalize _) proper
    intro point lower upper
    rewrite [DensePolynomial.eval_normalize, DensePolynomial.eval_normalize,
      DensePolynomial.eval_mul, DensePolynomial.eval_mul, Substitution.Affine.subst_eval]
    exact congrArg Pair.im (values point lower upper)
  have productValue : Pair.scale (targetFactor.eval time) (value target parameter time) =
      Pair.scale (sourceFactor.eval time) (value source parameter (origin + slope * time)) := by
    apply Pair.ext
    · have actual := congrArg (fun polynomial : DensePolynomial Rational => polynomial.eval time) realOriginal
      rewrite [DensePolynomial.eval_normalize, DensePolynomial.eval_normalize,
        DensePolynomial.eval_mul, DensePolynomial.eval_mul, Substitution.Affine.subst_eval] at actual
      exact actual
    · have actual := congrArg (fun polynomial : DensePolynomial Rational => polynomial.eval time) imaginaryOriginal
      rewrite [DensePolynomial.eval_normalize, DensePolynomial.eval_normalize,
        DensePolynomial.eval_mul, DensePolynomial.eval_mul, Substitution.Affine.subst_eval] at actual
      exact actual
  have realDerivative := (Derivative.derivative_normalize (targetFactor * target.realPart)).symm.trans
    ((congrArg Derivative.derivative realOriginal).trans
      (Derivative.derivative_normalize
        (sourceFactor * Substitution.Affine.subst source.realPart origin slope)))
  have imaginaryDerivative := (Derivative.derivative_normalize (targetFactor * target.imagPart)).symm.trans
    ((congrArg Derivative.derivative imaginaryOriginal).trans
      (Derivative.derivative_normalize
        (sourceFactor * Substitution.Affine.subst source.imagPart origin slope)))
  have productTangent :
      Pair.scale (targetFactor.eval time) (PolynomialEdge.tangent targetPartials parameter time) +
          Pair.scale ((Derivative.derivative targetFactor).eval time) (value target parameter time) =
        Pair.scale (sourceFactor.eval time)
            (Pair.scale slope (PolynomialEdge.tangent sourcePartials parameter (origin + slope * time))) +
          Pair.scale ((Derivative.derivative sourceFactor).eval time)
            (value source parameter (origin + slope * time)) := by
    rewrite [PolynomialEdge.tangent_readback _ _ targetOriginal,
      PolynomialEdge.tangent_readback _ _ sourceOriginal]
    apply Pair.ext
    · dsimp only [Pair.scale, value]
      change _ + _ = _ + _
      exact (show targetFactor.eval time * (Derivative.derivative target.realPart).eval time +
        (Derivative.derivative targetFactor).eval time * target.realPart.eval time =
        (Derivative.derivative (targetFactor * target.realPart)).eval time by
          rewrite [Derivative.eval_derivative_mul]; ring1).trans
        ((congrArg (fun polynomial : DensePolynomial Rational => polynomial.eval time) realDerivative).trans (by
          rewrite [Derivative.eval_derivative_mul, Substitution.Affine.subst_eval,
            Substitution.Affine.derivative_eval]
          ring1))
    · dsimp only [Pair.scale, value]
      change _ + _ = _ + _
      exact (show targetFactor.eval time * (Derivative.derivative target.imagPart).eval time +
        (Derivative.derivative targetFactor).eval time * target.imagPart.eval time =
        (Derivative.derivative (targetFactor * target.imagPart)).eval time by
          rewrite [Derivative.eval_derivative_mul]; ring1).trans
        ((congrArg (fun polynomial : DensePolynomial Rational => polynomial.eval time) imaginaryDerivative).trans (by
          rewrite [Derivative.eval_derivative_mul, Substitution.Affine.subst_eval,
            Substitution.Affine.derivative_eval]
          ring1))
  have targetReading := Differential.scale_radial positive (value target parameter time)
    (PolynomialEdge.tangent targetPartials parameter time) targetNonzero
    (targetFactor.eval time) ((Derivative.derivative targetFactor).eval time) targetFactorNonzero
  have sourceReading := Differential.scale_radial positive (value source parameter (origin + slope * time))
    (Pair.scale slope (PolynomialEdge.tangent sourcePartials parameter (origin + slope * time))) sourceNonzero
    (sourceFactor.eval time) ((Derivative.derivative sourceFactor).eval time) sourceFactorNonzero
  rewrite [productValue, productTangent] at targetReading
  exact targetReading.symm.trans (sourceReading.trans (Differential.tangent_scale slope _ _))

/-- A constant nonzero quadratic multiplier preserves the turning coefficient of the supplied polynomial paths.

A whole value equation on one proper rational interval determines the
original polynomial first jets by finite coefficient extensionality.
The two supplied derivative banks and nonzero positions remain unchanged;
no scan, source programme or output comparison is constructed.
-/
theorem turning_constant_multiple_of_values (source target : PolynomialEdge)
    (sourcePartials targetPartials : VectorData (DensePolynomial Rational) 2)
    (sourceOriginal : sourcePartials = source.derivatives)
    (targetOriginal : targetPartials = target.derivatives)
    (parameter : Rational) (positive : 0 < parameter)
    (factor : Pair Rational parameter) (factorNonzero : factor ≠ 0)
    (first last : Rational) (proper : first < last)
    (values : ∀ point : Rational, first < point → point < last →
      value target parameter point = factor * value source parameter point)
    (time : Rational) (sourceNonzero : value source parameter time ≠ 0)
    (targetNonzero : value target parameter time ≠ 0) :
    turning target targetPartials parameter time = turning source sourcePartials parameter time := by
  let matrix : Purelib.LinearAlgebra.Coordinates2.Matrix Rational :=
    ⟨factor.re, -parameter * factor.im, factor.im, factor.re⟩
  let image := source.linearImage matrix
  have imageValue (point : Rational) : value image parameter point = factor * value source parameter point := by
    apply Pair.ext
    · change image.realPart.eval point = _
      rewrite [PolynomialEdge.linearImage_real]
      change factor.re * source.realPart.eval point + (-parameter * factor.im) * source.imagPart.eval point =
        factor.re * source.realPart.eval point - parameter * factor.im * source.imagPart.eval point
      ring1
    · change image.imagPart.eval point = _
      rewrite [PolynomialEdge.linearImage_imaginary]
      change factor.im * source.realPart.eval point + factor.re * source.imagPart.eval point =
        factor.re * source.imagPart.eval point + factor.im * source.realPart.eval point
      ring1
  have imageTangent : PolynomialEdge.tangent image.derivatives parameter time =
      factor * PolynomialEdge.tangent sourcePartials parameter time := by
    rewrite [PolynomialEdge.tangent_readback image _ rfl,
      PolynomialEdge.tangent_readback source _ sourceOriginal]
    apply Pair.ext
    · change (Derivative.derivative (source.linearImage matrix).realPart).eval time = _
      rewrite [PolynomialEdge.linearImage_original, Derivative.eval_derivative_add,
        Derivative.eval_derivative_scale, Derivative.eval_derivative_scale]
      change factor.re * (Derivative.derivative source.realPart).eval time +
          (-parameter * factor.im) * (Derivative.derivative source.imagPart).eval time =
        factor.re * (Derivative.derivative source.realPart).eval time -
          parameter * factor.im * (Derivative.derivative source.imagPart).eval time
      ring1
    · change (Derivative.derivative (source.linearImage matrix).imagPart).eval time = _
      rewrite [PolynomialEdge.linearImage_original, Derivative.eval_derivative_add,
        Derivative.eval_derivative_scale, Derivative.eval_derivative_scale]
      change factor.im * (Derivative.derivative source.realPart).eval time +
          factor.re * (Derivative.derivative source.imagPart).eval time =
        factor.re * (Derivative.derivative source.imagPart).eval time +
          factor.im * (Derivative.derivative source.realPart).eval time
      ring1
  have imageNonzero : value image parameter time ≠ 0 := by
    rewrite [imageValue]
    exact Pair.mul_ne_zero_of_pos_parameter positive factor _ factorNonzero sourceNonzero
  have affine := turning_affine_of_cross_scaled_values image target
    (DensePolynomial.constant 1) (DensePolynomial.constant 1) image.derivatives targetPartials
    rfl targetOriginal parameter positive 0 1 first last proper
    (fun point lower upper => by
      rewrite [zero_add, one_mul, values point lower upper, imageValue]
      rfl)
    time (by rewrite [zero_add, one_mul]; exact imageNonzero) targetNonzero
    (by rewrite [DensePolynomial.eval_constant]; decide)
    (by rewrite [DensePolynomial.eval_constant]; decide)
  rewrite [zero_add, one_mul, one_mul] at affine
  have multiplied := Differential.multiply positive factor (value source parameter time)
    (PolynomialEdge.tangent sourcePartials parameter time) factorNonzero sourceNonzero
  exact affine.trans ((congrArg₂ Differential.eta (imageValue time) imageTangent).trans multiplied)

/-- A genuine varying conjugate-axis product subtracts the two retained polynomial turning coefficients.

A whole value equation on one proper rational interval identifies the
original polynomial product tables by finite coefficient extensionality.
Their supplied first jets obey the actual product rule. Both original
nonzero factors retain the same positive quadratic parameter; no source,
scan, angle or output equality is assumed.
-/
theorem turning_conjugate_axis_of_values (axis source target : PolynomialEdge)
    (axisPartials sourcePartials targetPartials : VectorData (DensePolynomial Rational) 2)
    (axisOriginal : axisPartials = axis.derivatives)
    (sourceOriginal : sourcePartials = source.derivatives)
    (targetOriginal : targetPartials = target.derivatives)
    (parameter : Rational) (positive : 0 < parameter)
    (first last : Rational) (proper : first < last)
    (values : ∀ point : Rational, first < point → point < last →
      value target parameter point = (value axis parameter point).conjugate * value source parameter point)
    (time : Rational) (axisNonzero : value axis parameter time ≠ 0)
    (sourceNonzero : value source parameter time ≠ 0) :
    turning target targetPartials parameter time =
      turning source sourcePartials parameter time - turning axis axisPartials parameter time := by
  have realOriginal : target.realPart.normalize =
      (axis.realPart * source.realPart +
        DensePolynomial.scale parameter (axis.imagPart * source.imagPart)).normalize := by
    apply Extensionality.rational_normalized_eq_of_eval_eq_on_interval
      (DensePolynomial.normalize_normalize _) (DensePolynomial.normalize_normalize _) proper
    intro point lower upper
    rewrite [DensePolynomial.eval_normalize, DensePolynomial.eval_normalize,
      DensePolynomial.eval_add, DensePolynomial.eval_scale, DensePolynomial.eval_mul, DensePolynomial.eval_mul]
    have actual := congrArg Pair.re (values point lower upper)
    change target.realPart.eval point =
      axis.realPart.eval point * source.realPart.eval point -
        parameter * (-axis.imagPart.eval point) * source.imagPart.eval point at actual
    exact actual.trans (by ring1)
  have imaginaryOriginal : target.imagPart.normalize =
      (axis.realPart * source.imagPart - axis.imagPart * source.realPart).normalize := by
    apply Extensionality.rational_normalized_eq_of_eval_eq_on_interval
      (DensePolynomial.normalize_normalize _) (DensePolynomial.normalize_normalize _) proper
    intro point lower upper
    rewrite [DensePolynomial.eval_normalize, DensePolynomial.eval_normalize,
      DensePolynomial.eval_sub, DensePolynomial.eval_mul, DensePolynomial.eval_mul]
    have actual := congrArg Pair.im (values point lower upper)
    change target.imagPart.eval point =
      axis.realPart.eval point * source.imagPart.eval point +
        (-axis.imagPart.eval point) * source.realPart.eval point at actual
    exact actual.trans (by ring1)
  have productValue : value target parameter time =
      (value axis parameter time).conjugate * value source parameter time := by
    have realValue := congrArg (fun table : DensePolynomial Rational => table.eval time) realOriginal
    have imaginaryValue := congrArg (fun table : DensePolynomial Rational => table.eval time) imaginaryOriginal
    rewrite [DensePolynomial.eval_normalize, DensePolynomial.eval_normalize,
      DensePolynomial.eval_add, DensePolynomial.eval_scale,
      DensePolynomial.eval_mul, DensePolynomial.eval_mul] at realValue
    rewrite [DensePolynomial.eval_normalize, DensePolynomial.eval_normalize,
      DensePolynomial.eval_sub, DensePolynomial.eval_mul, DensePolynomial.eval_mul] at imaginaryValue
    apply Pair.ext
    · exact realValue.trans (by dsimp only [value, Pair.conjugate]; simp only [Pair.mul_re]; ring1)
    · exact imaginaryValue.trans (by dsimp only [value, Pair.conjugate]; simp only [Pair.mul_im]; ring1)
  have realDerivative := (Derivative.derivative_normalize target.realPart).symm.trans
    ((congrArg Derivative.derivative realOriginal).trans
      (Derivative.derivative_normalize
        (axis.realPart * source.realPart + DensePolynomial.scale parameter (axis.imagPart * source.imagPart))))
  have imaginaryDerivative := (Derivative.derivative_normalize target.imagPart).symm.trans
    ((congrArg Derivative.derivative imaginaryOriginal).trans
      (Derivative.derivative_normalize (axis.realPart * source.imagPart - axis.imagPart * source.realPart)))
  have productTangent : PolynomialEdge.tangent targetPartials parameter time =
      (PolynomialEdge.tangent axisPartials parameter time).conjugate * value source parameter time +
        (value axis parameter time).conjugate * PolynomialEdge.tangent sourcePartials parameter time := by
    rewrite [PolynomialEdge.tangent_readback target _ targetOriginal,
      PolynomialEdge.tangent_readback axis _ axisOriginal,
      PolynomialEdge.tangent_readback source _ sourceOriginal]
    apply Pair.ext
    · have actual := congrArg (fun table : DensePolynomial Rational => table.eval time) realDerivative
      rewrite [Derivative.eval_derivative_add, Derivative.eval_derivative_scale,
        Derivative.eval_derivative_mul, Derivative.eval_derivative_mul] at actual
      exact actual.trans (by
        dsimp only [value, Pair.conjugate]
        simp only [Pair.add_re, Pair.mul_re]
        ring1)
    · have actual := congrArg (fun table : DensePolynomial Rational => table.eval time) imaginaryDerivative
      rewrite [Derivative.eval_derivative_sub,
        Derivative.eval_derivative_mul, Derivative.eval_derivative_mul] at actual
      exact actual.trans (by
        dsimp only [value, Pair.conjugate]
        simp only [Pair.add_im, Pair.mul_im]
        ring1)
  exact (congrArg₂ Differential.eta productValue productTangent).trans
    (Differential.conjugate_axis positive (value axis parameter time) (value source parameter time)
      (PolynomialEdge.tangent axisPartials parameter time) (PolynomialEdge.tangent sourcePartials parameter time)
      axisNonzero sourceNonzero)

end Purelib.Geometry.Rational.Plane.Turn.Path
