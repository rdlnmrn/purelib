module

public import Purelib.Polynomial.Dense.Gaussian.Path.Bounds.Basic
public import Purelib.Polynomial.Dense.GCD
public import Purelib.Polynomial.Dense.Rational.Map.Gaussian
import Purelib.Polynomial.Dense.Gaussian.Extensionality
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Data.Gaussian.Cast
import Purelib.Data.Gaussian.Constants
import Purelib.Tactic.Ring

/-! # The common coordinate factor of an affine Gaussian polynomial

The exact Euclidean cofactors for the real and imaginary coefficients
combine to reconstruct the original Gaussian affine polynomial. A finite
coefficient comparison transfers the real-axis identity to all Gaussian
evaluations, including evaluations used by retained algebraic roots.
-/

public section

namespace Purelib.Polynomial.Dense.Gaussian.Path.Bounds.Basic.Data

open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Map.Gaussian (gaussianPolynomial eval_gaussianPolynomial)

variable {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial}
  {origin direction : Canonical} {span : Interval.Bounds}
  {data : Data polynomial origin direction span}

/-- Combine the two actual coordinate quotients into the cofactor of the same affine polynomial. -/
def commonCofactor (common : GCD.BezoutResult data.realPolynomial data.imagPolynomial) :
    Basic.CanonicalCoefficients.CoefficientPolynomial :=
  gaussianPolynomial common.pFactor + DensePolynomial.scale Constants.imaginaryUnit (gaussianPolynomial common.qFactor)

/-- The embedded coordinate gcd and combined cofactor reconstruct the actual affine polynomial.

Finite normalized Gaussian coefficient extensionality applies to the
real-axis calculation. Thus the factor identity also holds on the whole
Gaussian carrier used by algebraic root certificates.
-/
theorem commonFactor_eval (common : GCD.BezoutResult data.realPolynomial data.imagPolynomial)
    (point : Canonical) :
    data.parameterPolynomial.eval point =
      (gaussianPolynomial common.gcd).eval point * (commonCofactor common).eval point := by
  let embedded := gaussianPolynomial common.gcd
  let cofactor := commonCofactor common
  have tables : data.parameterPolynomial.normalize = (embedded * cofactor).normalize := by
    apply Extensionality.gaussian_normalized_eq_of_real_eval_eq
      (DensePolynomial.normalize_normalize _) (DensePolynomial.normalize_normalize _)
    intro real
    change data.parameterPolynomial.normalize.eval (Cast.Path.ofCoordinate real) =
      (embedded * cofactor).normalize.eval (Cast.Path.ofCoordinate real)
    rewrite [DensePolynomial.eval_normalize, DensePolynomial.eval_normalize, DensePolynomial.eval_mul]
    change data.value real = embedded.eval (Cast.Path.ofCoordinate real) * cofactor.eval (Cast.Path.ofCoordinate real)
    have evaluated : cofactor.eval (Cast.Path.ofCoordinate real) =
        Cast.Path.ofCoordinate (common.pFactor.eval real) +
          Constants.imaginaryUnit * Cast.Path.ofCoordinate (common.qFactor.eval real) := by
      unfold cofactor commonCofactor
      rewrite [DensePolynomial.eval_add, DensePolynomial.eval_scale]
      exact congrArg₂ (fun a b : Canonical => a + Constants.imaginaryUnit * b)
        (eval_gaussianPolynomial _ _) (eval_gaussianPolynomial _ _)
    rewrite [evaluated, show embedded.eval (Cast.Path.ofCoordinate real) =
      Cast.Path.ofCoordinate (common.gcd.eval real) from eval_gaussianPolynomial _ _]
    apply Basic.ext
    · rewrite [← data.real_eval real, common.pIdentity real]
      simp only [Basic.mul_re, Basic.mul_im, Basic.add_re, Basic.add_im,
        Cast.ofCoordinate_re, Cast.ofCoordinate_im]
      change _ = common.gcd.eval real *
        (common.pFactor.eval real + (0 * common.qFactor.eval real - 1 * 0)) -
          0 * (0 + (0 * 0 + 1 * common.qFactor.eval real))
      ring1
    · rewrite [← data.imag_eval real, common.qIdentity real]
      simp only [Basic.mul_re, Basic.mul_im, Basic.add_re, Basic.add_im,
        Cast.ofCoordinate_re, Cast.ofCoordinate_im]
      change _ = common.gcd.eval real *
        (0 + (0 * 0 + 1 * common.qFactor.eval real)) +
          0 * (common.pFactor.eval real + (0 * common.qFactor.eval real - 1 * 0))
      ring1
  calc
    _ = data.parameterPolynomial.normalize.eval point := (DensePolynomial.eval_normalize _ _).symm
    _ = (embedded * cofactor).normalize.eval point := congrArg (fun value => value.eval point) tables
    _ = (embedded * cofactor).eval point := DensePolynomial.eval_normalize _ _
    _ = _ := DensePolynomial.eval_mul _ _ _

end Purelib.Polynomial.Dense.Gaussian.Path.Bounds.Basic.Data

end
