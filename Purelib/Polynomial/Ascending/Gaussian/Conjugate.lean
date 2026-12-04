module

public import Purelib.Polynomial.Ascending.Gaussian.Integral
import Purelib.Data.Gaussian.Conjugate.Arithmetic
import Purelib.Data.Gaussian.Cast
import Purelib.Algebra.Field.ExplicitField

/-!
# Conjugation of original ascending Gaussian polynomials

The original coefficient list is conjugated in its retained order. Finite
Horner evaluation and the same degree-weighted antiderivative commute with
this operation, including their original endpoint integral readings.
-/

public section

namespace Purelib.Polynomial.Ascending.Gaussian.Conjugate

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Algebra.Field

/-- Conjugate every coefficient in the same original ascending table. -/
def polynomial (source : CoefficientPolynomial) : CoefficientPolynomial :=
  ⟨source.coefficients.map Canonical.conj⟩

/-- Conjugation commutes with the finite ascending Horner fold at conjugate inputs. -/
private theorem evalCoefficients (coefficients : List Canonical) (point : Canonical) :
    Evaluation.evalCoeffs (coefficients.map Canonical.conj) point =
      Canonical.conj (Evaluation.evalCoeffs coefficients (Canonical.conj point)) := by
  induction coefficients with
  | nil => rfl
  | cons head tail retained =>
    rewrite [List.map_cons, Evaluation.evalCoeffs_cons, Evaluation.evalCoeffs_cons,
      retained, Canonical.conj_add, Canonical.conj_mul, Canonical.conj_conj]
    rfl

/-- The conjugated original table evaluates as the conjugate value at the conjugate parameter. -/
theorem eval (source : CoefficientPolynomial) (point : Canonical) :
    Evaluation.eval (polynomial source) point =
      Canonical.conj (Evaluation.eval source (Canonical.conj point)) :=
  evalCoefficients source.coefficients point

/-- The original natural degree divisor is fixed by coordinate conjugation. -/
private theorem conjugateDegree (degree : Nat) : Canonical.conj (degree : Canonical) = (degree : Canonical) := by
  apply Basic.ext
  · rfl
  · change -((degree : Canonical)).im = ((degree : Canonical)).im
    rewrite [Cast.natCast_im]
    rfl

/-- Conjugating the original finite integral coefficients preserves every positive degree divisor. -/
private theorem integrateCoefficients (degree : Nat) (coefficients : List Canonical) :
    Antiderivative.antiderivativeCoefficients degree (coefficients.map Canonical.conj) =
      (Antiderivative.antiderivativeCoefficients degree coefficients).map Canonical.conj := by
  induction coefficients generalizing degree with
  | nil => rfl
  | cons head tail retained =>
    have headConj : head.conj / ((degree + 1 : Nat) : Canonical) =
        (head / ((degree + 1 : Nat) : Canonical)).conj := by
      rewrite [ExplicitField.div_eq_mul_inv, ExplicitField.div_eq_mul_inv,
        Canonical.conj_mul, Canonical.conj_inv, conjugateDegree]
      rfl
    exact congrArg₂ List.cons headConj (retained (degree + 1))

/-- The same zero-constant finite antiderivative commutes with coefficient conjugation. -/
theorem antiderivative (source : CoefficientPolynomial) :
    Antiderivative.antiderivative (polynomial source) = polynomial (Antiderivative.antiderivative source) := by
  change (⟨0 :: Antiderivative.antiderivativeCoefficients 0 (source.coefficients.map Canonical.conj)⟩ :
    CoefficientPolynomial) = ⟨(0 :: Antiderivative.antiderivativeCoefficients 0 source.coefficients).map
      Canonical.conj⟩
  rewrite [integrateCoefficients]
  rfl

/-- The actual endpoint integral of the conjugated table is the conjugate original integral at conjugate endpoints. -/
theorem integral (source : CoefficientPolynomial) (start finish : Canonical) :
    Integral.definiteIntegral (polynomial source) start finish =
      Canonical.conj (Integral.definiteIntegral source (Canonical.conj start) (Canonical.conj finish)) := by
  dsimp only [Integral.definiteIntegral]
  rewrite [antiderivative, eval, eval, Canonical.conj_sub]
  rfl

end Purelib.Polynomial.Ascending.Gaussian.Conjugate
