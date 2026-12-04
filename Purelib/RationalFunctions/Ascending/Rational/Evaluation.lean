module
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Gaussian.Cast
import Purelib.Data.Rat.Fraction.Field
import Purelib.Polynomial.Ascending.Rational.Derivative
public import Purelib.Polynomial.Ascending.Rational.GaussianEvaluation
public import Purelib.Polynomial.Ascending.Rational.Secant
public import Purelib.RationalFunctions.Ascending.Rational.Basic

open Purelib.Polynomial.Ascending.Rational

open Purelib.Data.Gaussian.Basic (Canonical)

section
@[expose] public section

/-!
# Finite divided differences and limit-free algebraic calculus

The derivative in this module is obtained by constructing a secant kernel
before putting its two displayed arguments equal.  No quotient by `x-y`,
limit, infinitesimal, or completed function graph is used.  Ordinary finite
polynomials, signed powers, and finite Laurent term lists are all evaluated by
structural recursion.
-/

namespace Purelib.RationalFunctions.Ascending.Rational.Basic
namespace RationalPolynomial

open Purelib.Data
open Purelib.Polynomial
open Purelib.RationalFunctions
open Purelib.Polynomial.Ascending.Rational.Evaluation (scalarEval)
/-- The original denominator evaluation is nonzero at this same Gaussian point. -/
def Defined (expression : RationalPolynomial) (point : Canonical) : Prop :=
  GaussianEvaluation.eval expression.denominator point ≠ 0

/-- Original denominator nonzeroness has executable scalar decidability. -/
instance (expression : RationalPolynomial) (point : Canonical) : Decidable (expression.Defined point) :=
  inferInstanceAs (Decidable (GaussianEvaluation.eval expression.denominator point ≠ 0))

/-- Evaluate the ascending numerator and denominator and take their Gaussian field quotient.

This uses the total field division operation; cancellation identities separately require denominator nonzeroness. -/
def eval (expression :
  RationalPolynomial) (x : Canonical) : Canonical :=
  GaussianEvaluation.eval expression.numerator x /
    GaussianEvaluation.eval expression.denominator x

/-- A nonzero actual scalar denominator certifies the same original quotient's real-axis domain. -/
theorem defined_scalar (expression : RationalPolynomial) (time : Rat.Fraction.Rational)
    (nonzero : scalarEval time expression.denominator ≠ 0) :
    expression.Defined ⟨time, 0⟩ := by
  intro zero
  have actual := (GaussianEvaluation.eval_scalar time expression.denominator).symm.trans zero
  exact nonzero (congrArg Canonical.re actual)

/-- Reading the original quotient on its genuine real-axis domain gives the quotient of its same scalar tables. -/
theorem eval_scalar (expression : RationalPolynomial) (time : Rat.Fraction.Rational)
    (nonzero : scalarEval time expression.denominator ≠ 0) :
    expression.eval ⟨time, 0⟩ =
      ⟨scalarEval time expression.numerator /
        scalarEval time expression.denominator, 0⟩ := by
  dsimp only [eval]
  have numerator : GaussianEvaluation.eval expression.numerator ⟨time, 0⟩ =
      ⟨scalarEval time expression.numerator, 0⟩ :=
    GaussianEvaluation.eval_scalar time expression.numerator
  have denominator : GaussianEvaluation.eval expression.denominator ⟨time, 0⟩ =
      ⟨scalarEval time expression.denominator, 0⟩ :=
    GaussianEvaluation.eval_scalar time expression.denominator
  rewrite [numerator, denominator]
  exact (Gaussian.RationalEmbedding.coordinate_div _ _ nonzero).symm

/-- Compute the two-point rational secant kernel from the numerator and denominator polynomial kernels.

The numerator combines the two polynomial divided differences by the quotient rule. Its denominator is the product of
the denominator evaluations at the two supplied points. -/
def kernel (expression :
  RationalPolynomial) (x y : Canonical) : Canonical :=
  let numeratorY :=
    GaussianEvaluation.eval expression.numerator y
  let denominatorX :=
    GaussianEvaluation.eval expression.denominator x
  let denominatorY :=
    GaussianEvaluation.eval expression.denominator y
  (Secant.polynomialKernel expression.numerator x y * denominatorY -
      numeratorY * Secant.polynomialKernel expression.denominator x y) /
    (denominatorX * denominatorY)

/-- Evaluate the formal quotient-rule expression at one Gaussian point.

The numerator combines the evaluated formal derivatives, and the denominator is the square of the evaluated denominator.
The expression uses total Gaussian division. -/
def derivativeEval (expression :
  RationalPolynomial) (x : Canonical) :
    Canonical :=
  let numerator :=
    GaussianEvaluation.eval expression.numerator x
  let denominator :=
    GaussianEvaluation.eval expression.denominator x
  let numeratorDerivative :=
    GaussianEvaluation.eval
      (Derivative.derivative expression.numerator) x
  let denominatorDerivative :=
    GaussianEvaluation.eval
      (Derivative.derivative expression.denominator) x
  (numeratorDerivative * denominator - numerator * denominatorDerivative) /
    (denominator * denominator)
end RationalPolynomial

end Purelib.RationalFunctions.Ascending.Rational.Basic

end

public section

namespace Purelib.RationalFunctions.Ascending.Rational.Basic.RationalPolynomial

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.RationalEmbedding.PolynomialEmbedding (coordinate)
open Purelib.Polynomial.Ascending.Rational
open Purelib.Polynomial.Ascending.Rational.Evaluation (scalarEval)

/-- The original formal quotient-rule Jacobian is real on its genuine real-parameter denominator domain.

The actual numerator, denominator and their original formal derivative
coefficient tables supply the four real evaluations. Their same retained
denominator pays the field cancellation; no derivative is inferred from
pointwise values and no map, derivative bank or source is reconstructed.
-/
theorem derivativeEval_real (expression : RationalPolynomial) (time : Rational)
    (defined : expression.Defined (⟨time, 0⟩ : Canonical)) :
    (expression.derivativeEval (⟨time, 0⟩ : Canonical)).im = 0 := by
  have scalar (polynomial : Basic.CoefficientPolynomial) :
      GaussianEvaluation.eval polynomial (⟨time, 0⟩ : Canonical) =
        coordinate (scalarEval time polynomial) := GaussianEvaluation.eval_scalar time polynomial
  have nonzero : scalarEval time expression.denominator ≠ 0 := by
    intro zero
    apply defined
    exact (scalar expression.denominator).trans (congrArg coordinate zero)
  have numerator : coordinate (scalarEval time (Derivative.derivative expression.numerator)) *
        coordinate (scalarEval time expression.denominator) -
      coordinate (scalarEval time expression.numerator) *
        coordinate (scalarEval time (Derivative.derivative expression.denominator)) =
      coordinate (scalarEval time (Derivative.derivative expression.numerator) *
        scalarEval time expression.denominator - scalarEval time expression.numerator *
          scalarEval time (Derivative.derivative expression.denominator)) := by
    rewrite [← Gaussian.RationalEmbedding.coordinate_mul, ← Gaussian.RationalEmbedding.coordinate_mul]
    exact (Gaussian.Cast.ofCoordinate_sub _ _).symm
  have denominator : coordinate (scalarEval time expression.denominator) *
      coordinate (scalarEval time expression.denominator) =
      coordinate (scalarEval time expression.denominator * scalarEval time expression.denominator) :=
    (Gaussian.RationalEmbedding.coordinate_mul _ _).symm
  dsimp only [derivativeEval]
  rewrite [scalar expression.numerator, scalar expression.denominator,
    scalar (Derivative.derivative expression.numerator), scalar (Derivative.derivative expression.denominator),
    numerator, denominator, ← Gaussian.RationalEmbedding.coordinate_div _ _
      (Rat.Fraction.Field.mul_ne_zero_direct nonzero nonzero)]
  rfl

end Purelib.RationalFunctions.Ascending.Rational.Basic.RationalPolynomial

end
