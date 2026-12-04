module

import Purelib.Polynomial.Dense.Gaussian.Derivative.Quotient
import Purelib.RationalFunctions.Curve.Canonical.Circle.Primitive
import Purelib.RationalFunctions.Curve.Differential
import Purelib.Tactic.Ring

/-!
# Original circle kernels exclude rational primitives

The original ascending circle integrand supplies both retained dense tables.
Its simple imaginary pole excludes every supplied original rational curve's
derivative, including candidates with unreduced common factors.
-/

namespace TestPurelib.RationalFunctions.CirclePrimitive

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian.LinearFactor
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.RationalFunctions.Ascending.Rational.Basic.RationalPolynomial

/-- Retain the original circle integrand's actual numerator coefficient conversion once. -/
private def numerator := Ascending.Gaussian.Dense.Evaluation.toDense
  (Ascending.Gaussian.RationalEmbedding.Basic.ofRational Circle.kernel.numerator)

/-- Retain the original same circle integrand's actual denominator coefficient conversion once. -/
private def denominator := Ascending.Gaussian.Dense.Evaluation.toDense
  (Ascending.Gaussian.RationalEmbedding.Basic.ofRational Circle.kernel.denominator)

/-- The original denominator retains its exact two displayed imaginary linear factors. -/
private theorem denominator_factor : Dense.Gaussian.Factorization.Identity.ProductIdentity denominator
    (linearFactor (⟨0, 1⟩ : Canonical)) (linearFactor (⟨0, -1⟩ : Canonical)) := by decide

/-- Every supplied original quotient derivative differs from the original circle kernel's cleared polynomial.

The statement consumes the supplied numerator and denominator derivative
caches directly; no normalization or cancellation replaces their parent.
-/
theorem original_circle_residual {curve : RationalCurve} (data : RationalCurve.Differential curve)
    (nonzero : curve.denominator.isZero = false) :
    (Dense.Gaussian.Derivative.Quotient.residual numerator denominator curve.numerator curve.denominator
      data.numeratorDerivative data.denominatorDerivative).isZero = false :=
  Dense.Gaussian.Derivative.Quotient.residual_nonzero _ _ _ _ _ _ (⟨0, 1⟩ : Canonical)
    (linearFactor (⟨0, -1⟩ : Canonical)) denominator_factor (by decide) (by decide)
    nonzero data.numeratorDerivative_eq data.denominatorDerivative_eq

/-- Retain the exact half of the same original circle numerator, representing one over one plus the square. -/
private def halfNumerator := DensePolynomial.scale (⟨1 / 2, 0⟩ : Canonical) numerator

/-- The same retained half-kernel tables read exactly one over one plus the original parameter square. -/
theorem original_half_kernel_tables (point : Canonical) :
    halfNumerator.eval point = 1 ∧ denominator.eval point = point * point + 1 := by
  constructor
  · have table : halfNumerator = DensePolynomial.constant 1 := by decide
    rw [table, DensePolynomial.eval_constant]
  · change ((0 * point + 1) * point + 0) * point + 1 = point * point + 1
    ring1

/-- The half-kernel's same original denominator still excludes every supplied rational primitive derivative. -/
theorem original_half_kernel_residual {curve : RationalCurve} (data : RationalCurve.Differential curve)
    (nonzero : curve.denominator.isZero = false) :
    (Dense.Gaussian.Derivative.Quotient.residual halfNumerator denominator curve.numerator curve.denominator
      data.numeratorDerivative data.denominatorDerivative).isZero = false :=
  Dense.Gaussian.Derivative.Quotient.residual_nonzero _ _ _ _ _ _ (⟨0, 1⟩ : Canonical)
    (linearFactor (⟨0, -1⟩ : Canonical)) denominator_factor (by decide) (by decide)
    nonzero data.numeratorDerivative_eq data.denominatorDerivative_eq

/-- The original candidate has a genuine denominator pole at the first intended interior probe. -/
private def candidate : RationalPolynomial := ⟨⟨[1]⟩, ⟨[-(1 / 7), 1]⟩⟩

/-- Cache the original candidate derivative and both original half-kernel cross products once. -/
private def computation := Primitive.Computation.ofCandidate Circle.halfKernel candidate

/-- The same original candidate has a nonzero denominator at the supplied initial point. -/
private theorem initial_domain : candidate.Defined 0 := by decide

/-- Compute an actual original half-kernel derivative failure inside the original unit interval. -/
private def failed := Circle.halfKernelCounterexample computation
  (show (0 : Rational) < 1 by decide) 0 initial_domain

/-- The actual original finite probe skips the candidate's pole and returns the next interior grid point. -/
theorem computed_parameter : failed.parameter = 2 / 7 := by decide

/-- The skipped original candidate parameter is outside its genuine denominator domain. -/
theorem original_pole : ¬candidate.Defined (Gaussian.Cast.Path.ofCoordinate (1 / 7)) := by decide

/-- The selected original parameter retains both actual original denominator certificates. -/
theorem computed_domains :
    Circle.halfKernel.Defined (Gaussian.Cast.Path.ofCoordinate failed.parameter) ∧
      candidate.Defined (Gaussian.Cast.Path.ofCoordinate failed.parameter) :=
  ⟨failed.integrandDefined, failed.candidateDefined⟩

/-- The actual failed derivative reading consumes the same original retained differentiated expression. -/
theorem retained_derivative :
    failed.derivative = computation.differentiated.eval
      (Gaussian.Cast.Path.ofCoordinate failed.parameter) := failed.derivative_eq

/-- The actual original derivative cache and integrand readings fail the proposed primitive equation. -/
theorem computed_failure : failed.derivative ≠ failed.value := failed.failure

/-- The original primitive checker cannot accept this same retained candidate computation. -/
theorem original_unaccepted : ¬(Primitive.prepareComputation computation).Accepted :=
  Primitive.Preparation.not_accepted_of_pole Circle.halfKernelPole _ 0 initial_domain

end TestPurelib.RationalFunctions.CirclePrimitive
