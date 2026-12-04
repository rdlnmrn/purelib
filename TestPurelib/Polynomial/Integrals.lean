module

import Purelib.Polynomial.Ascending.Rational.Integral.Substitution
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Field

/-!
# Original polynomial FTC and substitution regressions

A supplied primitive retains its nonzero constant and padded coefficient
table. A non-affine square map pulls back an actual integrand through its
computed tangent; its signed endpoint law also covers a noninjective path.
-/

namespace TestPurelib.Polynomial.Integrals

open Purelib.Polynomial.Ascending.Rational
open Purelib.Polynomial.Ascending.Rational.Basic (CoefficientPolynomial)
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)

/-- The original primitive retains its nonzero constant and displayed terminal zero coefficient. -/
private def primitive : CoefficientPolynomial := ⟨[7, 3, 0, 2, 0]⟩

/-- Every original pair of endpoints obeys the exact derivative endpoint law for that same supplied primitive. -/
theorem original_primitive (start finish : Canonical) :
    Integral.definiteIntegral (Derivative.derivative primitive) start finish =
      GaussianEvaluation.eval primitive finish - GaussianEvaluation.eval primitive start :=
  Integral.definiteIntegral_derivative primitive start finish

/-- The original integrand retains its actual linear coefficient table. -/
private def integrand : CoefficientPolynomial := ⟨[1, 2]⟩

/-- The original substitution is the actual non-affine square map. -/
private def square : CoefficientPolynomial := ⟨[0, 0, 1]⟩

/-- Compute the original differential pullback once from the retained integrand and original map. -/
private def pulled := Integral.pullback integrand square

/-- The actual pulled integrand uses the original square-map tangent at every original point. -/
theorem original_tangent (point : Canonical) : GaussianEvaluation.eval pulled point =
    GaussianEvaluation.eval (Derivative.derivative square) point *
      GaussianEvaluation.eval integrand (GaussianEvaluation.eval square point) :=
  Integral.pullback_eval integrand square point

/-- The original ordered endpoints map from minus one and two to one and four. -/
theorem original_endpoint_values : GaussianEvaluation.eval square ⟨-1, 0⟩ = (1 : Canonical) ∧
    GaussianEvaluation.eval square ⟨2, 0⟩ = (4 : Canonical) := by
  constructor <;> apply Gaussian.Basic.ext <;> decide

/-- Exact non-affine substitution consumes the same retained map and its actual mapped ordered endpoints. -/
theorem original_substitution : Integral.definiteIntegral pulled ⟨-1, 0⟩ ⟨2, 0⟩ =
    Integral.definiteIntegral integrand (GaussianEvaluation.eval square ⟨-1, 0⟩)
      (GaussianEvaluation.eval square ⟨2, 0⟩) :=
  Integral.definiteIntegral_pullback integrand square _ _

/-- The exact original pullback integral has rational value eighteen and zero imaginary coordinate. -/
theorem original_exact_value : Integral.definiteIntegral pulled ⟨-1, 0⟩ ⟨2, 0⟩ = (18 : Canonical) := by
  rewrite [original_substitution, original_endpoint_values.1, original_endpoint_values.2]
  apply Gaussian.Basic.ext <;> decide

/-- Reversing the actual original parameter interval retains the negative endpoint difference. -/
theorem original_reversed_value : Integral.definiteIntegral pulled ⟨2, 0⟩ ⟨-1, 0⟩ = (-18 : Canonical) := by
  rewrite [Integral.definiteIntegral_reverse, original_exact_value]
  rfl

/-- The noninjective square path has identical mapped endpoints and exact zero pullback integral. -/
theorem original_noninjective_path : Integral.definiteIntegral pulled ⟨-1, 0⟩ ⟨1, 0⟩ = (0 : Canonical) := by
  change Integral.definiteIntegral (Integral.pullback integrand square) ⟨-1, 0⟩ ⟨1, 0⟩ = 0
  rewrite [Integral.definiteIntegral_pullback integrand square]
  apply Gaussian.Basic.ext <;> decide

/-- The padded original constant table remains a distinct nominal coefficient owner. -/
private def padded : CoefficientPolynomial := ⟨[1, 0, 0]⟩

/-- The same original trailing zeros have exact zero-padded coefficient agreement with the singleton table. -/
private theorem padded_coefficients : Coefficientwise.CoefficientwiseEqual padded (Basic.constant 1) := by
  intro degree
  cases degree with
  | zero => rfl
  | succ degree =>
      cases degree with
      | zero => rfl
      | succ degree =>
          cases degree with
          | zero => rfl
          | succ degree => rfl

/-- Exact integration uses original coefficient agreement without identifying the distinct nominal table owners. -/
theorem original_padded_integral (start finish : Canonical) :
    Integral.definiteIntegral padded start finish = Integral.definiteIntegral (Basic.constant 1) start finish :=
  Integral.definiteIntegral_coefficientwise padded_coefficients start finish

/-- Exact integration by parts consumes the actual square-map derivative and original linear factor. -/
theorem original_partial_integration :
    Integral.definiteIntegral (Basic.mul Basic.indeterminate (Derivative.derivative square)) ⟨-1, 0⟩ ⟨2, 0⟩ =
      GaussianEvaluation.eval Basic.indeterminate ⟨2, 0⟩ * GaussianEvaluation.eval square ⟨2, 0⟩ -
        GaussianEvaluation.eval Basic.indeterminate ⟨-1, 0⟩ * GaussianEvaluation.eval square ⟨-1, 0⟩ -
          Integral.definiteIntegral (Basic.mul (Derivative.derivative Basic.indeterminate) square) ⟨-1, 0⟩ ⟨2, 0⟩ :=
  Integral.definiteIntegral_parts Basic.indeterminate square _ _

/-- The actual finite integration-by-parts client has exact rational value six. -/
theorem original_parts_value :
    Integral.definiteIntegral (Basic.mul Basic.indeterminate (Derivative.derivative square)) ⟨-1, 0⟩ ⟨2, 0⟩ =
      (6 : Canonical) := by
  rewrite [original_partial_integration]
  apply Gaussian.Basic.ext <;> decide

end TestPurelib.Polynomial.Integrals
