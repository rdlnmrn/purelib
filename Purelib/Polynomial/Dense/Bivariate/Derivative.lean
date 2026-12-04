module
import Purelib.Polynomial.Dense.Derivative.Leading

public import Purelib.Polynomial.Dense.Bivariate.Specialization
public import Purelib.Polynomial.Dense.Derivative
import Purelib.Data.List.Map
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Tactic.Ring

/-! # Partial derivatives of a finite bivariate coefficient table -/

public section

namespace Purelib.Polynomial.Dense.Bivariate.Derivative

open Purelib.Algebra.Field (ExplicitField)
open Purelib.Data.List.Map (length_map)
open Purelib.Polynomial.Dense.Basic (DensePolynomial CoefficientPolynomial)
open Purelib.Polynomial.Dense.Bivariate.Basic (DenseBivariate)

variable {K : Type*} [ExplicitField K] [DecidableEq K]

/-- Differentiate each original inner coefficient while preserving its outer position.

The finite descending outer coefficient spine is retained, including slots
where the coefficient derivative is zero.
-/
@[expose] def inner (p : DenseBivariate K) : DenseBivariate K :=
  ⟨p.coeffs.map Dense.Derivative.derivative⟩

/-- The inner derivative commutes with evaluation at a fixed outer point.

The ordinary univariate derivative refers to the actual inner section
computed on the same original outer Horner coefficients.
-/
theorem eval_inner (p : DenseBivariate K) (outer parameter : K) :
    Basic.eval (inner p) outer parameter =
      (Dense.Derivative.derivative (Specialization.atOuter outer p)).eval parameter := by
  have fold (coefficients : List (CoefficientPolynomial K)) (initial : CoefficientPolynomial K) :
      (Dense.Derivative.derivative (coefficients.foldl
        (fun value coefficient => DensePolynomial.scale outer value + coefficient) initial)).eval parameter =
      (coefficients.map Dense.Derivative.derivative).foldl
        (fun (value : K) coefficient => value * outer + coefficient.eval parameter)
        ((Dense.Derivative.derivative initial).eval parameter) := by
    induction coefficients generalizing initial with
    | nil => rfl
    | cons coefficient remaining ih =>
        simp only [List.foldl_cons, List.map_cons]
        rewrite [ih, Dense.Derivative.eval_derivative_add, Dense.Derivative.eval_derivative_scale, mul_comm outer]
        rfl
  have reading := fold p.coeffs 0
  rewrite [Dense.Derivative.derivative_zero] at reading
  exact reading.symm

/-- Weight the original nonconstant outer coefficients by their actual degrees. -/
@[expose] def outerCoefficients : List (CoefficientPolynomial K) → List (CoefficientPolynomial K)
  | [] => []
  | coefficient :: remaining =>
      if remaining.isEmpty then [] else DensePolynomial.scale (remaining.length : K) coefficient ::
        outerCoefficients remaining

/-- The outer derivative coefficient list removes just its constant slot. -/
private theorem outerCoefficients_length :
    ∀ (coefficients : List (CoefficientPolynomial K)),
      (outerCoefficients coefficients).length = coefficients.length - 1
  | [] => rfl
  | [_] => rfl
  | coefficient :: next :: remaining => by
      change (outerCoefficients (next :: remaining)).length + 1 = remaining.length + 1
      rewrite [outerCoefficients_length (next :: remaining)]
      rfl

/-- Differentiate the original descending outer table while retaining the inner coefficient polynomials.

Each original nonconstant coefficient is scaled by its outer degree. Its
inner variable, table position and parameter specialization remain associated
with the same original coefficient.
-/
@[expose] def outer (p : DenseBivariate K) : DenseBivariate K := ⟨outerCoefficients p.coeffs⟩

/-- The derivative's exact outer table length is one less, with an empty table remaining empty. -/
theorem outer_coeffs_length (p : DenseBivariate K) : (outer p).coeffs.length = p.coeffs.length - 1 :=
  outerCoefficients_length p.coeffs

/-- The outer derivative of a single constant outer coefficient has an empty coefficient list. -/
theorem outer_coeffs_singleton (coefficient : CoefficientPolynomial K) :
    (outer ⟨[coefficient]⟩).coeffs = [] := by
  rfl

/-- The outer derivative of a multi-term table scales its leading coefficient by its degree. -/
theorem outer_coeffs_cons_cons (coefficient next : CoefficientPolynomial K)
    (remaining : List (CoefficientPolynomial K)) :
    (outer ⟨coefficient :: next :: remaining⟩).coeffs =
      DensePolynomial.scale ((remaining.length + 1 : Nat) : K) coefficient ::
        (outer ⟨next :: remaining⟩).coeffs := by
  rfl

/-- The weighted outer coefficients evaluate to the original finite derivative after specialization. -/
private theorem eval_outerCoefficients (point parameter : K) :
    ∀ (coefficients : List (CoefficientPolynomial K)),
      DensePolynomial.evalCoeffs point ((outerCoefficients coefficients).map (fun c => c.eval parameter)) =
        (Dense.Derivative.evalDerivativeCoeffs point (coefficients.map (fun c => c.eval parameter))).2
  | [] => rfl
  | [coefficient] => by
      change (0 : K) = (Dense.Derivative.evalDerivativeCoeffs point [coefficient.eval parameter]).2
      rewrite [Dense.Derivative.evalDerivativeCoeffs_cons]
      change (0 : K) = coefficient.eval parameter * 0 + 0
      ring1
  | coefficient :: next :: remaining => by
      let tail := next :: remaining
      change DensePolynomial.evalCoeffs point
          ((DensePolynomial.scale (tail.length : K) coefficient).eval parameter ::
            (outerCoefficients tail).map (fun c => c.eval parameter)) =
        (Dense.Derivative.evalDerivativeCoeffs point
          (coefficient.eval parameter :: tail.map (fun c => c.eval parameter))).2
      rewrite [DensePolynomial.evalCoeffs_cons_expansion, length_map, outerCoefficients_length,
        DensePolynomial.eval_scale, eval_outerCoefficients point parameter tail,
        Dense.Derivative.evalDerivativeCoeffs_cons,
        length_map]
      change ((remaining.length + 1 : Nat) : K) * coefficient.eval parameter * point ^ remaining.length +
          (Dense.Derivative.evalDerivativeCoeffs point (tail.map (fun c => c.eval parameter))).2 =
        coefficient.eval parameter * (((remaining.length + 1 : Nat) : K) * point ^ remaining.length) +
          (Dense.Derivative.evalDerivativeCoeffs point (tail.map (fun c => c.eval parameter))).2
      ring1

/-- The outer derivative commutes with specializing the parameter in the original coefficient table. -/
theorem eval_outer (p : DenseBivariate K) (point parameter : K) :
    Basic.eval (outer p) point parameter =
      (Dense.Derivative.derivative (Specialization.atInner parameter p)).eval point := by
  rewrite [← Specialization.eval_atInner, Dense.Derivative.eval_derivative]
  exact eval_outerCoefficients point parameter p.coeffs

end Purelib.Polynomial.Dense.Bivariate.Derivative

end
