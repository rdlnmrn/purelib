module

public import Purelib.Data.Gaussian.Field
public import Purelib.Polynomial.Dense.Derivative
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Cast
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Polynomial.Dense.Derivative.Leading
import Purelib.Polynomial.Dense.Gaussian.Extensionality
import Purelib.Tactic.Ring

/-! # Exact differentiation by the original descending Gaussian coefficients -/

namespace Purelib.Polynomial.Dense.Gaussian.Derivative

open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Polynomial
open _root_.Purelib.Polynomial.Dense.Basic (DensePolynomial)
open _root_.Purelib.Polynomial.Dense.Basic.DensePolynomial
  (evalCoeffs evalCoeffs_cons_expansion eval_normalize normalize_zero normalize_add normalize_normalize)

/-- The real degree multiplier with its direct denominator-one representation. -/
private def degreeValue (degree : Nat) : Canonical := ⟨Fraction.Cast.fromInt (Int.ofNat degree), 0⟩

/-- The direct representation is the original Gaussian natural cast. -/
private theorem degreeValue_eq (degree : Nat) : degreeValue degree = (degree : Canonical) := by
  apply Basic.ext
  · change Fraction.Cast.fromInt (Int.ofNat degree) = (degree : Canonical).re
    rw [Cast.natCast_re, Int.ofNat_eq_natCast, Fraction.Cast.natCast_eq_fromInt]
  · exact (Cast.natCast_im degree).symm

/-- Scale every nonconstant coefficient by its actual descending degree. -/
private def weightedCoeffs : Nat → List Canonical → List Canonical
  | 0, _ => []
  | _ + 1, [] => []
  | degree + 1, coefficient :: remaining =>
    degreeValue (degree + 1) * coefficient :: weightedCoeffs degree remaining

/-- The coefficientwise derivative removes one constant position, with empty input remaining empty. -/
private theorem weightedLength : ∀ (coefficients : List Canonical),
    (weightedCoeffs (coefficients.length - 1) coefficients).length = coefficients.length - 1
  | [] => rfl
  | [_] => rfl
  | _ :: next :: remaining => congrArg Nat.succ (weightedLength (next :: remaining))

/-- The weighted original coefficient list evaluates to the existing scalar derivative Horner field. -/
private theorem evalWeighted (point : Canonical) : ∀ (coefficients : List Canonical),
    evalCoeffs point (weightedCoeffs (coefficients.length - 1) coefficients) =
      (Dense.Derivative.evalDerivativeCoeffs point coefficients).2
  | [] => rfl
  | [coefficient] => by
    rw [Dense.Derivative.evalDerivativeCoeffs_cons]
    change (0 : Canonical) = coefficient * 0 + 0
    ring1
  | coefficient :: next :: remaining => by
    let tail := next :: remaining
    change evalCoeffs point
      (degreeValue tail.length * coefficient :: weightedCoeffs (tail.length - 1) tail) =
        (Dense.Derivative.evalDerivativeCoeffs point (coefficient :: tail)).2
    rw [evalCoeffs_cons_expansion, weightedLength tail, degreeValue_eq, evalWeighted point tail,
      Dense.Derivative.evalDerivativeCoeffs_cons point coefficient tail]
    have slope : Dense.Derivative.monomialSlope point tail.length =
        (tail.length : Canonical) * point ^ (tail.length - 1) := rfl
    rw [slope]
    ring1

/-- Every stage of the original derivative fold has normalized derivative coefficients. -/
private theorem derivative_normalized (polynomial : DensePolynomial Canonical) :
    (Dense.Derivative.derivative polynomial).normalize = Dense.Derivative.derivative polynomial := by
  have fold : ∀ (coefficients : List Canonical) (state : DensePolynomial Canonical × DensePolynomial Canonical),
      state.2.normalize = state.2 →
      ((coefficients.foldl Dense.Derivative.derivativeStep state).2).normalize =
        (coefficients.foldl Dense.Derivative.derivativeStep state).2 := by
    intro coefficients
    induction coefficients with
    | nil => intro state normalized; exact normalized
    | cons coefficient remaining ih =>
      intro state _
      exact ih (Dense.Derivative.derivativeStep state coefficient) (normalize_add _ _)
  exact fold polynomial.coeffs (0, 0) normalize_zero

/-- Differentiate by one weighted scan of the original descending coefficient list.

The actual degree decreases once per coefficient. Constant and leading zero
positions retain the ordinary derivative's normalized representation. -/
public def derivativeByCoefficients (polynomial : DensePolynomial Canonical) : DensePolynomial Canonical :=
  (⟨weightedCoeffs (polynomial.coeffs.length - 1) polynomial.coeffs⟩ : DensePolynomial Canonical).normalize

/-- The weighted scan returns exactly the existing normalized derivative. -/
public theorem derivativeByCoefficients_eq (polynomial : DensePolynomial Canonical) :
    derivativeByCoefficients polynomial = Dense.Derivative.derivative polynomial := by
  unfold derivativeByCoefficients
  apply Extensionality.gaussian_normalized_eq_of_eval_eq (normalize_normalize _) (derivative_normalized polynomial)
  intro point
  let raw : DensePolynomial Canonical := ⟨weightedCoeffs (polynomial.coeffs.length - 1) polynomial.coeffs⟩
  change raw.normalize.eval point = (Dense.Derivative.derivative polynomial).eval point
  rw [eval_normalize, Dense.Derivative.eval_derivative]
  exact evalWeighted point polynomial.coeffs

end Purelib.Polynomial.Dense.Gaussian.Derivative
