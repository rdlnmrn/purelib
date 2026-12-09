module

public import Purelib.Polynomial.Dense.Gaussian.Degree
public import Purelib.Polynomial.Dense.Gaussian.GCD
import Purelib.Algebra.Field.ExplicitField
import Purelib.Data.Gaussian.Basic
import Purelib.Polynomial.Dense.Basic
public import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Gaussian.Basic

import Purelib.Tactic.Ring
import Purelib.Data.Gaussian.Field
meta import Purelib.Elab.ConstructiveInjectivity

open Purelib.Polynomial.Dense.Basic (DensePolynomial)

open Purelib.Data

open Purelib.Polynomial

section
/-!
# Exact roots of finite dense linear polynomials

Degree-one polynomials over the explicit Gaussian field have an exact
Gaussian-rational root.  The construction below inspects only the normalized
two-element coefficient list and carries its evaluation certificate.
-/

@[expose] public section

namespace Purelib.Polynomial.Dense.Gaussian.Roots.Linear

set_option genInjectivity false in
/-- Finite coefficient data and the exact rational root of a degree-one
dense polynomial. -/
structure RootData (p :
  Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial) where
  /-- The nonzero leading coefficient in the normalized linear table. -/ leading : Gaussian.Basic.Canonical
  /-- The constant coefficient in the normalized linear table. -/ trailing : Gaussian.Basic.Canonical
  /-- The normalized polynomial has exactly the two retained coefficients. -/ normalizedCoeffs : p.normalize.coeffs =
    [leading, trailing]
  /-- The retained leading coefficient is nonzero. -/ leadingNonzero : leading ≠ 0
  /-- The computed exact Gaussian rational root. -/ point : Gaussian.Basic.Canonical
  /-- The root is minus the constant coefficient times the inverse leading coefficient. -/ point_eq : point = -(trailing
    * leading⁻¹)
  /-- The original polynomial vanishes at the retained point. -/ root : p.eval point = 0

constructive_injectivity RootData

/-- Compute the exact root from the normalized two-coefficient list. -/
def rootData {p :
  Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial} (degree :
  p.natDegree = 1) :
    RootData p := open Purelib.Algebra.Field in by
  have positive : 0 < p.natDegree := by
    rw [degree]
    decide
  have nonzero := Dense.Gaussian.Degree.Linear.isZero_false_of_natDegree_pos positive
  have count := DensePolynomial.natDegree_add_one_eq_degreeCount nonzero
  rw [degree] at count
  cases coefficients : p.normalize.coeffs with
  | nil =>
      change 1 + 1 = p.normalize.coeffs.length at count
      rw [coefficients] at count
      simp only [List.length_nil] at count
      exact False.elim ((by decide : (2 : Nat) ≠ 0) count)
  | cons leading tail =>
      cases tail with
      | nil =>
          change 1 + 1 = p.normalize.coeffs.length at count
          rw [coefficients] at count
          simp only [List.length_cons, List.length_nil] at count
          exact False.elim ((by decide : (2 : Nat) ≠ 1) count)
      | cons trailing rest =>
        cases rest with
        | nil =>
          have leadingNonzero : leading ≠ 0 := by
            have canonical := DensePolynomial.leadingCoeff_ne_zero nonzero
            change p.normalize.coeffs.headD 0 ≠ 0 at canonical
            rw [coefficients] at canonical
            simpa only [List.headD_cons] using canonical
          let point := -(trailing * leading⁻¹)
          have root : p.eval point = 0 := by
            rw [← DensePolynomial.eval_normalize p point]
            change DensePolynomial.evalCoeffs point p.normalize.coeffs = 0
            rw [coefficients]
            simp only [DensePolynomial.evalCoeffs, List.foldl_cons, List.foldl_nil,
              zero_mul, zero_add]
            dsimp only [point]
            have cancel : leading * leading⁻¹ = 1 :=
              ExplicitField.mul_inv_cancel leading leadingNonzero
            calc
              leading * -(trailing * leading⁻¹) + trailing =
                  -(leading * (trailing * leading⁻¹)) + trailing := by
                    rw [mul_neg]
              _ = -((leading * leading⁻¹) * trailing) + trailing := by
                    rw [Gaussian.Basic.mul_assoc,
                      Gaussian.Basic.mul_comm trailing,
                      ← Gaussian.Basic.mul_assoc]
              _ = -(1 * trailing) + trailing := by rw [cancel]
              _ = 0 := by
                rw [one_mul, neg_add_cancel]
          exact
            { leading := leading
              trailing := trailing
              normalizedCoeffs := coefficients
              leadingNonzero := leadingNonzero
              point := point
              point_eq := rfl
              root := root }
        | cons next remaining =>
          change 1 + 1 = p.normalize.coeffs.length at count
          have strict : 2 < p.normalize.coeffs.length := by
            rw [coefficients]
            simp only [List.length_cons]
            exact Nat.succ_lt_succ
              (Nat.succ_lt_succ (Nat.zero_lt_succ remaining.length))
          exact False.elim ((Nat.ne_of_lt strict) count)

/-- A degree-one polynomial evaluates as its original leading coefficient times displacement from any exact root.

The original normalized two-coefficient record supplies the same leading and
constant scalars. The supplied exact root cancels their constant evaluation;
no replacement root or coefficient table is selected.
-/
theorem eval_eq_leading_mul_sub {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial}
    (degree : polynomial.natDegree = 1) (root : Gaussian.Basic.Canonical)
    (zero : polynomial.eval root = 0) (point : Gaussian.Basic.Canonical) :
    polynomial.eval point = polynomial.leadingCoeff * (point - root) := by
  let data := rootData degree
  have evaluation (input : Gaussian.Basic.Canonical) :
      polynomial.eval input = data.leading * input + data.trailing := by
    rw [← DensePolynomial.eval_normalize polynomial input]
    change DensePolynomial.evalCoeffs input polynomial.normalize.coeffs = _
    rw [data.normalizedCoeffs]
    change (0 * input + data.leading) * input + data.trailing = _
    ring1
  have leading : polynomial.leadingCoeff = data.leading := by
    change polynomial.normalize.coeffs.headD 0 = data.leading
    rw [data.normalizedCoeffs]
    rfl
  calc
    polynomial.eval point = data.leading * point + data.trailing := evaluation point
    _ = data.leading * (point - root) + (data.leading * root + data.trailing) := by ring1
    _ = data.leading * (point - root) := by rw [← evaluation root, zero]; ring1
    _ = polynomial.leadingCoeff * (point - root) := congrArg (fun coefficient => coefficient * (point - root))
      leading.symm

end Purelib.Polynomial.Dense.Gaussian.Roots.Linear

end

public section

namespace Purelib.Polynomial.Dense.Gaussian.Roots.Linear.RootData

open Purelib.Data
open Purelib.Polynomial.Dense
open Purelib.Algebra.Field

variable {polynomial : Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}

/-- The original linear polynomial evaluates by the same retained leading and trailing coefficients. -/
theorem eval_eq (data : RootData polynomial) (point : Data.Gaussian.Basic.Canonical) :
    polynomial.eval point = data.leading * point + data.trailing := by
  rw [← Basic.DensePolynomial.eval_normalize polynomial point]
  change Basic.DensePolynomial.evalCoeffs point polynomial.normalize.coeffs = _
  rw [data.normalizedCoeffs]
  simp only [Basic.DensePolynomial.evalCoeffs, List.foldl_cons, List.foldl_nil, zero_mul, zero_add,
    -eq_self, -iff_self]
  rfl

/-- Compute the affine inverse displacement from one retained source center and actual target value. -/
@[expose] def inverseAt (data : RootData polynomial) (center target : Data.Gaussian.Basic.Canonical) :
    Data.Gaussian.Basic.Canonical := center + target * data.leading⁻¹

/-- The affine inverse based at an actual original root has the displayed original polynomial value. -/
theorem eval_inverseAt (data : RootData polynomial) (center : Data.Gaussian.Basic.Canonical)
    (centerRoot : polynomial.eval center = 0) (target : Data.Gaussian.Basic.Canonical) :
    polynomial.eval (data.inverseAt center target) = target := by
  have centerEquation : data.leading * center + data.trailing = 0 := (data.eval_eq center).symm.trans centerRoot
  rw [data.eval_eq]
  unfold inverseAt
  calc
    data.leading * (center + target * data.leading⁻¹) + data.trailing =
        (data.leading * center + data.trailing) + (data.leading * data.leading⁻¹) * target := by ring1
    _ = target := by
      rw [centerEquation, ExplicitField.mul_inv_cancel data.leading data.leadingNonzero, one_mul, zero_add]

/-- The zero target returns the exact retained center without selecting another linear root. -/
theorem inverseAt_zero (data : RootData polynomial) (center : Data.Gaussian.Basic.Canonical) :
    data.inverseAt center 0 = center := by
  unfold inverseAt
  rw [zero_mul, add_zero]

/-- The actual automatic derivative of the original linear polynomial is its retained nonzero leading coefficient. -/
theorem derivative_eval (data : RootData polynomial) (point : Data.Gaussian.Basic.Canonical) :
    (GCD.derivative polynomial).eval point = data.leading := by
  change (Derivative.derivative polynomial).eval point = data.leading
  rw [← Derivative.derivative_normalize polynomial, Derivative.eval_derivative, data.normalizedCoeffs]
  simp only [Derivative.evalDerivativeCoeffs, List.foldl_cons, List.foldl_nil, Derivative.evalDerivativeStep,
    zero_mul, zero_add, -eq_self, -iff_self]
  rfl

end Purelib.Polynomial.Dense.Gaussian.Roots.Linear.RootData
