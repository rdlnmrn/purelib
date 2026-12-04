module

public import Purelib.Polynomial.Dense.Gaussian.LinearFactor
public import Purelib.Polynomial.Dense.Gaussian.Factorization.Identity
public import Purelib.Polynomial.Dense.Power
public import Purelib.Polynomial.Dense.Division.Synthetic
public import Purelib.Data.List.DropWhile.Basic
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Retained powers of one Gaussian linear factor

The original finite synthetic-division scan removes the supplied root until
the retained quotient has nonzero evaluation there. The constructor caches
the accumulated linear-factor power and the exact final quotient.
-/

public section

namespace Purelib.Polynomial.Dense.Gaussian.LinearFactor

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Factorization.Identity
open Purelib.Polynomial.Dense.Division

set_option genInjectivity false in
/-- A retained maximal power of one displayed linear factor in the original polynomial.

The factor cache is a finite multiplication chain at the supplied root. Its
quotient has nonzero evaluation at that root, and the original polynomial
retains a zero-coefficient-difference product certificate.
-/
structure RootPower (polynomial : CoefficientPolynomial) (root : Canonical) where
  /-- The number of retained synthetic divisions at the original root. -/
  order : Nat
  /-- The accumulated finite linear-factor power, computed once. -/
  factor : CoefficientPolynomial
  /-- The factor cache is the indicated finite power of the original linear factor. -/
  factor_eq : factor = Power.power (linearFactor root) order
  /-- The final original synthetic quotient, retained without a second scan. -/
  quotient : CoefficientPolynomial
  /-- The final retained quotient no longer vanishes at the supplied root. -/
  quotient_nonzero : quotient.eval root ≠ 0
  /-- The original polynomial is the product of the same retained factor and quotient. -/
  identity : ProductIdentity polynomial factor quotient
  /-- The number of divisions is bounded by the original natural degree. -/
  order_le : order ≤ polynomial.natDegree

constructive_injectivity RootPower

namespace RootPower

/-- The original linear coefficient table has derivative one at every supplied point. -/
private theorem linearFactor_derivative_eval (root point : Canonical) :
    (Derivative.derivative (linearFactor root)).eval point = 1 := by
  rewrite [Derivative.eval_derivative]
  change (0 * point + 0) * point + (0 * point + 1) = 1
  ring1

/-- Collect the scalar product-rule terms around their same retained common factor. -/
private theorem collect_derivative (scale factor coefficient value tangent : Canonical) :
    coefficient * factor * value + scale * factor * tangent =
      factor * (coefficient * value + scale * tangent) := by ring1

/-- Compute the maximal root power within a supplied coefficient-count bound.

The bound certifies sufficient finite fuel for the original synthetic scan.
Each division retains its actual quotient, decreases that count and extends
the same accumulated factor cache by one original linear factor.
-/
@[expose] def ofBound : (fuel : Nat) → (polynomial : CoefficientPolynomial) →
    (root : Canonical) → polynomial.isZero = false → polynomial.degreeCount ≤ fuel →
    RootPower polynomial root
  | 0, polynomial, _, nonzero, bound => by
      have positive := DensePolynomial.degreeCount_pos_of_isZero_false nonzero
      exact (Nat.not_lt_of_ge bound positive).elim
  | fuel + 1, polynomial, root, nonzero, bound =>
      advance fuel polynomial root nonzero bound (fun quotient quotientNonzero quotientBound =>
        ofBound fuel quotient root quotientNonzero quotientBound)
where
  /-- Run the original synthetic division step and consume its retained quotient once. -/
  advance (fuel : Nat) (polynomial : CoefficientPolynomial) (root : Canonical)
      (nonzero : polynomial.isZero = false) (bound : polynomial.degreeCount ≤ fuel + 1)
      (recurse : (quotient : CoefficientPolynomial) → quotient.isZero = false →
        quotient.degreeCount ≤ fuel → RootPower quotient root) : RootPower polynomial root := by
    by_cases rootZero : polynomial.eval root = 0
    · match coefficientsEquation : polynomial.normalize.coeffs with
      | [] =>
          change polynomial.normalize.coeffs.isEmpty = false at nonzero
          rewrite [coefficientsEquation] at nonzero
          exact (Bool.noConfusion nonzero)
      | leading :: remaining =>
          have leadingNonzero : leading ≠ 0 := by
            have canonical := DensePolynomial.leadingCoeff_ne_zero nonzero
            change polynomial.normalize.coeffs.headD 0 ≠ 0 at canonical
            rewrite [coefficientsEquation] at canonical
            exact canonical
          match remaining with
          | [] =>
              have normalizedRootZero : polynomial.normalize.eval root = 0 := by
                rewrite [DensePolynomial.eval_normalize]
                exact rootZero
              change DensePolynomial.evalCoeffs root polynomial.normalize.coeffs = 0 at normalizedRootZero
              rewrite [coefficientsEquation] at normalizedRootZero
              simp only [DensePolynomial.evalCoeffs_cons, List.foldl_nil] at normalizedRootZero
              exact (leadingNonzero normalizedRootZero).elim
          | coefficient :: tail =>
              let division := Synthetic.syntheticAux root leading (coefficient :: tail)
              let quotient : CoefficientPolynomial := ⟨division.1⟩
              have divisionSpec := Synthetic.syntheticAux_spec root leading (coefficient :: tail)
              have quotientCoefficients : quotient.coeffs = leading ::
                  (Synthetic.syntheticAux root (leading * root + coefficient) tail).1 := rfl
              have quotientNonzero : quotient.isZero = false := by
                change quotient.normalize.coeffs.isEmpty = false
                rewrite [DensePolynomial.normalize_coeffs, quotientCoefficients,
                  DropWhile.cons_of_false (fun value : Canonical => decide (value = 0))
                    leading _ (decide_eq_false leadingNonzero)]
                exact Eq.refl _
              have quotientDegree : quotient.degreeCount = (coefficient :: tail).length := by
                calc
                  quotient.degreeCount = quotient.normalize.coeffs.length := rfl
                  _ = quotient.coeffs.length := by
                    rw [DensePolynomial.normalize_coeffs, quotientCoefficients,
                      DropWhile.cons_of_false _ leading _ (decide_eq_false leadingNonzero)]
                  _ = division.1.length := rfl
                  _ = (coefficient :: tail).length := divisionSpec.1
              have originalDegree : polynomial.degreeCount = (leading :: coefficient :: tail).length := by
                change polynomial.normalize.coeffs.length = _
                rewrite [coefficientsEquation]
                exact Eq.refl _
              have quotientBound : quotient.degreeCount ≤ fuel := by
                rw [originalDegree] at bound
                rw [quotientDegree]
                simp only [List.length_cons] at bound ⊢
                omega0
              have remainderZero : division.2 = 0 := by
                rw [divisionSpec.2.1, ← coefficientsEquation]
                change polynomial.normalize.eval root = 0
                rw [DensePolynomial.eval_normalize]
                exact rootZero
              let child := recurse quotient quotientNonzero quotientBound
              let factor := child.factor * linearFactor root
              have factorEquation : factor = Power.power (linearFactor root) (child.order + 1) := by
                change child.factor * linearFactor root = _
                rw [child.factor_eq]
                exact Eq.refl _
              have identity : ProductIdentity polynomial factor child.quotient := by
                apply factorizationOfCandidateEvals
                intro point _
                have divided := divisionSpec.2.2 point
                rw [← coefficientsEquation] at divided
                change polynomial.normalize.eval point =
                  (point - root) * quotient.eval point + division.2 at divided
                rw [DensePolynomial.eval_normalize, remainderZero, add_zero] at divided
                rw [divided, eval_factorization child.identity point]
                change (point - root) * (child.factor.eval point * child.quotient.eval point) =
                  (child.factor * linearFactor root).eval point * child.quotient.eval point
                rw [DensePolynomial.eval_mul, linearFactor_eval]
                rw [Purelib.Data.Gaussian.Basic.mul_comm (child.factor.eval point) (point - root),
                  Purelib.Data.Gaussian.Basic.mul_assoc]
              have orderBound : child.order + 1 ≤ polynomial.natDegree := by
                have quotientCount := DensePolynomial.natDegree_add_one_eq_degreeCount quotientNonzero
                have originalCount := DensePolynomial.natDegree_add_one_eq_degreeCount nonzero
                rw [quotientDegree] at quotientCount
                rw [originalDegree] at originalCount
                have successorDegree : quotient.natDegree + 1 = polynomial.natDegree :=
                  Nat.succ.inj ((congrArg Nat.succ quotientCount).trans originalCount.symm)
                exact (Nat.succ_le_succ child.order_le).trans_eq successorDegree
              exact ⟨child.order + 1, factor, factorEquation, child.quotient,
                child.quotient_nonzero, identity, orderBound⟩
    · let factor : CoefficientPolynomial := DensePolynomial.constant 1
      have identity : ProductIdentity polynomial factor polynomial := by
        apply factorizationOfCandidateEvals
        intro point _
        change polynomial.eval point = (DensePolynomial.constant 1).eval point * polynomial.eval point
        rewrite [DensePolynomial.eval_constant, one_mul]
        exact Eq.refl _
      exact ⟨0, factor, rfl, polynomial, rootZero, identity, Nat.zero_le _⟩

/-- Compute the maximal displayed root power using the original coefficient-list length.

The bounded constructor consumes the original polynomial and root directly;
the returned factor and quotient are its retained scan outputs. The raw list
length supplies fuel without running a separate normalization scan first.
-/
@[expose] def ofNonzero (polynomial : CoefficientPolynomial) (root : Canonical)
    (nonzero : polynomial.isZero = false) : RootPower polynomial root :=
  ofBound polynomial.coeffs.length polynomial root nonzero (by
    change polynomial.normalize.coeffs.length ≤ polynomial.coeffs.length
    rw [DensePolynomial.normalize_coeffs]
    exact DropWhile.length_le _ _)

/-- Read the original polynomial through its same retained factor and quotient. -/
theorem eval {polynomial : CoefficientPolynomial} {root : Canonical}
    (data : RootPower polynomial root) (point : Canonical) :
    polynomial.eval point = (point - root) ^ data.order * data.quotient.eval point := by
  rewrite [eval_factorization data.identity point, data.factor_eq, Power.eval_power, linearFactor_eval]
  exact Eq.refl _

/-- The derivative of the original polynomial reads back through its retained maximal root power.

Multiplication by the same linear factor avoids a predecessor exponent. The
formula therefore holds at the root and at order zero as well as elsewhere.
-/
theorem eval_derivative_mul {polynomial : CoefficientPolynomial} {root : Canonical}
    (data : RootPower polynomial root) (point : Canonical) :
    (point - root) * (Derivative.derivative polynomial).eval point =
      (point - root) ^ data.order * ((data.order : Canonical) * data.quotient.eval point +
        (point - root) * (Derivative.derivative data.quotient).eval point) := by
  have derivativeReading := eval_derivative_factorization data.identity point
  change (Derivative.derivative polynomial).eval point =
    (Derivative.derivative (data.factor * data.quotient)).eval point at derivativeReading
  rw [Derivative.eval_derivative_mul] at derivativeReading
  have factorReading := Power.eval_derivative_power_mul (linearFactor root) data.order point
  rw [linearFactor_eval, linearFactor_derivative_eval, mul_one] at factorReading
  rw [← data.factor_eq] at factorReading
  have factorValue : data.factor.eval point = (point - root) ^ data.order := by
    rw [data.factor_eq, Power.eval_power, linearFactor_eval]
  calc
    _ = ((Derivative.derivative data.factor).eval point * (point - root)) * data.quotient.eval point +
        (point - root) * data.factor.eval point * (Derivative.derivative data.quotient).eval point := by
      rw [derivativeReading]
      ring1
    _ = _ := by
      rw [factorReading, factorValue]
      exact collect_derivative _ _ _ _ _

end RootPower

end Purelib.Polynomial.Dense.Gaussian.LinearFactor
