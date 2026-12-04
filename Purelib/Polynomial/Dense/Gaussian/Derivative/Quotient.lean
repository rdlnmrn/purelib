module

public import Purelib.Polynomial.Dense.Gaussian.LinearFactor.Power
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Polynomial.Dense.Multiplication
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Data.Gaussian.Cast
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Simple poles and cleared rational derivatives

Finite root-power certificates distinguish a simple pole from every original
rational derivative, including unreduced numerator and denominator tables.
-/

public section

namespace Purelib.Polynomial.Dense.Gaussian.Derivative.Quotient

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.LinearFactor
open Purelib.Polynomial.Dense.Gaussian.Factorization.Identity
open Purelib.Algebra.Field (ExplicitField)

/-- A nonzero original polynomial value transports through pointwise equality of retained tables. -/
private theorem nonzero_of_eval_eq {first second : CoefficientPolynomial}
    (nonzero : second.isZero = false) (same : ∀ point : Canonical, first.eval point = second.eval point) :
    first.isZero = false := by
  let witness := NonzeroEvaluation.findNonzeroEvaluation second nonzero
  apply DensePolynomial.isZero_false_of_eval_ne (x := witness.point)
  rewrite [same witness.point]
  exact witness.valueNonzero

/-- Every finite power of the displayed monic linear factor is nonzero. -/
private theorem power_nonzero (root : Canonical) :
    (order : Nat) → (Power.power (linearFactor root) order).isZero = false
  | 0 => by
      change (DensePolynomial.constant (1 : Canonical)).isZero = false
      decide
  | order + 1 => DensePolynomial.isZero_mul_eq_false
      (power_nonzero root order) (linearFactor_isZero_false root)

/-- A positive finite linear-factor power vanishes at its original root. -/
private theorem power_eval_root (root : Canonical) (order : Nat) (positive : 0 < order) :
    (Power.power (linearFactor root) order).eval root = 0 := by
  cases order with
  | zero => exact (Nat.not_lt_zero _ positive).elim
  | succ order =>
      rw [Power.eval_power, linearFactor_eval, sub_self, pow_succ, mul_zero]

/-- The smaller displayed root power dominates a difference whose first coefficient is nonzero there. -/
private theorem power_sub_nonzero_of_lt (root : Canonical) (first second : CoefficientPolynomial)
    (left right : Nat) (less : left < right) (firstNonzero : first.eval root ≠ 0) :
    (Power.power (linearFactor root) left * first -
      Power.power (linearFactor root) right * second).isZero = false := by
  let tail := first - Power.power (linearFactor root) (right - left) * second
  have positive : 0 < right - left := by omega0
  have tailValue : tail.eval root = first.eval root := by
    change (first - Power.power (linearFactor root) (right - left) * second).eval root = _
    rewrite [DensePolynomial.eval_sub, DensePolynomial.eval_mul,
      power_eval_root root _ positive, zero_mul, Purelib.Data.Gaussian.Basic.sub_zero]
    exact Eq.refl _
  have tailReadingNonzero : tail.eval root ≠ 0 := fun zero => firstNonzero (tailValue.symm.trans zero)
  have tailNonzero := DensePolynomial.isZero_false_of_eval_ne tailReadingNonzero
  apply nonzero_of_eval_eq (DensePolynomial.isZero_mul_eq_false (power_nonzero root left) tailNonzero)
  intro point
  change (Power.power (linearFactor root) left * first -
    Power.power (linearFactor root) right * second).eval point =
      (Power.power (linearFactor root) left * tail).eval point
  rewrite [DensePolynomial.eval_sub, DensePolynomial.eval_mul, DensePolynomial.eval_mul,
    DensePolynomial.eval_mul]
  change _ = (Power.power (linearFactor root) left).eval point *
    (first - Power.power (linearFactor root) (right - left) * second).eval point
  rewrite [DensePolynomial.eval_sub, DensePolynomial.eval_mul,
    Power.eval_power, Power.eval_power, Power.eval_power]
  have exponents : left + (right - left) = right := by omega0
  have powers : (linearFactor root).eval point ^ right =
      (linearFactor root).eval point ^ left * (linearFactor root).eval point ^ (right - left) := by
    rw [← pow_add, exponents]
  rw [powers]
  generalize (linearFactor root).eval point ^ left = leftPower
  generalize (linearFactor root).eval point ^ (right - left) = tailPower
  ring1

/-- Clear a proposed rational primitive identity with the same supplied derivative tables.

The target numerator and denominator and the candidate numerator, denominator
and derivatives remain the original input tables in this ordered expression.
-/
@[expose] def residual (targetNumerator targetDenominator numerator denominator
    numeratorDerivative denominatorDerivative : CoefficientPolynomial) : CoefficientPolynomial :=
  targetDenominator * (numeratorDerivative * denominator - numerator * denominatorDerivative) -
    targetNumerator * (denominator * denominator)

/-- A simple displayed target pole excludes every supplied rational primitive.

The original target denominator has its retained linear factor and a quotient
nonzero at that root, and the original target numerator is nonzero there.
The candidate may have arbitrary common factors. Its supplied derivatives
are compared through the original maximal-root scans without reducing it.
-/
theorem residual_nonzero (targetNumerator targetDenominator numerator denominator
    numeratorDerivative denominatorDerivative : CoefficientPolynomial)
    (root : Canonical) (targetQuotient : CoefficientPolynomial)
    (targetFactor : ProductIdentity targetDenominator (linearFactor root) targetQuotient)
    (targetNumeratorNonzero : targetNumerator.eval root ≠ 0)
    (targetQuotientNonzero : targetQuotient.eval root ≠ 0)
    (denominatorNonzero : denominator.isZero = false)
    (numeratorDerivative_eq : numeratorDerivative = Dense.Derivative.derivative numerator)
    (denominatorDerivative_eq : denominatorDerivative = Dense.Derivative.derivative denominator) :
    (residual targetNumerator targetDenominator numerator denominator
      numeratorDerivative denominatorDerivative).isZero = false := by
  by_cases numeratorZero : numerator.isZero = true
  · have targetNonzero := DensePolynomial.isZero_false_of_eval_ne targetNumeratorNonzero
    have productNonzero := DensePolynomial.isZero_mul_eq_false targetNonzero
      (DensePolynomial.isZero_mul_eq_false denominatorNonzero denominatorNonzero)
    have negativeNonzero : (-(targetNumerator * (denominator * denominator))).isZero = false :=
      (DensePolynomial.isZero_neg _).trans productNonzero
    apply nonzero_of_eval_eq negativeNonzero
    intro point
    have numeratorValue := DensePolynomial.eval_eq_zero_of_isZero numeratorZero point
    have derivativeValue : numeratorDerivative.eval point = 0 := by
      rw [numeratorDerivative_eq, ← Dense.Derivative.derivative_normalize numerator,
        DensePolynomial.normalize_eq_zero_of_isZero numeratorZero, Power.eval_derivative_zero]
    change (targetDenominator * (numeratorDerivative * denominator - numerator * denominatorDerivative) -
      targetNumerator * (denominator * denominator)).eval point = _
    rw [DensePolynomial.eval_sub, DensePolynomial.eval_mul, DensePolynomial.eval_sub,
      DensePolynomial.eval_mul, DensePolynomial.eval_mul, DensePolynomial.eval_mul,
      DensePolynomial.eval_mul, DensePolynomial.eval_neg, DensePolynomial.eval_mul,
      DensePolynomial.eval_mul, numeratorValue, derivativeValue]
    ring1
  · have numeratorNonzero : numerator.isZero = false := by
      cases observed : numerator.isZero with
      | false => rfl
      | true => exact (numeratorZero observed).elim
    let left := RootPower.ofNonzero numerator root numeratorNonzero
    let right := RootPower.ofNonzero denominator root denominatorNonzero
    let coefficient := DensePolynomial.scale ((left.order : Canonical) - (right.order : Canonical))
        (left.quotient * right.quotient) + linearFactor root *
          (Dense.Derivative.derivative left.quotient * right.quotient -
            left.quotient * Dense.Derivative.derivative right.quotient)
    let first := targetQuotient * coefficient
    let second := targetNumerator * (right.quotient * right.quotient)
    let difference := Power.power (linearFactor root) (left.order + right.order) * first -
      Power.power (linearFactor root) (right.order + right.order) * second
    have secondNonzero : second.eval root ≠ 0 := by
      change (targetNumerator * (right.quotient * right.quotient)).eval root ≠ 0
      rw [DensePolynomial.eval_mul, DensePolynomial.eval_mul]
      exact ExplicitField.mul_ne_zero targetNumeratorNonzero
        (ExplicitField.mul_ne_zero right.quotient_nonzero right.quotient_nonzero)
    have coefficientValue : coefficient.eval root =
        ((left.order : Canonical) - (right.order : Canonical)) *
          (left.quotient.eval root * right.quotient.eval root) := by
      change (DensePolynomial.scale _ _ + linearFactor root * _).eval root = _
      rw [DensePolynomial.eval_add, DensePolynomial.eval_scale, DensePolynomial.eval_mul,
        DensePolynomial.eval_mul, linearFactor_eval, sub_self, zero_mul, add_zero]
    have firstNonzero (unequal : left.order ≠ right.order) : first.eval root ≠ 0 := by
      have castDifference : (left.order : Canonical) - (right.order : Canonical) ≠ 0 := by
        intro zero
        have same : (left.order : Canonical) = (right.order : Canonical) := by
          calc
            (left.order : Canonical) =
                ((left.order : Canonical) - (right.order : Canonical)) + (right.order : Canonical) := by ring1
            _ = (right.order : Canonical) := by rw [zero, zero_add]
        have real := congrArg Purelib.Data.Gaussian.Basic.re same
        change ((left.order : Canonical).re) = ((right.order : Canonical).re) at real
        rw [Purelib.Data.Gaussian.Cast.natCast_re, Purelib.Data.Gaussian.Cast.natCast_re] at real
        exact unequal (Purelib.Data.Rat.Fraction.Cast.Compatibility.natCast_injective_direct real)
      change (targetQuotient * coefficient).eval root ≠ 0
      rw [DensePolynomial.eval_mul, coefficientValue]
      exact ExplicitField.mul_ne_zero targetQuotientNonzero
        (ExplicitField.mul_ne_zero castDifference
          (ExplicitField.mul_ne_zero left.quotient_nonzero right.quotient_nonzero))
    have differenceNonzero : difference.isZero = false := by
      by_cases less : left.order < right.order
      · exact power_sub_nonzero_of_lt root first second _ _ (by omega0)
          (firstNonzero (Nat.ne_of_lt less))
      · by_cases greater : right.order < left.order
        · have reverseNonzero := power_sub_nonzero_of_lt root second first
            (right.order + right.order) (left.order + right.order) (by omega0) secondNonzero
          have negativeNonzero : (-(Power.power (linearFactor root) (right.order + right.order) * second -
              Power.power (linearFactor root) (left.order + right.order) * first)).isZero = false :=
            (DensePolynomial.isZero_neg _).trans reverseNonzero
          apply nonzero_of_eval_eq negativeNonzero
          intro point
          change (Power.power (linearFactor root) (left.order + right.order) * first -
            Power.power (linearFactor root) (right.order + right.order) * second).eval point = _
          rw [DensePolynomial.eval_sub, DensePolynomial.eval_neg, DensePolynomial.eval_sub]
          ring1
        · have equalOrder : left.order = right.order := by omega0
          have firstZero : first.eval root = 0 := by
            change (targetQuotient * coefficient).eval root = 0
            rw [DensePolynomial.eval_mul, coefficientValue, equalOrder, sub_self, zero_mul, mul_zero]
          have tailNonzero : (first - second).eval root ≠ 0 := by
            intro zero
            rw [DensePolynomial.eval_sub, firstZero] at zero
            apply secondNonzero
            calc
              second.eval root = -(0 - second.eval root) := by ring1
              _ = 0 := by rw [zero]; ring1
          apply nonzero_of_eval_eq (DensePolynomial.isZero_mul_eq_false
            (power_nonzero root (right.order + right.order))
            (DensePolynomial.isZero_false_of_eval_ne tailNonzero))
          intro point
          change (Power.power (linearFactor root) (left.order + right.order) * first -
            Power.power (linearFactor root) (right.order + right.order) * second).eval point =
              (Power.power (linearFactor root) (right.order + right.order) * (first - second)).eval point
          simp only [-eq_self, -iff_self, DensePolynomial.eval_sub, DensePolynomial.eval_mul]
          rw [equalOrder]
          ring1
    apply nonzero_of_eval_eq differenceNonzero
    intro point
    have leftDerivative := left.eval_derivative_mul point
    have rightDerivative := right.eval_derivative_mul point
    rw [← numeratorDerivative_eq] at leftDerivative
    rw [← denominatorDerivative_eq] at rightDerivative
    have targetValue := eval_factorization targetFactor point
    rw [linearFactor_eval] at targetValue
    change (targetDenominator * (numeratorDerivative * denominator - numerator * denominatorDerivative) -
      targetNumerator * (denominator * denominator)).eval point = _
    rw [DensePolynomial.eval_sub, DensePolynomial.eval_mul, DensePolynomial.eval_sub,
      DensePolynomial.eval_mul, DensePolynomial.eval_mul, DensePolynomial.eval_mul,
      DensePolynomial.eval_mul, targetValue]
    calc
      _ = targetQuotient.eval point *
          (((point - root) * numeratorDerivative.eval point) * denominator.eval point -
            numerator.eval point * ((point - root) * denominatorDerivative.eval point)) -
          targetNumerator.eval point * (denominator.eval point * denominator.eval point) := by ring1
      _ = _ := by
        rw [leftDerivative, rightDerivative, left.eval point, right.eval point]
        change _ = (Power.power (linearFactor root) (left.order + right.order) * first -
          Power.power (linearFactor root) (right.order + right.order) * second).eval point
        dsimp only [first, second, coefficient]
        simp only [-eq_self, -iff_self, DensePolynomial.eval_sub, DensePolynomial.eval_mul,
          DensePolynomial.eval_add, DensePolynomial.eval_scale, Power.eval_power, linearFactor_eval]
        rw [pow_add, pow_add]
        generalize (point - root) ^ left.order = leftPower
        generalize (point - root) ^ right.order = rightPower
        ring1

end Purelib.Polynomial.Dense.Gaussian.Derivative.Quotient
