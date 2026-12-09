module
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Interval.Basic
import Purelib.Data.Rat.Sign.Jump
import Purelib.Polynomial.Dense.Derivative
import Purelib.Polynomial.Dense.Rational.Basic
import Purelib.Polynomial.Dense.Rational.Bezout.Basic
public import Purelib.Polynomial.Dense.Rational.CauchyIndex.Events.Resolution.Basic
import Purelib.Polynomial.Dense.Rational.CauchyIndex.Events.Signs.Neutral
import Purelib.Polynomial.Dense.Rational.CauchyIndex.Reduced
import Purelib.Polynomial.Dense.Rational.Pair.Reduction
public import Purelib.RootIsolation.Sturm.Count.Basic
import Purelib.RootIsolation.Sturm.Count.Squarefree
public import Purelib.RootIsolation.Sturm.Orientation.Basic

import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Polynomial.Dense.Evaluation

open Purelib.Polynomial.Dense.Rational

open Purelib.Data.Rat

open Purelib

open Purelib.Polynomial

open Purelib.RootIsolation

section
public section

/-!
# Finite Taylor orientation for coordinate polynomials

A coordinate polynomial is embedded coefficientwise into the existing
Gaussian-polynomial Taylor program.  Restricting that finite program to the
degenerate real box over a rational interval gives a square-root-free Taylor
bound for the original coordinate polynomial.  The intended consumer is the
squarefree Sturm-event classifier: a displayed rational zero in a sufficiently
small cell has an oriented endpoint crossing, without a root set, an ordered
completion, or a mean-value theorem.
-/

namespace Purelib.RootIsolation.Sturm.Orientation.Event

/-- A displayed rational root in a squarefree, Taylor-resolved cell determines the
exact doubled Sturm event: endpoint roots contribute one and interior roots
contribute two, without appealing to a global root-counting theorem. -/
theorem sturmRootCount2_eq_of_root
    (p : Basic.CoordinatePolynomial)
    (squarefree : Bezout.Basic.CoprimeCertificate p
      (Dense.Derivative.derivative p))
    {root interval : Interval.Bounds}
    (refines : interval.Refines root)
    (proper : interval.lower < interval.upper)
    (widthSmall : interval.upper - interval.lower <
      Basic.rootOrientationWidth p squarefree root)
    (resolution : CauchyIndex.Events.Resolution.Basic.CauchyEventResolution
      (Pair.Reduction.reducedNumerator
        (Dense.Derivative.derivative p) p)
      (Pair.Reduction.reducedDenominator
        (Dense.Derivative.derivative p) p)
      interval)
    (parameter : Fraction.Rational) (parameterInside : interval.Contains parameter)
    (rootZero : p.eval parameter = 0) :
    Count.Basic.sturmRootCount2 p interval.lower interval.upper =
      if parameter = interval.lower ∨ parameter = interval.upper then 1 else 2 := by
  let numerator := Pair.Reduction.reducedNumerator
    (Dense.Derivative.derivative p) p
  let denominator := Pair.Reduction.reducedDenominator
    (Dense.Derivative.derivative p) p
  have denominatorRoot : denominator.eval parameter = 0 := by
    by_cases denominatorZero : denominator.eval parameter = 0
    · exact denominatorZero
    · have originalNonzero :=
        Count.Squarefree.denominator_eval_ne_zero_of_reduced_of_coprime
            squarefree (by
              simpa only [denominator] using denominatorZero)
      exact (originalNonzero rootZero).elim
  cases resolution with
  | neutral denominatorStable _chain =>
      have impossible := denominatorStable.eval_ne_zero parameterInside
      exact (impossible (by simpa only [denominator] using denominatorRoot)).elim
  | numerator numeratorStable tail =>
      have orientation := Basic.rootEndpointOrientation p squarefree refines proper
        widthSmall parameter parameterInside rootZero
      have countFormula :
          Count.Basic.sturmRootCount2 p
              interval.lower interval.upper =
            (Sign.Jump.signJump
                (denominator.eval interval.lower)
                (numerator.eval interval.lower) : Int) -
              Sign.Jump.signJump
                (denominator.eval interval.upper)
                (numerator.eval interval.upper) := by
        unfold Count.Basic.sturmRootCount2
          CauchyIndex.Reduced.reducedCauchyIndex2
        exact CauchyIndex.Events.Signs.Neutral.cauchyIndex2_eq_firstJumps_of_neutralTail
            numeratorStable.polynomial_nonzero tail
      rcases orientation.lower with lowerRoot | lowerNegative
      · rcases orientation.upper with upperRoot | upperPositive
        · rw [lowerRoot, upperRoot] at proper
          exact (lt_irrefl parameter proper).elim
        · have lowerDenominator : denominator.eval interval.lower = 0 := by
            rw [lowerRoot]
            exact denominatorRoot
          have lowerNumerator : numerator.eval interval.lower ≠ 0 :=
            numeratorStable.eval_ne_zero ⟨le_rfl, interval.valid⟩
          have lowerJump : Sign.Jump.signJump
              (denominator.eval interval.lower)
              (numerator.eval interval.lower) = 1 := by
            rw [lowerDenominator]
            exact Sign.Jump.signJump_zero_of_ne lowerNumerator
          have reducedPositive :=
            Pair.Reduction.reduced_product_pos_of_original
              (numerator := Dense.Derivative.derivative p) (denominator := p)
              (by simpa only [Fraction.Field.mul_comm] using upperPositive)
          have upperJump : Sign.Jump.signJump
              (denominator.eval interval.upper)
              (numerator.eval interval.upper) = 0 :=
            Sign.Jump.signJump_eq_zero_of_mul_pos (by
              simpa only [numerator, denominator,
                Fraction.Field.mul_comm] using reducedPositive)
          rw [lowerJump, upperJump] at countFormula
          rw [ite_eq_left (Or.inl lowerRoot.symm)]
          exact countFormula
      · rcases orientation.upper with upperRoot | upperPositive
        · have upperDenominator : denominator.eval interval.upper = 0 := by
            rw [upperRoot]
            exact denominatorRoot
          have upperNumerator : numerator.eval interval.upper ≠ 0 :=
            numeratorStable.eval_ne_zero ⟨interval.valid, le_rfl⟩
          have reducedNegative :=
            Pair.Reduction.reduced_product_neg_of_original
              (numerator := Dense.Derivative.derivative p) (denominator := p)
              (by simpa only [Fraction.Field.mul_comm] using lowerNegative)
          have lowerJump : Sign.Jump.signJump
              (denominator.eval interval.lower)
              (numerator.eval interval.lower) = 2 :=
            Sign.Jump.signJump_eq_two_of_mul_neg (by
              simpa only [numerator, denominator,
                Fraction.Field.mul_comm] using reducedNegative)
          have upperJump : Sign.Jump.signJump
              (denominator.eval interval.upper)
              (numerator.eval interval.upper) = 1 := by
            rw [upperDenominator]
            exact Sign.Jump.signJump_zero_of_ne upperNumerator
          rw [lowerJump, upperJump] at countFormula
          rw [ite_eq_left (Or.inr upperRoot.symm)]
          exact countFormula
        · have reducedNegative :=
            Pair.Reduction.reduced_product_neg_of_original
              (numerator := Dense.Derivative.derivative p) (denominator := p)
              (by simpa only [Fraction.Field.mul_comm] using lowerNegative)
          have reducedPositive :=
            Pair.Reduction.reduced_product_pos_of_original
              (numerator := Dense.Derivative.derivative p) (denominator := p)
              (by simpa only [Fraction.Field.mul_comm] using upperPositive)
          have lowerJump : Sign.Jump.signJump
              (denominator.eval interval.lower)
              (numerator.eval interval.lower) = 2 :=
            Sign.Jump.signJump_eq_two_of_mul_neg (by
              simpa only [numerator, denominator,
                Fraction.Field.mul_comm] using reducedNegative)
          have upperJump : Sign.Jump.signJump
              (denominator.eval interval.upper)
              (numerator.eval interval.upper) = 0 :=
            Sign.Jump.signJump_eq_zero_of_mul_pos (by
              simpa only [numerator, denominator,
                Fraction.Field.mul_comm] using reducedPositive)
          have notEndpoint : ¬ (parameter = interval.lower ∨ parameter = interval.upper) := by
            rintro (atLower | atUpper)
            · rw [← atLower, rootZero, zero_mul] at lowerNegative
              exact lt_irrefl 0 lowerNegative
            · rw [← atUpper, rootZero, zero_mul] at upperPositive
              exact lt_irrefl 0 upperPositive
          rw [lowerJump, upperJump] at countFormula
          rw [ite_eq_right notEndpoint]
          exact countFormula

/-- A displayed rational root in a squarefree, Taylor-resolved cell forces a
nonzero doubled Sturm event. -/
theorem sturmRootCount2_ne_zero_of_root
    (p : Basic.CoordinatePolynomial)
    (squarefree : Bezout.Basic.CoprimeCertificate p
      (Dense.Derivative.derivative p))
    {root interval : Interval.Bounds}
    (refines : interval.Refines root)
    (proper : interval.lower < interval.upper)
    (widthSmall : interval.upper - interval.lower <
      Basic.rootOrientationWidth p squarefree root)
    (resolution : CauchyIndex.Events.Resolution.Basic.CauchyEventResolution
      (Pair.Reduction.reducedNumerator
        (Dense.Derivative.derivative p) p)
      (Pair.Reduction.reducedDenominator
        (Dense.Derivative.derivative p) p)
      interval)
    (parameter : Fraction.Rational) (parameterInside : interval.Contains parameter)
    (rootZero : p.eval parameter = 0) :
    Count.Basic.sturmRootCount2 p
      interval.lower interval.upper ≠ 0 := by
  rw [sturmRootCount2_eq_of_root p squarefree refines proper widthSmall resolution parameter
    parameterInside rootZero]
  split
  · exact Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero 0)
  · exact Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero 1)

end Purelib.RootIsolation.Sturm.Orientation.Event

end
