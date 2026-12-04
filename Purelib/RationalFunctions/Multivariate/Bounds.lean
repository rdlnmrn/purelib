module

public import Purelib.RationalFunctions.Multivariate.Basic
public import Purelib.Polynomial.Multivariate.Rational.Bounds
public import Purelib.Polynomial.Dense.Rational.Bounds.Quotient
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-!
# Retained finite secant bounds for original rational expressions

The same numerator and denominator coefficient tables supply original paired
Horner bounds. Their finite sparse soundness and actual squared denominator
floors derive the quotient difference through the shared original scalar
secant law, without a derivative or desired rational variation premise.
-/

public section

namespace Purelib.RationalFunctions.Multivariate.RationalFunction

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Polynomial.Bounds (Horner)
open Purelib.Polynomial.Dense.Rational.Bounds

/-- Genuine sparse coefficient caches and positive endpoint denominator floors bound the actual rational secant.

The two Horner objects are supplied unchanged with their original coefficient
fold equations. A true common squared coordinate displacement pays both raw
polynomial differences, and the same original scalar quotient law derives
the rational reading bound. Uniform box-domain certificates may supply the
two floors independently; this law constructs no global pole exclusion.
-/
theorem difference_sq_le {arity : Nat} (input : RationalFunction arity) (radius distance : Rational)
    (radiusNonnegative : 0 ≤ radius) (distanceNonnegative : 0 ≤ distance)
    (numeratorBounds denominatorBounds : Horner)
    (numeratorOriginal : numeratorBounds = Sparse.Bounds.bounds input.numerator radius)
    (denominatorOriginal : denominatorBounds = Sparse.Bounds.bounds input.denominator radius)
    (floor : Rational) (floorPositive : 0 < floor) (first last : Fin arity → Rational)
    (firstFloor : floor ≤ input.denominator.eval first ^ 2)
    (lastFloor : floor ≤ input.denominator.eval last ^ 2)
    (firstBounds : ∀ index, first index ^ 2 ≤ radius) (lastBounds : ∀ index, last index ^ 2 ≤ radius)
    (differences : ∀ index, (first index - last index) ^ 2 ≤ distance) :
    (input.eval first - input.eval last) ^ 2 ≤
      Quotient.differenceBound numeratorBounds denominatorBounds floor * distance := by
  have numeratorValue := Sparse.Bounds.value_sq_le input.numerator radius radiusNonnegative last lastBounds
  have denominatorValue := Sparse.Bounds.value_sq_le input.denominator radius radiusNonnegative last lastBounds
  have numeratorDifference := Sparse.Bounds.difference_sq_le input.numerator radius distance radiusNonnegative
    distanceNonnegative first last firstBounds lastBounds differences
  have denominatorDifference := Sparse.Bounds.difference_sq_le input.denominator radius distance radiusNonnegative
    distanceNonnegative first last firstBounds lastBounds differences
  rewrite [← numeratorOriginal] at numeratorValue numeratorDifference
  rewrite [← denominatorOriginal] at denominatorValue denominatorDifference
  exact Quotient.difference_sq_le_of_bounds (input.numerator.eval first) (input.denominator.eval first)
    (input.numerator.eval last) (input.denominator.eval last) distance numeratorBounds denominatorBounds floor
    floorPositive firstFloor lastFloor numeratorValue denominatorValue numeratorDifference denominatorDifference

/-- Actual denominator factors at least one give the same floor for their retained product. -/
private theorem product_one_le (first last : Rational) (firstLower : 1 ≤ first) (lastLower : 1 ≤ last) :
    1 ≤ first * last := by
  have paid := Purelib.Data.Rat.Fraction.Order.Arithmetic.mul_le_mul_direct firstLower lastLower
    (by decide : (0 : Rational) ≤ 1) ((by decide : (0 : Rational) ≤ 1).trans firstLower)
  exact (show (1 : Rational) = 1 * 1 by decide).trans_le paid

/-- The original quotient sum retains a denominator at least one from its two actual factor floors. -/
theorem add_denominator_one_le {arity : Nat} (first last : RationalFunction arity)
    (environment : Fin arity → Rational) (firstLower : 1 ≤ first.denominator.eval environment)
    (lastLower : 1 ≤ last.denominator.eval environment) :
    1 ≤ (RationalFunction.add first last).denominator.eval environment := by
  change 1 ≤ (Sparse.mul first.denominator last.denominator).eval environment
  rewrite [Sparse.eval_mul]
  exact product_one_le _ _ firstLower lastLower

/-- The original quotient product retains a denominator at least one from those same original factor floors. -/
theorem mul_denominator_one_le {arity : Nat} (first last : RationalFunction arity)
    (environment : Fin arity → Rational) (firstLower : 1 ≤ first.denominator.eval environment)
    (lastLower : 1 ≤ last.denominator.eval environment) :
    1 ≤ (RationalFunction.mul first last).denominator.eval environment := by
  change 1 ≤ (Sparse.mul first.denominator last.denominator).eval environment
  rewrite [Sparse.eval_mul]
  exact product_one_le _ _ firstLower lastLower

/-- A genuine original denominator floor persists through its displayed quotient-rule derivative. -/
theorem derivative_denominator_one_le (input : RationalFunction 2) (direction : Fin 2)
    (environment : Fin 2 → Rational) (lower : 1 ≤ input.denominator.eval environment) :
    1 ≤ (input.derivative direction).denominator.eval environment := by
  change 1 ≤ (Sparse.mul input.denominator input.denominator).eval environment
  rewrite [Sparse.eval_mul]
  exact product_one_le _ _ lower lower

end Purelib.RationalFunctions.Multivariate.RationalFunction
