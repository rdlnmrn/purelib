module

import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
public import Purelib.Data.Rat.Fraction.Order.Basic
public import Purelib.Polynomial.Ascending.Rational.Monomial
public import Purelib.Polynomial.Ascending.Rational.Derivative

/-!
# Comparing absolute magnitudes of ascending coefficient tables

The ordered comparison retains every original coefficient slot.
It is compatible with the exact monomial, sum and derivative builders.
-/

namespace Purelib.Polynomial.Ascending.Rational

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order

/-- A displayed rational coefficient list bounds the magnitudes of another
list at the same positions, retaining all coefficient slots. -/
public abbrev CoefficientMajorant (actual upper : List Rational) : Prop :=
  List.Forall₂ (fun left right => Fraction.abs left ≤ right) actual upper

/-- Two monomials of the same degree retain their coefficient comparison, including zero slots. -/
public theorem monomial_majorant (degree : Nat) {coefficient upper : Rational}
    (coefficientBound : Fraction.abs coefficient ≤ upper) :
    CoefficientMajorant (Monomial.monomial degree coefficient).coefficients
      (Monomial.monomial degree upper).coefficients := by
  change CoefficientMajorant (List.replicate degree 0 ++ [coefficient])
    (List.replicate degree 0 ++ [upper])
  induction degree with
  | zero => exact .cons coefficientBound .nil
  | succ count inductionHypothesis =>
      rewrite [List.replicate_succ]
      have zero : Fraction.abs (0 : Rational) ≤ 0 :=
        (Bounds.Abs.abs_of_nonnegative (Fraction.Order.Basic.le_refl 0)).le
      exact .cons zero inductionHypothesis

/-- Exact ascending addition preserves the original coefficient majorant relationship.

The retained unmatched tail is copied by both ascending additions.
-/
public theorem add_majorant {left right leftUpper rightUpper : List Rational}
    (leftPaid : CoefficientMajorant left leftUpper) (rightPaid : CoefficientMajorant right rightUpper) :
    CoefficientMajorant (Basic.addCoefficients left right) (Basic.addCoefficients leftUpper rightUpper) := by
  induction leftPaid generalizing right rightUpper with
  | nil => exact rightPaid
  | cons first rest inductionHypothesis =>
      cases rightPaid with
      | nil => exact .cons first rest
      | cons second remaining =>
          exact .cons (Fraction.Order.Basic.le_trans _ _ _ (Bounds.Abs.abs_add_le_direct _ _)
            (Arithmetic.add_le_add_direct first second)) (inductionHypothesis remaining)

/-- Applying the same finite sequence of natural derivative weights preserves the majorant. -/
private theorem derivativeFrom_majorant {actual upper : List Rational}
    (paid : CoefficientMajorant actual upper) (degree : Nat) :
    CoefficientMajorant (Derivative.derivativeFrom degree actual) (Derivative.derivativeFrom degree upper) := by
  induction paid generalizing degree with
  | nil => exact .nil
  | cons head rest inductionHypothesis =>
      apply List.Forall₂.cons _ (inductionHypothesis (degree + 1))
      have degreeNonnegative : 0 ≤ (degree : Rational) := by
        induction degree with
        | zero => exact Fraction.Order.Basic.le_refl 0
        | succ value previous =>
            rewrite [Nat.cast_succ]
            exact add_nonneg previous (by decide)
      rewrite [Bounds.Abs.abs_mul_direct, Bounds.Abs.abs_of_nonnegative degreeNonnegative]
      exact Arithmetic.mul_le_mul_of_nonneg_left_direct head degreeNonnegative

/-- Original ascending derivatives preserve the same displayed coefficient majorant. -/
public theorem derivative_majorant {actual upper : Basic.CoefficientPolynomial}
    (paid : CoefficientMajorant actual.coefficients upper.coefficients) :
    CoefficientMajorant (Derivative.derivative actual).coefficients (Derivative.derivative upper).coefficients := by
  cases actual with
  | mk left =>
      cases upper with
      | mk right =>
          cases paid with
          | nil => exact .nil
          | cons head rest => exact derivativeFrom_majorant rest 1

end Purelib.Polynomial.Ascending.Rational
