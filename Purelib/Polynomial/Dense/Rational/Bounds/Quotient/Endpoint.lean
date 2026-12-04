module

public import Purelib.Polynomial.Dense.Rational.Bounds.Uniform
public import Purelib.Polynomial.Dense.Derivative
import Purelib.Polynomial.Dense.Division.Synthetic.Factorization
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-! # Strict positivity of an original rational quotient to the right of zero -/

namespace Purelib.Polynomial.Dense.Rational.Bounds.Quotient

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)

set_option genInjectivity false in
/-- A positive right-hand interval for the original numerator and denominator quotient.

The denominator certificate includes the anchor at zero. Strict
quotient positivity holds at every positive point up to and including
the computed rational endpoint.
-/
public structure RightPositive (numerator denominator : CoordinatePolynomial) where
  /-- The retained positive rational right endpoint. -/
  radius : Rational
  /-- There are positive clock values in the resulting interval. -/
  positive : 0 < radius
  /-- The endpoint lies in the original starting unit interval. -/
  unit : radius ≤ 1
  /-- The same original denominator is nonzero on the whole retained interval. -/
  defined : ∀ time : Rational, 0 ≤ time → time ≤ radius → denominator.eval time ≠ 0
  /-- The same original quotient is strictly positive on the positive part. -/
  strict : ∀ time : Rational, 0 < time → time ≤ radius → 0 < numerator.eval time / denominator.eval time

/-- The retained scalar subtracts zero without changing its original rational value. -/
private theorem subtract_zero (value : Rational) : value - 0 = value := by ring1

/-- The original polynomial is positive for an explicit finite right radius when its constant reading is positive. -/
private def polynomialRadius (poly : CoordinatePolynomial) (positive : 0 < poly.eval 0) :
    {radius : Rational // 0 < radius ∧ radius ≤ 1 ∧
      ∀ time : Rational, 0 ≤ time → time ≤ radius → 0 < poly.eval time} :=
  let margin := poly.eval 0 / 2
  have marginPositive : 0 < margin := Field.div_pos_direct positive (by decide +kernel)
  let full := margin / Uniform.slopeFactor poly
  have fullPositive : 0 < full := Field.div_pos_direct marginPositive (Uniform.slopeFactor_pos poly)
  let radius := min 1 (full / 2)
  ⟨radius, Basic.lt_min (by decide +kernel) (Field.div_pos_direct fullPositive (by decide +kernel)),
    Basic.min_le_left _ _, fun time nonnegative within => by
      have unit := Basic.le_trans _ _ _ within (Basic.min_le_left 1 (full / 2))
      have small : time - 0 < full := by
        rw [subtract_zero]
        exact (Basic.le_trans _ _ _ within (Basic.min_le_right 1 (full / 2))).trans_lt
          (Field.half_lt_self fullPositive)
      have lower := (Uniform.eval_variation poly margin 0 time (by decide +kernel) nonnegative unit small).1
      have half := Field.half_lt_self positive
      exact (Arithmetic.sub_pos_direct half).trans_le lower⟩

/-- Clearing the original denominator by its square preserves strict quotient positivity. -/
private theorem positive_of_cleared (numerator denominator : Rational) (defined : denominator ≠ 0)
    (cleared : 0 < numerator * denominator) : 0 < numerator / denominator := by
  have original : (denominator * denominator) * (numerator / denominator) = numerator * denominator := by
    calc
      _ = ((numerator / denominator) * denominator) * denominator := by
        ring1
      _ = _ := by rw [Fraction.Field.div_mul_cancel_of_ne numerator denominator defined]
  have denominatorPositive : 0 < denominator * denominator := by
    have square := Arithmetic.exact_rational_sq_pos defined
    exact square.trans_eq (by ring1)
  exact Arithmetic.pos_of_mul_pos_right_direct (cleared.trans_eq original.symm) denominatorPositive.le

/-- The original nonzero denominator at zero remains nonzero over an explicit right interval.

The original square has a positive constant reading. Its finite Horner
variation pays a floor on that same square throughout the retained
interval, without selecting a denominator sign.
-/
public def denominatorRadius (denominator : CoordinatePolynomial) (defined : denominator.eval 0 ≠ 0) :
    {radius : Rational // 0 < radius ∧ radius ≤ 1 ∧
      ∀ time : Rational, 0 ≤ time → time ≤ radius → denominator.eval time ≠ 0} :=
  let squared := denominator * denominator
  have squaredPositive : 0 < squared.eval 0 := by
    change 0 < (denominator * denominator).eval 0
    rw [Basic.DensePolynomial.eval_mul]
    exact (Arithmetic.exact_rational_sq_pos defined).trans_eq (by ring1)
  let guard := polynomialRadius squared squaredPositive
  ⟨guard.val, guard.property.1, guard.property.2.1, fun time nonnegative within => by
    have positive := guard.property.2.2 time nonnegative within
    change 0 < (denominator * denominator).eval time at positive
    rw [Basic.DensePolynomial.eval_mul] at positive
    intro zero
    rw [zero, mul_zero] at positive
    exact lt_irrefl 0 positive⟩

/-- Intersect a positive original cleared-numerator interval with the original denominator-square clearance. -/
private def ofCleared (numerator denominator : CoordinatePolynomial) (defined : denominator.eval 0 ≠ 0)
    (paid : {radius : Rational // 0 < radius ∧ radius ≤ 1 ∧
      ∀ time : Rational, 0 < time → time ≤ radius → 0 < (numerator * denominator).eval time}) :
    RightPositive numerator denominator :=
  let guard := denominatorRadius denominator defined
  let radius := min paid.val guard.val
  have keep (time : Rational) (nonnegative : 0 ≤ time) (within : time ≤ radius) :
      denominator.eval time ≠ 0 :=
    guard.property.2.2 time nonnegative (Basic.le_trans _ _ _ within (Basic.min_le_right paid.val guard.val))
  ⟨radius, Basic.lt_min paid.property.1 guard.property.1,
      Basic.le_trans _ _ _ (Basic.min_le_left paid.val guard.val) paid.property.2.1,
      keep, fun time positive within => by
        have cleared := paid.property.2.2 time positive
          (Basic.le_trans _ _ _ within (Basic.min_le_left paid.val guard.val))
        rw [Basic.DensePolynomial.eval_mul] at cleared
        exact positive_of_cleared _ _ (keep time positive.le within) cleared⟩

namespace RightPositive

/-- A strictly positive original anchor value yields an explicit positive radius with the original denominator. -/
public def ofPositive (numerator denominator : CoordinatePolynomial) (defined : denominator.eval 0 ≠ 0)
    (anchor : 0 < numerator.eval 0 / denominator.eval 0) : RightPositive numerator denominator :=
  have signed : 0 < (numerator * denominator).eval 0 := by
    rw [Basic.DensePolynomial.eval_mul]
    have read : numerator.eval 0 = (numerator.eval 0 / denominator.eval 0) * denominator.eval 0 :=
      (Fraction.Field.div_mul_cancel_of_ne _ _ defined).symm
    calc
      0 < (numerator.eval 0 / denominator.eval 0) * denominator.eval 0 ^ 2 :=
        Arithmetic.mul_pos_direct anchor (Arithmetic.exact_rational_sq_pos defined)
      _ = numerator.eval 0 * denominator.eval 0 := by
        conv => rhs; rw [read]
        ring1
  let locality := polynomialRadius (numerator * denominator) signed
  ofCleared numerator denominator defined
    ⟨locality.val, locality.property.1, locality.property.2.1,
      fun time positive within => locality.property.2.2 time positive.le within⟩

/-- The actual synthetic quotient at zero reads the original derivative at that same root. -/
private theorem quotient_at_zero (poly : CoordinatePolynomial) (zero : poly.eval 0 = 0)
    (saved : Division.Synthetic.Result poly 0) (original : saved = Division.Synthetic.divide poly 0) :
    saved.quotient.eval 0 = (Derivative.derivative poly).eval 0 := by
  have factor := Division.Synthetic.factorization_of_root poly 0 zero
  rw [← original] at factor
  have read := congrArg (fun input : CoordinatePolynomial => (Derivative.derivative input).eval 0) factor
  rw [Derivative.derivative_normalize, Derivative.eval_derivative_mul, neg_zero] at read
  have coordinate : (Derivative.derivative (⟨[1, 0]⟩ : CoordinatePolynomial)).eval 0 = 1 := by decide +kernel
  have origin : (⟨[1, 0]⟩ : CoordinatePolynomial).eval 0 = 0 := by decide +kernel
  rw [coordinate, origin, one_mul, zero_mul, add_zero] at read
  exact read.symm

/-- Zero original value and positive formal derivative yield an explicit right positivity interval.

The original denominator square clears the quotient, leaving the
polynomial numerator times denominator. Synthetic division of that
polynomial by the time variable retains its exact linear factor, whose
positive constant reading is the original derivative times the positive
denominator square. Both finite radii refer to the original quotient.
-/
public def ofZeroDerivative (numerator denominator : CoordinatePolynomial) (defined : denominator.eval 0 ≠ 0)
    (zero : numerator.eval 0 / denominator.eval 0 = 0)
    (increasing : 0 < ((Derivative.derivative numerator).eval 0 * denominator.eval 0 -
      numerator.eval 0 * (Derivative.derivative denominator).eval 0) / (denominator.eval 0 ^ 2)) :
    RightPositive numerator denominator :=
  let signed := numerator * denominator
  have numeratorZero : numerator.eval 0 = 0 := by
    have actual := Fraction.Field.div_mul_cancel_of_ne (numerator.eval 0) (denominator.eval 0) defined
    rw [zero, zero_mul] at actual
    exact actual.symm
  have signedZero : signed.eval 0 = 0 := by
    change (numerator * denominator).eval 0 = 0
    rw [Basic.DensePolynomial.eval_mul, numeratorZero, zero_mul]
  let divided := Division.Synthetic.divide signed 0
  have squaredPositive := Arithmetic.exact_rational_sq_pos defined
  have signedPositive : 0 < (Derivative.derivative signed).eval 0 := by
    have paid := (Field.lt_div_iff_pos squaredPositive).mp increasing
    rw [zero_mul, numeratorZero, zero_mul, subtract_zero] at paid
    change 0 < (Derivative.derivative (numerator * denominator)).eval 0
    rw [Derivative.eval_derivative_mul, numeratorZero, zero_mul, add_zero]
    exact paid
  have factorPositive : 0 < divided.quotient.eval 0 :=
    signedPositive.trans_eq (quotient_at_zero signed signedZero divided rfl).symm
  let locality := polynomialRadius divided.quotient factorPositive
  ofCleared numerator denominator defined
    ⟨locality.val, locality.property.1, locality.property.2.1, fun time positive within => by
      have original := divided.eval_eq time
      rw [divided.remainder_eval, signedZero, subtract_zero, add_zero] at original
      exact (Arithmetic.mul_pos_direct positive (locality.property.2.2 time positive.le within)).trans_eq original.symm⟩

end RightPositive

end Purelib.Polynomial.Dense.Rational.Bounds.Quotient
