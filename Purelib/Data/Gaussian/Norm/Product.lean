module

public import Purelib.Data.Gaussian.Norm.Bounds
public import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Weighted
import Purelib.Data.Gaussian.Multiplication
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Bounds for original finite Gaussian products

Ordered unit-quadrance products retain their original factors and finite
count. Two-factor movement and magnitude bounds retain each displayed
operand, including separately paid quarter-radius residuals.
-/

public section

namespace Purelib.Data.Gaussian.Norm.Product

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order

/-- The original ordered product of unit-quadrance factors has unit quadrance. -/
theorem normSq_prod_map {Alpha : Type*} (occurrences : List Alpha) (factor : Alpha → Canonical)
    (unit : ∀ occurrence ∈ occurrences, (factor occurrence).normSq = 1) :
    ((occurrences.map factor).prod).normSq = 1 := by
  induction occurrences with
  | nil => exact Canonical.normSq_one
  | cons occurrence tail induction =>
      rewrite [List.map_cons, List.prod_cons, Canonical.normSq_mul,
        unit occurrence (List.mem_cons_self ..), induction (fun other member =>
          unit other (List.mem_cons_of_mem occurrence member)), Fraction.Field.one_mul]
      rfl

/-- Original ordered unit-factor products differ by at most count squared times their actual pointwise squared error.

Both maps read the same retained occurrence list, preserving repetitions and
ordering. The local hypothesis concerns the original Gaussian factors, not
the desired product comparison. The proof uses their actual unit norms and
the original weighted sum inequality, with no new product implementation.
-/
theorem normSq_prod_map_sub_le {Alpha : Type*} (occurrences : List Alpha) (left right : Alpha → Canonical)
    (bound : Rational)
    (leftUnit : ∀ occurrence ∈ occurrences, (left occurrence).normSq = 1)
    (rightUnit : ∀ occurrence ∈ occurrences, (right occurrence).normSq = 1)
    (localBound : ∀ occurrence ∈ occurrences, (left occurrence - right occurrence).normSq ≤ bound) :
    ((occurrences.map left).prod - (occurrences.map right).prod).normSq ≤
      (occurrences.length : Rational) * ((occurrences.length : Rational) * bound) := by
  induction occurrences with
  | nil =>
      change ((1 : Canonical) - 1).normSq ≤ (0 : Rational) * (0 * bound)
      rewrite [Gaussian.Basic.sub_self, Canonical.normSq_zero, Fraction.Field.zero_mul_direct]
      exact Fraction.Order.Basic.le_refl _
  | cons occurrence tail induction =>
      have first := localBound occurrence (List.mem_cons_self ..)
      have rest := induction
        (fun other member => leftUnit other (List.mem_cons_of_mem occurrence member))
        (fun other member => rightUnit other (List.mem_cons_of_mem occurrence member))
        (fun other member => localBound other (List.mem_cons_of_mem occurrence member))
      have leftTail := normSq_prod_map tail left
        (fun other member => leftUnit other (List.mem_cons_of_mem occurrence member))
      have rightHead := rightUnit occurrence (List.mem_cons_self ..)
      have headBound : ((left occurrence - right occurrence) * (tail.map left).prod).normSq ≤ bound * 1 ^ 2 := by
        rewrite [Canonical.normSq_mul, leftTail, Fraction.Field.mul_one_direct]
        exact first.trans_eq (by ring1)
      have tailBound : (right occurrence * ((tail.map left).prod - (tail.map right).prod)).normSq ≤
          bound * (tail.length : Rational) ^ 2 := by
        rewrite [Canonical.normSq_mul, rightHead, Fraction.Field.one_mul]
        exact rest.trans_eq (by ring1)
      rewrite [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons,
        Gaussian.Multiplication.product_difference_identity]
      have paid := Weighted.normSq_add_weighted
        (x := (left occurrence - right occurrence) * (tail.map left).prod)
        (y := right occurrence * ((tail.map left).prod - (tail.map right).prod))
        (density := bound) (a := (1 : Rational)) (b := (tail.length : Rational))
        (show (0 : Rational) ≤ 1 by decide)
        (Fraction.Cast.Order.natCast_le_direct (n := tail.length) (Nat.zero_le _))
        ((Basic.normSq_eq_canonical _).trans_le headBound)
        ((Basic.normSq_eq_canonical _).trans_le tailBound)
      rewrite [Basic.normSq_eq_canonical] at paid
      apply paid.trans_eq
      rewrite [List.length_cons, Fraction.Cast.natCast_add_direct]
      change bound * (1 + (tail.length : Rational)) ^ 2 =
        ((tail.length : Rational) + 1) * (((tail.length : Rational) + 1) * bound)
      ring1

/-- The difference of two original products has its two-factor quadrance bound. -/
theorem difference_normSq_le (firstLeft lastLeft firstRight lastRight : Canonical) :
    Norm.Basic.normSq (firstLeft * firstRight - lastLeft * lastRight) ≤
      2 * (Norm.Basic.normSq (firstLeft - lastLeft) * Norm.Basic.normSq firstRight +
        Norm.Basic.normSq lastLeft * Norm.Basic.normSq (firstRight - lastRight)) := by
  have identity : firstLeft * firstRight - lastLeft * lastRight =
      (firstLeft - lastLeft) * firstRight + lastLeft * (firstRight - lastRight) := by ring1
  rewrite [identity]
  have bound := Norm.Bounds.normSq_add_le_two
    ((firstLeft - lastLeft) * firstRight) (lastLeft * (firstRight - lastRight))
  rewrite [Norm.Basic.normSq_mul, Norm.Basic.normSq_mul] at bound
  exact bound

/-- Separate original factor movements and magnitudes give a computed two-product difference budget. -/
theorem difference_le {firstLeft lastLeft firstRight lastRight : Canonical}
    {leftMovement rightMagnitude leftMagnitude rightMovement : Fraction.Rational}
    (leftClose : Norm.Basic.normSq (firstLeft - lastLeft) ≤ leftMovement)
    (rightBound : Norm.Basic.normSq firstRight ≤ rightMagnitude)
    (leftBound : Norm.Basic.normSq lastLeft ≤ leftMagnitude)
    (rightClose : Norm.Basic.normSq (firstRight - lastRight) ≤ rightMovement) :
    Norm.Basic.normSq (firstLeft * firstRight - lastLeft * lastRight) ≤
      2 * (leftMovement * rightMagnitude + leftMagnitude * rightMovement) := by
  have firstTerm := Arithmetic.mul_le_mul_direct leftClose rightBound
    (Norm.Basic.normSq_nonneg firstRight) ((Norm.Basic.normSq_nonneg (firstLeft - lastLeft)).trans leftClose)
  have lastTerm := Arithmetic.mul_le_mul_direct leftBound rightClose
    (Norm.Basic.normSq_nonneg (firstRight - lastRight)) ((Norm.Basic.normSq_nonneg lastLeft).trans leftBound)
  exact (difference_normSq_le firstLeft lastLeft firstRight lastRight).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct firstTerm lastTerm)
      (by decide +kernel))

open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_eq_mul_pow)

/-- Two product residuals with the same quarter-radius stage retain that decay after three fixed factors.

The two residual terms retain their original Gaussian values. The fixed
factor quadrances and their displayed ceilings give the same common-stage
scale; all nonnegative multipliers needed by the proof follow from the
supplied squared-norm bounds.
-/
theorem scaled_difference_quarter_le (h w p u d n r : Canonical)
    (W P U D N R : Fraction.Rational) (index : Nat)
    (wBound : Norm.Basic.normSq w ≤ W) (pBound : Norm.Basic.normSq p ≤ P)
    (uBound : Norm.Basic.normSq u ≤ U) (dBound : Norm.Basic.normSq d ≤ quarterRadius D index)
    (nBound : Norm.Basic.normSq n ≤ N) (rBound : Norm.Basic.normSq r ≤ quarterRadius R index) :
    Norm.Basic.normSq (h * w * p * (u * d - n * r)) ≤
      quarterRadius (2 * Norm.Basic.normSq h * W * P * (U * D + N * R)) index := by
  have wNonnegative := (Norm.Basic.normSq_nonneg w).trans wBound
  have pNonnegative := (Norm.Basic.normSq_nonneg p).trans pBound
  have uNonnegative := (Norm.Basic.normSq_nonneg u).trans uBound
  have nNonnegative := (Norm.Basic.normSq_nonneg n).trans nBound
  have firstTerm : Norm.Basic.normSq (u * d) ≤ U * quarterRadius D index :=
    (Norm.Basic.normSq_mul u d).trans_le
      (Arithmetic.mul_le_mul_direct uBound dBound (Norm.Basic.normSq_nonneg d) uNonnegative)
  have lastTerm : Norm.Basic.normSq (n * r) ≤ N * quarterRadius R index :=
    (Norm.Basic.normSq_mul n r).trans_le
      (Arithmetic.mul_le_mul_direct nBound rBound (Norm.Basic.normSq_nonneg r) nNonnegative)
  have difference : Norm.Basic.normSq (u * d - n * r) ≤
      2 * (U * quarterRadius D index + N * quarterRadius R index) :=
    (Norm.Bounds.normSq_sub_le_two (u * d) (n * r)).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct firstTerm lastTerm) (by decide +kernel))
  have shrinking : Norm.Basic.normSq (u * d - n * r) ≤ quarterRadius (2 * (U * D + N * R)) index :=
    difference.trans_eq (by
      rewrite [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
      ring1)
  have outerBound : Norm.Basic.normSq (h * w * p) ≤ Norm.Basic.normSq h * W * P := by
    rewrite [Norm.Basic.normSq_mul, Norm.Basic.normSq_mul]
    exact Arithmetic.mul_le_mul_direct
      (Arithmetic.mul_le_mul_of_nonneg_left_direct wBound (Norm.Basic.normSq_nonneg h)) pBound
      (Norm.Basic.normSq_nonneg p)
      (Arithmetic.mul_nonneg_direct (Norm.Basic.normSq_nonneg h) wNonnegative)
  have outerNonnegative : 0 ≤ Norm.Basic.normSq h * W * P :=
    Arithmetic.mul_nonneg_direct
      (Arithmetic.mul_nonneg_direct (Norm.Basic.normSq_nonneg h) wNonnegative) pNonnegative
  have scaled := Arithmetic.mul_le_mul_direct outerBound shrinking
    (Norm.Basic.normSq_nonneg (u * d - n * r)) outerNonnegative
  exact ((Norm.Basic.normSq_mul (h * w * p) (u * d - n * r)).trans_le scaled).trans_eq (by
    rewrite [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
    ring1)

end Purelib.Data.Gaussian.Norm.Product
