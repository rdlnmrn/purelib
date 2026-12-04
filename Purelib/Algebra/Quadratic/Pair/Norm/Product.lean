module

public import Purelib.Algebra.Quadratic.Pair.Norm
public import Purelib.Data.Rat.Fraction.Order.Basic
public import Purelib.Data.Rat.Fraction.Cast
import Purelib.Algebra.Quadratic.Pair.Norm.Positive
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Tactic.Ring

/-!
# Stability of ordered positive-parameter quadratic products

Both factor maps read the same original list, including its repeated
occurrences. Norm multiplicativity and the weighted two-term norm bound
control the difference of the original list products; no product is rebuilt
or replaced by a second executable operation.
-/

public section

namespace Purelib.Algebra.Quadratic.Pair.Norm.Product

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat

/-- The original ordered product of unit-norm quadratic pairs has unit norm.

The algebraic identity retains the original square parameter and ordered
factor list. Positivity is unnecessary for this multiplicative readback.
-/
theorem norm_prod_map {parameter : Rational} {Alpha : Type*}
    (occurrences : List Alpha) (factor : Alpha → Pair Rational parameter)
    (unit : ∀ occurrence ∈ occurrences, (factor occurrence).norm = 1) :
    ((occurrences.map factor).prod).norm = 1 := by
  induction occurrences with
  | nil =>
      change (1 : Rational) * 1 + parameter * 0 * 0 = 1
      ring1
  | cons occurrence tail induction =>
      rewrite [List.map_cons, List.prod_cons, Pair.norm_mul,
        unit occurrence (List.mem_cons_self ..), induction (fun other member =>
          unit other (List.mem_cons_of_mem occurrence member)), Fraction.Field.one_mul]
      rfl

/-- Pointwise squared-norm errors of unit factors pay the product error by the square of the same finite count.

The original positive parameter, both factor maps and their actual ordered
occurrence list remain fixed. The proof keeps every local norm and error
hypothesis, including repetitions, and uses the original list multiplication.
No desired product comparison, winding or transport endpoint is assumed.
-/
theorem norm_prod_map_sub_le {parameter : Rational} (positive : 0 < parameter) {Alpha : Type*}
    (occurrences : List Alpha) (left right : Alpha → Pair Rational parameter) (bound : Rational)
    (leftUnit : ∀ occurrence ∈ occurrences, (left occurrence).norm = 1)
    (rightUnit : ∀ occurrence ∈ occurrences, (right occurrence).norm = 1)
    (localBound : ∀ occurrence ∈ occurrences, (left occurrence - right occurrence).norm ≤ bound) :
    ((occurrences.map left).prod - (occurrences.map right).prod).norm ≤
      (occurrences.length : Rational) * ((occurrences.length : Rational) * bound) := by
  induction occurrences with
  | nil =>
      change (1 - 1 : Rational) * (1 - 1) + parameter * (0 - 0) * (0 - 0) ≤ 0 * (0 * bound)
      rewrite [show (1 - 1 : Rational) * (1 - 1) + parameter * (0 - 0) * (0 - 0) = 0 by ring1,
        show (0 : Rational) * (0 * bound) = 0 by ring1]
      exact Fraction.Order.Basic.le_refl _
  | cons occurrence tail induction =>
      have first := localBound occurrence (List.mem_cons_self ..)
      have rest := induction
        (fun other member => leftUnit other (List.mem_cons_of_mem occurrence member))
        (fun other member => rightUnit other (List.mem_cons_of_mem occurrence member))
        (fun other member => localBound other (List.mem_cons_of_mem occurrence member))
      have leftTail := norm_prod_map tail left
        (fun other member => leftUnit other (List.mem_cons_of_mem occurrence member))
      have rightHead := rightUnit occurrence (List.mem_cons_self ..)
      have headBound : ((left occurrence - right occurrence) * (tail.map left).prod).norm ≤ bound * 1 ^ 2 := by
        rewrite [Pair.norm_mul, leftTail, Fraction.Field.mul_one_direct]
        exact first.trans_eq (by ring1)
      have tailBound : (right occurrence * ((tail.map left).prod - (tail.map right).prod)).norm ≤
          bound * (tail.length : Rational) ^ 2 := by
        rewrite [Pair.norm_mul, rightHead, Fraction.Field.one_mul]
        exact rest.trans_eq (by ring1)
      have difference : left occurrence * (tail.map left).prod - right occurrence * (tail.map right).prod =
          (left occurrence - right occurrence) * (tail.map left).prod +
            right occurrence * ((tail.map left).prod - (tail.map right).prod) := by
        apply Pair.ext <;>
          simp only [Pair.sub_re, Pair.sub_im, Pair.add_re, Pair.add_im, Pair.mul_re, Pair.mul_im] <;> ring1
      rewrite [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, difference]
      have paid := Pair.norm_add_weighted positive
        (first := (left occurrence - right occurrence) * (tail.map left).prod)
        (last := right occurrence * ((tail.map left).prod - (tail.map right).prod))
        (density := bound) (leftWeight := (1 : Rational)) (rightWeight := (tail.length : Rational))
        (show (0 : Rational) ≤ 1 by decide)
        (Fraction.Cast.Order.natCast_le_direct (n := tail.length) (Nat.zero_le _)) headBound tailBound
      apply paid.trans_eq
      rewrite [List.length_cons, Fraction.Cast.natCast_add_direct]
      change bound * (1 + (tail.length : Rational)) ^ 2 =
        ((tail.length : Rational) + 1) * (((tail.length : Rational) + 1) * bound)
      ring1

end Purelib.Algebra.Quadratic.Pair.Norm.Product
