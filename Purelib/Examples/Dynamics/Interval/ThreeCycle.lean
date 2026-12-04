module

public import Purelib.Polynomial.Ascending.Rational.Evaluation
public import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Tactic.Ring

/-!
# Rational interval maps with a three-cycle

These coefficient tables provide exact interval self-maps. Their range bounds
follow from polynomial identities and nonnegative factors over the entire
interval, including the critical points.
-/

public section
namespace Purelib.Examples.Dynamics.Interval.ThreeCycle

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Polynomial.Ascending.Rational

/-- Read the literal `40` through the direct integer cast. -/
private theorem cast_forty : (40 : Fraction.Rational) = Fraction.Cast.fromInt 40 := by
  simpa only [Nat.cast_ofNat] using Fraction.Cast.natCast_eq_fromInt 40

/-- Read the literal `120` through the direct integer cast. -/
private theorem cast_one_twenty : (120 : Fraction.Rational) = Fraction.Cast.fromInt 120 := by
  simpa only [Nat.cast_ofNat] using Fraction.Cast.natCast_eq_fromInt 120

/-- Read the literal `800` through the direct integer cast. -/
private theorem cast_eight_hundred : (800 : Fraction.Rational) = Fraction.Cast.fromInt 800 := by
  simpa only [Nat.cast_ofNat] using Fraction.Cast.natCast_eq_fromInt 800

/-- The polynomial `1 - x/2 - 3*x²/2`, in ascending coefficient order. -/
@[expose] def quadratic : Basic.CoefficientPolynomial :=
  ⟨[1, -(1 / 2), -(3 / 2)]⟩

/-- The polynomial `1/2 + 3*x/2 - 2*x³`, in ascending coefficient order. -/
@[expose] def cubic : Basic.CoefficientPolynomial :=
  ⟨[1 / 2, 3 / 2, 0, -2]⟩

/-- The quadratic carries `-1` to `0`, `0` to `1`, and `1` back to `-1`. -/
theorem quadratic_cycle :
    Evaluation.scalarEval (-1) quadratic = 0 ∧
    Evaluation.scalarEval 0 quadratic = 1 ∧
    Evaluation.scalarEval 1 quadratic = -1 := by
  constructor
  · decide
  constructor <;> decide

/-- The cubic carries `0` to `1/2`, `1/2` to `1`, and `1` back to `0`. -/
theorem cubic_cycle :
    Evaluation.scalarEval 0 cubic = 1 / 2 ∧
    Evaluation.scalarEval (1 / 2) cubic = 1 ∧
    Evaluation.scalarEval 1 cubic = 0 := by
  constructor
  · decide
  constructor <;> decide

/-- The quadratic's lower-bound difference is a positive constant plus a product.

The factors in the product are nonnegative throughout `[-6/5, 21/20]`.
-/
theorem quadratic_lower_identity (x : Fraction.Rational) :
    Evaluation.scalarEval x quadratic - (-(6 / 5)) =
      (21 / 20 - x) * ((3 / 2) * (x + 6 / 5) + 11 / 40) + 17 / 800 := by
  change 1 + x * (-(1 / 2) + x * (-(3 / 2) + x * 0)) - (-(6 / 5)) = _
  have constant :
      (21 / 20 : Fraction.Rational) * ((3 / 2) * (6 / 5) + 11 / 40) + 17 / 800 =
        1 + 6 / 5 := by
    rw [cast_forty, cast_eight_hundred]
    decide
  have linear :
      (21 / 20 : Fraction.Rational) * (3 / 2) - ((3 / 2) * (6 / 5) + 11 / 40) =
        -(1 / 2) := by decide
  calc
    _ = (1 + 6 / 5) + (-(1 / 2)) * x + (-(3 / 2)) * x ^ 2 := by ring1
    _ = ((21 / 20) * ((3 / 2) * (6 / 5) + 11 / 40) + 17 / 800) +
        ((21 / 20) * (3 / 2) - ((3 / 2) * (6 / 5) + 11 / 40)) * x +
        (-(3 / 2)) * x ^ 2 := by rw [constant, linear]
    _ = _ := by ring1

/-- The gap from `21/20` to the quadratic is a positive constant plus a square. -/
theorem quadratic_upper_identity (x : Fraction.Rational) :
    21 / 20 - Evaluation.scalarEval x quadratic =
      1 / 120 + (3 / 2) * (x + 1 / 6) ^ 2 := by
  change 21 / 20 - (1 + x * (-(1 / 2) + x * (-(3 / 2) + x * 0))) = _
  have constant :
      (1 / 120 : Fraction.Rational) + (3 / 2) * (1 / 6) ^ 2 = 21 / 20 - 1 := by
    rw [cast_one_twenty]
    decide
  have linear : (3 / 2 : Fraction.Rational) * 2 * (1 / 6) = 1 / 2 := by decide
  calc
    _ = (3 / 2) * x ^ 2 + (1 / 2) * x + (21 / 20 - 1) := by ring1
    _ = (3 / 2) * x ^ 2 + ((3 / 2) * 2 * (1 / 6)) * x +
        (1 / 120 + (3 / 2) * (1 / 6) ^ 2) := by rw [constant, linear]
    _ = _ := by ring1

/-- The cubic factors into two nonnegative terms on `[0,1]`. -/
theorem cubic_lower_identity (x : Fraction.Rational) :
    Evaluation.scalarEval x cubic = (1 - x) * (2 * x ^ 2 + 2 * x + 1 / 2) := by
  change 1 / 2 + x * (3 / 2 + x * (0 + x * (-2 + x * 0))) = _
  have linear : (2 : Fraction.Rational) - 1 / 2 = 3 / 2 := by decide
  calc
    _ = 1 / 2 + (3 / 2) * x - 2 * x ^ 3 := by ring1
    _ = 1 / 2 + (2 - 1 / 2) * x - 2 * x ^ 3 := by rw [linear]
    _ = _ := by ring1

/-- The gap from `1` to the cubic factors through its critical-point square. -/
theorem cubic_upper_identity (x : Fraction.Rational) :
    1 - Evaluation.scalarEval x cubic = 2 * (x - 1 / 2) ^ 2 * (x + 1) := by
  change 1 - (1 / 2 + x * (3 / 2 + x * (0 + x * (-2 + x * 0)))) = _
  have quadratic : (2 : Fraction.Rational) - 4 * (1 / 2) = 0 := by decide
  have linear : 2 * (1 / 2 : Fraction.Rational) ^ 2 - 4 * (1 / 2) = -(3 / 2) := by decide
  have constant : 2 * (1 / 2 : Fraction.Rational) ^ 2 = 1 - 1 / 2 := by decide
  calc
    _ = 2 * x ^ 3 - (3 / 2) * x + (1 - 1 / 2) := by ring1
    _ = 2 * x ^ 3 + (2 - 4 * (1 / 2)) * x ^ 2 +
        (2 * (1 / 2) ^ 2 - 4 * (1 / 2)) * x + 2 * (1 / 2) ^ 2 := by
      rw [quadratic, linear, constant]
      ring1
    _ = _ := by ring1

/-- The quadratic maps every rational point of `[-6/5,21/20]` into that interval.

The proof uses exact nonnegative products rather than finitely many samples.
-/
theorem quadratic_range (x : Fraction.Rational)
    (lower : -(6 / 5) ≤ x) (upper : x ≤ 21 / 20) :
    -(6 / 5) ≤ Evaluation.scalarEval x quadratic ∧
      Evaluation.scalarEval x quadratic ≤ 21 / 20 := by
  have leftFactor : 0 ≤ 21 / 20 - x :=
    Arithmetic.sub_nonneg_direct upper
  have shifted : 0 ≤ x + 6 / 5 := by
    have h := Arithmetic.sub_nonneg_direct lower
    convert h using 1
    ring1
  have rightFactor : 0 ≤ (3 / 2) * (x + 6 / 5) + 11 / 40 := by
    have product := Arithmetic.mul_nonneg_direct
      (show (0 : Fraction.Rational) ≤ 3 / 2 by decide) shifted
    have h := Arithmetic.add_le_add_direct product
      (show (0 : Fraction.Rational) ≤ 11 / 40 by rw [cast_forty]; decide)
    simpa only [Fraction.Field.zero_add] using h
  have lowerDifference : 0 ≤ Evaluation.scalarEval x quadratic - (-(6 / 5)) := by
    rw [quadratic_lower_identity]
    have product := Arithmetic.mul_nonneg_direct leftFactor rightFactor
    have h := Arithmetic.add_le_add_direct product
      (show (0 : Fraction.Rational) ≤ 17 / 800 by rw [cast_eight_hundred]; decide)
    simpa only [Fraction.Field.zero_add] using h
  have upperDifference : 0 ≤ 21 / 20 - Evaluation.scalarEval x quadratic := by
    rw [quadratic_upper_identity]
    have product := Arithmetic.mul_nonneg_direct
      (show (0 : Fraction.Rational) ≤ 3 / 2 by decide)
      (Arithmetic.sq_nonneg_direct (x + 1 / 6))
    have h := Arithmetic.add_le_add_direct
      (show (0 : Fraction.Rational) ≤ 1 / 120 by rw [cast_one_twenty]; decide) product
    simpa only [Fraction.Field.zero_add] using h
  exact ⟨Arithmetic.le_of_sub_nonneg_direct lowerDifference,
    Arithmetic.le_of_sub_nonneg_direct upperDifference⟩

/-- The cubic maps every rational point of `[0,1]` into that interval.

The square in the upper-bound factorization may vanish, so the result includes
points whose images touch the interval boundary.
-/
theorem cubic_range (x : Fraction.Rational) (lower : 0 ≤ x) (upper : x ≤ 1) :
    0 ≤ Evaluation.scalarEval x cubic ∧ Evaluation.scalarEval x cubic ≤ 1 := by
  have leftFactor : 0 ≤ 1 - x :=
    Arithmetic.sub_nonneg_direct upper
  have squareTerm : 0 ≤ 2 * x ^ 2 :=
    Arithmetic.mul_nonneg_direct
      (show (0 : Fraction.Rational) ≤ 2 by decide)
      (Arithmetic.sq_nonneg_direct x)
  have linearTerm : 0 ≤ 2 * x :=
    Arithmetic.mul_nonneg_direct
      (show (0 : Fraction.Rational) ≤ 2 by decide) lower
  have sumTerms : 0 ≤ 2 * x ^ 2 + 2 * x := by
    have h := Arithmetic.add_le_add_direct squareTerm linearTerm
    simpa only [Fraction.Field.zero_add] using h
  have rightFactor : 0 ≤ 2 * x ^ 2 + 2 * x + 1 / 2 := by
    have h := Arithmetic.add_le_add_direct sumTerms
      (show (0 : Fraction.Rational) ≤ 1 / 2 by decide)
    simpa only [Fraction.Field.zero_add] using h
  have lowerBound : 0 ≤ Evaluation.scalarEval x cubic := by
    rw [cubic_lower_identity]
    exact Arithmetic.mul_nonneg_direct leftFactor rightFactor
  have shifted : 0 ≤ x + 1 := by
    have h := Arithmetic.add_le_add_direct lower
      (show (0 : Fraction.Rational) ≤ 1 by decide)
    simpa only [Fraction.Field.zero_add] using h
  have upperDifference : 0 ≤ 1 - Evaluation.scalarEval x cubic := by
    rw [cubic_upper_identity]
    exact Arithmetic.mul_nonneg_direct
      (Arithmetic.mul_nonneg_direct
        (show (0 : Fraction.Rational) ≤ 2 by decide)
        (Arithmetic.sq_nonneg_direct (x - 1 / 2))) shifted
  exact ⟨lowerBound, Arithmetic.le_of_sub_nonneg_direct upperDifference⟩

/-- The reflected cubic `1 - P(1 - x) = 1 - 9*x/2 + 6*x² - 2*x³`, in ascending coefficient order. -/
@[expose] def reflectedCubic : Basic.CoefficientPolynomial :=
  ⟨[1, -(9 / 2), 6, -2]⟩

/-- The reflected cubic satisfies `Q(x) = 1 - P(1 - x)` identically at every rational argument. -/
theorem reflectedCubic_eq (x : Fraction.Rational) :
    Evaluation.scalarEval x reflectedCubic = 1 - Evaluation.scalarEval (1 - x) cubic := by
  change 1 + x * (-(9 / 2) + x * (6 + x * (-2 + x * 0))) =
    1 - (1 / 2 + (1 - x) * (3 / 2 + (1 - x) * (0 + (1 - x) * (-2 + (1 - x) * 0))))
  have constant : (1 : Fraction.Rational) - (1 / 2 + 3 / 2 - 2) = 1 := by decide
  have linear : -(3 / 2 : Fraction.Rational) - 3 * (-2) = 9 / 2 := by decide
  calc
    1 + x * (-(9 / 2) + x * (6 + x * (-2 + x * 0))) =
        1 - (9 / 2) * x + 6 * x ^ 2 - 2 * x ^ 3 := by ring1
    _ = (1 - (1 / 2 + 3 / 2 - 2)) - (-(3 / 2) - 3 * (-2)) * x + 6 * x ^ 2 - 2 * x ^ 3 := by
        rw [constant, linear]
    _ = _ := by ring1

/-- The reflected cubic carries `0` to `1`, `1` to `1/2`, and `1/2` back to `0` (reverse orientation). -/
theorem reflectedCubic_cycle :
    Evaluation.scalarEval 0 reflectedCubic = 1 ∧
    Evaluation.scalarEval 1 reflectedCubic = 1 / 2 ∧
    Evaluation.scalarEval (1 / 2) reflectedCubic = 0 := by
  constructor
  · decide
  constructor <;> decide

/-- The reflected cubic maps every rational point of `[0,1]` into that interval.

Its range follows directly from `cubic_range` on the reflected argument `1 - x`,
exercising the opposite cycle orientation while retaining the boundary-touching critical point.
-/
theorem reflectedCubic_range (x : Fraction.Rational) (lower : 0 ≤ x) (upper : x ≤ 1) :
    0 ≤ Evaluation.scalarEval x reflectedCubic ∧ Evaluation.scalarEval x reflectedCubic ≤ 1 := by
  have complLower : 0 ≤ 1 - x := Arithmetic.sub_nonneg_direct upper
  have complUpper : 1 - x ≤ 1 := by
    have shifted := Arithmetic.sub_le_sub_left_direct lower 1
    have id1 : (1 : Fraction.Rational) - 0 = 1 := by ring1
    rw [id1] at shifted
    exact shifted
  have cubicBounds := cubic_range (1 - x) complLower complUpper
  rw [reflectedCubic_eq]
  have resLower : 0 ≤ 1 - Evaluation.scalarEval (1 - x) cubic :=
    Arithmetic.sub_nonneg_direct cubicBounds.2
  have resUpper : 1 - Evaluation.scalarEval (1 - x) cubic ≤ 1 := by
    have shifted := Arithmetic.sub_le_sub_left_direct cubicBounds.1 1
    have id6 : (1 : Fraction.Rational) - 0 = 1 := by ring1
    rw [id6] at shifted
    exact shifted
  exact ⟨resLower, resUpper⟩

end Purelib.Examples.Dynamics.Interval.ThreeCycle
