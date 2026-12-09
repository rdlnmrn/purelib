module

public import Purelib.Data.Rat.Sign.Variation
import Purelib.Data.Rat.Sign.Jump
import Purelib.Data.Rat.Sign.Basic
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Fraction

/-!
# Finite envelopes for adjacent sign variation

Each adjacent sign distance is at most two. Structural summation bounds
an original rational list by twice its number of consecutive edges.
-/

public section

namespace Purelib.Data.Rat.Sign.Jump

/-- Every original adjacent sign distance is at most two.

The nine possible pairs of rational signs reduce to closed integer
computations. No root enumeration or polynomial evaluation is required.
-/
theorem signJump_le_two (first last : Fraction.Rational) : signJump first last ≤ 2 := by
  rcases lt_trichotomy first 0 with firstNegative | firstZero | firstPositive <;>
    rcases lt_trichotomy last 0 with lastNegative | lastZero | lastPositive
  · rewrite [signJump, Basic.sign_of_neg firstNegative, Basic.sign_of_neg lastNegative]
    decide
  · rewrite [lastZero, signJump, Basic.sign_of_neg firstNegative, Basic.sign_zero]
    decide
  · rewrite [signJump, Basic.sign_of_neg firstNegative, Basic.sign_of_pos lastPositive]
    decide
  · rewrite [firstZero, signJump, Basic.sign_zero, Basic.sign_of_neg lastNegative]
    decide
  · rewrite [firstZero, lastZero, signJump, Basic.sign_zero]
    decide
  · rewrite [firstZero, signJump, Basic.sign_zero, Basic.sign_of_pos lastPositive]
    decide
  · rewrite [signJump, Basic.sign_of_pos firstPositive, Basic.sign_of_neg lastNegative]
    decide
  · rewrite [lastZero, signJump, Basic.sign_of_pos firstPositive, Basic.sign_zero]
    decide
  · rewrite [signJump, Basic.sign_of_pos firstPositive, Basic.sign_of_pos lastPositive]
    decide

/-- The sign distance from zero is at most one. -/
private theorem signJump_zero_le_one (value : Fraction.Rational) : signJump 0 value ≤ 1 := by
  rcases lt_trichotomy value 0 with negative | zero | positive
  · rewrite [signJump, Basic.sign_zero, Basic.sign_of_neg negative]
    decide
  · rewrite [zero, signJump, Basic.sign_zero]
    decide
  · rewrite [signJump, Basic.sign_zero, Basic.sign_of_pos positive]
    decide

/-- A positive middle coordinate and a nonnegative outer sum permit at most two adjacent sign jumps. -/
private theorem signJump_pair_le_two_of_positive {first middle last : Fraction.Rational}
    (positive : 0 < middle) (sumNonnegative : 0 ≤ first + last) :
    signJump first middle + signJump middle last ≤ 2 := by
  rcases lt_trichotomy first 0 with negative | zero | firstPositive
  · have smaller : first + last < last :=
      (Order.Arithmetic.add_lt_add_right_direct negative last).trans_eq (by ring1)
    have lastPositive : 0 < last := sumNonnegative.trans_lt smaller
    rewrite [signJump, signJump, Basic.sign_of_neg negative,
      Basic.sign_of_pos positive, Basic.sign_of_pos lastPositive]
    decide
  · have lastNonnegative : 0 ≤ last :=
      Eq.mp (congrArg (fun value : Fraction.Rational => 0 ≤ value)
        (show first + last = last by rewrite [zero]; ring1)) sumNonnegative
    rcases lt_trichotomy last 0 with lastNegative | lastZero | lastPositive
    · exact ((not_lt_of_ge lastNonnegative) lastNegative).elim
    · rewrite [zero, lastZero, signJump, signJump, Basic.sign_zero,
        Basic.sign_of_pos positive]
      decide
    · rewrite [zero, signJump, signJump, Basic.sign_zero,
        Basic.sign_of_pos positive, Basic.sign_of_pos lastPositive]
      decide
  · have firstJump : signJump first middle = 0 :=
      signJump_eq_zero_of_mul_pos (Order.Arithmetic.mul_pos_direct firstPositive positive)
    have lastJump := signJump_le_two middle last
    rewrite [firstJump, Nat.zero_add]
    exact lastJump

/-- A nonnegative constant division coefficient bounds the first two retained sign jumps by two.

The exact scalar division equation identifies the sum of the two outer
readings with a nonnegative multiple of the middle reading. All zero
readings are retained; no endpoint is removed from the sign word.
-/
theorem signJump_pair_le_two_of_step_nonneg {first middle last coefficient : Fraction.Rational}
    (step : first + last = coefficient * middle) (nonnegative : 0 ≤ coefficient) :
    signJump first middle + signJump middle last ≤ 2 := by
  rcases lt_trichotomy middle 0 with negative | zero | positive
  · have reversedPositive : 0 < -middle :=
      Eq.mp (congrArg (fun value : Fraction.Rational => value < -middle)
        (show -(0 : Fraction.Rational) = 0 by ring1))
          (Order.Arithmetic.neg_lt_neg_direct negative)
    have equation : -first + -last = coefficient * -middle :=
      (show -first + -last = -(first + last) by ring1).trans
        ((congrArg (fun value : Fraction.Rational => -value) step).trans (by ring1))
    have sumNonnegative : 0 ≤ -first + -last :=
      Eq.mpr (congrArg (fun value : Fraction.Rational => 0 ≤ value) equation)
        (Order.Arithmetic.mul_nonneg_direct nonnegative reversedPositive.le)
    have bound := signJump_pair_le_two_of_positive reversedPositive sumNonnegative
    rewrite [signJump_neg_neg first middle, signJump_neg_neg middle last] at bound
    exact bound
  · have firstJump := signJump_zero_le_one first
    have lastJump := signJump_zero_le_one last
    rewrite [zero, signJump_comm first 0]
    omega0
  · have sumNonnegative : 0 ≤ first + last :=
      Eq.mpr (congrArg (fun value : Fraction.Rational => 0 ≤ value) step)
        (Order.Arithmetic.mul_nonneg_direct nonnegative positive.le)
    exact signJump_pair_le_two_of_positive positive sumNonnegative

/-- A nonpositive constant division coefficient forces at least two initial jumps at a nonzero endpoint pair.

The same division equation gives nonvanishing for the other adjacent pair.
Negating the middle coordinate makes its coefficient nonnegative. The two
original complementary-jump laws then give the lower bound with all zero
endpoint half-jumps retained.
-/
theorem signJump_pair_ge_two_of_step_nonpos {first middle last coefficient : Fraction.Rational}
    (step : first + last = coefficient * middle) (nonpositive : coefficient ≤ 0)
    (pairNonzero : first ≠ 0 ∨ middle ≠ 0) :
    2 ≤ signJump first middle + signJump middle last := by
  have lastPair : middle ≠ 0 ∨ last ≠ 0 := by
    by_cases middleZero : middle = 0
    · apply Or.inr
      intro lastZero
      have firstZero : first = 0 :=
        (show first = first + last by rewrite [lastZero]; ring1).trans
          (step.trans (show coefficient * middle = 0 by rewrite [middleZero]; ring1))
      exact pairNonzero.elim (fun nonzero => nonzero firstZero) (fun nonzero => nonzero middleZero)
    · exact Or.inl middleZero
  have reversedCoefficient : 0 ≤ -coefficient :=
    Eq.mp (congrArg (fun value : Fraction.Rational => value ≤ -coefficient)
      (show -(0 : Fraction.Rational) = 0 by ring1))
        (Order.Arithmetic.neg_le_neg_direct nonpositive)
  have reversedStep : first + last = (-coefficient) * (-middle) := step.trans (by ring1)
  have middleBound := signJump_pair_le_two_of_step_nonneg reversedStep reversedCoefficient
  have firstComplement := signJump_add_signJump_neg (x := middle) (y := first) pairNonzero.symm
  have lastComplement := signJump_add_signJump_neg (x := middle) (y := last) lastPair
  rewrite [signJump_comm middle first] at firstComplement
  rewrite [signJump_comm last (-middle)] at lastComplement
  omega0

/-- The initial two-jump contribution stays in a fixed interval of width two for one constant division step.

The same retained quotient sign selects the interval at every endpoint.
The original adjacent nonzero pair pays its lower bound, and all zero
coordinate readings remain in the doubled sign distances.
-/
theorem signJump_pair_step_bounds {first middle last coefficient : Fraction.Rational}
    (step : first + last = coefficient * middle) (pairNonzero : first ≠ 0 ∨ middle ≠ 0) :
    (if coefficient < 0 then 2 else 0) ≤ signJump first middle + signJump middle last ∧
      signJump first middle + signJump middle last ≤ (if coefficient < 0 then 2 else 0) + 2 := by
  by_cases negative : coefficient < 0
  · rewrite [ite_eq_left negative]
    constructor
    · exact signJump_pair_ge_two_of_step_nonpos step negative.le pairNonzero
    · have firstBound := signJump_le_two first middle
      have lastBound := signJump_le_two middle last
      omega0
  · have nonnegative : 0 ≤ coefficient := Order.Arithmetic.le_of_not_gt_direct negative
    rewrite [ite_eq_right negative]
    constructor
    · exact Nat.zero_le _
    · exact signJump_pair_le_two_of_step_nonneg step nonnegative

/-- Scaling both members by the same nonzero right factor preserves their retained sign distance. -/
theorem signJump_mul_right_of_ne_zero (coefficient : Fraction.Rational) {value : Fraction.Rational}
    (nonzero : value ≠ 0) : signJump (coefficient * value) value = signJump coefficient 1 := by
  rcases lt_trichotomy value 0 with negative | zero | positive
  · rewrite [signJump, signJump, Basic.sign_mul, Basic.sign_of_neg negative,
      Basic.sign_of_pos (show (0 : Fraction.Rational) < 1 by decide)]
    exact (congrArg Int.natAbs (show Basic.sign coefficient * (-1) - (-1) =
      -(Basic.sign coefficient - 1) by ring1)).trans (Int.natAbs_neg _)
  · exact (nonzero zero).elim
  · rewrite [signJump, signJump, Basic.sign_mul, Basic.sign_of_pos positive,
      Basic.sign_of_pos (show (0 : Fraction.Rational) < 1 by decide)]
    exact congrArg Int.natAbs (show Basic.sign coefficient * 1 - 1 = Basic.sign coefficient - 1 by ring1)

end Purelib.Data.Rat.Sign.Jump

namespace Purelib.Data.Rat.Sign.Variation

/-- Doubled sign variation is bounded by twice the actual number of list edges.

Each original pair contributes at most two and the same retained tail is
used recursively. Empty and singleton lists contribute zero.
-/
theorem variation2_le_twice_edges : ∀ values : List Fraction.Rational,
    variation2 values ≤ 2 * (values.length - 1)
  | [] => by decide
  | [_] => by
      change (0 : Nat) ≤ 0
      decide
  | first :: last :: remaining => by
      have jump := Jump.signJump_le_two first last
      have tail := variation2_le_twice_edges (last :: remaining)
      change Jump.signJump first last + variation2 (last :: remaining) ≤
        2 * ((remaining.length + 1 + 1) - 1)
      change variation2 (last :: remaining) ≤ 2 * ((remaining.length + 1) - 1) at tail
      omega0

/-- One constant signed-division step bounds its original variation in a fixed interval with a finite suffix envelope.

The first two jumps use the same coefficient-dependent interval of width
two. The actual retained suffix contributes at most twice its number of
edges, including every zero coordinate and endpoint half-jump.
-/
theorem variation2_step_bounds {first middle last coefficient : Fraction.Rational}
    (remaining : List Fraction.Rational) (step : first + last = coefficient * middle)
    (pairNonzero : first ≠ 0 ∨ middle ≠ 0) :
    (if coefficient < 0 then 2 else 0) ≤ variation2 (first :: middle :: last :: remaining) ∧
      variation2 (first :: middle :: last :: remaining) ≤
        (if coefficient < 0 then 2 else 0) + 2 * (remaining.length + 1) := by
  have initial := Jump.signJump_pair_step_bounds step pairNonzero
  have tail := variation2_le_twice_edges (last :: remaining)
  change variation2 (last :: remaining) ≤ 2 * ((remaining.length + 1) - 1) at tail
  change (if coefficient < 0 then 2 else 0) ≤
      Jump.signJump first middle + (Jump.signJump middle last + variation2 (last :: remaining)) ∧
    Jump.signJump first middle + (Jump.signJump middle last + variation2 (last :: remaining)) ≤
      (if coefficient < 0 then 2 else 0) + 2 * (remaining.length + 1)
  constructor
  · omega0
  · omega0

end Purelib.Data.Rat.Sign.Variation

end
