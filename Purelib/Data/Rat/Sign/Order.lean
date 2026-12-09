module
public import Purelib.Data.Sign.Sum
import Purelib.Data.Rat.Sign.Typed.Sum

public import Purelib.Data.Rat.Sign.Typed.Compatibility
import Purelib.Data.Rat.Sign.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# Order retained by rational sign classification

Both the original integer sign and the finite sign's integer reading
preserve weak rational comparisons. Their endpoint zero cases retain the
same original classifiers and scalar order.
-/

public section

namespace Purelib.Data.Rat.Sign.Basic

open Purelib.Data.Rat

/-- Weak rational order preserves the integer sign reading. -/
theorem sign_mono {first last : Fraction.Rational} (ordered : first ≤ last) : sign first ≤ sign last := by
  rcases lt_trichotomy first 0 with firstNegative | rfl | firstPositive <;>
    rcases lt_trichotomy last 0 with lastNegative | rfl | lastPositive
  · rewrite [sign_of_neg firstNegative, sign_of_neg lastNegative]
    decide
  · rewrite [sign_of_neg firstNegative, sign_zero]
    decide
  · rewrite [sign_of_neg firstNegative, sign_of_pos lastPositive]
    decide
  · exact (lastNegative.2 ordered).elim
  · decide
  · rewrite [sign_zero, sign_of_pos lastPositive]
    decide
  · exact (firstPositive.2 (ordered.trans lastNegative.1)).elim
  · exact (firstPositive.2 ordered).elim
  · rewrite [sign_of_pos firstPositive, sign_of_pos lastPositive]
    decide

end Purelib.Data.Rat.Sign.Basic

namespace Purelib.Data.Sign

open Purelib.Data.Rat

/-- Weak rational order preserves the integer reading of the original finite sign classifier. -/
theorem value_ofCoordinate_mono {first last : Fraction.Rational} (ordered : first ≤ last) :
    (ofCoordinate first).value ≤ (ofCoordinate last).value := by
  rewrite [value_ofCoordinate, value_ofCoordinate]
  exact Sign.Basic.sign_mono ordered

open Purelib.Data.Rat.Sign.Typed

/-- Positive weights preserve the finite sum compatibility of the original rational entries.

The retained weighted sum equals a positive multiple of the third entry.
Classifying that same sum and removing its three positive factors gives
the original finite signs without changing the entries or their weights.
-/
theorem sumCompatible_of_positive_weights {first second third firstWeight secondWeight thirdWeight : Fraction.Rational}
    (firstPositive : 0 < firstWeight) (secondPositive : 0 < secondWeight) (thirdPositive : 0 < thirdWeight)
    (balance : firstWeight * first + secondWeight * second = thirdWeight * third) :
    SumCompatible (ofCoordinate first) (ofCoordinate second) (ofCoordinate third) := by
  have compatible := sumCompatible_ofCoordinate (firstWeight * first) (secondWeight * second)
  have firstReading := Compatibility.ofCoordinate_mul_pos_left firstWeight first firstPositive
  have secondReading := Compatibility.ofCoordinate_mul_pos_left secondWeight second secondPositive
  have sumReading := (congrArg ofCoordinate balance).trans
    (Compatibility.ofCoordinate_mul_pos_left thirdWeight third thirdPositive)
  rewrite [firstReading, secondReading, sumReading] at compatible
  exact compatible

end Purelib.Data.Sign

namespace Purelib.Data.Rat.Sign

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order

/-- A nonzero entry in a positively weighted zero triple has an oppositely signed partner.

All three weights are strictly positive and the retained weighted sum is
zero. If the other two entries had no opposite sign, their weighted sum
would preserve the first entry's strict sign, contradicting that equality.
-/
theorem opposite_of_positive_balance {first second third firstWeight secondWeight thirdWeight : Fraction.Rational}
    (firstWeightPositive : 0 < firstWeight) (secondWeightPositive : 0 < secondWeight)
    (thirdWeightPositive : 0 < thirdWeight) (firstNonzero : first ≠ 0)
    (balance : firstWeight * first + secondWeight * second + thirdWeight * third = 0) :
    first * second < 0 ∨ first * third < 0 := by
  have nonpositive_product {weight value : Fraction.Rational} (weightPositive : 0 < weight)
      (valueNonpositive : value ≤ 0) : weight * value ≤ 0 :=
    (Arithmetic.mul_le_mul_of_nonneg_left_direct valueNonpositive weightPositive.1).trans_eq
      (Fraction.Field.mul_zero_direct weight)
  have zero : firstWeight * first + (secondWeight * second + thirdWeight * third) = 0 :=
    (show firstWeight * first + (secondWeight * second + thirdWeight * third) =
      firstWeight * first + secondWeight * second + thirdWeight * third by ring1).trans balance
  rcases lt_trichotomy first 0 with firstNegative | firstZero | firstPositive
  · by_cases secondPositive : 0 < second
    · exact .inl (Arithmetic.mul_neg_of_neg_of_pos_direct firstNegative secondPositive)
    · by_cases thirdPositive : 0 < third
      · exact .inr (Arithmetic.mul_neg_of_neg_of_pos_direct firstNegative thirdPositive)
      · have rest := Arithmetic.add_le_add_direct
          (nonpositive_product secondWeightPositive (Arithmetic.le_of_not_gt_direct secondPositive))
          (nonpositive_product thirdWeightPositive (Arithmetic.le_of_not_gt_direct thirdPositive))
        have restNonpositive : secondWeight * second + thirdWeight * third ≤ 0 := rest.trans_eq (by ring1)
        have firstProduct := Arithmetic.mul_neg_of_pos_of_neg_direct firstWeightPositive firstNegative
        have negative := ((Arithmetic.add_lt_add_right_direct firstProduct
          (secondWeight * second + thirdWeight * third)).trans_eq (by ring1)).trans_le restNonpositive
        exact (negative.ne zero).elim
  · exact (firstNonzero firstZero).elim
  · by_cases secondNegative : second < 0
    · exact .inl (Arithmetic.mul_neg_of_pos_of_neg_direct firstPositive secondNegative)
    · by_cases thirdNegative : third < 0
      · exact .inr (Arithmetic.mul_neg_of_pos_of_neg_direct firstPositive thirdNegative)
      · have rest := Arithmetic.add_le_add_direct
          (Arithmetic.mul_nonneg_direct secondWeightPositive.1
            (Arithmetic.le_of_not_gt_direct secondNegative))
          (Arithmetic.mul_nonneg_direct thirdWeightPositive.1
            (Arithmetic.le_of_not_gt_direct thirdNegative))
        have restNonnegative : 0 ≤ secondWeight * second + thirdWeight * third :=
          (show (0 : Fraction.Rational) = 0 + 0 by ring1).trans_le rest
        have firstProduct := Arithmetic.mul_pos_direct firstWeightPositive firstPositive
        have positive := Arithmetic.add_pos_of_pos_of_nonneg_direct firstProduct restNonnegative
        exact (positive.ne' zero).elim

end Purelib.Data.Rat.Sign
