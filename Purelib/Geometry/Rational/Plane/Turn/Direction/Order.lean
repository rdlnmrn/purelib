module

public import Purelib.Geometry.Rational.Plane.Turn.Direction
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Algebra.Group.Negation
import Purelib.Tactic.Ring

/-!
# The positive-real cut and rational directed order

The first half turn contains the positive real ray and excludes its opposite.
Within either half, determinants compare the original normalized pairs. The
coordinate proofs use their exact L1 equations, without an angle function or
an additive rational angle coordinate.
-/

public section

namespace Purelib.Geometry.Rational.Plane.Turn.Direction

open Purelib.Algebra.Quadratic
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order

attribute [local instance high] Purelib.Algebra.Group.Negation.subNegZeroMonoid

variable {parameter : Rational}

/-- The oriented determinant of the two retained normalized coordinate pairs. -/
@[expose] def cross (left right : Direction parameter) : Rational :=
  left.value.re * right.value.im - left.value.im * right.value.re

/-- Normalization multiplies the original pair determinant by the two retained reciprocal L1 norms. -/
theorem cross_ofPair (left right : Pair Rational parameter) (leftNonzero : left ≠ 0) (rightNonzero : right ≠ 0) :
    cross (ofPair left leftNonzero) (ofPair right rightNonzero) =
      left.l1Norm⁻¹ * right.l1Norm⁻¹ * (left.re * right.im - right.re * left.im) := by
  change (left.l1Norm⁻¹ * left.re) * (right.l1Norm⁻¹ * right.im) -
    (left.l1Norm⁻¹ * left.im) * (right.l1Norm⁻¹ * right.re) = _
  ring1

/-- The first half turn includes the positive real ray and excludes the negative real ray. -/
@[expose] def Upper (direction : Direction parameter) : Prop :=
  0 < direction.value.im ∨ direction.value.im = 0 ∧ 0 < direction.value.re

/-- Decide first-half membership using the original rational signs. -/
instance upperDecidable (direction : Direction parameter) : Decidable direction.Upper :=
  inferInstanceAs (Decidable (0 < direction.value.im ∨ direction.value.im = 0 ∧ 0 < direction.value.re))

/-- Strict directed order at the positive-real cut uses half membership and the original determinant. -/
@[expose] def Before (left right : Direction parameter) : Prop :=
  (left.Upper ∧ ¬ right.Upper) ∨ ((left.Upper ↔ right.Upper) ∧ 0 < cross left right)

/-- Decide directed order by the retained half-plane and determinant tests. -/
instance beforeDecidable (left right : Direction parameter) : Decidable (Before left right) :=
  inferInstanceAs (Decidable ((left.Upper ∧ ¬ right.Upper) ∨
    ((left.Upper ↔ right.Upper) ∧ 0 < cross left right)))

/-- A first-half direction has nonnegative imaginary coordinate. -/
theorem im_nonneg_of_upper (direction : Direction parameter) (upper : direction.Upper) :
    0 ≤ direction.value.im := by
  rcases upper with positive | ⟨zero, _⟩
  · exact positive.le
  · rewrite [zero]
    exact Basic.le_refl 0

/-- A direction outside the first half has nonpositive imaginary coordinate. -/
theorem im_nonpos_of_lower (direction : Direction parameter) (lower : ¬ direction.Upper) :
    direction.value.im ≤ 0 :=
  Arithmetic.le_of_not_gt_direct (fun positive => lower (.inl positive))

/-- The L1 equation determines a first-half direction's imaginary coordinate. -/
theorem im_of_upper (direction : Direction parameter) (upper : direction.Upper) :
    direction.value.im = 1 - Fraction.abs direction.value.re := by
  have unit := direction.normalized
  change Fraction.abs direction.value.re + Fraction.abs direction.value.im = 1 at unit
  rewrite [Bounds.Abs.abs_of_nonnegative (im_nonneg_of_upper direction upper)] at unit
  calc
    direction.value.im =
        (Fraction.abs direction.value.re + direction.value.im) - Fraction.abs direction.value.re := by ring1
    _ = 1 - Fraction.abs direction.value.re := congrArg (fun value => value - Fraction.abs direction.value.re) unit

/-- The L1 equation determines a second-half direction's imaginary coordinate. -/
theorem im_of_lower (direction : Direction parameter) (lower : ¬ direction.Upper) :
    direction.value.im = Fraction.abs direction.value.re - 1 := by
  have unit := direction.normalized
  change Fraction.abs direction.value.re + Fraction.abs direction.value.im = 1 at unit
  rewrite [Bounds.Abs.abs_of_nonpositive (im_nonpos_of_lower direction lower)] at unit
  calc
    direction.value.im = Fraction.abs direction.value.re -
        (Fraction.abs direction.value.re + -direction.value.im) := by ring1
    _ = Fraction.abs direction.value.re - 1 := congrArg (fun value => Fraction.abs direction.value.re - value) unit

/-- Within the first half, the real coordinate determines the original normalized direction. -/
theorem eq_of_re_eq_upper (left right : Direction parameter) (leftUpper : left.Upper) (rightUpper : right.Upper)
    (same : left.value.re = right.value.re) : left = right := by
  apply Direction.ext
  apply Pair.ext same
  rewrite [im_of_upper left leftUpper, im_of_upper right rightUpper, same]
  rfl

/-- Within the second half, the real coordinate determines the original normalized direction. -/
theorem eq_of_re_eq_lower (left right : Direction parameter) (leftLower : ¬ left.Upper) (rightLower : ¬ right.Upper)
    (same : left.value.re = right.value.re) : left = right := by
  apply Direction.ext
  apply Pair.ext same
  rewrite [im_of_lower left leftLower, im_of_lower right rightLower, same]
  rfl

/-- Reversing the original directions negates their oriented determinant. -/
theorem cross_reverse (left right : Direction parameter) : cross right left = -cross left right := by
  unfold cross
  ring1

/-- Applying a half turn to both original directions preserves their determinant. -/
theorem cross_opposite (left right : Direction parameter) : cross left.opposite right.opposite = cross left right := by
  change (-left.value.re) * (-right.value.im) - (-left.value.im) * (-right.value.re) = cross left right
  unfold cross
  ring1

/-- A first-half direction on the nonpositive real side has positive imaginary coordinate. -/
private theorem im_pos_of_upper_nonpos (direction : Direction parameter) (upper : direction.Upper)
    (nonpositive : direction.value.re ≤ 0) : 0 < direction.value.im := by
  rcases upper with positive | ⟨_, realPositive⟩
  · exact positive
  · exact False.elim (realPositive.not_ge nonpositive)

/-- Mixed real signs in the first half compare by the original real coordinates. -/
private theorem cross_pos_mixed_upper (left right : Direction parameter)
    (leftUpper : left.Upper) (rightUpper : right.Upper)
    (leftNonnegative : 0 ≤ left.value.re) (rightNonpositive : right.value.re ≤ 0) :
    0 < cross left right ↔ right.value.re < left.value.re := by
  have decomposition : cross left right =
      left.value.re * right.value.im + (-right.value.re) * left.value.im := by unfold cross; ring1
  constructor
  · intro positive
    refine ⟨rightNonpositive.trans leftNonnegative, ?_⟩
    intro reverse
    have leftZero : left.value.re = 0 := Basic.le_antisymm _ _
      (reverse.trans rightNonpositive) leftNonnegative
    have rightZero : right.value.re = 0 := Basic.le_antisymm _ _ rightNonpositive
      (leftNonnegative.trans reverse)
    unfold cross at positive
    rewrite [leftZero, rightZero, zero_mul, mul_zero, sub_self] at positive
    exact positive.false
  · intro less
    rewrite [decomposition]
    have imaginaryPositive := im_pos_of_upper_nonpos right rightUpper rightNonpositive
    have negativeRealNonnegative := Arithmetic.neg_le_neg_direct rightNonpositive
    rewrite [neg_zero] at negativeRealNonnegative
    by_cases realPositive : 0 < left.value.re
    · exact Arithmetic.add_pos_of_pos_of_nonneg_direct
        (Arithmetic.mul_pos_direct realPositive imaginaryPositive)
        (Arithmetic.mul_nonneg_direct negativeRealNonnegative (im_nonneg_of_upper left leftUpper))
    · have leftZero := Basic.le_antisymm _ _ (Arithmetic.le_of_not_gt_direct realPositive) leftNonnegative
      have rightNegative : right.value.re < 0 := less.trans_eq leftZero
      have negativeRealPositive := Arithmetic.neg_lt_neg_direct rightNegative
      rewrite [neg_zero] at negativeRealPositive
      rewrite [leftZero, zero_mul, zero_add]
      exact Arithmetic.mul_pos_direct negativeRealPositive
        (im_pos_of_upper_nonpos left leftUpper (leftZero ▸ Basic.le_refl 0))

/-- Determinant order in the first half is exactly descending real-coordinate order. -/
theorem cross_pos_iff_upper (left right : Direction parameter) (leftUpper : left.Upper) (rightUpper : right.Upper) :
    0 < cross left right ↔ right.value.re < left.value.re := by
  by_cases leftNonnegative : 0 ≤ left.value.re
  · by_cases rightNonnegative : 0 ≤ right.value.re
    · have firstImaginary : left.value.im = 1 - left.value.re :=
        (im_of_upper left leftUpper).trans (congrArg (fun value => 1 - value)
          (Bounds.Abs.abs_of_nonnegative leftNonnegative))
      have secondImaginary : right.value.im = 1 - right.value.re :=
        (im_of_upper right rightUpper).trans (congrArg (fun value => 1 - value)
          (Bounds.Abs.abs_of_nonnegative rightNonnegative))
      have determinant : cross left right = left.value.re - right.value.re := by
        unfold cross
        rewrite [firstImaginary, secondImaginary]
        ring1
      constructor
      · intro positive
        rewrite [determinant] at positive
        exact Arithmetic.lt_of_sub_pos_direct positive
      · intro less
        rewrite [determinant]
        exact Arithmetic.sub_pos_direct less

    · exact cross_pos_mixed_upper left right leftUpper rightUpper leftNonnegative
        (Arithmetic.lt_of_not_ge_direct rightNonnegative).le
  · have leftNonpositive := (Arithmetic.lt_of_not_ge_direct leftNonnegative).le
    by_cases rightNonnegative : 0 ≤ right.value.re
    · have reversed := cross_pos_mixed_upper right left rightUpper leftUpper rightNonnegative leftNonpositive
      constructor
      · intro positive
        have nonnegative : 0 ≤ cross right left := by
          by_cases same : right.value.re = left.value.re
          · have equal := eq_of_re_eq_upper right left rightUpper leftUpper same
            rewrite [equal]
            change (0 : Rational) ≤ left.value.re * left.value.im - left.value.im * left.value.re
            have zero : left.value.re * left.value.im - left.value.im * left.value.re = 0 := by ring1
            rewrite [zero]
            exact Basic.le_refl 0
          · have less : left.value.re < right.value.re :=
              ⟨leftNonpositive.trans rightNonnegative, fun reverse => same
                (Basic.le_antisymm _ _ reverse (leftNonpositive.trans rightNonnegative))⟩
            exact (reversed.mpr less).le
        rewrite [cross_reverse] at nonnegative
        have nonpositive := Arithmetic.neg_le_neg_direct nonnegative
        rewrite [neg_neg, neg_zero] at nonpositive
        exact False.elim (positive.not_ge nonpositive)
      · intro less
        exact False.elim (less.not_ge (leftNonpositive.trans rightNonnegative))
    · have rightNonpositive := (Arithmetic.lt_of_not_ge_direct rightNonnegative).le
      have firstImaginary : left.value.im = 1 + left.value.re := by
        rewrite [im_of_upper left leftUpper, Bounds.Abs.abs_of_nonpositive leftNonpositive]
        ring1
      have secondImaginary : right.value.im = 1 + right.value.re := by
        rewrite [im_of_upper right rightUpper, Bounds.Abs.abs_of_nonpositive rightNonpositive]
        ring1
      have determinant : cross left right = left.value.re - right.value.re := by
        unfold cross
        rewrite [firstImaginary, secondImaginary]
        ring1
      constructor
      · intro positive
        rewrite [determinant] at positive
        exact Arithmetic.lt_of_sub_pos_direct positive
      · intro less
        rewrite [determinant]
        exact Arithmetic.sub_pos_direct less

/-- A first-half ray has its opposite outside that same half-open half turn. -/
private theorem not_upper_opposite (direction : Direction parameter) (upper : direction.Upper) :
    ¬ direction.opposite.Upper := by
  have negativeImaginaryNonpositive := Arithmetic.neg_le_neg_direct (im_nonneg_of_upper direction upper)
  rewrite [neg_zero] at negativeImaginaryNonpositive
  intro oppositeUpper
  rcases oppositeUpper with oppositeImaginaryPositive | ⟨oppositeImaginaryZero, oppositeRealPositive⟩
  · change (0 : Rational) < -direction.value.im at oppositeImaginaryPositive
    exact oppositeImaginaryPositive.not_ge negativeImaginaryNonpositive
  · change -direction.value.im = 0 at oppositeImaginaryZero
    have imaginaryZero := congrArg Neg.neg oppositeImaginaryZero
    rewrite [neg_neg, neg_zero] at imaginaryZero
    rcases upper with imaginaryPositive | ⟨_, realPositive⟩
    · rewrite [imaginaryZero] at imaginaryPositive
      exact imaginaryPositive.false
    · have oppositeRealNegative := Arithmetic.neg_lt_neg_direct realPositive
      rewrite [neg_zero] at oppositeRealNegative
      change (0 : Rational) < -direction.value.re at oppositeRealPositive
      exact oppositeRealPositive.not_ge oppositeRealNegative.le

/-- The half turn interchanges the two halves, including their opposite-axis endpoints. -/
theorem upper_opposite_iff (direction : Direction parameter) : direction.opposite.Upper ↔ ¬ direction.Upper := by
  constructor
  · intro oppositeUpper upper
    exact not_upper_opposite direction upper oppositeUpper
  · intro lower
    rcases lt_trichotomy direction.value.im 0 with imaginaryNegative | imaginaryZero | imaginaryPositive
    · have oppositePositive := Arithmetic.neg_lt_neg_direct imaginaryNegative
      rewrite [neg_zero] at oppositePositive
      exact .inl oppositePositive
    · rcases lt_trichotomy direction.value.re 0 with realNegative | realZero | realPositive
      · have oppositeRealPositive := Arithmetic.neg_lt_neg_direct realNegative
        rewrite [neg_zero] at oppositeRealPositive
        apply Or.inr
        constructor
        · change -direction.value.im = 0
          rewrite [imaginaryZero, neg_zero]
          rfl
        · exact oppositeRealPositive
      · exact False.elim (direction.nonzero (Pair.ext realZero imaginaryZero))
      · exact False.elim (lower (.inr ⟨imaginaryZero, realPositive⟩))
    · exact False.elim (lower (.inl imaginaryPositive))

/-- Determinant order in the second half is exactly ascending real-coordinate order. -/
theorem cross_pos_iff_lower (left right : Direction parameter) (leftLower : ¬ left.Upper)
    (rightLower : ¬ right.Upper) : 0 < cross left right ↔ left.value.re < right.value.re := by
  have leftOpposite := (upper_opposite_iff left).mpr leftLower
  have rightOpposite := (upper_opposite_iff right).mpr rightLower
  have firstHalf := cross_pos_iff_upper left.opposite right.opposite leftOpposite rightOpposite
  constructor
  · intro positive
    have transported : 0 < cross left.opposite right.opposite := by
      rewrite [cross_opposite]
      exact positive
    have reverse := firstHalf.mp transported
    change -right.value.re < -left.value.re at reverse
    have original := Arithmetic.neg_lt_neg_direct reverse
    rewrite [neg_neg, neg_neg] at original
    exact original
  · intro less
    have reverse := Arithmetic.neg_lt_neg_direct less
    have transported := firstHalf.mpr reverse
    rewrite [cross_opposite] at transported
    exact transported

/-- The sign/determinant cut order agrees with the two half-plane coordinate orders. -/
theorem before_iff_coordinates (left right : Direction parameter) : Before left right ↔
    (left.Upper ∧ ¬ right.Upper) ∨
      (left.Upper ∧ right.Upper ∧ right.value.re < left.value.re) ∨
        (¬ left.Upper ∧ ¬ right.Upper ∧ left.value.re < right.value.re) := by
  constructor
  · intro before
    rcases before with crossing | ⟨sameHalf, determinantPositive⟩
    · exact .inl crossing
    · by_cases leftUpper : left.Upper
      · have rightUpper := sameHalf.mp leftUpper
        exact .inr (.inl ⟨leftUpper, rightUpper,
          (cross_pos_iff_upper left right leftUpper rightUpper).mp determinantPositive⟩)
      · have rightLower : ¬ right.Upper := fun upper => leftUpper (sameHalf.mpr upper)
        exact .inr (.inr ⟨leftUpper, rightLower,
          (cross_pos_iff_lower left right leftUpper rightLower).mp determinantPositive⟩)
  · intro before
    rcases before with crossing | ⟨leftUpper, rightUpper, less⟩ | ⟨leftLower, rightLower, less⟩
    · exact .inl crossing
    · exact .inr ⟨⟨fun _ => rightUpper, fun _ => leftUpper⟩,
        (cross_pos_iff_upper left right leftUpper rightUpper).mpr less⟩
    · exact .inr ⟨⟨fun upper => False.elim (leftLower upper), fun upper => False.elim (rightLower upper)⟩,
        (cross_pos_iff_lower left right leftLower rightLower).mpr less⟩

/-- No original normalized ray precedes itself at the cut. -/
theorem before_irrefl (direction : Direction parameter) : ¬ Before direction direction := by
  intro before
  rcases (before_iff_coordinates direction direction).mp before with crossing | firstHalf | secondHalf
  · exact crossing.2 crossing.1
  · exact lt_irrefl _ firstHalf.2.2
  · exact lt_irrefl _ secondHalf.2.2

/-- Directed order at the cut is transitive on the original normalized rays. -/
theorem before_trans (first middle last : Direction parameter)
    (firstMiddle : Before first middle) (middleLast : Before middle last) : Before first last := by
  apply (before_iff_coordinates first last).mpr
  have firstOrder := (before_iff_coordinates first middle).mp firstMiddle
  have lastOrder := (before_iff_coordinates middle last).mp middleLast
  rcases firstOrder with crossing | firstHalf | secondHalf
  · rcases lastOrder with nextCrossing | nextFirstHalf | nextSecondHalf
    · exact False.elim (crossing.2 nextCrossing.1)
    · exact False.elim (crossing.2 nextFirstHalf.1)
    · exact .inl ⟨crossing.1, nextSecondHalf.2.1⟩
  · rcases lastOrder with nextCrossing | nextFirstHalf | nextSecondHalf
    · exact .inl ⟨firstHalf.1, nextCrossing.2⟩
    · exact .inr (.inl ⟨firstHalf.1, nextFirstHalf.2.1, nextFirstHalf.2.2.trans firstHalf.2.2⟩)
    · exact False.elim (nextSecondHalf.1 firstHalf.2.1)
  · rcases lastOrder with nextCrossing | nextFirstHalf | nextSecondHalf
    · exact False.elim (secondHalf.2.1 nextCrossing.1)
    · exact False.elim (secondHalf.2.1 nextFirstHalf.1)
    · exact .inr (.inr ⟨secondHalf.1, nextSecondHalf.2.1, secondHalf.2.2.trans nextSecondHalf.2.2⟩)

/-- Reversing a strict cut comparison gives a proved negative comparison. -/
theorem before_asymm (left right : Direction parameter) (before : Before left right) : ¬ Before right left :=
  fun reverse => before_irrefl left (before_trans left right left before reverse)

/-- Every two original normalized rays are strictly ordered or literally equal. -/
theorem before_trichotomy (left right : Direction parameter) :
    Before left right ∨ left = right ∨ Before right left := by
  by_cases leftUpper : left.Upper
  · by_cases rightUpper : right.Upper
    · rcases lt_trichotomy right.value.re left.value.re with less | same | reverse
      · exact .inl ((before_iff_coordinates left right).mpr (.inr (.inl ⟨leftUpper, rightUpper, less⟩)))
      · exact .inr (.inl (eq_of_re_eq_upper left right leftUpper rightUpper same.symm))
      · exact .inr (.inr ((before_iff_coordinates right left).mpr (.inr (.inl ⟨rightUpper, leftUpper, reverse⟩))))
    · exact .inl (.inl ⟨leftUpper, rightUpper⟩)
  · by_cases rightUpper : right.Upper
    · exact .inr (.inr (.inl ⟨rightUpper, leftUpper⟩))
    · rcases lt_trichotomy left.value.re right.value.re with less | same | reverse
      · exact .inl ((before_iff_coordinates left right).mpr (.inr (.inr ⟨leftUpper, rightUpper, less⟩)))
      · exact .inr (.inl (eq_of_re_eq_lower left right leftUpper rightUpper same))
      · exact .inr (.inr ((before_iff_coordinates right left).mpr (.inr (.inr ⟨rightUpper, leftUpper, reverse⟩))))

/-- The initial positive real ray belongs to the first half-open half turn. -/
theorem upper_one : (one : Direction parameter).Upper := by
  apply Or.inr
  constructor
  · rfl
  · change (0 : Rational) < 1
    decide

/-- The terminal opposite real ray belongs to the second half-open half turn. -/
theorem not_upper_opposite_one : ¬ (one : Direction parameter).opposite.Upper :=
  not_upper_opposite one upper_one

/-- No normalized ray precedes the initial positive real ray. -/
theorem not_before_one (direction : Direction parameter) : ¬ Before direction one := by
  intro before
  rcases before with crossing | ⟨sameHalf, positive⟩
  · exact crossing.2 upper_one
  · have directionUpper := sameHalf.mpr upper_one
    change (0 : Rational) < direction.value.re * 0 - direction.value.im * 1 at positive
    rewrite [mul_zero, mul_one, zero_sub] at positive
    have reversed := Arithmetic.neg_le_neg_direct (im_nonneg_of_upper direction directionUpper)
    rewrite [neg_zero] at reversed
    exact positive.not_ge reversed

/-- Every ray distinct from the initial one strictly follows it at the cut. -/
theorem one_before_iff (direction : Direction parameter) : Before one direction ↔ direction ≠ one := by
  constructor
  · intro before same
    cases same
    exact before_irrefl one before
  · intro different
    rcases before_trichotomy one direction with before | same | reverse
    · exact before
    · exact False.elim (different same.symm)
    · exact False.elim (not_before_one direction reverse)

/-- A ray has zero determinant with itself. -/
theorem cross_self (direction : Direction parameter) : cross direction direction = 0 := by
  unfold cross
  ring1

/-- Reversing one original ray negates its determinant with the other ray. -/
theorem cross_opposite_right (left right : Direction parameter) : cross left right.opposite = -cross left right := by
  change left.value.re * -right.value.im - left.value.im * -right.value.re = -cross left right
  unfold cross
  ring1

/-- A zero determinant in one half excludes a strict cut comparison. -/
private theorem not_before_of_cross_zero (left right : Direction parameter)
    (sameHalf : left.Upper ↔ right.Upper) (zero : cross left right = 0) : ¬ Before left right := by
  intro before
  rcases before with crossing | ⟨_, positive⟩
  · exact crossing.2 (sameHalf.mp crossing.1)
  · rewrite [zero] at positive
    exact positive.false

/-- A zero determinant in one half identifies the original normalized rays. -/
private theorem eq_of_cross_zero_same_half (left right : Direction parameter)
    (sameHalf : left.Upper ↔ right.Upper) (zero : cross left right = 0) : left = right := by
  have reverseZero : cross right left = 0 := by
    rewrite [cross_reverse, zero, neg_zero]
    rfl
  rcases before_trichotomy left right with before | same | reverse
  · exact False.elim (not_before_of_cross_zero left right sameHalf zero before)
  · exact same
  · exact False.elim (not_before_of_cross_zero right left sameHalf.symm reverseZero reverse)

/-- Zero determinant means precisely coincidence or the original opposite ray.

The half-open cut distinguishes these two cases even at all four axes; no
unoriented projective-line identification is imposed.
-/
theorem cross_zero_iff (left right : Direction parameter) :
    cross left right = 0 ↔ left = right ∨ left = right.opposite := by
  constructor
  · intro zero
    have oppositeZero : cross left right.opposite = 0 := by
      rewrite [cross_opposite_right, zero, neg_zero]
      rfl
    by_cases leftUpper : left.Upper
    · by_cases rightUpper : right.Upper
      · exact .inl (eq_of_cross_zero_same_half left right ⟨fun _ => rightUpper, fun _ => leftUpper⟩ zero)
      · have oppositeUpper := (upper_opposite_iff right).mpr rightUpper
        exact .inr (eq_of_cross_zero_same_half left right.opposite
          ⟨fun _ => oppositeUpper, fun _ => leftUpper⟩ oppositeZero)
    · by_cases rightUpper : right.Upper
      · have oppositeLower := not_upper_opposite right rightUpper
        exact .inr (eq_of_cross_zero_same_half left right.opposite
          ⟨fun upper => False.elim (leftUpper upper), fun upper => False.elim (oppositeLower upper)⟩ oppositeZero)
      · exact .inl (eq_of_cross_zero_same_half left right
          ⟨fun upper => False.elim (leftUpper upper), fun upper => False.elim (rightUpper upper)⟩ zero)
  · intro aligned
    rcases aligned with same | opposite
    · rewrite [same]
      exact cross_self right
    · rewrite [opposite]
      have reverse := cross_reverse right right.opposite
      rewrite [cross_opposite_right, cross_self, neg_zero, neg_zero] at reverse
      exact reverse

end Purelib.Geometry.Rational.Plane.Turn.Direction
