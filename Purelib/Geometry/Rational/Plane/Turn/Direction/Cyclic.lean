module

public import Purelib.Geometry.Rational.Plane.Turn.Direction.Orientation
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Algebra.Group.Negation
import Purelib.Tactic.QuotientFreeOmega

/-!
# Cyclic orientation of original rational rays

Two positive successive determinants certify the cyclic orientation of three
distinct rays, including antipodal pairs. The half-open cut gives the same
orientation through its three cyclic orderings. Same-parameter composition
preserves this geometric orientation by the original determinant scale laws.
-/

public section

namespace Purelib.Geometry.Rational.Plane.Turn.Direction

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order

attribute [local instance high] Purelib.Algebra.Group.Negation.subNegZeroMonoid

variable {parameter : Rational}

/-- Three distinct original rays have positive cyclic orientation when two successive determinants are positive. -/
@[expose] def Cyclic (first middle last : Direction parameter) : Prop :=
  (0 < cross first middle ∧ 0 < cross middle last) ∨
    (0 < cross middle last ∧ 0 < cross last first) ∨
      (0 < cross last first ∧ 0 < cross first middle)

/-- Decide cyclic orientation from the three original rational determinants. -/
instance cyclicDecidable (first middle last : Direction parameter) : Decidable (Cyclic first middle last) :=
  inferInstanceAs (Decidable ((0 < cross first middle ∧ 0 < cross middle last) ∨
    (0 < cross middle last ∧ 0 < cross last first) ∨ (0 < cross last first ∧ 0 < cross first middle)))

/-- Cyclically permuting the original occurrences preserves their orientation. -/
theorem cyclic_rotate (first middle last : Direction parameter) :
    Cyclic first middle last ↔ Cyclic middle last first := by
  constructor
  · intro orientation
    rcases orientation with firstPair | middlePair | lastPair
    · exact .inr (.inr firstPair)
    · exact .inl middlePair
    · exact .inr (.inl lastPair)
  · intro orientation
    rcases orientation with middlePair | lastPair | firstPair
    · exact .inr (.inl middlePair)
    · exact .inr (.inr lastPair)
    · exact .inl firstPair

/-- A positive scalar and its negation cannot both be positive. -/
private theorem positive_neg_conflict (value : Rational) (positive : 0 < value) (negated : 0 < -value) : False := by
  have negative := Arithmetic.neg_lt_neg_direct positive
  rewrite [neg_zero] at negative
  exact negated.not_ge negative.le

/-- Reversing the original three occurrences cannot preserve their positive cyclic orientation. -/
theorem not_cyclic_reverse (first middle last : Direction parameter) (orientation : Cyclic first middle last) :
    ¬ Cyclic first last middle := by
  intro reverse
  unfold Cyclic at reverse
  rewrite [cross_reverse last first, cross_reverse middle last, cross_reverse first middle] at reverse
  rcases orientation with firstPair | middlePair | lastPair
  · rcases reverse with reversedLast | reversedMiddle | reversedFirst
    · exact positive_neg_conflict _ firstPair.2 reversedLast.2
    · exact positive_neg_conflict _ firstPair.2 reversedMiddle.1
    · exact positive_neg_conflict _ firstPair.1 reversedFirst.1
  · rcases reverse with reversedLast | reversedMiddle | reversedFirst
    · exact positive_neg_conflict _ middlePair.2 reversedLast.1
    · exact positive_neg_conflict _ middlePair.1 reversedMiddle.1
    · exact positive_neg_conflict _ middlePair.2 reversedFirst.2
  · rcases reverse with reversedLast | reversedMiddle | reversedFirst
    · exact positive_neg_conflict _ lastPair.1 reversedLast.1
    · exact positive_neg_conflict _ lastPair.2 reversedMiddle.2
    · exact positive_neg_conflict _ lastPair.2 reversedFirst.1

/-- Positive cyclic orientation excludes equality of the first two original rays. -/
theorem cyclic_ne_first_middle (first middle last : Direction parameter) (orientation : Cyclic first middle last) :
    first ≠ middle := by
  intro same
  cases same
  exact not_cyclic_reverse first first last orientation ((cyclic_rotate first first last).mp orientation)

/-- Positive cyclic orientation excludes equality of the last two original rays. -/
theorem cyclic_ne_middle_last (first middle last : Direction parameter) (orientation : Cyclic first middle last) :
    middle ≠ last :=
  cyclic_ne_first_middle middle last first ((cyclic_rotate first middle last).mp orientation)

/-- Positive cyclic orientation excludes equality of the last and first original rays. -/
theorem cyclic_ne_last_first (first middle last : Direction parameter) (orientation : Cyclic first middle last) :
    last ≠ first :=
  cyclic_ne_first_middle last first middle ((cyclic_rotate middle last first).mp
    ((cyclic_rotate first middle last).mp orientation))

/-- Inside the same half, the strict cut comparison is exactly determinant positivity. -/
private theorem before_same_half (left right : Direction parameter) (sameHalf : left.Upper ↔ right.Upper) :
    Before left right ↔ 0 < cross left right := by
  constructor
  · intro before
    rcases before with crossing | ⟨_, positive⟩
    · exact False.elim (crossing.2 (sameHalf.mp crossing.1))
    · exact positive
  · intro positive
    exact .inr ⟨sameHalf, positive⟩

/-- Applying a half turn preserves a same-half strict comparison in the opposite half. -/
private theorem before_opposite_same_half (left right : Direction parameter)
    (sameHalf : left.Upper ↔ right.Upper) (before : Before left right) : Before left.opposite right.opposite := by
  have oppositeSame : left.opposite.Upper ↔ right.opposite.Upper := by
    constructor
    · intro leftOpposite
      apply (upper_opposite_iff right).mpr
      intro rightUpper
      exact (upper_opposite_iff left).mp leftOpposite (sameHalf.mpr rightUpper)
    · intro rightOpposite
      apply (upper_opposite_iff left).mpr
      intro leftUpper
      exact (upper_opposite_iff right).mp rightOpposite (sameHalf.mp leftUpper)
  apply (before_same_half _ _ oppositeSame).mpr
  rewrite [cross_opposite]
  exact (before_same_half left right sameHalf).mp before

/-- Nonnegative determinant in the same half gives the strict comparison or literal equality. -/
private theorem before_or_eq_of_cross_nonneg (left right : Direction parameter)
    (sameHalf : left.Upper ↔ right.Upper) (nonnegative : 0 ≤ cross left right) : Before left right ∨ left = right := by
  rcases before_trichotomy left right with before | same | reverse
  · exact .inl before
  · exact .inr same
  · have reversePositive := (before_same_half right left sameHalf.symm).mp reverse
    rewrite [cross_reverse] at reversePositive
    have negative := Arithmetic.neg_lt_neg_direct reversePositive
    rewrite [neg_zero, neg_neg] at negative
    exact False.elim (negative.not_ge nonnegative)

/-- A strictly ordered triple in the cut has the same positive determinant-based cyclic orientation. -/
theorem cyclic_of_before (first middle last : Direction parameter)
    (firstMiddle : Before first middle) (middleLast : Before middle last) : Cyclic first middle last := by
  rcases firstMiddle with crossing | ⟨sameFirst, firstPositive⟩
  · rcases middleLast with nextCrossing | ⟨sameLast, lastPositive⟩
    · exact False.elim (crossing.2 nextCrossing.1)
    · have lastLower : ¬ last.Upper := fun upper => crossing.2 (sameLast.mpr upper)
      by_cases closingPositive : 0 < cross last first
      · exact .inr (.inl ⟨lastPositive, closingPositive⟩)
      · have oppositeLower : ¬ first.opposite.Upper := fun upper =>
          (upper_opposite_iff first).mp upper crossing.1
        have sameClosing : last.Upper ↔ first.opposite.Upper :=
          ⟨fun upper => False.elim (lastLower upper), fun upper => False.elim (oppositeLower upper)⟩
        have nonnegative : 0 ≤ cross last first.opposite := by
          rewrite [cross_opposite_right]
          have negated := Arithmetic.neg_le_neg_direct (Arithmetic.le_of_not_gt_direct closingPositive)
          rewrite [neg_zero] at negated
          exact negated
        have order := before_or_eq_of_cross_nonneg last first.opposite sameClosing nonnegative
        have lastBefore : Before middle last := .inr ⟨sameLast, lastPositive⟩
        have middleOpposite : Before middle first.opposite := by
          rcases order with before | same
          · exact before_trans middle last first.opposite lastBefore before
          · exact same ▸ lastBefore
        have sameMiddle : middle.Upper ↔ first.opposite.Upper :=
          ⟨fun upper => False.elim (crossing.2 upper), fun upper => False.elim (oppositeLower upper)⟩
        have opening := (before_same_half middle first.opposite sameMiddle).mp middleOpposite
        rewrite [cross_opposite_right, cross_reverse first middle, neg_neg] at opening
        exact .inl ⟨opening, lastPositive⟩
  · rcases middleLast with nextCrossing | ⟨_, lastPositive⟩
    · have firstUpper := sameFirst.mpr nextCrossing.1
      by_cases nextPositive : 0 < cross middle last
      · exact .inl ⟨firstPositive, nextPositive⟩
      · have firstOppositeLower : ¬ first.opposite.Upper := fun upper =>
          (upper_opposite_iff first).mp upper firstUpper
        have middleOppositeLower : ¬ middle.opposite.Upper := fun upper =>
          (upper_opposite_iff middle).mp upper nextCrossing.1
        have oppositeBefore := before_opposite_same_half first middle sameFirst (.inr ⟨sameFirst, firstPositive⟩)
        have sameClosing : middle.opposite.Upper ↔ last.Upper :=
          ⟨fun upper => False.elim (middleOppositeLower upper), fun upper => False.elim (nextCrossing.2 upper)⟩
        have nonnegative : 0 ≤ cross middle.opposite last := by
          have reverse := cross_reverse last middle.opposite
          rewrite [cross_opposite_right, cross_reverse middle last, neg_neg] at reverse
          rewrite [reverse]
          have negated := Arithmetic.neg_le_neg_direct (Arithmetic.le_of_not_gt_direct nextPositive)
          rewrite [neg_zero] at negated
          exact negated
        have order := before_or_eq_of_cross_nonneg middle.opposite last sameClosing nonnegative
        have firstLast : Before first.opposite last := by
          rcases order with before | same
          · exact before_trans _ _ _ oppositeBefore before
          · exact same ▸ oppositeBefore
        have sameFirstLast : first.opposite.Upper ↔ last.Upper :=
          ⟨fun upper => False.elim (firstOppositeLower upper), fun upper => False.elim (nextCrossing.2 upper)⟩
        have closing := (before_same_half first.opposite last sameFirstLast).mp firstLast
        have reverse := cross_reverse last first.opposite
        rewrite [cross_opposite_right, neg_neg] at reverse
        rewrite [reverse] at closing
        exact .inr (.inr ⟨closing, firstPositive⟩)
    · exact .inl ⟨firstPositive, lastPositive⟩

/-- The original determinant criterion is exactly the three cyclic cut-orderings. -/
theorem cyclic_iff_before (first middle last : Direction parameter) : Cyclic first middle last ↔
    (Before first middle ∧ Before middle last) ∨
      (Before middle last ∧ Before last first) ∨ (Before last first ∧ Before first middle) := by
  constructor
  · intro orientation
    rcases before_trichotomy first middle with firstMiddle | same | middleFirst
    · rcases before_trichotomy middle last with middleLast | same | lastMiddle
      · exact .inl ⟨firstMiddle, middleLast⟩
      · exact False.elim (cyclic_ne_middle_last first middle last orientation same)
      · rcases before_trichotomy last first with lastFirst | same | firstLast
        · exact .inr (.inr ⟨lastFirst, firstMiddle⟩)
        · exact False.elim (cyclic_ne_last_first first middle last orientation same)
        · exact False.elim (not_cyclic_reverse first middle last orientation
            (cyclic_of_before first last middle firstLast lastMiddle))
    · exact False.elim (cyclic_ne_first_middle first middle last orientation same)
    · rcases before_trichotomy first last with firstLast | same | lastFirst
      · have reverse := (cyclic_rotate middle first last).mp
          (cyclic_of_before middle first last middleFirst firstLast)
        exact False.elim (not_cyclic_reverse first middle last orientation reverse)
      · exact False.elim (cyclic_ne_last_first first middle last orientation same.symm)
      · rcases before_trichotomy middle last with middleLast | same | lastMiddle
        · exact .inr (.inl ⟨middleLast, lastFirst⟩)
        · exact False.elim (cyclic_ne_middle_last first middle last orientation same)
        · have reverse := (cyclic_rotate first last middle).mpr
            (cyclic_of_before last middle first lastMiddle middleFirst)
          exact False.elim (not_cyclic_reverse first middle last orientation reverse)
  · intro orders
    rcases orders with firstOrder | middleOrder | lastOrder
    · exact cyclic_of_before first middle last firstOrder.1 firstOrder.2
    · exact (cyclic_rotate first middle last).mpr
        (cyclic_of_before middle last first middleOrder.1 middleOrder.2)
    · exact (cyclic_rotate first middle last).mpr ((cyclic_rotate middle last first).mpr
        (cyclic_of_before last first middle lastOrder.1 lastOrder.2))

/-- Same-positive-parameter composition preserves and reflects the actual cyclic orientation. -/
theorem cyclic_multiply_iff (positive : 0 < parameter) (base first middle last : Direction parameter) :
    Cyclic (multiply positive base first) (multiply positive base middle) (multiply positive base last) ↔
      Cyclic first middle last := by
  have firstPair := cross_multiply_pos_iff positive base first middle
  have middlePair := cross_multiply_pos_iff positive base middle last
  have lastPair := cross_multiply_pos_iff positive base last first
  constructor
  · intro orientation
    rcases orientation with firstOrder | middleOrder | lastOrder
    · exact .inl ⟨firstPair.mp firstOrder.1, middlePair.mp firstOrder.2⟩
    · exact .inr (.inl ⟨middlePair.mp middleOrder.1, lastPair.mp middleOrder.2⟩)
    · exact .inr (.inr ⟨lastPair.mp lastOrder.1, firstPair.mp lastOrder.2⟩)
  · intro orientation
    rcases orientation with firstOrder | middleOrder | lastOrder
    · exact .inl ⟨firstPair.mpr firstOrder.1, middlePair.mpr firstOrder.2⟩
    · exact .inr (.inl ⟨middlePair.mpr middleOrder.1, lastPair.mpr middleOrder.2⟩)
    · exact .inr (.inr ⟨lastPair.mpr lastOrder.1, firstPair.mpr lastOrder.2⟩)

/-- Every original triple is cyclic, has a repeated ray, or has the reversed cyclic orientation. -/
theorem cyclic_cases (first middle last : Direction parameter) :
    Cyclic first middle last ∨ first = middle ∨ middle = last ∨ last = first ∨ Cyclic first last middle := by
  rcases before_trichotomy first middle with firstMiddle | same | middleFirst
  · rcases before_trichotomy middle last with middleLast | same | lastMiddle
    · exact .inl (cyclic_of_before first middle last firstMiddle middleLast)
    · exact .inr (.inr (.inl same))
    · rcases before_trichotomy first last with firstLast | same | lastFirst
      · exact .inr (.inr (.inr (.inr (cyclic_of_before first last middle firstLast lastMiddle))))
      · exact .inr (.inr (.inr (.inl same.symm)))
      · exact .inl ((cyclic_rotate first middle last).mpr ((cyclic_rotate middle last first).mpr
          (cyclic_of_before last first middle lastFirst firstMiddle)))
  · exact .inr (.inl same)
  · rcases before_trichotomy first last with firstLast | same | lastFirst
    · exact .inr (.inr (.inr (.inr ((cyclic_rotate middle first last).mp
        (cyclic_of_before middle first last middleFirst firstLast)))))
    · exact .inr (.inr (.inr (.inl same.symm)))
    · rcases before_trichotomy middle last with middleLast | same | lastMiddle
      · exact .inl ((cyclic_rotate first middle last).mpr
          (cyclic_of_before middle last first middleLast lastFirst))
      · exact .inr (.inr (.inl same))
      · exact .inr (.inr (.inr (.inr ((cyclic_rotate first last middle).mpr
          (cyclic_of_before last middle first lastMiddle middleFirst)))))

/-- The signed strict comparison of two original rays at the retained cut. -/
@[expose] def orderSign (left right : Direction parameter) : Int :=
  if Before left right then 1 else if Before right left then -1 else 0

/-- A strict forward cut comparison has signed value one. -/
theorem orderSign_of_before (left right : Direction parameter) (before : Before left right) :
    orderSign left right = 1 := by
  unfold orderSign
  rewrite [ite_eq_left before]
  rfl

/-- Reversing the original ray comparison negates its signed value. -/
theorem orderSign_reverse (left right : Direction parameter) : orderSign right left = -orderSign left right := by
  unfold orderSign
  by_cases forward : Before left right
  · have reverse := before_asymm left right forward
    rewrite [ite_eq_left forward, ite_eq_right reverse, ite_eq_left forward]
    decide
  · by_cases reverse : Before right left
    · rewrite [ite_eq_right forward, ite_eq_left reverse, ite_eq_left reverse, ite_eq_right forward]
      rfl
    · rewrite [ite_eq_right forward, ite_eq_right reverse, ite_eq_right reverse, ite_eq_right forward]
      rfl

/-- A repeated original ray has signed comparison zero. -/
theorem orderSign_self (direction : Direction parameter) : orderSign direction direction = 0 := by
  unfold orderSign
  rewrite [ite_eq_right (before_irrefl direction), ite_eq_right (before_irrefl direction)]
  rfl

/-- The integer orientation index computed from the three original cut comparisons. -/
@[expose] def orientationIndex (first middle last : Direction parameter) : Int :=
  orderSign first middle + orderSign middle last - orderSign first last

/-- Cyclically permuting the original rays preserves their integer orientation index. -/
theorem orientationIndex_rotate (first middle last : Direction parameter) :
    orientationIndex first middle last = orientationIndex middle last first := by
  unfold orientationIndex
  rewrite [orderSign_reverse first last, orderSign_reverse first middle]
  omega0

/-- Reversing the last two original rays negates their integer orientation index. -/
theorem orientationIndex_reverse (first middle last : Direction parameter) :
    orientationIndex first middle last = -orientationIndex first last middle := by
  unfold orientationIndex
  rewrite [orderSign_reverse middle last]
  omega0

/-- A repeated first and middle ray gives orientation index zero. -/
theorem orientationIndex_repeat_first (first last : Direction parameter) : orientationIndex first first last = 0 := by
  unfold orientationIndex
  rewrite [orderSign_self]
  omega0

/-- A repeated middle and last ray gives orientation index zero. -/
theorem orientationIndex_repeat_last (first last : Direction parameter) : orientationIndex first last last = 0 := by
  unfold orientationIndex
  rewrite [orderSign_self]
  omega0

/-- A repeated first and last ray gives orientation index zero. -/
theorem orientationIndex_repeat_ends (first middle : Direction parameter) :
    orientationIndex first middle first = 0 := by
  unfold orientationIndex
  rewrite [orderSign_reverse first middle, orderSign_self]
  omega0

/-- A strictly ordered original triple has orientation index one. -/
private theorem orientationIndex_of_before (first middle last : Direction parameter)
    (firstMiddle : Before first middle) (middleLast : Before middle last) :
    orientationIndex first middle last = 1 := by
  unfold orientationIndex
  rewrite [orderSign_of_before first middle firstMiddle, orderSign_of_before middle last middleLast,
    orderSign_of_before first last (before_trans first middle last firstMiddle middleLast)]
  rfl

/-- Positive geometric cyclic orientation gives integer orientation index one. -/
theorem orientationIndex_of_cyclic (first middle last : Direction parameter) (orientation : Cyclic first middle last) :
    orientationIndex first middle last = 1 := by
  rcases (cyclic_iff_before first middle last).mp orientation with firstOrder | middleOrder | lastOrder
  · exact orientationIndex_of_before first middle last firstOrder.1 firstOrder.2
  · exact (orientationIndex_rotate first middle last).trans
      (orientationIndex_of_before middle last first middleOrder.1 middleOrder.2)
  · exact ((orientationIndex_rotate first middle last).trans (orientationIndex_rotate middle last first)).trans
      (orientationIndex_of_before last first middle lastOrder.1 lastOrder.2)

/-- The integer orientation index telescopes on the four original rays. -/
theorem orientationIndex_cocycle (first second third fourth : Direction parameter) :
    orientationIndex first second third + orientationIndex first third fourth =
      orientationIndex first second fourth + orientationIndex second third fourth := by
  unfold orientationIndex
  omega0

/-- Same-positive-parameter composition preserves the actual integer orientation index. -/
theorem orientationIndex_multiply (positive : 0 < parameter) (base first middle last : Direction parameter) :
    orientationIndex (multiply positive base first) (multiply positive base middle) (multiply positive base last) =
      orientationIndex first middle last := by
  rcases cyclic_cases first middle last with orientation | same | same | same | reverse
  · rewrite [orientationIndex_of_cyclic first middle last orientation]
    exact orientationIndex_of_cyclic _ _ _ ((cyclic_multiply_iff positive base first middle last).mpr orientation)
  · cases same
    rewrite [orientationIndex_repeat_first, orientationIndex_repeat_first]
    rfl
  · cases same
    rewrite [orientationIndex_repeat_last, orientationIndex_repeat_last]
    rfl
  · cases same
    rewrite [orientationIndex_repeat_ends, orientationIndex_repeat_ends]
    rfl
  · rewrite [orientationIndex_reverse first middle last, orientationIndex_of_cyclic first last middle reverse]
    rewrite [orientationIndex_reverse (multiply positive base first) (multiply positive base middle)
      (multiply positive base last)]
    rewrite [orientationIndex_of_cyclic _ _ _ ((cyclic_multiply_iff positive base first last middle).mpr reverse)]
    rfl

end Purelib.Geometry.Rational.Plane.Turn.Direction
