module

public import Purelib.Data.Rat.Interval.Bisection.Bracket
public import Purelib.Data.Rat.Interval.Arithmetic.Width
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Root-bracket motion under a bounded change of its original scalar evaluator -/

namespace Purelib.Data.Rat.Interval.Bisection.Bracket

open Purelib.Data.Rat.Fraction (Rational)
open Fraction.Order

variable {first last : Rational → Rational}

/-- The crossed endpoints of two actual root brackets differ by at most the paid evaluator displacement.

The later map has the displayed positive secant floor on the common
domain. Both brackets retain their exact zero-straddling observations.
The comparison covers overlap and separation without a rational root.
-/
public theorem crossed_endpoints (domain : Bounds) (before : Bracket first 0) (after : Bracket last 0)
    (withinBefore : before.interval.Refines domain) (withinAfter : after.interval.Refines domain)
    {floor drift : Rational} (positive : 0 < floor) (nonnegative : 0 ≤ drift)
    (growth : ∀ {a b : Rational}, domain.Contains a → domain.Contains b → a ≤ b →
      (b - a) * floor ≤ last b - last a)
    (difference : ∀ position : Rational, domain.Contains position →
      Fraction.abs (last position - first position) ≤ drift) :
    before.interval.lower - after.interval.upper ≤ drift / floor ∧
      after.interval.lower - before.interval.upper ≤ drift / floor := by
  have fee := Field.div_nonneg_direct nonnegative positive.le
  have beforeLow : domain.Contains before.interval.lower :=
    ⟨withinBefore.1, before.interval.valid.trans withinBefore.2⟩
  have beforeHigh : domain.Contains before.interval.upper :=
    ⟨withinBefore.1.trans before.interval.valid, withinBefore.2⟩
  have afterLow : domain.Contains after.interval.lower :=
    ⟨withinAfter.1, after.interval.valid.trans withinAfter.2⟩
  have afterHigh : domain.Contains after.interval.upper :=
    ⟨withinAfter.1.trans after.interval.valid, withinAfter.2⟩
  have beforeNeg := before.lower_eq ▸ before.below
  have beforePos := before.upper_eq ▸ before.above
  have afterNeg := after.lower_eq ▸ after.below
  have afterPos := after.upper_eq ▸ after.above
  constructor
  · by_cases apart : after.interval.upper ≤ before.interval.lower
    · have crossed := growth afterHigh beforeLow apart
      have compare := Arithmetic.sub_le_sub_left_direct (beforeNeg.trans afterPos) (last before.interval.lower)
      exact (Field.le_div_iff_pos positive).mpr
        (crossed.trans (compare.trans ((Basic.le_max_left _ _).trans (difference _ beforeLow))))
    · have weak := Arithmetic.sub_le_sub_right_direct (Arithmetic.lt_of_not_ge_direct apart).le
        after.interval.upper
      exact (weak.trans_eq (by ring1)).trans fee
  · by_cases apart : before.interval.upper ≤ after.interval.lower
    · have crossed := growth beforeHigh afterLow apart
      have compare := Arithmetic.sub_le_sub_right_direct (afterNeg.trans beforePos) (last before.interval.upper)
      have flip : first before.interval.upper - last before.interval.upper =
          -(last before.interval.upper - first before.interval.upper) := by ring1
      rw [flip] at compare
      exact (Field.le_div_iff_pos positive).mpr
        (crossed.trans (compare.trans ((Basic.le_max_right _ _).trans (difference _ beforeHigh))))
    · have weak := Arithmetic.sub_le_sub_right_direct (Arithmetic.lt_of_not_ge_direct apart).le
        before.interval.upper
      exact (weak.trans_eq (by ring1)).trans fee

/-- The hull of two original brackets costs their widths plus the positive bound on their crossed endpoints. -/
public theorem hull_width_of_crossed (before after : Bounds) {motion : Rational} (nonnegative : 0 ≤ motion)
    (first : before.lower - after.upper ≤ motion) (last : after.lower - before.upper ≤ motion) :
    (Interval.Arithmetic.hull before after).width ≤ before.width + after.width + motion := by
  have tidyFirst : before.width ≤ before.width + after.width + motion := by
    calc
      _ = before.width + 0 + 0 := by ring1
      _ ≤ _ := Arithmetic.add_le_add_direct
        (Arithmetic.add_le_add_direct le_rfl after.width_nonneg) nonnegative
  have tidyLast : after.width ≤ before.width + after.width + motion := by
    calc
      _ = 0 + after.width + 0 := by ring1
      _ ≤ _ := Arithmetic.add_le_add_direct
        (Arithmetic.add_le_add_direct before.width_nonneg le_rfl) nonnegative
  unfold Bounds.width
  change max before.upper after.upper - min before.lower after.lower ≤ _
  by_cases low : before.lower ≤ after.lower
  · rw [Basic.min_eq_left low]
    by_cases high : before.upper ≤ after.upper
    · rw [Basic.max_eq_right high]
      calc
        _ = before.width + after.width + (after.lower - before.upper) := by unfold Bounds.width; ring1
        _ ≤ _ := Arithmetic.add_le_add_direct le_rfl last
    · rw [Basic.max_eq_left (Arithmetic.lt_of_not_ge_direct high).le]
      exact tidyFirst
  · rw [Basic.min_eq_right (Arithmetic.lt_of_not_ge_direct low).le]
    by_cases high : before.upper ≤ after.upper
    · rw [Basic.max_eq_right high]
      exact tidyLast
    · rw [Basic.max_eq_left (Arithmetic.lt_of_not_ge_direct high).le]
      calc
        _ = before.width + after.width + (before.lower - after.upper) := by unfold Bounds.width; ring1
        _ ≤ _ := Arithmetic.add_le_add_direct le_rfl first

/-- Each actual finite bisection halves the original retained parameter width. -/
public theorem refinement_width {map : Rational → Rational} {target : Rational}
    (initial : Bracket map target) (steps : Nat) :
    (latest (initial.refine steps)).interval.width = (1 / 2 : Rational) ^ steps * initial.interval.width := by
  induction steps with
  | zero =>
    rw [refine_latest_zero, pow_zero, Fraction.Field.one_mul]
  | succ steps prior =>
    rw [refine_latest_succ, bisect_width, prior, pow_succ]
    ring1

end Purelib.Data.Rat.Interval.Bisection.Bracket
