module

public import Purelib.Data.Rat.Interval.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-!
# Exact rational interval clipping by affine inequalities

Every clipping result certifies infeasibility or returns the exact closed
interval of satisfying parameters. Degenerate intervals and constant
inequalities use the same parameter domain as all other inputs.
-/

namespace Purelib.Data.Rat.Interval

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order

set_option genInjectivity false in
/-- An exact description of the parameter interval that passes the original test. -/
public inductive Clip (domain : Interval) (test : Rational → Prop) where
  /-- No original parameter passes the test. -/
  | empty (excluded : ∀ time, domain.Contains time → ¬ test time)
  /-- This ordered interval contains exactly the original parameters passing the test. -/
  | bounded (interval : Interval) (exactly : ∀ time,
      interval.Contains time ↔ domain.Contains time ∧ test time)

/-- Intersect the original interval with a closed lower half-line. -/
private def clipLower (domain : Interval) (cut : Rational) : domain.Clip (fun time => cut ≤ time) :=
  if reaches : cut ≤ domain.upper then
    .bounded ⟨max domain.lower cut, domain.upper, Basic.max_le domain.valid reaches⟩
      (fun _ => ⟨fun inside =>
        ⟨⟨(Basic.le_max_left _ _).trans inside.1, inside.2⟩, (Basic.le_max_right _ _).trans inside.1⟩,
        fun both => ⟨Basic.max_le both.1.1 both.2, both.1.2⟩⟩)
  else
    .empty (fun _ inside passes => reaches (passes.trans inside.2))

/-- Intersect the original interval with a closed upper half-line. -/
private def clipUpper (domain : Interval) (cut : Rational) : domain.Clip (fun time => time ≤ cut) :=
  if reaches : domain.lower ≤ cut then
    .bounded ⟨domain.lower, min domain.upper cut, Basic.le_min domain.valid reaches⟩
      (fun _ => ⟨fun inside =>
        ⟨⟨inside.1, inside.2.trans (Basic.min_le_left _ _)⟩, inside.2.trans (Basic.min_le_right _ _)⟩,
        fun both => ⟨both.1.1, Basic.le_min both.1.2 both.2⟩⟩)
  else
    .empty (fun _ inside passes => reaches (inside.1.trans passes))

/-- Transport the certified result through equivalent pointwise tests. -/
public def Clip.transport {domain : Interval} {first last : Rational → Prop}
    (original : domain.Clip first) (agrees : ∀ time, first time ↔ last time) : domain.Clip last :=
  match original with
  | .empty excluded => .empty (fun time inside passes => excluded time inside ((agrees time).mpr passes))
  | .bounded interval exactly =>
    .bounded interval (fun time =>
      ⟨fun inside =>
        let both := (exactly time).mp inside
        ⟨both.1, (agrees time).mp both.2⟩,
       fun both => (exactly time).mpr ⟨both.1, (agrees time).mpr both.2⟩⟩)

/-- Clip the original interval by the nonnegative region of one affine reading.

The slope sign selects a lower cut, an upper cut, or a constant test.
A singleton on the original boundary is retained as an ordered interval.
-/
public def clipAffine (domain : Interval) (intercept slope : Rational) :
    domain.Clip (fun time => 0 ≤ intercept + slope * time) := by
  by_cases rising : 0 < slope
  · refine (domain.clipLower (-intercept / slope)).transport (fun time => ?_)
    have difference : time * slope - -intercept = intercept + slope * time := by ring1
    rw [← difference]
    exact (Field.div_le_iff_pos rising).trans
      ⟨Arithmetic.sub_nonneg_direct, Arithmetic.le_of_sub_nonneg_direct⟩
  by_cases falling : slope < 0
  · refine (domain.clipUpper (intercept / -slope)).transport (fun time => ?_)
    have positive := Arithmetic.neg_lt_neg_direct falling
    rw [neg_zero] at positive
    have difference : intercept - time * -slope = intercept + slope * time := by ring1
    rw [← difference]
    exact (Field.le_div_iff_pos positive).trans
      ⟨Arithmetic.sub_nonneg_direct, Arithmetic.le_of_sub_nonneg_direct⟩
  have zero : slope = 0 := Basic.le_antisymm _ _ (Arithmetic.le_of_not_gt_direct rising)
    (Arithmetic.le_of_not_gt_direct falling)
  by_cases nonnegative : 0 ≤ intercept
  · exact .bounded domain (fun time => by
      rw [zero, zero_mul, add_zero]
      exact ⟨fun inside => ⟨inside, nonnegative⟩, And.left⟩)
  · exact .empty (fun time _ passes => nonnegative (by
      rw [zero, zero_mul, add_zero] at passes
      exact passes))

/-- Clip the original interval by every member of a finite affine inequality table.

Structural recursion keeps the decreasing intervals. The final readback
accounts for every original index, including constant and repeated tests.
-/
public def clipAffines : (domain : Interval) → {count : Nat} → (intercepts slopes : Fin count → Rational) →
    domain.Clip (fun time => ∀ test, 0 ≤ intercepts test + slopes test * time)
  | domain, 0, _, _ => .bounded domain (fun _ => ⟨fun inside => ⟨inside, fun index => index.elim0⟩, And.left⟩)
  | domain, count + 1, intercepts, slopes =>
    match domain.clipAffine (intercepts 0) (slopes 0) with
    | .empty excluded => .empty (fun time inside all => excluded time inside (all 0))
    | .bounded head first =>
      match head.clipAffines (fun index : Fin count => intercepts index.succ) (fun index => slopes index.succ) with
      | .empty excluded => .empty (fun time inside all =>
        excluded time ((first time).mpr ⟨inside, all 0⟩) (fun index => all index.succ))
      | .bounded interval exactly => .bounded interval (fun time =>
        ⟨fun inside =>
          let tail := (exactly time).mp inside
          let front := (first time).mp tail.1
          ⟨front.1, Fin.cases front.2 tail.2⟩,
         fun both => (exactly time).mpr ⟨(first time).mpr ⟨both.1, both.2 0⟩, fun index => both.2 index.succ⟩⟩)
termination_by structural _ count _ _ => count

end Purelib.Data.Rat.Interval
