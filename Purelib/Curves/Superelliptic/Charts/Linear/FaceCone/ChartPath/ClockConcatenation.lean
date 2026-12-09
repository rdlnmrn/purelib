module

public import Purelib.Curves.Superelliptic.Charts.Linear.FaceCone.ChartPath
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.Ring

/-!
# Concatenation of two original clock programs on one native face

The two programs retain their own complete unit time in the two halves.
Agreement at the actual common endpoint pays one joint clock bound
across the split.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts.ChartPath

open Purelib.Data.Rat
open Purelib.Data.Rat.Bounds.Abs
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Geometry.Rational.Box.Square

/-- The original two programs occupy equal halves of one unit interval. -/
private abbrev midpoint : Rational := 1 / 2

/-- Rescale one first-half time to its actual original unit time. -/
private def firstTime (time : UnitParameter) (before : time.val ≤ midpoint) : UnitParameter :=
  ⟨2 * time.val, mul_nonneg_direct (by decide) time.property.1,
    (mul_le_mul_of_nonneg_left_direct before (by decide)).trans_eq (by decide)⟩

/-- Rescale one second-half time to its actual original unit time. -/
private def secondTime (time : UnitParameter) (after : midpoint ≤ time.val) : UnitParameter :=
  ⟨2 * time.val - 1,
    sub_nonneg_direct ((show (1 : Rational) = 2 * midpoint by decide).trans_le
      (mul_le_mul_of_nonneg_left_direct after (by decide))),
    (sub_le_sub_direct (mul_le_mul_of_nonneg_left_direct time.property.2 (by decide))
      (Basic.le_refl 1)).trans_eq (by decide)⟩

/-- Read the actual original unit clock on the selected side of the concatenation split. -/
def concatenateTime (time : UnitParameter) : Sum UnitParameter UnitParameter :=
  if before : time.val ≤ midpoint then .inl (firstTime time before)
  else .inr (secondTime time ((Basic.le_total _ _).resolve_right before))

/-- The first original unit endpoint is read at zero concatenated time. -/
theorem concatenateTime_zero :
    concatenateTime ⟨0, by decide, by decide⟩ = .inl ⟨0, by decide, by decide⟩ := by
  unfold concatenateTime
  rewrite [dite_eq_left (by decide : (0 : Rational) ≤ midpoint)]
  exact congrArg Sum.inl (Subtype.ext (by decide))

/-- The last original unit endpoint is read at full concatenated time. -/
theorem concatenateTime_one :
    concatenateTime ⟨1, by decide, by decide⟩ = .inr ⟨1, by decide, by decide⟩ := by
  unfold concatenateTime
  rewrite [dite_eq_right (by decide : ¬ (1 : Rational) ≤ midpoint)]
  exact congrArg Sum.inr (Subtype.ext (by decide))

/-- Read the same first and second native programs on the first and second half, respectively. -/
def concatenateClocks (first last : UnitParameter → UnitParameter × UnitParameter)
    (time : UnitParameter) : UnitParameter × UnitParameter :=
  (concatenateTime time).elim first last

/-- The clock reading uses the same original restaging that selects the physical path segment. -/
theorem concatenateClocks_read (first last : UnitParameter → UnitParameter × UnitParameter)
    (time : UnitParameter) :
    concatenateClocks first last time = (concatenateTime time).elim first last :=
  (rfl)

/-- At zero concatenation retains the unchanged starting clocks of the first program. -/
theorem concatenateClocks_zero (first last : UnitParameter → UnitParameter × UnitParameter) :
    concatenateClocks first last ⟨0, by decide, by decide⟩ = first ⟨0, by decide, by decide⟩ := by
  unfold concatenateClocks concatenateTime
  rewrite [dite_eq_left (by decide : (0 : Rational) ≤ midpoint)]
  apply congrArg first
  exact Subtype.ext (by decide)

/-- At one concatenation retains the unchanged finishing clocks of the second program. -/
theorem concatenateClocks_one (first last : UnitParameter → UnitParameter × UnitParameter) :
    concatenateClocks first last ⟨1, by decide, by decide⟩ = last ⟨1, by decide, by decide⟩ := by
  unfold concatenateClocks concatenateTime
  rewrite [dite_eq_right (by decide : ¬ (1 : Rational) ≤ midpoint)]
  apply congrArg last
  exact Subtype.ext (by decide)

/-- Doubling a difference doubles its absolute value. -/
private theorem abs_double (first last : Rational) :
    Fraction.abs (2 * first - 2 * last) = 2 * Fraction.abs (first - last) := by
  have factor : 2 * first - 2 * last = 2 * (first - last) := by ring1
  rewrite [factor, abs_mul_direct, abs_of_nonnegative (by decide : 0 ≤ (2 : Rational))]
  rfl

/-- Subtracting one from both doubled inputs leaves their same doubled difference. -/
private theorem abs_double_shift (first last : Rational) :
    Fraction.abs ((2 * first - 1) - (2 * last - 1)) = 2 * Fraction.abs (first - last) :=
  (congrArg Fraction.abs
    (show (2 * first - 1) - (2 * last - 1) = 2 * first - 2 * last by ring1)).trans (abs_double _ _)

/-- A common endpoint and separate scalar bounds control one full synchronized concatenated coordinate. -/
private theorem concatenate_coordinate {first last : UnitParameter → UnitParameter × UnitParameter}
    (coordinate : UnitParameter × UnitParameter → UnitParameter) (slope : Rational)
    (common : first ⟨1, by decide, by decide⟩ = last ⟨0, by decide, by decide⟩)
    (firstBound : ∀ earlier later : UnitParameter,
      Fraction.abs ((coordinate (first earlier)).val - (coordinate (first later)).val) ≤
        slope * Fraction.abs (earlier.val - later.val))
    (lastBound : ∀ earlier later : UnitParameter,
      Fraction.abs ((coordinate (last earlier)).val - (coordinate (last later)).val) ≤
        slope * Fraction.abs (earlier.val - later.val))
    (earlier later : UnitParameter) :
    Fraction.abs ((coordinate (concatenateClocks first last earlier)).val -
      (coordinate (concatenateClocks first last later)).val) ≤ 2 * slope * Fraction.abs (earlier.val - later.val) := by
  let start : UnitParameter := ⟨0, by decide, by decide⟩
  let finish : UnitParameter := ⟨1, by decide, by decide⟩
  have cross (early late : UnitParameter) (earlyHalf : early.val ≤ midpoint) (lateHalf : midpoint ≤ late.val) :
      Fraction.abs ((coordinate (first (firstTime early earlyHalf))).val -
        (coordinate (last (secondTime late lateHalf))).val) ≤ 2 * slope * Fraction.abs (early.val - late.val) := by
    let left := (coordinate (first (firstTime early earlyHalf))).val
    let center := (coordinate (first finish)).val
    let right := (coordinate (last (secondTime late lateHalf))).val
    have firstCut : Fraction.abs ((firstTime early earlyHalf).val - finish.val) = 1 - 2 * early.val := by
      have nonpositive : (firstTime early earlyHalf).val - finish.val ≤ 0 :=
        (sub_le_sub_direct (firstTime early earlyHalf).property.2 (Basic.le_refl 1)).trans_eq (by decide)
      exact (abs_of_nonpositive nonpositive).trans (by change -(2 * early.val - 1) = _; ring1)
    have lastCut : Fraction.abs (start.val - (secondTime late lateHalf).val) = 2 * late.val - 1 := by
      have nonpositive : start.val - (secondTime late lateHalf).val ≤ 0 :=
        (sub_le_sub_direct (Basic.le_refl 0) (secondTime late lateHalf).property.1).trans_eq (by decide)
      exact (abs_of_nonpositive nonpositive).trans (by change -(0 - (2 * late.val - 1)) = _; ring1)
    have firstEstimate : Fraction.abs (left - center) ≤ slope * (1 - 2 * early.val) :=
      (firstBound _ _).trans_eq (congrArg (slope * ·) firstCut)
    have lastEstimate : Fraction.abs (center - right) ≤ slope * (2 * late.val - 1) := by
      have centerRead : center = (coordinate (last start)).val := congrArg (fun value => (coordinate value).val) common
      change Fraction.abs (center - right) ≤ _
      rewrite [centerRead]
      exact (lastBound _ _).trans_eq (congrArg (slope * ·) lastCut)
    have earlyBeforeLate : early.val ≤ late.val := earlyHalf.trans lateHalf
    have interval : Fraction.abs (early.val - late.val) = late.val - early.val :=
      (abs_of_nonpositive ((sub_le_sub_direct earlyBeforeLate (Basic.le_refl _)).trans_eq (by ring1))).trans
        (by ring1)
    calc
      _ = Fraction.abs ((left - center) + (center - right)) :=
        congrArg Fraction.abs (by change left - right = _; ring1)
      _ ≤ Fraction.abs (left - center) + Fraction.abs (center - right) := abs_add_le_direct _ _
      _ ≤ slope * (1 - 2 * early.val) + slope * (2 * late.val - 1) :=
        add_le_add_direct firstEstimate lastEstimate
      _ = _ := by rewrite [interval]; ring1
  unfold concatenateClocks concatenateTime
  by_cases earlyHalf : earlier.val ≤ midpoint
  · by_cases lateHalf : later.val ≤ midpoint
    · rewrite [dite_eq_left earlyHalf, dite_eq_left lateHalf]
      exact (firstBound _ _).trans_eq (by
        change slope * Fraction.abs (2 * earlier.val - 2 * later.val) = _
        rewrite [abs_double]
        ring1)
    · rewrite [dite_eq_left earlyHalf, dite_eq_right lateHalf]
      exact cross _ _ earlyHalf ((Basic.le_total _ _).resolve_right lateHalf)
  · by_cases lateHalf : later.val ≤ midpoint
    · rewrite [dite_eq_right earlyHalf, dite_eq_left lateHalf, abs_sub_comm_direct earlier.val later.val]
      exact (abs_sub_comm_direct _ _).trans_le (cross _ _ lateHalf ((Basic.le_total _ _).resolve_right earlyHalf))
    · rewrite [dite_eq_right earlyHalf, dite_eq_right lateHalf]
      exact (lastBound _ _).trans_eq (by
        change slope * Fraction.abs ((2 * earlier.val - 1) - (2 * later.val - 1)) = _
        rewrite [abs_double_shift]
        ring1)

/-- The concatenated clocks of two actual programs have a checked common rational slope.

The exact shared endpoint pays the two cross-split estimates. Both input
programs and their separate slopes remain the supplied values.
-/
def ClockBounds.concatenate {first last : UnitParameter → UnitParameter × UnitParameter}
    (firstBound : ClockBounds first) (lastBound : ClockBounds last)
    (common : first ⟨1, by decide, by decide⟩ = last ⟨0, by decide, by decide⟩) :
    ClockBounds (concatenateClocks first last) := by
  let slope := max firstBound.val lastBound.val
  have nonnegative : 0 ≤ slope := firstBound.property.1.trans (Basic.le_max_left _ _)
  refine ⟨2 * slope, mul_nonneg_direct (by decide) nonnegative, fun earlier later => ?_⟩
  let firstScale := fun a b : UnitParameter => mul_le_mul_of_nonneg_right_direct
    (Basic.le_max_left firstBound.val lastBound.val) (abs_nonneg_direct (a.val - b.val))
  let lastScale := fun a b : UnitParameter => mul_le_mul_of_nonneg_right_direct
    (Basic.le_max_right firstBound.val lastBound.val) (abs_nonneg_direct (a.val - b.val))
  exact ⟨concatenate_coordinate Prod.fst slope common
      (fun a b => (firstBound.property.2 a b).1.trans (firstScale a b))
      (fun a b => (lastBound.property.2 a b).1.trans (lastScale a b)) earlier later,
    concatenate_coordinate Prod.snd slope common
      (fun a b => (firstBound.property.2 a b).2.trans (firstScale a b))
      (fun a b => (lastBound.property.2 a b).2.trans (lastScale a b)) earlier later⟩

end Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts.ChartPath
