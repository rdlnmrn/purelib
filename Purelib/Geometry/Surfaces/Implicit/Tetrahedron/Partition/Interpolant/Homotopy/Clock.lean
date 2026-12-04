module

public import Purelib.Data.Rat.Fraction.Field
public import Purelib.Data.Rat.Sign.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Exact zero-event clocks of an affine interpolant blend -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionVolume.Homotopy

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Sign.Basic (sign sign_mul sign_of_neg sign_of_pos)

variable {first last : Rational}

/-- Blend the two original sampled scalar values at the displayed linear clock. -/
@[expose] public def value (first last time : Rational) : Rational := first + time * (last - first)

/-- Time zero reads the original first sample. -/
public theorem value_start (first last : Rational) : value first last 0 = first := by
  unfold value
  rw [zero_mul, add_zero]

/-- Time one reads the original last sample. -/
public theorem value_finish (first last : Rational) : value first last 1 = last := by
  unfold value
  ring1

set_option genInjectivity false in
/-- The exact isolated zero of one nonconstant original affine reading. -/
public structure Root (first last : Rational) where
  /-- The actual original rational zero clock. -/
  clock : Rational
  /-- The original affine reading has nonzero slope. -/
  moving : last - first ≠ 0
  /-- The blend exactly vanishes at the retained clock. -/
  zero : value first last clock = 0

namespace Root

/-- Construct the exact unique rational clock using the original nonzero slope. -/
private def ofMoving (first last : Rational) (moving : last - first ≠ 0) : Root first last := by
  let clock := -first / (last - first)
  have product : clock * (last - first) = -first :=
    Purelib.Data.Rat.Fraction.Field.div_mul_cancel_of_ne _ _ moving
  refine ⟨clock, moving, ?_⟩
  change first + clock * (last - first) = 0
  rw [product]
  ring1

/-- The exact affine zero of two bracketing readings lies on their closed unit segment. -/
public def bracketed (first last : Rational) (negative : first < 0) (nonnegative : 0 ≤ last) :
    { saved : Root first last // 0 ≤ saved.clock ∧ saved.clock ≤ 1 } := by
  have rising := Arithmetic.sub_pos_direct (negative.trans_le nonnegative)
  refine ⟨ofMoving first last rising.ne', ?_⟩
  change 0 ≤ -first / (last - first) ∧ -first / (last - first) ≤ 1
  have numerator : 0 ≤ -first := by
    have positive := Arithmetic.neg_lt_neg_direct negative
    rw [neg_zero] at positive
    exact positive.le
  refine ⟨Field.div_nonneg_direct numerator rising.le, (Field.div_le_iff_pos rising).mpr ?_⟩
  calc
    -first = 0 + -first := by ring1
    _ ≤ last + -first := Arithmetic.add_le_add_right_direct nonnegative _
    _ = 1 * (last - first) := by ring1

/-- The original affine value factors as time displacement from its actual root times its original slope. -/
public theorem factor (root : Root first last) (time : Rational) :
    value first last time = (time - root.clock) * (last - first) := by
  calc
    _ = (time - root.clock) * (last - first) + value first last root.clock := by
      unfold value
      ring1
    _ = _ := by rw [root.zero, add_zero]

/-- No other original time has a zero reading of this nonconstant blend. -/
public theorem zero_iff (root : Root first last) (time : Rational) :
    value first last time = 0 ↔ time = root.clock := by
  constructor
  · intro zero
    have shifted : time - root.clock = 0 := by
      have product : (time - root.clock) * (last - first) = 0 := (root.factor time).symm.trans zero
      apply Purelib.Data.Rat.Fraction.mul_left_cancel_of_nonzero root.moving
      exact (mul_comm _ _).trans (product.trans (mul_zero _).symm)
    calc
      time = (time - root.clock) + root.clock := by ring1
      _ = root.clock := by rw [shifted, zero_add]
  · intro same
    rw [same]
    exact root.zero

/-- The signs agree at any two times strictly before the same isolated root. -/
public theorem sign_before (root : Root first last) {early late : Rational}
    (firstBefore : early < root.clock) (lastBefore : late < root.clock) :
    sign (value first last early) = sign (value first last late) := by
  rw [root.factor early, root.factor late, sign_mul, sign_mul,
    sign_of_neg (Arithmetic.sub_neg_direct firstBefore), sign_of_neg (Arithmetic.sub_neg_direct lastBefore)]

/-- The signs agree at any two times strictly after the same isolated root. -/
public theorem sign_after (root : Root first last) {early late : Rational}
    (firstAfter : root.clock < early) (lastAfter : root.clock < late) :
    sign (value first last early) = sign (value first last late) := by
  rw [root.factor early, root.factor late, sign_mul, sign_mul,
    sign_of_pos (Arithmetic.sub_pos_direct firstAfter), sign_of_pos (Arithmetic.sub_pos_direct lastAfter)]

end Root

set_option genInjectivity false in
/-- The exact interpolation behavior at one original vertex over the closed unit time range.

A persistent zero has its own branch. Isolated clocks at either endpoint
are retained as events. An outside clock is still retained with its
actual original slope and vanishing value.
-/
public inductive Track (first last : Rational) where
  /-- Both original endpoint readings are zero. -/
  | persistent (firstZero : first = 0) (lastZero : last = 0)
  /-- The same nonzero original reading is retained throughout. -/
  | constant (same : last = first) (nonzero : first ≠ 0)
  /-- An actual isolated zero occurs in the closed unit time interval. -/
  | isolated (root : Root first last) (inside : 0 ≤ root.clock ∧ root.clock ≤ 1)
  /-- The isolated affine zero lies outside the entire requested time interval. -/
  | outside (root : Root first last) (outside : ¬ (0 ≤ root.clock ∧ root.clock ≤ 1))

namespace Track

/-- Compute the original clock from the two actual endpoint samples. -/
public def inspect (first last : Rational) : Track first last := by
  if same : last = first then
    if zero : first = 0 then exact .persistent zero (same.trans zero)
    else exact .constant same zero
  else
    have moving : last - first ≠ 0 := by
      intro zero
      apply same
      calc
        last = (last - first) + first := by ring1
        _ = first := by rw [zero, zero_add]
    let root := Root.ofMoving first last moving
    if inside : 0 ≤ root.clock ∧ root.clock ≤ 1 then exact .isolated root inside
    else exact .outside root inside

/-- Return the actual isolated event in the closed unit interval when present. -/
@[expose] public def event : Track first last → Option Rational
  | .isolated root _ => some root.clock
  | _ => none

/-- An isolated event retains its actual interval membership and exactly its own zero reading. -/
public theorem event_reads (track : Track first last) {time : Rational} (saved : track.event = some time) :
    (0 ≤ time ∧ time ≤ 1) ∧ value first last time = 0 := by
  cases track with
  | persistent firstZero lastZero => cases saved
  | constant same nonzero => cases saved
  | outside root outside => cases saved
  | isolated root inside =>
    have same : root.clock = time := Option.some.inj saved
    exact same ▸ ⟨inside, root.zero⟩

/-- Every nonconstant zero in the closed unit interval occurs in the retained original event table. -/
public theorem event_iff (track : Track first last) {time : Rational} (inside : 0 ≤ time ∧ time ≤ 1) :
    track.event = some time ↔ last - first ≠ 0 ∧ value first last time = 0 := by
  cases track with
  | persistent firstZero lastZero =>
    exact ⟨(fun event => nomatch event), fun changed => (changed.1 (by rw [firstZero, lastZero, sub_self])).elim⟩
  | constant same _ =>
    exact ⟨(fun event => nomatch event), fun changed => (changed.1 (by rw [same, sub_self])).elim⟩
  | isolated root covered =>
    refine ⟨fun event => ⟨root.moving, ?_⟩, fun changed => ?_⟩
    · rw [← Option.some.inj event]
      exact root.zero
    · exact congrArg some ((root.zero_iff time).mp changed.2).symm
  | outside root outside =>
    refine ⟨(fun event => nomatch event), fun changed => ?_⟩
    have equal := (root.zero_iff time).mp changed.2
    exact (outside (equal ▸ inside)).elim

/-- The readings at times on opposite sides of the same actual isolated event have opposite signs. -/
public theorem sign_flip (track : Track first last) {early time late : Rational}
    (event : track.event = some time) (before : early < time) (after : time < late) :
    sign (value first last early) = -sign (value first last late) := by
  cases track with
  | persistent firstZero lastZero => cases event
  | constant same nonzero => cases event
  | outside root outside => cases event
  | isolated root inside =>
    have exactTime : root.clock = time := Option.some.inj event
    have below : early < root.clock := exactTime.symm ▸ before
    have above : root.clock < late := exactTime.symm ▸ after
    rw [root.factor early, root.factor late, sign_mul, sign_mul,
      sign_of_neg (Arithmetic.sub_neg_direct below), sign_of_pos (Arithmetic.sub_pos_direct above)]
    ring1

/-- At times on one side of every retained isolated event, the original sign is unchanged.

Times may be equal. Persistent zeros and constant readings retain
their signs throughout. An outside root gives one strictly fixed sign
throughout the closed unit time range.
-/
public theorem sign_eq (track : Track first last) {early late : Rational}
    (ordered : early ≤ late) (inEarly : 0 ≤ early ∧ early ≤ 1) (inLate : 0 ≤ late ∧ late ≤ 1)
    (away : ∀ time, track.event = some time → time < early ∨ late < time) :
    sign (value first last early) = sign (value first last late) := by
  cases track with
  | persistent firstZero lastZero =>
    rw [firstZero, lastZero]
    unfold value
    rw [sub_self, mul_zero, mul_zero]
  | constant same _ =>
    rw [same]
    unfold value
    rw [sub_self, mul_zero, mul_zero]
  | isolated root inside =>
    rcases away root.clock rfl with before | after
    · exact root.sign_after before (before.trans_le ordered)
    · exact root.sign_before (ordered.trans_lt after) after
  | outside root outside =>
    by_cases before : root.clock < 0
    · exact root.sign_after (before.trans_le inEarly.1) (before.trans_le inLate.1)
    · have after : 1 < root.clock :=
        Arithmetic.lt_of_not_ge_direct fun present => outside ⟨Arithmetic.le_of_not_gt_direct before, present⟩
      exact root.sign_before (inEarly.2.trans_lt after) (inLate.2.trans_lt after)

end Track

end Purelib.Geometry.Surfaces.Implicit.SectionVolume.Homotopy
