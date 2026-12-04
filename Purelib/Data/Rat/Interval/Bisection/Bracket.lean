module

public import Purelib.Data.Rat.Interval.Bisection
public import Purelib.Data.Rat.Interval.Width
public import Purelib.Data.Vector.Basic
public import Purelib.Data.Rat.Geometric.Depth
import Purelib.Data.Rat.Fraction.Constants
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

open Purelib.Data.Rat.Geometric
/-!
# Retained inverse brackets

A bracket keeps the same rational map and target as indices, its actual
parameter bounds and both original endpoint evaluations. Each bisection
evaluates the midpoint once and adopts one old endpoint unchanged. A
structural vector retains every state of a bounded refinement, newest
first, with the supplied initial bracket as its original tail.
-/

public section

namespace Purelib.Data.Rat.Interval.Bisection

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data (Vector)

set_option genInjectivity false in
/-- One rational inverse bracket retains both actual endpoint evaluations of its original map.

Unlike a square-root bracket, the map is supplied and its endpoint
observations are cached. The target lies between those cached values;
no rational preimage or monotonicity is asserted by this record.
-/
structure Bracket (map : Rational → Rational) (target : Rational) where
  /-- The actual original parameter bounds. -/
  interval : Bounds
  /-- The retained value at the original lower parameter. -/
  lowerValue : Rational
  /-- The retained value at the original upper parameter. -/
  upperValue : Rational
  /-- The lower observation belongs to that same map and parameter. -/
  lower_eq : lowerValue = map interval.lower
  /-- The upper observation belongs to that same map and parameter. -/
  upper_eq : upperValue = map interval.upper
  /-- The target is at least the original lower observation. -/
  below : lowerValue ≤ target
  /-- The target is at most the original upper observation. -/
  above : target ≤ upperValue

constructive_injectivity Bracket

namespace Bracket

variable {map : Rational → Rational} {target : Rational}

/-- Adopt supplied original endpoint values with their exact map readbacks and target enclosure. -/
@[expose] def ofValues (interval : Bounds) (lowerValue upperValue : Rational)
    (lower_eq : lowerValue = map interval.lower) (upper_eq : upperValue = map interval.upper)
    (below : lowerValue ≤ target) (above : target ≤ upperValue) : Bracket map target :=
  ⟨interval, lowerValue, upperValue, lower_eq, upper_eq, below, above⟩

/-- Evaluate each original endpoint once to initialize the same map's inverse bracket. -/
@[expose] def ofInterval (map : Rational → Rational) (target : Rational) (interval : Bounds)
    (below : map interval.lower ≤ target) (above : target ≤ map interval.upper) : Bracket map target :=
  let lowerValue := map interval.lower
  let upperValue := map interval.upper
  ofValues interval lowerValue upperValue rfl rfl below above

/-- Read the actual image bracket from its retained endpoint observations without another map evaluation. -/
@[expose] def image (bracket : Bracket map target) : Bounds :=
  ⟨bracket.lowerValue, bracket.upperValue, bracket.below.trans bracket.above⟩

/-- The same original target belongs to the retained image bracket. -/
theorem target_inside (bracket : Bracket map target) : bracket.image.Contains target :=
  ⟨bracket.below, bracket.above⟩

/-- Exact cached endpoint readbacks identify the same image interval with its original endpoint map evaluations. -/
theorem image_eq (bracket : Bracket map target)
    (valid : map bracket.interval.lower ≤ map bracket.interval.upper) :
    bracket.image = ⟨map bracket.interval.lower, map bracket.interval.upper, valid⟩ := by
  cases bracket with
  | mk interval lowerValue upperValue lower_eq upper_eq below above =>
      cases lower_eq
      cases upper_eq
      rfl

/-- Monotonicity transports actual parameter refinement to refinement of the same cached image brackets. -/
theorem image_refines (first second : Bracket map target) (within : second.interval.Refines first.interval)
    (monotone : ∀ left right, first.interval.Contains left → first.interval.Contains right →
      left ≤ right → map left ≤ map right) : second.image.Refines first.image := by
  have lower := monotone first.interval.lower second.interval.lower
    ⟨Basic.le_refl _, first.interval.valid⟩
    ⟨within.1, second.interval.valid.trans within.2⟩ within.1
  have upper := monotone second.interval.upper first.interval.upper
    ⟨within.1.trans second.interval.valid, within.2⟩
    ⟨first.interval.valid, Basic.le_refl _⟩ within.2
  rewrite [← first.lower_eq, ← second.lower_eq] at lower
  rewrite [← first.upper_eq, ← second.upper_eq] at upper
  exact ⟨lower, upper⟩

/-- Evaluate one midpoint once and retain the half whose observed endpoint values still enclose the target.

The selected half adopts its unchanged old endpoint value directly. An
exact midpoint value equal to the target follows the right half; this
does not assert a strict crossing or exclude an exact preimage.
-/
@[expose] def bisect (bracket : Bracket map target) : Bracket map target :=
  let middle := midpoint bracket.interval
  let observed := map middle
  if before : observed ≤ target then
    ⟨⟨middle, bracket.interval.upper, midpoint_le_upper _⟩,
      observed, bracket.upperValue, rfl, bracket.upper_eq, before, bracket.above⟩
  else
    ⟨⟨bracket.interval.lower, middle, lower_le_midpoint _⟩, bracket.lowerValue, observed, bracket.lower_eq, rfl,
      bracket.below, (Arithmetic.lt_of_not_ge_direct before).le⟩

/-- A midpoint value below the target adopts the original upper endpoint observation unchanged. -/
theorem bisect_upper_of_before (bracket : Bracket map target) (before : map (midpoint bracket.interval) ≤ target) :
    bracket.bisect.upperValue = bracket.upperValue := by
  dsimp only [bisect]
  rewrite [dite_eq_left before]
  rfl

/-- A midpoint value above the target adopts the original lower endpoint observation unchanged. -/
theorem bisect_lower_of_after (bracket : Bracket map target) (after : ¬map (midpoint bracket.interval) ≤ target) :
    bracket.bisect.lowerValue = bracket.lowerValue := by
  dsimp only [bisect]
  rewrite [dite_eq_right after]
  rfl

/-- The chosen midpoint half refines the same original parameter interval. -/
theorem bisect_refines (bracket : Bracket map target) : bracket.bisect.interval.Refines bracket.interval := by
  dsimp only [bisect]
  split
  · exact ⟨lower_le_midpoint _, Basic.le_refl _⟩
  · exact ⟨Basic.le_refl _, midpoint_le_upper _⟩

/-- Each chosen midpoint half has exactly half the original parameter width. -/
theorem bisect_width (bracket : Bracket map target) :
    bracket.bisect.interval.width = (1 / 2 : Rational) * bracket.interval.width := by
  have middleReading : midpoint bracket.interval =
      (1 / 2 : Rational) * (bracket.interval.lower + bracket.interval.upper) := by
    apply Fraction.Field.mul_right_cancel_of_ne (c := 2) (by decide)
    have original := Fraction.Field.div_mul_cancel_of_ne
      (bracket.interval.lower + bracket.interval.upper) (2 : Rational) (by decide)
    calc
      _ = bracket.interval.lower + bracket.interval.upper := original
      _ = ((1 / 2 : Rational) * 2) * (bracket.interval.lower + bracket.interval.upper) := by
        rewrite [show (1 / 2 : Rational) * 2 = 1 by decide, one_mul]
        rfl
      _ = _ := by ring1
  dsimp only [bisect]
  split
  · change bracket.interval.upper - midpoint bracket.interval = _
    rewrite [middleReading]
    calc
      _ = (1 / 2 : Rational) * (bracket.interval.upper + bracket.interval.upper) -
          (1 / 2 : Rational) * (bracket.interval.lower + bracket.interval.upper) := by
        rewrite [Fraction.Constants.half_double]
        rfl
      _ = _ := by dsimp only [Bounds.width]; ring1
  · change midpoint bracket.interval - bracket.interval.lower = _
    rewrite [middleReading]
    calc
      _ = (1 / 2 : Rational) * (bracket.interval.lower + bracket.interval.upper) -
          (1 / 2 : Rational) * (bracket.interval.lower + bracket.interval.lower) := by
        rewrite [Fraction.Constants.half_double]
        rfl
      _ = _ := by dsimp only [Bounds.width]; ring1

/-- Squared parameter width contracts by exactly one quarter in each retained bisection. -/
theorem bisect_width_sq (bracket : Bracket map target) :
    bracket.bisect.interval.width ^ 2 = (1 / 4 : Rational) * bracket.interval.width ^ 2 := by
  rewrite [bisect_width]
  calc
    _ = (1 / 2 : Rational) ^ 2 * bracket.interval.width ^ 2 := by ring1
    _ = _ := by rewrite [show (1 / 2 : Rational) ^ 2 = 1 / 4 by decide]; rfl

/-- Read the newest supplied state in its original structural vector without refining or traversing the tail. -/
@[expose] def latest {depth : Nat} (states : Vector (Bracket map target) (depth + 1)) : Bracket map target :=
  states.get ⟨0, Nat.zero_lt_succ depth⟩

/-- Retain all states of the displayed finite midpoint refinement, newest first.

Each successor computes one child of the already retained newest state,
then stores that child over the exact previous vector. No old endpoint
evaluation, state or tail is rebuilt.
-/
@[expose] def refine (initial : Bracket map target) : (depth : Nat) → Vector (Bracket map target) (depth + 1)
  | 0 => .cons initial .nil
  | depth + 1 =>
      let previous := initial.refine depth
      .cons (latest previous).bisect previous

/-- Zero refinement reads the same original supplied bracket. -/
theorem refine_latest_zero (initial : Bracket map target) : latest (initial.refine 0) = initial := rfl

/-- A successor reads one bisection of the previous original newest state. -/
theorem refine_latest_succ (initial : Bracket map target) (depth : Nat) :
    latest (initial.refine (depth + 1)) = (latest (initial.refine depth)).bisect := rfl

/-- The oldest retained state at every finite depth is the same supplied original bracket. -/
theorem refine_initial (initial : Bracket map target) (depth : Nat) :
    (initial.refine depth).get ⟨depth, Nat.lt_succ_self depth⟩ = initial := by
  induction depth with
  | zero => rfl
  | succ depth retained => exact retained

/-- Every newest state stays inside the supplied original parameter interval. -/
theorem refine_latest_refines (initial : Bracket map target) (depth : Nat) :
    (latest (initial.refine depth)).interval.Refines initial.interval := by
  induction depth with
  | zero => exact ⟨Basic.le_refl _, Basic.le_refl _⟩
  | succ depth retained =>
      rewrite [refine_latest_succ]
      have child := (latest (initial.refine depth)).bisect_refines
      exact ⟨retained.1.trans child.1, child.2.trans retained.2⟩

/-- The retained newest squared width is bounded by the original finite two-thirds contraction power. -/
theorem refine_latest_width_sq_le (initial : Bracket map target) (depth : Nat) :
    (latest (initial.refine depth)).interval.width ^ 2 ≤
      (2 / 3 : Rational) ^ depth * initial.interval.width ^ 2 := by
  induction depth with
  | zero =>
      rewrite [refine_latest_zero, pow_zero, one_mul]
      exact Basic.le_refl _
  | succ depth retained =>
      rewrite [refine_latest_succ, bisect_width_sq]
      have enlarged := Arithmetic.mul_le_mul_of_nonneg_right_direct
        (show (1 / 4 : Rational) ≤ 2 / 3 by decide)
        (Arithmetic.sq_nonneg_direct (latest (initial.refine depth)).interval.width)
      have scaled := Arithmetic.mul_le_mul_of_nonneg_left_direct retained (show (0 : Rational) ≤ 2 / 3 by decide)
      calc
        _ ≤ (2 / 3 : Rational) * (latest (initial.refine depth)).interval.width ^ 2 := enlarged
        _ ≤ (2 / 3 : Rational) * ((2 / 3 : Rational) ^ depth * initial.interval.width ^ 2) := scaled
        _ = _ := by rewrite [pow_succ]; ring1

/-- Compute a sufficient finite depth from the actual retained squared modulus, original width and positive request. -/
@[expose] def sufficientDepth (initial : Bracket map target) (slope toleranceSq : Rational) : Nat :=
  Depth.geometricDepth (slope * initial.interval.width ^ 2) toleranceSq

/-- The computed finite depth pays the supplied squared image-width request for a nonnegative squared modulus. -/
theorem sufficientDepth_small (initial : Bracket map target) (slope toleranceSq : Rational)
    (nonnegative : 0 ≤ slope) (positive : 0 < toleranceSq) :
    slope * (latest (initial.refine (initial.sufficientDepth slope toleranceSq))).interval.width ^ 2 ≤
      toleranceSq := by
  have weighted := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (initial.refine_latest_width_sq_le (initial.sufficientDepth slope toleranceSq)) nonnegative
  have terminal := Depth.geometricDepth_sufficient
    (Arithmetic.mul_nonneg_direct nonnegative (Arithmetic.sq_nonneg_direct initial.interval.width)) positive
  calc
    _ ≤ slope * ((2 / 3 : Rational) ^ initial.sufficientDepth slope toleranceSq *
        initial.interval.width ^ 2) := weighted
    _ = (2 / 3 : Rational) ^ initial.sufficientDepth slope toleranceSq *
        (slope * initial.interval.width ^ 2) := by ring1
    _ ≤ _ := terminal

end Bracket

end Purelib.Data.Rat.Interval.Bisection
