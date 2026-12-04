module

public import Purelib.Integration.Partition.Interval.Reading.Reversal
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Finite cancellation of approximately opposite reversed tag readings -/

namespace Purelib.Integration.Partition.Interval

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Rat.Interval (Bounds)

/-- An approximate opposite side pays its uniform comparison error and the exact endpoint correction.

Both original readings use the same dyadic clock. The comparison is
between reflected physical tags. The additional term accounts for the
original start-tag convention in both orientations.
-/
public theorem taggedReading_add_reverse_error (span : Bounds) (depth : Nat)
    (first last : Rational → Rational) (error : Rational)
    (close : ∀ time, span.Contains time →
      Fraction.abs (last time + first (span.lower + span.upper - time)) ≤ error) :
    Fraction.abs (taggedReading (dyadic span depth) first + taggedReading (dyadic span depth) last) ≤
      span.width * error +
        Fraction.abs ((span.width * (1 / 2 : Rational) ^ depth) * (first span.lower - first span.upper)) := by
  let cells := dyadic span depth
  let reflected := fun time => -first (span.lower + span.upper - time)
  let endpoint := (span.width * (1 / 2 : Rational) ^ depth) * (first span.lower - first span.upper)
  have exactReverse : taggedReading cells first + taggedReading cells reflected = endpoint :=
    taggedReading_add_reverse_eq span depth first reflected (fun _ _ => rfl)
  have difference : Fraction.abs (taggedReading cells last - taggedReading cells reflected) ≤ span.width * error :=
    (dyadic_chain span depth).weightedReading_sub_le (dyadic_ordered span depth)
      (fun cell => last cell.start) (fun cell => reflected cell.start) (fun cell member => by
        have same : last cell.start - reflected cell.start =
            last cell.start + first (span.lower + span.upper - cell.start) := by
          dsimp only [reflected]
          ring1
        rw [same]
        exact close cell.start (dyadic_contained span depth member).1)
  have split : taggedReading cells first + taggedReading cells last =
      (taggedReading cells last - taggedReading cells reflected) + endpoint := by
    rw [← exactReverse]
    ring1
  change Fraction.abs (taggedReading cells first + taggedReading cells last) ≤
    span.width * error + Fraction.abs endpoint
  rw [split]
  exact (Bounds.Abs.abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct difference le_rfl)

end Purelib.Integration.Partition.Interval
