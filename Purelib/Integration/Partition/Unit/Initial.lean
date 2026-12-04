module
public import Purelib.Integration.Partition.Length
import Purelib.Data.List.Rat.Linear
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Algebra.Ring.Normalization
import Purelib.Tactic.Ring

/-!
# Initial exceptional regions of unit partitions

Closed cells meeting an initial interval are charged only once. Their total
length is bounded by the interval's endpoint plus one mesh width, including
the cell that meets the endpoint.
-/

public section

namespace Purelib.Integration.Partition.Unit.Normalized

open Purelib.Data.Rat
open Purelib.Data.List.Rat.Linear
open Purelib.Integration.Partition

/-- Sum the lengths of the actual closed cells that meet the initial interval. -/
@[expose] def initialLength (partition : Normalized) (endpoint : Fraction.Rational) : Fraction.Rational :=
  (partition.intervals.map (fun interval =>
    if interval.start ≤ endpoint then interval.signedLength else 0)).sum

/-- Cells meeting an initial region cost at most its endpoint plus one mesh width.

Every marked cell is contained in the initial region expanded by the positive
mesh bound and clipped to the unit interval. Exact clamped lengths telescope
over the original partition, including a cell touching the endpoint. -/
theorem initialLength_le (partition : Normalized) (endpoint radius : Fraction.Rational)
    (endpointNonnegative : 0 ≤ endpoint) (radiusPositive : 0 < radius)
    (small : ∀ interval ∈ partition.intervals, interval.signedLength < radius) :
    partition.initialLength endpoint ≤ endpoint + radius := by
  let cover : Interval := ⟨0, min 1 (endpoint + radius)⟩
  have totalNonnegative : 0 ≤ endpoint + radius := by
    have added := Fraction.Order.Arithmetic.add_le_add_direct endpointNonnegative radiusPositive.le
    change (0 : Fraction.Rational) ≤ endpoint + radius at added
    exact added
  have coverNonnegative : 0 ≤ cover.finish :=
    Fraction.Order.Basic.le_min (by decide) totalNonnegative
  have coverLower : 0 ≤ cover.start := by
    change (0 : Fraction.Rational) ≤ 0
    decide
  have coverUpper : cover.finish ≤ 1 := Fraction.Order.Basic.min_le_left _ _
  let markedLength (interval : Interval) : Fraction.Rational :=
    if interval.start ≤ endpoint then interval.signedLength else 0
  let clippedLength : Interval → Fraction.Rational := cover.clampedLength
  have each : ∀ interval ∈ partition.intervals, markedLength interval ≤ clippedLength interval := by
    intro interval member
    dsimp only [markedLength, clippedLength]
    have valid := partition.valid interval member
    by_cases marked : interval.start ≤ endpoint
    · rw [ite_eq_left marked]
      have shifted := Fraction.Order.Arithmetic.add_le_add_direct marked (small interval member).le
      have lengthIdentity : interval.start + interval.signedLength = interval.finish := by
        dsimp [Interval.signedLength]
        ring1
      have finish_le : interval.finish ≤ endpoint + radius := lengthIdentity ▸ shifted
      have inside : interval.finish ≤ cover.finish := Fraction.Order.Basic.le_min valid.2.2 finish_le
      have equal : cover.clampedLength interval = interval.signedLength :=
        cover.clamp_child_length interval valid.1 valid.2.1.le inside
      exact (Fraction.Order.Basic.le_refl interval.signedLength).trans_eq equal.symm
    · rw [ite_eq_right marked]
      exact cover.clampedLength_nonnegative interval valid.2.1.le
  have bounded := @sum_le Interval markedLength clippedLength partition.intervals each
  have total := partition.clampedLength_sum_of_bounds cover coverLower coverNonnegative coverUpper
  have coverLength : cover.signedLength = cover.finish :=
    Purelib.Algebra.Ring.Normalization.sub_zero cover.finish
  calc
    partition.initialLength endpoint ≤ (partition.intervals.map cover.clampedLength).sum := bounded
    _ = cover.signedLength := total
    _ = cover.finish := coverLength
    _ ≤ endpoint + radius := Fraction.Order.Basic.min_le_right 1 (endpoint + radius)

end Purelib.Integration.Partition.Unit.Normalized

end
