module

public import Purelib.Geometry.Polygons.SignedArea.IntervalFlux
public import Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions
import Purelib.Geometry.Rectangle.Partition.PreparedSegmentCuts
import Purelib.Data.List.Rat.Linear
import Purelib.Tactic.Ring

/-! Exact displacement of an original oriented interval bank over a retained chamber partition. -/

namespace Purelib.Geometry.Polygons.SignedArea.IntervalFlux

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rectangle
open Purelib.Geometry.Rectangle.Partition
open PreparedAxisPartitions (Interval)
open Purelib.Polynomial.Geometry.Grid.AxisWalks (IncreasingWalk)
open Purelib.Data.List.Rat.Linear (sum_congr sum_mul_right)

/-- The directed scalar potential of one endpoint at a cut. -/
private def endpointPotential (endpoint cut : Rational) : Rational :=
  if endpoint ≤ cut then cut - endpoint else 0

/-- The scalar potential of an original ordered interval bank at a cut. -/
private def potential (edges : List (Rational × Rational)) (cut : Rational) : Rational :=
  (edges.map fun edge => endpointPotential edge.1 cut - endpointPotential edge.2 cut).sum

/-- Between consecutive retained events the endpoint potential advances by its constant slope. -/
private theorem endpoint_step (endpoint : Rational) (interval : Interval)
    (outside : endpoint ≤ interval.lower ∨ interval.upper ≤ endpoint) :
    endpointPotential endpoint interval.upper - endpointPotential endpoint interval.lower =
      (if endpoint ≤ (interval.lower + interval.upper) / 2 then 1 else 0) *
        (interval.upper - interval.lower) := by
  have mid := PreparedSegmentCuts.midpoint_bounds interval
  have ordered : interval.lower < interval.upper := interval.ordered
  cases outside with
  | inl left =>
      rw [endpointPotential, endpointPotential, ite_eq_left (left.trans ordered.le),
        ite_eq_left left, ite_eq_left (left.trans mid.1.le)]
      ring1
  | inr right =>
      have lo : ¬ endpoint ≤ interval.lower := (ordered.trans_le right).not_ge
      have middle := (mid.2.trans_le right).not_ge
      by_cases top : endpoint ≤ interval.upper
      · have same := Basic.le_antisymm endpoint interval.upper top right
        rw [endpointPotential, endpointPotential, ite_eq_left top, ite_eq_right lo, ite_eq_right middle, same]
        ring1
      · rw [endpointPotential, endpointPotential, ite_eq_right top, ite_eq_right lo, ite_eq_right middle]
        ring1

/-- The exact potential increase in a chamber is its signed crossing times its actual width. -/
private theorem potential_step (edges : List (Rational × Rational)) (interval : Interval)
    (outside : ∀ edge ∈ edges, (edge.1 ≤ interval.lower ∨ interval.upper ≤ edge.1) ∧
      (edge.2 ≤ interval.lower ∨ interval.upper ≤ edge.2)) :
    potential edges interval.upper - potential edges interval.lower =
      crossings edges ((interval.lower + interval.upper) / 2) * (interval.upper - interval.lower) := by
  induction edges with
  | nil => change (0 : Rational) - 0 = 0 * _; ring1
  | cons edge rest ih =>
      have head := outside edge (List.Mem.head _)
      have tail := ih (fun entry member => outside entry (List.Mem.tail _ member))
      change
        ((endpointPotential edge.1 interval.upper - endpointPotential edge.2 interval.upper) +
            potential rest interval.upper) -
          ((endpointPotential edge.1 interval.lower - endpointPotential edge.2 interval.lower) +
            potential rest interval.lower) =
        ((if edge.1 ≤ (interval.lower + interval.upper) / 2 then 1 else 0) -
          (if edge.2 ≤ (interval.lower + interval.upper) / 2 then 1 else 0) +
          crossings rest ((interval.lower + interval.upper) / 2)) * (interval.upper - interval.lower)
      have left := endpoint_step edge.1 interval head.1
      have right := endpoint_step edge.2 interval head.2
      calc
        _ = (endpointPotential edge.1 interval.upper - endpointPotential edge.1 interval.lower) -
          (endpointPotential edge.2 interval.upper - endpointPotential edge.2 interval.lower) +
          (potential rest interval.upper - potential rest interval.lower) := by ring1
        _ = _ := by rw [left, right, tail]; ring1

/-- The potential difference telescopes along the actual retained interval walk. -/
private theorem potential_walk (edges : List (Rational × Rational)) {intervals : List Interval}
    (outside : ∀ interval ∈ intervals, ∀ edge ∈ edges,
      (edge.1 ≤ interval.lower ∨ interval.upper ≤ edge.1) ∧
        (edge.2 ≤ interval.lower ∨ interval.upper ≤ edge.2))
    {lower upper : Rational} (walk : IncreasingWalk intervals lower upper) :
    potential edges upper - potential edges lower =
      (walk.edges.map fun interval =>
        crossings edges ((interval.lower + interval.upper) / 2) *
          (interval.upper - interval.lower)).sum := by
  induction walk with
  | nil _ => change _ = 0; ring1
  | @cons interval member finish tail ih =>
      have head := potential_step edges interval (outside interval member)
      calc
        _ = (potential edges interval.upper - potential edges interval.lower) +
            (potential edges finish - potential edges interval.upper) := by
          change potential edges finish - potential edges interval.lower = _
          ring1
        _ = _ := congrArg₂ (· + ·) head ih

/-- At the original interval bounds the potential difference reads the original edge displacement. -/
private theorem potential_endpoints (edges : List (Rational × Rational)) (lower upper : Rational)
    (bounds : ∀ edge ∈ edges, lower ≤ edge.1 ∧ edge.1 ≤ upper ∧ lower ≤ edge.2 ∧ edge.2 ≤ upper) :
    potential edges upper - potential edges lower = displacement edges := by
  induction edges with
  | nil => change (0 : Rational) - 0 = 0; ring1
  | cons edge rest ih =>
      have side := bounds edge (List.Mem.head _)
      have tail := ih (fun e member => bounds e (List.Mem.tail _ member))
      have low (v : Rational) (above : lower ≤ v) : endpointPotential v lower = 0 := by
        by_cases same : v ≤ lower
        · rw [endpointPotential, ite_eq_left same, Basic.le_antisymm v lower same above]
          ring1
        · exact ite_eq_right same
      change ((endpointPotential edge.1 upper - endpointPotential edge.2 upper) + potential rest upper) -
        ((endpointPotential edge.1 lower - endpointPotential edge.2 lower) + potential rest lower) =
          (edge.2 - edge.1) + displacement rest
      rw [low edge.1 side.1, low edge.2 side.2.2.1, endpointPotential, endpointPotential, ite_eq_left side.2.1,
        ite_eq_left side.2.2.2, ← tail]
      ring1

/-- Signed crossings integrated over the actual retained chambers give the original displacement.

The partition contains both endpoints of every original edge occurrence.
Identical endpoint coordinates can be coalesced in the partition with no
change to the oriented edge bank or its signed readings.
-/
public theorem displacement_eq_chamber_sum (edges : List (Rational × Rational)) {lower upper : Rational}
    {cuts : List Rational} (partition : AxisPartition lower upper cuts)
    (bounds : ∀ edge ∈ edges, lower ≤ edge.1 ∧ edge.1 ≤ upper ∧ lower ≤ edge.2 ∧ edge.2 ≤ upper)
    (events : ∀ edge ∈ edges, edge.1 ∈ cuts ∧ edge.2 ∈ cuts) :
    displacement edges = (partition.intervals.map fun interval =>
      crossings edges ((interval.lower + interval.upper) / 2) * (interval.upper - interval.lower)).sum := by
  have walk := potential_walk edges (fun interval member edge occurrence =>
    ⟨partition.cut_outside member (events edge occurrence).1,
      partition.cut_outside member (events edge occurrence).2⟩) partition.walk
  rw [partition.walk_edges, potential_endpoints edges lower upper bounds] at walk
  exact walk

/-- One common signed crossing on every retained chamber gives that sign times the original width. -/
public theorem displacement_of_constant_chambers (edges : List (Rational × Rational)) {lower upper : Rational}
    {cuts : List Rational} (partition : AxisPartition lower upper cuts)
    (bounds : ∀ edge ∈ edges, lower ≤ edge.1 ∧ edge.1 ≤ upper ∧ lower ≤ edge.2 ∧ edge.2 ≤ upper)
    (events : ∀ edge ∈ edges, edge.1 ∈ cuts ∧ edge.2 ∈ cuts) (sign : Rational)
    (signed : ∀ interval ∈ partition.intervals, crossings edges ((interval.lower + interval.upper) / 2) = sign) :
    displacement edges = sign * (upper - lower) := by
  rw [displacement_eq_chamber_sum edges partition bounds events]
  have factored := sum_mul_right (fun interval : Interval => interval.upper - interval.lower) sign partition.intervals
  have widths (intervals : List Interval) :
      (intervals.map (fun interval => interval.upper - interval.lower)).sum =
        AxisPartition.widthSum intervals := by
    induction intervals with
    | nil => rfl
    | cons interval rest ih =>
        change interval.upper - interval.lower + (rest.map (fun item => item.upper - item.lower)).sum =
          interval.upper - interval.lower + AxisPartition.widthSum rest
        rw [ih]
  calc
    _ = (partition.intervals.map fun interval => (interval.upper - interval.lower) * sign).sum := by
      apply sum_congr
      intro interval member
      rw [signed interval member]
      ring1
    _ = _ := by
      rw [factored, widths, partition.widthSum_eq]
      ring1

end Purelib.Geometry.Polygons.SignedArea.IntervalFlux
