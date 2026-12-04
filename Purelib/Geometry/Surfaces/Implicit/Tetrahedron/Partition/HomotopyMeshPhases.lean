module

public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Interpolant.Homotopy.Mesh
public import Purelib.Data.Vector.Dependent
import Purelib.Data.Rat.Interval.Bisection
import Purelib.Data.Rat.Fraction.Order.Basic

/-! # Retained mesh attempts in every original open phase -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionVolume.Homotopy.Samples

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Interval.Bisection (midpoint lower_lt_midpoint midpoint_lt_upper)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rectangle (AxisPartition)
open Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions (Interval)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition (CommonRefinement)
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box} {sourcePartition targetPartition : box.Partition} {equation : Sparse Rational 3}
  {source : SectionVolume equation sourcePartition} {target : SectionVolume equation targetPartition}
  {shared : CommonRefinement sourcePartition targetPartition}

namespace PhaseMeshes

/-- Sample an original open clock interval at its exact rational midpoint. -/
public def sampleTime (interval : Interval) : Rational :=
  midpoint ⟨interval.lower, interval.upper, interval.ordered.le⟩

/-- The selected rational sample lies strictly inside its original interval. -/
public theorem sampleTime_inside (interval : Interval) :
    interval.lower < sampleTime interval ∧ sampleTime interval < interval.upper :=
  ⟨lower_lt_midpoint _ interval.ordered, midpoint_lt_upper _ interval.ordered⟩

end PhaseMeshes

set_option genInjectivity false in
/-- Retain the midpoint mesh attempt of every original open phase in clock order.

The clock bank is the complete original sampled event partition. Both ready
meshes and the original obstructions are retained, including persistent
zero vertices and failed incidence checks.
-/
public structure PhaseMeshes (saved : Samples source target shared) (proper : box.Proper) where
  /-- The actual sorted and deduplicated original clocks with adjacent phases. -/
  clocks : AxisPartition 0 1 saved.events
  /-- The retained clock partition is the original one. -/
  clocks_eq : clocks = saved.clocks
  /-- Each original cached interval has its own midpoint mesh attempt. -/
  attempts : DependentVector (fun index : Fin clocks.intervals.length =>
    AtTime.MeshCheck (saved.atTime (PhaseMeshes.sampleTime (clocks.intervals.get index))) proper)
  /-- The saved attempts are the results of the original mesh checker. -/
  attempts_eq : ∀ index, attempts.get index =
    (saved.atTime (PhaseMeshes.sampleTime (clocks.intervals.get index))).checkMesh proper

namespace PhaseMeshes

variable {saved : Samples source target shared} {proper : box.Proper}

/-- Compute the original clock partition once and attempt each original phase at its midpoint. -/
public def build (saved : Samples source target shared) (proper : box.Proper) : PhaseMeshes saved proper :=
  let clocks := saved.clocks
  let prepare (index : Fin clocks.intervals.length) :=
    (saved.atTime (sampleTime (clocks.intervals.get index))).checkMesh proper
  ⟨clocks, rfl, DependentVector.ofFn prepare, DependentVector.ofFn_get prepare⟩

/-- Read the actual common clock of two consecutive retained open phases. -/
public def eventTime (phases : PhaseMeshes saved proper) (pair : Fin (phases.clocks.intervals.length - 1)) :
    Rational :=
  (phases.clocks.intervals.get (phases.clocks.previousIndex pair)).upper

/-- The same event is the lower endpoint of the immediate following original interval. -/
public theorem eventTime_eq_next (phases : PhaseMeshes saved proper)
    (pair : Fin (phases.clocks.intervals.length - 1)) :
    phases.eventTime pair = (phases.clocks.intervals.get (phases.clocks.nextIndex pair)).lower := by
  unfold eventTime
  exact phases.clocks.consecutive pair.val (phases.clocks.nextIndex pair).isLt

/-- The common clock of consecutive original phases is one of the actual isolated vertex events. -/
public theorem eventTime_mem (phases : PhaseMeshes saved proper) (pair : Fin (phases.clocks.intervals.length - 1)) :
    phases.eventTime pair ∈ saved.events := by
  let earlier := phases.clocks.intervals.get (phases.clocks.previousIndex pair)
  let later := phases.clocks.intervals.get (phases.clocks.nextIndex pair)
  have earlierMem : earlier ∈ phases.clocks.intervals := List.get_mem _ _
  have laterMem : later ∈ phases.clocks.intervals := List.get_mem _ _
  have afterZero : 0 < phases.eventTime pair :=
    (phases.clocks.interval_bounds earlierMem).1.trans_lt earlier.ordered
  have beforeOne : phases.eventTime pair < 1 :=
    (phases.eventTime_eq_next pair).symm ▸ later.ordered.trans_le (phases.clocks.interval_bounds laterMem).2
  have coordinate := (phases.clocks.endpoints_mem earlierMem).2
  rcases (phases.clocks.coordinates_spec _).mp coordinate with first | last | event
  · exact (afterZero.ne' first).elim
  · exact (beforeOne.ne last).elim
  · exact event.1

/-- Both actual midpoint samples are in the unit time interval and straddle their common event. -/
public theorem eventTime_between (phases : PhaseMeshes saved proper)
    (pair : Fin (phases.clocks.intervals.length - 1)) :
    let early := sampleTime (phases.clocks.intervals.get (phases.clocks.previousIndex pair))
    let late := sampleTime (phases.clocks.intervals.get (phases.clocks.nextIndex pair))
    0 ≤ early ∧ early < phases.eventTime pair ∧ phases.eventTime pair < late ∧ late ≤ 1 := by
  let earlier := phases.clocks.intervals.get (phases.clocks.previousIndex pair)
  let later := phases.clocks.intervals.get (phases.clocks.nextIndex pair)
  have earlyBounds := phases.clocks.interval_bounds (List.get_mem _ (phases.clocks.previousIndex pair))
  have lateBounds := phases.clocks.interval_bounds (List.get_mem _ (phases.clocks.nextIndex pair))
  exact ⟨earlyBounds.1.trans (sampleTime_inside earlier).1.le, (sampleTime_inside earlier).2,
    (phases.eventTime_eq_next pair).symm ▸ (sampleTime_inside later).1,
    (sampleTime_inside later).2.le.trans lateBounds.2⟩

/-- No different original event lies strictly between the two midpoint samples of consecutive phases. -/
public theorem eventTime_unique_between (phases : PhaseMeshes saved proper)
    (pair : Fin (phases.clocks.intervals.length - 1)) {event : Rational} (member : event ∈ saved.events)
    (afterEarly : sampleTime (phases.clocks.intervals.get (phases.clocks.previousIndex pair)) < event)
    (beforeLate : event < sampleTime (phases.clocks.intervals.get (phases.clocks.nextIndex pair))) :
    event = phases.eventTime pair := by
  let earlier := phases.clocks.intervals.get (phases.clocks.previousIndex pair)
  let later := phases.clocks.intervals.get (phases.clocks.nextIndex pair)
  have afterBoundary : phases.eventTime pair ≤ event :=
    (phases.clocks.cut_outside (List.get_mem _ (phases.clocks.previousIndex pair)) member).elim
      (fun before => ((sampleTime_inside earlier).1.not_ge (afterEarly.le.trans before)).elim) id
  have beforeBoundary : event ≤ later.lower :=
    (phases.clocks.cut_outside (List.get_mem _ (phases.clocks.nextIndex pair)) member).elim id
      (fun after => ((sampleTime_inside later).2.not_ge (after.trans beforeLate.le)).elim)
  rw [phases.eventTime_eq_next pair] at afterBoundary ⊢
  exact Basic.le_antisymm _ _ beforeBoundary afterBoundary

end PhaseMeshes

end Purelib.Geometry.Surfaces.Implicit.SectionVolume.Homotopy.Samples
