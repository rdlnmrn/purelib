module

public import Purelib.Geometry.Surfaces.Triangulation.AffineCut.Stage
import Purelib.Data.Fin.Check
import Purelib.Geometry.Surfaces.Triangulation.AffineCut.Sweep.Coordinates

/-! # One paired-edge schedule for planes requested by original source faces -/

namespace Purelib.Geometry.Surfaces.Triangulation.AffineCut.Stage

open Purelib.Data.Fin (Check)
open Purelib.Data.List.OfFn.Basic (getElem_ofFn length_ofFn)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space.Metric (Plane3)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation
open Purelib.Topology.Surface.Triangulation.EdgeSplit.Interior (Schedule)

variable {vertices faces : Nat} {original : Stokes.Triangulation vertices faces}
  {originalPoints : Fin vertices → Vector3 Rational}

/-- Read the requested plane of an original source parent at an actual paired edge.

The original parent on the forward occurrence has priority. If it
requests no plane, the original parent on the opposite occurrence
supplies its request.
-/
public def batchPlane (stage : Stage original originalPoints) (planes : Fin faces → Option (Plane3 Rational))
    (pair : Fin stage.owner.internalEdges.length) : Option (Plane3 Rational) :=
  let first := stage.incidence.corner (.interior pair false)
  let last := stage.incidence.corner (.interior pair true)
  match planes (stage.parent first.face) with
  | some plane => some plane
  | none => planes (stage.parent last.face)

/-- Read the exact strict root clock of the selected plane in the original forward edge orientation. -/
public def batchClock (stage : Stage original originalPoints) (planes : Fin faces → Option (Plane3 Rational))
    (pair : Fin stage.owner.internalEdges.length) : Option {time : Rational // 0 < time ∧ time < 1} :=
  match stage.batchPlane planes pair with
  | none => none
  | some plane =>
    let ends := edgeEndpoints stage.owner stage.point pair
    match checkEdgeRoot (level plane ends.1) (level plane ends.2) with
    | .crossing clock inside _ _ => some ⟨clock, inside⟩
    | .constant _ | .outside .. => none

set_option genInjectivity false in
/-- The original batch crossing clocks, indexed by actual paired edges. -/
public structure BatchRequests (stage : Stage original originalPoints) (planes : Fin faces → Option (Plane3 Rational))
    where
  /-- The retained clock outcome at each original forward paired edge. -/
  clocks : Array (Option {time : Rational // 0 < time ∧ time < 1})
  /-- The materialized bank has exactly one entry for each original pair. -/
  size_eq : clocks.size = stage.owner.internalEdges.length
  /-- Each stored clock is exactly the original selected plane root. -/
  reads : ∀ pair : Fin stage.owner.internalEdges.length,
    clocks[pair.val]'(size_eq.symm ▸ pair.isLt) = stage.batchClock planes pair

namespace BatchRequests

/-- Materialize all original batch root clocks before the paired-edge traversal. -/
public def build (stage : Stage original originalPoints) (planes : Fin faces → Option (Plane3 Rational)) :
    BatchRequests stage planes := by
  let clocks := (List.ofFn (stage.batchClock planes)).toArray
  have size : clocks.size = stage.owner.internalEdges.length := length_ofFn
  exact ⟨clocks, size, fun pair => getElem_ofFn (stage.batchClock planes) pair _⟩

variable {stage : Stage original originalPoints} {planes : Fin faces → Option (Plane3 Rational)}

/-- Read a paired-edge clock in the same retained bank. -/
public def get (requests : BatchRequests stage planes) (pair : Fin stage.owner.internalEdges.length) :
    Option {time : Rational // 0 < time ∧ time < 1} :=
  requests.clocks[pair.val]'(requests.size_eq.symm ▸ pair.isLt)

/-- The original pair reads exactly its selected plane root. -/
public theorem get_eq (requests : BatchRequests stage planes) (pair : Fin stage.owner.internalEdges.length) :
    requests.get pair = stage.batchClock planes pair :=
  requests.reads pair

/-- Supply the original forward spatial point for a retained strict crossing clock. -/
public def sample (requests : BatchRequests stage planes) (pair : Fin stage.owner.internalEdges.length) :
    Option (Vector3 Rational) :=
  let ends := edgeEndpoints stage.owner stage.point pair
  (requests.get pair).map fun time => segmentPoint ends.1 ends.2 time.val

/-- Recover the same stored strict edge clock and exact spatial point of a batch request. -/
private def sampleClock (requests : BatchRequests stage planes) (pair : Fin stage.owner.internalEdges.length)
    (point : Vector3 Rational) (asked : requests.sample pair = some point) :
    ScheduledClock stage.owner stage.point pair point := by
  unfold sample at asked
  cases saved : requests.get pair with
  | none => rw [saved] at asked; cases asked
  | some clock =>
    rw [saved] at asked
    exact ⟨clock.val, clock.property, (Option.some.inj asked).symm⟩

end BatchRequests

/-- A batch child must lie on one closed side of the plane requested by its initial source parent. -/
@[expose] public def BatchConforms (stage : Stage original originalPoints)
    (planes : Fin faces → Option (Plane3 Rational))
    {request : Fin stage.owner.internalEdges.length → Option (Vector3 Rational)}
    (run : Schedule.Whole stage.incidence stage.point request) (child : Fin run.triangulation.2.1) : Prop :=
  match planes (stage.parent (run.faceParent child)) with
  | none => True
  | some plane => OnSide plane (faceCorners run.triangulation.2.2 run.point child)

/-- Check a batch child's exact assigned weak-side obligation. -/
private def decideBatchConforms (stage : Stage original originalPoints) (planes : Fin faces → Option (Plane3 Rational))
    {request : Fin stage.owner.internalEdges.length → Option (Vector3 Rational)}
    (run : Schedule.Whole stage.incidence stage.point request) (child : Fin run.triangulation.2.1) :
    Decidable (BatchConforms stage planes run child) := by
  unfold BatchConforms
  split <;> infer_instance

set_option genInjectivity false in
/-- One batch of parent planes, run on the original paired-edge schedule and checked on its actual endpoint. -/
public structure BatchStep (stage : Stage original originalPoints) (planes : Fin faces → Option (Plane3 Rational))
    where
  /-- The retained original edge clock bank for the requested planes. -/
  requests : BatchRequests stage planes
  /-- The one completed original-pair traversal for the stored batch samples. -/
  run : Schedule.Whole stage.incidence stage.point requests.sample
  /-- The actual child coordinates on all immediate source parents. -/
  coordinates : CoordinateBank run
  /-- The exact requested weak-side test at each actual child. -/
  sides : Check (BatchConforms stage planes run)

/-- Execute all original paired-edge requests once and inspect the actual children. -/
public def cutBatch (stage : Stage original originalPoints) (planes : Fin faces → Option (Plane3 Rational)) :
    BatchStep stage planes :=
  let requests := BatchRequests.build stage planes
  let run := Schedule.runWhole stage.incidence stage.point requests.sample
  letI : DecidablePred (BatchConforms stage planes run) := decideBatchConforms stage planes run
  ⟨requests, run, checkClockedChildren run requests.sampleClock, Check.check (BatchConforms stage planes run)⟩

namespace BatchStep

variable {stage : Stage original originalPoints} {planes : Fin faces → Option (Plane3 Rational)}

set_option genInjectivity false in
/-- An accepted batch retains exact coordinates and all originally requested side checks. -/
public structure Accepted (step : BatchStep stage planes) : Prop where
  /-- Every retained child has exact coordinates in its actual immediate parent. -/
  coordinates : ∀ child, (step.coordinates.get child).Ready
  /-- Every retained child conforms to the plane requested by its actual original parent. -/
  sides : ∀ child, BatchConforms stage planes step.run child

set_option genInjectivity false in
/-- The first exact failure of one batch or its complete inspected acceptance. -/
public inductive Outcome (step : BatchStep stage planes) where
  /-- This original requested plane still crosses the indicated actual endpoint child. -/
  | straddles (child : Fin step.run.triangulation.2.1) (plane : Plane3 Rational)
      (asked : planes (stage.parent (step.run.faceParent child)) = some plane)
      (failure : ¬ OnSide plane (faceCorners step.run.triangulation.2.2 step.run.point child))
  /-- The indicated actual child could not be read in its original immediate parent. -/
  | coordinates (child : Fin step.run.triangulation.2.1) (failure : ¬ (step.coordinates.get child).Ready)
  /-- The original coordinates and every requested weak comparison were checked. -/
  | accepted (certificate : step.Accepted)

/-- Read the retained side and coordinate checks without rebuilding the original batch. -/
public def outcome (step : BatchStep stage planes) : step.Outcome :=
  match step.sides with
  | .valid sides =>
    match Check.check (fun child => (step.coordinates.get child).Ready) with
    | .invalid child failed => .coordinates child failed
    | .valid coordinates => .accepted ⟨coordinates, sides⟩
  | .invalid child failure => by
    match chosen : planes (stage.parent (step.run.faceParent child)) with
    | none =>
      apply False.elim (failure ?_)
      unfold BatchConforms
      rw [chosen]
      exact True.intro
    | some plane =>
      refine .straddles child plane chosen (fun side => failure ?_)
      unfold BatchConforms
      rw [chosen]
      exact side

/-- Read a checked immediate-parent coordinate from the original batch bank. -/
private def acceptedRows (step : BatchStep stage planes) (ready : step.Accepted)
    (child : Fin step.run.triangulation.2.1) (slot : Fin 3) :
    Coordinates (faceCorners stage.owner stage.point (step.run.faceParent child))
      (faceCorners step.run.triangulation.2.2 step.run.point child slot) :=
  (step.coordinates.get child).row (ready.coordinates child) slot

/-- Advance to the actual accepted batch endpoint, composing ancestry and the original coordinate rows. -/
public def accept (step : BatchStep stage planes) (ready : step.Accepted) : Stage original originalPoints :=
  stage.advanceCoordinates step.run (step.acceptedRows ready)

/-- Read the actual immediate parent of an accepted batch child. -/
public def acceptParent (step : BatchStep stage planes) (ready : step.Accepted)
    (child : Fin (step.accept ready).faceCount) : Fin stage.faceCount :=
  step.run.faceParent child

/-- Read the retained exact coordinates of an accepted batch corner in its immediate parent. -/
public def acceptCoordinate (step : BatchStep stage planes) (ready : step.Accepted)
    (child : Fin (step.accept ready).faceCount) (slot : Fin 3) :
    Coordinates (faceCorners stage.owner stage.point (step.acceptParent ready child))
      (faceCorners (step.accept ready).owner (step.accept ready).point child slot) :=
  (stage.advance_corner step.run (step.acceptedRows ready) child slot).symm ▸
    step.acceptedRows ready child slot

/-- The accepted child's initial source index comes through its actual immediate parent. -/
public theorem accept_parent (step : BatchStep stage planes) (ready : step.Accepted)
    (child : Fin (step.accept ready).faceCount) :
    (step.accept ready).parent child = stage.parent (step.acceptParent ready child) :=
  stage.advance_parent step.run (step.acceptedRows ready) child

/-- Previously processed global planes remain registered on the accepted batch endpoint. -/
public theorem accept_planes (step : BatchStep stage planes) (ready : step.Accepted) :
    (step.accept ready).planes = stage.planes := (rfl)

/-- Every accepted batch child conforms to the plane requested by its actual original source parent. -/
public theorem accept_conforms (step : BatchStep stage planes) (ready : step.Accepted)
    (child : Fin (step.accept ready).faceCount) {plane : Plane3 Rational}
    (selected : planes ((step.accept ready).parent child) = some plane) :
    OnSide plane (faceCorners (step.accept ready).owner (step.accept ready).point child) := by
  have asked := (congrArg planes (step.accept_parent ready child)).symm.trans selected
  have obtained := ready.sides child
  unfold BatchConforms at obtained
  change planes (stage.parent (step.run.faceParent child)) = some plane at asked
  rw [asked] at obtained
  exact stage.advance_onside step.run (step.acceptedRows ready) child obtained

/-- Earlier conformance on an original-parent region survives the whole batch.

The exact child rows belong to its actual immediate parent, including
at edges affected by a neighboring request in this batch.
-/
public theorem accept_priorConforms (step : BatchStep stage planes) (ready : step.Accepted)
    (previous : Plane3 Rational) (region : Fin faces → Prop)
    (prior : ∀ child, region (stage.parent child) → OnSide previous (faceCorners stage.owner stage.point child))
    (child : Fin (step.accept ready).faceCount) (member : region ((step.accept ready).parent child)) :
    OnSide previous (faceCorners (step.accept ready).owner (step.accept ready).point child) := by
  rw [step.accept_parent ready child] at member
  exact (prior (step.acceptParent ready child) member).refines (step.acceptCoordinate ready child)

end BatchStep
end Purelib.Geometry.Surfaces.Triangulation.AffineCut.Stage
