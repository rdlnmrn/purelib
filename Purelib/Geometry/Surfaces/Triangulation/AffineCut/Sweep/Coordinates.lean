module

public import Purelib.Geometry.Surfaces.Triangulation.AffineCut.Sweep
import Purelib.Geometry.Surfaces.Triangulation.AffineCut.Triangle
import Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces
import Purelib.Data.Fin.Check
import Purelib.Data.Vector.Dependent

/-! # Child coordinates from the original paired-edge insertions -/

namespace Purelib.Geometry.Surfaces.Triangulation.AffineCut

open Purelib.Data.Fin (Check)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Space.Face (Chart)
open Purelib.Geometry.Space.Metric (Plane3)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Surface.Triangulation (Corner Gluing Incidence Slot)
open Purelib.Topology.Surface.Triangulation.EdgeSplit.Interior (Schedule)

variable {vertices faces : Nat} {owner : Stokes.Triangulation vertices faces} {gluing : Gluing owner}
  {checked : Incidence gluing} {points : Fin vertices → Vector3 Rational}
  {plane : Plane3 Rational} {request : Fin owner.internalEdges.length → Option (Vector3 Rational)}

/-- An exact forward clock for a sampled point of its original paired edge. -/
public abbrev ScheduledClock (owner : Stokes.Triangulation vertices faces)
    (points : Fin vertices → Vector3 Rational) (pair : Fin owner.internalEdges.length) (sample : Vector3 Rational) :=
  let endpoints := edgeEndpoints owner points pair
  {time : Rational // (0 < time ∧ time < 1) ∧ sample = segmentPoint endpoints.1 endpoints.2 time}

set_option genInjectivity false in
/-- A retained new vertex and the exact original forward edge clock generating it. -/
private structure Insertion (run : Schedule.Whole checked points request)
    (pair : Fin owner.internalEdges.length) where
  vertex : Fin run.triangulation.1
  time : Rational
  interior : 0 < time ∧ time < 1
  position : let endpoints := edgeEndpoints owner points pair
    run.point vertex = segmentPoint endpoints.1 endpoints.2 time

/-- Materialize the original scheduled vertex and its exact source clock once per original pair. -/
private def insertions (run : Schedule.Whole checked points request)
    (clockAt : ∀ pair sample, request pair = some sample → ScheduledClock owner points pair sample) :
    DependentVector (fun pair => Option (Insertion run pair)) :=
  DependentVector.ofFn fun pair =>
    match read : request pair with
    | none => none
    | some sample =>
      let placed := run.locateInserted pair sample read
      let clock := clockAt pair sample read
      some ⟨placed.val, clock.val, clock.property.1, placed.property.2.trans clock.property.2⟩

/-- A known original position of one exact endpoint vertex in an actual original parent. -/
private abbrev ParentRow (run : Schedule.Whole checked points request) (parent : Fin faces) :=
  (vertex : Fin run.triangulation.1) × Coordinates (faceCorners owner points parent) (run.point vertex)

/-- Lift one actual retained parent corner by the schedule's original vertex embedding. -/
private def oldRow (run : Schedule.Whole checked points request) (parent : Fin faces)
    (triangle : Stokes.OrientedTriangle vertices) (reads : triangle = owner.faces parent) (slot : Fin 3) :
    ParentRow run parent := by
  let vertex := SewnPrimitiveFaces.corner triangle slot
  have same : points vertex = faceCorners owner points parent slot := by
    unfold vertex
    rw [reads]
    rfl
  exact ⟨run.oldVertex vertex, ((run.oldVertex_point vertex).trans same).symm ▸
    Coordinates.atCorner (faceCorners owner points parent) slot⟩

/-- The forward source clock uses the endpoint slots of the actual occurrence, in the correct order. -/
private def insertedRow (run : Schedule.Whole checked points request) (parent : Fin faces) (slot : Fin 3)
    (pair : Fin owner.internalEdges.length) (direction : Bool)
    (selected : checked.slot ⟨parent, slot⟩ = .interior pair direction) (placed : Insertion run pair) :
    ParentRow run parent := by
  let corner : Corner owner := ⟨parent, slot⟩
  let corners := faceCorners owner points parent
  let first := Coordinates.atCorner corners slot
  let last := Coordinates.atCorner corners (Corner.nextPosition slot)
  have placedEdge : (Slot.interior pair direction : Slot owner).edge = corner.edge :=
    (congrArg Slot.edge selected).symm.trans (checked.slot_edge corner)
  refine ⟨placed.vertex, placed.position.symm ▸ ?_⟩
  cases direction
  · change Coordinates corners (segmentPoint (points (Slot.interior pair false : Slot owner).edge.start)
      (points (Slot.interior pair false : Slot owner).edge.finish) placed.time)
    rw [placedEdge]
    exact first.segment last placed.time placed.interior.1.le placed.interior.2.le
  · have forward : (Slot.interior pair false : Slot owner).edge = corner.edge.reverse :=
      (Slot.opposite_edge pair true).trans (congrArg Stokes.OrientedEdge.reverse placedEdge)
    change Coordinates corners (segmentPoint (points (Slot.interior pair false : Slot owner).edge.start)
      (points (Slot.interior pair false : Slot owner).edge.finish) placed.time)
    rw [forward]
    exact last.segment first placed.time placed.interior.1.le placed.interior.2.le

/-- Read the original inserted point of one actual outgoing occurrence when it was scheduled. -/
private def edgeRow (run : Schedule.Whole checked points request)
    (saved : DependentVector (fun pair => Option (Insertion run pair))) (parent : Fin faces) (slot : Fin 3) :
    Option (ParentRow run parent) :=
  match selected : checked.slot ⟨parent, slot⟩ with
  | .boundary _ => none
  | .interior pair direction => (saved.get pair).map (insertedRow run parent slot pair direction selected)

/-- Retain the genuine indexed corner rows and the chart of the same original face.

The ordered triangle labels are read once. Its three corner rows share
that triangle, as do the two spatial edges used by its exact chart.
-/
private def parentRows (run : Schedule.Whole checked points request)
    (saved : DependentVector (fun pair => Option (Insertion run pair))) (parent : Fin faces) :
    List (Option (ParentRow run parent)) ×
      let corners := faceCorners owner points parent
      Chart.Preparation (triangleEdge corners 1) (triangleEdge corners 2) :=
  let triangle := owner.faces parent
  let original := oldRow run parent triangle rfl
  let positions := fun slot => points (SewnPrimitiveFaces.corner triangle slot)
  ⟨[some (original 0), some (original 1), some (original 2),
    edgeRow run saved parent 0, edgeRow run saved parent 1, edgeRow run saved parent 2], triangleChart positions⟩

/-- Select an exact row by the retained vertex index, without testing spatial point equality. -/
private def coordinate (run : Schedule.Whole checked points request) (parent : Fin faces)
    (rows : List (Option (ParentRow run parent))) (vertex : Fin run.triangulation.1) :
    Option (Coordinates (faceCorners owner points parent) (run.point vertex)) :=
  rows.findSome? fun entry => do
    let row ← entry
    if same : row.1 = vertex then some (same ▸ row.2) else none

/-- Check the actual parent chart once. Prefer retained rows over inverse reconstruction. -/
private def checkRows (run : Schedule.Whole checked points request) (child : Fin run.triangulation.2.1)
    (parentRows : List (Option (ParentRow run (run.faceParent child))))
    (chart : let corners := faceCorners owner points (run.faceParent child)
      Chart.Preparation (triangleEdge corners 1) (triangleEdge corners 2)) :
    ChildCoordinates (faceCorners owner points (run.faceParent child))
      (faceCorners run.triangulation.2.2 run.point child) :=
  let parent := faceCorners owner points (run.faceParent child)
  let corners := faceCorners run.triangulation.2.2 run.point child
  match chart with
  | .degenerate zero => checkChildCoordinates parent corners (.degenerate zero)
  | .regular positive =>
    let triangle := run.triangulation.2.2.faces child
    let rows := DependentVector.ofFn fun slot : Fin 3 =>
      coordinate run (run.faceParent child) parentRows (SewnPrimitiveFaces.corner triangle slot)
    match Check.check (fun slot => (rows.get slot).isSome = true) with
    | .valid present => .located (fun slot => (rows.get slot).get (present slot))
    | .invalid _ _ => checkChildCoordinates parent corners (.regular positive)

/-- Rows recovered from the original split must also pass the nonsingular inverse-coordinate check. -/
private theorem checkChildCoordinates_ready_of_rows {parent corners : Fin 3 → Vector3 Rational}
    (chart : Chart (triangleEdge parent 1) (triangleEdge parent 2))
    (rows : (slot : Fin 3) → Coordinates parent (corners slot)) :
    (checkChildCoordinates parent corners (.regular chart)).Ready := by
  cases checked : checkChildCoordinates parent corners (.regular chart) with
  | degenerate failure =>
    have vanishes : chart.form.determinant = 0 :=
      (congrArg (fun form => form.determinant) chart.form_eq).trans (Chart.determinant_zero_of_degenerate _ _ failure)
    exact (chart.positive.2.ne vanishes.symm).elim
  | outside slot failure => exact (failure (rows slot)).elim
  | located _ => exact True.intro

/-- Exact indexed coordinates preserve acceptance of the underlying inverse chart check. -/
private theorem checkRows_ready (run : Schedule.Whole checked points request) (child : Fin run.triangulation.2.1)
    (rows : List (Option (ParentRow run (run.faceParent child))))
    (chart : let corners := faceCorners owner points (run.faceParent child)
      Chart.Preparation (triangleEdge corners 1) (triangleEdge corners 2)) :
    (checkRows run child rows chart).Ready ↔
      (checkChildCoordinates (faceCorners owner points (run.faceParent child))
        (faceCorners run.triangulation.2.2 run.point child) chart).Ready := by
  cases chart with
  | degenerate _ => exact Iff.rfl
  | regular positive =>
    unfold checkRows
    dsimp only
    split
    · rename_i present _
      let tested := DependentVector.ofFn fun slot : Fin 3 =>
        coordinate run (run.faceParent child) rows (⟨child, slot⟩ : Corner run.triangulation.2.2).vertex
      let exactRows := fun slot => (tested.get slot).get (present slot)
      exact ⟨fun _ => checkChildCoordinates_ready_of_rows positive exactRows, fun _ => True.intro⟩
    · exact Iff.rfl

/-- Use exact original split clocks and vertex identities to recover actual child coordinates.

The corner selectors and oriented edge interpolants are cached per
original parent. An unmatched corner uses the original inverse chart
check, and a collinear original chart retains its degenerate result.
-/
public def checkClockedChildren (run : Schedule.Whole checked points request)
    (clockAt : ∀ pair sample, request pair = some sample → ScheduledClock owner points pair sample) :
    CoordinateBank run :=
  let inserted := insertions run clockAt
  let parents := DependentVector.ofFn (parentRows run inserted)
  DependentVector.ofFn fun child =>
    let parent := parents.get (run.faceParent child)
    checkRows run child parent.1 parent.2

/-- Exact edge clocks accept precisely the children accepted by the inverse chart check. -/
private theorem checkClockedChildren_ready (run : Schedule.Whole checked points request)
    (clockAt : ∀ pair sample, request pair = some sample → ScheduledClock owner points pair sample)
    (child : Fin run.triangulation.2.1) :
    ((checkClockedChildren run clockAt).get child).Ready ↔ ((checkChildren run).get child).Ready := by
  unfold checkClockedChildren
  rw [DependentVector.ofFn_get, checkChildren_get]
  dsimp only
  rw [DependentVector.ofFn_get]
  exact checkRows_ready _ _ _ _

/-- Use the retained exact roots of one plane to recover the scheduled child coordinates. -/
public def checkScheduledChildren (run : Schedule.Whole checked points request) (bank : EdgeBank owner points plane)
    (original : ∀ pair sample, request pair = some sample → bank.sample pair = some sample) : CoordinateBank run :=
  checkClockedChildren run fun pair sample asked =>
    let clock := bank.sampleClock pair sample (original pair sample asked)
    ⟨clock.val, clock.property.1, clock.property.2.1⟩

/-- Scheduled row recovery accepts exactly those actual children accepted by the original inverse check. -/
public theorem checkScheduledChildren_ready (run : Schedule.Whole checked points request)
    (bank : EdgeBank owner points plane)
    (original : ∀ pair sample, request pair = some sample → bank.sample pair = some sample)
    (child : Fin run.triangulation.2.1) :
    ((checkScheduledChildren run bank original).get child).Ready ↔ ((checkChildren run).get child).Ready :=
  checkClockedChildren_ready run _ child

end Purelib.Geometry.Surfaces.Triangulation.AffineCut
