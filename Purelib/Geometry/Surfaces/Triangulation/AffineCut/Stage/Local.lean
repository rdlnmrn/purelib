module

public import Purelib.Geometry.Surfaces.Triangulation.AffineCut.Stage
import Purelib.Data.Fin.Check
import Purelib.Geometry.Surfaces.Triangulation.AffineCut.Sweep.Coordinates

/-! # Plane conformance on selected faces of an actual spatial mesh -/

namespace Purelib.Geometry.Surfaces.Triangulation.AffineCut.Stage

open Purelib.Data.Fin (Check)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Space.Metric (Plane3)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation
open Purelib.Topology.Surface.Triangulation.EdgeSplit.Interior (Schedule)

variable {vertices faces : Nat} {original : Stokes.Triangulation vertices faces}
  {originalPoints : Fin vertices → Vector3 Rational}

/-- Restrict a plane request to the stored paired edges of selected incident faces.

Each pair keeps both of its actual source occurrences. A request caused
by either selected occurrence also subdivides its unselected mate.
-/
public def localRequest (stage : Stage original originalPoints) {plane : Plane3 Rational}
    (selected : DependentVector (fun _ : Fin stage.faceCount => Bool))
    (bank : EdgeBank stage.owner stage.point plane) (pair : Fin stage.owner.internalEdges.length) :
    Option (Vector3 Rational) :=
  if selected.get (stage.incidence.corner (.interior pair false)).face ||
      selected.get (stage.incidence.corner (.interior pair true)).face then bank.sample pair else none

set_option genInjectivity false in
/-- The exact masked plane schedule and the original tests on its actual endpoint. -/
public structure LocalStep (stage : Stage original originalPoints) (plane : Plane3 Rational)
    (focus : Fin stage.faceCount → Bool) where
  /-- The selected face flags are materialized once in their original order. -/
  selected : DependentVector (fun _ : Fin stage.faceCount => Bool)
  /-- Each retained selection reads the displayed original face predicate. -/
  selected_eq : selected = DependentVector.ofFn focus
  /-- The same exact original geometric edge roots as the whole-plane cut. -/
  bank : EdgeBank stage.owner stage.point plane
  /-- The original paired schedule uses requests only on selected incident faces. -/
  run : Schedule.Whole stage.incidence stage.point (stage.localRequest selected bank)
  /-- Every actual child retains its original immediate-parent coordinate check. -/
  coordinates : CoordinateBank run
  /-- A weak plane side is required on each child of an actually selected face. -/
  sides : Check (fun child => selected.get (run.faceParent child) = true →
    OnSide plane (faceCorners run.triangulation.2.2 run.point child))

/-- A masked request retains the exact forward edge point of its original crossing bank. -/
private theorem localRequest_sample (stage : Stage original originalPoints) {plane : Plane3 Rational}
    (selected : DependentVector (fun _ : Fin stage.faceCount => Bool))
    (bank : EdgeBank stage.owner stage.point plane) (pair : Fin stage.owner.internalEdges.length)
    (point : Vector3 Rational)
    (asked : stage.localRequest selected bank pair = some point) : bank.sample pair = some point := by
  unfold localRequest at asked
  split at asked
  · exact asked
  · cases asked

/-- Schedule just a selected part of the mesh against one exact plane. -/
public def cutLocal (stage : Stage original originalPoints) (plane : Plane3 Rational)
    (focus : Fin stage.faceCount → Bool) : LocalStep stage plane focus :=
  let selected := DependentVector.ofFn focus
  let bank := EdgeBank.build stage.owner stage.point plane
  let run := Schedule.runWhole stage.incidence stage.point (stage.localRequest selected bank)
  ⟨selected, rfl, bank, run, checkScheduledChildren run bank (localRequest_sample stage selected bank),
    Check.check (fun child => selected.get (run.faceParent child) = true →
      OnSide plane (faceCorners run.triangulation.2.2 run.point child))⟩

namespace LocalStep

variable {stage : Stage original originalPoints} {plane : Plane3 Rational}
  {focus : Fin stage.faceCount → Bool}

/-- The actual cache reads the same original face selection supplied by the caller. -/
public theorem selected_read (step : LocalStep stage plane focus) (face : Fin stage.faceCount) :
    step.selected.get face = focus face := by
  rw [step.selected_eq, DependentVector.ofFn_get]

/-- A selected incident face requests the original whole-plane pair crossing, with its actual mate. -/
public theorem request_of_incident (step : LocalStep stage plane focus)
    (pair : Fin stage.owner.internalEdges.length) (side : Bool)
    (selected : focus (stage.incidence.corner (.interior pair side)).face = true) :
    stage.localRequest step.selected step.bank pair = step.bank.sample pair := by
  unfold localRequest
  rw [step.selected_read, step.selected_read]
  cases side
  · rw [selected, Bool.true_or, ite_eq_left rfl]
  · rw [selected, Bool.or_true, ite_eq_left rfl]

/-- An original pair outside both selected faces never requests an insertion. -/
public theorem request_none_of_outside (step : LocalStep stage plane focus)
    (pair : Fin stage.owner.internalEdges.length)
    (first : focus (stage.incidence.corner (.interior pair false)).face = false)
    (last : focus (stage.incidence.corner (.interior pair true)).face = false) :
    stage.localRequest step.selected step.bank pair = none := by
  unfold localRequest
  rw [step.selected_read, step.selected_read, first, last, Bool.false_or]
  rfl

set_option genInjectivity false in
/-- Accepted local conformance retains every original coordinate and only the required plane comparisons. -/
public structure Accepted (step : LocalStep stage plane focus) : Prop where
  /-- The retained coordinate check succeeded at every actual child. -/
  coordinates : ∀ child, (step.coordinates.get child).Ready
  /-- All actual child triangles of selected immediate parents conform. -/
  sides : ∀ child, step.selected.get (step.run.faceParent child) = true →
    OnSide plane (faceCorners step.run.triangulation.2.2 step.run.point child)

set_option genInjectivity false in
/-- The finite local inspection reports a specific failed original test or an exact accepted cut. -/
public inductive Outcome (step : LocalStep stage plane focus) where
  /-- This actual focused child still straddles the plane. -/
  | straddles (child : Fin step.run.triangulation.2.1)
      (failure : ¬ (step.selected.get (step.run.faceParent child) = true →
        OnSide plane (faceCorners step.run.triangulation.2.2 step.run.point child)))
  /-- The original coordinate check failed for this actual child occurrence. -/
  | coordinates (child : Fin step.run.triangulation.2.1) (failure : ¬ (step.coordinates.get child).Ready)
  /-- The original coordinate and focused weak-side checks succeeded. -/
  | accepted (certificate : step.Accepted)

/-- Read both exact local results without rebuilding the scheduled geometry. -/
public def outcome (step : LocalStep stage plane focus) : step.Outcome :=
  match step.sides with
  | .invalid child failed => .straddles child failed
  | .valid sides =>
    match Check.check (fun child => (step.coordinates.get child).Ready) with
    | .invalid child failed => .coordinates child failed
    | .valid coordinates => .accepted ⟨coordinates, sides⟩

/-- Read the same acquired immediate-parent coordinate from the actual successful bank. -/
private def acceptedRows (step : LocalStep stage plane focus) (ready : step.Accepted)
    (child : Fin step.run.triangulation.2.1) (slot : Fin 3) :
    Coordinates (faceCorners stage.owner stage.point (step.run.faceParent child))
      (faceCorners step.run.triangulation.2.2 step.run.point child slot) :=
  (step.coordinates.get child).row (ready.coordinates child) slot

/-- Advance with the same checked child coordinates and all previous global plane certificates. -/
public def accept (step : LocalStep stage plane focus) (ready : step.Accepted) : Stage original originalPoints :=
  stage.advanceCoordinates step.run (step.acceptedRows ready)

/-- Read the immediate original parent of an actual accepted local child. -/
public def acceptParent (step : LocalStep stage plane focus) (ready : step.Accepted)
    (child : Fin (step.accept ready).faceCount) : Fin stage.faceCount :=
  step.run.faceParent child

/-- Read one checked immediate-parent coordinate triple of an accepted local child. -/
public def acceptCoordinate (step : LocalStep stage plane focus) (ready : step.Accepted)
    (child : Fin (step.accept ready).faceCount) (slot : Fin 3) :
    Coordinates (faceCorners stage.owner stage.point (step.acceptParent ready child))
      (faceCorners (step.accept ready).owner (step.accept ready).point child slot) :=
  (stage.advance_corner step.run (step.acceptedRows ready) child slot).symm ▸
    step.acceptedRows ready child slot

/-- Local child ancestry is read through its exact immediate parent. -/
public theorem accept_parent (step : LocalStep stage plane focus) (ready : step.Accepted)
    (child : Fin (step.accept ready).faceCount) :
    (step.accept ready).parent child = stage.parent (step.acceptParent ready child) :=
  stage.advance_parent step.run (step.acceptedRows ready) child

/-- A locally certified cut preserves all previously processed global planes. -/
public theorem accept_planes (step : LocalStep stage plane focus) (ready : step.Accepted) :
    (step.accept ready).planes = stage.planes := (rfl)

/-- Every selected descendant is on one closed side of the actual submitted plane. -/
public theorem accept_conforms (step : LocalStep stage plane focus) (ready : step.Accepted)
    (child : Fin (step.accept ready).faceCount) (selected : focus (step.acceptParent ready child) = true) :
    OnSide plane (faceCorners (step.accept ready).owner (step.accept ready).point child) :=
  stage.advance_onside step.run (step.acceptedRows ready) child
    (ready.sides child ((step.selected_read _).trans selected))

/-- Weak conformance to an earlier plane over an original-parent region survives a local cut.

The child's checked convex coordinates are used in its actual immediate parent. This preserves
previous local checks whose scope follows original face ancestry, including on unselected neighbors.
-/
public theorem accept_priorConforms (step : LocalStep stage plane focus) (ready : step.Accepted)
    (previous : Plane3 Rational) (region : Fin faces → Prop)
    (prior : ∀ child, region (stage.parent child) → OnSide previous (faceCorners stage.owner stage.point child))
    (child : Fin (step.accept ready).faceCount) (member : region ((step.accept ready).parent child)) :
    OnSide previous (faceCorners (step.accept ready).owner (step.accept ready).point child) := by
  rw [step.accept_parent ready child] at member
  exact (prior (step.acceptParent ready child) member).refines (step.acceptCoordinate ready child)

end LocalStep
end Purelib.Geometry.Surfaces.Triangulation.AffineCut.Stage
