module

public import Purelib.Topology.Surface.Triangulation.Boundary.Components
public import Purelib.Topology.Surface.Triangulation.FaceRegion.Excision
public import Purelib.Topology.Surface.Triangulation.FaceRegion.Gluing
import Purelib.Data.Fin.Bijection.Orbit
import Purelib.Data.Vector.Basic

/-! # Recover a checked excision seam from the actual selected original faces -/

namespace Purelib.Topology.Surface.Triangulation.RegionProposal.Selection

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn)
open Purelib.Topology.Polygon.Stokes (Triangulation)

variable {vertices faces : Nat} {owner : Triangulation vertices faces} {gluing : Gluing owner}
  {member : Fin faces → Prop} (incidence : Incidence gluing)

set_option genInjectivity false in
/-- Checking the original selected region obtains its actual induced boundary or a retained failure.

A unique boundary cycle gives a candidate seam at original paired slot
indices. The existing excision check then certifies both original
selections and the complete directed seam.
-/
public inductive ExcisionPreparation (member : Fin faces → Prop) [DecidablePred member] where
  /-- The actual selected compact topology check has returned a rejected original link or incidence. -/
  | topology (region : Selection owner member) (patch : region.Induced incidence)
      (occurrences : patch.OccurrenceGluing) (orders : VectorData (LinkOrder patch.triangulation) region.vertexCount)
      (attempt : Manifold.Preparation occurrences.gluing orders) (rejected : ¬ attempt.Accepted)
  /-- The actual induced compact topology has zero or multiple retained directed boundary cycles. -/
  | boundaryCount (region : Selection owner member) (patch : region.Induced incidence)
      (occurrences : patch.OccurrenceGluing) {orders : VectorData (LinkOrder patch.triangulation) region.vertexCount}
      (surface : Manifold occurrences.gluing orders) (boundary : BoundaryComponents surface)
      (count : boundary.decomposition.components.length ≠ 1)
  /-- The exact cyclic original paired slots have been submitted to the existing excision checker. -/
  | seam (region : Selection owner member) (exterior : Selection owner (fun face => ¬ member face))
      (extra : Nat) (entries : Fin (extra + 1) → OrientedPair owner)
      (attempt : ExcisionCheck incidence region.accepted exterior.accepted entries)

set_option genInjectivity false in
/-- Two original selections with the certified seam recovered from their retained original incidence. -/
public structure SelectedExcision (member : Fin faces → Prop) where
  /-- The actual compact selected region. -/
  region : Selection owner member
  /-- The entire actual complement of the same original selection. -/
  exterior : Selection owner (fun face => ¬ member face)
  /-- The number of original directed seam positions beyond the first one. -/
  extra : Nat
  /-- Both original paired slots read through the same retained traversal. -/
  seam : Fin (extra + 1) → OrientedPair owner
  /-- Both exact compact regions and the entire directed seam passed excision. -/
  checked : Excision incidence region.accepted exterior.accepted seam

/-- Read the same successful original labeled excision from its finite attempt. -/
public def ExcisionPreparation.certified [DecidablePred member] :
    ExcisionPreparation incidence member → Option (SelectedExcision incidence member)
  | .seam region exterior extra entries (.verified checked) => some ⟨region, exterior, extra, entries, checked⟩
  | _ => none

/-- A compact exposed occurrence in a closed original owner reads an original oriented pair. -/
private def pairOfClosed (closed : owner.boundary.length = 0) : Slot owner → OrientedPair owner
  | .interior pair side => (pair, side)
  | .boundary edge => (Nat.not_lt_zero edge.val (show edge.val < 0 from closed ▸ edge.isLt)).elim

/-- Recover the actual original seam of the selected compact region through its original-slot gluing.

The selected and complementary original labels remain unchanged. A
candidate uses the single actual boundary traversal of the induced
selection, including the exact occurrence readback at every cyclic
position. Checker failures keep the same original region and slots.
-/
public def prepareExcision (closed : owner.boundary.length = 0) (member : Fin faces → Prop)
    [DecidablePred member] : ExcisionPreparation incidence member := by
  let region := select owner member
  let patch := region.induce incidence
  let occurrences := patch.occurrenceGluing
  let prepared := occurrences.prepare
  match prepared.2 with
  | .incidence result rejected =>
    exact .topology region patch occurrences prepared.1 (.incidence result rejected) (fun accepted => accepted)
  | .link checked vertex result rejected =>
    exact .topology region patch occurrences prepared.1 (.link checked vertex result rejected)
      (fun accepted => accepted)
  | .surface surface =>
    let boundary := BoundaryComponents.ofManifold surface
    if one : boundary.decomposition.components.length = 1 then
      let cycle := boundary.component ⟨0, one.symm ▸ Nat.zero_lt_succ 0⟩
      let extra := cycle.orbit.length - 1
      have total : extra + 1 = cycle.orbit.length := Nat.succ_pred_eq_of_pos cycle.orbit.positive
      let entries := vectorOfFn (fun index : Fin (extra + 1) =>
        pairOfClosed closed (patch.boundarySlot (cycle.orbit.node (Fin.cast total index))))
      let seam := entries.get
      let exterior := select owner (fun face => ¬ member face)
      exact .seam region exterior extra seam (checkExcision incidence region.accepted exterior.accepted seam)
    else exact .boundaryCount region patch occurrences surface boundary one

end Purelib.Topology.Surface.Triangulation.RegionProposal.Selection
