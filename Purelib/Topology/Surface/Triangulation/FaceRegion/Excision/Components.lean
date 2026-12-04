module

public import Purelib.Topology.Surface.Triangulation.FaceRegion.Excision.Selection
import Purelib.Data.Fin.Check
import Purelib.Data.Vector.Basic

/-! # Exact excision along several actual original boundary components -/

namespace Purelib.Topology.Surface.Triangulation.RegionProposal.Selection.Induced

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Fin (Check)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Topology.Polygon.Stokes (OrientedEdge Triangulation)

variable {vertices faces : Nat} {owner : Triangulation vertices faces} {gluing : Gluing owner}
  {incidence : Incidence gluing} {member : Fin faces → Prop} [DecidablePred member]
  {region : Selection owner member} {patch : region.Induced incidence}
  {occurrences : patch.OccurrenceGluing} {orders : VectorData (LinkOrder patch.triangulation) region.vertexCount}
  {surface : Manifold occurrences.gluing orders}

set_option genInjectivity false in
/-- The full actual directed seam, indexed in original compact boundary order.

A separate boundary traversal retains the actual component cycles and their
orders. Each entry is the original paired occurrence, even when components
were discovered in a different order.
-/
public structure DirectedSeams (boundary : BoundaryComponents surface) where
  /-- The original whole owner is closed. -/
  closed : owner.boundary.length = 0
  /-- The count of actual original directed seam slots beyond the first. -/
  extra : Nat
  /-- The unchanged size of the actual compact perimeter. -/
  size_eq : extra + 1 = patch.triangulation.boundary.length
  /-- Every original paired slot is read from the induced perimeter once. -/
  entries : VectorData (OrientedPair owner) (extra + 1)
  /-- Each original paired slot agrees with its exact induced boundary occurrence. -/
  original : ∀ index, (Slot.interior (entries.get index).1 (entries.get index).2 : Slot owner) =
    patch.boundarySlot (Fin.cast size_eq index)

/-- Read the original paired slot and its exact identity where the whole owner is closed. -/
private def readClosedPair (closed : owner.boundary.length = 0) (slot : Slot owner) :
    {pair : OrientedPair owner // (Slot.interior pair.1 pair.2 : Slot owner) = slot} :=
  match slot with
  | .interior pair side => ⟨(pair, side), rfl⟩
  | .boundary edge => (Nat.not_lt_zero edge.val (show edge.val < 0 from closed ▸ edge.isLt)).elim

namespace DirectedSeams

variable {boundary : BoundaryComponents surface}

/-- Read every actual boundary slot of the induced compact surface as its original oriented pair. -/
public def build (boundary : BoundaryComponents surface) (closed : owner.boundary.length = 0)
    (positive : 0 < patch.triangulation.boundary.length) : DirectedSeams boundary := by
  let extra := patch.triangulation.boundary.length - 1
  have size_eq : extra + 1 = patch.triangulation.boundary.length := Nat.succ_pred_eq_of_pos positive
  let read := fun index : Fin (extra + 1) => readClosedPair closed (patch.boundarySlot (Fin.cast size_eq index))
  refine ⟨closed, extra, size_eq, vectorOfFn (fun index => (read index).val), ?_⟩
  intro index
  rw [vectorOfFn_apply]
  exact (read index).property

/-- Recover the actual original physical boundary index of one retained directed component occurrence. -/
public def entryAt (saved : DirectedSeams boundary) (index : Fin patch.triangulation.boundary.length) :
    OrientedPair owner :=
  saved.entries.get (Fin.cast saved.size_eq.symm index)

/-- Each directed row reads the original compact edge at its exact boundary position. -/
public theorem edge_eq (saved : DirectedSeams boundary) (index : Fin (saved.extra + 1)) :
    pairEdge owner (saved.entries.get index) =
      (patch.triangulation.boundary.get (Fin.cast saved.size_eq index)).map region.proposal.vertex := by
  unfold pairEdge
  rw [saved.original]
  exact (patch.boundarySlot_edge (Fin.cast saved.size_eq index)).symm

/-- Each actual directed entry starts on the selected side and has its opposite face outside. -/
public theorem crosses (saved : DirectedSeams boundary) (index : Fin (saved.extra + 1)) :
    Crossing incidence member (saved.entries.get index) := by
  have exposed := patch.boundarySlot_exposed (Fin.cast saved.size_eq index)
  rw [← saved.original index] at exposed
  exact exposed

/-- Every oriented original pair crossing the selected region occurs at an exact retained seam index. -/
public theorem complete (saved : DirectedSeams boundary) (pair : Fin owner.internalEdges.length) :
    CoversSeam incidence member saved.entries.get pair := by
  intro side crosses
  obtain ⟨index, selected⟩ := patch.boundarySlot_complete (.interior pair side) crosses
  let position := Fin.cast saved.size_eq.symm index
  have returns : Fin.cast saved.size_eq position = index := Fin.ext rfl
  have original := saved.original position
  rw [returns, selected] at original
  exact ⟨position, (Slot.interior.inj original).1, (Slot.interior.inj original).2⟩

/-- Each actual compact boundary vertex names one unique original outgoing seam position. -/
public theorem starts_injective (saved : DirectedSeams boundary) :
    Function.Injective (fun index => (pairEdge owner (saved.entries.get index)).start) := by
  intro first last same
  let earlier := Fin.cast saved.size_eq first
  let later := Fin.cast saved.size_eq last
  have starts := (congrArg OrientedEdge.start (saved.edge_eq first)).symm.trans
    (same.trans (congrArg OrientedEdge.start (saved.edge_eq last)))
  change region.proposal.vertex (patch.triangulation.boundary.get earlier).start =
    region.proposal.vertex (patch.triangulation.boundary.get later).start at starts
  have equal := region.accepted.verticesUnique starts
  have compact : surface.boundaryStart earlier = surface.boundaryStart later :=
    Subtype.ext ((surface.boundaryStart_vertex earlier).trans (equal.trans (surface.boundaryStart_vertex later).symm))
  have indexEq := (surface.outgoing_boundaryStart earlier).symm.trans
    ((congrArg surface.outgoingBoundary compact).trans (surface.outgoing_boundaryStart later))
  exact Fin.ext (congrArg (fun index : Fin patch.triangulation.boundary.length => index.val) indexEq)

/-- Taking a step in any of the actual directed components joins the same original endpoint. -/
public theorem next_endpoint (saved : DirectedSeams boundary) (index : Fin (saved.extra + 1)) :
    (pairEdge owner (saved.entryAt (boundary.traversal.forward (Fin.cast saved.size_eq index)))).start =
      (pairEdge owner (saved.entries.get index)).finish := by
  let next := boundary.traversal.forward (Fin.cast saved.size_eq index)
  let step := Fin.cast saved.size_eq.symm next
  have carried : Fin.cast saved.size_eq step = next := Fin.ext rfl
  change (pairEdge owner (saved.entries.get step)).start = _
  have successor := saved.edge_eq step
  rw [carried] at successor
  exact (congrArg OrientedEdge.start successor).trans
    ((congrArg region.proposal.vertex (boundary.traversal_endpoints (Fin.cast saved.size_eq index))).trans
      (congrArg OrientedEdge.finish (saved.edge_eq index)).symm)

/-- Read the next directed entry through the actual retained component traversal. -/
public def nextIndex (saved : DirectedSeams boundary) (index : Fin (saved.extra + 1)) : Fin (saved.extra + 1) :=
  Fin.cast saved.size_eq.symm (boundary.traversal.forward (Fin.cast saved.size_eq index))

/-- The next directed seam index starts at this actual original occurrence's finish. -/
public theorem nextIndex_endpoint (saved : DirectedSeams boundary) (index : Fin (saved.extra + 1)) :
    (pairEdge owner (saved.entries.get (saved.nextIndex index))).start =
      (pairEdge owner (saved.entries.get index)).finish :=
  saved.next_endpoint index

set_option genInjectivity false in
/-- Two exact complementary compact regions share all actual directed boundary components. -/
public structure Excision (saved : DirectedSeams boundary)
    (exterior : Selection owner (fun face => ¬ member face)) : Prop where
  /-- The shared vertex bank is exactly the starts of the retained original seam slots. -/
  vertices : ∀ index, VertexAt region.proposal exterior.proposal saved.entries.get index
  /-- The selected compact boundary reads precisely the actual oriented seam. -/
  regionBoundary : ExactBoundary region.proposal.vertex region.accepted.triangulation.boundary
    (fun index => pairEdge owner (saved.entries.get index))
  /-- The complementary compact boundary reads the same seam in reverse orientation. -/
  exteriorBoundary : ExactBoundary exterior.proposal.vertex exterior.accepted.triangulation.boundary
    (fun index => (pairEdge owner (saved.entries.get index)).reverse)

/-- Exact overlap and boundary accounting proves the whole Euler sum across any number of disjoint seams. -/
public theorem Excision.euler_eq {saved : DirectedSeams boundary}
    {exterior : Selection owner (fun face => ¬ member face)} (matched : Excision saved exterior) :
    owner.eulerCharacteristic = region.accepted.triangulation.eulerCharacteristic +
      exterior.accepted.triangulation.eulerCharacteristic :=
  euler_add region.accepted exterior.accepted saved.closed
    (fun index => (pairEdge owner (saved.entries.get index)).start) saved.starts_injective
    (fun index => (matched.vertices index).1) (fun index => (matched.vertices index).2)
    matched.regionBoundary.1 matched.exteriorBoundary.1

set_option genInjectivity false in
/-- A check of the actual directed seams retains the original compact complement and its first exact disagreement. -/
public inductive Inspection (saved : DirectedSeams boundary)
    (exterior : Selection owner (fun face => ¬ member face)) where
  /-- One original vertex fails the union or shared-interface census. -/
  | vertex (index : Fin vertices) (failure : ¬ VertexAt region.proposal exterior.proposal saved.entries.get index)
  /-- The selected compact boundary fails an exact original oriented occurrence. -/
  | regionBoundary (failure : ¬ ExactBoundary region.proposal.vertex region.accepted.triangulation.boundary
      (fun index => pairEdge owner (saved.entries.get index)))
  /-- The complementary compact boundary fails the same reversed original occurrences. -/
  | exteriorBoundary (failure : ¬ ExactBoundary exterior.proposal.vertex exterior.accepted.triangulation.boundary
      (fun index => (pairEdge owner (saved.entries.get index)).reverse))
  /-- The original indexed vertex and occurrence checks certify both compact patches. -/
  | ready (matched : Excision saved exterior)

/-- Check the vertex census and both original directed boundary inventories of the actual seam components. -/
public def inspect (saved : DirectedSeams boundary) (exterior : Selection owner (fun face => ¬ member face)) :
    Inspection saved exterior :=
  match Check.check (VertexAt region.proposal exterior.proposal saved.entries.get) with
  | .invalid index failure => .vertex index failure
  | .valid vertices =>
    if inner : ExactBoundary region.proposal.vertex region.accepted.triangulation.boundary
        (fun index => pairEdge owner (saved.entries.get index)) then
      if outer : ExactBoundary exterior.proposal.vertex exterior.accepted.triangulation.boundary
          (fun index => (pairEdge owner (saved.entries.get index)).reverse) then
        .ready ⟨vertices, inner, outer⟩
      else .exteriorBoundary outer
    else .regionBoundary inner

end DirectedSeams
end Purelib.Topology.Surface.Triangulation.RegionProposal.Selection.Induced

namespace Purelib.Topology.Surface.Triangulation.RegionProposal.Selection

open Purelib.Data renaming Vector → VectorData
open Purelib.Topology.Polygon.Stokes (Triangulation)

variable {vertices faces : Nat} {owner : Triangulation vertices faces} {gluing : Gluing owner}
  (incidence : Incidence gluing) (member : Fin faces → Prop) [DecidablePred member]

set_option genInjectivity false in
/-- The same actual induced local region, all its boundary components, and its exact complement. -/
public structure ComponentExcision where
  /-- The retained selection of original faces. -/
  region : Selection owner member
  /-- The actual compact region reading the original oriented incidences. -/
  patch : region.Induced incidence
  /-- The original occurrence matching of this selected patch. -/
  occurrences : patch.OccurrenceGluing
  /-- The retained compact original link orders. -/
  orders : VectorData (LinkOrder patch.triangulation) region.vertexCount
  /-- The corresponding checked compact surface. -/
  surface : Manifold occurrences.gluing orders
  /-- The exhaustive original component cycles of the same compact surface. -/
  boundary : BoundaryComponents surface
  /-- The actual original oriented seam bank with its complete position readbacks. -/
  seams : patch.DirectedSeams boundary
  /-- The exact complementary original face selection. -/
  exterior : Selection owner (fun face => ¬ member face)

set_option genInjectivity false in
/-- The exact multiple-seam fallback retains the same finite single-seam attempt and its original region. -/
public inductive ComponentExcisionPreparation where
  /-- One actual original boundary cycle was submitted, or the original local topology was not certified. -/
  | original (attempt : ExcisionPreparation incidence member)
  /-- The inspected original region has no compact boundary cells. -/
  | emptyBoundary (region : Selection owner member) (patch : region.Induced incidence)
      (failure : ¬ 0 < patch.triangulation.boundary.length)
  /-- Multiple actual components supply one exact directed original interface. -/
  | inspected (saved : ComponentExcision incidence member) (result : saved.seams.Inspection saved.exterior)

/-- Read the same actual completed component excision from its retained finite attempt. -/
public def ComponentExcisionPreparation.certified : ComponentExcisionPreparation incidence member →
    Option {saved : ComponentExcision incidence member // saved.seams.Excision saved.exterior}
  | .inspected saved (.ready matched) => some ⟨saved, matched⟩
  | _ => none

/-- Check all actual directed components when a single-seam attempt discovered more than one boundary cycle. -/
public def prepareComponentExcision (closed : owner.boundary.length = 0) :
    ComponentExcisionPreparation incidence member := by
  let attempted := prepareExcision incidence closed member
  match attempted with
  | .boundaryCount region patch occurrences surface boundary _ =>
    if positive : 0 < patch.triangulation.boundary.length then
      let seams := Induced.DirectedSeams.build boundary closed positive
      let exterior := select owner (fun face => ¬ member face)
      let saved : ComponentExcision incidence member := ⟨region, patch, occurrences, _, surface, boundary, seams,
        exterior⟩
      exact .inspected saved (seams.inspect exterior)
    else exact .emptyBoundary region patch positive
  | _ => exact .original attempted

end Purelib.Topology.Surface.Triangulation.RegionProposal.Selection
