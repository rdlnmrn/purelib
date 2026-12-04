module

public import Purelib.Topology.Surface.Triangulation.EdgeSplit.Interior.Gluing
public import Purelib.Topology.Surface.Triangulation.Subdivision
import Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces

/-! # Split a triangle along an arc between two original paired edges -/

namespace Purelib.Topology.Surface.Triangulation.EdgeSplit.Interior

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing

set_option genInjectivity false in
/-- The two original edge occurrences at the ends of an arc through one original triangle.

Each edge may have a neighboring triangle on its other side. The
oriented sides in this record both belong to the arc's selected triangle.
-/
public structure Arc {vertices faceCount : Nat} {owner : Stokes.Triangulation vertices faceCount}
    {gluing : Gluing owner} (checked : Incidence gluing) where
  /-- The original cell containing the first end of the arc. -/
  entry : Fin owner.internalEdges.length
  /-- The orientation of that same cell in the selected triangle. -/
  entrySide : Bool
  /-- The original cell containing the last end of the arc. -/
  exit : Fin owner.internalEdges.length
  /-- The orientation of that same cell in the selected triangle. -/
  exitSide : Bool
  /-- The arc uses two distinct original paired cells. -/
  different : exit ≠ entry
  /-- Its oriented ends lie in the same original face. -/
  sameFace : (checked.corner (.interior exit exitSide)).face = (checked.corner (.interior entry entrySide)).face

namespace Arc

/-- Read the actual paired slot of a corner of a checked closed triangulation. -/
public def pairedCorner {vertices faceCount : Nat} {owner : Stokes.Triangulation vertices faceCount}
    {gluing : Gluing owner} (checked : Incidence gluing) (closed : owner.boundary.length = 0)
    (corner : Corner owner) :
    {picked : Fin owner.internalEdges.length × Bool //
      checked.corner (.interior picked.1 picked.2) = corner} :=
  match read : checked.slot corner with
  | .boundary index => (Nat.not_lt_zero index.val (closed ▸ index.isLt)).elim
  | .interior index side =>
    ⟨(index, side), (congrArg checked.corner read).symm.trans (checked.corner_slot corner)⟩

/-- Distinct directed corners of one closed face select distinct actual paired cells. -/
public def ofCorners {vertices faceCount : Nat} {owner : Stokes.Triangulation vertices faceCount}
    {gluing : Gluing owner} (checked : Incidence gluing) (closed : owner.boundary.length = 0)
    (first last : Corner owner) (sameFace : last.face = first.face)
    (different : last.position ≠ first.position) :
    {arc : Arc checked // checked.corner (.interior arc.entry arc.entrySide) = first ∧
      checked.corner (.interior arc.exit arc.exitSide) = last} := by
  let left := pairedCorner checked closed first
  let right := pairedCorner checked closed last
  have differentCell : right.val.1 ≠ left.val.1 := by
    intro same
    let index := left.val.1
    let firstSide := left.val.2
    let lastSide := right.val.2
    have leftAt : checked.corner (.interior index firstSide) = first := left.property
    have rightAt : checked.corner (.interior index lastSide) = last :=
      (congrArg (fun slot => checked.corner (.interior slot lastSide)) same).symm.trans right.property
    by_cases agreement : lastSide = firstSide
    · have one := congrArg (fun side => checked.corner (.interior index side)) agreement
      exact different (congrArg Corner.position (rightAt.symm.trans (one.trans leftAt)))
    · have opposite : lastSide = !firstSide := by
        cases first : left.val.2 <;> cases last : right.val.2
        · exact (agreement (last.trans first.symm)).elim
        · exact last.trans (congrArg (fun side : Bool => !side) first).symm
        · exact last.trans (congrArg (fun side : Bool => !side) first).symm
        · exact (agreement (last.trans first.symm)).elim
      have lastEdge : last.edge = (Slot.interior index lastSide : Slot owner).edge :=
        (congrArg Corner.edge rightAt).symm.trans (checked.corner_edge (.interior index lastSide))
      have firstEdge : (Slot.interior index firstSide : Slot owner).edge = first.edge :=
        (checked.corner_edge (.interior index firstSide)).symm.trans (congrArg Corner.edge leftAt)
      have reversal : last.edge = first.edge.reverse :=
        lastEdge.trans ((congrArg (fun side => (Slot.interior index side : Slot owner).edge) opposite).trans
          ((Slot.opposite_edge index firstSide).trans (congrArg Stokes.OrientedEdge.reverse firstEdge)))
      exact Corner.edge_reverse_face_ne checked.distinctFaces first last reversal sameFace
  refine ⟨⟨left.val.1, left.val.2, right.val.1, right.val.2, differentCell, ?_⟩, left.property, right.property⟩
  exact (congrArg Corner.face right.property).trans (sameFace.trans (congrArg Corner.face left.property).symm)

section Successor

variable {vertices faceCount : Nat} {owner : Stokes.Triangulation vertices (faceCount + 1)}
  {gluing : Gluing owner} {checked : Incidence gluing}

/-- The unsplit last cell retains this exact index after splitting the first cell. -/
@[expose] public def retainedExit (arc : Arc checked) : Fin (ofEdge checked arc.entry).internalEdges.length :=
  oldInternalIndex checked arc.entry arc.exit arc.different

/-- The two successive splits give the triangulation containing the new arc edge. -/
private def triangulation (arc : Arc checked) : Stokes.Triangulation (vertices + 2) (faceCount + 5) :=
  ofEdge (incidence checked arc.entry) arc.retainedExit

/-- The arc is the actual radial cell in the child of the selected original triangle. -/
private def index (arc : Arc checked) : Fin arc.triangulation.internalEdges.length :=
  radialIndex (incidence checked arc.entry) arc.retainedExit arc.exitSide

/-- The original last occurrence becomes a child edge opposite the first new vertex. -/
public theorem transported_opposite (arc : Arc checked) :
    ((incidence checked arc.entry).corner (.interior arc.retainedExit arc.exitSide)).previous.vertex =
      Insertion.newVertex vertices := by
  let first := checked.corner (.interior arc.entry arc.entrySide)
  let last := checked.corner (.interior arc.exit arc.exitSide)
  have different : last ≠ first := by
    intro same
    have slots := congrArg checked.slot same
    change checked.slot (checked.corner (.interior arc.exit arc.exitSide)) =
      checked.slot (checked.corner (.interior arc.entry arc.entrySide)) at slots
    rw [Incidence.slot_corner, Incidence.slot_corner] at slots
    exact arc.different (Slot.interior.inj slots).1
  change ((incidence checked arc.entry).corner
    (.interior (oldInternalIndex checked arc.entry arc.exit arc.different) arc.exitSide)).previous.vertex = _
  rw [incidence_oldInternal]
  rcases Corner.cyclic_positions first.position last.position with same | next | previous
  · exact (different (Corner.ext arc.sameFace same)).elim
  · have corner : last = first.next := Corner.ext arc.sameFace next
    change (edgeCorner checked arc.entry last).previous.vertex = _
    rw [corner, edgeCorner_next]
    change SewnPrimitiveFaces.corner (faces checked arc.entry
      (childFace checked arc.entry (childPosition arc.entrySide 1))) 0 = _
    rw [faces_child]
    cases side : arc.entrySide <;> rfl
  · have corner : last = first.previous := Corner.ext arc.sameFace previous
    change (edgeCorner checked arc.entry last).previous.vertex = _
    rw [corner, edgeCorner_previous]
    change SewnPrimitiveFaces.corner (faces checked arc.entry
      (childFace checked arc.entry (childPosition arc.entrySide 0))) 1 = _
    rw [faces_child]
    cases side : arc.entrySide <;> rfl

/-- The new arc edge joins its two actual inserted endpoints in the triangulation. -/
private theorem edge (arc : Arc checked) :
    arc.triangulation.internalEdges.get arc.index =
      ⟨Insertion.newVertex (vertices + 1), Insertion.oldVertex (Insertion.newVertex vertices)⟩ := by
  exact (radial_readback (incidence checked arc.entry) arc.retainedExit arc.exitSide).trans (by
    unfold EdgeSplit.radialEdge
    rw [arc.transported_opposite])

/-- Execute the replacement on the two original paired occurrences and retain the resulting endpoint. -/
private def subdivision (arc : Arc checked) : Subdivision owner arc.triangulation :=
  .splitInterior (.splitInterior .retain checked arc.entry) (incidence checked arc.entry) arc.retainedExit

end Successor

section TwoEdges

variable {vertices faceCount : Nat} {owner : Stokes.Triangulation vertices faceCount}
  {gluing : Gluing owner} {checked : Incidence gluing}

set_option genInjectivity false in
/-- The resulting subdivision and its retained actual joining edge. -/
public structure Split (arc : Arc checked) where
  /-- The exact whole triangulation after subdividing the two incident original edges. -/
  target : Stokes.Triangulation (vertices + 2) (faceCount + 4)
  /-- The original position of the inserted arc in the target incidence. -/
  seam : Fin target.internalEdges.length
  /-- The actual inserted arc joins its two appended vertices in exit-to-entry orientation. -/
  endpoints : target.internalEdges.get seam =
    ⟨Insertion.newVertex (vertices + 1), Insertion.oldVertex (Insertion.newVertex vertices)⟩
  /-- The exact generated finite subdivision starts at the displayed original mesh. -/
  path : Subdivision owner target

/-- Produce both interior edge splits of the original triangle and the actual arc between them. -/
public def split (arc : Arc checked) : arc.Split := by
  cases faceCount with
  | zero => exact Fin.elim0 (checked.corner (.interior arc.entry arc.entrySide)).face
  | succ count => exact ⟨arc.triangulation, arc.index, arc.edge, arc.subdivision⟩

/-- The generated replacement preserves the independent Euler count of the whole original triangulation. -/
public theorem Split.euler_eq {arc : Arc checked} (saved : arc.Split) :
    saved.target.eulerCharacteristic = owner.eulerCharacteristic := saved.path.euler_eq

end TwoEdges

variable {vertices faceCount : Nat} {owner : Stokes.Triangulation vertices faceCount}
  {gluing : Gluing owner}

set_option genInjectivity false in
/-- The actual subdivision drawing an arc from an original corner to a point on its opposite edge.

A single interior edge split creates the joining radial edge and replaces both
original incident faces of that edge. The certificate retains their original
paired cell and the original side of the specified corner.
-/
public structure OppositeSplit (corner : Corner owner) (incidence : Incidence gluing) where
  /-- The selected original opposite paired cell. -/
  selected : Fin owner.internalEdges.length
  /-- The side of that pair within the specified original face. -/
  side : Bool
  /-- The selected original directed side is exactly the outgoing edge of the next corner. -/
  along : incidence.corner (.interior selected side) = corner.next
  /-- The actual whole triangulation after splitting the selected original opposite edge. -/
  target : Stokes.Triangulation (vertices + 1) (faceCount + 2)
  /-- The retained radial cell in the selected original face. -/
  seam : Fin target.internalEdges.length
  /-- The new directed edge runs from the appended vertex to the same original corner. -/
  endpoints : target.internalEdges.get seam =
    ⟨Insertion.newVertex vertices, Insertion.oldVertex corner.vertex⟩
  /-- The result is connected to the actual original triangulation by the constructed subdivision. -/
  path : Subdivision owner target

/-- Split the actual paired side opposite the specified original corner and retain the new radial cell. -/
public def splitOpposite (incidence : Incidence gluing) (closed : owner.boundary.length = 0)
    (corner : Corner owner) : OppositeSplit corner incidence := by
  let picked := pairedCorner incidence closed corner.next
  cases faceCount with
  | zero => exact Fin.elim0 corner.face
  | succ count =>
    let selected := picked.val.1
    let side := picked.val.2
    refine ⟨selected, side, picked.property, ofEdge incidence selected, radialIndex incidence selected side, ?_,
      .splitInterior .retain incidence selected⟩
    apply (radial_readback incidence selected side).trans
    rw [picked.property, EdgeSplit.radialEdge, Corner.previous_next]

/-- Splitting the opposite edge preserves the whole original Euler count. -/
public theorem OppositeSplit.euler_eq {corner : Corner owner} {incidence : Incidence gluing}
    (saved : OppositeSplit corner incidence) : saved.target.eulerCharacteristic = owner.eulerCharacteristic :=
  saved.path.euler_eq

/-- Only the two indicated original sides of this face request inserted vertices. -/
public abbrev OtherEdgesUnrequested {checked : Incidence gluing} (arc : Arc checked)
    {Point : Type u} (request : Fin owner.internalEdges.length → Option Point) : Prop :=
  ∀ index, index ≠ arc.entry → index ≠ arc.exit → ∀ side,
    (checked.corner (.interior index side)).face = (checked.corner (.interior arc.entry arc.entrySide)).face →
      request index = none

end Arc
end Purelib.Topology.Surface.Triangulation.EdgeSplit.Interior
