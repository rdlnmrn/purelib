module

public import Purelib.Topology.Surface.Triangulation.EdgeSplit.Interior.Gluing
public import Purelib.Topology.Surface.Triangulation.Subdivision

/-! # Refine one directed original paired boundary occurrence into three -/

namespace Purelib.Topology.Surface.Triangulation.EdgeSplit.Interior

open Purelib.Topology.Polygon
open Insertion (newVertex oldVertex)

variable {vertices faceCount : Nat} {owner : Stokes.Triangulation vertices faceCount}

/-- The four directed occurrences in a two-point subdivision keep these vertex indices. -/
@[expose] public def threeVertices (selected : Fin owner.internalEdges.length) (reversed : Bool) :
    Fin 4 → Fin (vertices + 2) :=
  let edge := (Slot.interior selected reversed : Slot owner).edge
  Fin.cases (oldVertex (oldVertex edge.start))
    (Fin.cases (oldVertex (newVertex vertices))
      (Fin.cases (newVertex (vertices + 1)) (fun _ => oldVertex (oldVertex edge.finish))))

set_option genInjectivity false in
/-- An actual two-point refinement of one original directed paired occurrence. -/
public structure Three (selected : Fin owner.internalEdges.length) (reversed : Bool) where
  /-- The same whole original triangulation after the two edge splits. -/
  target : Stokes.Triangulation (vertices + 2) (faceCount + 4)
  /-- The actual three retained paired-cell positions in directed order. -/
  edges : Fin 3 → Fin target.internalEdges.length
  /-- The three cells really follow the same original two endpoints and two inserted vertices. -/
  directed : ∀ i, (Slot.interior (edges i) reversed : Slot target).edge =
    ⟨threeVertices selected reversed i.castSucc, threeVertices selected reversed i.succ⟩
  /-- The actual finite construction of this same target from the original triangulation. -/
  path : Subdivision owner target

section Successor

variable {faces : Nat} {owner : Stokes.Triangulation vertices (faces + 1)} {gluing : Gluing owner}

/-- The directed boundary half of an original edge always uses the retained original orientation. -/
private def directedHalf (checked : Incidence gluing) (selected : Fin owner.internalEdges.length)
    (reversed later : Bool) : Fin (ofEdge checked selected).internalEdges.length :=
  halfIndex checked selected (if reversed = later then 0 else 1)

/-- The two directed halves use different original paired positions. -/
private theorem directedHalf_distinct (checked : Incidence gluing) (selected : Fin owner.internalEdges.length)
    (reversed : Bool) : directedHalf checked selected reversed false ≠ directedHalf checked selected reversed true := by
  intro same
  have value := congrArg Fin.val same
  cases reversed
  · exact (by decide : (0 : Nat) ≠ 1) value
  · exact (by decide : (1 : Nat) ≠ 0) value

/-- Read the endpoints of the actual directed half after the first split. -/
private theorem directedHalf_edge (checked : Incidence gluing) (selected : Fin owner.internalEdges.length)
    (reversed later : Bool) :
    let original := (Slot.interior selected reversed : Slot owner).edge
    (Slot.interior (directedHalf checked selected reversed later) reversed : Slot (ofEdge checked selected)).edge =
      if later then ⟨newVertex vertices, oldVertex original.finish⟩
      else ⟨oldVertex original.start, newVertex vertices⟩ := by
  let start := (checked.corner (.interior selected false)).edge.start
  let finish := (checked.corner (.interior selected false)).edge.finish
  have original := checked.corner_edge (.interior selected false)
  have first : (Slot.interior (halfIndex checked selected 0) false : Slot (ofEdge checked selected)).edge =
      ⟨oldVertex start, newVertex vertices⟩ := half_readback checked selected 0
  have last : (Slot.interior (halfIndex checked selected 1) false : Slot (ofEdge checked selected)).edge =
      ⟨newVertex vertices, oldVertex finish⟩ := half_readback checked selected 1
  cases reversed <;> cases later
  · change (Slot.interior (halfIndex checked selected 0) false : Slot (ofEdge checked selected)).edge = _
    exact first.trans (congrArg (fun edge : Stokes.OrientedEdge vertices =>
      Stokes.OrientedEdge.mk (oldVertex edge.start) (newVertex vertices)) original)
  · change (Slot.interior (halfIndex checked selected 1) false : Slot (ofEdge checked selected)).edge = _
    exact last.trans (congrArg (fun edge : Stokes.OrientedEdge vertices =>
      Stokes.OrientedEdge.mk (newVertex vertices) (oldVertex edge.finish)) original)
  · change (Slot.interior (halfIndex checked selected 1) true : Slot (ofEdge checked selected)).edge = _
    exact (congrArg Stokes.OrientedEdge.reverse last).trans
      (congrArg (fun edge : Stokes.OrientedEdge vertices =>
        Stokes.OrientedEdge.mk (oldVertex edge.finish) (newVertex vertices)) original)
  · change (Slot.interior (halfIndex checked selected 0) true : Slot (ofEdge checked selected)).edge = _
    exact (congrArg Stokes.OrientedEdge.reverse first).trans
      (congrArg (fun edge : Stokes.OrientedEdge vertices =>
        Stokes.OrientedEdge.mk (newVertex vertices) (oldVertex edge.start)) original)

/-- Inserting two vertices reads the exact first retained half and two new last-half pieces. -/
private def threeSuccessor (checked : Incidence gluing) (selected : Fin owner.internalEdges.length)
    (reversed : Bool) : Three selected reversed := by
  let first := directedHalf checked selected reversed false
  let last := directedHalf checked selected reversed true
  let next := incidence checked selected
  let different : first ≠ last := directedHalf_distinct checked selected reversed
  let keep := oldInternalIndex next last first different
  let middle := directedHalf next last reversed false
  let final := directedHalf next last reversed true
  let target := ofEdge next last
  let slots : Fin 3 → Fin target.internalEdges.length := Fin.cases keep (Fin.cases middle (fun _ => final))
  refine ⟨target, slots, ?_, .splitInterior (.splitInterior .retain checked selected) next last⟩
  intro i
  have indices : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide +kernel
  let chosen := (Slot.interior selected reversed : Slot owner).edge
  rcases indices i with rfl | rfl | rfl
  · have forward : (Slot.interior keep false : Slot target).edge =
        ((Slot.interior first false : Slot (ofEdge checked selected)).edge).map oldVertex :=
      oldInternal_readback next last first different
    have carried : (Slot.interior keep reversed : Slot target).edge =
        ((Slot.interior first reversed : Slot (ofEdge checked selected)).edge).map oldVertex := by
      cases reversed
      · exact forward
      · exact congrArg Stokes.OrientedEdge.reverse forward
    change (Slot.interior keep reversed : Slot target).edge =
      ⟨oldVertex (oldVertex chosen.start), oldVertex (newVertex vertices)⟩
    exact carried.trans (congrArg (Stokes.OrientedEdge.map oldVertex)
      (directedHalf_edge checked selected reversed false))
  · change (Slot.interior middle reversed : Slot target).edge =
      ⟨oldVertex (newVertex vertices), newVertex (vertices + 1)⟩
    have actual := directedHalf_edge next last reversed false
    have previous := directedHalf_edge checked selected reversed true
    exact actual.trans (congrArg (fun e : Stokes.OrientedEdge (vertices + 1) =>
      Stokes.OrientedEdge.mk (oldVertex e.start) (newVertex (vertices + 1))) previous)
  · change (Slot.interior final reversed : Slot target).edge =
      ⟨newVertex (vertices + 1), oldVertex (oldVertex chosen.finish)⟩
    have actual := directedHalf_edge next last reversed true
    have previous := directedHalf_edge checked selected reversed true
    exact actual.trans (congrArg (fun e : Stokes.OrientedEdge (vertices + 1) =>
      Stokes.OrientedEdge.mk (newVertex (vertices + 1)) (oldVertex e.finish)) previous)

end Successor

/-- Refine the actual directed original edge to a common three-edge boundary word. -/
public def three {gluing : Gluing owner} (checked : Incidence gluing) (selected : Fin owner.internalEdges.length)
    (reversed : Bool) : Three selected reversed := by
  cases faceCount with
  | zero => exact Fin.elim0 (checked.corner (.interior selected reversed)).face
  | succ count => exact threeSuccessor checked selected reversed

end Purelib.Topology.Surface.Triangulation.EdgeSplit.Interior
