module

public import Purelib.Curves.Superelliptic.Branches.Holes
import Purelib.Curves.Superelliptic.Branches.Mesh
import Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary.Walk
import Purelib.Polynomial.Geometry.Grid.CellBoundary.Sides
import Purelib.Data.List.Membership

/-! # Original finer inward positions on an actual matched hole side -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary

open Purelib.Data
open Purelib.Data.List
open Purelib.Geometry.Rectangle.Partition
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Roots
open Purelib.Curves.Hyperelliptic.Meshes.GridLiftedDualSteps (GridSide)

variable {chosenDepth sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : Refinement cells chosenDepth} {exteriors : Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}

/-- A regular cell meeting a retained hole side owns an actual occurrence in that hole's saved inward word.

A fine subedge of the displayed side supplies an original inward
position. Its same side classification selects the actual stored regular
neighbor. Directed-edge disjointness identifies that neighbor with the
supplied geometrically matched regular cell.
-/
public theorem occurrence_of_match (boundary : exteriors.HoleBoundary neighbors hole)
    (regular : Fin faces.regulars.length) (side : GridSide)
    (matching : side.Matches (faces.holes[hole.val]'hole.isLt).cell.box (faces.regularAt regular).cell.box) :
    ∃ position : Fin boundary.keys.length, (boundary.occurrence position).face = regular := by
  let original := faces.holes[hole.val]'hole.isLt
  let box := original.cell.box
  let word := side.edges chosenDepth box
  have positive : 0 < word.length := (side.edges_length chosenDepth box).symm ▸ Nat.two_pow_pos chosenDepth
  let edge := word[0]'positive
  have edgeOnSide : edge ∈ word := List.getElem_mem positive
  let neighbor := (neighbors.get hole).get side
  have neighborRead : neighbor.val = regular := by
    cases Decidable.em (neighbor.val = regular) with
    | inl same => exact same
    | inr different =>
      have separation := faces.regularAt_separated neighbor.val regular different
      exact (GridSide.boundaryEdges_disjoint chosenDepth chosenDepth
        (faces.regularAt neighbor.val).cell.box_proper (faces.regularAt regular).cell.box_proper separation
        (side.opposite_mem_boundary chosenDepth neighbor.property edgeOnSide)
        (side.opposite_mem_boundary chosenDepth matching edgeOnSide)).elim
  have originalMember := side.edges_mem_boundary chosenDepth box edgeOnSide
  have inwardMember : edge.swap ∈ boundary.keys :=
    boundary.keys_eq.symm ▸ (PreparedBoxBoundary.mem_reverseEdges _ edge).mpr originalMember
  obtain ⟨ordinal, bound, reading⟩ := Membership.getElem_of_mem inwardMember
  let position : Fin boundary.keys.length := ⟨ordinal, bound⟩
  have sideRead : GridSide.edgeSide (boundary.keys[position.val]'position.isLt).swap = side :=
    (congrArg (fun key => GridSide.edgeSide key.swap) reading).trans
      (side.edgeSide_eq chosenDepth box original.cell.box_proper edgeOnSide)
  have neighborAt : (boundary.occurrence position).face = neighbor.val :=
    (boundary.face_eq position).trans (congrArg (fun selected => ((neighbors.get hole).get selected).val) sideRead)
  exact ⟨position, neighborAt.trans neighborRead⟩

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
