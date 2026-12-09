module

public import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Partition
import Purelib.Curves.Superelliptic.Branches.Mesh.Incidence.BaseTriangulation.Readings
public import Purelib.Curves.Superelliptic.Branches.Mesh.Incidence.BaseTriangulation
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Frame
import Purelib.Polynomial.Geometry.Grid.FramedClearGrid.BoundaryCells
import Purelib.Data.List.Append
import Purelib.Data.List.Flatten
import Purelib.Data.List.Map
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Reverse
import Purelib.Data.Nat.Division
import Purelib.Data.Nat.Multiplication
import Purelib.Topology.Polygon.Stokes.EdgeReordering
import Purelib.Tactic.QuotientFreeOmega

/-!
# Sheet and coarse-side counts from the original frame and hole words

The scalar perimeter uses the same retained signed source lists. Each
frame cell side and each hole side has the original dyadic number of edges.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Components.Basic (point)
open Purelib.Data.List
open Purelib.Polynomial
open Purelib.Polynomial.Geometry.Grid
open Purelib.Polynomial.Geometry.Grid.FramedClearGrid (AmbientFrame)
open Purelib.RootIsolation
open Purelib.Topology.Polygon

variable {chosenDepth sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors

variable {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : Refinement cells chosenDepth} {exteriors : Exteriors refined}
  {sewing : exteriors.Sewing} {vertices : VertexBank refined} {identified : sewing.Vertices vertices}
  {meshes : identified.Meshes}

namespace HoleBoundaries

/-- Each original inward hole word contributes four dyadic side blocks at every original source sheet. -/
theorem indexedEdges_length {holeNeighbors : faces.HoleNeighborBank}
    (boundaries : exteriors.HoleBoundaries holeNeighbors) (identified : sewing.Vertices vertices) :
    (boundaries.indexedEdges identified).length = faces.holes.length * (4 * 2 ^ chosenDepth) * degree.value := by
  let words := List.ofFn fun hole : Fin faces.holes.length => (boundaries.get hole).indexedEdges identified
  have length (hole : Fin faces.holes.length) :
      ((boundaries.get hole).indexedEdges identified).length = (4 * 2 ^ chosenDepth) * degree.value :=
    (Flatten.length_flatten_ofFn _).trans (congrArg (· * degree.value) (boundaries.get hole).keys_length)
  have blocks : (words.flatMap id).length = words.length * ((4 * 2 ^ chosenDepth) * degree.value) := by
    apply Flatten.flatMap_length_of_constant
    intro word member
    obtain ⟨hole, same⟩ := OfFn.Basic.mem_ofFn.mp member
    exact (congrArg List.length same).symm.trans (length hole)
  exact (congrArg List.length (Flatten.flatten_eq_flatMap words)).trans
    (blocks.trans ((congrArg (· * ((4 * 2 ^ chosenDepth) * degree.value)) OfFn.Basic.length_ofFn).trans
      (Nat.mul_assoc _ _ _).symm))

end HoleBoundaries

namespace Sewing.Vertices.Meshes.Incidence.BoundaryPreparation

variable {assembly : Incidence meshes} {neighbors : faces.NeighborBank} {sides : sewing.Sides neighbors}
  {prepared : assembly.BoundaryPreparation sides} {frame : AmbientFrame bank.grid}
  {walk : Walks.Walk bank.grid (point bank.ambient.xLower bank.ambient.yLower)
    (point bank.ambient.xLower bank.ambient.yLower)}

namespace FrameSources

/-- The saved outer frame word has two horizontal and two vertical sets of original dyadic side blocks. -/
theorem sourceCount_eq (saved : prepared.FrameSources frame walk) :
    saved.positions.length = 2 * (bank.grid.xIntervals.length + bank.grid.yIntervals.length) * 2 ^ chosenDepth := by
  have coarse : saved.entries.length = 2 * (bank.grid.xIntervals.length + bank.grid.yIntervals.length) := by
    rewrite [saved.entries_eq]
    unfold AmbientFrame.boundaryCells
    rewrite [Append.length_append, Append.length_append, Append.length_append,
      Map.length_map, Map.length_map, Map.length_map, Map.length_map, Reverse.length_reverse, Reverse.length_reverse]
    omega0
  exact (saved.source_length (2 ^ chosenDepth) rfl).trans
    ((Nat.mul_comm _ _).trans (congrArg (· * 2 ^ chosenDepth) coarse))

end FrameSources

/-- The base perimeter count is the original outer frame plus four dyadic sides of each removed cell.

The result uses the retained underlying signed word and the frame/hole
reorderings. Cancelling the positive common sheet count relates these
actual occurrences to the selected base boundary sources.
-/
theorem baseBoundarySources_length (prepared : assembly.BoundaryPreparation sides)
    {holeNeighbors : faces.HoleNeighborBank} (boundaries : exteriors.HoleBoundaries holeNeighbors)
    (saved : prepared.FrameSources frame walk) :
    prepared.baseBoundarySources.length =
      2 * (bank.grid.xIntervals.length + bank.grid.yIntervals.length) * 2 ^ chosenDepth +
        faces.holes.length * (4 * 2 ^ chosenDepth) := by
  let outer := 2 * (bank.grid.xIntervals.length + bank.grid.yIntervals.length) * 2 ^ chosenDepth
  let inner := faces.holes.length * (4 * 2 ^ chosenDepth)
  let count := degree.value
  have frameLength : prepared.frameEdges.length = outer * count :=
    (Stokes.EdgeReordering.length_eq saved.reordering).trans
      ((Flatten.length_flatten_ofFn _).trans (congrArg (· * count) saved.sourceCount_eq))
  have boundaryLength : assembly.triangulation.boundary.length =
      (boundaries.indexedEdges identified).length + prepared.frameEdges.length :=
    (Stokes.EdgeReordering.length_eq (prepared.boundary_reordering boundaries)).trans (Append.length_append _ _)
  have scaled : count * prepared.baseBoundarySources.length = count * (outer + inner) := calc
    count * prepared.baseBoundarySources.length = assembly.triangulation.boundary.length :=
      prepared.boundaryCount_eq.symm
    _ = inner * count + outer * count := boundaryLength.trans
      (congrArg₂ Nat.add (boundaries.indexedEdges_length identified) frameLength)
    _ = outer * count + inner * count := Nat.add_comm _ _
    _ = (outer + inner) * count := (Nat.Multiplication.right_distrib _ _ _).symm
    _ = count * (outer + inner) := Nat.mul_comm _ _
  exact (Nat.Division.mul_div_cancel_left _ degree.positive).symm.trans
    ((congrArg (· / count) scaled).trans (Nat.Division.mul_div_cancel_left _ degree.positive))

/-- The actual base triangulation boundary has the original outer perimeter and all inward hole sides. -/
theorem baseBoundary_perimeter (prepared : assembly.BoundaryPreparation sides)
    {holeNeighbors : faces.HoleNeighborBank} (boundaries : exteriors.HoleBoundaries holeNeighbors)
    (saved : prepared.FrameSources frame walk) :
    refined.baseTriangulation.triangulation.boundary.length =
      2 * (bank.grid.xIntervals.length + bank.grid.yIntervals.length) * 2 ^ chosenDepth +
        faces.holes.length * (4 * 2 ^ chosenDepth) :=
  prepared.baseBoundary_length.trans (prepared.baseBoundarySources_length boundaries saved)

end Sewing.Vertices.Meshes.Incidence.BoundaryPreparation
end PuncturedFaces.CellMeshes.Refinement.Exteriors

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
