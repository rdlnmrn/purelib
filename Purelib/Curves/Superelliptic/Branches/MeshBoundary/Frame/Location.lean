module

public import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Frame
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Polynomial.Geometry.Grid.CellBoundary.Sides.Location
import Purelib.Polynomial.Geometry.Grid.ClearGridCoverage
import Purelib.Polynomial.Geometry.Grid.FramedClearGrid
import Purelib.Data.List.Flatten
import Purelib.Data.List.Search
import Purelib.Data.Rat.Fraction

/-! # Select the exact signed source hit on the retained ordinary frame -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Components.Basic (point)
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rectangle.Partition
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Geometry.Grid
open Purelib.Polynomial.Geometry.Grid.FramedClearGrid (AmbientFrame)
open Purelib.Riemann.Meshes.GridLiftedDualSteps (GridSide)

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors
namespace Sewing.Vertices.Meshes.Incidence.BoundaryPreparation.FrameSources.SourceOccurrences

variable {chosenDepth sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : RootIsolation.Power.Grid.FrameBank bank.grid degree}
  {edges : RootIsolation.Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : Refinement cells chosenDepth} {exteriors : Exteriors refined}
  {sewing : exteriors.Sewing} {vertices : VertexBank refined} {identified : sewing.Vertices vertices}
  {meshes : identified.Meshes} {assembly : Incidence meshes} {neighbors : faces.NeighborBank}
  {sides : sewing.Sides neighbors} {prepared : assembly.BoundaryPreparation sides} {frame : AmbientFrame bank.grid}
  {walk : Walks.Walk bank.grid (point bank.ambient.xLower bank.ambient.yLower)
    (point bank.ambient.xLower bank.ambient.yLower)}
  {saved : prepared.FrameSources frame walk}

/-- Locate a point on its selected frame line in the exact original signed source bank.

The containing original cell determines the same exterior side, and the
native dyadic selector supplies its directed subedge and exact affine
clock. The bounded lookup reads that exact key from the stored word and
returns the original occurrence already indexed by the frame attachment.
-/
public def locateOnLine (occurrences : saved.SourceOccurrences) (side : GridSide) {query : Canonical}
    (inside : bank.ambient.Contains query) (onLine : side.OnLine bank.ambient query) :
    (source : Fin saved.positions.length) × {clock : Rational //
      (0 ≤ clock ∧ clock ≤ 1) ∧ (occurrences.get source).point clock = query ∧
        side.FrameEdge bank.ambient (occurrences.get source).key} := by
  let cell := frame.locate bank.ambient_proper query inside
  have sideRead := side.onLine_of_refines cell.cell.box_refines cell.contains onLine
  let hit := side.locateEdge chosenDepth cell.cell.box_proper query cell.contains sideRead.2
  let entry : ClearGrid.Cell curve.polynomial bank.ambient × GridSide := (cell.cell, side)
  have row : entry ∈ saved.entries := (saved.mem_entries entry).mpr ⟨cell.member, sideRead.1⟩
  let block := fun row : ClearGrid.Cell curve.polynomial bank.ambient × GridSide =>
    row.2.edges chosenDepth row.1.box
  have member : hit.1.val ∈ saved.keys :=
    Eq.mpr (congrArg (fun keys => hit.1.val ∈ keys) saved.keys_eq)
      (Flatten.mem_flatMap.mpr ⟨entry, row, hit.1.property⟩)
  let selected := Search.selectIndex (fun key => key = hit.1.val) saved.keys ⟨hit.1.val, member, rfl⟩
  let source := Fin.cast saved.positions_length.symm selected.val
  let occurrence := occurrences.get source
  let clock := hit.2.val
  have read : occurrence.key = hit.1.val := (occurrences.key_eq source).trans selected.property
  have actual := occurrence.point_eq clock
  have same : occurrence.point clock = query := actual.trans
    ((congrArg (fun key : PreparedBoxBoundary.Edge => Affine.line key.1 (key.2 - key.1) clock) read).trans
      hit.2.property.2)
  have onSide := side.edges_on_frame chosenDepth cell.cell.box_proper hit.1.property sideRead.1
  let frameEdge := Eq.mpr (congrArg (side.FrameEdge bank.ambient) read) onSide
  exact ⟨source, clock, hit.2.property.1, same, frameEdge⟩

end Sewing.Vertices.Meshes.Incidence.BoundaryPreparation.FrameSources.SourceOccurrences
end PuncturedFaces.CellMeshes.Refinement.Exteriors
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
