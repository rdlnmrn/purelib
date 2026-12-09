module

public import Purelib.Curves.Superelliptic.Branches.Holes.RightLift
public import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices
import Purelib.Data.Fin.Bijection.Path
import Purelib.RootIsolation.Power.Mesh.Exterior.Words.Prefix
import Purelib.RootIsolation.Power.Mesh.Exterior
import Purelib.RootIsolation.Power.Frame.Preparation.Region.Vertices
import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Topology.Surface.Sewing.SewingProjection

/-! # Original inward occurrence and actual incoming sheet at a right-hand lift child -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Data.List
open Purelib.Geometry.Rectangle.Partition
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation.Power.Grid (EdgeBank FrameBank)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Topology.Surface.Sewing

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary

variable {sheets chosenDepth : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {degree : RootDegree}
  {frames : FrameBank bank.grid degree} {edges : EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : Refinement cells chosenDepth} {exteriors : Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : VertexBank refined}

/-- The selected straight-through lifted right-side edge is the same retained inward occurrence at its actual sheet.

The reflected native index keeps the original signed occurrence. The
local edge's start vertex reads its exact propagated source sheet, so
identifying the edge in the shared bank needs no new sheet fold.
-/
public theorem rightLift_occurrenceEdge (boundary : exteriors.HoleBoundary neighbors hole)
    (identified : sewing.Vertices vertices) (sheet : Fin degree.value) (child : Fin (2 ^ chosenDepth)) :
    let face := ((neighbors.get hole).get .right).val
    let native := boundary.rightLift sheet
    let index := Fin.cast (rightLift_size boundary sheet).symm child.rev
    let edge := native.edges[index.val]'index.isLt
    VertexSewing.OrientedEdge.map (identified.cellMap face) edge =
      identified.occurrenceEdge (boundary.occurrence (boundary.rightSource child).val)
        ((refined.mesh face).vertices.sheet edge.start) := by
  let face := ((neighbors.get hole).get .right).val
  let native := boundary.rightLift sheet
  let index := Fin.cast (rightLift_size boundary sheet).symm child.rev
  let edge := native.edges[index.val]'index.isLt
  let located := boundary.rightLocatedWord
  let entryIndex := Fin.cast (rightLocatedWord_size boundary).symm child.rev
  let position := located.exteriorPosition entryIndex
  let original := Exteriors.Occurrence.ofIndex exteriors face position
  let source := boundary.rightSource child
  let occurrence := boundary.occurrence source.val
  have sameOccurrence : original = occurrence :=
    Exteriors.Occurrence.eq_of_indices original occurrence source.property.2.symm
      (rightLocatedWord_position boundary child)
  let nativeBound := index.isLt.trans_eq native.entries_length
  have readEntry : native.1.entries[index.val]'nativeBound = original.entry :=
    (getElem_congr (congrArg (fun found => found.entries) (rightLift_located boundary sheet))
      (Eq.refl index.val) nativeBound).trans (located.entryAt_exteriorPosition entryIndex)
  have lifted := native.getElem index
  rw [readEntry] at lifted
  let selected := original.entry
  have sameSheet (label : Fin degree.value)
      (read : edge = selected.1.indexedEdge selected.2 label) :
      (refined.mesh face).vertices.sheet edge.start = label :=
    (congrArg (fun value : OrientedEdge (refined.mesh face).vertices.count =>
      (refined.mesh face).vertices.sheet value.start) read).trans
        (selected.1.indexedEdge_sheets selected.2 label).1
  have exactLocal : edge = selected.1.indexedEdge selected.2 ((refined.mesh face).vertices.sheet edge.start) :=
    lifted.trans (congrArg (selected.1.indexedEdge selected.2) (sameSheet _ lifted).symm)
  change VertexSewing.OrientedEdge.map (identified.cellMap face) edge =
    identified.occurrenceEdge occurrence ((refined.mesh face).vertices.sheet edge.start)
  exact (congrArg (VertexSewing.OrientedEdge.map (identified.cellMap face)) exactLocal).trans
    (congrArg (fun cached => identified.occurrenceEdge cached ((refined.mesh face).vertices.sheet edge.start))
      sameOccurrence)

/-- Reversing the exact paid inward lift connects the same common right-side corners in ascending order.

The original shared vertex map identifies each east-cell occurrence. The
reverse order and each reversed directed edge follow the original upward
parameterization, with the actual incoming sheet and its paid arrival.
-/
public theorem rightLift_ascending_endpoints (boundary : exteriors.HoleBoundary neighbors hole)
    (identified : sewing.Vertices vertices) (sheet : Fin degree.value) :
    let face := ((neighbors.get hole).get .right).val
    let original := faces.holes[hole.val]'hole.isLt
    let upper := (edges.vertical original.cell original.member true).matching.forward sheet
    let lift := boundary.rightLift sheet
    let vertex := identified.cellMap face
    PathEndpoints OrientedEdge.start OrientedEdge.finish
      ((lift.edges.reverse.map OrientedEdge.reverse).map (VertexSewing.OrientedEdge.map vertex))
      (vertex ((Side.finishCorner refined face .left).index sheet))
      (vertex ((Side.startCorner refined face .left).index upper)) := by
  let face := ((neighbors.get hole).get .right).val
  let vertex := identified.cellMap face
  exact SewingProjection.pathEndpoints_map vertex ((boundary.rightLift_endpoints sheet).reverse
    OrientedEdge.reverse OrientedEdge.reverse_start OrientedEdge.reverse_finish)

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
