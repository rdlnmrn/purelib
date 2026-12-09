module

public import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Frame.Refinement.Children
public import Purelib.RootIsolation.Power.Mesh.Exterior.Hosts
public import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.Interpolation.Words
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Frame.RefinementChildren.ClockWord
import Purelib.Data.List.Map

/-! # Coarse affine clocks of the original fine residual edge and its host -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Components.Basic (point)
open Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary (descendants descendants_clockWord descendants_length
  boundaryEdges_axis)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Geometry.Rational.Affine (line)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank.Exterior (LiftedWord)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Polynomial
open Purelib.Polynomial.Geometry.Grid
open Purelib.Polynomial.Geometry.Grid.FramedClearGrid (AmbientFrame)
open Purelib.Riemann.Branches
open ClearSheetContinuation (Subdivision)
open Purelib.Topology.Surface.Sewing

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors

namespace Sewing.Vertices.Meshes.Incidence.BoundaryPreparation.FrameSources

variable {sheets depth extra : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : RootIsolation.Power.Grid.FrameBank bank.grid degree}
  {edges : RootIsolation.Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {coarse : Refinement cells depth} {fine : Refinement cells (depth + extra)}
  {coarseExteriors : Exteriors coarse} {fineExteriors : Exteriors fine}
  {coarseSewing : coarseExteriors.Sewing} {fineSewing : fineExteriors.Sewing}
  {coarseVertices : VertexBank coarse} {fineVertices : VertexBank fine}
  {coarseIdentified : coarseSewing.Vertices coarseVertices}
  {fineIdentified : fineSewing.Vertices fineVertices}
  {coarseMeshes : coarseIdentified.Meshes} {fineMeshes : fineIdentified.Meshes}
  {coarseAssembly : Incidence coarseMeshes} {fineAssembly : Incidence fineMeshes}
  {coarseNeighbors fineNeighbors : faces.NeighborBank}
  {coarseSides : coarseSewing.Sides coarseNeighbors} {fineSides : fineSewing.Sides fineNeighbors}
  {coarseBoundary : coarseAssembly.BoundaryPreparation coarseSides}
  {fineBoundary : fineAssembly.BoundaryPreparation fineSides}
  {frame : AmbientFrame bank.grid}
  {walk : Walks.Walk bank.grid
    (point bank.ambient.xLower bank.ambient.yLower)
    (point bank.ambient.xLower bank.ambient.yLower)}

variable {original : coarseBoundary.FrameSources frame walk}
  {refined : fineBoundary.FrameSources frame walk}

set_option cleanup.letToHave false in
/-- Read both ends of a signed fine residual edge from its original bounded dyadic child.

The exact signed descendant word proves the equality from the two
retained source tables and the original dyadic interval list.
-/
public theorem refinementSource_clockPoints
    (originalOccurrences : original.SourceOccurrences) (refinedOccurrences : refined.SourceOccurrences)
    (source : Fin original.positions.length) (child : Fin (2 ^ extra))
    (position : Fin refined.positions.length) (read : refinementSource original refined source child = position)
    (intervals : List Subdivision.ParameterEdge)
    (intervalsRead : intervals = Subdivision.dyadicEdges extra .first .last) :
    let width := (congrArg List.length intervalsRead).trans (Subdivision.dyadicEdges_length extra .first .last)
    let interval := intervals.get (Fin.cast width.symm child)
    let occurrence := originalOccurrences.get source
    (refinedOccurrences.get position).key =
      (occurrence.point interval.left.parameter, occurrence.point interval.right.parameter) := by
  intro width interval occurrence
  let clockEdge := fun (clock : Subdivision.ParameterEdge) =>
    (line occurrence.key.1 (occurrence.key.2 - occurrence.key.1) clock.left.parameter,
      line occurrence.key.1 (occurrence.key.2 - occurrence.key.1) clock.right.parameter)
  let coarseKey := original.keys[source.val]'(source.isLt.trans_eq original.positions_length)
  have coarseKeyRead : occurrence.key = coarseKey := originalOccurrences.key_eq source
  have fineKey := (refinedOccurrences.key_eq position).trans
    ((congrArg (fun i : Fin refined.positions.length =>
        refined.keys[i.val]'(i.isLt.trans_eq refined.positions_length)) read).symm.trans
      (refinementSource_key original refined source child))
  have bound : child.val < (descendants extra coarseKey).length :=
    child.isLt.trans_eq (descendants_length extra coarseKey).symm
  have axis := boundaryEdges_axis depth (faces.regularAt occurrence.face).cell.box occurrence.boundary_member
  have clockWord := (congrArg (descendants extra) coarseKeyRead.symm).trans
    ((descendants_clockWord extra occurrence.key axis).trans
      (congrArg (List.map clockEdge) intervalsRead.symm))
  have clockRead := getElem_congr clockWord (Eq.refl child.val) bound
  let index := Fin.cast width.symm child
  have mapped := Map.getElem_map clockEdge intervals index.val index.isLt
    (index.isLt.trans_eq (Map.length_map clockEdge intervals).symm)
  exact fineKey.trans (clockRead.trans (mapped.trans
    (congrArg₂ Prod.mk (occurrence.point_eq interval.left.parameter).symm
      (occurrence.point_eq interval.right.parameter).symm)))

set_option cleanup.letToHave false in
/-- The original lifted host has the two exact coarse clock points at its directed ends.

The host still uses its actual fine occurrence and incoming sheet. Its
original indexed edge supplies the endpoint identities without a
new lifted word or lookup of coordinate values.
-/
public theorem refinementSource_host_clockPoints
    (originalOccurrences : original.SourceOccurrences) (refinedOccurrences : refined.SourceOccurrences)
    (source : Fin original.positions.length) (child : Fin (2 ^ extra))
    (position : Fin refined.positions.length) (read : refinementSource original refined source child = position)
    (intervals : List Subdivision.ParameterEdge)
    (intervalsRead : intervals = Subdivision.dyadicEdges extra .first .last) (incoming : Fin degree.value) :
    let width := (congrArg List.length intervalsRead).trans (Subdivision.dyadicEdges_length extra .first .last)
    let interval := intervals.get (Fin.cast width.symm child)
    let occurrence := originalOccurrences.get source
    let native := refinedOccurrences.get position
    ∀ host : LiftedWord.HostEntry (fine.mesh native.face) (native.entry.1.indexedEdge native.entry.2 incoming),
      let coordinate := (fine.mesh native.face).vertices.coordinate
      (coordinate host.edge.start, coordinate host.edge.finish) =
        (occurrence.point interval.left.parameter, occurrence.point interval.right.parameter) := by
  intros width interval occurrence native host coordinate
  let points (edge : OrientedEdge (fine.mesh native.face).vertices.count) :=
    (coordinate edge.start, coordinate edge.finish)
  have indexed := (congrArg points host.edge_eq).trans
    (native.entry.1.indexedEdge_coordinates native.entry.2 incoming)
  exact indexed.trans (refinementSource_clockPoints originalOccurrences refinedOccurrences source child
    position read intervals intervalsRead)

end Sewing.Vertices.Meshes.Incidence.BoundaryPreparation.FrameSources
end PuncturedFaces.CellMeshes.Refinement.Exteriors
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
