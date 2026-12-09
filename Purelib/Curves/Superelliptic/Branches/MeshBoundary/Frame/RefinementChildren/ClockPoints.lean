module

import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Frame.RefinementChildren.Readback
public import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Frame.Refinement.Children
public import Purelib.RootIsolation.Power.Mesh.Exterior.Hosts
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Parameters
import Purelib.Curves.Superelliptic.Branches.Mesh.Refinement.Occurrences.Coordinates
import Purelib.Data.List.Map

/-! # Exact coarse clock values on the original signed fine frame host -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Components.Basic (point)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Gaussian.Power.Bounds (inverseSlope)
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
/-- Read both bounded ends of an original fine frame key on its retained coarse clock interval.

The supplied word is the actual native subdivision of the coarse
occurrence. Its parameter-word identity supplies both coarse clock
readings at the same bounded child, preserving the original direction.
-/
public theorem subdivision_child_key_at (originalOccurrences : original.SourceOccurrences)
    (refinedOccurrences : refined.SourceOccurrences) (source : Fin original.positions.length)
    {sheet : Fin degree.value} {intervals : List Subdivision.ParameterEdge}
    (word : Occurrence.Subdivision fineExteriors (originalOccurrences.get source) extra sheet intervals)
    (child : Fin (2 ^ extra)) (position : Fin refined.positions.length)
    (read : refinementSource original refined source child = position) :
    let index := Fin.cast word.edges_length.symm child
    let interval := intervals[index.val]'(index.isLt.trans_eq word.intervals_length)
    let occurrence := originalOccurrences.get source
    (refinedOccurrences.get position).key =
      (occurrence.point interval.left.parameter, occurrence.point interval.right.parameter) := by
  intros index interval occurrence
  let values (edge : Subdivision.ParameterEdge) :=
    (line occurrence.key.1 (occurrence.key.2 - occurrence.key.1) edge.left.parameter,
      line occurrence.key.1 (occurrence.key.2 - occurrence.key.1) edge.right.parameter)
  have bound : index.val < intervals.length := index.isLt.trans_eq word.intervals_length
  have native := congrArg Occurrence.key
    (subdivision_child_at originalOccurrences refinedOccurrences source word child position read)
  have fromWord := word.childOccurrence_key index
  have readKey := getElem_congr word.parameter_word (Eq.refl index.val)
    (index.isLt.trans_eq (word.2.val.entries_length.trans word.2.val.1.entries_length))
  have fromMap := Map.getElem_map values intervals index.val bound
    (bound.trans_eq (Map.length_map values intervals).symm)
  exact native.trans (fromWord.trans (readKey.trans (fromMap.trans
    (congrArg₂ Prod.mk (occurrence.point_eq interval.left.parameter).symm
      (occurrence.point_eq interval.right.parameter).symm))))

set_option cleanup.letToHave false in
/-- The retained ordinary host uses exactly the two original coarse clock points.

The host's ordered native vertices belong to the selected fine
occurrence. Their original incoming sheet is retained through the
whole child address, even though their displayed base points are scalar.
-/
public theorem subdivision_host_endpoints (originalOccurrences : original.SourceOccurrences)
    (refinedOccurrences : refined.SourceOccurrences) (source : Fin original.positions.length)
    {sheet : Fin degree.value} {intervals : List Subdivision.ParameterEdge}
    (word : Occurrence.Subdivision fineExteriors (originalOccurrences.get source) extra sheet intervals)
    (child : Fin (2 ^ extra)) (position : Fin refined.positions.length)
    (read : refinementSource original refined source child = position) (incoming : Fin degree.value) :
    let native := refinedOccurrences.get position
    ∀ host : LiftedWord.HostEntry (fine.mesh native.face) (native.entry.1.indexedEdge native.entry.2 incoming),
      let index := Fin.cast word.edges_length.symm child
      let interval := intervals[index.val]'(index.isLt.trans_eq word.intervals_length)
      let occurrence := originalOccurrences.get source
      let coordinate := (fine.mesh native.face).vertices.coordinate
      (coordinate host.edge.start, coordinate host.edge.finish) =
        (occurrence.point interval.left.parameter, occurrence.point interval.right.parameter) := by
  intros native host index interval occurrence coordinate
  let points (edge : OrientedEdge (fine.mesh native.face).vertices.count) :=
    (coordinate edge.start, coordinate edge.finish)
  have nativePoints := (congrArg points host.edge_eq).trans
    (native.entry.1.indexedEdge_coordinates native.entry.2 incoming)
  exact nativePoints.trans (subdivision_child_key_at originalOccurrences refinedOccurrences source word
    child position read)

set_option cleanup.letToHave false in
/-- The original saved reciprocal variation bounds the directed fine host's endpoint radicands.

Both coordinates are the vertices of the supplied native host. The
original coarse key and its two retained child clocks supply the
coefficient and displacement in the bound.
-/
public theorem subdivision_host_reciprocal_variation (originalOccurrences : original.SourceOccurrences)
    (refinedOccurrences : refined.SourceOccurrences) (source : Fin original.positions.length)
    {sheet : Fin degree.value} {intervals : List Subdivision.ParameterEdge}
    (word : Occurrence.Subdivision fineExteriors (originalOccurrences.get source) extra sheet intervals)
    (child : Fin (2 ^ extra)) (position : Fin refined.positions.length)
    (read : refinementSource original refined source child = position) (incoming : Fin degree.value) :
    let native := refinedOccurrences.get position
    ∀ host : LiftedWord.HostEntry (fine.mesh native.face) (native.entry.1.indexedEdge native.entry.2 incoming),
      let index := Fin.cast word.edges_length.symm child
      let interval := intervals[index.val]'(index.isLt.trans_eq word.intervals_length)
      let occurrence := originalOccurrences.get source
      let coordinate := (fine.mesh native.face).vertices.coordinate
      normSq ((coordinate host.edge.start)⁻¹ - (coordinate host.edge.finish)⁻¹) ≤
        (inverseSlope bank.ambient.normSqBound (bank.radius ^ 2) 1 *
          normSq (occurrence.key.2 - occurrence.key.1)) * (interval.left.parameter - interval.right.parameter) ^ 2 := by
  intros native host index interval occurrence coordinate
  have endpoints := subdivision_host_endpoints originalOccurrences refinedOccurrences source word
    child position read incoming host
  have chord := congrArg (fun ends : Canonical × Canonical => normSq (ends.1⁻¹ - ends.2⁻¹)) endpoints
  exact chord.trans_le (originalOccurrences.reciprocal_variation source interval.left.inside interval.right.inside)

end Sewing.Vertices.Meshes.Incidence.BoundaryPreparation.FrameSources
end PuncturedFaces.CellMeshes.Refinement.Exteriors
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
