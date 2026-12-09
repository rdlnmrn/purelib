module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Refinement
public import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Faces.Sewing
public import Purelib.Topology.Surface.Boundary.BoundaryCaps
import Purelib.Topology.Polygon.Stokes.Map
import Purelib.Topology.Polygon.Stokes.Family
import Purelib.Topology.Polygon.Stokes.Append
import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Topology.Surface.Sewing.SewingProjection
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Data.Vector.Basic
import Purelib.Data.List.OfFn.Basic

/-! A saved refined inner closure maps through its original common label
bank. Its faces retain the supplied structural source vector, and its
boundary is the complete reversed saved fine-host word under the supplied
global lift. One structural mapped vector is shared by the mapped mesh and
original Indexed owner; no local mapped mesh or Indexed value is prepared. -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Topology.Polygon
open Purelib.Topology.Mesh
open Purelib.Topology.Mesh.IndexedQuadrilaterals
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Surface.Boundary
open Purelib.Riemann.Branches.ClearSheetContinuation
open Framed (ChartDomains)

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
  {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : PuncturedFaces.CellMeshes.Refinement cells}
  {exteriors : PuncturedFaces.CellMeshes.Refinement.Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : PuncturedFaces.CellMeshes.Refinement.VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}
  {common : Nat} {fine : PuncturedFaces.CellMeshes.Refinement cells (cells.depth + common)}
  {fineExteriors : PuncturedFaces.CellMeshes.Refinement.Exteriors fine}
  {fineSewing : fineExteriors.Sewing}
  {fineVertices : PuncturedFaces.CellMeshes.Refinement.VertexBank fine}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

namespace ParameterPath.Polygon

open BoundaryCurve
open ParameterPath.SpatialRefinement (FineWords)
open Purelib.Topology.Surface.Sewing.SewingTree
open Purelib.Topology.Surface.Sewing.PolygonSewing.PolygonStokes (BoundarySplit)

variable {cycle : lifted.Cycle base} {start : Nat} {requested : Fraction.Rational}
  {square : Geometry.Rational.Box}
  {overlaps : BranchOverlaps cycle start square} {path : ParameterPath overlaps requested}

namespace Collar.InnerFilling

/-- Index one supplied retained mesh through a single structural mapped-face cache.

The original source vector is transformed once. The actual mapped mesh
and original Indexed constructor consume that SAME mapped vector, and
the complete triangle list reads only those retained mapped entries.
-/
private def indexAtBoundary {source target faceCount : Nat}
    (mesh : Stokes.Triangulation source faceCount) (labels : Fin source → Fin target)
    (sourceFaces : Data.Vector (Stokes.OrientedTriangle source) faceCount)
    (faceRead : ∀ face, mesh.faces face = sourceFaces face)
    (word : List (Stokes.OrientedEdge target))
    (boundaryRead : mesh.boundary.map (VertexSewing.OrientedEdge.map labels) = word) :
    (triangles : {values : List (Stokes.OrientedTriangle target) // values.length = faceCount}) ×
      {indexed : BoundaryCaps.Indexed triangles.val //
        (∀ face : Fin faceCount, indexed.faces (Fin.cast triangles.property.symm face) =
          VertexSewing.OrientedTriangle.map labels (sourceFaces face)) ∧
        indexed.triangulation.boundary = word ∧
        indexed.triangulation.internalEdges = mesh.internalEdges.map (VertexSewing.OrientedEdge.map labels)} :=
  let mappedFaces := Data.Vector.map (VertexSewing.OrientedTriangle.map labels) sourceFaces
  have mappedRead : ∀ face, mappedFaces face = VertexSewing.OrientedTriangle.map labels (mesh.faces face) :=
    fun face => (Data.Vector.Basic.map_apply (VertexSewing.OrientedTriangle.map labels) sourceFaces face).trans
      (congrArg (VertexSewing.OrientedTriangle.map labels) (faceRead face).symm)
  let mapped := mesh.mapWithFaces labels mappedFaces mappedRead
  let triangles := List.ofFn (fun face => mappedFaces face)
  have lengthRead : triangles.length = faceCount := OfFn.Basic.length_ofFn
  have savedRead : ∀ face, mapped.faces face = mappedFaces face :=
    fun face => mesh.mapWithFaces_faces labels mappedFaces mappedRead face
  let indexed := BoundaryCaps.Indexed.ofTriangulation triangles lengthRead.symm mappedFaces rfl mapped savedRead
  have sourceRead (face : Fin faceCount) : indexed.faces (Fin.cast lengthRead.symm face) =
      VertexSewing.OrientedTriangle.map labels (sourceFaces face) := by
    have stored := BoundaryCaps.Indexed.ofTriangulation_face triangles lengthRead.symm mappedFaces rfl mapped
      savedRead (Fin.cast lengthRead.symm face)
    have restored : Fin.cast lengthRead.symm.symm (Fin.cast lengthRead.symm face) = face := Fin.ext rfl
    exact stored.trans ((congrArg (fun index => mappedFaces index) restored).trans
      (Data.Vector.Basic.map_apply (VertexSewing.OrientedTriangle.map labels) sourceFaces face))
  have meshRead := BoundaryCaps.Indexed.ofTriangulation_mesh triangles lengthRead.symm mappedFaces rfl mapped
    savedRead
  have boundary := (congrArg Stokes.Triangulation.boundary meshRead).trans
    ((Stokes.Triangulation.cast_boundary lengthRead.symm mapped).trans
      ((mesh.mapWithFaces_boundary labels mappedFaces mappedRead).trans boundaryRead))
  have internalEdges := (congrArg Stokes.Triangulation.internalEdges meshRead).trans
    ((Stokes.Triangulation.cast_internalEdges lengthRead.symm mapped).trans
      (mesh.mapWithFaces_internalEdges labels mappedFaces mappedRead))
  ⟨⟨triangles, lengthRead⟩, ⟨indexed, ⟨sourceRead, boundary, internalEdges⟩⟩⟩

/-- Map and index the same saved refined inner closure through its supplied final global label bank.

The local labels, global lift and final labels are actual retained values.
One structural map of the source face vector uses the final labels directly;
the mapped triangulation and original Indexed value retain that SAME cache.
The original complete fine-host boundary is lifted without changing its
order or preparing an intermediate local mapped mesh or Indexed value.
-/
def mapToCommon (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions)
    (values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3))
    (word_eq : values = innerWord polygon collar) (filled : InnerFilling polygon collar values) (interior : Nat)
    (rows : CyclicOuterRefinement (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm) interior)
    (cut : SewnPatch rows.mesh.faces) (same : cut = rows.sewRows.val)
    (pair : (first : {split : BoundarySplit cut.boundary // split.edge =
      CyclicOuterRefinement.sourceRadial interior ⟨0, (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm)⟩}) ×
        {second : BoundarySplit first.val.rest // second.edge =
          (CyclicOuterRefinement.sourceRadial interior ⟨0, (polygon.joinedReadings_pos.trans_eq
              collar.count_eq.symm)⟩).reverse})
    (pair_eq : pair = rows.closingPair cut same) (cancelled : EdgeCancellation cut.boundary)
    (cancelled_eq : cancelled = rows.closingCancellation ((Nat.le_trans (by decide : 3 ≤ 4)
        polygon.joinedReadings_length_ge_four).trans_eq collar.count_eq.symm) cut same pair pair_eq)
    (inward : Stokes.Triangulation (refinedVertexCount collar.count interior) (collar.count - 3 + 1))
    (inward_eq : inward = inRefinement polygon collar filled interior)
    (outerEdges innerEdges : List (Stokes.OrientedEdge (refinedVertexCount collar.count interior)))
    (outer_eq : outerEdges = refinedOuterBoundary (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm) interior)
    (inner_eq : innerEdges = retainedInnerBoundary (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm)
        interior)
    (closed : Stokes.Triangulation (refinedVertexCount collar.count interior)
      (Fin.Family.total collar.count (fun _ => interior + 2) + (collar.count - 3 + 1)))
    (closed_eq : closed = closeRefinedBoundary polygon collar values word_eq filled interior rows cut same pair pair_eq
      cancelled cancelled_eq inward inward_eq outerEdges innerEdges outer_eq inner_eq)
    (faceBank : Data.Vector (Stokes.OrientedTriangle (refinedVertexCount collar.count interior))
      (Fin.Family.total collar.count (fun _ => interior + 2) + (collar.count - 3 + 1)))
    (faceBank_read : ∀ face, closed.faces face = faceBank face)
    {saved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
      entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length => subdivision polygon index)).reverse}}
    (indexed : OuterSubdivision polygon (common - path.sampling.depth) saved)
    (indexed_eq : indexed = prepareOuterSubdivision polygon (common - path.sampling.depth) saved)
    (interior_eq : interior + 1 = 2 ^ (common - path.sampling.depth))
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (points : OuterSubdivision.NewOuterPoints polygon indexed spatial)
    (words : FineWords path common spatial fine fineExteriors)
    (fineIdentified : fineSewing.Vertices fineVertices)
    (retains : PuncturedFaces.CellMeshes.Refinement.Retains refined fine)
    (embedded : polygon.Embedded)
    (localLabels : Data.Vector (Fin (fineVertices.count + collar.count))
      (refinedVertexCount collar.count interior))
    (localLabels_eq : localLabels = OuterSubdivision.NewOuterPoints.commonLabels polygon collar.count collar.count_eq
      interior interior_eq indexed indexed_eq spatial points words fineIdentified)
    (target : Nat) (lift : Fin (fineVertices.count + collar.count) → Fin target)
    (labels : Data.Vector (Fin target) (refinedVertexCount collar.count interior))
    (labels_eq : labels = Data.Vector.map lift localLabels) :
    (triangles : {values : List (Stokes.OrientedTriangle target) //
      values.length = Fin.Family.total collar.count (fun _ => interior + 2) + (collar.count - 3 + 1)}) ×
      {indexed : BoundaryCaps.Indexed triangles.val //
        (∀ face : Fin (Fin.Family.total collar.count (fun _ => interior + 2) + (collar.count - 3 + 1)),
          indexed.faces (Fin.cast triangles.property.symm face) =
            VertexSewing.OrientedTriangle.map labels (faceBank face)) ∧
        indexed.triangulation.boundary = ((List.ofFn (fun source : Fin cycle.edges.length =>
            List.ofFn (fun position : Fin words.count =>
              let selected := words.get source
              let host := selected.hosts.get (Fin.cast selected.hosts_count.symm position)
              VertexSewing.OrientedEdge.map
                (fun localPoint => Fin.castAdd collar.count
                  (fineIdentified.cellMap (boundary.occurrence selected.source.position).face localPoint))
                host.edge))).flatten.reverse.map Stokes.OrientedEdge.reverse).map (VertexSewing.OrientedEdge.map lift) ∧
        indexed.triangulation.internalEdges = closed.internalEdges.map (VertexSewing.OrientedEdge.map labels)} := by
  have boundaryRead : closed.boundary = outerEdges :=
    (congrArg Stokes.Triangulation.boundary closed_eq).trans
      (closeRefinedBoundary_boundary polygon collar values word_eq filled interior rows cut same pair pair_eq
        cancelled cancelled_eq inward inward_eq outerEdges innerEdges outer_eq inner_eq)
  have commonRead := OuterSubdivision.NewOuterPoints.commonLabels_outer_word polygon collar.count collar.count_eq
    interior interior_eq indexed indexed_eq spatial points words fineIdentified retains embedded
    (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm) localLabels localLabels_eq rows outerEdges outer_eq
  have liftedRead (vertex : Fin (refinedVertexCount collar.count interior)) :
      lift (localLabels vertex) = labels vertex :=
    ((congrArg (fun table : Data.Vector (Fin target) (refinedVertexCount collar.count interior) => table vertex)
      labels_eq).trans (Data.Vector.Basic.map_apply lift localLabels vertex)).symm
  have composed := SewingProjection.edgeList_map_comp localLabels lift labels liftedRead outerEdges
  have liftedCommon := congrArg (List.map (VertexSewing.OrientedEdge.map lift)) commonRead
  exact indexAtBoundary closed labels faceBank faceBank_read _
    ((congrArg (List.map (VertexSewing.OrientedEdge.map labels)) boundaryRead).trans
      (composed.symm.trans liftedCommon))

end Collar.InnerFilling

end ParameterPath.Polygon

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end
