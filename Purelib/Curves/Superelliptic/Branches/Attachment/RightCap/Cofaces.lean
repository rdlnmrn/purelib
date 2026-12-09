module

import Purelib.Curves.Superelliptic.Branches.Attachment.RightCap
public import Purelib.Curves.Superelliptic.Branches.Attachment
import Purelib.Curves.Superelliptic.Branches.Holes.RightLift.Readings
public import Purelib.Curves.Superelliptic.Branches.Holes.RightLift
public import Purelib.Data.Vector.Dependent
import Purelib.Data.List.Map
import Purelib.Data.List.Reverse
import Purelib.RootIsolation.Power.Frame.Preparation.Region.Vertices
import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Topology.Surface.Sewing.SewingProjection

/-! # All saved cap cofaces along one original right-side passage -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Topology.Surface.Sewing
open SewnPrimitiveBoundary (TriangleEdgeOwner)
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement
open Exteriors (HoleBoundary)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank.Exterior

namespace LiftedMeshes.VertexPreparation.Collars.Caps

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
  {saved : realized.Collars start requested} {fine : saved.Refinement}

/-- The original downward right lift and its upward counterpart with one saved cap coface per directed edge.

Both words retain the same paid lift. The upward word uses the actual
common and cap vertex maps. Each bounded triangle and ordered corner
pair belongs to the same original cap row at the corresponding word index.
-/
@[expose] public def RightCapCofaces
    (fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩)
    (caps : Caps saved fine fineRealized) (family : Fin caps.counts.count) (sheet : Fin sheets) : Type 1 :=
  let hole := Fin.cast caps.counts.count_eq family
  let boundary := caps.boundaries.get hole
  let face := ((saved.1.get hole).get .right).val
  let vertex := fun localVertex => Fin.castAdd caps.counts.total (fineRealized.identified.cellMap face localVertex)
  let map := fun (edge : OrientedEdge (fine.2.val.mesh face).vertices.count) =>
    VertexSewing.OrientedEdge.map vertex edge.reverse
  (down : {value : List (OrientedEdge (fine.2.val.mesh face).vertices.count) //
    value = (boundary.rightLift sheet).edges}) ×
    (up : {value : List (OrientedEdge (fineRealized.vertices.count + caps.counts.total)) //
      value = down.val.reverse.map map}) ×
    DependentVector (fun index : Fin up.val.length =>
      let edge := up.val[index.val]'index.isLt
      let triangles := rowTriangles fineRealized caps family
      {host : TriangleEdgeOwner triangles edge //
        (triangles[host.position.val]'host.position.isLt).edge host.first = edge})

/-- Prepare all ascending cap cofaces from the same actual paid lift and original triangle list.

The downward lift and cap triangles are read once. Reflection selects
its native edge and local start sheet for each original upward child.
The saved oriented edge already carries both maps, so the triangle
finder uses that edge and the original cap incidence without rebuilding either.
-/
public def prepareRightCapCofaces
    (fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩)
    (caps : Caps saved fine fineRealized) (family : Fin caps.counts.count) (sheet : Fin sheets) :
    RightCapCofaces fineRealized caps family sheet := by
  let hole := Fin.cast caps.counts.count_eq family
  let boundary := caps.boundaries.get hole
  let face := ((saved.1.get hole).get .right).val
  let localMesh := fine.2.val.mesh face
  let localMap := fineRealized.identified.cellMap face
  let embed := Fin.castAdd (n := fineRealized.vertices.count) caps.counts.total
  let vertex := fun localVertex => embed (localMap localVertex)
  let map := fun (edge : OrientedEdge localMesh.vertices.count) =>
    VertexSewing.OrientedEdge.map vertex edge.reverse
  let down := (boundary.rightLift sheet).edges
  let count := down.length
  let up := down.reverse.map map
  let triangles := rowTriangles fineRealized caps family
  have downSize : down.length = 2 ^ (prepared.cells.depth + fine.1) := boundary.rightLift_size sheet
  have upSize : up.length = down.length :=
    (Map.length_map map down.reverse).trans (Reverse.length_reverse down)
  let read (index : Fin up.length) :
      let edge := up[index.val]'index.isLt
      {host : TriangleEdgeOwner triangles edge //
        (triangles[host.position.val]'host.position.isLt).edge host.first = edge} := by
    let i : Fin count := Fin.cast upSize index
    let child := Fin.cast downSize i
    let localEdge := down[i.rev.val]'i.rev.isLt
    let edge := up[index.val]'index.isLt
    let inward := localMesh.vertices.sheet localEdge.start
    have reversedBound : index.val < down.reverse.length :=
      index.isLt.trans_eq (Map.length_map map down.reverse)
    have reversed : down.reverse[index.val]'reversedBound = localEdge :=
      Reverse.getElem_reverse down index.val i.isLt reversedBound i.rev.isLt
    have retained : edge = map localEdge :=
      (Map.getElem_map map down.reverse index.val reversedBound index.isLt).trans (congrArg map reversed)
    let nativeIndex := Fin.cast downSize.symm child.rev
    have position : nativeIndex.val = i.rev.val :=
      congrArg (· - (index.val + 1)) downSize.symm
    have localRead : down[nativeIndex.val]'nativeIndex.isLt = localEdge :=
      getElem_congr (Eq.refl down) position nativeIndex.isLt
    let name := fun (value : OrientedEdge localMesh.vertices.count) =>
      VertexSewing.OrientedEdge.map localMap value
    let opposite := fun (value : OrientedEdge fineRealized.vertices.count) =>
      (VertexSewing.OrientedEdge.map embed value).reverse
    let original := fun value : OrientedEdge localMesh.vertices.count =>
      fineRealized.identified.occurrenceEdge (boundary.occurrence (boundary.rightSource child).val)
        (localMesh.vertices.sheet value.start)
    have reads : name localEdge = original localEdge :=
      (congrArg name localRead).symm.trans
        ((boundary.rightLift_occurrenceEdge fineRealized.identified sheet child).trans
          (congrArg original localRead))
    have native : edge = opposite (original localEdge) := retained.trans (congrArg opposite reads)
    have incident : edge ∈ triangles.flatMap Purelib.Topology.Polygon.Stokes.OrientedTriangle.boundary :=
      native.symm ▸ rightCapEdge_mem fineRealized caps family child inward
    let host := TriangleEdgeOwner.find edge triangles incident
    exact ⟨host, TriangleEdgeOwner.find_edge edge triangles incident⟩
  exact ⟨⟨down, rfl⟩, ⟨up, rfl⟩, DependentVector.ofFn read⟩

/-- The saved ascending cap row connects the original mapped right corners at their exact coarse sheets.

The same retained downward word supplies the reversed occurrence order.
Both endpoints use the actual common vertex map and the original cap
family embedding, just like every directed edge of that word.
-/
public theorem RightCapCofaces.endpoints
    {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
    {caps : Caps saved fine fineRealized} {family : Fin caps.counts.count} {sheet : Fin sheets}
    (native : RightCapCofaces fineRealized caps family sheet) :
    let hole := Fin.cast caps.counts.count_eq family
    let original := prepared.faces.holes[hole.val]'hole.isLt
    let face := ((saved.1.get hole).get .right).val
    let vertex := fun localVertex => Fin.castAdd caps.counts.total (fineRealized.identified.cellMap face localVertex)
    let paid := (prepared.edges.vertical original.cell original.member true).matching.forward sheet
    PathEndpoints OrientedEdge.start OrientedEdge.finish native.2.1.val
      (vertex ((Side.finishCorner fine.2.val face .left).index sheet))
      (vertex ((Side.startCorner fine.2.val face .left).index paid)) := by
  let hole := Fin.cast caps.counts.count_eq family
  let boundary := caps.boundaries.get hole
  let face := ((saved.1.get hole).get .right).val
  let vertex := fun localVertex => Fin.castAdd caps.counts.total (fineRealized.identified.cellMap face localVertex)
  let map := VertexSewing.OrientedEdge.map vertex
  let down := (boundary.rightLift sheet).edges
  have actual := SewingProjection.pathEndpoints_map vertex ((boundary.rightLift_endpoints sheet).reverse
    OrientedEdge.reverse OrientedEdge.reverse_start OrientedEdge.reverse_finish)
  have edges := (Map.map_map map OrientedEdge.reverse down.reverse).trans
    ((congrArg (fun word => word.reverse.map (map ∘ OrientedEdge.reverse)) native.1.property).symm.trans
      native.2.1.property.symm)
  exact edges ▸ actual

end LiftedMeshes.VertexPreparation.Collars.Caps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
