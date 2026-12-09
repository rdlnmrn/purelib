module

public import Purelib.Curves.Superelliptic.Branches.Attachment
public import Purelib.Curves.Superelliptic.Branches.MeshCoords.Faces
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Preparation.SharedSides
import Purelib.Curves.Superelliptic.Branches.Mesh.Incidence.DirectedSides.Boundary
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Preparation
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Partition
import Purelib.Topology.Polygon.Stokes.Occurrences
import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Data.List.Flatten
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Map
import Purelib.Data.List.Reverse
import Purelib.Data.List.Membership

/-! # Directed side disjointness across the ordinary and cap blocks -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes
open Refinement
open Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
open ParameterPath.Polygon.Collar.SeparatedBalancedPreparation

namespace LiftedMeshes.VertexPreparation.Collars.Caps

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
  {squareAt : Fin prepared.faces.holes.length → Box}
  {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps saved fine fineRealized}

/-- A mapped positive ordinary side cannot equal a positive side of an actual saved cap.

Both endpoints of an ordinary side are shared labels. The same cap
side is therefore on its true outer boundary, where its exact inward
hole reversal is an ordinary boundary occurrence. That surviving
ordinary edge excludes the opposite direction throughout the original
ordinary face bank.
-/
public theorem ordinary_cap_edges_ne (attached : AttachmentPreparation fineRealized caps)
    (coordinates : Refinement.Coordinates fine.2.val) (source : Fin attached.assembly.count) (sourceSide : Fin 3)
    (capFamily : Fin caps.counts.count) (capFace : Fin (rowTriangles fineRealized caps capFamily).length)
    (capSide : Fin 3) :
    VertexSewing.OrientedEdge.map (Fin.castAdd caps.counts.total)
        ((attached.assembly.triangulation.faces source).edge sourceSide) ≠
      ((rowIndexed fineRealized caps capFamily).triangulation.faces capFace).edge capSide := by
  intro same
  let native := (attached.assembly.triangulation.faces source).edge sourceSide
  let hole := Fin.cast caps.counts.count_eq capFamily
  let row := saved.2.2.get hole
  let boundary := caps.boundaries.get hole
  let embed : Fin fineRealized.vertices.count → Fin (fineRealized.vertices.count + caps.counts.total) :=
    Fin.castAdd caps.counts.total
  let target := ((rowIndexed fineRealized caps capFamily).triangulation.faces capFace).edge capSide
  have firstBound : target.start.val < fineRealized.vertices.count :=
    (congrArg (fun edge : Stokes.OrientedEdge (fineRealized.vertices.count + caps.counts.total) =>
      edge.start.val) same) ▸ native.start.isLt
  have lastBound : target.finish.val < fineRealized.vertices.count :=
    (congrArg (fun edge : Stokes.OrientedEdge (fineRealized.vertices.count + caps.counts.total) =>
      edge.finish.val) same) ▸ native.finish.isLt
  have member : target ∈ (rowIndexed fineRealized caps capFamily).triangulation.boundary :=
    PreparedCapAt.shared_edge_mem
      (path := row.geometry.retainedPath)
      (polygon := row.geometry.polygon)
      (collar := row.geometry.collar) (caps.get hole) capFace capSide firstBound lastBound
  have order := PreparedCapAt.boundary_reordering
    (path := row.geometry.retainedPath)
    (polygon := row.geometry.polygon)
    (collar := row.geometry.collar) (caps.get hole) boundary
  obtain ⟨forward, before, turned⟩ := Map.mem_map.mp ((Stokes.EdgeReordering.mem_iff order target).mp member)
  obtain ⟨original, inHole, projected⟩ := Map.mem_map.mp ((Reverse.mem_reverse _).mp before)
  let allHoles := fun index : Fin prepared.faces.holes.length =>
    (caps.boundaries.get index).indexedEdges fineRealized.identified
  have retained : original ∈ caps.boundaries.indexedEdges fineRealized.identified :=
    mem_flatten_of_mem ((OfFn.Basic.mem_ofFn (function := allHoles)).mpr ⟨hole, rfl⟩) inHole
  have originalBoundary : original ∈ attached.assembly.triangulation.boundary :=
    (Stokes.EdgeReordering.mem_iff (attached.boundary.boundary_reordering caps.boundaries) original).mpr
      (Membership.mem_append.mpr (.inl retained))
  have equality : VertexSewing.OrientedEdge.map embed original.reverse =
      VertexSewing.OrientedEdge.map embed native :=
    (VertexSewing.OrientedEdge.map_reverse embed original).trans
      ((congrArg Stokes.OrientedEdge.reverse projected).trans (turned.trans same.symm))
  have embedding : Function.Injective embed := fun _ _ equal =>
    Fin.ext (congrArg (fun vertex : Fin (fineRealized.vertices.count + caps.counts.total) => vertex.val) equal)
  have nativeRead := VertexSewing.OrientedEdge.map_injective embed embedding equality
  exact attached.assembly.boundary_reverse_not_occurs coordinates original originalBoundary
    ((Stokes.triangleEdgeOccurrences_mem_iff attached.assembly.triangulation.faces original.reverse).mpr
      ⟨source, sourceSide, nativeRead.symm⟩)

end LiftedMeshes.VertexPreparation.Collars.Caps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
