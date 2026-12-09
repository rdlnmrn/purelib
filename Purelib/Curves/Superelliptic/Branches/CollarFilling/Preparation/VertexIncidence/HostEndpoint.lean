module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.FacePositions
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Preparation
import Purelib.Data.Fin.Family.Prefix
public import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Partition
import Purelib.Topology.Polygon.Stokes.EdgeReordering
import Purelib.Data.List.Flatten
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Map
import Purelib.Data.List.Reverse

open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces
open Purelib.Polynomial.Dense.Gaussian

/-! # Original vertex labels of a retained branch cap -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Fin.Cyclic
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Riemann.Branches.ClearSheetContinuation
open Purelib.Topology.Polygon
open Purelib.Topology.Mesh
open Purelib.Topology.Mesh.IndexedQuadrilaterals
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Surface.Boundary
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement (Exteriors)

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

namespace ParameterPath.Polygon

open BoundaryCurve
open Purelib.Data.Fin.Product
open Purelib.Data.Fin (addCases addCases_left addCases_right addCases_split)
open Purelib.Geometry.Rational.Polygon.Collar
open ParameterPath.SpatialRefinement (FineWords)
open Purelib.Topology.Surface.Sewing.SewingTree
open Purelib.Topology.Surface.Sewing.PolygonSewing.PolygonStokes (BoundarySplit)

namespace Collar.SeparatedBalancedPreparation

open LiftedMeshes.VertexPreparation.Collars (LabelRow)

namespace PreparedCapAt

variable {sheets : Nat} {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
  {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges} {refined : CellMeshes.Refinement cells}
  {exteriors : CellMeshes.Refinement.Exteriors refined} {neighbors : faces.HoleNeighborBank}
  {hole : Fin faces.holes.length} {sewing : exteriors.Sewing} {vertices : CellMeshes.Refinement.VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}
  {common : Nat} {fine : CellMeshes.Refinement cells (cells.depth + common)}
  {fineExteriors : CellMeshes.Refinement.Exteriors fine} {fineSewing : fineExteriors.Sewing}
  {fineVertices : CellMeshes.Refinement.VertexBank fine} {cycle : lifted.Cycle base} {start : Nat}
  {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square} {budget : Fraction.Rational}
  {path : ParameterPath overlaps budget} {polygon : Polygon path} {directions : polygon.CornerDirections}
  {collar : Collar polygon directions} {fineIdentified : fineSewing.Vertices fineVertices} {blockCount : Nat}
  {blockSizes : Nat → Nat} {blockTotal : Nat} {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes}
  {block : Fin blockCount} {blockSize_eq : collar.count = blockSizes block.val}

/-- Each selected fine host endpoint belongs to the original finer hole perimeter.

The actual directed edge is selected in the cap's retained host bank.
The saved boundary reordering gives an occurrence in the same finer
hole word and retains its corresponding endpoint.
-/
theorem hostEndpoint_on_holeBoundary
    (cap : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (fineBoundary : fineExteriors.HoleBoundary neighbors hole)
    (entry : RefinedEntry polygon (common - path.sampling.depth) cap.subdivisionTail.saved) (finish : Bool) :
    let outer := cap.subdivisionTail
    ∃ edge, edge ∈ fineBoundary.indexedEdges fineIdentified ∧
      (if finish then edge.finish else edge.start) =
        entry.commonEndpoint outer.spatial outer.words fineIdentified finish := by
  intro outer
  let words := outer.words
  let result := outer.fillingTail.closureTail.labelledResult
  let labels := result.2.1
  let hostEdge := fun (source : Fin cycle.edges.length) (native : Fin words.count) =>
    let selected := words.get source
    let host := selected.hosts.get (Fin.cast selected.hosts_count.symm native)
    VertexSewing.OrientedEdge.map (fun vertex => Fin.castAdd collar.count
      (fineIdentified.cellMap (boundary.occurrence selected.source.position).face vertex)) host.edge
  let source := BoundaryCurve.row polygon entry.parent.index
  let native := Fin.cast (FineWords.spatial_count words).symm (entry.spatialIndex outer.spatial)
  let edge := hostEdge source native
  have inRow : edge ∈ List.ofFn (hostEdge source) :=
    List.OfFn.Basic.mem_ofFn.mpr ⟨native, rfl⟩
  have rowKnown : List.ofFn (hostEdge source) ∈ List.ofFn (fun i => List.ofFn (hostEdge i)) :=
    List.OfFn.Basic.mem_ofFn.mpr ⟨source, rfl⟩
  have occurs := Purelib.Data.List.mem_flatten_of_mem rowKnown inRow
  let lifted := VertexSewing.OrientedEdge.map labels.1.val edge.reverse
  have inOpposite := List.Map.mem_map_of_mem (f := Stokes.OrientedEdge.reverse)
    ((List.Reverse.mem_reverse _).mpr occurs)
  have stored := List.Map.mem_map_of_mem (f := VertexSewing.OrientedEdge.map labels.1.val) inOpposite
  have onCap : lifted ∈ cap.indexed.triangulation.boundary :=
    Eq.mpr (congrArg (fun word => lifted ∈ word) result.2.2.2.property.2.1) stored
  have onFine := (Stokes.EdgeReordering.mem_iff (cap.boundary_reordering fineBoundary) lifted).mp onCap
  obtain ⟨forward, forwardMember, turned⟩ := List.Map.mem_map.mp onFine
  obtain ⟨original, originalMember, mapped⟩ := List.Map.mem_map.mp ((List.Reverse.mem_reverse _).mp forwardMember)
  have signed := (congrArg Stokes.OrientedEdge.reverse mapped).trans turned
  have reverseRead := (congrArg Stokes.OrientedEdge.reverse signed).trans
    ((congrArg Stokes.OrientedEdge.reverse (VertexSewing.OrientedEdge.map_reverse labels.1.val edge)).trans
      (Stokes.OrientedEdge.reverse_reverse _))
  have read := (Stokes.OrientedEdge.reverse_reverse _).symm.trans reverseRead
  refine ⟨original, originalMember, ?_⟩
  let endpoint := entry.commonEndpoint outer.spatial words fineIdentified finish
  have endpoint_read := entry.commonEndpoint_eq outer.spatial words fineIdentified finish
  have shared (value : Fin fineVertices.count) :=
    LabelRow.lift_shared labels value
  cases finish
  · have local_read : edge.start = Fin.castAdd collar.count endpoint := by
      exact congrArg (Fin.castAdd collar.count) endpoint_read.symm
    have first := (congrArg Stokes.OrientedEdge.start read).trans
      ((congrArg labels.1.val local_read).trans (shared endpoint))
    change original.start = entry.commonEndpoint outer.spatial words fineIdentified false
    exact Fin.ext (congrArg (fun value : Fin (fineVertices.count + blockTotal) => value.val) first)
  · have local_read : edge.finish = Fin.castAdd collar.count endpoint := by
      exact congrArg (Fin.castAdd collar.count) endpoint_read.symm
    have last := (congrArg Stokes.OrientedEdge.finish read).trans
      ((congrArg labels.1.val local_read).trans (shared endpoint))
    change original.finish = entry.commonEndpoint outer.spatial words fineIdentified true
    exact Fin.ext (congrArg (fun value : Fin (fineVertices.count + blockTotal) => value.val) last)

end PreparedCapAt

end Collar.SeparatedBalancedPreparation

end ParameterPath.Polygon

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end
