module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.FacePositions.Indices
import Purelib.Curves.Superelliptic.Branches.CollarFilling.OuterWall.Host
public import Purelib.Curves.Superelliptic.Branches.OuterWall.FanChild
import Purelib.Curves.Superelliptic.Branches.MeshCoords.SourceEdges
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.Labels.Shared

/-! # The native projected ordinary host opposite an original cap fan side -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.RootIsolation
open Framed (ChartDomains)

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.PreparedCapAt

open BoundaryCurve
open Purelib.Data.Fin.Product
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open Exteriors.Sewing.Vertices.Meshes (Incidence)
open ParameterPath.SpatialRefinement (FineWords)

set_option cleanup.letToHave false in
/-- Closed statement that the original cap side is the lifted reversal of the same original native ordinary host. -/
@[expose] def fan_outer_native_oppositeStatement : Prop :=
  ∀ {sheets : Nat} {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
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
    {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square} {requested : Fraction.Rational}
    {fineIdentified : fineSewing.Vertices fineVertices} {blockCount : Nat} {blockSizes : Nat → Nat}
    {blockTotal : Nat} {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
    (geometry : SeparatedBalancedPreparation cycle overlaps requested)
    {blockSize_eq : geometry.collar.count = blockSizes block.val}
    (cap : PreparedCap geometry common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    {meshes : fineIdentified.Meshes} (assembly : Incidence meshes),
    CellMeshes.Refinement.Retains refined fine →
    ∀ (index : Fin geometry.collar.count) (fan : Fin (cap.interior + 1)),
    let polygon := geometry.polygon
    let collar := geometry.collar
    let outer := cap.subdivisionTail
    let entry := OuterSubdivision.fanEntry polygon collar cap.stages.interior outer.indexed index fan
    let native := entry.hostSource outer.spatial outer.words assembly
    (cap.indexed.faces (cap.annularIndex index fan.castSucc)).edge 0 =
      VertexSewing.OrientedEdge.map (Fin.castAdd blockTotal)
        (native.project assembly.triangulation.faces).reverse

set_option cleanup.letToHave false in
/-- The original cap side is the lifted reversal of the same original native ordinary host.

Both projected sides retain the actual fine cell identification, the
original host occurrence, and the two positive cap corners.
-/
theorem fan_outer_native_opposite : fan_outer_native_oppositeStatement :=
  fun {_sheets _DegreeShape _curve _neighborhoods _higher _original _domains _faces _frames _edges _cells _refined
      _exteriors _neighbors _hole _sewing _vertices _identified boundary _continuations _lifted _base _common fine
      _fineExteriors _fineSewing fineVertices _cycle _start _square overlaps requested fineIdentified _blockCount
      _blockSizes blockTotal _blockTotal_eq _block} geometry {_blockSize_eq} cap {_meshes} assembly retains index
      fan =>
    let polygon := geometry.polygon
    let outer := cap.subdivisionTail
    let entry := OuterSubdivision.fanEntry polygon geometry.collar cap.stages.interior
      outer.indexed index fan
    have embedded : polygon.Embedded :=
      let property (separated : ParameterPath.Separation overlaps requested) : Prop :=
        ∀ candidate : ParameterPath.Polygon separated.path, candidate.Embedded
      have original : property geometry.separation := fun candidate => geometry.separation.embedded candidate
      (Eq.mp (congrArg property geometry.separation_eq) original) polygon
    let spatial := outer.spatial
    let words := outer.words
    let selected := words.get (BoundaryCurve.row polygon entry.parent.index)
    let position := Fin.cast selected.hosts_count.symm
      (Fin.cast (FineWords.spatial_count words).symm (entry.spatialIndex spatial))
    let host := selected.hosts.get position
    let cell := (boundary.occurrence selected.source.position).face
    let read := fineIdentified.cellMap cell
    let embed : Fin fineVertices.count → Fin (fineVertices.count + blockTotal) := Fin.castAdd blockTotal
    have fanSide := PreparedCapAt.fan_outer_side cap retains embedded index fan
    have nativeSide := CellMeshes.Refinement.Coordinates.sourceOfHost_project fine assembly cell host
    have lift := congrArg₂ Stokes.OrientedEdge.mk
      (cap.labelLift_shared (read host.edge.finish)) (cap.labelLift_shared (read host.edge.start))
    have reversed := congrArg
      (fun side : Stokes.OrientedEdge fineVertices.count => VertexSewing.OrientedEdge.map embed side.reverse)
      nativeSide
    fanSide.trans (lift.trans reversed.symm)

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.PreparedCapAt

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end
