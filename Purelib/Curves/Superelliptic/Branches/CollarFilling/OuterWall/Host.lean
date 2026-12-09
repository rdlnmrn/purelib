module

import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.FacePositions
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.FacePositions.Indices
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.Labels
public import Purelib.Curves.Superelliptic.Branches.BoundarySubdivision.Coordinates
public import Purelib.Curves.Superelliptic.Branches.ParameterPath.Refinement.Occurrences
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.AnnularVertices
import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Faces.Sewing
import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Faces.Labels
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.Labels.Shared
import Purelib.Topology.Polygon.Stokes
import Purelib.Data.Fin.Product.Code

/-! # The original fine host of an annular outer side -/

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
open ParameterPath.SpatialRefinement (FineWords)

/-- Side zero of the original bounded cap fan reads the reversed saved fine host.

The cap and its original refinement select one native child and the same
signed host occurrence. Its two endpoints retain the finer cell's
existing identification and the cap's retained label lift.
-/
@[expose] def FanOuterSide : Prop :=
  ∀
    {sheets : Nat}
    {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
    {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
    {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
    {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
    {refined : CellMeshes.Refinement cells}
    {exteriors : CellMeshes.Refinement.Exteriors refined}
    {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
    {sewing : exteriors.Sewing} {vertices : CellMeshes.Refinement.VertexBank refined}
    {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
    {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}
    {common : Nat} {fine : CellMeshes.Refinement cells (cells.depth + common)}
    {fineExteriors : CellMeshes.Refinement.Exteriors fine}
    {fineSewing : fineExteriors.Sewing}
    {fineVertices : CellMeshes.Refinement.VertexBank fine}
    {cycle : lifted.Cycle base} {start : Nat}
    {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}
    {budget : Fraction.Rational} {path : ParameterPath overlaps budget}
    {polygon : Polygon path} {directions : polygon.CornerDirections} {collar : Collar polygon directions}
    {fineIdentified : fineSewing.Vertices fineVertices}
    {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
    {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
    {blockSize_eq : collar.count = blockSizes block.val}
    (cap : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (_retains : CellMeshes.Refinement.Retains refined fine) (_embedded : polygon.Embedded)
    (index : Fin collar.count) (fan : Fin (cap.interior + 1)),
    let outer := cap.subdivisionTail
    let entry := OuterSubdivision.entryAtCode polygon collar.count collar.count_eq
      (cap.interior + 1) cap.stages.interior.property
      outer.indexed.val outer.indexed.property (Code.encode index fan.rev)
    let spatial := outer.spatial
    let words := outer.words
    let selected := words.get (BoundaryCurve.row polygon entry.parent.index)
    let position := Fin.cast selected.hosts_count.symm
      (Fin.cast (FineWords.spatial_count words).symm (entry.spatialIndex spatial))
    let host := selected.hosts.get position
    let commonLabel := fineIdentified.cellMap (boundary.occurrence selected.source.position).face
    let label := fun endpoint : Fin fineVertices.count => cap.labelLift (Fin.castAdd collar.count endpoint)
    (cap.indexed.faces (cap.annularIndex index fan.castSucc)).edge 0 =
      ⟨label (commonLabel host.edge.finish), label (commonLabel host.edge.start)⟩

/-- Project the original cap fan and its signed clock-independent outer side. -/
theorem fan_outer_side : FanOuterSide := by
  intro sheets DegreeShape curve neighborhoods higher original domains faces frames edges cells refined exteriors
    neighbors hole sewing vertices identified boundary continuations lifted base common fine fineExteriors fineSewing
    fineVertices cycle start square overlaps budget path polygon directions collar fineIdentified blockCount blockSizes
    blockTotal blockTotal_eq block blockSize_eq cap retains embedded index fan
  let outer := cap.subdivisionTail
  let entry := OuterSubdivision.entryAtCode polygon collar.count collar.count_eq
    (cap.interior + 1) cap.stages.interior.property outer.indexed.val outer.indexed.property (Code.encode index fan.rev)
  let spatial := outer.spatial
  let words := outer.words
  let label := fun endpoint : Fin fineVertices.count => cap.labelLift (Fin.castAdd collar.count endpoint)
  have face := (cap.indexed_annular_face index fan.castSucc).trans (cap.fan_vertices retains embedded index fan)
  have side := congrArg (fun triangle => Stokes.OrientedTriangle.edge triangle 0) face
  have first := congrArg label (entry.commonEndpoint_eq spatial words fineIdentified true)
  have last := congrArg label (entry.commonEndpoint_eq spatial words fineIdentified false)
  exact side.trans (congrArg₂ Stokes.OrientedEdge.mk first last)

/-- Closed statement that a retained annular fan finishes at the common-bank start of its reversed host. -/
@[expose] def FanOuterFinishStatement : Prop :=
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
    (_retains : CellMeshes.Refinement.Retains refined fine)
    (index : Fin geometry.collar.count) (fan : Fin (cap.interior + 1)),
    let polygon := geometry.polygon
    let collar := geometry.collar
    let outer := cap.subdivisionTail
    let entry := OuterSubdivision.entryAtCode polygon collar.count collar.count_eq
      (cap.interior + 1) cap.stages.interior.property
      outer.indexed.val outer.indexed.property (Code.encode index fan.rev)
    ((cap.indexed.faces (cap.annularIndex index fan.castSucc)).edge 0).finish =
      Fin.castAdd blockTotal (entry.commonEndpoint outer.spatial outer.words fineIdentified false)

/-- The retained annular fan finishes at the common-bank start of its unchanged reversed host.

The original mapped face retains that lifted vertex in the shared prefix.
-/
theorem fan_outer_finish : FanOuterFinishStatement := by
  intro sheets DegreeShape curve neighborhoods higher original domains faces frames edges cells refined
    exteriors neighbors hole sewing vertices identified boundary continuations lifted base common fine
    fineExteriors fineSewing fineVertices cycle start square overlaps requested fineIdentified
    blockCount blockSizes blockTotal blockTotal_eq block geometry blockSize_eq cap retains index fan
    polygon collar outer entry
  have embedded : polygon.Embedded := by
    let property (separated : ParameterPath.Separation overlaps requested) : Prop :=
      ∀ candidate : ParameterPath.Polygon separated.path, candidate.Embedded
    have original : property geometry.separation := fun candidate => geometry.separation.embedded candidate
    exact (Eq.mp (congrArg property geometry.separation_eq) original) polygon
  let vertex := entry.commonEndpoint outer.spatial outer.words fineIdentified false
  have indexedFan := cap.indexed_annular_face index fan.castSucc
  have fanVertices := cap.fan_vertices retains embedded index fan
  exact (congrArg Stokes.OrientedTriangle.second (indexedFan.trans fanVertices)).trans
    (cap.labelLift_shared vertex)

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.PreparedCapAt

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end
