module

import Purelib.Curves.Superelliptic.Branches.CollarFilling.Origin
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.FacePositions.Indices
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Preparation.Images
public import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts
public import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces

/-! # Native signed contacts in the retained inner filling -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial.Dense.Gaussian
open Purelib.RootIsolation
open Purelib.Topology.Mesh.IndexedQuadrilaterals (innerIndex retainVertex)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open SewnPrimitiveContacts (SourceEdge)
open SewnPrimitiveFaces (corner corner_map)
open Framed (ChartDomains)
open PuncturedFaces

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.PreparedCapAt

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
  {requested : Fraction.Rational} {square : Purelib.Geometry.Rational.Box}
  {overlaps : BranchOverlaps cycle start square} {fineIdentified : fineSewing.Vertices fineVertices}
  {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
  {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}

/-- Embed a bounded inner source with its original filling face and ordered corners. -/
@[expose] public def embedInnerSource
    (G : SeparatedBalancedPreparation cycle overlaps requested)
      {blockSize_eq : G.collar.count = blockSizes block.val}
      (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
        blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (source : SourceEdge (G.collar.count - 3 + 1)) :
    SourceEdge cap.triangles.length :=
  ⟨cap.innerFaceIndex source.source, source.first, source.last⟩

/-- Closed statement that an embedded inner source uses both original corners under the retained vertex map. -/
@[expose] public def EmbedInnerSourceProjectStatement : Prop :=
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
    {requested : Fraction.Rational} {square : Purelib.Geometry.Rational.Box}
    {overlaps : BranchOverlaps cycle start square} {fineIdentified : fineSewing.Vertices fineVertices}
    {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
    {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
    (G : SeparatedBalancedPreparation cycle overlaps requested)
    {blockSize_eq : G.collar.count = blockSizes block.val}
    (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (source : SourceEdge (G.collar.count - 3 + 1)),
    let polygon := G.polygon
    let collar := G.collar
    let filling := cap.subdivisionTail.fillingTail.inner.2
    let place (vertex : Fin polygon.joinedReadings.length) :=
      retainVertex cap.interior (innerIndex (Fin.cast collar.count_eq.symm vertex))
    (embedInnerSource G cap source).project cap.indexed.faces =
      VertexSewing.OrientedEdge.map cap.labels
        (VertexSewing.OrientedEdge.map place (source.project filling.val.1.val.faces))

set_option cleanup.letToHave false in
/-- The embedded source uses both original corners under the same retained vertex map. -/
public theorem embedInnerSource_project : EmbedInnerSourceProjectStatement := by
  intro sheets DegreeShape curve neighborhoods higher original domains faces frames edges cells refined
    exteriors neighbors hole sewing vertices identified boundary continuations lifted base common fine
    fineExteriors fineSewing fineVertices cycle start requested square overlaps fineIdentified
    blockCount blockSizes blockTotal blockTotal_eq block G blockSize_eq cap source
  let polygon := G.polygon
  let collar := G.collar
  let filling := cap.subdivisionTail.fillingTail.inner.2
  let place (vertex : Fin polygon.joinedReadings.length) :=
    retainVertex cap.interior (innerIndex (Fin.cast collar.count_eq.symm vertex))
  let raw := filling.val.1.val.faces source.source
  let mapped := VertexSewing.OrientedTriangle.map place raw
  have read := cap.indexed_inner_face source.source
  let project (face : Stokes.OrientedTriangle (fineVertices.count + blockTotal)) :=
    (⟨corner face source.first, corner face source.last⟩ : Stokes.OrientedEdge (fineVertices.count + blockTotal))
  have endpoints := congrArg₂ Stokes.OrientedEdge.mk
    ((corner_map cap.labels mapped source.first).trans
      (congrArg cap.labels (corner_map place raw source.first)))
    ((corner_map cap.labels mapped source.last).trans
      (congrArg cap.labels (corner_map place raw source.last)))
  exact (congrArg project read).trans endpoints

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.PreparedCapAt
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
