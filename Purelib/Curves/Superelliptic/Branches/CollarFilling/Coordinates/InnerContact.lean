module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.InnerContact.Edge
import Purelib.Topology.Surface.Sewing.VertexSewing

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
open SewnPrimitiveContacts (SourceContact)
open Framed (ChartDomains)
open PuncturedFaces

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.PreparedCapAt

/-- Two successive vertex maps preserve the reversal of the displayed raw edges. -/
private theorem map_opposite {n k m : Nat} (place : Fin n → Fin k) (label : Fin k → Fin m)
    {first last : Stokes.OrientedEdge n} (opposite : last = first.reverse) :
    VertexSewing.OrientedEdge.map label (VertexSewing.OrientedEdge.map place last) =
      (VertexSewing.OrientedEdge.map label (VertexSewing.OrientedEdge.map place first)).reverse :=
  (congrArg (fun edge => VertexSewing.OrientedEdge.map label (VertexSewing.OrientedEdge.map place edge))
    opposite).trans (rfl)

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

/-- Closed statement that embedded inner filling sides project to opposite directed edges of the same cap. -/
@[expose] public def EmbedInnerContactOppositeStatement : Prop :=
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
    (contact : SourceContact cap.subdivisionTail.fillingTail.inner.2.val.1.val.faces),
    (embedInnerSource G cap contact.right).project cap.indexed.faces =
      ((embedInnerSource G cap contact.left).project cap.indexed.faces).reverse

set_option cleanup.letToHave false in
/-- The embedded inner filling sides project to opposite directed edges of the same cap. -/
public theorem embedInnerContact_opposite : EmbedInnerContactOppositeStatement := by
  intro sheets DegreeShape curve neighborhoods higher original domains faces frames edges cells refined
    exteriors neighbors hole sewing vertices identified boundary continuations lifted base common fine
    fineExteriors fineSewing fineVertices cycle start requested square overlaps fineIdentified
    blockCount blockSizes blockTotal blockTotal_eq block G blockSize_eq cap contact
  let polygon := G.polygon
  let collar := G.collar
  let filling := cap.subdivisionTail.fillingTail.inner.2
  let place (vertex : Fin polygon.joinedReadings.length) :=
    retainVertex cap.interior (innerIndex (Fin.cast collar.count_eq.symm vertex))
  let map (edge : Stokes.OrientedEdge polygon.joinedReadings.length) :=
    VertexSewing.OrientedEdge.map cap.labels (VertexSewing.OrientedEdge.map place edge)
  let left := embedInnerSource G cap contact.left
  let right := embedInnerSource G cap contact.right
  have first : left.project cap.indexed.faces = map (contact.left.project filling.val.1.val.faces) :=
    embedInnerSource_project G cap contact.left
  have last : right.project cap.indexed.faces = map (contact.right.project filling.val.1.val.faces) :=
    embedInnerSource_project G cap contact.right
  have opposite : map (contact.right.project filling.val.1.val.faces) =
      (map (contact.left.project filling.val.1.val.faces)).reverse :=
    map_opposite place cap.labels contact.opposite
  exact last.trans (opposite.trans (congrArg Stokes.OrientedEdge.reverse first.symm))

set_option cleanup.letToHave false in
/-- Embed both original directed filling occurrences as an opposite contact in its own cap. -/
@[expose] public def embedInnerContact
    (G : SeparatedBalancedPreparation cycle overlaps requested)
      {blockSize_eq : G.collar.count = blockSizes block.val}
      (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
        blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (contact : SourceContact cap.subdivisionTail.fillingTail.inner.2.val.1.val.faces) :
    SourceContact cap.indexed.faces :=
  ⟨embedInnerSource G cap contact.left, embedInnerSource G cap contact.right,
    embedInnerContact_opposite G cap contact⟩

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.PreparedCapAt
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
