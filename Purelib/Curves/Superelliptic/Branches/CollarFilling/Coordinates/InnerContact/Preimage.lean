module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.InnerContact.Edge
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.FacePositions
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Preparation.LabelInjectivity
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Refinement.Edges
import Purelib.Topology.Surface.Sewing.VertexSewing

/-! # Original signed filling contacts of decoded cap occurrences -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial.Dense.Gaussian
open Purelib.RootIsolation
open Purelib.Topology.Mesh.IndexedQuadrilaterals (innerIndex retainVertex)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open SewnPrimitiveContacts (SourceEdge SourceContact)
open Framed (ChartDomains)
open PuncturedFaces

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.PreparedCapAt

/-- Closed statement that a decoded original inner face recovers the same signed cap occurrence. -/
@[expose] public def EmbedInnerSourceOfDecodeStatement : Prop :=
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
    {requested : Fraction.Rational} {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}
    {fineIdentified : fineSewing.Vertices fineVertices} {blockCount : Nat} {blockSizes : Nat → Nat}
    {blockTotal : Nat} {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
    (G : SeparatedBalancedPreparation cycle overlaps requested)
    {blockSize_eq : G.collar.count = blockSizes block.val}
    (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (edge : SourceEdge cap.triangles.length)
    (face : Fin (G.collar.count - 3 + 1))
    (_reading : cap.decodeFace edge.source = Sum.inr face),
    embedInnerSource G cap ⟨face, edge.first, edge.last⟩ = edge

set_option cleanup.letToHave false in
/-- Recover the same signed cap occurrence from its decoded original inner face and ordered corners. -/
public theorem embedInnerSource_of_decode : EmbedInnerSourceOfDecodeStatement := by
  intro sheets DegreeShape curve neighborhoods higher original domains faces frames edges cells refined
    exteriors neighbors hole sewing vertices identified boundary continuations lifted base common fine
    fineExteriors fineSewing fineVertices cycle start requested square overlaps fineIdentified
    blockCount blockSizes blockTotal blockTotal_eq block G blockSize_eq cap edge face reading
  have original := cap.innerAppend_of_decode edge.source face reading
  have placed := cap.innerAppend_of_decode (cap.innerFaceIndex face) face (cap.decodeFace_innerFaceIndex face)
  have atIndex := placed.trans original.symm
  exact congrArg (fun index => SourceEdge.mk index edge.first edge.last) atIndex

/-- Injective successive vertex maps reflect an opposite pair of directed edges. -/
private theorem opposite_of_map {n k m : Nat} (place : Fin n → Fin k) (label : Fin k → Fin m)
    (placeInjective : Function.Injective place) (labelInjective : Function.Injective label)
    (left right : Stokes.OrientedEdge n)
    (opposite : VertexSewing.OrientedEdge.map label (VertexSewing.OrientedEdge.map place right) =
      (VertexSewing.OrientedEdge.map label (VertexSewing.OrientedEdge.map place left)).reverse) :
    right = left.reverse := by
  have reversed := (congrArg (VertexSewing.OrientedEdge.map label)
    (VertexSewing.OrientedEdge.map_reverse place left)).trans
    (VertexSewing.OrientedEdge.map_reverse label (VertexSewing.OrientedEdge.map place left))
  exact VertexSewing.OrientedEdge.map_injective place placeInjective
    (VertexSewing.OrientedEdge.map_injective label labelInjective (opposite.trans reversed.symm))

/-- Closed statement that decoded original inner filling sides of a cap contact are opposite. -/
@[expose] public def InnerContactOppositeOfDecodeStatement : Prop :=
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
    {requested : Fraction.Rational} {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}
    {fineIdentified : fineSewing.Vertices fineVertices} {blockCount : Nat} {blockSizes : Nat → Nat}
    {blockTotal : Nat} {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
    (G : SeparatedBalancedPreparation cycle overlaps requested)
    {blockSize_eq : G.collar.count = blockSizes block.val}
    (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (_boundary : fineExteriors.HoleBoundary neighbors hole)
    (actual : SourceContact cap.indexed.faces)
    (leftFace rightFace : Fin (G.collar.count - 3 + 1))
    (_first : cap.decodeFace actual.left.source = Sum.inr leftFace)
    (_last : cap.decodeFace actual.right.source = Sum.inr rightFace),
    let faces := cap.subdivisionTail.fillingTail.inner.2.val.1.val.faces
    let left : SourceEdge (G.collar.count - 3 + 1) :=
      ⟨leftFace, actual.left.first, actual.left.last⟩
    let right : SourceEdge (G.collar.count - 3 + 1) :=
      ⟨rightFace, actual.right.first, actual.right.last⟩
    right.project faces = (left.project faces).reverse

set_option cleanup.letToHave false in
/-- The original filling sides at both decoded indices are opposite.

The two original cap sides retain their ordered corners. Injective
placement reflects their opposite-edge proof into the filling table. -/
public theorem innerContact_opposite_of_decode : InnerContactOppositeOfDecodeStatement := by
  intro sheets DegreeShape curve neighborhoods higher original domains faces frames edges cells refined
    exteriors neighbors hole sewing vertices identified coarseBoundary continuations lifted base common fine
    fineExteriors fineSewing fineVertices cycle start requested square overlaps fineIdentified
    blockCount blockSizes blockTotal blockTotal_eq block G blockSize_eq cap boundary actual leftFace
    rightFace first last
  let polygon := G.polygon
  let collar := G.collar
  let filling := cap.subdivisionTail.fillingTail.inner.2.val.1.val
  let place (vertex : Fin polygon.joinedReadings.length) :=
    retainVertex cap.interior (innerIndex (Fin.cast collar.count_eq.symm vertex))
  let left : SourceEdge (collar.count - 3 + 1) := ⟨leftFace, actual.left.first, actual.left.last⟩
  let right : SourceEdge (collar.count - 3 + 1) := ⟨rightFace, actual.right.first, actual.right.last⟩
  let projection (edge : SourceEdge cap.triangles.length) := edge.project cap.indexed.faces
  let image (edge : Stokes.OrientedEdge polygon.joinedReadings.length) :=
    VertexSewing.OrientedEdge.map cap.labels (VertexSewing.OrientedEdge.map place edge)
  have read (edge : SourceEdge cap.triangles.length) (face : Fin (collar.count - 3 + 1))
      (decoded : cap.decodeFace edge.source = Sum.inr face) :
      projection edge = image ((SourceEdge.mk face edge.first edge.last).project filling.faces) :=
    (congrArg projection (embedInnerSource_of_decode G cap edge face decoded)).symm.trans
      (embedInnerSource_project G cap ⟨face, edge.first, edge.last⟩)
  have firstRead := read actual.left leftFace first
  have lastRead := read actual.right rightFace last
  have mapped : image (right.project filling.faces) = (image (left.project filling.faces)).reverse :=
    lastRead.symm.trans (actual.opposite.trans (congrArg Stokes.OrientedEdge.reverse firstRead))
  exact opposite_of_map place cap.labels (InnerFilling.inner_labels_injective polygon collar cap.interior)
    (cap.labels_injective boundary) (left.project filling.faces) (right.project filling.faces) mapped

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.PreparedCapAt
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
