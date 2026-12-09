module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.AnnularContact.InnerBoundary
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.AnnularContact.InsideRow
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBank
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBank.InnerBoundary
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBank.InsideRow
import Purelib.Data.Gaussian.Norm.Basic

/-! # Cancellation of non-spoke contacts on original annular faces -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_zero)
open Purelib.Topology.Polygon.Stokes (OrientedTriangle)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceContact)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian
open Primitive.Certificate (DensePrimitive)
open Purelib.RootIsolation
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Framed (ChartDomains)

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation

namespace FaceQuery.CornerBank

/-- A zero sum of the two source increments gives zero contact mismatch. -/
private theorem mismatch_eq_zero {vertexCount faceCount : Nat}
    {faces : Fin faceCount → OrientedTriangle vertexCount}
    (contact : SourceContact faces) (values : Fin faceCount → PrimitiveValues 3)
    (zero : contact.left.increment values + contact.right.increment values = 0) :
    contact.mismatch values = 0 :=
  (congrArg normSq zero).trans normSq_zero

attribute [local irreducible]
  PreparedCapAt.triangles PreparedCapAt.indexed
  PreparedCapAt.interior PreparedCapAt.annularIndex
  PreparedCapAt.innerBoundaryContact PreparedCapAt.fanContact
  PreparedCapAt.diagonalContact FaceQuery CornerBank SourceContact.mismatch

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

/-- The three types of non-spoke contact cancel on the original annular faces.

The inner boundary, each internal fan side, and the original diagonal
read their two signed increments in the same supplied native corner table.
-/
@[expose] public def AnnularContactsCancel
    (G : SeparatedBalancedPreparation cycle overlaps requested)
      {blockSize_eq : G.collar.count = blockSizes block.val}
      (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
        blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (values : Fin cap.triangles.length → PrimitiveValues 3) : Prop :=
  (∀ index : Fin G.collar.count,
    let ordinal := Fin.cast G.collar.count_eq index
    let owner := prepareInnerBoundarySource G cap ordinal
    (PreparedCapAt.innerBoundaryContact G cap ordinal owner).mismatch values = 0) ∧
  (∀ (index : Fin G.collar.count) (child : Fin cap.interior),
    (PreparedCapAt.fanContact G cap index child).mismatch values = 0) ∧
  (∀ index : Fin G.collar.count,
    (PreparedCapAt.diagonalContact G cap index).mismatch values = 0)

set_option cleanup.letToHave false in
/-- Closed statement that the three non-spoke contacts cancel in the original branch primitive's corner table. -/
@[expose] public def primitive_annular_contacts_cancelStatement : Prop :=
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
    {coefficients : GaussianVector curve.differentialDimension}
    {rows : curve.RowPolynomials coefficients} {stage : Nat}
    {model : rows.BranchPolynomial overlaps.cap.center.coordinate stage}
    (bank : CornerBank G cap) (primitive : DensePrimitive model.polynomial overlaps.cap.box)
    (sampleStage : Nat),
    AnnularContactsCancel G cap (cornerValuesAt G cap primitive (queries G cap bank) sampleStage)

set_option cleanup.letToHave false in
/-- The three non-spoke contacts cancel in the original branch primitive's corner table. -/
public theorem primitive_annular_contacts_cancel : primitive_annular_contacts_cancelStatement :=
  fun {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _}
    G {_} cap {_ _ _ model} bank primitive sampleStage =>
    let values := cornerValuesAt G cap primitive (queries G cap bank) sampleStage
    ⟨fun index =>
        let ordinal := Fin.cast G.collar.count_eq index
        let owner := prepareInnerBoundarySource G cap ordinal
        mismatch_eq_zero (PreparedCapAt.innerBoundaryContact G cap ordinal owner) values
          (innerBoundaryContact_cancel G cap (model := model) bank primitive ordinal owner sampleStage),
      fun index child =>
        mismatch_eq_zero (PreparedCapAt.fanContact G cap index child) values
          (fanContact_cancel G cap (model := model) bank primitive index child sampleStage),
      fun index =>
        mismatch_eq_zero (PreparedCapAt.diagonalContact G cap index) values
          (diagonalContact_cancel G cap (model := model) bank primitive index sampleStage)⟩

end FaceQuery.CornerBank
end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
