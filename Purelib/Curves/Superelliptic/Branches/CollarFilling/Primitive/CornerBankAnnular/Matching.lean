module

import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.AnnularContact.Matching
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.AnnularContact.Row
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBank
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBankAnnular.Cancel
import Purelib.Data.Fin.Cyclic.Successor

/-! # Mismatch bound for every native contact with an annular source -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Topology.Mesh.IndexedQuadrilaterals.CyclicOuterRefinement (SidePosition)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceContact SourceEdge)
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

/-- Transfer the cyclic corner ordering from either side of a contact to the chosen source edge. -/
private theorem cyclic_of_chosen {faceCount : Nat} {left right source : SourceEdge faceCount}
    (leftOrder : left.last = cyclicSuccessor (Nat.zero_lt_succ 2) left.first)
    (rightOrder : right.last = cyclicSuccessor (Nat.zero_lt_succ 2) right.first)
    (chosen : left = source ∨ right = source) :
    source.last = cyclicSuccessor (Nat.zero_lt_succ 2) source.first := by
  cases chosen with
  | inl first => cases first; exact leftOrder
  | inr last => cases last; exact rightOrder

/-- Rewrite the common right endpoint of an equality disjunction. -/
private theorem or_eq_trans_symm {α : Type} {a b c d : α} (h : a = c ∨ b = c) (e : d = c) :
    a = d ∨ b = d :=
  h.elim (fun h1 => .inl (h1.trans e.symm)) (fun h2 => .inr (h2.trans e.symm))

/-- Pointwise contact readbacks transfer the row threshold through each original annular position. -/
private theorem mismatch_lt_of_paid_position {count interior : Nat}
    (actual target : Fraction.Rational) (targetPositive : 0 < target)
    (inner radial diagonal : Fin count → Fraction.Rational)
    (fan : Fin count → Fin interior → Fraction.Rational)
    (position : SidePosition count interior)
    (matched : SidePosition.rec (motive := fun _ => Prop)
      (fun _ _ => False)
      (fun index => actual = inner index)
      (fun index => actual = radial index)
      (fun index => actual = radial index)
      (fun index child => actual = fan index child)
      (fun index child => actual = fan index child)
      (fun index => actual = diagonal index)
      (fun index => actual = diagonal index) position)
    (payInner : ∀ index, inner index = 0)
    (payRadial : ∀ index, radial index < target)
    (payFan : ∀ index child, fan index child = 0)
    (payDiagonal : ∀ index, diagonal index = 0) : actual < target := by
  cases position with
  | outerBoundary _ _ => exact matched.elim
  | innerBoundary index => exact (matched.trans (payInner index)).trans_lt targetPositive
  | rowExit index | rowEntry index => exact matched.trans_lt (payRadial index)
  | fanExit index child | fanEntry index child => exact (matched.trans (payFan index child)).trans_lt targetPositive
  | diagonalFan index | diagonalSecond index => exact (matched.trans (payDiagonal index)).trans_lt targetPositive

attribute [local irreducible]
  PreparedCapAt.triangles PreparedCapAt.indexed
  PreparedCapAt.interior PreparedCapAt.annularIndex PreparedCapAt.annularSideSource
  PreparedCapAt.innerBoundaryContact PreparedCapAt.rowContact PreparedCapAt.fanContact
  PreparedCapAt.diagonalContact FaceQuery CornerBank SourceContact.mismatch

set_option cleanup.letToHave false in
/-- Closed statement that a native contact with an annular side reads its paid row or cancelling counterpart. -/
@[expose] public def contact_mismatch_lt_of_annular_valuesStatement : Prop :=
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
    (values : Fin cap.triangles.length → PrimitiveValues 3),
    fineExteriors.HoleBoundary neighbors hole →
    ∀ (actual : SourceContact cap.indexed.faces.get),
      actual.left.last = cyclicSuccessor (Nat.zero_lt_succ 2) actual.left.first →
      actual.right.last = cyclicSuccessor (Nat.zero_lt_succ 2) actual.right.first →
      ∀ (source : SourceEdge cap.triangles.length),
        (actual.left = source ∨ actual.right = source) →
        ∀ (row : Fin G.collar.count)
          (child : Fin (cap.interior + 2)),
          cap.decodeFace source.source = Sum.inl ⟨row, child⟩ →
          ∀ (target : Fraction.Rational),
            0 < target →
            (∀ index : Fin G.collar.count,
              (PreparedCapAt.rowContact G cap index).mismatch values < target) →
            AnnularContactsCancel G cap values →
            actual.mismatch values < target

set_option cleanup.letToHave false in
/-- A native contact with an annular side reads its exact paid row or cancelling counterpart. -/
public theorem contact_mismatch_lt_of_annular_values : contact_mismatch_lt_of_annular_valuesStatement :=
  fun {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _}
    G {_} cap values fineBoundary actual leftOrder rightOrder
    source chosen row child decoded target positiveTarget rowPaid cancel =>
    have positive :=
      G.polygon.joinedReadings_pos.trans_eq G.collar.count_eq.symm
    let found := PreparedCapAt.locateAnnularSide G cap positive source row child decoded
      (cyclic_of_chosen leftOrder rightOrder chosen)
    have located := or_eq_trans_symm chosen found.property
    mismatch_lt_of_paid_position (actual.mismatch values) target positiveTarget
      (fun index =>
        let ordinal := Fin.cast G.collar.count_eq index
        let owner := prepareInnerBoundarySource G cap ordinal
        (PreparedCapAt.innerBoundaryContact G cap ordinal owner).mismatch values)
      (fun index => (PreparedCapAt.rowContact G cap index).mismatch values)
      (fun index => (PreparedCapAt.diagonalContact G cap index).mismatch values)
      (fun index child => (PreparedCapAt.fanContact G cap index child).mismatch values)
      found.val
      (PreparedCapAt.annularSide_mismatch_eq G cap fineBoundary positive actual leftOrder rightOrder
        values found.val located)
      cancel.1 rowPaid cancel.2.1 cancel.2.2

attribute [local irreducible] AnnularContactsCancel

set_option cleanup.letToHave false in
/-- Closed statement that every actual native cap contact with an annular source meets the retained row target. -/
@[expose] public def contact_mismatch_lt_of_annularStatement : Prop :=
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
    (bank : CornerBank G cap) (primitive : DensePrimitive model.polynomial overlaps.cap.box),
    fineExteriors.HoleBoundary neighbors hole →
    ∀ (actual : SourceContact cap.indexed.faces.get),
      actual.left.last = cyclicSuccessor (Nat.zero_lt_succ 2) actual.left.first →
      actual.right.last = cyclicSuccessor (Nat.zero_lt_succ 2) actual.right.first →
      ∀ (source : SourceEdge cap.triangles.length),
        (actual.left = source ∨ actual.right = source) →
        ∀ (row : Fin G.collar.count)
          (child : Fin (cap.interior + 2)),
          cap.decodeFace source.source = Sum.inl ⟨row, child⟩ →
          ∀ (sampleStage : Nat) (target : Fraction.Rational),
            0 < target →
            (∀ index : Fin G.collar.count,
              (PreparedCapAt.rowContact G cap index).mismatch
                (cornerValuesAt G cap primitive (queries G cap bank) sampleStage) < target) →
            actual.mismatch (cornerValuesAt G cap primitive (queries G cap bank) sampleStage) < target

set_option cleanup.letToHave false in
/-- Every actual native cap contact with an annular source meets the retained row target.

The original side decoder identifies the same ordered face and corners.
An internal fan, diagonal, or inward filling seam cancels at the same
observation stage. The remaining spokes use the paid bounds of their
original rows in the same stored cap corner table.
-/
public theorem contact_mismatch_lt_of_annular : contact_mismatch_lt_of_annularStatement :=
  fun {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _}
    G {_} cap {_ _ _ model} bank primitive fineBoundary actual leftOrder rightOrder
    source chosen row child decoded sampleStage target positiveTarget rowPaid =>
    contact_mismatch_lt_of_annular_values G cap
      (cornerValuesAt G cap primitive (queries G cap bank) sampleStage)
      fineBoundary actual leftOrder rightOrder source chosen row child decoded target positiveTarget rowPaid
      (primitive_annular_contacts_cancel G cap (model := model) bank primitive sampleStage)

end FaceQuery.CornerBank
end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
