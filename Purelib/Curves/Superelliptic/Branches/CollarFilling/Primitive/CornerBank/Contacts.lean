module

import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBankAnnular.Matching
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.AnnularContact.Row
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBankAnnular.Cancel
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBankInnerContact.Decoded
import Purelib.Data.Fin.Cyclic.Successor

/-! # Uniform native cap contact bound in the retained corner table -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Geometry.Rational (Box)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceContact SourceEdge)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian
open Primitive.Certificate (DensePrimitive)
open Purelib.RootIsolation
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Framed (ChartDomains)

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation

namespace FaceQuery.CornerBank

/-- Dispatch a pair of decoded cap face positions to either annular branch or the inner branch. -/
private theorem dispatch_decoded_pair {count childCount innerCount : Nat} {P : Prop}
    (left right : Sum (Fin.Family.Coordinate count (fun _ => childCount)) (Fin innerCount))
    (onLeft : ∀ (row : Fin count) (child : Fin childCount), left = Sum.inl ⟨row, child⟩ → P)
    (onRight : ∀ (row : Fin count) (child : Fin childCount), right = Sum.inl ⟨row, child⟩ → P)
    (onBoth : ∀ (firstFace lastFace : Fin innerCount),
      left = Sum.inr firstFace → right = Sum.inr lastFace → P) : P := by
  cases left with
  | inl atAnnulus =>
    cases atAnnulus with
    | mk row child => exact onLeft row child rfl
  | inr firstFace =>
    cases right with
    | inl atAnnulus =>
      cases atAnnulus with
      | mk row child => exact onRight row child rfl
    | inr lastFace => exact onBoth firstFace lastFace rfl rfl

set_option cleanup.letToHave false in
/-- Closed statement that each native contact reads its annular payment or cancelling inner counterpart. -/
@[expose] public def contact_mismatch_lt_of_valuesStatement : Prop :=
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
    {requested : Fraction.Rational} {square : Box} {overlaps : BranchOverlaps cycle start square}
    {fineIdentified : fineSewing.Vertices fineVertices} {blockCount : Nat} {blockSizes : Nat → Nat}
    {blockTotal : Nat} {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
    (G : SeparatedBalancedPreparation cycle overlaps requested)
    {blockSize_eq : G.collar.count = blockSizes block.val}
    (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (values : Fin cap.triangles.length → PrimitiveValues 3),
    fineExteriors.HoleBoundary neighbors hole →
    ∀ (actual : SourceContact cap.indexed.faces),
      actual.left.last = cyclicSuccessor (by decide) actual.left.first →
      actual.right.last = cyclicSuccessor (by decide) actual.right.first →
      ∀ (target : Fraction.Rational),
        0 < target →
        (∀ index : Fin G.collar.count,
          (PreparedCapAt.rowContact G cap index).mismatch values < target) →
        AnnularContactsCancel G cap values →
        (∀ leftFace rightFace : Fin (G.collar.count - 3 + 1),
          cap.decodeFace actual.left.source = Sum.inr leftFace →
          cap.decodeFace actual.right.source = Sum.inr rightFace →
          actual.mismatch values = 0) →
        actual.mismatch values < target

set_option cleanup.letToHave false in
/-- Each native contact reads its original annular payment or its cancelling inner counterpart. -/
public theorem contact_mismatch_lt_of_values : contact_mismatch_lt_of_valuesStatement := by
  intro _sheets _DegreeShape _curve _neighborhoods _higher _original _domains _faces _frames _edges _cells _refined
    _exteriors _neighbors _hole _sewing _vertices _identified _boundary _continuations _lifted _base _common _fine
    _fineExteriors _fineSewing _fineVertices _cycle _start _requested _square _overlaps _fineIdentified _blockCount
    _blockSizes _blockTotal _blockTotal_eq _block G _blockSize_eq cap values fineBoundary actual leftOrder rightOrder
    target positiveTarget rowPaid cancel innerZero
  exact dispatch_decoded_pair (cap.decodeFace actual.left.source) (cap.decodeFace actual.right.source)
    (fun row child first =>
      contact_mismatch_lt_of_annular_values G cap values fineBoundary
        actual leftOrder rightOrder actual.left (.inl rfl) row child first target positiveTarget rowPaid cancel)
    (fun row child last =>
      contact_mismatch_lt_of_annular_values G cap values fineBoundary
        actual leftOrder rightOrder actual.right (.inr rfl) row child last target positiveTarget rowPaid cancel)
    (fun firstFace lastFace first last =>
      (innerZero firstFace lastFace first last).trans_lt positiveTarget)

set_option cleanup.letToHave false in
/-- Closed statement that all positive contacts of one original cap meet the paid mismatch threshold. -/
@[expose] public def contact_mismatch_ltStatement : Prop :=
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
    {requested : Fraction.Rational} {square : Box} {overlaps : BranchOverlaps cycle start square}
    {fineIdentified : fineSewing.Vertices fineVertices} {blockCount : Nat} {blockSizes : Nat → Nat}
    {blockTotal : Nat} {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
    (G : SeparatedBalancedPreparation cycle overlaps requested)
    {blockSize_eq : G.collar.count = blockSizes block.val}
    (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    {coefficients : GaussianVector curve.differentialDimension}
    {rows : curve.RowPolynomials coefficients} {stage : Nat}
    {model : rows.BranchPolynomial overlaps.cap.center.coordinate stage}
    (bank : CornerBank G cap) (primitive : DensePrimitive model.polynomial overlaps.cap.box),
    fineExteriors.HoleBoundary neighbors hole →
    ∀ (actual : SourceContact cap.indexed.faces),
      actual.left.last = cyclicSuccessor (by decide) actual.left.first →
      actual.right.last = cyclicSuccessor (by decide) actual.right.first →
      ∀ (sampleStage : Nat) (target : Fraction.Rational),
        0 < target →
        (∀ index : Fin G.collar.count,
          (PreparedCapAt.rowContact G cap index).mismatch
            (cornerValuesAt G cap primitive (queries G cap bank) sampleStage) < target) →
        actual.mismatch (cornerValuesAt G cap primitive (queries G cap bank) sampleStage) < target

set_option cleanup.letToHave false in
/-- All positive contacts of one original cap meet the paid mismatch threshold.

Both source faces are decoded in the same retained triangulation. Pure
filling contacts cancel there; if either side is annular, its original
row or cancelled pair gives the bound in the same stored corner table.
-/
public theorem contact_mismatch_lt : contact_mismatch_ltStatement := by
  intro _sheets _DegreeShape _curve _neighborhoods _higher _original _domains _faces _frames _edges _cells _refined
    _exteriors _neighbors _hole _sewing _vertices _identified _boundary _continuations _lifted _base _common _fine
    _fineExteriors _fineSewing _fineVertices _cycle _start _requested _square _overlaps _fineIdentified _blockCount
    _blockSizes _blockTotal _blockTotal_eq _block G _blockSize_eq cap _coefficients _rows _stage model bank
    primitive fineBoundary actual leftOrder rightOrder sampleStage target positiveTarget rowPaid
  exact contact_mismatch_lt_of_values G cap (cornerValuesAt G cap primitive (queries G cap bank) sampleStage)
    fineBoundary actual leftOrder rightOrder target positiveTarget rowPaid
    (primitive_annular_contacts_cancel G cap (model := model) bank primitive sampleStage)
    (fun leftFace rightFace first last => innerContact_mismatch_zero_of_decode G cap (model := model) bank primitive
      fineBoundary actual leftFace rightFace first last sampleStage)

end FaceQuery.CornerBank
end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
