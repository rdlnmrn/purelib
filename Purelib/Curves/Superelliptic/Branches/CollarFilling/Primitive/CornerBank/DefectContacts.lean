module

import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.AnnularContact.Matching
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.AnnularContact.Row
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBank.InnerBoundary
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBank.InsideRow
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBankInnerContact.Decoded
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBank
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBank.DefectDispatch
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction

/-! # Uniform native cap contact bound for arbitrary symmetric edge-defect functions -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Polynomial.Dense.Gaussian
open Purelib.RootIsolation
open Purelib.Topology.Polygon.Stokes (OrientedTriangle)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceContact SourceEdge)
open Purelib.Geometry.Rational (Box)
open Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBank
  (bound_of_sidePosition_mismatch contactDefectNormSq)
open Framed (ChartDomains)

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation

namespace FaceQuery.CornerBank

/-- Rewrite the common right endpoint of an equality disjunction. -/
private theorem or_eq_trans_symm {α : Type} {a b c d : α} (h : a = c ∨ b = c) (e : d = c) :
    a = d ∨ b = d :=
  h.elim (fun h1 => .inl (h1.trans e.symm)) (fun h2 => .inr (h2.trans e.symm))

/-- Zero-telescope dispatch splitting a native contact into annular versus inner-filling cases. -/
private theorem contact_defect_le_dispatch
    {vertices count rows interior innerCount : Nat}
    {native : Fin count → OrientedTriangle vertices}
    (decode : Fin count → Sum (Fin.Family.Coordinate rows (fun _ => interior + 2)) (Fin innerCount))
    (actual : SourceContact native)
    (leftOrder : actual.left.last = cyclicSuccessor (Nat.zero_lt_succ 2) actual.left.first)
    (rightOrder : actual.right.last = cyclicSuccessor (Nat.zero_lt_succ 2) actual.right.first)
    (defect : SourceEdge count → Canonical) (target : Fraction.Rational)
    (onAnnular : ∀ (source : SourceEdge count),
      (actual.left = source ∨ actual.right = source) →
      ∀ (row : Fin rows) (child : Fin (interior + 2)),
        decode source.source = Sum.inl ⟨row, child⟩ →
        source.last = cyclicSuccessor (Nat.zero_lt_succ 2) source.first →
        contactDefectNormSq defect actual ≤ target)
    (onInner : ∀ (firstFace lastFace : Fin innerCount),
      decode actual.left.source = Sum.inr firstFace →
      decode actual.right.source = Sum.inr lastFace →
      contactDefectNormSq defect actual ≤ target) :
    contactDefectNormSq defect actual ≤ target := by
  cases first : decode actual.left.source with
  | inl atAnnulus =>
    cases atAnnulus with
    | mk row child =>
      exact onAnnular actual.left (.inl rfl) row child first leftOrder
  | inr firstFace =>
    cases last : decode actual.right.source with
    | inl atAnnulus =>
      cases atAnnulus with
      | mk row child =>
        exact onAnnular actual.right (.inr rfl) row child last rightOrder
    | inr lastFace =>
      exact onInner firstFace lastFace first last

attribute [local irreducible]
  PreparedCapAt.triangles PreparedCapAt.indexed
  PreparedCapAt.interior PreparedCapAt.annularIndex PreparedCapAt.annularSideSource
  FaceQuery CornerBank chartParameter SourceContact.mismatch

set_option cleanup.letToHave false in
/-- Closed statement bounding any cyclic native cap contact defect from reversed-parameter and row-contact bounds. -/
@[expose] public def contact_defect_leStatement : Prop :=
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
    {requested : Fraction.Rational} {square : Box}
    {overlaps : BranchOverlaps cycle start square} {fineIdentified : fineSewing.Vertices fineVertices}
    {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
    {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
    (G : SeparatedBalancedPreparation cycle overlaps requested)
    {blockSize_eq : G.collar.count = blockSizes block.val}
    (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (bank : CornerBank G cap),
    fineExteriors.HoleBoundary neighbors hole →
    ∀ (sampleStage : Nat) (actual : SourceContact cap.indexed.faces.get),
      actual.left.last = cyclicSuccessor (Nat.zero_lt_succ 2) actual.left.first →
      actual.right.last = cyclicSuccessor (Nat.zero_lt_succ 2) actual.right.first →
      ∀ (defect : SourceEdge cap.triangles.length → Canonical) (target : Fraction.Rational),
        (∀ c : SourceContact cap.indexed.faces.get,
          chartParameter G cap (queries G cap bank c.right.source c.right.first) sampleStage =
            chartParameter G cap (queries G cap bank c.left.source c.left.last) sampleStage →
          chartParameter G cap (queries G cap bank c.right.source c.right.last) sampleStage =
            chartParameter G cap (queries G cap bank c.left.source c.left.first) sampleStage →
          contactDefectNormSq defect c ≤ target) →
        (∀ index : Fin G.collar.count,
          contactDefectNormSq defect (PreparedCapAt.rowContact G cap index) ≤ target) →
        contactDefectNormSq defect actual ≤ target

set_option cleanup.letToHave false in
/-- Bound any cyclic native cap contact defect from reversed-parameter and radial row-contact bounds. -/
public theorem contact_defect_le : contact_defect_leStatement :=
  fun {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _}
    G {_} cap bank fineBoundary sampleStage actual leftOrder rightOrder defect target revPaid rowPaid =>
    contact_defect_le_dispatch cap.decodeFace actual leftOrder rightOrder defect target
      (fun source chosen row child decoded order =>
        have positive :=
          G.polygon.joinedReadings_pos.trans_eq G.collar.count_eq.symm
        let found := PreparedCapAt.locateAnnularSide G cap positive source row child decoded order
        have located := or_eq_trans_symm chosen found.property
        let innerContact (index : Fin G.collar.count) :=
          let ordinal := Fin.cast G.collar.count_eq index
          PreparedCapAt.innerBoundaryContact G cap ordinal (prepareInnerBoundarySource G cap ordinal)
        bound_of_sidePosition_mismatch actual leftOrder rightOrder defect target
          innerContact (PreparedCapAt.rowContact G cap) (PreparedCapAt.diagonalContact G cap)
          (PreparedCapAt.fanContact G cap) found.val
          (fun values => PreparedCapAt.annularSide_mismatch_eq G cap fineBoundary positive actual
            leftOrder rightOrder values found.val located)
          (fun index => ⟨rfl, (prepareInnerBoundarySource G cap
            (Fin.cast G.collar.count_eq index)).last_eq_cyclicSuccessor⟩)
          (fun _ => ⟨rfl, rfl⟩) (fun _ _ => ⟨rfl, rfl⟩) (fun _ => ⟨rfl, rfl⟩)
          (fun index =>
            let ordinal := Fin.cast G.collar.count_eq index
            let owner := prepareInnerBoundarySource G cap ordinal
            have hr := innerBoundary_samples_reverse G cap bank ordinal owner sampleStage
            revPaid (innerContact index) hr.1 hr.2)
          rowPaid
          (fun index child =>
            have hr := fanContact_samples_reverse G cap bank index child sampleStage
            revPaid (PreparedCapAt.fanContact G cap index child) hr.1 hr.2)
          (fun index =>
            have hr := diagonalContact_samples_reverse G cap bank index sampleStage
            revPaid (PreparedCapAt.diagonalContact G cap index) hr.1 hr.2))
      (fun firstFace lastFace first last =>
        have hr := innerContact_samples_reverse_of_decode G cap bank fineBoundary actual
          firstFace lastFace first last sampleStage
        revPaid actual hr.1 hr.2)

end FaceQuery.CornerBank
end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
