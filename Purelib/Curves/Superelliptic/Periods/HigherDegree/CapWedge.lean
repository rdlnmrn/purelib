module

public import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.FixedSlope
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.AnnularContact.Row
import Purelib.Curves.Superelliptic.Periods.HigherDegree.SubdividedStokes
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.CapWedgeDepths
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBank.DefectContacts
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBank.DefectDispatch
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.RowSeam
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Integration.Polynomial.Gaussian.Pullback.SubdividedWedge
import Purelib.Tactic.Ring

/-! # Native cap–cap contact wedge bounds on fixed-slope branch caps -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius_nonneg)
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_nonneg normSq_zero)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate.DensePrimitive
  (dyadicEdgeWedge dyadicEdgeWedge_reverse)
open Purelib.Topology.Polygon.Stokes (PrimitivePoint)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceContact SourceEdge)
open Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBank (contactDefectNormSq_eq)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid (LiftedMeshes)
open BranchGrid.Framed (FixedSlopeFrame)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars (Caps)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps (FixedSlopeTables)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle
open BranchOverlaps.ParameterPath.Polygon.Collar (SeparatedBalancedPreparation)
open BranchOverlaps.ParameterPath.Polygon.Collar.SeparatedBalancedPreparation (FaceQuery PreparedCapAt)

/-- Reversed-endpoint defect cancellation factored outside heavy telescopes. -/
private theorem cap_reversed_defect_le (pair : Canonical → PrimitivePoint) (a b a' b' : Canonical)
    (d : Nat) {target : Rational} (targetPos : 0 < target)
    (h1 : a' = b) (h2 : b' = a) :
    normSq (dyadicEdgeWedge (fun z => (pair z).sub (pair a)) a b d +
      dyadicEdgeWedge (fun z => (pair z).sub (pair a')) a' b' d) ≤ target := by
  rw [h1, h2, dyadicEdgeWedge_sub_start_eq_sub_finish pair b a d, dyadicEdgeWedge_reverse _ a b d]
  have hZ : dyadicEdgeWedge (fun z => (pair z).sub (pair a)) a b d +
      -dyadicEdgeWedge (fun z => (pair z).sub (pair a)) a b d = 0 := by ring1
  rw [hZ, normSq_zero]
  exact targetPos.le

/-- Transport `Box.Contains` along a point equality outside heavy telescopes. -/
private theorem box_contains_of_eq {box : Box} {a b : Canonical} (hEq : a = b) (ha : box.Contains a) :
    box.Contains b := by
  cases hEq
  exact ha

/-- Transport a two-segment dyadic wedge defect bound along an equality of the shared inner endpoint. -/
private theorem cap_row_inner_eq_le {pS qS : Canonical → Canonical}
    {inner inner2 first last : Canonical} {d : Nat} {target : Rational}
    (hInner : inner2 = inner)
    (hBound :
      let pair (z : Canonical) : PrimitivePoint := ⟨pS z, qS z⟩
      normSq (dyadicEdgeWedge (fun z => (pair z).sub (pair inner)) inner first d +
        dyadicEdgeWedge (fun z => (pair z).sub (pair last)) last inner d) ≤ target) :
    let pair (z : Canonical) : PrimitivePoint := ⟨pS z, qS z⟩
    normSq (dyadicEdgeWedge (fun z => (pair z).sub (pair inner)) inner first d +
      dyadicEdgeWedge (fun z => (pair z).sub (pair last)) last inner2 d) ≤ target := by
  cases hInner
  exact hBound

/-- Nonnegativity of `8` in `Rational`, proved outside heavy telescopes. -/
private theorem zero_le_eight_cap : (0 : Rational) ≤ 8 := by decide +kernel

attribute [local irreducible]
  SeparatedBalancedPreparation.localPreparation
  PreparedCapAt.triangles
  PreparedCapAt.indexed
  PreparedCapAt.rowContact
  FaceQuery
  FaceQuery.CornerBank
  FaceQuery.chartParameter
  Caps.get
  FixedSlopeFrame.get
  FixedSlopeTables.get
  DensePrimitive.ofPolynomial
  dyadicEdgeWedge

set_option cleanup.letToHave false in
/-- Every native cap–cap contact defect satisfies `normSq (defect left + defect right) ≤ target`
at any depth `d ≥ capFaceAndRowDepth`, `modelDepth ≥ capRefDepth`, once outer row gaps satisfy `capRowGapTarget`. -/
public theorem capContact_defect_le
    {sheets : Nat} {curve : Curve sheets} {neighborhoods : Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
    (frame : FixedSlopeFrame original)
    {prepared : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
    {squareAt : Fin prepared.faces.holes.length → Box}
    {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
    {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
    (caps : Caps saved fine fineRealized)
    {firstCoeffs lastCoeffs : GaussianVector curve.differentialDimension}
    (firstRows : curve.RowPolynomials firstCoeffs)
    (lastRows : curve.RowPolynomials lastCoeffs)
    (target : Rational) (targetPos : 0 < target)
    {sampleStage modelDepth : Nat}
    (leftTbl : FixedSlopeTables frame caps firstRows sampleStage modelDepth)
    (rightTbl : FixedSlopeTables frame caps lastRows sampleStage modelDepth)
    (hModel : capRefDepth frame firstRows lastRows target targetPos ≤ modelDepth)
    (d : Nat)
    (hDepth : capFaceAndRowDepth frame firstRows lastRows target targetPos ≤ d)
    (hole : Fin prepared.faces.holes.length)
    (hRowGap :
      ∀ index : Fin (saved.2.2.get hole).geometry.collar.count,
        let G := (saved.2.2.get hole).geometry
        let cap := caps.get hole
        let bank := leftTbl.1.get hole
        let rc := PreparedCapAt.rowContact G cap index
        let first := FaceQuery.chartParameter G cap
          (FaceQuery.CornerBank.queries G cap bank rc.left.source rc.left.last) sampleStage
        let last := FaceQuery.chartParameter G cap
          (FaceQuery.CornerBank.queries G cap bank rc.right.source rc.right.first) sampleStage
        normSq (first - last) ≤ (capRowGapTarget frame firstRows lastRows target targetPos
          (prepared.faces.holes[hole.val]'hole.isLt).index).val)
    (actual : SourceContact (caps.get hole).indexed.faces)
    (leftOrder : actual.left.last = cyclicSuccessor (Nat.zero_lt_succ 2) actual.left.first)
    (rightOrder : actual.right.last = cyclicSuccessor (Nat.zero_lt_succ 2) actual.right.first) :
    let G := (saved.2.2.get hole).geometry
    let cap := caps.get hole
    let bank := leftTbl.1.get hole
    let pt (face : Fin cap.triangles.length) (slot : Fin 3) :=
      FaceQuery.chartParameter G cap (FaceQuery.CornerBank.queries G cap bank face slot) sampleStage
    let pair (z : Canonical) : PrimitivePoint :=
      ⟨(leftTbl.get hole).2.primitive.value.eval z, (rightTbl.get hole).2.primitive.value.eval z⟩
    let defect (se : SourceEdge cap.triangles.length) : Canonical :=
      dyadicEdgeWedge (fun z => (pair z).sub (pair (pt se.source se.first)))
        (pt se.source se.first) (pt se.source se.last) d
    normSq (defect actual.left + defect actual.right) ≤ target := by
  intro G cap bank pt pair defect
  let branch := (prepared.faces.holes[hole.val]'hole.isLt).index
  let support := (frame.get branch).support
  let box := support.cap.box
  let entryL := leftTbl.get hole
  let entryR := rightTbl.get hole
  let refD := capRefDepth frame firstRows lastRows target targetPos
  let pL0 := DensePrimitive.ofPolynomial
    (firstRows.polynomialDensity support.anchor support.cap.neighborhoods.sheetsPositive (2 * refD) refD) box
  let pR0 := DensePrimitive.ofPolynomial
    (lastRows.polynomialDensity support.anchor support.cap.neighborhoods.sheetsPositive (2 * refD) refD) box
  have hLG := capBranch_lip_and_gap frame firstRows lastRows branch hModel entryL.2.primitive entryR.2.primitive
  have hRefPaid := capBoxRefDepth_paid
    (capPairSlope_nonneg frame firstRows lastRows branch)
    (capPairErrorScale_nonneg frame firstRows lastRows branch) targetPos
    (capBoxRefDepth_le_capRefDepth frame firstRows lastRows target targetPos branch)
  have hDGe :=
    (capBoxFaceRowDepth_le_capFaceAndRowDepth frame firstRows lastRows target targetPos branch).trans hDepth
  have hPtIn (f : Fin cap.triangles.length) (s : Fin 3) : box.Contains (pt f s) :=
    box_contains_of_eq (entryL.1.val.property f s) (entryL.1.property f s)
  exact (contactDefectNormSq_eq defect actual).symm.trans_le
    (FaceQuery.CornerBank.contact_defect_le G cap bank (caps.boundaries.get hole) sampleStage
      actual leftOrder rightOrder defect target
      (fun c h1 h2 => (contactDefectNormSq_eq defect c).trans_le
        (cap_reversed_defect_le pair
          (pt c.left.source c.left.first) (pt c.left.source c.left.last)
          (pt c.right.source c.right.first) (pt c.right.source c.right.last)
          d targetPos h1 h2))
      (fun r =>
        let rc := PreparedCapAt.rowContact G cap r
        (contactDefectNormSq_eq defect rc).trans_le
          (cap_row_inner_eq_le
            (FaceQuery.row_inner_corners G cap (FaceQuery.CornerBank.queries G cap bank) r sampleStage).symm
            (capBoxRow_two_segments_le entryL.2.primitive.value.eval entryR.2.primitive.value.eval pL0 pR0
              (capPairSlope_nonneg frame firstRows lastRows branch)
              (Arithmetic.mul_nonneg_direct zero_le_eight_cap
                (quarterRadius_nonneg (capPairErrorScale_nonneg frame firstRows lastRows branch) refD))
              targetPos hLG.1 hLG.2.1 hLG.2.2.1 hLG.2.2.2.1 hLG.2.2.2.2.1 hLG.2.2.2.2.2
              (hPtIn rc.left.source rc.left.first) (hPtIn rc.left.source rc.left.last)
              (hPtIn rc.right.source rc.right.first) hDGe hRefPaid.1
              (capRowGapTarget_endPaid_le frame firstRows lastRows target targetPos branch
                (normSq_nonneg _) (hRowGap r))))))

end Purelib.Curves.Superelliptic.Periods.HigherDegree
