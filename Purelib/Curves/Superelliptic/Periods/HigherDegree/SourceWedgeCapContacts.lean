module

public import Purelib.Curves.Superelliptic.Periods.HigherDegree.SourceWedgeFaces
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.RowSeam.OuterBudget
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.RowSeam.Payments
import Purelib.Curves.Superelliptic.Periods.HigherDegree.OuterFanRequirements
import Purelib.Curves.Superelliptic.Periods.HigherDegree.SourceWedgeCapRow
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic

/-! # Per-boundary dyadic wedge contact bounds for branch-cap internal seams -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Data
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Topology.Polygon.Stokes (PrimitivePoint)
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment (FamilyPreparation)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceContact SourceEdge)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid (LiftedMeshes)
open BranchGrid.Framed (FixedSlopeFrame)
open BranchGrid.LiftedMeshes.VertexPreparation (Collars)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars (Caps)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps
  (AttachmentPreparation FixedSlopeTables rowTriangles)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle
open BranchOverlaps.ParameterPath.Polygon.Collar (SeparatedBalancedPreparation)
open BranchOverlaps.ParameterPath.Polygon.Collar.SeparatedBalancedPreparation (FaceQuery PreparedCapAt)

attribute [local irreducible]
  FamilyPreparation.embedSource
  SeparatedBalancedPreparation.localPreparation
  PreparedCapAt.triangles
  PreparedCapAt.indexed
  PreparedCapAt.rowContact
  FaceQuery
  FaceQuery.CornerBank
  FaceQuery.chartParameter
  Caps.get
  FixedSlopeTables.get

set_option cleanup.letToHave false in
/-- Observation stage across all branch caps paying `capRowGapTarget` for every outer row contact. -/
public def capRowGapStage
    {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {original : BranchGrid neighborhoods higher} (frame : FixedSlopeFrame original)
    {preparedMeshes : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : preparedMeshes.VertexPreparation}
    {collarStart : Nat} {collarRequest : Rational}
    {squareAt : Fin preparedMeshes.faces.holes.length → Box}
    {collars : Collars (domains := frame.domains) realized collarStart collarRequest squareAt}
    {fine : collars.Refinement}
    {fineRealized : preparedMeshes.VertexPreparation ⟨preparedMeshes.cells.depth + fine.1, fine.2.val⟩}
    (caps : Caps collars fine fineRealized) (banks : caps.CornerBanks)
    {firstCoeffs lastCoeffs : GaussianVector curve.differentialDimension}
    (firstRows : curve.RowPolynomials firstCoeffs) (lastRows : curve.RowPolynomials lastCoeffs)
    (target : Rational) (targetPos : 0 < target) : Nat :=
  finMaxNat 0 fun hole : Fin preparedMeshes.faces.holes.length =>
    let G := (collars.2.2.get hole).geometry
    let cap := caps.get hole
    let gapT := capRowGapTarget frame firstRows lastRows target targetPos
      (preparedMeshes.faces.holes[hole.val]'hole.isLt).index
    (FaceQuery.prepareRowOuterPayments G cap
      (FaceQuery.CornerBank.queries G cap (banks.get hole)) 0 0 gapT.val gapT.property).stage 0

set_option cleanup.letToHave false in
/-- Closed statement that every cap outer row gap satisfies `≤ capRowGapTarget` once `sampleStage ≥ capRowGapStage`. -/
private def capRowGapStage_paidStatement : Prop :=
  ∀ {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {original : BranchGrid neighborhoods higher} (frame : FixedSlopeFrame original)
    {preparedMeshes : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : preparedMeshes.VertexPreparation}
    {collarStart : Nat} {collarRequest : Rational}
    {squareAt : Fin preparedMeshes.faces.holes.length → Box}
    {collars : Collars (domains := frame.domains) realized collarStart collarRequest squareAt}
    {fine : collars.Refinement}
    {fineRealized : preparedMeshes.VertexPreparation ⟨preparedMeshes.cells.depth + fine.1, fine.2.val⟩}
    (caps : Caps collars fine fineRealized) (banks : caps.CornerBanks)
    {firstCoeffs lastCoeffs : GaussianVector curve.differentialDimension}
    (firstRows : curve.RowPolynomials firstCoeffs) (lastRows : curve.RowPolynomials lastCoeffs)
    (target : Rational) (targetPos : 0 < target) (sampleStage : Nat),
    capRowGapStage frame caps banks firstRows lastRows target targetPos ≤ sampleStage →
    ∀ (hole : Fin preparedMeshes.faces.holes.length)
      (index : Fin (collars.2.2.get hole).geometry.collar.count),
      let G := (collars.2.2.get hole).geometry
      let cap := caps.get hole
      let bank := banks.get hole
      let rc := PreparedCapAt.rowContact G cap index
      let first := FaceQuery.chartParameter G cap
        (FaceQuery.CornerBank.queries G cap bank rc.left.source rc.left.last) sampleStage
      let last := FaceQuery.chartParameter G cap
        (FaceQuery.CornerBank.queries G cap bank rc.right.source rc.right.first) sampleStage
      normSq (first - last) ≤ (capRowGapTarget frame firstRows lastRows target targetPos
        (preparedMeshes.faces.holes[hole.val]'hole.isLt).index).val

set_option cleanup.letToHave false in
/-- At any observation stage `≥ capRowGapStage`, every cap outer row gap satisfies `≤ capRowGapTarget`. -/
private theorem capRowGapStage_paid : capRowGapStage_paidStatement :=
  fun {_ _ _ _ _} frame {preparedMeshes _ _ _ _ collars _ _} caps banks {_ _} firstRows lastRows
    target targetPos sampleStage hGe hole index =>
    let G := (collars.2.2.get hole).geometry
    let cap := caps.get hole
    let bank := banks.get hole
    let gapT := capRowGapTarget frame firstRows lastRows target targetPos
      (preparedMeshes.faces.holes[hole.val]'hole.isLt).index
    let pays := FaceQuery.prepareRowOuterPayments G cap
      (FaceQuery.CornerBank.queries G cap bank) 0 0 gapT.val gapT.property
    have hHoleGe : pays.stage 0 ≤ sampleStage :=
      (le_finMaxNat 0 (fun h : Fin preparedMeshes.faces.holes.length =>
        let G' := (collars.2.2.get h).geometry
        let cap' := caps.get h
        let gT := capRowGapTarget frame firstRows lastRows target targetPos
          (preparedMeshes.faces.holes[h.val]'h.isLt).index
        (FaceQuery.prepareRowOuterPayments G' cap'
          (FaceQuery.CornerBank.queries G' cap' (banks.get h)) 0 0 gT.val gT.property).stage 0) hole).trans hGe
    have hPays := pays.stage_pays 0 index
    (FaceQuery.row_outer_samples_paid G cap (FaceQuery.CornerBank.queries G cap bank) index
      (pays.get index) (hPays.1.trans hHoleGe) (hPays.2.trans hHoleGe)).le

attribute [local irreducible] capRowGapStage

set_option cleanup.letToHave false in
/-- Closed statement for the decoupled cap–cap contact witness. -/
@[expose] public def capContacts_witnessStatement : Prop :=
  ∀ {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {original : BranchGrid neighborhoods higher} (frame : FixedSlopeFrame original)
    {preparedMeshes : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : preparedMeshes.VertexPreparation}
    {collarStart : Nat} {collarRequest : Rational}
    {squareAt : Fin preparedMeshes.faces.holes.length → Box}
    {collars : Collars (domains := frame.domains) realized collarStart collarRequest squareAt}
    {fine : collars.Refinement}
    {fineRealized : preparedMeshes.VertexPreparation ⟨preparedMeshes.cells.depth + fine.1, fine.2.val⟩}
    (caps : Caps collars fine fineRealized)
    {firstCoeffs lastCoeffs : GaussianVector curve.differentialDimension}
    (firstRows : curve.RowPolynomials firstCoeffs) (lastRows : curve.RowPolynomials lastCoeffs)
    (attached : AttachmentPreparation fineRealized caps)
    {capSample capDepth : Nat}
    (leftTbl : FixedSlopeTables frame caps firstRows capSample capDepth)
    (rightTbl : FixedSlopeTables frame caps lastRows capSample capDepth)
    (t : Rational) (htPos : 0 < t),
    capRefDepth frame firstRows lastRows t htPos ≤ capDepth →
    capRowGapStage frame caps leftTbl.1 firstRows lastRows t htPos ≤ capSample →
    ∀ (d : Nat),
      capFaceAndRowDepth frame firstRows lastRows t htPos ≤ d →
      ∀ (finC : SourceContact attached.family.attachment.indexed.faces),
        attached.assembly.count ≤ finC.left.source.val →
        attached.assembly.count ≤ finC.right.source.val →
        (finC.left.last = cyclicSuccessor (Nat.zero_lt_succ 2) finC.left.first ∧
          finC.right.last = cyclicSuccessor (Nat.zero_lt_succ 2) finC.right.first) →
        let capRead (r : Fin caps.counts.count) (_ : Fin (rowTriangles fineRealized caps r).length)
            (w : Canonical) : PrimitivePoint :=
          let hole := Fin.cast caps.counts.count_eq r
          ⟨(leftTbl.get hole).2.primitive.value.eval w, (rightTbl.get hole).2.primitive.value.eval w⟩
        let capPt (r : Fin caps.counts.count) (face : Fin (rowTriangles fineRealized caps r).length) (s : Fin 3) :
            Canonical :=
          let hole := Fin.cast caps.counts.count_eq r
          FaceQuery.chartParameter (collars.2.2.get hole).geometry (caps.get hole)
            (FaceQuery.CornerBank.queries (collars.2.2.get hole).geometry (caps.get hole) (leftTbl.1.get hole) face s)
            capSample
        ∃ (row : Fin caps.counts.count) (e1 e2 : SourceEdge (rowTriangles fineRealized caps row).length),
          finC.left = attached.family.embedSource (.inr ⟨row, e1⟩) ∧
          finC.right = attached.family.embedSource (.inr ⟨row, e2⟩) ∧
          normSq (dyadicDefectOf (capRead row) (capPt row) d e1 +
            dyadicDefectOf (capRead row) (capPt row) d e2) ≤ t

set_option cleanup.letToHave false in
/-- Decoupled cap–cap contact witness (zero `LeafModels`/`Perimeter`/`Disk` binders). -/
public theorem capContacts_witness : capContacts_witnessStatement :=
  fun {_ _ _ _ _} frame {_ _ _ _ _ _ _ _} caps {_ _} firstRows lastRows attached
    {capSample _} leftTbl rightTbl t htPos hCapRef hCapRow d hDCap finC hOL hOR hCyc =>
    (attached_capContact_native_sources attached finC hOL hOR hCyc).elim fun row h1 =>
      h1.elim fun actual h2 =>
        ⟨row, actual.left, actual.right, h2.1, h2.2.1,
          capRowContact_dyadicDefect_le frame firstRows lastRows leftTbl rightTbl t htPos d
            hCapRef hDCap (capRowGapStage_paid frame caps leftTbl.1 firstRows lastRows t htPos capSample hCapRow)
            row actual h2.2.2.1 h2.2.2.2⟩

end Purelib.Curves.Superelliptic.Periods.HigherDegree
