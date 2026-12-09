module

public import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.FixedSlope
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.CapWedgeDepths
import Purelib.Curves.Superelliptic.Periods.HigherDegree.DiskWedge
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Integration.Polynomial.Gaussian.Pullback.SubdividedWedge

/-! # Subdivided face-interior wedge bounds on fixed-slope branch caps -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius_nonneg)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate.DensePrimitive (dyadicTriangleBoundaryWedge)
open Purelib.Topology.Polygon.Stokes (PrimitivePoint triangleWedgeArea)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid (LiftedMeshes)
open BranchGrid.Framed (FixedSlopeFrame)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars (Caps)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps (FixedSlopeTables)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle
open BranchOverlaps.ParameterPath.Polygon.Collar.SeparatedBalancedPreparation (FaceQuery)

section CapFaces

variable {sheets : Nat} {curve : Curve sheets} {neighborhoods : Neighborhoods curve}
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

set_option cleanup.letToHave false in
/-- Every fixed-slope cap face satisfies exact shifted corner readback and
`normSq (dyadicTriangleBoundaryWedge ...) ≤ target` at any depth `d ≥ capFaceAndRowDepth` and
any model depth `modelDepth ≥ capRefDepth`. -/
public theorem capFace_dyadicBoundary_le
    (target : Rational) (targetPos : 0 < target)
    {sampleStage modelDepth : Nat}
    (leftTbl : FixedSlopeTables frame caps firstRows sampleStage modelDepth)
    (rightTbl : FixedSlopeTables frame caps lastRows sampleStage modelDepth)
    (sameBanks : leftTbl.1 = rightTbl.1)
    (hModel : capRefDepth frame firstRows lastRows target targetPos ≤ modelDepth)
    (d : Nat) (hDepth : capFaceAndRowDepth frame firstRows lastRows target targetPos ≤ d)
    (hole : Fin prepared.faces.holes.length)
    (face : Fin (caps.get hole).triangles.length) :
    let G := (saved.2.2.get hole).geometry
    let cap := caps.get hole
    let bank := leftTbl.1.get hole
    let pt (slot : Fin 3) :=
      FaceQuery.chartParameter G cap (FaceQuery.CornerBank.queries G cap bank face slot) sampleStage
    let entryL := leftTbl.get hole
    let entryR := rightTbl.get hole
    let pair (z : Canonical) : PrimitivePoint :=
      ⟨entryL.2.primitive.value.eval z, entryR.2.primitive.value.eval z⟩
    triangleWedgeArea ⟨entryL.2.values.get face 0, entryR.2.values.get face 0⟩
        ⟨entryL.2.values.get face 1, entryR.2.values.get face 1⟩
        ⟨entryL.2.values.get face 2, entryR.2.values.get face 2⟩ =
      triangleWedgeArea (pair (pt 0)) (pair (pt 1)) (pair (pt 2)) ∧
    normSq (dyadicTriangleBoundaryWedge pair (pt 0) (pt 1) (pt 2) d) ≤ target := by
  intro G cap bank pt entryL entryR pair
  have hPtL (slot : Fin 3) : entryL.1.val.val.get face slot = pt slot := entryL.1.val.property face slot
  have hPtR (slot : Fin 3) : entryR.1.val.val.get face slot = pt slot := by
    have hR := entryR.1.val.property face slot
    have hBankEq : rightTbl.1.get hole = bank := congrArg (fun b => b.get hole) sameBanks.symm
    exact hR.trans (congrArg (fun bk => FaceQuery.chartParameter G cap
      (FaceQuery.CornerBank.queries G cap bk face slot) sampleStage) hBankEq)
  have hCorner (slot : Fin 3) :
      (⟨entryL.2.values.get face slot, entryR.2.values.get face slot⟩ : PrimitivePoint) =
        (pair (pt slot)).sub ⟨entryL.2.zeroValue.val, entryR.2.zeroValue.val⟩ :=
    congrArg₂ PrimitivePoint.mk
      ((entryL.2.value_eq face slot).trans (congrArg (fun z => entryL.2.primitive.value.eval z - _) (hPtL slot)))
      ((entryR.2.value_eq face slot).trans (congrArg (fun z => entryR.2.primitive.value.eval z - _) (hPtR slot)))
  constructor
  · rw [hCorner 0, hCorner 1, hCorner 2]
    exact triangleWedgeArea_shift (pair (pt 0)) (pair (pt 1)) (pair (pt 2))
      ⟨entryL.2.zeroValue.val, entryR.2.zeroValue.val⟩
  · let branch := (prepared.faces.holes[hole.val]'hole.isLt).index
    let support := (frame.get branch).support
    let box := support.cap.box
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
    have hIn (slot : Fin 3) : box.Contains (pt slot) := by
      rw [← hPtL slot]; exact entryL.1.property face slot
    exact capBoxFace_approx_le entryL.2.primitive.value.eval entryR.2.primitive.value.eval pL0 pR0
      (capPairSlope_nonneg frame firstRows lastRows branch)
      (Arithmetic.mul_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 8)
        (quarterRadius_nonneg (capPairErrorScale_nonneg frame firstRows lastRows branch) refD))
      targetPos hLG.1 hLG.2.1 hLG.2.2.1 hLG.2.2.2.1 hLG.2.2.2.2.1 hLG.2.2.2.2.2
      (hIn 0) (hIn 1) (hIn 2) hDGe hRefPaid.2

end CapFaces

end Purelib.Curves.Superelliptic.Periods.HigherDegree
