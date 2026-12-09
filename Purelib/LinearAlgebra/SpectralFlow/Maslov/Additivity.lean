module

public import Purelib.LinearAlgebra.SpectralFlow.Maslov.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-! Concatenation additivity and direct-sum additivity for the constructive finite Maslov index. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Maslov

open Purelib.Data
open Rat.Fraction (Rational)
open Rat.Fraction.Order
open Rat.Fraction.Order.Arithmetic
open Rat.Fraction.Order.Field
open Gaussian.Basic (Canonical conj)
open Gaussian.Norm.Basic (normSq)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_add sumFin_split sumFin_zero
  sumFin_mul_left sumFin_mul_right sumFin_ite_eq)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix (matrixOfFn matrixOfFn_apply Rectangular)
open Purelib.LinearAlgebra.Matrix.Blocks (block block_ll block_lr block_rl block_rr)
open Purelib.LinearAlgebra.Matrix.Multiplication (identity mul matrixVector matrixVector_apply
  scaleIdentity scaleIdentity_apply)
open Purelib.LinearAlgebra.Matrix.Determinant.Laplace
open Purelib.LinearAlgebra.Matrix.Hermitian
open Purelib.LinearAlgebra.Gaussian
open Purelib.LinearAlgebra.PolynomialMatrix
open Purelib.LinearAlgebra.Symplectic
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.Pair.Product (eval_productReal eval_productImag)
open Purelib.Polynomial.Dense.Rational.CauchyIndex.Basic
  (cauchyIndex2_constants cauchyIndex2_eq_of_eval_eq cauchyIndex2_neg_denominator
   cauchyIndex2_reverse cauchyIndex2_add)
open Purelib.Polynomial.Dense.Rational.CauchyIndex.Basic.Sturm (cauchyIndex2)
open Purelib.Polynomial.Winding.Path

/-! ## Concatenation additivity and direct-sum additivity -/

/-- Exact concatenation additivity: `maslovIndex (first ++ second) = maslovIndex first + maslovIndex second`
whenever the shared join is transverse to `Λ_vert`. -/
theorem maslovIndex_concat {n : Nat}
    {p1 : LagrangianPiece n} {t1 : List (LagrangianPiece n)}
    {p2 : LagrangianPiece n} {t2 : List (LagrangianPiece n)}
    (first : LagrangianPath (p1 :: t1)) (second : LagrangianPath (p2 :: t2))
    (hB : first.stopParam = second.startParam)
    (hX : first.stopX = second.startX) (hY : first.stopY = second.startY)
    (gA gM gC : Rational) (gAPos : 0 < gA) (gMPos : 0 < gM) (gCPos : 0 < gC)
    (gapA : ∀ v, gA * Norm.vector v ≤ Norm.vector (matrixVector first.startX v))
    (gapM : ∀ v, gM * Norm.vector v ≤ Norm.vector (matrixVector first.stopX v))
    (gapC : ∀ v, gC * Norm.vector v ≤ Norm.vector (matrixVector second.stopX v)) :
    maslovIndex (first.concat second hB hX hY) gA gC gAPos gCPos
      (by cases first <;> exact gapA)
      (by
        unfold LagrangianPath.stopX
        rw [first.concat_lastPiece second hB hX hY]
        exact gapC) =
      maslovIndex first gA gM gAPos gMPos gapA gapM +
        maslovIndex second gM gC gMPos gCPos (by rw [← hX]; exact gapM) gapC := by
  have hConcatStartX : (first.concat second hB hX hY).startX = first.startX := by
    cases first <;> rfl
  have hConcatStartY : (first.concat second hB hX hY).startY = first.startY := by
    cases first <;> rfl
  let L12 := maslovLoop (first.concat second hB hX hY) gA gC gAPos gCPos
    (by cases first <;> exact gapA)
    (by unfold LagrangianPath.stopX; rw [first.concat_lastPiece second hB hX hY]; exact gapC)
  let L1 := maslovLoop first gA gM gAPos gMPos gapA gapM
  let L2 := maslovLoop second gM gC gMPos gCPos (by rw [← hX]; exact gapM) gapC
  have hRaw : L12.rawWinding = L1.rawWinding + L2.rawWinding := by
    dsimp only [L12, L1, L2]
    rw [maslovLoop_rawWinding, maslovLoop_rawWinding, maslovLoop_rawWinding,
      pathSouriauChain_concat_rawIndex]
    have hCapCancel :
        (capSouriauEdge first.stopX first.stopY (stop_isotropic first) gM gMPos gapM false).rawIndex +
        (capSouriauEdge second.startX second.startY (start_isotropic second)
          gM gMPos (by rw [← hX]; exact gapM) true).rawIndex = 0 := by
      rw [capSouriauEdge_rawIndex_eq hX.symm hY.symm (start_isotropic second) (stop_isotropic first)
          gM gM gMPos gMPos _ gapM true,
        capSouriauEdge_rawIndex_false_eq_neg_true _ _ _ gM gM gMPos gMPos gapM gapM]
      ring1
    have hLast := first.concat_lastPiece second hB hX hY
    have hSX : (first.concat second hB hX hY).stopX = second.stopX := by
      unfold LagrangianPath.stopX; rw [hLast]
    have hSY : (first.concat second hB hX hY).stopY = second.stopY := by
      unfold LagrangianPath.stopY; rw [hLast]
    have hCapStopEq := capSouriauEdge_rawIndex_eq hSX hSY
      (stop_isotropic (first.concat second hB hX hY)) (stop_isotropic second) gC gC gCPos gCPos
      (by unfold LagrangianPath.stopX; rw [hLast]; exact gapC) gapC false
    have hCapStartEq := capSouriauEdge_rawIndex_eq hConcatStartX hConcatStartY
      (start_isotropic (first.concat second hB hX hY)) (start_isotropic first) gA gA gAPos gAPos
      (by cases first <;> exact gapA) gapA true
    rw [hCapStopEq, hCapStartEq]
    calc
      (pathSouriauChain first).rawIndex + (pathSouriauChain second).rawIndex +
          (capSouriauEdge second.stopX second.stopY _ gC gCPos gapC false).rawIndex +
          (capSouriauEdge first.startX first.startY _ gA gAPos gapA true).rawIndex =
          ((pathSouriauChain first).rawIndex + (pathSouriauChain second).rawIndex +
            (capSouriauEdge second.stopX second.stopY _ gC gCPos gapC false).rawIndex +
            (capSouriauEdge first.startX first.startY _ gA gAPos gapA true).rawIndex) + 0 := (add_zero _).symm
      _ = _ := by rw [← hCapCancel]; ring1
  have h4 := L12.rawWinding_eq_four_mul_winding
  have h41 := L1.rawWinding_eq_four_mul_winding
  have h42 := L2.rawWinding_eq_four_mul_winding
  rw [hRaw, h41, h42] at h4
  rw [maslovIndex_eq_winding, maslovIndex_eq_winding, maslovIndex_eq_winding]
  change L12.winding = L1.winding + L2.winding
  omega0

/-- Direct-sum action gap of a block-diagonal matrix `A ⊕ B` from individual gaps `g1, g2 > 0`. -/
theorem blockDiag_actionGap {m n : Nat} (A : SquareMatrix Canonical m) (B : SquareMatrix Canonical n)
    {g1 g2 : Rational}
    (gap1 : ∀ v, g1 * Norm.vector v ≤ Norm.vector (matrixVector A v))
    (gap2 : ∀ v, g2 * Norm.vector v ≤ Norm.vector (matrixVector B v))
    (v : Data.Vector Canonical (m + n)) :
    min g1 g2 * Norm.vector v ≤
      Norm.vector (matrixVector (block A (Rectangular.ofFn fun _ _ => 0) (Rectangular.ofFn fun _ _ => 0) B) v) := by
  let v1 : Data.Vector Canonical m := Data.Vector.Basic.vectorOfFn fun i => v (Fin.castAdd n i)
  let v2 : Data.Vector Canonical n := Data.Vector.Basic.vectorOfFn fun j => v (Fin.natAdd m j)
  have hVNorm : Norm.vector v = Norm.vector v1 + Norm.vector v2 := by
    unfold Norm.vector; rw [sumFin_split]; congr 1
    · apply sumFin_congr; intro i; dsimp only [v1]; rw [Data.Vector.Basic.vectorOfFn_apply]
    · apply sumFin_congr; intro j; dsimp only [v2]; rw [Data.Vector.Basic.vectorOfFn_apply]
  have hBNorm : Norm.vector (matrixVector (block A (Rectangular.ofFn fun _ _ => 0)
      (Rectangular.ofFn fun _ _ => 0) B) v) =
      Norm.vector (matrixVector A v1) + Norm.vector (matrixVector B v2) := by
    unfold Norm.vector; rw [sumFin_split]; congr 1
    · apply sumFin_congr; intro i; congr 1
      rw [matrixVector_apply, matrixVector_apply, sumFin_split]
      have hZ : sumFin (fun j : Fin n =>
          block A (Rectangular.ofFn fun _ _ => 0) (Rectangular.ofFn fun _ _ => 0) B
            (Fin.castAdd n i) (Fin.natAdd m j) * v (Fin.natAdd m j)) = 0 :=
        (sumFin_congr (fun j => by rw [block_lr, Rectangular.ofFn_apply, zero_mul])).trans sumFin_zero
      rw [hZ, add_zero]
      apply sumFin_congr; intro k; rw [block_ll]; dsimp only [v1]; rw [Data.Vector.Basic.vectorOfFn_apply]
    · apply sumFin_congr; intro j; congr 1
      rw [matrixVector_apply, matrixVector_apply, sumFin_split]
      have hZ : sumFin (fun i : Fin m =>
          block A (Rectangular.ofFn fun _ _ => 0) (Rectangular.ofFn fun _ _ => 0) B
            (Fin.natAdd m j) (Fin.castAdd n i) * v (Fin.castAdd n i)) = 0 :=
        (sumFin_congr (fun i => by rw [block_rl, Rectangular.ofFn_apply, zero_mul])).trans sumFin_zero
      rw [hZ, zero_add]
      apply sumFin_congr; intro k; rw [block_rr]; dsimp only [v2]; rw [Data.Vector.Basic.vectorOfFn_apply]
  rw [hVNorm, hBNorm, mul_add]
  exact add_le_add_direct
    ((mul_le_mul_of_nonneg_right_direct (Basic.min_le_left g1 g2) (Norm.vector_nonnegative v1)).trans (gap1 v1))
    ((mul_le_mul_of_nonneg_right_direct (Basic.min_le_right g1 g2) (Norm.vector_nonnegative v2)).trans (gap2 v2))

/-- Helper: raw Cauchy index of `pieceSouriauEdge (p1.directSum p2)` decomposes with endpoint
product vertex corrections. -/
private theorem pieceSouriauEdge_directSum_rawIndex {m n : Nat}
    (p1 : LagrangianPiece m) (p2 : LagrangianPiece n)
    (hS : p1.start = p2.start) (hE : p1.stop = p2.stop) :
    (pieceSouriauEdge (p1.directSum p2 hS hE)).rawIndex =
      (pieceSouriauEdge p1).rawIndex + (pieceSouriauEdge p2).rawIndex -
        ClearEdge.productVertexCorrection
          (souriauRay (p1.evalX p1.start) (p1.evalY p1.start))
          (souriauRay (p2.evalX p2.start) (p2.evalY p2.start)) +
        ClearEdge.productVertexCorrection
          (souriauRay (p1.evalX p1.stop) (p1.evalY p1.stop))
          (souriauRay (p2.evalX p2.stop) (p2.evalY p2.stop)) := by
  let eD := pieceSouriauEdge (p1.directSum p2 hS hE)
  let e1 := pieceSouriauEdge p1
  let e2 := pieceSouriauEdge p2
  have hL : e1.lower = e2.lower :=
    (pieceSouriauEdge_lower p1).trans (hS.trans (pieceSouriauEdge_lower p2).symm)
  have hU : e1.upper = e2.upper :=
    (pieceSouriauEdge_upper p1).trans (hE.trans (pieceSouriauEdge_upper p2).symm)
  have hF : e1.forward = e2.forward :=
    (pieceSouriauEdge_forward p1).trans (pieceSouriauEdge_forward p2).symm
  let eP := e1.mul e2 hL hU hF
  have hEval (t : Rational) : eD.evalAt t = eP.evalAt t := by
    dsimp only [eD, eP, e1, e2]
    rw [pieceSouriauEdge_evalAt, mulEdge_evalAt, pieceSouriauEdge_evalAt, pieceSouriauEdge_evalAt]
    change souriauRay (Evaluation.evalMatrix ⟨t, 0⟩ (directSumPolyMatrix p1.xEntries p2.xEntries))
      (Evaluation.evalMatrix ⟨t, 0⟩ (directSumPolyMatrix p1.yEntries p2.yEntries)) = _
    rw [eval_directSumPolyMatrix, eval_directSumPolyMatrix, souriauRay_blockDiag]; rfl
  have hRaw : eD.rawIndex = eP.rawIndex :=
    rawIndex_eq_of_evalAt_eq eD eP
      ((pieceSouriauEdge_lower (p1.directSum p2 hS hE)).trans
        ((mulEdge_lower e1 e2 hL hU hF).trans (pieceSouriauEdge_lower p1)).symm)
      ((pieceSouriauEdge_upper (p1.directSum p2 hS hE)).trans
        ((mulEdge_upper e1 e2 hL hU hF).trans (pieceSouriauEdge_upper p1)).symm)
      ((pieceSouriauEdge_forward (p1.directSum p2 hS hE)).trans
        ((mulEdge_forward e1 e2 hL hU hF).trans (pieceSouriauEdge_forward p1)).symm)
      hEval
  rw [hRaw, e1.mul_rawIndex e2 hL hU hF, pieceSouriauEdge_startVal, pieceSouriauEdge_startVal,
    pieceSouriauEdge_stopVal, pieceSouriauEdge_stopVal]

/-- Helper: raw Cauchy index of `pathSouriauChain (directSum mesh)` equals the sum of the two raw indices
plus endpoint product vertex corrections. -/
private theorem pathSouriauChain_directSum_rawIndex {m n : Nat}
    {q1 : LagrangianPiece m} {r1 : List (LagrangianPiece m)}
    {q2 : LagrangianPiece n} {r2 : List (LagrangianPiece n)}
    {ch1 : LagrangianPath (q1 :: r1)} {ch2 : LagrangianPath (q2 :: r2)} :
    (ms : LagrangianPath.SameMesh ch1 ch2) →
    (pathSouriauChain (LagrangianPath.directSum ms)).rawIndex =
      (pathSouriauChain ch1).rawIndex + (pathSouriauChain ch2).rawIndex -
        ClearEdge.productVertexCorrection
          (souriauRay ch1.startX ch1.startY) (souriauRay ch2.startX ch2.startY) +
        ClearEdge.productVertexCorrection
          (souriauRay ch1.stopX ch1.stopY) (souriauRay ch2.stopX ch2.stopY)
  | @LagrangianPath.SameMesh.single _ _ p1 p2 hS hE => by
      change (pathSouriauChain (.single (p1.directSum p2 hS hE))).rawIndex = _
      rw [pathSouriauChain_single_rawIndex, pathSouriauChain_single_rawIndex,
        pathSouriauChain_single_rawIndex, pieceSouriauEdge_directSum_rawIndex p1 p2 hS hE]
      rfl
  | @LagrangianPath.SameMesh.cons _ _ p1 n1 _ b1 x1 y1 tail1 p2 n2 _ b2 x2 y2 tail2
      hS hE tailMs => by
      have hStep : (pathSouriauChain (LagrangianPath.directSum
            (@LagrangianPath.SameMesh.cons _ _ p1 n1 _ b1 x1 y1 tail1
              p2 n2 _ b2 x2 y2 tail2 hS hE tailMs))).rawIndex =
          (pieceSouriauEdge (p1.directSum p2 hS hE)).rawIndex +
            (pathSouriauChain (LagrangianPath.directSum tailMs)).rawIndex := by
        change (pathSouriauChain (.cons (p1.directSum p2 hS hE) (LagrangianPath.directSumHead tailMs) _ _ _
          (LagrangianPath.directSum tailMs))).rawIndex = _
        rw [pathSouriauChain_cons_rawIndex]
      have ih := pathSouriauChain_directSum_rawIndex tailMs
      have hJ1 : souriauRay (p1.evalX p1.stop) (p1.evalY p1.stop) = souriauRay tail1.startX tail1.startY := by
        change souriauRay (p1.evalX p1.stop) (p1.evalY p1.stop) = souriauRay (n1.evalX n1.start) (n1.evalY n1.start)
        rw [x1, y1]
      have hJ2 : souriauRay (p2.evalX p2.stop) (p2.evalY p2.stop) = souriauRay tail2.startX tail2.startY := by
        change souriauRay (p2.evalX p2.stop) (p2.evalY p2.stop) = souriauRay (n2.evalX n2.start) (n2.evalY n2.start)
        rw [x2, y2]
      have hS1 : (LagrangianPath.cons p1 n1 b1 x1 y1 tail1).startX = p1.evalX p1.start := rfl
      have hS1Y : (LagrangianPath.cons p1 n1 b1 x1 y1 tail1).startY = p1.evalY p1.start := rfl
      have hS2 : (LagrangianPath.cons p2 n2 b2 x2 y2 tail2).startX = p2.evalX p2.start := rfl
      have hS2Y : (LagrangianPath.cons p2 n2 b2 x2 y2 tail2).startY = p2.evalY p2.start := rfl
      have hE1 : (LagrangianPath.cons p1 n1 b1 x1 y1 tail1).stopX = tail1.stopX := rfl
      have hE1Y : (LagrangianPath.cons p1 n1 b1 x1 y1 tail1).stopY = tail1.stopY := rfl
      have hE2 : (LagrangianPath.cons p2 n2 b2 x2 y2 tail2).stopX = tail2.stopX := rfl
      have hE2Y : (LagrangianPath.cons p2 n2 b2 x2 y2 tail2).stopY = tail2.stopY := rfl
      rw [hStep, pieceSouriauEdge_directSum_rawIndex p1 p2 hS hE, ih,
        pathSouriauChain_cons_rawIndex, pathSouriauChain_cons_rawIndex,
        hJ1, hJ2, hS1, hS1Y, hS2, hS2Y, hE1, hE1Y, hE2, hE2Y]
      ring1

/-- Exact direct-sum additivity: `maslovIndex (path1 ⊕ path2) = maslovIndex path1 + maslovIndex path2`. -/
theorem maslovIndex_directSum {m n : Nat}
    {p1 : LagrangianPiece m} {t1 : List (LagrangianPiece m)}
    {p2 : LagrangianPiece n} {t2 : List (LagrangianPiece n)}
    {path1 : LagrangianPath (p1 :: t1)} {path2 : LagrangianPath (p2 :: t2)}
    (mesh : LagrangianPath.SameMesh path1 path2)
    (gA1 gB1 gA2 gB2 : Rational)
    (gA1Pos : 0 < gA1) (gB1Pos : 0 < gB1) (gA2Pos : 0 < gA2) (gB2Pos : 0 < gB2)
    (gapA1 : ∀ v, gA1 * Norm.vector v ≤ Norm.vector (matrixVector path1.startX v))
    (gapB1 : ∀ v, gB1 * Norm.vector v ≤ Norm.vector (matrixVector path1.stopX v))
    (gapA2 : ∀ v, gA2 * Norm.vector v ≤ Norm.vector (matrixVector path2.startX v))
    (gapB2 : ∀ v, gB2 * Norm.vector v ≤ Norm.vector (matrixVector path2.stopX v))
    (gAD gBD : Rational) (gADPos : 0 < gAD) (gBDPos : 0 < gBD)
    (gapAD : ∀ v, gAD * Norm.vector v ≤ Norm.vector (matrixVector (LagrangianPath.directSum mesh).startX v))
    (gapBD : ∀ v, gBD * Norm.vector v ≤ Norm.vector (matrixVector (LagrangianPath.directSum mesh).stopX v)) :
    maslovIndex (LagrangianPath.directSum mesh) gAD gBD gADPos gBDPos gapAD gapBD =
      maslovIndex path1 gA1 gB1 gA1Pos gB1Pos gapA1 gapB1 +
        maslovIndex path2 gA2 gB2 gA2Pos gB2Pos gapA2 gapB2 := by
  have hStartEq : (LagrangianPath.directSum mesh).startX =
      block path1.startX (Rectangular.ofFn fun _ _ => 0) (Rectangular.ofFn fun _ _ => 0) path2.startX ∧
      (LagrangianPath.directSum mesh).startY =
      block path1.startY (Rectangular.ofFn fun _ _ => 0) (Rectangular.ofFn fun _ _ => 0) path2.startY := by
    cases mesh with
    | single hS _ =>
        constructor
        · change Evaluation.evalMatrix ⟨p1.start, 0⟩ (directSumPolyMatrix p1.xEntries p2.xEntries) =
            block (Evaluation.evalMatrix ⟨p1.start, 0⟩ p1.xEntries) (Rectangular.ofFn fun _ _ => 0)
              (Rectangular.ofFn fun _ _ => 0) (Evaluation.evalMatrix ⟨p2.start, 0⟩ p2.xEntries)
          rw [eval_directSumPolyMatrix, hS]
        · change Evaluation.evalMatrix ⟨p1.start, 0⟩ (directSumPolyMatrix p1.yEntries p2.yEntries) =
            block (Evaluation.evalMatrix ⟨p1.start, 0⟩ p1.yEntries) (Rectangular.ofFn fun _ _ => 0)
              (Rectangular.ofFn fun _ _ => 0) (Evaluation.evalMatrix ⟨p2.start, 0⟩ p2.yEntries)
          rw [eval_directSumPolyMatrix, hS]
    | cons hS _ _ =>
        constructor
        · change Evaluation.evalMatrix ⟨p1.start, 0⟩ (directSumPolyMatrix p1.xEntries p2.xEntries) =
            block (Evaluation.evalMatrix ⟨p1.start, 0⟩ p1.xEntries) (Rectangular.ofFn fun _ _ => 0)
              (Rectangular.ofFn fun _ _ => 0) (Evaluation.evalMatrix ⟨p2.start, 0⟩ p2.xEntries)
          rw [eval_directSumPolyMatrix, hS]
        · change Evaluation.evalMatrix ⟨p1.start, 0⟩ (directSumPolyMatrix p1.yEntries p2.yEntries) =
            block (Evaluation.evalMatrix ⟨p1.start, 0⟩ p1.yEntries) (Rectangular.ofFn fun _ _ => 0)
              (Rectangular.ofFn fun _ _ => 0) (Evaluation.evalMatrix ⟨p2.start, 0⟩ p2.yEntries)
          rw [eval_directSumPolyMatrix, hS]
  have hStopEq : (LagrangianPath.directSum mesh).stopX =
      block path1.stopX (Rectangular.ofFn fun _ _ => 0) (Rectangular.ofFn fun _ _ => 0) path2.stopX ∧
      (LagrangianPath.directSum mesh).stopY =
      block path1.stopY (Rectangular.ofFn fun _ _ => 0) (Rectangular.ofFn fun _ _ => 0) path2.stopY := by
    have ⟨hS1, hS2, hXE, hYE⟩ := directSum_lastPiece mesh
    constructor
    · unfold LagrangianPath.stopX LagrangianPiece.evalX
      rw [hS1, hXE, eval_directSumPolyMatrix, hS2]
    · unfold LagrangianPath.stopY LagrangianPiece.evalY
      rw [hS1, hYE, eval_directSumPolyMatrix, hS2]
  let L1 := maslovLoop path1 gA1 gB1 gA1Pos gB1Pos gapA1 gapB1
  let L2 := maslovLoop path2 gA2 gB2 gA2Pos gB2Pos gapA2 gapB2
  let LD := maslovLoop (LagrangianPath.directSum mesh) gAD gBD gADPos gBDPos gapAD gapBD
  have hCapProd (X1 Y1 : SquareMatrix Canonical m) (iso1 : IsIsotropic X1 Y1)
      (X2 Y2 : SquareMatrix Canonical n) (iso2 : IsIsotropic X2 Y2)
      (g1 g2 gD : Rational) (g1Pos : 0 < g1) (g2Pos : 0 < g2) (gDPos : 0 < gD)
      (gp1 : ∀ v, g1 * Norm.vector v ≤ Norm.vector (matrixVector X1 v))
      (gp2 : ∀ v, g2 * Norm.vector v ≤ Norm.vector (matrixVector X2 v))
      (isoD : IsIsotropic (block X1 (Rectangular.ofFn fun _ _ => 0) (Rectangular.ofFn fun _ _ => 0) X2)
        (block Y1 (Rectangular.ofFn fun _ _ => 0) (Rectangular.ofFn fun _ _ => 0) Y2))
      (gpD : ∀ v, gD * Norm.vector v ≤ Norm.vector (matrixVector
        (block X1 (Rectangular.ofFn fun _ _ => 0) (Rectangular.ofFn fun _ _ => 0) X2) v))
      (fwd : Bool) :
      (capSouriauEdge _ _ isoD gD gDPos gpD fwd).rawIndex =
        (capSouriauEdge X1 Y1 iso1 g1 g1Pos gp1 fwd).rawIndex +
        (capSouriauEdge X2 Y2 iso2 g2 g2Pos gp2 fwd).rawIndex -
          ClearEdge.productVertexCorrection
            (capSouriauEdge X1 Y1 iso1 g1 g1Pos gp1 fwd).startVal
            (capSouriauEdge X2 Y2 iso2 g2 g2Pos gp2 fwd).startVal +
          ClearEdge.productVertexCorrection
            (capSouriauEdge X1 Y1 iso1 g1 g1Pos gp1 fwd).stopVal
            (capSouriauEdge X2 Y2 iso2 g2 g2Pos gp2 fwd).stopVal := by
    let eD := capSouriauEdge _ _ isoD gD gDPos gpD fwd
    let e1 := capSouriauEdge X1 Y1 iso1 g1 g1Pos gp1 fwd
    let e2 := capSouriauEdge X2 Y2 iso2 g2 g2Pos gp2 fwd
    have hL : e1.lower = e2.lower :=
      (capSouriauEdge_lower _ _ _ _ _ _ _).trans (capSouriauEdge_lower _ _ _ _ _ _ _).symm
    have hU : e1.upper = e2.upper :=
      (capSouriauEdge_upper _ _ _ _ _ _ _).trans (capSouriauEdge_upper _ _ _ _ _ _ _).symm
    have hF : e1.forward = e2.forward :=
      (capSouriauEdge_forward _ _ _ _ _ _ _).trans (capSouriauEdge_forward _ _ _ _ _ _ _).symm
    let eP := e1.mul e2 hL hU hF
    have hEval (s : Rational) : eD.evalAt s = eP.evalAt s := by
      dsimp only [eD, eP, e1, e2]
      rw [capSouriauEdge_evalAt, mulEdge_evalAt, capSouriauEdge_evalAt, capSouriauEdge_evalAt]
      have hSc : SquareMatrix.Arithmetic.scale (⟨s, 0⟩ : Canonical)
          (block Y1 (Rectangular.ofFn fun _ _ => 0) (Rectangular.ofFn fun _ _ => 0) Y2) =
          block (SquareMatrix.Arithmetic.scale ⟨s, 0⟩ Y1) (Rectangular.ofFn fun _ _ => 0)
            (Rectangular.ofFn fun _ _ => 0) (SquareMatrix.Arithmetic.scale ⟨s, 0⟩ Y2) := by
        apply SquareMatrix.matrix_ext; intro r c
        rw [SquareMatrix.Arithmetic.scale_apply]
        by_cases hr : r.val < m
        · have hR : r = Fin.castAdd n ⟨r.val, hr⟩ := Fin.ext rfl; rw [hR]
          by_cases hc : c.val < m
          · have hC : c = Fin.castAdd n ⟨c.val, hc⟩ := Fin.ext rfl
            rw [hC, block_ll, block_ll, SquareMatrix.Arithmetic.scale_apply]
          · have hcGe : m ≤ c.val := Nat.le_of_not_lt hc
            have hC : c = Fin.natAdd m ⟨c.val - m, Nat.sub_lt_left_of_lt_add hcGe c.isLt⟩ :=
              Fin.ext (Nat.add_sub_of_le hcGe).symm
            rw [hC, block_lr, block_lr, Rectangular.ofFn_apply, mul_zero]
        · have hrGe : m ≤ r.val := Nat.le_of_not_lt hr
          have hR : r = Fin.natAdd m ⟨r.val - m, Nat.sub_lt_left_of_lt_add hrGe r.isLt⟩ :=
            Fin.ext (Nat.add_sub_of_le hrGe).symm; rw [hR]
          by_cases hc : c.val < m
          · have hC : c = Fin.castAdd n ⟨c.val, hc⟩ := Fin.ext rfl
            rw [hC, block_rl, block_rl, Rectangular.ofFn_apply, mul_zero]
          · have hcGe : m ≤ c.val := Nat.le_of_not_lt hc
            have hC : c = Fin.natAdd m ⟨c.val - m, Nat.sub_lt_left_of_lt_add hcGe c.isLt⟩ :=
              Fin.ext (Nat.add_sub_of_le hcGe).symm
            rw [hC, block_rr, block_rr, SquareMatrix.Arithmetic.scale_apply]
      rw [hSc, souriauRay_blockDiag]
    have hRaw : eD.rawIndex = eP.rawIndex :=
      rawIndex_eq_of_evalAt_eq eD eP
        ((capSouriauEdge_lower _ _ _ _ _ _ _).trans
          ((mulEdge_lower _ _ _ _ _).trans (capSouriauEdge_lower _ _ _ _ _ _ _)).symm)
        ((capSouriauEdge_upper _ _ _ _ _ _ _).trans
          ((mulEdge_upper _ _ _ _ _).trans (capSouriauEdge_upper _ _ _ _ _ _ _)).symm)
        ((capSouriauEdge_forward _ _ _ _ _ _ _).trans
          ((mulEdge_forward _ _ _ _ _).trans (capSouriauEdge_forward _ _ _ _ _ _ _)).symm)
        hEval
    rw [hRaw, e1.mul_rawIndex e2 hL hU hF]
  have hCorrReal (a b : Rational) :
      ClearEdge.productVertexCorrection ⟨a, 0⟩ ⟨b, 0⟩ = (Data.Rat.Sign.Jump.signJump 1 0 : Int) := by
    unfold ClearEdge.productVertexCorrection
    change (Data.Rat.Sign.Jump.signJump 1 ((a * 0 + 0 * b) * (0 * 0)) : Int) = _
    rw [show (a * 0 + 0 * b) * (0 * 0) = 0 by ring1]
  have hRaw : LD.rawWinding = L1.rawWinding + L2.rawWinding := by
    dsimp only [LD, L1, L2]
    rw [maslovLoop_rawWinding, maslovLoop_rawWinding, maslovLoop_rawWinding,
      pathSouriauChain_directSum_rawIndex mesh]
    have isoBD : IsIsotropic
        (block path1.stopX (Rectangular.ofFn fun _ _ => 0) (Rectangular.ofFn fun _ _ => 0) path2.stopX)
        (block path1.stopY (Rectangular.ofFn fun _ _ => 0) (Rectangular.ofFn fun _ _ => 0) path2.stopY) := by
      rw [← hStopEq.1, ← hStopEq.2]; exact (LagrangianPath.directSum mesh).lastPiece.isotropic _
    have isoAD : IsIsotropic
        (block path1.startX (Rectangular.ofFn fun _ _ => 0) (Rectangular.ofFn fun _ _ => 0) path2.startX)
        (block path1.startY (Rectangular.ofFn fun _ _ => 0) (Rectangular.ofFn fun _ _ => 0) path2.startY) := by
      rw [← hStartEq.1, ← hStartEq.2]; exact (LagrangianPath.directSumHead mesh).isotropic _
    have hCapB := capSouriauEdge_rawIndex_eq hStopEq.1 hStopEq.2
      (stop_isotropic (LagrangianPath.directSum mesh)) isoBD gBD gBD gBDPos gBDPos
      gapBD (by rw [← hStopEq.1]; exact gapBD) false
    have hCapA := capSouriauEdge_rawIndex_eq hStartEq.1 hStartEq.2
      (start_isotropic (LagrangianPath.directSum mesh)) isoAD gAD gAD gADPos gADPos
      gapAD (by rw [← hStartEq.1]; exact gapAD) true
    rw [hCapB, hCapA,
      hCapProd path1.stopX path1.stopY (stop_isotropic path1)
        path2.stopX path2.stopY (stop_isotropic path2)
        gB1 gB2 gBD gB1Pos gB2Pos gBDPos gapB1 gapB2 isoBD _ false,
      hCapProd path1.startX path1.startY (start_isotropic path1)
        path2.startX path2.startY (start_isotropic path2)
        gA1 gA2 gAD gA1Pos gA2Pos gADPos gapA1 gapA2 isoAD _ true,
      capSouriauEdge_startVal_false, capSouriauEdge_startVal_false,
      capSouriauEdge_stopVal_false, capSouriauEdge_stopVal_false,
      capSouriauEdge_startVal_true, capSouriauEdge_startVal_true,
      capSouriauEdge_stopVal_true, capSouriauEdge_stopVal_true,
      hCorrReal, hCorrReal]
    ring1
  have h4 := LD.rawWinding_eq_four_mul_winding
  have h41 := L1.rawWinding_eq_four_mul_winding
  have h42 := L2.rawWinding_eq_four_mul_winding
  rw [hRaw, h41, h42] at h4
  rw [maslovIndex_eq_winding, maslovIndex_eq_winding, maslovIndex_eq_winding]
  change LD.winding = L1.winding + L2.winding
  omega0

/-- Exact concatenation additivity for closed Lagrangian loops, with no endpoint transversality assumptions. -/
theorem closedMaslovIndex_concat {n : Nat}
    {p1 : LagrangianPiece n} {t1 : List (LagrangianPiece n)}
    {p2 : LagrangianPiece n} {t2 : List (LagrangianPiece n)}
    (first : LagrangianPath (p1 :: t1)) (second : LagrangianPath (p2 :: t2))
    (hB : first.stopParam = second.startParam)
    (hX : first.stopX = second.startX) (hY : first.stopY = second.startY)
    (c1 : souriauRay first.stopX first.stopY = souriauRay first.startX first.startY)
    (c2 : souriauRay second.stopX second.stopY = souriauRay second.startX second.startY) :
    let both := first.concat second hB hX hY
    have hClose : souriauRay both.stopX both.stopY = souriauRay both.startX both.startY := by
      have hStartX : both.startX = first.startX := by cases first <;> rfl
      have hStartY : both.startY = first.startY := by cases first <;> rfl
      have hStopX : both.stopX = second.stopX := by
        unfold LagrangianPath.stopX; rw [first.concat_lastPiece second hB hX hY]
      have hStopY : both.stopY = second.stopY := by
        unfold LagrangianPath.stopY; rw [first.concat_lastPiece second hB hX hY]
      rw [hStartX, hStartY, hStopX, hStopY, c2, ← hX, ← hY, c1]
    closedMaslovIndex both hClose = closedMaslovIndex first c1 + closedMaslovIndex second c2 := by
  intro both hClose
  let L : ClosedLoop := ⟨souriauRay both.startX both.startY, ClearChain.transportStop hClose (pathSouriauChain both)⟩
  let L1 : ClosedLoop := ⟨souriauRay first.startX first.startY, ClearChain.transportStop c1 (pathSouriauChain first)⟩
  let L2 : ClosedLoop := ⟨souriauRay second.startX second.startY, ClearChain.transportStop c2 (pathSouriauChain second)⟩
  have h4 := L.rawWinding_eq_four_mul_winding
  have h41 := L1.rawWinding_eq_four_mul_winding
  have h42 := L2.rawWinding_eq_four_mul_winding
  have hR : L.rawWinding = L1.rawWinding + L2.rawWinding := by
    dsimp only [L, L1, L2, ClosedLoop.rawWinding]
    rw [transportStop_rawIndex, transportStop_rawIndex, transportStop_rawIndex]
    exact pathSouriauChain_concat_rawIndex first second hB hX hY
  rw [closedMaslovIndex_eq_rawIndex, closedMaslovIndex_eq_rawIndex, closedMaslovIndex_eq_rawIndex]
  have e : L.rawWinding = (pathSouriauChain both).rawIndex := transportStop_rawIndex _ _
  have e1 : L1.rawWinding = (pathSouriauChain first).rawIndex := transportStop_rawIndex _ _
  have e2 : L2.rawWinding = (pathSouriauChain second).rawIndex := transportStop_rawIndex _ _
  have w : L.winding = L.rawWinding / 4 := rfl
  have w1 : L1.winding = L1.rawWinding / 4 := rfl
  have w2 : L2.winding = L2.rawWinding / 4 := rfl
  rw [← e, ← e1, ← e2, ← w, ← w1, ← w2]
  rw [hR, h41, h42] at h4
  omega0

/-- Exact direct-sum additivity for closed Lagrangian loops, with no endpoint transversality assumptions. -/
theorem closedMaslovIndex_directSum {m n : Nat}
    {p1 : LagrangianPiece m} {t1 : List (LagrangianPiece m)}
    {p2 : LagrangianPiece n} {t2 : List (LagrangianPiece n)}
    {path1 : LagrangianPath (p1 :: t1)} {path2 : LagrangianPath (p2 :: t2)}
    (mesh : LagrangianPath.SameMesh path1 path2)
    (c1 : souriauRay path1.stopX path1.stopY = souriauRay path1.startX path1.startY)
    (c2 : souriauRay path2.stopX path2.stopY = souriauRay path2.startX path2.startY) :
    let both := LagrangianPath.directSum mesh
    have hClose : souriauRay both.stopX both.stopY = souriauRay both.startX both.startY := by
      have hStart : both.startX =
          block path1.startX (Rectangular.ofFn fun _ _ => 0) (Rectangular.ofFn fun _ _ => 0) path2.startX ∧
          both.startY =
          block path1.startY (Rectangular.ofFn fun _ _ => 0) (Rectangular.ofFn fun _ _ => 0) path2.startY := by
        cases mesh with
        | single hS _ =>
          constructor
          · change Evaluation.evalMatrix ⟨p1.start, 0⟩ (directSumPolyMatrix p1.xEntries p2.xEntries) =
              block (Evaluation.evalMatrix ⟨p1.start, 0⟩ p1.xEntries) (Rectangular.ofFn fun _ _ => 0)
                (Rectangular.ofFn fun _ _ => 0) (Evaluation.evalMatrix ⟨p2.start, 0⟩ p2.xEntries)
            rw [eval_directSumPolyMatrix, hS]
          · change Evaluation.evalMatrix ⟨p1.start, 0⟩ (directSumPolyMatrix p1.yEntries p2.yEntries) =
              block (Evaluation.evalMatrix ⟨p1.start, 0⟩ p1.yEntries) (Rectangular.ofFn fun _ _ => 0)
                (Rectangular.ofFn fun _ _ => 0) (Evaluation.evalMatrix ⟨p2.start, 0⟩ p2.yEntries)
            rw [eval_directSumPolyMatrix, hS]
        | cons hS _ _ =>
          constructor
          · change Evaluation.evalMatrix ⟨p1.start, 0⟩ (directSumPolyMatrix p1.xEntries p2.xEntries) =
              block (Evaluation.evalMatrix ⟨p1.start, 0⟩ p1.xEntries) (Rectangular.ofFn fun _ _ => 0)
                (Rectangular.ofFn fun _ _ => 0) (Evaluation.evalMatrix ⟨p2.start, 0⟩ p2.xEntries)
            rw [eval_directSumPolyMatrix, hS]
          · change Evaluation.evalMatrix ⟨p1.start, 0⟩ (directSumPolyMatrix p1.yEntries p2.yEntries) =
              block (Evaluation.evalMatrix ⟨p1.start, 0⟩ p1.yEntries) (Rectangular.ofFn fun _ _ => 0)
                (Rectangular.ofFn fun _ _ => 0) (Evaluation.evalMatrix ⟨p2.start, 0⟩ p2.yEntries)
            rw [eval_directSumPolyMatrix, hS]
      have hStop : both.stopX =
          block path1.stopX (Rectangular.ofFn fun _ _ => 0) (Rectangular.ofFn fun _ _ => 0) path2.stopX ∧
          both.stopY =
          block path1.stopY (Rectangular.ofFn fun _ _ => 0) (Rectangular.ofFn fun _ _ => 0) path2.stopY := by
        have ⟨hS1, hS2, hXE, hYE⟩ := directSum_lastPiece mesh
        exact ⟨by unfold LagrangianPath.stopX LagrangianPiece.evalX; rw [hS1, hXE, eval_directSumPolyMatrix, hS2],
               by unfold LagrangianPath.stopY LagrangianPiece.evalY; rw [hS1, hYE, eval_directSumPolyMatrix, hS2]⟩
      rw [hStart.1, hStart.2, hStop.1, hStop.2, souriauRay_blockDiag, souriauRay_blockDiag, c1, c2]
    closedMaslovIndex both hClose = closedMaslovIndex path1 c1 + closedMaslovIndex path2 c2 := by
  intro both hClose
  let L : ClosedLoop := ⟨souriauRay both.startX both.startY, ClearChain.transportStop hClose (pathSouriauChain both)⟩
  let L1 : ClosedLoop := ⟨souriauRay path1.startX path1.startY, ClearChain.transportStop c1 (pathSouriauChain path1)⟩
  let L2 : ClosedLoop := ⟨souriauRay path2.startX path2.startY, ClearChain.transportStop c2 (pathSouriauChain path2)⟩
  have h4 := L.rawWinding_eq_four_mul_winding
  have h41 := L1.rawWinding_eq_four_mul_winding
  have h42 := L2.rawWinding_eq_four_mul_winding
  have hR : L.rawWinding = L1.rawWinding + L2.rawWinding := by
    dsimp only [L, L1, L2, ClosedLoop.rawWinding]
    rw [transportStop_rawIndex, transportStop_rawIndex, transportStop_rawIndex,
      pathSouriauChain_directSum_rawIndex mesh]
    have hCorr : ClearEdge.productVertexCorrection (souriauRay path1.stopX path1.stopY)
        (souriauRay path2.stopX path2.stopY) =
        ClearEdge.productVertexCorrection (souriauRay path1.startX path1.startY)
        (souriauRay path2.startX path2.startY) :=
      congrArg₂ ClearEdge.productVertexCorrection c1 c2
    rw [hCorr]
    ring1
  rw [closedMaslovIndex_eq_rawIndex, closedMaslovIndex_eq_rawIndex, closedMaslovIndex_eq_rawIndex]
  have e : L.rawWinding = (pathSouriauChain both).rawIndex := transportStop_rawIndex _ _
  have e1 : L1.rawWinding = (pathSouriauChain path1).rawIndex := transportStop_rawIndex _ _
  have e2 : L2.rawWinding = (pathSouriauChain path2).rawIndex := transportStop_rawIndex _ _
  have w : L.winding = L.rawWinding / 4 := rfl
  have w1 : L1.winding = L1.rawWinding / 4 := rfl
  have w2 : L2.winding = L2.rawWinding / 4 := rfl
  rw [← e, ← e1, ← e2, ← w, ← w1, ← w2]
  rw [hR, h41, h42] at h4
  omega0

end Purelib.LinearAlgebra.SpectralFlow.Maslov
