module

public import Purelib.LinearAlgebra.SpectralFlow.Maslov.Basic
public import Purelib.LinearAlgebra.SpectralFlow.Algebra
public import Purelib.LinearAlgebra.SpectralFlow.Crossings.HigherOrder
import Purelib.Data.Gaussian.Field
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Polynomial.Dense.Rational.CauchyIndex.Affine
import Purelib.Polynomial.Dense.Rational.CauchyIndex.Basic
import Purelib.Tactic.Ring

/-! Equivalence of the constructive finite Maslov index with `Cayley` and `SpectralFlow` on
Hermitian graph paths `(H(t), I_n)`. -/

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
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.LinearAlgebra.Gaussian
open Purelib.LinearAlgebra.PolynomialMatrix
open Purelib.LinearAlgebra.Symplectic
open Purelib.LinearAlgebra.SpectralFlow.Crossings
open Purelib.LinearAlgebra.SpectralFlow.Suspension hiding PolyMatrix
open Purelib.LinearAlgebra.SpectralFlow.Cayley
open Purelib.LinearAlgebra.SpectralFlow.Algebra
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian.Components (realPart imagPart eval_realPart eval_imagPart)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.Pair.Product (eval_productReal eval_productImag)
open Purelib.Polynomial.Dense.Rational.CauchyIndex.Basic
  (cauchyIndex2_constants cauchyIndex2_eq_of_eval_eq cauchyIndex2_neg_denominator
   cauchyIndex2_reverse cauchyIndex2_add)
open Purelib.Polynomial.Dense.Rational.CauchyIndex.Basic.Sturm (cauchyIndex2)
open Purelib.Polynomial.Dense.Rational.CauchyIndex.Affine (cauchyIndex2_affine)
open Purelib.Polynomial.Dense.Rational.Substitution.Affine (subst subst_eval)
open Purelib.Polynomial.Winding.Path

/-! ## Equivalence with `Cayley` and `SpectralFlow` on Hermitian graph paths `(H(t), I_n)` -/

/-- Lift one certified Hermitian `RawPiece n` to a `LagrangianPiece n` via the graph `(H(t), I_n)`. -/
@[expose] def ofHermitianPiece {n : Nat} (piece : RawPiece n)
    (hOrd : piece.start < piece.stop) (hHerm : CoefficientHermitian piece) : LagrangianPiece n where
  start := piece.start
  stop := piece.stop
  ordered := hOrd
  xEntries := piece.entries
  yEntries := constPolyMatrix identity
  isotropic := fun t => by
    rw [eval_constPolyMatrix]
    exact isIsotropic_ofHermitian (piece.eval_hermitian hHerm t)
  gap := 1
  gap_pos := by decide
  gap_lower := fun t _ v => by
    rw [eval_constPolyMatrix, one_mul]
    have hId : matrixVector (identity : SquareMatrix Canonical n) v = v := by
      apply Data.Vector.Basic.vector_ext; intro r
      rw [matrixVector_apply]
      have eq1 : sumFin (fun k => identity r k * v k) = sumFin (fun k => if k = r then v r else 0) := by
        apply sumFin_congr; intro k; unfold identity; rw [matrixOfFn_apply]
        by_cases h : k = r
        · subst h; rw [ite_eq_left rfl, ite_eq_left rfl, one_mul]
        · rw [ite_eq_right (Ne.symm h), ite_eq_right h, zero_mul]
      rw [eq1, sumFin_ite_eq]
    rw [hId]
    have h := add_le_add_direct
      (Norm.vector_nonnegative (matrixVector (Evaluation.evalMatrix ⟨t, 0⟩ piece.entries) v))
      (Basic.le_refl (Norm.vector v))
    rwa [zero_add] at h

/-- Head piece of the lifted Hermitian graph `LagrangianPath`. -/
@[expose] def ofHermitianHead {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    (chain : Chain (piece :: tail)) : LagrangianPiece n :=
  match chain with
  | .single hOrd hHerm => ofHermitianPiece piece hOrd hHerm
  | .cons hOrd hHerm _ _ _ => ofHermitianPiece piece hOrd hHerm

/-- Trailing pieces of the lifted Hermitian graph `LagrangianPath`. -/
@[expose] def ofHermitianTail {n : Nat} : {pieces : List (RawPiece n)} →
    Chain pieces → List (LagrangianPiece n)
  | _, .single _ _ => []
  | _, .cons _ _ _ _ rest => ofHermitianHead rest :: ofHermitianTail rest

/-- Lift any validated Hermitian `Chain (piece :: tail)` to a `LagrangianPath` via `(H(t), I_n)`. -/
@[expose] def ofHermitianChain {n : Nat} : {piece : RawPiece n} → {tail : List (RawPiece n)} →
    (chain : Chain (piece :: tail)) → LagrangianPath (ofHermitianHead chain :: ofHermitianTail chain)
  | piece, [], .single hOrd hHerm => .single (ofHermitianPiece piece hOrd hHerm)
  | piece, next :: rest, .cons hOrd hHerm hB hE tailChain =>
      .cons (ofHermitianPiece piece hOrd hHerm) (ofHermitianHead tailChain)
        (by cases tailChain <;> exact hB)
        (by
          cases tailChain with
          | single _ _ =>
              apply SquareMatrix.matrix_ext; intro r c; exact hE r c
          | cons _ _ _ _ _ =>
              apply SquareMatrix.matrix_ext; intro r c; exact hE r c)
        (by
          cases tailChain <;>
            exact (eval_constPolyMatrix identity _).trans (eval_constPolyMatrix identity _).symm)
        (ofHermitianChain tailChain)

/-- Last piece of `ofHermitianChain chain` has `xEntries = chain.lastPiece.entries` and
`yEntries = constPolyMatrix identity`. -/
theorem ofHermitianChain_lastPiece {n : Nat} : {piece : RawPiece n} → {tail : List (RawPiece n)} →
    (chain : Chain (piece :: tail)) →
    (ofHermitianChain chain).lastPiece.stop = chain.lastPiece.stop ∧
    (ofHermitianChain chain).lastPiece.xEntries = chain.lastPiece.entries ∧
    (ofHermitianChain chain).lastPiece.yEntries = constPolyMatrix identity
  | _, [], .single _ _ => ⟨rfl, rfl, rfl⟩
  | _, _ :: _, .cons _ _ _ _ rest => ofHermitianChain_lastPiece rest

/-- `ofHermitianChain` start `X` equals `piece.eval piece.start`. -/
theorem ofHermitianChain_startX {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    (chain : Chain (piece :: tail)) :
    (ofHermitianChain chain).startX = piece.eval piece.start := by
  cases chain <;> rfl

/-- `ofHermitianChain` stop `X` equals `chain.lastPiece.eval chain.lastPiece.stop`. -/
theorem ofHermitianChain_stopX {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    (chain : Chain (piece :: tail)) :
    (ofHermitianChain chain).stopX = chain.lastPiece.eval chain.lastPiece.stop := by
  have ⟨hStop, hX, _⟩ := ofHermitianChain_lastPiece chain
  unfold LagrangianPath.stopX LagrangianPiece.evalX
  rw [hStop, hX]
  rfl

/-- Pointwise evaluation equality between `pieceSouriauEdge (ofHermitianPiece piece ...)` and the squared
Cayley bottom edge `det(H(t) - i I)^2`. -/
private theorem pieceSouriauEdge_ofHermitian_eval {n : Nat} (piece : RawPiece n)
    (hOrd : piece.start < piece.stop) (hHerm : CoefficientHermitian piece) (t : Rational) :
    (pieceSouriauEdge (ofHermitianPiece piece hOrd hHerm)).evalAt t =
      ((pieceHorizontalEdge piece hOrd hHerm (-1) (by decide) true).mul
        (pieceHorizontalEdge piece hOrd hHerm (-1) (by decide) true) rfl rfl rfl).evalAt t := by
  rw [pieceSouriauEdge_evalAt, mulEdge_evalAt, pieceHorizontalEdge_evalAt]
  change souriauRay (piece.eval t) (Evaluation.evalMatrix ⟨t, 0⟩ (constPolyMatrix identity)) =
    scalarDeterminant n (shifted (piece.eval t) ⟨0, -(-1)⟩) *
      scalarDeterminant n (shifted (piece.eval t) ⟨0, -(-1)⟩)
  rw [eval_constPolyMatrix, souriauRay_ofHermitian (piece.eval_hermitian hHerm t),
    show (-(-1 : Rational)) = 1 by decide]

/-- On any validated Hermitian path, `maslovIndex (ofHermitianChain chain)` equals `cayleyWinding chain`. -/
theorem maslovIndex_ofHermitianChain {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    (chain : Chain (piece :: tail))
    (gA gB : Rational) (gAPos : 0 < gA) (gBPos : 0 < gB)
    (gapA : ∀ v, gA * Norm.vector v ≤ Norm.vector (matrixVector (piece.eval piece.start) v))
    (gapB : ∀ v, gB * Norm.vector v ≤ Norm.vector (matrixVector (chain.lastPiece.eval chain.lastPiece.stop) v)) :
    maslovIndex (ofHermitianChain chain) gA gB gAPos gBPos
      (by rw [ofHermitianChain_startX]; exact gapA)
      (by rw [ofHermitianChain_stopX]; exact gapB) =
      cayleyWinding chain gA gB gAPos gBPos gapA gapB := by
  rw [cayleyWinding_eq_suspensionWinding chain gA gB gAPos gBPos gapA gapB 1 (by decide),
    suspensionWinding_eq_winding, maslovIndex_eq_winding]
  apply ClosedLoop.winding_eq_of_rawWinding_eq
  rw [maslovLoop_rawWinding,
    suspensionLoop_rawWinding chain gA gB gAPos gBPos gapA gapB 1 (by decide)]
  have hPieceRaw (p : RawPiece n) (hO : p.start < p.stop) (hH : CoefficientHermitian p) :
      (pieceSouriauEdge (ofHermitianPiece p hO hH)).rawIndex =
        2 * (pieceHorizontalEdge p hO hH (-1) (by decide) true).rawIndex -
          ClearEdge.productVertexCorrection
            (scalarDeterminant n (shifted (p.eval p.start) ⟨0, 1⟩))
            (scalarDeterminant n (shifted (p.eval p.start) ⟨0, 1⟩)) +
          ClearEdge.productVertexCorrection
            (scalarDeterminant n (shifted (p.eval p.stop) ⟨0, 1⟩))
            (scalarDeterminant n (shifted (p.eval p.stop) ⟨0, 1⟩)) := by
    let eS := pieceSouriauEdge (ofHermitianPiece p hO hH)
    let eB := pieceHorizontalEdge p hO hH (-1) (by decide) true
    let eSq := eB.mul eB rfl rfl rfl
    have hEval : ∀ t : Rational,
        eS.realPart.eval t = eSq.realPart.eval t ∧ eS.imagPart.eval t = eSq.imagPart.eval t := by
      intro t
      have h := pieceSouriauEdge_ofHermitian_eval p hO hH t
      exact ⟨congrArg Canonical.re h, congrArg Canonical.im h⟩
    have hRawEq : eS.rawIndex = eSq.rawIndex := by
      unfold ClearEdge.rawIndex ClearEdge.startParam ClearEdge.stopParam
      have hLF : eS.lower = p.start ∧ eS.upper = p.stop ∧ eS.forward = true :=
        ⟨pieceSouriauEdge_lower _, pieceSouriauEdge_upper _, pieceSouriauEdge_forward _⟩
      have hRF : eSq.lower = p.start ∧ eSq.upper = p.stop ∧ eSq.forward = true :=
        ⟨(mulEdge_lower _ _ _ _ _).trans (pieceHorizontalEdge_lower _ _ _ _ _ _),
         (mulEdge_upper _ _ _ _ _).trans (pieceHorizontalEdge_upper _ _ _ _ _ _),
         (mulEdge_forward _ _ _ _ _).trans (pieceHorizontalEdge_forward _ _ _ _ _ _)⟩
      rw [hLF.2.2, hRF.2.2, ite_eq_left rfl, ite_eq_left rfl, hLF.1, hLF.2.1, hRF.1, hRF.2.1]
      exact cauchyIndex2_eq_of_eval_eq _ _ _ _ _ _ (fun t => (hEval t).1) (fun t => (hEval t).2)
    have hBStart : eB.startVal = scalarDeterminant n (shifted (p.eval p.start) ⟨0, 1⟩) := by
      unfold ClearEdge.startVal ClearEdge.startParam eB
      rw [pieceHorizontalEdge_forward, ite_eq_left rfl, pieceHorizontalEdge_lower,
        pieceHorizontalEdge_evalAt, show (-(-1 : Rational)) = 1 by decide]
    have hBStop : eB.stopVal = scalarDeterminant n (shifted (p.eval p.stop) ⟨0, 1⟩) := by
      unfold ClearEdge.stopVal ClearEdge.stopParam eB
      rw [pieceHorizontalEdge_forward, ite_eq_left rfl, pieceHorizontalEdge_upper,
        pieceHorizontalEdge_evalAt, show (-(-1 : Rational)) = 1 by decide]
    rw [hRawEq, eB.mul_rawIndex eB rfl rfl rfl, hBStart, hBStop]
    ring1
  let rec hChainRaw : {p0 : RawPiece n} → {t0 : List (RawPiece n)} → (ch : Chain (p0 :: t0)) →
      (pathSouriauChain (ofHermitianChain ch)).rawIndex =
        2 * (bottomChain (-1) (by decide) ch).rawIndex -
          ClearEdge.productVertexCorrection
            (scalarDeterminant n (shifted (p0.eval p0.start) ⟨0, 1⟩))
            (scalarDeterminant n (shifted (p0.eval p0.start) ⟨0, 1⟩)) +
          ClearEdge.productVertexCorrection
            (scalarDeterminant n (shifted (ch.lastPiece.eval ch.lastPiece.stop) ⟨0, 1⟩))
            (scalarDeterminant n (shifted (ch.lastPiece.eval ch.lastPiece.stop) ⟨0, 1⟩))
    | p, [], .single hO hH => by
        change (pathSouriauChain (.single (ofHermitianPiece p hO hH))).rawIndex = _
        rw [pathSouriauChain_single_rawIndex, bottomChain_single_rawIndex, hPieceRaw p hO hH]
        rfl
    | p, nxt :: rest, .cons hO hH hB hE tailCh => by
        have hStep : (pathSouriauChain (ofHermitianChain (.cons hO hH hB hE tailCh))).rawIndex =
            (pieceSouriauEdge (ofHermitianPiece p hO hH)).rawIndex +
              (pathSouriauChain (ofHermitianChain tailCh)).rawIndex := by
          change (pathSouriauChain (.cons (ofHermitianPiece p hO hH) (ofHermitianHead tailCh) _ _ _
            (ofHermitianChain tailCh))).rawIndex = _
          rw [pathSouriauChain_cons_rawIndex]
        have hJoinEq : p.eval p.stop = nxt.eval nxt.start := SquareMatrix.matrix_ext hE
        have hLast : (Chain.cons hO hH hB hE tailCh).lastPiece = tailCh.lastPiece := rfl
        rw [hStep, hPieceRaw p hO hH, hChainRaw tailCh, bottomChain_cons_rawIndex, hJoinEq, hLast]
        ring1
  have hCapRaw (H : SquareMatrix Canonical n) (hH : IsHermitian H) (g : Rational) (gPos : 0 < g)
      (gap : ∀ v, g * Norm.vector v ≤ Norm.vector (matrixVector H v)) (fwd : Bool) :
      (capSouriauEdge H identity (isIsotropic_ofHermitian hH) g gPos gap fwd).rawIndex =
        (verticalCapEdge H hH g gPos gap 1 (by decide) (not fwd)).rawIndex -
          (if fwd = true then
            ClearEdge.productVertexCorrection ⟨(scalarDeterminant n H).re, 0⟩ ⟨(scalarDeterminant n H).re, 0⟩ -
            ClearEdge.productVertexCorrection
              (scalarDeterminant n (shifted H ⟨0, 1⟩)) (scalarDeterminant n (shifted H ⟨0, 1⟩))
          else
            ClearEdge.productVertexCorrection
              (scalarDeterminant n (shifted H ⟨0, 1⟩)) (scalarDeterminant n (shifted H ⟨0, 1⟩)) -
            ClearEdge.productVertexCorrection ⟨(scalarDeterminant n H).re, 0⟩ ⟨(scalarDeterminant n H).re, 0⟩) := by
    let eCap := capSouriauEdge H identity (isIsotropic_ofHermitian hH) g gPos gap fwd
    have hCapEval (s : Rational) :
        eCap.evalAt s = scalarDeterminant n (shifted H ⟨0, s⟩) * scalarDeterminant n (shifted H ⟨0, s⟩) := by
      dsimp only [eCap]
      rw [capSouriauEdge_evalAt]
      have hM : minusImag H (SquareMatrix.Arithmetic.scale ⟨s, 0⟩ identity) = shifted H ⟨0, s⟩ := by
        apply SquareMatrix.matrix_ext; intro r c
        rw [minusImag_apply, SquareMatrix.Arithmetic.scale_apply]
        unfold shifted; rw [SquareMatrix.add_apply, scaleIdentity_apply]
        unfold identity; rw [matrixOfFn_apply]
        by_cases h : r = c
        · rw [ite_eq_left h, ite_eq_left h, mul_one]
          apply congrArg (H r c + ·)
          apply Gaussian.Basic.ext
          · change 0 * s - (-1) * 0 = -0; ring1
          · change 0 * 0 + (-1) * s = -s; ring1
        · rw [ite_eq_right h, ite_eq_right h, mul_zero, mul_zero]
      have hP : plusImag H (SquareMatrix.Arithmetic.scale ⟨s, 0⟩ identity) = shifted H ⟨0, -s⟩ := by
        apply SquareMatrix.matrix_ext; intro r c
        rw [plusImag_apply, SquareMatrix.Arithmetic.scale_apply]
        unfold shifted; rw [SquareMatrix.add_apply, scaleIdentity_apply]
        unfold identity; rw [matrixOfFn_apply]
        by_cases h : r = c
        · rw [ite_eq_left h, ite_eq_left h, mul_one]
          apply congrArg (H r c + ·)
          apply Gaussian.Basic.ext
          · change 0 * s - 1 * 0 = -0; ring1
          · change 0 * 0 + 1 * s = -(-s); ring1
        · rw [ite_eq_right h, ite_eq_right h, mul_zero, mul_zero]
      unfold souriauRay
      rw [hM, hP, ← scalarDeterminant_adjoint, adjoint_shifted_imag hH s]
    let eM := detClearEdge (capMinusPoly H identity) 0 1 (by decide) fwd
      (g ^ n) (pow_pos_direct gPos n)
      (fun s _ => by
        rw [eval_capMinusPoly]
        exact det_minusImag_normSq_lower (isIsotropic_scale_real (isIsotropic_ofHermitian hH) s) gPos (fun v => by
          have h := add_le_add_direct (gap v)
            (Norm.vector_nonnegative (matrixVector (SquareMatrix.Arithmetic.scale ⟨s, 0⟩ identity) v))
          rwa [add_zero] at h))
    have hMEval (s : Rational) : eM.evalAt s = scalarDeterminant n (shifted H ⟨0, s⟩) := by
      dsimp only [eM]
      rw [detClearEdge_evalAt, eval_capMinusPoly]
      congr 1
      apply SquareMatrix.matrix_ext; intro r c
      rw [minusImag_apply, SquareMatrix.Arithmetic.scale_apply]
      unfold shifted; rw [SquareMatrix.add_apply, scaleIdentity_apply]
      unfold identity; rw [matrixOfFn_apply]
      by_cases h : r = c
      · rw [ite_eq_left h, ite_eq_left h, mul_one]
        apply congrArg (H r c + ·)
        apply Gaussian.Basic.ext
        · change 0 * s - (-1) * 0 = -0; ring1
        · change 0 * 0 + (-1) * s = -s; ring1
      · rw [ite_eq_right h, ite_eq_right h, mul_zero, mul_zero]
    have hCapSq : eCap.rawIndex = (eM.mul eM rfl rfl rfl).rawIndex := by
      unfold ClearEdge.rawIndex ClearEdge.startParam ClearEdge.stopParam
      have h1 : eCap.lower = 0 ∧ eCap.upper = 1 ∧ eCap.forward = fwd :=
        ⟨capSouriauEdge_lower _ _ _ _ _ _ _, capSouriauEdge_upper _ _ _ _ _ _ _,
         capSouriauEdge_forward _ _ _ _ _ _ _⟩
      have h2 : (eM.mul eM rfl rfl rfl).lower = 0 ∧ (eM.mul eM rfl rfl rfl).upper = 1 ∧
          (eM.mul eM rfl rfl rfl).forward = fwd :=
        ⟨(mulEdge_lower _ _ _ _ _).trans (detClearEdge_lower _ _ _ _ _ _ _ _),
         (mulEdge_upper _ _ _ _ _).trans (detClearEdge_upper _ _ _ _ _ _ _ _),
         (mulEdge_forward _ _ _ _ _).trans (detClearEdge_forward _ _ _ _ _ _ _ _)⟩
      rw [h1.2.2, h2.2.2, h1.1, h1.2.1, h2.1, h2.2.1]
      apply cauchyIndex2_eq_of_eval_eq
      · intro s
        have hEq : eCap.evalAt s = (eM.mul eM rfl rfl rfl).evalAt s := by
          rw [hCapEval, mulEdge_evalAt, hMEval]
        exact congrArg Canonical.re hEq
      · intro s
        have hEq : eCap.evalAt s = (eM.mul eM rfl rfl rfl).evalAt s := by
          rw [hCapEval, mulEdge_evalAt, hMEval]
        exact congrArg Canonical.im hEq
    have hTwoM : 2 * eM.rawIndex =
        (verticalCapEdge H hH g gPos gap 1 (by decide) (not fwd)).rawIndex := by
      let P := realPart (Determinant.determinant n (verticalPolyMatrix H))
      let Q := imagPart (Determinant.determinant n (verticalPolyMatrix H))
      have hV (r : Rational) : (⟨P.eval r, Q.eval r⟩ : Canonical) = scalarDeterminant n (shifted H ⟨0, -r⟩) := by
        dsimp only [P, Q]
        rw [eval_realPart, eval_imagPart, Determinant.eval_determinant]
        change scalarDeterminant n (Evaluation.evalMatrix ⟨r, 0⟩ (verticalPolyMatrix H)) = _
        rw [eval_verticalPolyMatrix]
      have hNonzero (s : Rational) : P.eval s ≠ 0 ∨ Q.eval s ≠ 0 := by
        have hLow := verticalCap_det_lower hH gPos gap s
        have hNormPos : 0 < P.eval s ^ 2 + Q.eval s ^ 2 := by
          have hEq : P.eval s ^ 2 + Q.eval s ^ 2 = normSq (scalarDeterminant n (shifted H ⟨0, -s⟩)) := by
            rw [← hV s, Gaussian.Norm.Basic.normSq_eq_canonical]; change _ = _ * _ + _ * _; ring1
          rw [hEq]; exact (pow_pos_direct gPos n).trans_le hLow
        by_cases hp : P.eval s = 0
        · right; intro hq; rw [hp, hq] at hNormPos
          exact (by decide : ¬(0 : Rational) < 0 ^ 2 + 0 ^ 2) hNormPos
        · left; exact hp
      have hSym (s : Rational) :
          (subst P 0 (-1)).eval s = P.eval s ∧ (subst Q 0 (-1)).eval s = (-Q).eval s := by
        have hNeg : (0 : Rational) + (-1) * s = -s := by ring1
        have hConj : scalarDeterminant n (shifted H ⟨0, -(-s)⟩) =
            conj (scalarDeterminant n (shifted H ⟨0, -s⟩)) := by
          rw [show -(-s) = s by ring1, ← adjoint_shifted_imag hH s, scalarDeterminant_adjoint]
        have hC : (⟨P.eval (-s), Q.eval (-s)⟩ : Canonical) = conj ⟨P.eval s, Q.eval s⟩ :=
          (hV (-s)).trans (hConj.trans (congrArg conj (hV s).symm))
        constructor
        · rw [subst_eval, hNeg]; exact congrArg Canonical.re hC
        · rw [subst_eval, hNeg, DensePolynomial.eval_neg]; exact congrArg Canonical.im hC
      have hHalf : cauchyIndex2 P Q 0 1 = cauchyIndex2 P Q (-1) 0 := by
        have hAff := cauchyIndex2_affine P Q 0 (-1) 0 1 (by decide)
        rw [show (0 : Rational) + (-1) * 0 = 0 by ring1, show (0 : Rational) + (-1) * 1 = -1 by ring1] at hAff
        have hEq := cauchyIndex2_eq_of_eval_eq _ _ P (-Q) 0 1 (fun s => (hSym s).1) (fun s => (hSym s).2)
        have hNeg := cauchyIndex2_neg_denominator (hNonzero 0) (hNonzero 1)
        have hRev := cauchyIndex2_reverse P Q (-1) 0
        have hChain := hAff.symm.trans (hEq.trans hNeg)
        rw [hRev] at hChain
        have hN := congrArg Neg.neg hChain
        rw [neg_neg, neg_neg] at hN
        exact hN.symm
      have hSplit : cauchyIndex2 P Q (-1) 1 = 2 * cauchyIndex2 P Q (-1) 0 := by
        rw [cauchyIndex2_add P Q (-1) 0 1, hHalf]; ring1
      have hMEqSubst : ∀ s : Rational,
          eM.realPart.eval s = (subst P 0 (-1)).eval s ∧ eM.imagPart.eval s = (subst Q 0 (-1)).eval s := by
        intro s
        rw [subst_eval, subst_eval, show (0 : Rational) + (-1) * s = -s by ring1]
        have hEq : eM.evalAt s = ⟨P.eval (-s), Q.eval (-s)⟩ := by
          rw [hMEval, hV (-s), show -(-s) = s by ring1]
        exact ⟨congrArg Canonical.re hEq, congrArg Canonical.im hEq⟩
      have hMRaw01 : cauchyIndex2 eM.realPart eM.imagPart 0 1 = -cauchyIndex2 P Q (-1) 0 := by
        have hEq := cauchyIndex2_eq_of_eval_eq eM.realPart eM.imagPart _ _ 0 1
          (fun s => (hMEqSubst s).1) (fun s => (hMEqSubst s).2)
        have hAff := cauchyIndex2_affine P Q 0 (-1) 0 1 (by decide)
        rw [show (0 : Rational) + (-1) * 0 = 0 by ring1, show (0 : Rational) + (-1) * 1 = -1 by ring1] at hAff
        rw [hEq, hAff, cauchyIndex2_reverse P Q (-1) 0]
      have hVEval (s : Rational) :
          (verticalCapEdge H hH g gPos gap 1 (by decide) (not fwd)).realPart.eval s = P.eval s ∧
          (verticalCapEdge H hH g gPos gap 1 (by decide) (not fwd)).imagPart.eval s = Q.eval s := by
        have h := (verticalCapEdge_evalAt H hH g gPos gap 1 (by decide) (not fwd) s).trans (hV s).symm
        exact ⟨congrArg Canonical.re h, congrArg Canonical.im h⟩
      cases fwd with
      | true =>
          have hE1 : eM.rawIndex = cauchyIndex2 eM.realPart eM.imagPart 0 1 := by
            unfold ClearEdge.rawIndex ClearEdge.startParam ClearEdge.stopParam eM
            rw [detClearEdge_forward, ite_eq_left rfl, ite_eq_left rfl, detClearEdge_lower, detClearEdge_upper]
          have hE2 : (verticalCapEdge H hH g gPos gap 1 (by decide) false).rawIndex =
              cauchyIndex2 P Q 1 (-1) := by
            unfold ClearEdge.rawIndex ClearEdge.startParam ClearEdge.stopParam
            rw [verticalCapEdge_forward, ite_eq_right (by decide : ¬false = true),
              ite_eq_right (by decide : ¬false = true), verticalCapEdge_lower, verticalCapEdge_upper]
            exact cauchyIndex2_eq_of_eval_eq _ _ _ _ _ _ (fun s => (hVEval s).1) (fun s => (hVEval s).2)
          change 2 * eM.rawIndex = (verticalCapEdge H hH g gPos gap 1 (by decide) false).rawIndex
          rw [hE1, hE2, hMRaw01, cauchyIndex2_reverse P Q (-1) 1, hSplit]; ring1
      | false =>
          have hE1 : eM.rawIndex = cauchyIndex2 eM.realPart eM.imagPart 1 0 := by
            unfold ClearEdge.rawIndex ClearEdge.startParam ClearEdge.stopParam eM
            rw [detClearEdge_forward, ite_eq_right (by decide : ¬false = true),
              ite_eq_right (by decide : ¬false = true), detClearEdge_lower, detClearEdge_upper]
          have hE2 : (verticalCapEdge H hH g gPos gap 1 (by decide) true).rawIndex =
              cauchyIndex2 P Q (-1) 1 := by
            unfold ClearEdge.rawIndex ClearEdge.startParam ClearEdge.stopParam
            rw [verticalCapEdge_forward, ite_eq_left rfl, ite_eq_left rfl,
              verticalCapEdge_lower, verticalCapEdge_upper]
            exact cauchyIndex2_eq_of_eval_eq _ _ _ _ _ _ (fun s => (hVEval s).1) (fun s => (hVEval s).2)
          change 2 * eM.rawIndex = (verticalCapEdge H hH g gPos gap 1 (by decide) true).rawIndex
          rw [hE1, hE2, cauchyIndex2_reverse _ _ 0 1, hMRaw01, hSplit]; ring1
    have hDetReal : scalarDeterminant n (shifted H ⟨0, 0⟩) = ⟨(scalarDeterminant n H).re, 0⟩ := by
      have hShift0 : shifted H ⟨0, 0⟩ = H := by
        apply SquareMatrix.matrix_ext; intro r c; unfold shifted
        rw [SquareMatrix.add_apply, scaleIdentity_apply]
        by_cases h : r = c
        · rw [ite_eq_left h]; apply Gaussian.Basic.ext
          · change (H r c).re + -0 = (H r c).re; ring1
          · change (H r c).im + -0 = (H r c).im; ring1
        · rw [ite_eq_right h, add_zero]
      rw [hShift0]
      have hAdj : adjoint H = H := (isHermitian_iff_adjoint H).mp hH
      have hConj : conj (scalarDeterminant n H) = scalarDeterminant n H := by
        rw [← scalarDeterminant_adjoint, hAdj]
      have hIm : (scalarDeterminant n H).im = 0 := by
        have hI := congrArg Canonical.im hConj
        change -(scalarDeterminant n H).im = (scalarDeterminant n H).im at hI
        apply Rat.Fraction.Field.mul_right_cancel_of_ne (show (2 : Rational) ≠ 0 by decide)
        calc
          (scalarDeterminant n H).im * 2 = (scalarDeterminant n H).im + (scalarDeterminant n H).im := by ring1
          _ = -(scalarDeterminant n H).im + (scalarDeterminant n H).im := congrArg (· + _) hI.symm
          _ = 0 * 2 := by ring1
      exact Gaussian.Basic.ext rfl hIm
    rw [hCapSq, eM.mul_rawIndex eM rfl rfl rfl, show eM.rawIndex + eM.rawIndex = 2 * eM.rawIndex by ring1, hTwoM]
    cases fwd with
    | true =>
        have hS : eM.startVal = ⟨(scalarDeterminant n H).re, 0⟩ := by
          unfold ClearEdge.startVal ClearEdge.startParam eM
          rw [detClearEdge_forward, ite_eq_left rfl, detClearEdge_lower, hMEval, hDetReal]
        have hT : eM.stopVal = scalarDeterminant n (shifted H ⟨0, 1⟩) := by
          unfold ClearEdge.stopVal ClearEdge.stopParam eM
          rw [detClearEdge_forward, ite_eq_left rfl, detClearEdge_upper, hMEval]
        rw [hS, hT, ite_eq_left rfl]; ring1
    | false =>
        have hS : eM.startVal = scalarDeterminant n (shifted H ⟨0, 1⟩) := by
          unfold ClearEdge.startVal ClearEdge.startParam eM
          rw [detClearEdge_forward, ite_eq_right (by decide : ¬false = true), detClearEdge_upper, hMEval]
        have hT : eM.stopVal = ⟨(scalarDeterminant n H).re, 0⟩ := by
          unfold ClearEdge.stopVal ClearEdge.stopParam eM
          rw [detClearEdge_forward, ite_eq_right (by decide : ¬false = true), detClearEdge_lower, hMEval, hDetReal]
        rw [hS, hT, ite_eq_right (by decide : ¬false = true)]; ring1
  have hCorrReal (r : Rational) :
      ClearEdge.productVertexCorrection ⟨r, 0⟩ ⟨r, 0⟩ = (Data.Rat.Sign.Jump.signJump 1 0 : Int) := by
    unfold ClearEdge.productVertexCorrection
    change (Data.Rat.Sign.Jump.signJump 1 ((r * 0 + 0 * r) * (0 * 0)) : Int) = _
    rw [show (r * 0 + 0 * r) * (0 * 0) = 0 by ring1]
  have hStartY : (ofHermitianChain chain).startY = identity := by
    cases chain <;> exact eval_constPolyMatrix identity _
  have hStopY : (ofHermitianChain chain).stopY = identity := by
    have ⟨_, _, hY⟩ := ofHermitianChain_lastPiece chain
    unfold LagrangianPath.stopY LagrangianPiece.evalY
    rw [hY, eval_constPolyMatrix]
  have hCapB := capSouriauEdge_rawIndex_eq (ofHermitianChain_stopX chain) hStopY
    (stop_isotropic (ofHermitianChain chain))
    (isIsotropic_ofHermitian (chain.lastPiece.eval_hermitian chain.lastHermitian chain.lastPiece.stop))
    gB gB gBPos gBPos (by rw [ofHermitianChain_stopX]; exact gapB) gapB false
  have hCapA := capSouriauEdge_rawIndex_eq (ofHermitianChain_startX chain) hStartY
    (start_isotropic (ofHermitianChain chain))
    (isIsotropic_ofHermitian (piece.eval_hermitian chain.headHermitian piece.start))
    gA gA gAPos gAPos (by rw [ofHermitianChain_startX]; exact gapA) gapA true
  have hConjBot : (bottomChain 1 (by decide) chain).rawIndex = -(bottomChain (-1) (by decide) chain).rawIndex := by
    have hPieceConj (p : RawPiece n) (hO : p.start < p.stop) (hH : CoefficientHermitian p) :
        (pieceHorizontalEdge p hO hH 1 (by decide) true).rawIndex =
          -(pieceHorizontalEdge p hO hH (-1) (by decide) true).rawIndex := by
      let eP := pieceHorizontalEdge p hO hH 1 (by decide) true
      let eN := pieceHorizontalEdge p hO hH (-1) (by decide) true
      have hEv (t : Rational) : eP.realPart.eval t = eN.realPart.eval t ∧
          eP.imagPart.eval t = (-eN.imagPart).eval t := by
        have hC : eP.evalAt t = conj (eN.evalAt t) := by
          dsimp only [eP, eN]
          rw [pieceHorizontalEdge_evalAt, pieceHorizontalEdge_evalAt, show (-(-1 : Rational)) = 1 by decide]
          have hAdj := congrArg adjoint (adjoint_shifted_imag (p.eval_hermitian hH t) 1)
          rw [adjoint_adjoint] at hAdj
          rw [hAdj, scalarDeterminant_adjoint]
        exact ⟨congrArg Canonical.re hC, by rw [DensePolynomial.eval_neg]; exact congrArg Canonical.im hC⟩
      have hNz (t : Rational) (ht : p.start ≤ t ∧ t ≤ p.stop) :
          eN.realPart.eval t ≠ 0 ∨ eN.imagPart.eval t ≠ 0 := by
        have hIn : eN.lower ≤ t ∧ t ≤ eN.upper :=
          ⟨Eq.mp (congrArg (· ≤ t) (pieceHorizontalEdge_lower p hO hH (-1) (by decide) true).symm) ht.1,
           Eq.mp (congrArg (t ≤ ·) (pieceHorizontalEdge_upper p hO hH (-1) (by decide) true).symm) ht.2⟩
        have hB := eN.clearance.lower t hIn
        by_cases hr : eN.realPart.eval t = 0
        · right; intro hi
          have h0 : eN.realPart.eval t ^ 2 + eN.imagPart.eval t ^ 2 = 0 := by rw [hr, hi]; ring1
          rw [h0] at hB; exact (not_lt_of_ge hB) eN.clearance.positive
        · left; exact hr
      have h1 := cauchyIndex2_eq_of_eval_eq eP.realPart eP.imagPart eN.realPart (-eN.imagPart)
        p.start p.stop (fun t => (hEv t).1) (fun t => (hEv t).2)
      have h2 := cauchyIndex2_neg_denominator (hNz p.start ⟨Basic.le_refl _, hO.le⟩)
        (hNz p.stop ⟨hO.le, Basic.le_refl _⟩)
      have hRP : eP.rawIndex = cauchyIndex2 eP.realPart eP.imagPart p.start p.stop := by
        unfold ClearEdge.rawIndex ClearEdge.startParam ClearEdge.stopParam
        rw [pieceHorizontalEdge_forward, ite_eq_left rfl, ite_eq_left rfl,
          pieceHorizontalEdge_lower, pieceHorizontalEdge_upper]
      have hRN : eN.rawIndex = cauchyIndex2 eN.realPart eN.imagPart p.start p.stop := by
        unfold ClearEdge.rawIndex ClearEdge.startParam ClearEdge.stopParam
        rw [pieceHorizontalEdge_forward, ite_eq_left rfl, ite_eq_left rfl,
          pieceHorizontalEdge_lower, pieceHorizontalEdge_upper]
      change eP.rawIndex = -eN.rawIndex
      rw [hRP, hRN]
      exact h1.trans h2
    let rec hAll : {p0 : RawPiece n} → {t0 : List (RawPiece n)} → (ch : Chain (p0 :: t0)) →
        (bottomChain 1 (by decide) ch).rawIndex = -(bottomChain (-1) (by decide) ch).rawIndex
      | _, [], .single hO hH => by
          rw [bottomChain_single_rawIndex, bottomChain_single_rawIndex]
          exact hPieceConj _ hO hH
      | _, _ :: _, .cons hO hH _ _ rest => by
          rw [bottomChain_cons_rawIndex, bottomChain_cons_rawIndex, hPieceConj _ hO hH, hAll rest]; ring1
    exact hAll chain
  rw [hChainRaw chain, hCapB, hCapA,
    hCapRaw (chain.lastPiece.eval chain.lastPiece.stop)
      (chain.lastPiece.eval_hermitian chain.lastHermitian chain.lastPiece.stop) gB gBPos gapB false,
    hCapRaw (piece.eval piece.start)
      (piece.eval_hermitian chain.headHermitian piece.start) gA gAPos gapA true,
    show (!false : Bool) = true from rfl, show (!true : Bool) = false from rfl,
    ite_eq_right (by decide : ¬false = true), ite_eq_left rfl, hCorrReal, hCorrReal, hConjBot]
  ring1

/-- On any Hermitian path with a certified transverse `PathInventory`, `maslovIndex` equals `inv.signedFlow`. -/
theorem maslovIndex_ofHermitianChain_eq_signedFlow {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {chain : Chain (piece :: tail)} (inv : PathInventory chain)
    (gA gB : Rational) (gAPos : 0 < gA) (gBPos : 0 < gB)
    (gapA : ∀ v, gA * Norm.vector v ≤ Norm.vector (matrixVector (piece.eval piece.start) v))
    (gapB : ∀ v, gB * Norm.vector v ≤ Norm.vector (matrixVector (chain.lastPiece.eval chain.lastPiece.stop) v)) :
    maslovIndex (ofHermitianChain chain) gA gB gAPos gBPos
      (by rw [ofHermitianChain_startX]; exact gapA)
      (by rw [ofHermitianChain_stopX]; exact gapB) = inv.signedFlow :=
  (maslovIndex_ofHermitianChain chain gA gB gAPos gBPos gapA gapB).trans
    (cayleyWinding_eq_signedFlow inv gA gB gAPos gBPos gapA gapB)

/-- On any Hermitian path with a certified higher-order `IsolatedPathInventory`,
`maslovIndex` equals `inv.signedFlow`. -/
theorem maslovIndex_ofHermitianChain_eq_isolatedFlow {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {chain : Chain (piece :: tail)} (inv : IsolatedPathInventory chain)
    (gA gB : Rational) (gAPos : 0 < gA) (gBPos : 0 < gB)
    (gapA : ∀ v, gA * Norm.vector v ≤ Norm.vector (matrixVector (piece.eval piece.start) v))
    (gapB : ∀ v, gB * Norm.vector v ≤ Norm.vector (matrixVector (chain.lastPiece.eval chain.lastPiece.stop) v)) :
    maslovIndex (ofHermitianChain chain) gA gB gAPos gBPos
      (by rw [ofHermitianChain_startX]; exact gapA)
      (by rw [ofHermitianChain_stopX]; exact gapB) = inv.signedFlow :=
  (maslovIndex_ofHermitianChain chain gA gB gAPos gBPos gapA gapB).trans
    ((cayleyWinding_eq_inertia_diff chain gA gB gAPos gBPos gapA gapB).trans
      inv.signedFlow_eq_inertia_diff.symm)

end Purelib.LinearAlgebra.SpectralFlow.Maslov
