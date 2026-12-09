module

public import Purelib.LinearAlgebra.SpectralFlow.Maslov.Algebraic.Atlas
public import Purelib.LinearAlgebra.SpectralFlow.Maslov.Basic
public import Purelib.LinearAlgebra.SpectralFlow.Maslov.Closed
public import Purelib.LinearAlgebra.SpectralFlow.Algebra
public import Purelib.LinearAlgebra.SpectralFlow.Maslov.Algebraic.SturmLiouville
public import Purelib.LinearAlgebra.Symplectic.Stabilization
import Purelib.LinearAlgebra.SpectralFlow.Maslov.Algebraic.Souriau
import Purelib.LinearAlgebra.SpectralFlow.Maslov.ReferenceChange
import Purelib.LinearAlgebra.SpectralFlow.Maslov.Stabilization
import Purelib.LinearAlgebra.SpectralFlow.Maslov.Additivity
import Purelib.LinearAlgebra.SpectralFlow.Maslov.Homotopy
import Purelib.LinearAlgebra.Symplectic.FrameEmbedding
import Purelib.LinearAlgebra.Matrix.Determinant.Laplace.Row
import Purelib.LinearAlgebra.Matrix.Inverse.ExactPivotInverse
import Purelib.LinearAlgebra.Matrix.Inverse.Scaled.Norm
import Purelib.LinearAlgebra.Matrix.Inverse.Scaled.Normalize
import Purelib.Data.Int.Division
import Purelib.Tactic.QuotientFreeOmega

/-! Agreement of finite, Wall-corrected symplectic chart inventories with the open Souriau index. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Maslov

open Purelib.Data
open Rat.Fraction (Rational)
open Gaussian.Basic (Canonical)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix.Multiplication (matrixVector mul identity)
open Purelib.LinearAlgebra.Matrix.Hermitian
open Purelib.LinearAlgebra.Matrix.Determinant.Laplace
open Purelib.LinearAlgebra.Gaussian.Norm (vector)
open Purelib.LinearAlgebra.Symplectic
open Purelib.LinearAlgebra.SpectralFlow.Algebra (EndpointActionGap)

/-- A nonsingular horizontal block supplies an endpoint gap by exact scaled inversion. -/
def endpointGapOfDeterminant {n : Nat} (M : SquareMatrix Canonical n) (regular : scalarDeterminant n M ≠ 0) :
    EndpointActionGap M := by
  let raw := Matrix.Inverse.ExactPivotInverse.invert M
    (leftKernel_zero_of_determinant_ne_zero M (by decide +kernel) regular)
  let inv := raw.inverse.normalize raw.scalar_nonzero
  exact ⟨inv.actionMajorant⁻¹, Rat.Fraction.Order.Field.inv_pos_direct inv.actionMajorant_pos,
    inv.action_lower (raw.inverse.normalize_scalar raw.scalar_nonzero)⟩

/-- Open Souriau Maslov index driven directly by endpoint horizontal determinant nonvanishing,
deriving both rational action gaps automatically via `endpointGapOfDeterminant`. -/
@[expose] def maslovIndexOfDet {n : Nat} {p : LagrangianPiece n} {ps : List (LagrangianPiece n)}
    (path : LagrangianPath (p :: ps))
    (lo : scalarDeterminant n path.startX ≠ 0) (hi : scalarDeterminant n path.stopX ≠ 0) : Int :=
  let a := endpointGapOfDeterminant path.startX lo
  let b := endpointGapOfDeterminant path.stopX hi
  maslovIndex path a.gap b.gap a.gapPos b.gapPos a.bound b.bound

/-- Relative open Souriau Maslov index driven directly by determinant nonvanishing in the
reference-aligned coordinates `path.applySymplectic P.referenceToVertical`. -/
@[expose] def maslovIndexRelOfDet {n : Nat} {p : LagrangianPiece n} {ps : List (LagrangianPiece n)}
    (path : LagrangianPath (p :: ps)) (P : LagrangianFrame n)
    (lo : scalarDeterminant n (path.applySymplectic P.referenceToVertical).startX ≠ 0)
    (hi : scalarDeterminant n (path.applySymplectic P.referenceToVertical).stopX ≠ 0) : Int :=
  let a := endpointGapOfDeterminant (path.applySymplectic P.referenceToVertical).startX lo
  let b := endpointGapOfDeterminant (path.applySymplectic P.referenceToVertical).stopX hi
  maslovIndexRel path P a.gap b.gap a.gapPos b.gapPos a.bound b.bound

/-- `maslovIndexOfDet` agrees with `maslovIndex` for any choice of endpoint action gaps. -/
theorem maslovIndexOfDet_eq_maslovIndex {n : Nat} {p : LagrangianPiece n} {ps : List (LagrangianPiece n)}
    (path : LagrangianPath (p :: ps))
    (lo : scalarDeterminant n path.startX ≠ 0) (hi : scalarDeterminant n path.stopX ≠ 0)
    (gA gB : Rational) (ha : 0 < gA) (hb : 0 < gB)
    (gapA : ∀ v, gA * vector v ≤ vector (matrixVector path.startX v))
    (gapB : ∀ v, gB * vector v ≤ vector (matrixVector path.stopX v)) :
    maslovIndexOfDet path lo hi = maslovIndex path gA gB ha hb gapA gapB :=
  maslovIndex_indep_gaps path _ _ _ _ _ _ gA gB ha hb gapA gapB

/-- `maslovIndexRelOfDet` agrees with `maslovIndexRel` for any choice of endpoint action gaps. -/
theorem maslovIndexRelOfDet_eq_maslovIndexRel {n : Nat} {p : LagrangianPiece n} {ps : List (LagrangianPiece n)}
    (path : LagrangianPath (p :: ps)) (P : LagrangianFrame n)
    (lo : scalarDeterminant n (path.applySymplectic P.referenceToVertical).startX ≠ 0)
    (hi : scalarDeterminant n (path.applySymplectic P.referenceToVertical).stopX ≠ 0)
    (gA gB : Rational) (ha : 0 < gA) (hb : 0 < gB)
    (gapA : ∀ v, gA * vector v ≤ vector (matrixVector (path.applySymplectic P.referenceToVertical).startX v))
    (gapB : ∀ v, gB * vector v ≤ vector (matrixVector (path.applySymplectic P.referenceToVertical).stopX v)) :
    maslovIndexRelOfDet path P lo hi = maslovIndexRel path P gA gB ha hb gapA gapB := by
  unfold maslovIndexRelOfDet
  rw [maslovIndexRel_eq, maslovIndexRel_eq]
  exact maslovIndex_indep_gaps _ _ _ _ _ _ _ gA gB ha hb gapA gapB

/-- Concatenation additivity for `maslovIndexOfDet`. -/
theorem maslovIndexOfDet_concat {n : Nat} {p q : LagrangianPiece n} {ps qs : List (LagrangianPiece n)}
    (first : LagrangianPath (p :: ps)) (second : LagrangianPath (q :: qs))
    (hT : first.stopParam = second.startParam) (hX : first.stopX = second.startX)
    (hY : first.stopY = second.startY)
    (lo : scalarDeterminant n first.startX ≠ 0) (mid : scalarDeterminant n first.stopX ≠ 0)
    (hi : scalarDeterminant n second.stopX ≠ 0) :
    let mid2 : scalarDeterminant n second.startX ≠ 0 := hX ▸ mid
    have loC : scalarDeterminant n (first.concat second hT hX hY).startX ≠ 0 := by
      have hS : (first.concat second hT hX hY).startX = first.startX := by cases first <;> rfl
      rw [hS]; exact lo
    have hiC : scalarDeterminant n (first.concat second hT hX hY).stopX ≠ 0 := by
      have hE : (first.concat second hT hX hY).stopX = second.stopX := by
        unfold LagrangianPath.stopX; rw [first.concat_lastPiece second hT hX hY]
      rw [hE]; exact hi
    maslovIndexOfDet (first.concat second hT hX hY) loC hiC =
      maslovIndexOfDet first lo mid + maslovIndexOfDet second mid2 hi := by
  intro mid2 loC hiC
  let a := endpointGapOfDeterminant first.startX lo
  let m := endpointGapOfDeterminant first.stopX mid
  let b := endpointGapOfDeterminant second.stopX hi
  have hS : (first.concat second hT hX hY).startX = first.startX := by cases first <;> rfl
  have hE : (first.concat second hT hX hY).stopX = second.stopX := by
    unfold LagrangianPath.stopX; rw [first.concat_lastPiece second hT hX hY]
  have eqL := maslovIndexOfDet_eq_maslovIndex (first.concat second hT hX hY) loC hiC
    a.gap b.gap a.gapPos b.gapPos (by rw [hS]; exact a.bound) (by rw [hE]; exact b.bound)
  have eqR2 := maslovIndexOfDet_eq_maslovIndex second mid2 hi m.gap b.gap m.gapPos b.gapPos
    (by rw [← hX]; exact m.bound) b.bound
  rw [eqL, eqR2]
  exact maslovIndex_concat first second hT hX hY a.gap m.gap b.gap a.gapPos m.gapPos b.gapPos
    a.bound m.bound b.bound

/-- Open stabilization invariance for `maslovIndexOfDet` using only determinant regularity of `F.x`. -/
theorem maslovIndexOfDet_stabilize {m n : Nat} {p : LagrangianPiece m} {ps : List (LagrangianPiece m)}
    (path : LagrangianPath (p :: ps)) (F : LagrangianFrame n)
    (lo : scalarDeterminant m path.startX ≠ 0) (hi : scalarDeterminant m path.stopX ≠ 0)
    (hF : scalarDeterminant n F.x ≠ 0)
    (loS : scalarDeterminant (m + n) (path.stabilize F).startX ≠ 0)
    (hiS : scalarDeterminant (m + n) (path.stabilize F).stopX ≠ 0) :
    maslovIndexOfDet (path.stabilize F) loS hiS = maslovIndexOfDet path lo hi := by
  let ga := endpointGapOfDeterminant path.startX lo
  let gb := endpointGapOfDeterminant path.stopX hi
  let gf := endpointGapOfDeterminant F.x hF
  have hStab := maslovIndex_stabilize path F ga.gap gb.gap gf.gap
    ga.gapPos gb.gapPos gf.gapPos ga.bound gb.bound gf.bound
  dsimp only at hStab
  exact (maslovIndexOfDet_eq_maslovIndex (path.stabilize F) loS hiS _ _ _ _ _ _).trans hStab

/-- Lower-shear invariance for `maslovIndexOfDet` without manual endpoint-gap transport. -/
theorem maslovIndexOfDet_lowerShear {n : Nat} {p : LagrangianPiece n} {ps : List (LagrangianPiece n)}
    (path : LagrangianPath (p :: ps)) (C : SquareMatrix Canonical n) (hC : IsHermitian C)
    (lo : scalarDeterminant n path.startX ≠ 0) (hi : scalarDeterminant n path.stopX ≠ 0) :
    let S := SymplecticBlock.lowerShear C hC
    have loS : scalarDeterminant n (path.applySymplectic S).startX ≠ 0 := by
      rw [startX_applyLowerShear]; exact lo
    have hiS : scalarDeterminant n (path.applySymplectic S).stopX ≠ 0 := by
      rw [stopX_applyLowerShear]; exact hi
    maslovIndexOfDet (path.applySymplectic S) loS hiS = maslovIndexOfDet path lo hi := by
  intro S loS hiS
  let ga := endpointGapOfDeterminant path.startX lo
  let gb := endpointGapOfDeterminant path.stopX hi
  have eq := maslovIndexOfDet_eq_maslovIndex (path.applySymplectic S) loS hiS
    ga.gap gb.gap ga.gapPos gb.gapPos
    (by rw [startX_applyLowerShear]; exact ga.bound)
    (by rw [stopX_applyLowerShear]; exact gb.bound)
  exact eq.trans (maslovIndex_lowerShear path C hC ga.gap gb.gap ga.gapPos gb.gapPos ga.bound gb.bound)

/-- Arbitrary symplectic invariance of `maslovIndexRelOfDet`. -/
theorem maslovIndexRelOfDet_symplectic {n : Nat} {p : LagrangianPiece n} {ps : List (LagrangianPiece n)}
    (path : LagrangianPath (p :: ps)) (P : LagrangianFrame n) (S : SymplecticBlock n)
    (lo : scalarDeterminant n (path.applySymplectic P.referenceToVertical).startX ≠ 0)
    (hi : scalarDeterminant n (path.applySymplectic P.referenceToVertical).stopX ≠ 0)
    (loS : scalarDeterminant n
      ((path.applySymplectic S).applySymplectic (P.applySymplectic S).referenceToVertical).startX ≠ 0)
    (hiS : scalarDeterminant n
      ((path.applySymplectic S).applySymplectic (P.applySymplectic S).referenceToVertical).stopX ≠ 0) :
    maslovIndexRelOfDet (path.applySymplectic S) (P.applySymplectic S) loS hiS =
      maslovIndexRelOfDet path P lo hi :=
  maslovIndexRel_symplectic path P S
    (endpointGapOfDeterminant _ lo) (endpointGapOfDeterminant _ hi)
    (endpointGapOfDeterminant _ loS) (endpointGapOfDeterminant _ hiS)

/-- Reference-change law for `maslovIndexRelOfDet` via endpoint Kashiwara–Wall indices. -/
theorem maslovIndexRelOfDet_change {n : Nat} {p : LagrangianPiece n} {ps : List (LagrangianPiece n)}
    (path : LagrangianPath (p :: ps)) (P Q : LagrangianFrame n)
    (loP : scalarDeterminant n (path.applySymplectic P.referenceToVertical).startX ≠ 0)
    (hiP : scalarDeterminant n (path.applySymplectic P.referenceToVertical).stopX ≠ 0)
    (loQ : scalarDeterminant n (path.applySymplectic Q.referenceToVertical).startX ≠ 0)
    (hiQ : scalarDeterminant n (path.applySymplectic Q.referenceToVertical).stopX ≠ 0) :
    2 * maslovIndexRelOfDet path P loP hiP - 2 * maslovIndexRelOfDet path Q loQ hiQ =
      kashiwaraIndex P Q path.stopFrame - kashiwaraIndex P Q path.startFrame :=
  maslovIndexRel_change_reference path P Q
    (endpointGapOfDeterminant _ loP) (endpointGapOfDeterminant _ hiP)
    (endpointGapOfDeterminant _ loQ) (endpointGapOfDeterminant _ hiQ)

private theorem horizontal_pair_norm {n : Nat} (F : LagrangianFrame n) (v : Data.Vector Canonical n) :
    vector (matrixVector ((LagrangianFrame.horizontal n).pairMatrix F) v) = vector (matrixVector F.y v) := by
  rw [LagrangianFrame.pairMatrix_horizontal_left _ _ rfl]
  change vector (matrixVector (mul (Matrix.Arithmetic.scale (-1 : Canonical) (adjoint identity)) F.y) v) = _
  rw [adjoint_identity, scale_eq_mul_scaleIdentity, mul_identity, Matrix.Multiplication.matrixVector_mul,
    Matrix.Multiplication.matrixVector_scaleIdentity, Gaussian.Norm.vector_ofFn]
  apply Purelib.Algebra.FiniteSum.Fin.sumFin_congr
  intro i
  rw [Gaussian.Norm.Basic.normSq_mul, show Gaussian.Norm.Basic.normSq (-1 : Canonical) = 1 by decide +kernel, one_mul]

private theorem segment_comparison {n : Nat} (seg : ChartSegment n) (S : SymplecticBlock n)
    (reg : scalarDeterminant n (seg.complement.applySymplectic S).x ≠ 0)
    (a : EndpointActionGap ((LagrangianPath.single seg.piece).applySymplectic S).startX)
    (b : EndpointActionGap ((LagrangianPath.single seg.piece).applySymplectic S).stopX) :
    let path := (LagrangianPath.single seg.piece).applySymplectic S
    2 * maslovIndex path a.gap b.gap a.gapPos b.gapPos a.bound b.bound =
      seg.correctedTwiceRel ((LagrangianFrame.vertical n).applySymplectic S.inverse) := by
  obtain ⟨g, hg, gy⟩ := vertical_actionGap_of_sturm_clear _ seg.clear
  have gap : (LagrangianPath.single seg.piece).PairGap seg.complement g := by
    intro q mem
    cases mem with
    | tail _ h => exact nomatch h
    | head =>
      intro t inside v
      have same := seg.complement.pairMatrix_applySymplectic (seg.piece.frameAt t inside) seg.chart
      dsimp only [ChartSegment.complement] at same ⊢
      rw [LagrangianFrame.inverse_applySymplectic, ← seg.piece.frameAt_applySymplectic] at same
      rw [← same, horizontal_pair_norm, ((seg.piece.applySymplectic seg.chart).frameAt_blocks t inside).2]
      exact gy t inside v
  rw [seg.correctedTwiceRel_eq_complement]
  exact twice_maslovIndex_applySymplectic_eq_complement (.single seg.piece) S seg.complement reg
    a.gap b.gap g a.gapPos b.gapPos hg a.bound b.bound gap

private def chartFrames {n : Nat} : List (ChartSegment n) → List (LagrangianFrame n)
  | [] => []
  | s :: ss => s.complement :: s.piece.frameAt s.piece.stop ⟨s.piece.ordered.le, le_rfl⟩ :: chartFrames ss

private theorem sum_in_chart {n : Nat} (S : SymplecticBlock n) (first : ChartSegment n)
    (tail : List (ChartSegment n)) (path : LagrangianPath (first.piece :: tail.map ChartSegment.piece))
    (reg : ∀ F ∈ chartFrames (first :: tail), scalarDeterminant n (F.applySymplectic S).x ≠ 0)
    (a : EndpointActionGap (path.applySymplectic S).startX) (b : EndpointActionGap (path.applySymplectic S).stopX) :
    let P := (LagrangianFrame.vertical n).applySymplectic S.inverse
    2 * maslovIndex (path.applySymplectic S) a.gap b.gap a.gapPos b.gapPos a.bound b.bound =
      first.correctedTwiceRel P + (tail.map (fun t => t.correctedTwiceRel P)).sum := by
  induction tail generalizing first with
  | nil =>
    cases path
    exact (segment_comparison first S (reg _ (.head _)) a b).trans (Int.add_zero _).symm
  | cons next tail ih =>
    cases path with
    | cons _ _ time x y rest =>
      let piece := LagrangianPath.single first.piece
      let left := piece.applySymplectic S
      let right := rest.applySymplectic S
      let P := (LagrangianFrame.vertical n).applySymplectic S.inverse
      have matchTime : left.stopParam = right.startParam := time
      have joint := LagrangianPath.applySymplectic_join (first := piece) (second := rest) S x y
      have coord : left.stopX = (piece.stopFrame.applySymplectic S).x :=
        (congrArg Prod.fst left.endpointFrameBlocks.2).symm.trans
          (congrArg LagrangianFrame.x (piece.applySymplectic_endpointFrames S).2)
      have midReg : scalarDeterminant n left.stopX ≠ 0 := by
        rw [coord]
        exact reg _ (.tail _ (.head _))
      let m := endpointGapOfDeterminant left.stopX midReg
      let mid : EndpointActionGap right.startX := ⟨m.gap, m.gapPos, by rw [← joint.1]; exact m.bound⟩
      have headIndex := segment_comparison first S (reg _ (.head _)) a m
      have tailIndex := ih next rest (fun F mem => reg F (.tail _ (.tail _ mem))) mid b
      have sum := maslovIndex_concat left right matchTime joint.1 joint.2
        a.gap m.gap b.gap a.gapPos m.gapPos b.gapPos a.bound m.bound b.bound
      dsimp only at headIndex tailIndex ⊢
      change 2 * maslovIndex (left.concat right matchTime joint.1 joint.2) _ _ _ _ _ _ =
        first.correctedTwiceRel P + (next.correctedTwiceRel P + (tail.map (fun t => t.correctedTwiceRel P)).sum)
      have double_add (u v : Int) : 2 * (u + v) = 2 * u + 2 * v := by omega0
      rw [sum, double_add, headIndex, tailIndex]

/-- Twice the relative open Souriau index equals the sum of all Wall-corrected atlas contributions
for any reference Lagrangian `P` transverse to the two outer endpoints (even if the vertical
endpoints are singular). -/
theorem atlasMaslovTotalTwiceRel_eq_twice_maslovIndexRel {n : Nat} (atlas : SymplecticAtlas n)
    (P : LagrangianFrame n)
    (a : EndpointActionGap (atlas.path.applySymplectic P.referenceToVertical).startX)
    (b : EndpointActionGap (atlas.path.applySymplectic P.referenceToVertical).stopX) :
    atlasMaslovTotalTwiceRel atlas P =
      2 * maslovIndexRel atlas.path P a.gap b.gap a.gapPos b.gapPos a.bound b.bound := by
  let frames := chartFrames (atlas.first :: atlas.tail)
  let s := LagrangianFrame.commonGraphChart (atlas.path.startFrame :: atlas.path.stopFrame :: frames)
  let K := LagrangianFrame.graphShear n s.val
  let Q := (LagrangianFrame.vertical n).applySymplectic K.inverse
  have regular (F : LagrangianFrame n) (mem : F ∈ atlas.path.startFrame :: atlas.path.stopFrame :: frames) :
      scalarDeterminant n (F.applySymplectic K).x ≠ 0 := by
    rw [(F.graphShear_blocks s.val).1]
    exact s.property F mem
  let cp := atlas.path.applySymplectic K
  have axes := atlas.path.applySymplectic_endpointFrames K
  have lo : scalarDeterminant n cp.startX ≠ 0 := by
    have x := (congrArg Prod.fst cp.endpointFrameBlocks.1).symm.trans (congrArg LagrangianFrame.x axes.1)
    exact fun z => regular _ (.head _) ((congrArg (scalarDeterminant n) x).symm.trans z)
  have hi : scalarDeterminant n cp.stopX ≠ 0 := by
    have x := (congrArg Prod.fst cp.endpointFrameBlocks.2).symm.trans (congrArg LagrangianFrame.x axes.2)
    exact fun z => regular _ (.tail _ (.head _)) ((congrArg (scalarDeterminant n) x).symm.trans z)
  let ka := endpointGapOfDeterminant cp.startX lo
  let kb := endpointGapOfDeterminant cp.stopX hi
  have sum := sum_in_chart K atlas.first atlas.tail atlas.path (fun F mem => regular F (.tail _ (.tail _ mem))) ka kb
  have change := maslovIndex_change_coordinates atlas.path P.referenceToVertical K a b ka kb
  have correction := atlasMaslovTotalTwiceRel_change atlas P Q
  have counted : 2 * maslovIndex cp ka.gap kb.gap ka.gapPos kb.gapPos ka.bound kb.bound =
      atlasMaslovTotalTwiceRel atlas Q := sum
  dsimp only at change
  rw [LagrangianFrame.vertical_inverse_referenceToVertical, ← maslovIndexRel_eq] at change
  change 2 * maslovIndexRel atlas.path P _ _ _ _ _ _ - 2 * maslovIndex cp _ _ _ _ _ _ =
    kashiwaraIndex P Q atlas.path.stopFrame - kashiwaraIndex P Q atlas.path.startFrame at change
  rw [counted] at change
  omega0

/-- Twice the original open Souriau index is the sum of all Wall-corrected atlas contributions.
Only the two outer endpoints must be transverse to the vertical reference. -/
theorem atlasMaslovTotalTwice_eq_twice_maslovIndex {n : Nat} (atlas : SymplecticAtlas n)
    (a : EndpointActionGap atlas.path.startX) (b : EndpointActionGap atlas.path.stopX) :
    atlasMaslovTotalTwice atlas = 2 * maslovIndex atlas.path a.gap b.gap a.gapPos b.gapPos a.bound b.bound := by
  let V := LagrangianFrame.vertical n
  let S := V.referenceToVertical
  have hId : S = SymplecticBlock.id n := LagrangianFrame.referenceToVertical_vertical n
  have hStartX : (atlas.path.applySymplectic S).startX = atlas.path.startX := by
    change (atlas.first.piece.applySymplectic S).evalX atlas.first.piece.start =
      atlas.first.piece.evalX atlas.first.piece.start
    rw [hId]; exact (atlas.first.piece.applySymplectic_id_eval _).1
  have hStopX : (atlas.path.applySymplectic S).stopX = atlas.path.stopX := by
    unfold LagrangianPath.stopX
    rw [atlas.path.applySymplectic_lastPiece, hId]
    exact (atlas.path.lastPiece.applySymplectic_id_eval _).1
  let va : EndpointActionGap (atlas.path.applySymplectic S).startX := ⟨a.gap, a.gapPos, by rw [hStartX]; exact a.bound⟩
  let vb : EndpointActionGap (atlas.path.applySymplectic S).stopX := ⟨b.gap, b.gapPos, by rw [hStopX]; exact b.bound⟩
  exact (atlasMaslovTotalTwiceRel_eq_twice_maslovIndexRel atlas V va vb).trans
    (congrArg (2 * ·) (maslovIndexRel_vertical atlas.path a b va vb))

/-- For any geometrically closed atlas and any reference Lagrangian `P`, the doubled Wall-corrected
atlas count equals twice the closed Souriau index—with no endpoint transversality hypotheses. -/
theorem atlasMaslovTotalTwiceRel_eq_twice_closedMaslovIndex {n : Nat} (atlas : SymplecticAtlas n)
    (closed : atlas.path.FrameClosure) (P : LagrangianFrame n) :
    atlasMaslovTotalTwiceRel atlas P =
      2 * closedMaslovIndex atlas.path (souriauRay_of_frameClosure closed) := by
  let frames := chartFrames (atlas.first :: atlas.tail)
  let s := LagrangianFrame.commonGraphChart (atlas.path.startFrame :: atlas.path.stopFrame :: frames)
  let K := LagrangianFrame.graphShear n s.val
  let Q := (LagrangianFrame.vertical n).applySymplectic K.inverse
  have regular (F : LagrangianFrame n) (mem : F ∈ atlas.path.startFrame :: atlas.path.stopFrame :: frames) :
      scalarDeterminant n (F.applySymplectic K).x ≠ 0 := by
    rw [(F.graphShear_blocks s.val).1]
    exact s.property F mem
  let cp := atlas.path.applySymplectic K
  have axes := atlas.path.applySymplectic_endpointFrames K
  have lo : scalarDeterminant n cp.startX ≠ 0 := by
    have x := (congrArg Prod.fst cp.endpointFrameBlocks.1).symm.trans (congrArg LagrangianFrame.x axes.1)
    exact fun z => regular _ (.head _) ((congrArg (scalarDeterminant n) x).symm.trans z)
  have hi : scalarDeterminant n cp.stopX ≠ 0 := by
    have x := (congrArg Prod.fst cp.endpointFrameBlocks.2).symm.trans (congrArg LagrangianFrame.x axes.2)
    exact fun z => regular _ (.tail _ (.head _)) ((congrArg (scalarDeterminant n) x).symm.trans z)
  let ka := endpointGapOfDeterminant cp.startX lo
  let kb := endpointGapOfDeterminant cp.stopX hi
  have sum := sum_in_chart K atlas.first atlas.tail atlas.path (fun F mem => regular F (.tail _ (.tail _ mem))) ka kb
  have closedEq : maslovIndex cp ka.gap kb.gap ka.gapPos kb.gapPos ka.bound kb.bound =
      closedMaslovIndex atlas.path (souriauRay_of_frameClosure closed) :=
    (maslovIndex_eq_closed_of_frameClosure cp (closed.applySymplectic K)
      ka.gap kb.gap ka.gapPos kb.gapPos ka.bound kb.bound).trans
      (closedMaslovIndex_symplectic atlas.path closed K)
  exact (atlasMaslovTotalTwiceRel_eq_of_closed atlas closed P Q).trans (sum.symm.trans (congrArg (2 * ·) closedEq))

/-- Dividing the doubled vertical atlas count of any geometrically closed atlas by two recovers
the closed Souriau index, even when the endpoints meet the vertical reference. -/
theorem atlasMaslovTotalTwice_div_two_eq_closedMaslovIndex {n : Nat} (atlas : SymplecticAtlas n)
    (closed : atlas.path.FrameClosure) :
    atlasMaslovTotalTwice atlas / 2 = closedMaslovIndex atlas.path (souriauRay_of_frameClosure closed) := by
  change atlasMaslovTotalTwiceRel atlas (LagrangianFrame.vertical n) / 2 = _
  rw [atlasMaslovTotalTwiceRel_eq_twice_closedMaslovIndex atlas closed]
  exact Purelib.Data.Int.Division.mul_ediv_cancel_left _ (by decide +kernel)

/-- The integer count of any supplied finite clearing atlas agrees with the open Souriau index.
The endpoint determinants supply the two rational action-gap certificates. -/
theorem atlasMaslovTotal_eq_maslovIndex {n : Nat} (atlas : SymplecticAtlas n)
    (lo : scalarDeterminant n atlas.path.startX ≠ 0) (hi : scalarDeterminant n atlas.path.stopX ≠ 0) :
    let a := endpointGapOfDeterminant atlas.path.startX lo
    let b := endpointGapOfDeterminant atlas.path.stopX hi
    atlasMaslovTotal atlas lo hi = maslovIndex atlas.path a.gap b.gap a.gapPos b.gapPos a.bound b.bound := by
  let a := endpointGapOfDeterminant atlas.path.startX lo
  let b := endpointGapOfDeterminant atlas.path.stopX hi
  have twice := atlasMaslovTotalTwice_eq_twice_maslovIndex atlas a b
  change atlasMaslovTotalTwice atlas / 2 = _
  rw [twice]
  exact Purelib.Data.Int.Division.mul_ediv_cancel_left _ (by decide +kernel)

/-- The integer count of any supplied finite clearing atlas agrees with `maslovIndexOfDet`. -/
theorem atlasMaslovTotal_eq_maslovIndexOfDet {n : Nat} (atlas : SymplecticAtlas n)
    (lo : scalarDeterminant n atlas.path.startX ≠ 0) (hi : scalarDeterminant n atlas.path.stopX ≠ 0) :
    atlasMaslovTotal atlas lo hi = maslovIndexOfDet atlas.path lo hi :=
  atlasMaslovTotal_eq_maslovIndex atlas lo hi

/-- Twice `maslovIndexRelOfDet` equals the doubled Wall-corrected atlas count for any transverse reference `P`. -/
theorem atlasMaslovTotalTwiceRel_eq_twice_maslovIndexRelOfDet {n : Nat} (atlas : SymplecticAtlas n)
    (P : LagrangianFrame n)
    (lo : scalarDeterminant n (atlas.path.applySymplectic P.referenceToVertical).startX ≠ 0)
    (hi : scalarDeterminant n (atlas.path.applySymplectic P.referenceToVertical).stopX ≠ 0) :
    atlasMaslovTotalTwiceRel atlas P = 2 * maslovIndexRelOfDet atlas.path P lo hi :=
  atlasMaslovTotalTwiceRel_eq_twice_maslovIndexRel atlas P
    (endpointGapOfDeterminant _ lo) (endpointGapOfDeterminant _ hi)

/-- Discrete Morse–Maslov theorem directly for the open Souriau index: the Souriau Maslov index
of the spatial Jacobi path equals the negative inertia of the finite Dirichlet Jacobi operator. -/
theorem discrete_morse_souriau_eq_negative_inertia {n : Nat} (b : Fin n → Rational)
    (c : Fin (n - 1) → Rational) (hc : ∀ i, c i ≠ 0)
    (reg : scalarDeterminant n (jacobiMatrix b c) ≠ 0) :
    let atlas := sturmLiouvilleAtlas b c hc
    have lo : scalarDeterminant 1 atlas.path.startX ≠ 0 := by
      rw [(sturmLiouvilleAtlas_endpoints b c hc).1, scalarDeterminant_one, ScalarShear.coordinate,
        Matrix.matrixOfFn_apply]
      decide +kernel
    have hi : scalarDeterminant 1 atlas.path.stopX ≠ 0 := sturmLiouvilleAtlas_stopX_ne_zero b c hc reg
    let ga := endpointGapOfDeterminant atlas.path.startX lo
    let gb := endpointGapOfDeterminant atlas.path.stopX hi
    maslovIndex atlas.path ga.gap gb.gap ga.gapPos gb.gapPos ga.bound gb.bound =
      ((Diagonalization.build (jacobiMatrix b c) (jacobiMatrix_hermitian b c)).signCounts.negative : Int) := by
  intro atlas lo hi ga gb
  have hAtlas : atlasMaslovTotal atlas lo hi = sturmLiouvilleMaslovTotal b c hc :=
    (sturmLiouvilleMaslovTotal_eq_atlas b c hc).symm
  exact (atlasMaslovTotal_eq_maslovIndex atlas lo hi).symm.trans
    (hAtlas.trans (discrete_morse_maslov_eq_negative_inertia b c hc reg))

end Purelib.LinearAlgebra.SpectralFlow.Maslov
