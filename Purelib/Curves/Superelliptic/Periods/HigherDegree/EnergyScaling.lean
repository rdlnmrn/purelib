module

public import Purelib.Topology.Surface.Cut.ClosedCycles.Primitive.IncrementRows
import Purelib.Topology.Surface.Sewing.SewnEnergyBoundary
public import Purelib.Topology.Surface.Sewing.SewnEnergyCombination
import Purelib.Algebra.FiniteSum.Fin
public import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Gaussian.Scale
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Scaling and scalar transfer helpers for higher-degree period energy -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr)
open Purelib.Data.Rat.Geometric.QuarterRadius
  (quarterRadius quarterRadius_antitone quarterRadius_eq_mul_pow)
open Purelib.Data renaming Vector → Vec
open Purelib.Data.Gaussian.Basic (Canonical conj)
open Purelib.Data.Gaussian.Basic.Canonical (ext)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Gaussian.Scale (scale)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Field (div_eq_mul_inv_direct div_mul_cancel_of_ne inv_mul_cancel)
open Purelib.Data.Rat.Fraction.Order
open Purelib.LinearAlgebra.Alternating.Handle.Basic (PivotIndices)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector NonzeroGaussianVector)
open Purelib.Topology.Polygon.Stokes (OrientedEdge OrientedTriangle PrimitivePoint edgeArea)
open Purelib.Topology.Surface.Boundary.HandleAreaBounds (sampledHandleArea)
open Purelib.Topology.Surface.Cut
open Purelib.Topology.Surface.Cut.BoundaryWord (ClosedCutWord CutBoundaryWord)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open Purelib.Topology.Surface.Sewing.SewingTree (SewnPatch)
open Purelib.Topology.Surface.Sewing.SewnEnergyBoundary (combinedValues_energy)
open Purelib.Topology.Surface.Sewing.SewnEnergyCombination (EnergySurfaces combinedValues)
open Purelib.Topology.Surface.Word

/-- Constructively decide whether a finite Gaussian vector is identically zero or has a nonzero entry. -/
public def decideZeroOrNonzero : {n : Nat} → (v : GaussianVector n) →
    PSum (∀ j, v j = 0) (NonzeroGaussianVector v)
  | 0, _ => PSum.inl fun j => Fin.elim0 j
  | n + 1, v =>
    let tail : GaussianVector n := Data.Vector.Basic.vectorOfFn fun i => v i.succ
    if h0 : v 0 = 0 then
      match decideZeroOrNonzero tail with
      | PSum.inl hTail =>
        PSum.inl fun j => by
          cases j using Fin.cases with
          | zero => exact h0
          | succ i => exact (Data.Vector.Basic.vectorOfFn_apply (fun k : Fin n => v k.succ) i).symm.trans (hTail i)
      | PSum.inr nz =>
        PSum.inr ⟨nz.index.succ, fun hEq =>
          nz.coefficient_nonzero
            ((Data.Vector.Basic.vectorOfFn_apply (fun k : Fin n => v k.succ) nz.index).trans hEq)⟩
    else
      PSum.inr ⟨0, h0⟩

/-- Scale both components of a `PrimitivePoint` by a rational scalar. -/
public def scalePoint (s : Rational) (p : PrimitivePoint) : PrimitivePoint :=
  ⟨scale s p.left, scale s p.right⟩

/-- Real rational scaling commutes with Gaussian conjugation. -/
private theorem conj_scale (s : Rational) (z : Canonical) :
    conj (scale s z) = scale s (conj z) := by
  refine ext rfl ?_
  change -(s * z.im) = s * (-z.im)
  ring1

/-- Conjugation distributes over subtraction. -/
public theorem conj_sub_eq_local (a b : Canonical) :
    conj a - conj b = conj (a - b) := by
  refine ext rfl ?_
  change (-a.im) - (-b.im) = -(a.im - b.im)
  ring1

/-- Real rational scaling distributes over Gaussian multiplication on the left. -/
private theorem scale_mul_left (s : Rational) (a b : Canonical) :
    scale s a * b = scale s (a * b) := by
  refine ext ?_ ?_
  · change (s * a.re) * b.re - (s * a.im) * b.im = s * (a.re * b.re - a.im * b.im)
    ring1
  · change (s * a.re) * b.im + (s * a.im) * b.re = s * (a.re * b.im + a.im * b.re)
    ring1

/-- Real rational scaling distributes over Gaussian multiplication on the right. -/
private theorem scale_mul_right (s : Rational) (a b : Canonical) :
    a * scale s b = scale s (a * b) := by
  have h1 : a * scale s b = scale s b * a := by ring1
  have h2 : a * b = b * a := by ring1
  rw [h1, scale_mul_left, h2]

/-- Applying `scale s` twice multiplies by `s ^ 2`. -/
private theorem scale_scale (s : Rational) (a : Canonical) :
    scale s (scale s a) = scale (s ^ 2) a := by
  refine ext ?_ ?_
  · change s * (s * a.re) = s ^ 2 * a.re; ring1
  · change s * (s * a.im) = s ^ 2 * a.im; ring1

/-- Real rational scaling distributes over Gaussian addition. -/
private theorem scale_add (s : Rational) (a b : Canonical) :
    scale s (a + b) = scale s a + scale s b := by
  refine ext ?_ ?_
  · change s * (a.re + b.re) = s * a.re + s * b.re; ring1
  · change s * (a.im + b.im) = s * a.im + s * b.im; ring1

/-- Real rational scaling distributes over Gaussian subtraction. -/
private theorem scale_sub (s : Rational) (a b : Canonical) :
    scale s (a - b) = scale s a - scale s b := by
  refine ext ?_ ?_
  · change s * (a.re - b.re) = s * a.re - s * b.re; ring1
  · change s * (a.im - b.im) = s * a.im - s * b.im; ring1

/-- Scaling by zero annihilates any Gaussian rational. -/
public theorem scale_zero_left (a : Canonical) : scale 0 a = 0 := by
  refine ext ?_ ?_
  · change (0 : Rational) * a.re = 0; ring1
  · change (0 : Rational) * a.im = 0; ring1

/-- Scaling zero yields zero. -/
private theorem scale_zero_right (s : Rational) : scale s 0 = 0 := by
  refine ext ?_ ?_
  · change s * 0 = 0; ring1
  · change s * 0 = 0; ring1

/-- Scaling a finite sum of Gaussian rationals by a rational scalar distributes inside `sumFin`. -/
private theorem sumFin_scale {n : Nat} (s : Rational) (f : Fin n → Canonical) :
    sumFin (fun j => scale s (f j)) = scale s (sumFin f) := by
  induction n with
  | zero => exact (scale_zero_right s).symm
  | succ n ih =>
    rw [Algebra.FiniteSum.Fin.sumFin_succ, Algebra.FiniteSum.Fin.sumFin_succ, ih, scale_add]

/-- Integer scalar multiplication on `Canonical` commutes with rational `scale`. -/
private theorem intMul_scale (s : Rational) (k : Int) (z : Canonical) :
    (k : Canonical) * scale s z = scale s ((k : Canonical) * z) :=
  scale_mul_right s (k : Canonical) z

/-- `scalePoint` commutes with `PrimitivePoint.sub`. -/
private theorem scalePoint_sub (s : Rational) (p q : PrimitivePoint) :
    (scalePoint s p).sub (scalePoint s q) = scalePoint s (p.sub q) :=
  congrArg₂ PrimitivePoint.mk (scale_sub s p.left q.left).symm (scale_sub s p.right q.right).symm

/-- `scalePoint` preserves `PrimitivePoint.zero`. -/
private theorem scalePoint_zero (s : Rational) :
    scalePoint s PrimitivePoint.zero = PrimitivePoint.zero :=
  congrArg₂ PrimitivePoint.mk (scale_zero_right s) (scale_zero_right s)

/-- `Pairing.linear` commutes with rational `scalePoint`. -/
private theorem pairing_linear_scale {count : Nat} (s : Rational) (weights : Vec Int count)
    (values : Vec PrimitivePoint count) :
    Pairing.linear weights (Data.Vector.Basic.vectorOfFn fun i => scalePoint s (values i)) =
      scalePoint s (Pairing.linear weights values) := by
  unfold Pairing.linear
  have hL :
      sumFin (fun i : Fin count => (weights i : Canonical) *
        ((Data.Vector.Basic.vectorOfFn fun k => scalePoint s (values k)) i).left) =
        scale s (sumFin fun i : Fin count => (weights i : Canonical) * (values i).left) := by
    rw [← sumFin_scale]
    exact sumFin_congr fun i => by
      rw [Data.Vector.Basic.vectorOfFn_apply]
      exact intMul_scale s (weights i) (values i).left
  have hR :
      sumFin (fun i : Fin count => (weights i : Canonical) *
        ((Data.Vector.Basic.vectorOfFn fun k => scalePoint s (values k)) i).right) =
        scale s (sumFin fun i : Fin count => (weights i : Canonical) * (values i).right) := by
    rw [← sumFin_scale]
    exact sumFin_congr fun i => by
      rw [Data.Vector.Basic.vectorOfFn_apply]
      exact intMul_scale s (weights i) (values i).right
  exact congrArg₂ PrimitivePoint.mk hL hR

/-- `edgeArea` scales quadratically under rational `scalePoint`. -/
private theorem edgeArea_scale (s : Rational) (p q : PrimitivePoint) :
    edgeArea (scalePoint s p) (scalePoint s q) = scale (s ^ 2) (edgeArea p q) := by
  unfold edgeArea scalePoint
  dsimp only
  rw [scale_mul_left, scale_mul_right, scale_scale, scale_mul_left, scale_mul_right, scale_scale, ← scale_sub]

/-- Pointwise equal handle readings produce identical `sampledHandleArea`. -/
private theorem sampledHandleArea_congr {count : Nat}
    (pivots : List (PivotIndices count))
    {f1 f2 l1 l2 : PivotIndices count → PrimitivePoint}
    (hf : ∀ p, f1 p = f2 p) (hl : ∀ p, l1 p = l2 p) :
    sampledHandleArea pivots f1 l1 = sampledHandleArea pivots f2 l2 := by
  induction pivots with
  | nil => rfl
  | cons pivot tail ih =>
    change edgeArea (f1 pivot) (l1 pivot) + sampledHandleArea tail f1 l1 =
      edgeArea (f2 pivot) (l2 pivot) + sampledHandleArea tail f2 l2
    rw [hf pivot, hl pivot, ih]

/-- `sampledHandleArea` scales quadratically under rational `scalePoint`. -/
private theorem sampledHandleArea_scale {count : Nat} (s : Rational)
    (pivots : List (PivotIndices count))
    (first last : PivotIndices count → PrimitivePoint) :
    sampledHandleArea pivots (fun p => scalePoint s (first p)) (fun p => scalePoint s (last p)) =
      scale (s ^ 2) (sampledHandleArea pivots first last) := by
  induction pivots with
  | nil => exact (scale_zero_right (s ^ 2)).symm
  | cons pivot tail ih =>
    change edgeArea (scalePoint s (first pivot)) (scalePoint s (last pivot)) +
        sampledHandleArea tail (fun p => scalePoint s (first p)) (fun p => scalePoint s (last p)) =
      scale (s ^ 2) (edgeArea (first pivot) (last pivot) + sampledHandleArea tail first last)
    rw [edgeArea_scale, ih, scale_add]

/-- Scaling the coefficient vector by a real rational scales `combinedValues` by `scalePoint s`. -/
public theorem combinedValues_scale {vertexCount faceCount dim : Nat}
    {faces : Fin faceCount → OrientedTriangle vertexCount}
    {patch : SewnPatch faces}
    {basisValues : Fin dim → Fin faceCount → PrimitiveValues 3}
    (surfaces : EnergySurfaces patch basisValues)
    (s : Rational) (c : GaussianVector dim) (v : Fin patch.cut.count) :
    combinedValues surfaces (Data.Vector.map (scale s) c) v = scalePoint s (combinedValues surfaces c v) := by
  rw [combinedValues_energy, combinedValues_energy]
  have hRight :
      sumFin (fun j : Fin dim => (Data.Vector.map (scale s) c) j *
        ((surfaces.get j).sewn.values v - (surfaces.get j).sewn.values patch.cut.anchor)) =
        scale s (sumFin fun j : Fin dim => c j *
          ((surfaces.get j).sewn.values v - (surfaces.get j).sewn.values patch.cut.anchor)) := by
    rw [← sumFin_scale]
    exact sumFin_congr fun j => by
      rw [Data.Vector.Basic.map_apply]
      exact scale_mul_left s (c j) _
  exact congrArg₂ PrimitivePoint.mk ((congrArg conj hRight).trans (conj_scale s _)) hRight

/-- `IncrementRows.area` scales quadratically under real rational scaling of the coefficient vector. -/
public theorem incrementRows_area_scale {vertexCount faceCount dim : Nat}
    {faces : Fin faceCount → OrientedTriangle vertexCount}
    {patch : SewnPatch faces}
    (cycles : ClosedCutWord.CyclePreparation patch.cut.vertexLabels patch.cut.boundary patch.cut.anchor)
    {basisValues : Fin dim → Fin faceCount → PrimitiveValues 3}
    (surfaces : EnergySurfaces patch basisValues)
    (s : Rational) (c : GaussianVector dim)
    (readC : cycles.2.2.PrimitiveSample (combinedValues surfaces c))
    (rowsC : cycles.2.2.IncrementRows readC)
    (readS : cycles.2.2.PrimitiveSample (combinedValues surfaces (Data.Vector.map (scale s) c)))
    (rowsS : cycles.2.2.IncrementRows readS) :
    (rowsS.area cycles.2.1).im = s ^ 2 * (rowsC.area cycles.2.1).im := by
  have hJump (chord : Fin cycles.1.word.alphabet.count) :
      readS.chords.jumps chord = scalePoint s (readC.chords.jumps chord) := by
    rw [← readS.chords.cycle_jump chord, ← readC.chords.cycle_jump chord,
      Topology.Surface.Sewing.CutCycleChains.ClosedCutCycle.increment_eq,
      Topology.Surface.Sewing.CutCycleChains.ClosedCutCycle.increment_eq,
      combinedValues_scale, combinedValues_scale, scalePoint_sub]
  have hJumpsVec : readS.chords.jumps =
      Data.Vector.Basic.vectorOfFn (fun chord => scalePoint s (readC.chords.jumps chord)) :=
    Data.Vector.Basic.vector_ext fun chord =>
      (hJump chord).trans
        (Data.Vector.Basic.vectorOfFn_apply (fun k => scalePoint s (readC.chords.jumps k)) chord).symm
  have hRow (row : Fin cycles.1.word.alphabet.count) :
      rowsS.val row = scalePoint s (rowsC.val row) := by
    rw [rowsS.property row, rowsC.property row, hJumpsVec, pairing_linear_scale]
  have hFirst (p : PivotIndices cycles.1.word.alphabet.count) :
      rowsS.first p = scalePoint s (rowsC.first p) := by
    change PrimitivePoint.zero.sub (rowsS.val p.2) = scalePoint s (PrimitivePoint.zero.sub (rowsC.val p.2))
    rw [hRow p.2, ← scalePoint_sub, scalePoint_zero]
  have hLast (p : PivotIndices cycles.1.word.alphabet.count) :
      rowsS.last p = scalePoint s (rowsC.last p) := hRow p.1
  have hArea : rowsS.area cycles.2.1 = scale (s ^ 2) (rowsC.area cycles.2.1) := by
    rw [rowsS.area_eq, rowsC.area_eq]
    have hEq : sampledHandleArea cycles.2.1.2.pivots rowsS.first rowsS.last =
        sampledHandleArea cycles.2.1.2.pivots (fun p => scalePoint s (rowsC.first p))
          (fun p => scalePoint s (rowsC.last p)) :=
      sampledHandleArea_congr cycles.2.1.2.pivots hFirst hLast
    exact hEq.trans (sampledHandleArea_scale s cycles.2.1.2.pivots rowsC.first rowsC.last)
  exact congrArg (fun z : Canonical => z.im) hArea

/-- Subtracting a constant `PrimitivePoint` preserves differences. -/
public theorem sub_point_cancel (a b c : PrimitivePoint) :
    (a.sub c).sub (b.sub c) = a.sub b := by
  unfold PrimitivePoint.sub
  exact congrArg₂ PrimitivePoint.mk (by ring1) (by ring1)

/-- Subtracting a constant `PrimitivePoint` preserves `CutBoundaryWord.generatorValues`. -/
public theorem generatorValues_eq_of_sub_anchor {source target : Nat}
    {labels : Fin source → Fin target} {edges : List (OrientedEdge source)}
    (word : CutBoundaryWord labels edges)
    (f g : Fin source → PrimitivePoint) (anchor : Fin source)
    (hShift : ∀ v, (f v).sub (f anchor) = g v) :
    WordArea.CutBoundaryWord.generatorValues word g = WordArea.CutBoundaryWord.generatorValues word f := by
  refine Data.Vector.Basic.vector_ext fun chord => ?_
  unfold WordArea.CutBoundaryWord.generatorValues
  rw [Data.Vector.Basic.vectorOfFn_apply, Data.Vector.Basic.vectorOfFn_apply]
  let e := word.alphabet.generators chord
  rw [← hShift e.finish, ← hShift e.start]
  exact sub_point_cancel (f e.finish) (f e.start) (f anchor)

/-- If `normSq (a - b) < δ^2` with `0 < δ`, then `b.im - δ < a.im`. -/
private theorem im_gt_of_normSq_sub_lt_sq (a b : Canonical) {δ : Rational} (hδ : 0 < δ)
    (hNorm : normSq (a - b) < δ ^ 2) : b.im - δ < a.im := by
  have hImSq : (a.im - b.im) ^ 2 ≤ normSq (a - b) := by
    change (a.im - b.im) ^ 2 ≤ (a.re - b.re) ^ 2 + (a.im - b.im) ^ 2
    exact (show (0 : Rational) + (a.im - b.im) ^ 2 = (a.im - b.im) ^ 2 by ring1).symm.trans_le
      (Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct _) (Basic.le_refl _))
  have hLt : (a.im - b.im) ^ 2 < δ ^ 2 := hImSq.trans_lt hNorm
  by_contra hNot
  have hGe : a.im ≤ b.im - δ := le_of_not_gt hNot
  have hDiffGe : δ ≤ b.im - a.im := by
    have h1 := Arithmetic.add_le_add_right_direct hGe δ
    have h3 : a.im + δ ≤ b.im := h1.trans_eq (by ring1)
    have h4 := Arithmetic.sub_le_sub_right_direct h3 a.im
    exact (show a.im + δ - a.im = δ by ring1) ▸ h4
  have hSqLe : δ ^ 2 ≤ (b.im - a.im) ^ 2 := Arithmetic.pow_le_pow_direct hδ.le hDiffGe 2
  exact not_lt_of_ge (hSqLe.trans_eq (by ring1)) hLt

/-- Scalar helper: `((2 * z).im) / 4 = z.im / 2`. -/
private theorem two_mul_im_div_four (z : Canonical) : (2 * z).im / 4 = z.im / 2 := by
  change (2 * z.im + 0 * z.re) / 4 = z.im / 2
  rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]
  have hInv : (2 : Rational) * (4 : Rational)⁻¹ = (2 : Rational)⁻¹ := by decide +kernel
  calc
    (2 * z.im + 0 * z.re) * (4 : Rational)⁻¹ = z.im * (2 * (4 : Rational)⁻¹) := by ring1
    _ = z.im * (2 : Rational)⁻¹ := congrArg (z.im * ·) hInv

/-- Scalar helper transferring normalized handle energy and `area_accurate_of_pairs` back to arbitrary `c`. -/
public theorem scaled_floor_transfer {ordFloor s normC rowImU rowImC : Rational}
    {evalArea rowAreaU : Canonical}
    (ordPos : 0 < ordFloor) (hsPos : 0 < s) (hHi : s ^ 2 * normC ≤ 2)
    (hEvalGt : ordFloor / 2 < (2 * evalArea).im / 4)
    (hRowsAcc : normSq (rowAreaU - evalArea) < (ordFloor / 2) ^ 2)
    (hRowImU : rowAreaU.im = rowImU)
    (hScaledIm : rowImU = s ^ 2 * rowImC) :
    (ordFloor / 8) * normC ≤ rowImC / 2 := by
  have hHalfPos : 0 < ordFloor / 2 := Field.div_pos_direct ordPos (by decide)
  have hImGt : evalArea.im - ordFloor / 2 < rowImU :=
    hRowImU ▸ im_gt_of_normSq_sub_lt_sq rowAreaU evalArea hHalfPos hRowsAcc
  have hEvalImGt : ordFloor < evalArea.im := by
    rw [two_mul_im_div_four] at hEvalGt
    have hMul := Arithmetic.mul_lt_mul_of_pos_right_direct hEvalGt (by decide : (0 : Rational) < 2)
    have hL : ordFloor / 2 * 2 = ordFloor := div_mul_cancel_of_ne _ _ (by decide)
    have hR : evalArea.im / 2 * 2 = evalArea.im := div_mul_cancel_of_ne _ _ (by decide)
    exact hL ▸ hR ▸ hMul
  have hHalfSub : ordFloor - ordFloor / 2 = ordFloor / 2 := by
    have h2 : ordFloor / 2 * 2 = ordFloor := div_mul_cancel_of_ne _ _ (by decide)
    calc
      ordFloor - ordFloor / 2 = ordFloor / 2 * 2 - ordFloor / 2 := congrArg (· - ordFloor / 2) h2.symm
      _ = ordFloor / 2 := by ring1
  have hRowsImGt : ordFloor / 2 < rowImU :=
    (hHalfSub ▸ Arithmetic.sub_lt_sub_right_direct hEvalImGt (ordFloor / 2)).trans hImGt
  have hLowerPos : 0 < ordFloor / 8 := Field.div_pos_direct ordPos (by decide)
  have hS2Pos : 0 < s ^ 2 := Arithmetic.pow_pos_direct hsPos 2
  have hL3 : (ordFloor / 8) * 2 = ordFloor / 4 := by
    rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]
    have hInv : (8 : Rational)⁻¹ * 2 = (4 : Rational)⁻¹ := by decide +kernel
    calc
      ordFloor * (8 : Rational)⁻¹ * 2 = ordFloor * ((8 : Rational)⁻¹ * 2) := by ring1
      _ = ordFloor * (4 : Rational)⁻¹ := congrArg (ordFloor * ·) hInv
  have hQuarterEq : (ordFloor / 2) / 2 = ordFloor / 4 := by
    rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct, div_eq_mul_inv_direct]
    have hInv : (2 : Rational)⁻¹ * (2 : Rational)⁻¹ = (4 : Rational)⁻¹ := by decide +kernel
    calc
      ordFloor * (2 : Rational)⁻¹ * (2 : Rational)⁻¹ = ordFloor * ((2 : Rational)⁻¹ * (2 : Rational)⁻¹) := by ring1
      _ = ordFloor * (4 : Rational)⁻¹ := congrArg (ordFloor * ·) hInv
  have hR2 : ordFloor / 4 ≤ rowImU / 2 := by
    rw [← hQuarterEq, div_eq_mul_inv_direct, div_eq_mul_inv_direct]
    exact (Arithmetic.mul_lt_mul_of_pos_right_direct hRowsImGt (Field.inv_pos_direct (by decide))).le
  have hS2Bound : s ^ 2 * ((ordFloor / 8) * normC) ≤ s ^ 2 * (rowImC / 2) := by
    have hL1 : s ^ 2 * ((ordFloor / 8) * normC) = (ordFloor / 8) * (s ^ 2 * normC) := by ring1
    have hR1 : s ^ 2 * (rowImC / 2) = rowImU / 2 := by
      rw [hScaledIm, div_eq_mul_inv_direct, div_eq_mul_inv_direct]; ring1
    rw [hL1, hR1]
    exact ((Arithmetic.mul_le_mul_of_nonneg_left_direct hHi hLowerPos.le).trans_eq hL3).trans hR2
  have hInvPos : 0 < (s ^ 2)⁻¹ := Field.inv_pos_direct hS2Pos
  have hCancel := Arithmetic.mul_le_mul_of_nonneg_left_direct hS2Bound hInvPos.le
  have hS2Cancel : (s ^ 2)⁻¹ * s ^ 2 = 1 := inv_mul_cancel _ hS2Pos.ne'
  have hLC : (s ^ 2)⁻¹ * (s ^ 2 * ((ordFloor / 8) * normC)) = (ordFloor / 8) * normC := by
    calc
      _ = ((s ^ 2)⁻¹ * s ^ 2) * ((ordFloor / 8) * normC) := by ring1
      _ = 1 * ((ordFloor / 8) * normC) := congrArg (· * _) hS2Cancel
      _ = _ := by ring1
  have hRC : (s ^ 2)⁻¹ * (s ^ 2 * (rowImC / 2)) = rowImC / 2 := by
    calc
      _ = ((s ^ 2)⁻¹ * s ^ 2) * (rowImC / 2) := by ring1
      _ = 1 * (rowImC / 2) := congrArg (· * _) hS2Cancel
      _ = _ := by ring1
  exact hLC ▸ hRC ▸ hCancel

/-- Scalar helper bounding `2 * g * (g * quarterRadius 1 stage)` by `quarterRadius (2 * g * g + 1) floorStage`. -/
public theorem weighted_quarter_le (g floorStage stage : Nat) (hStage : floorStage ≤ stage) :
    2 * (g : Rational) * ((g : Rational) * quarterRadius 1 stage) ≤
      quarterRadius (2 * (g : Rational) * (g : Rational) + 1) floorStage := by
  have hMul : 2 * (g : Rational) * ((g : Rational) * quarterRadius 1 stage) =
      quarterRadius (2 * (g : Rational) * (g : Rational)) stage := by
    rw [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]; ring1
  rw [hMul]
  have hScaleLe : 2 * (g : Rational) * (g : Rational) ≤ 2 * (g : Rational) * (g : Rational) + 1 := by
    have h1 := Arithmetic.add_le_add_direct (Basic.le_refl (2 * (g : Rational) * (g : Rational)))
      (show (0 : Rational) ≤ 1 by decide)
    exact (show 2 * (g : Rational) * (g : Rational) = 2 * (g : Rational) * (g : Rational) + 0 by ring1).trans_le h1
  have hLinNonneg : 0 ≤ 2 * (g : Rational) * (g : Rational) + 1 :=
    add_nonneg
      (Arithmetic.mul_nonneg_direct
        (Arithmetic.mul_nonneg_direct (by decide) (Data.Rat.Fraction.Cast.Order.natCast_le_direct (Nat.zero_le g)))
        (Data.Rat.Fraction.Cast.Order.natCast_le_direct (Nat.zero_le g)))
      (by decide)
  have hS1 : quarterRadius (2 * (g : Rational) * (g : Rational)) stage ≤
      quarterRadius (2 * (g : Rational) * (g : Rational) + 1) stage := by
    rw [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
    exact Arithmetic.mul_le_mul_of_nonneg_right_direct hScaleLe
      (Arithmetic.pow_nonneg_direct (by decide) stage)
  exact hS1.trans (quarterRadius_antitone hLinNonneg hStage)

/-- Scalar zero check: `x = 0 ^ 2 * x` implies `x = 0`, and `a * 0 ≤ 0 / 2`. -/
public theorem zero_floor_trivial (lower x : Rational) (hx : x = (0 : Rational) ^ 2 * x) :
    lower * 0 ≤ x / 2 := by
  have hx0 : x = 0 := hx.trans (by ring1)
  have hL : lower * 0 = 0 := by ring1
  have hR : (0 : Rational) / 2 = 0 := by decide
  rw [hx0, hL, hR]

/-- Sum of a constant rational over `Fin n` equals `n * c`. -/
public theorem sumFin_const_rat (n : Nat) (c : Rational) :
    sumFin (fun _ : Fin n => c) = (n : Rational) * c := by
  induction n with
  | zero =>
    change (0 : Rational) = (0 : Rational) * c
    ring1
  | succ n ih =>
    rw [Algebra.FiniteSum.Fin.sumFin_succ, ih, Nat.cast_succ]
    ring1

end Purelib.Curves.Superelliptic.Periods.HigherDegree
