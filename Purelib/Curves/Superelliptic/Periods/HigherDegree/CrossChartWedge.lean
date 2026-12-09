module

public import Purelib.Curves.Superelliptic.Periods.HigherDegree.GridHomotopy
import Purelib.Curves.Superelliptic.Periods.HigherDegree.SubdividedStokes
public import Purelib.Geometry.Rational.Affine
import Purelib.Integration.Polynomial.Gaussian.Pullback.Signed
public import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.EndpointWord
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Cast
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate
import Purelib.Integration.Polynomial.Gaussian.Pullback.SubdividedWedge
import Purelib.Tactic.Ring
import Purelib.Topology.Polygon.Stokes

/-! # Pure 0-binder cross-chart dyadic wedge comparison

Combines a stage-independent `signed_pullback_increment_le_of_bound` with
convex-box grid homotopy and `polylineWedge_diff_normSq_le` so both outer-fan
(ordinary–cap) and rim (ordinary–disk) contact wedges share one algebraic engine
with zero `d`-dependence in outer observation clocks.
-/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_succ sumFin_zero)
open Purelib.Data.Rat.Geometric.QuarterRadius
  (quarterRadius quarterRadius_antitone quarterRadius_eq_mul_pow quarterRadius_nonneg)
open Purelib.Approximation.Rational.Geometric.Search (Selection)
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_mul normSq_neg normSq_nonneg)
open Purelib.Data.Gaussian.Norm.Bounds (normSq_add_le_two normSq_sub_le_via normSq_sub_symm)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Affine (line)
open Purelib.Integration.Polynomial.Gaussian.Cell.Primitive (pullback_pair_increment_bound)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box (denseEvalNormBound normSq_eval_le_denseEvalNormBound)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate.DensePrimitive
  (dyadicEdgeWedge dyadicEdgeWedge_reverse)
open Purelib.Topology.Polygon.Stokes (PrimitivePoint edgeArea)

/-- Direct constructive natural-addition cast to `Rational` without `propext`. -/
private theorem cross_natCast_add_rat (a b : Nat) :
    ((a + b : Nat) : Rational) = (a : Rational) + (b : Rational) := by
  induction b with
  | zero => change (a : Rational) = (a : Rational) + 0; ring1
  | succ b ih => rw [Nat.add_succ, Nat.cast_succ, Nat.cast_succ, ih]; ring1

/-- Identity `((2^m : Nat) : Rational)^2 * (1/4)^m = 1`. -/
private theorem cross_pow_two_sq_mul_quarter_pow (m : Nat) :
    ((2 ^ m : Nat) : Rational) ^ 2 * (1 / 4 : Rational) ^ m = 1 := by
  induction m with
  | zero => decide +kernel
  | succ k ih =>
    have hNat : ((2 ^ (k + 1) : Nat) : Rational) = ((2 ^ k : Nat) : Rational) * 2 := by
      have hTwoNat : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := (Nat.pow_succ 2 k).trans (Nat.mul_two (2 ^ k))
      rw [hTwoNat, cross_natCast_add_rat]; ring1
    rw [hNat, pow_succ]
    have h4 : (2 : Rational) ^ 2 * (1 / 4 : Rational) = 1 := by decide +kernel
    calc
      (((2 ^ k : Nat) : Rational) * 2) ^ 2 * ((1 / 4 : Rational) ^ k * (1 / 4 : Rational))
        = (((2 ^ k : Nat) : Rational) ^ 2 * (1 / 4 : Rational) ^ k) * ((2 : Rational) ^ 2 * (1 / 4 : Rational)) := by
            ring1
      _ = 1 * 1 := by rw [ih, h4]
      _ = 1 := by ring1

/-- Norm-squared bound on a 3-way sum of Gaussian rationals. -/
private theorem cross_normSq_three_sum_le (x y z : Canonical) :
    normSq (x + y + z) ≤ 3 * (normSq x + normSq y + normSq z) := by
  have hRe : (x.re + y.re + z.re) ^ 2 ≤ 3 * (x.re ^ 2 + y.re ^ 2 + z.re ^ 2) := by
    have hSq : 0 ≤ (x.re - y.re) ^ 2 + (y.re - z.re) ^ 2 + (z.re - x.re) ^ 2 :=
      add_nonneg (add_nonneg (Arithmetic.sq_nonneg_direct _) (Arithmetic.sq_nonneg_direct _))
        (Arithmetic.sq_nonneg_direct _)
    have hId : 3 * (x.re ^ 2 + y.re ^ 2 + z.re ^ 2) - (x.re + y.re + z.re) ^ 2 =
        (x.re - y.re) ^ 2 + (y.re - z.re) ^ 2 + (z.re - x.re) ^ 2 := by ring1
    have h1 := Arithmetic.add_le_add_right_direct (hId ▸ hSq) ((x.re + y.re + z.re) ^ 2)
    exact ((by ring1 : (x.re + y.re + z.re) ^ 2 = 0 + (x.re + y.re + z.re) ^ 2).trans_le h1).trans_eq (by ring1)
  have hIm : (x.im + y.im + z.im) ^ 2 ≤ 3 * (x.im ^ 2 + y.im ^ 2 + z.im ^ 2) := by
    have hSq : 0 ≤ (x.im - y.im) ^ 2 + (y.im - z.im) ^ 2 + (z.im - x.im) ^ 2 :=
      add_nonneg (add_nonneg (Arithmetic.sq_nonneg_direct _) (Arithmetic.sq_nonneg_direct _))
        (Arithmetic.sq_nonneg_direct _)
    have hId : 3 * (x.im ^ 2 + y.im ^ 2 + z.im ^ 2) - (x.im + y.im + z.im) ^ 2 =
        (x.im - y.im) ^ 2 + (y.im - z.im) ^ 2 + (z.im - x.im) ^ 2 := by ring1
    have h1 := Arithmetic.add_le_add_right_direct (hId ▸ hSq) ((x.im + y.im + z.im) ^ 2)
    exact ((by ring1 : (x.im + y.im + z.im) ^ 2 = 0 + (x.im + y.im + z.im) ^ 2).trans_le h1).trans_eq (by ring1)
  change (x.re + y.re + z.re) ^ 2 + (x.im + y.im + z.im) ^ 2 ≤
    3 * ((x.re ^ 2 + x.im ^ 2) + (y.re ^ 2 + y.im ^ 2) + (z.re ^ 2 + z.im ^ 2))
  exact (Arithmetic.add_le_add_direct hRe hIm).trans_eq (by ring1)

/-- Pure-rational rearrangement helper for `signed_pullback_increment_le_of_bound`. -/
private theorem signed_pullback_combine_eq
    (sr tr wid coef tb chq chr ss ts st : Rational) :
    2 * (2 * (sr * (ss * st ^ 2) ^ 2 + wid * (ss * st ^ 2)) +
      2 * (coef * (ss * st ^ 2) + 2 * (tr * (ts * st ^ 2) ^ 2 + tb * (chq * (st ^ 2) ^ 2 + chr)))) =
    (4 * (wid + coef) * ss) * st ^ 2 +
      (4 * sr * ss ^ 2 + 8 * tr * ts ^ 2 + 8 * tb * chq) * (st ^ 2) ^ 2 + 8 * tb * chr := by
  ring1

set_option cleanup.letToHave false in
/-- Stage-independent signed pullback increment bound taking an explicit `targetBound` on `normSq (fT.eval targetStop)`
instead of `denseEvalNormBound`. -/
public theorem signed_pullback_increment_le_of_bound
    {sourceCoefficient targetCoefficient : CoefficientPolynomial} {sourceBox targetBox : Box}
    (source : DensePrimitive sourceCoefficient sourceBox)
    (target : DensePrimitive targetCoefficient targetBox)
    {sourceStart sourceStop targetStart targetStop tangent reading : Canonical}
    (sourceStartInside : sourceBox.Contains sourceStart) (sourceStopInside : sourceBox.Contains sourceStop)
    (targetStartInside : targetBox.Contains targetStart) (targetStopInside : targetBox.Contains targetStop)
    {widthError coefficientBound targetBound sourceScale targetScale chordQuartic chordResidual step : Rational}
    (width : normSq (reading - sourceCoefficient.eval sourceStart) ≤ widthError)
    (coefficient : normSq (reading - targetCoefficient.eval targetStop * tangent) ≤ coefficientBound)
    (targetBoundOk : normSq (targetCoefficient.eval targetStop) ≤ targetBound)
    (chord : normSq (targetStart - targetStop - tangent * (sourceStop - sourceStart)) ≤
      chordQuartic * (step ^ 2) ^ 2 + chordResidual)
    (sourceMovement : normSq (sourceStop - sourceStart) ≤ sourceScale * step ^ 2)
    (targetMovement : normSq (targetStart - targetStop) ≤ targetScale * step ^ 2) :
    normSq ((source.value.eval sourceStop - source.value.eval sourceStart) +
      (target.value.eval targetStop - target.value.eval targetStart)) ≤
      (4 * (widthError + coefficientBound) * sourceScale) * step ^ 2 +
        (4 * source.remainderBound * sourceScale ^ 2 + 8 * target.remainderBound * targetScale ^ 2 +
          8 * targetBound * chordQuartic) * (step ^ 2) ^ 2 + 8 * targetBound * chordResidual := by
  let displacement := sourceStop - sourceStart
  let targetDisplacement := targetStart - targetStop
  let targetDensity := targetCoefficient.eval targetStop
  let sourceIncrement := source.value.eval sourceStop - source.value.eval sourceStart
  let targetIncrement := target.value.eval targetStart - target.value.eval targetStop
  let sourceLinear := reading * displacement
  let targetLinear := (targetDensity * tangent) * displacement
  have width' := (normSq_sub_symm (sourceCoefficient.eval sourceStart) reading).trans_le width
  have sourceError := source.increment_bound_of_coefficient_error sourceStartInside sourceStopInside width'
  have targetError := pullback_pair_increment_bound target targetStopInside targetStartInside displacement tangent
  have linear : normSq (sourceLinear - targetLinear) =
      normSq (reading - targetDensity * tangent) * normSq displacement := by
    have difference : sourceLinear - targetLinear = (reading - targetDensity * tangent) * displacement := by
      dsimp only [sourceLinear, targetLinear]; ring1
    exact (congrArg normSq difference).trans (normSq_mul _ _)
  have intermediate := (normSq_sub_le_via sourceLinear targetLinear targetIncrement).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_direct linear.le ((normSq_sub_symm targetLinear targetIncrement).trans_le targetError))
      (by decide))
  have estimate := (normSq_sub_le_via sourceIncrement sourceLinear targetIncrement).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_direct sourceError intermediate) (by decide))
  have signed : (source.value.eval sourceStop - source.value.eval sourceStart) +
      (target.value.eval targetStop - target.value.eval targetStart) = sourceIncrement - targetIncrement := by
    dsimp only [sourceIncrement, targetIncrement]; ring1
  rw [signed]
  have widthNonneg : 0 ≤ widthError := (normSq_nonneg _).trans width
  have coeffNonneg : 0 ≤ coefficientBound := (normSq_nonneg _).trans coefficient
  have targetNonneg : 0 ≤ targetBound := (normSq_nonneg _).trans targetBoundOk
  have sourceSq : normSq displacement ^ 2 ≤ (sourceScale * step ^ 2) ^ 2 :=
    Arithmetic.pow_le_pow_direct (normSq_nonneg _) sourceMovement 2
  have targetSq : normSq targetDisplacement ^ 2 ≤ (targetScale * step ^ 2) ^ 2 :=
    Arithmetic.pow_le_pow_direct (normSq_nonneg _) targetMovement 2
  have hSrcRem := Arithmetic.mul_le_mul_of_nonneg_left_direct sourceSq source.remainderBound_nonnegative
  have hSrcWid := Arithmetic.mul_le_mul_of_nonneg_left_direct sourceMovement widthNonneg
  have hCoeffMul := Arithmetic.mul_le_mul_direct coefficient sourceMovement (normSq_nonneg _) coeffNonneg
  have hTgtRem := Arithmetic.mul_le_mul_of_nonneg_left_direct targetSq target.remainderBound_nonnegative
  have hChordMul := Arithmetic.mul_le_mul_direct targetBoundOk chord (normSq_nonneg _) targetNonneg
  refine estimate.trans ?_
  exact (Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_direct
      (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct hSrcRem hSrcWid) (by decide))
      (Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct hCoeffMul
          (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct hTgtRem hChordMul) (by decide)))
        (by decide)))
    (by decide)).trans_eq
    (signed_pullback_combine_eq source.remainderBound target.remainderBound widthError coefficientBound
      targetBound chordQuartic chordResidual sourceScale targetScale step)

/-- Exact telescoping identity for shifting a polyline's `PrimitivePoint` anchor by a constant `shift`. -/
private theorem sumFin_edgeArea_shift (shift : PrimitivePoint) :
    ∀ {n : Nat} (p : Fin (n + 1) → PrimitivePoint),
      sumFin (fun r : Fin n => edgeArea ((p r.castSucc).add shift) ((p r.succ).add shift)) -
        sumFin (fun r : Fin n => edgeArea (p r.castSucc) (p r.succ)) =
        shift.left * ((p (Fin.last n)).right - (p 0).right) -
          shift.right * ((p (Fin.last n)).left - (p 0).left)
  | 0, p => by
    have hZ1 : sumFin (fun r : Fin 0 => edgeArea ((p r.castSucc).add shift) ((p r.succ).add shift)) = 0 :=
      (sumFin_congr fun i => Fin.elim0 i).trans sumFin_zero
    have hZ2 : sumFin (fun r : Fin 0 => edgeArea (p r.castSucc) (p r.succ)) = 0 :=
      (sumFin_congr fun i => Fin.elim0 i).trans sumFin_zero
    rw [hZ1, hZ2]
    have hSame : Fin.last 0 = (0 : Fin 1) := Fin.ext rfl
    rw [hSame]; ring1
  | n + 1, p => by
    rw [sumFin_succ, sumFin_succ]
    have ih := sumFin_edgeArea_shift shift (fun k : Fin (n + 1) => p k.succ)
    have hStep : edgeArea ((p 0).add shift) ((p (Fin.succ 0)).add shift) - edgeArea (p 0) (p (Fin.succ 0)) =
        shift.left * ((p (Fin.succ 0)).right - (p 0).right) -
          shift.right * ((p (Fin.succ 0)).left - (p 0).left) := by
      unfold edgeArea PrimitivePoint.add; ring1
    have hLast : (Fin.last n).succ = Fin.last (n + 1) := Fin.ext rfl
    rw [hLast] at ih
    have hCongr1 :
        sumFin (fun r : Fin n => edgeArea ((p r.succ.castSucc).add shift) ((p r.succ.succ).add shift)) =
        sumFin (fun r : Fin n => edgeArea ((p r.castSucc.succ).add shift) ((p r.succ.succ).add shift)) :=
      sumFin_congr fun r => by
        have hIdx : r.succ.castSucc = r.castSucc.succ := Fin.ext rfl
        rw [hIdx]
    have hCongr2 :
        sumFin (fun r : Fin n => edgeArea (p r.succ.castSucc) (p r.succ.succ)) =
        sumFin (fun r : Fin n => edgeArea (p r.castSucc.succ) (p r.succ.succ)) :=
      sumFin_congr fun r => by
        have hIdx : r.succ.castSucc = r.castSucc.succ := Fin.ext rfl
        rw [hIdx]
    rw [hCongr1, hCongr2]
    calc
      (edgeArea ((p 0).add shift) ((p (Fin.succ 0)).add shift) +
          sumFin (fun r : Fin n => edgeArea ((p r.castSucc.succ).add shift) ((p r.succ.succ).add shift))) -
        (edgeArea (p 0) (p (Fin.succ 0)) +
          sumFin (fun r : Fin n => edgeArea (p r.castSucc.succ) (p r.succ.succ)))
        = (edgeArea ((p 0).add shift) ((p (Fin.succ 0)).add shift) - edgeArea (p 0) (p (Fin.succ 0))) +
          (sumFin (fun r : Fin n => edgeArea ((p r.castSucc.succ).add shift) ((p r.succ.succ).add shift)) -
            sumFin (fun r : Fin n => edgeArea (p r.castSucc.succ) (p r.succ.succ))) := by ring1
      _ = (shift.left * ((p (Fin.succ 0)).right - (p 0).right) -
            shift.right * ((p (Fin.succ 0)).left - (p 0).left)) +
          (shift.left * ((p (Fin.last (n + 1))).right - (p (Fin.succ 0)).right) -
            shift.right * ((p (Fin.last (n + 1))).left - (p (Fin.succ 0)).left)) := by rw [hStep, ih]
      _ = shift.left * ((p (Fin.last (n + 1))).right - (p 0).right) -
          shift.right * ((p (Fin.last (n + 1))).left - (p 0).left) := by ring1

/-- Depth floor ensuring both the convex-box grid cell diameter `≤ 1` and the decaying `(1/4)^d` geometric + quartic
error terms are paid. -/
public def crossChartDepth (boxS : Box) (p0 q0 : CoefficientPolynomial) (remL0 remR0 : Rational)
    (uStepScale stepScale quarticScale target : Rational)
    (stepScaleNonneg : 0 ≤ stepScale) (quarticNonneg : 0 ≤ quarticScale) (targetPos : 0 < target) : Nat :=
  let coeff := max 0 (max (denseEvalNormBound p0 boxS) (denseEvalNormBound q0 boxS))
  let rem := max 0 (max remL0 remR0)
  let factor : Rational := 16 * (2 * coeff * rem + rem ^ 2)
  let cellScale : Rational := 8 * (max uStepScale boxS.diagonalSq + boxS.diagonalSq)
  have hCellNonneg : 0 ≤ cellScale :=
    Arithmetic.mul_nonneg_direct (by decide)
      (add_nonneg (boxS.diagonalSq_nonneg.trans (Basic.le_max_right _ _)) boxS.diagonalSq_nonneg)
  have hFactorNonneg : 0 ≤ factor :=
    Arithmetic.mul_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 16)
      (add_nonneg
        (Arithmetic.mul_nonneg_direct
          (Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) (Basic.le_max_left _ _))
          (Basic.le_max_left _ _))
        (Arithmetic.sq_nonneg_direct rem))
  let dUnit := (Selection.build cellScale hCellNonneg 0 1 (by decide)).stage
  let geomScale : Rational := 24 * factor * cellScale ^ 3
  have hGeomNonneg : 0 ≤ geomScale :=
    Arithmetic.mul_nonneg_direct
      (Arithmetic.mul_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 24) hFactorNonneg)
      (Arithmetic.pow_nonneg_direct hCellNonneg 3)
  let dGeom := (Selection.build geomScale hGeomNonneg 0 (target / 18)
    (Field.div_pos_direct targetPos (by decide +kernel : (0 : Rational) < 18))).stage
  let qScale : Rational := 16 * stepScale * quarticScale
  have hQNonneg : 0 ≤ qScale :=
    Arithmetic.mul_nonneg_direct
      (Arithmetic.mul_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 16) stepScaleNonneg) quarticNonneg
  let dQuartic := (Selection.build qScale hQNonneg 0 (target / 27)
    (Field.div_pos_direct targetPos (by decide +kernel : (0 : Rational) < 27))).stage
  max dUnit (max dGeom dQuartic)

/-- Extract the three component stage inequalities from `crossChartDepth`. -/
private theorem crossChartDepth_specs (boxS : Box) (p0 q0 : CoefficientPolynomial) (remL0 remR0 : Rational)
    (uStepScale stepScale quarticScale target : Rational)
    (stepScaleNonneg : 0 ≤ stepScale) (quarticNonneg : 0 ≤ quarticScale) (targetPos : 0 < target)
    {d : Nat}
    (hD : crossChartDepth boxS p0 q0 remL0 remR0 uStepScale stepScale quarticScale target
      stepScaleNonneg quarticNonneg targetPos ≤ d) :
    let coeff := max 0 (max (denseEvalNormBound p0 boxS) (denseEvalNormBound q0 boxS))
    let rem := max 0 (max remL0 remR0)
    let factor : Rational := 16 * (2 * coeff * rem + rem ^ 2)
    let cellScale : Rational := 8 * (max uStepScale boxS.diagonalSq + boxS.diagonalSq)
    cellScale * (1 / 4 : Rational) ^ d ≤ 1 ∧
      (24 * factor * cellScale ^ 3) * (1 / 4 : Rational) ^ d ≤ target / 18 ∧
      (16 * stepScale * quarticScale) * (1 / 4 : Rational) ^ d ≤ target / 27 := by
  intro coeff rem factor cellScale
  have hCellNonneg : 0 ≤ cellScale :=
    Arithmetic.mul_nonneg_direct (by decide)
      (add_nonneg (boxS.diagonalSq_nonneg.trans (Basic.le_max_right _ _)) boxS.diagonalSq_nonneg)
  have hFactorNonneg : 0 ≤ factor :=
    Arithmetic.mul_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 16)
      (add_nonneg
        (Arithmetic.mul_nonneg_direct
          (Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) (Basic.le_max_left _ _))
          (Basic.le_max_left _ _))
        (Arithmetic.sq_nonneg_direct rem))
  have hGeomNonneg : 0 ≤ 24 * factor * cellScale ^ 3 :=
    Arithmetic.mul_nonneg_direct
      (Arithmetic.mul_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 24) hFactorNonneg)
      (Arithmetic.pow_nonneg_direct hCellNonneg 3)
  have hQNonneg : 0 ≤ 16 * stepScale * quarticScale :=
    Arithmetic.mul_nonneg_direct
      (Arithmetic.mul_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 16) stepScaleNonneg) quarticNonneg
  let selUnit := Selection.build cellScale hCellNonneg 0 1 (by decide)
  let selGeom := Selection.build (24 * factor * cellScale ^ 3) hGeomNonneg 0 (target / 18)
    (Field.div_pos_direct targetPos (by decide +kernel : (0 : Rational) < 18))
  let selQ := Selection.build (16 * stepScale * quarticScale) hQNonneg 0 (target / 27)
    (Field.div_pos_direct targetPos (by decide +kernel : (0 : Rational) < 27))
  have h1 : selUnit.stage ≤ d := by
    unfold crossChartDepth at hD
    exact (Data.Nat.Order.le_max_left _ _).trans hD
  have h2 : selGeom.stage ≤ d := by
    unfold crossChartDepth at hD
    exact ((Data.Nat.Order.le_max_left _ _).trans (Data.Nat.Order.le_max_right _ _)).trans hD
  have h3 : selQ.stage ≤ d := by
    unfold crossChartDepth at hD
    exact ((Data.Nat.Order.le_max_right _ _).trans (Data.Nat.Order.le_max_right _ _)).trans hD
  refine ⟨?_, ?_, ?_⟩
  · rw [← quarterRadius_eq_mul_pow]
    exact (quarterRadius_antitone hCellNonneg h1).trans (selUnit.allowance_eq.symm.trans_le selUnit.accurate.le)
  · rw [← quarterRadius_eq_mul_pow]
    exact (quarterRadius_antitone hGeomNonneg h2).trans (selGeom.allowance_eq.symm.trans_le selGeom.accurate.le)
  · rw [← quarterRadius_eq_mul_pow]
    exact (quarterRadius_antitone hQNonneg h3).trans (selQ.allowance_eq.symm.trans_le selQ.accurate.le)

variable {boxS : Box} {p0 q0 : CoefficientPolynomial}
  (left0 : DensePrimitive p0 boxS) (right0 : DensePrimitive q0 boxS)
  (pS qS : Canonical → Canonical) (pairO : Canonical → PrimitivePoint)
  {M eps uStepScale stepScale linScale quarticScale residScale target : Rational}
  (mNonneg : 0 ≤ M) (epsNonneg : 0 ≤ eps)
  (stepScaleNonneg : 0 ≤ stepScale)
  (linNonneg : 0 ≤ linScale) (quarticNonneg : 0 ≤ quarticScale) (residNonneg : 0 ≤ residScale)
  (targetPos : 0 < target)

include mNonneg epsNonneg linNonneg residNonneg in
/-- Pure-algebra cross-chart dyadic wedge defect bound:
combines anchor shift (`T1`), convex-box grid homotopy (`T2`), and `polylineWedge_diff_normSq_le` (`T3`)
at any depth `d ≥ crossChartDepth`, with zero `d`-dependence in `eps`, endpoint gaps, or `linScale`. -/
public theorem crossChart_dyadic_defect_le
    (lipPS : ∀ {a b}, boxS.Contains a → boxS.Contains b → normSq (pS b - pS a) ≤ M * normSq (b - a))
    (lipQS : ∀ {a b}, boxS.Contains a → boxS.Contains b → normSq (qS b - qS a) ≤ M * normSq (b - a))
    (lipP0 : ∀ {a b}, boxS.Contains a → boxS.Contains b →
      normSq (left0.value.eval b - left0.value.eval a) ≤ M * normSq (b - a))
    (lipQ0 : ∀ {a b}, boxS.Contains a → boxS.Contains b →
      normSq (right0.value.eval b - right0.value.eval a) ≤ M * normSq (b - a))
    (gapP : ∀ {a b}, boxS.Contains a → boxS.Contains b →
      normSq ((pS b - pS a) - (left0.value.eval b - left0.value.eval a)) ≤ eps * normSq (b - a))
    (gapQ : ∀ {a b}, boxS.Contains a → boxS.Contains b →
      normSq ((qS b - qS a) - (right0.value.eval b - right0.value.eval a)) ≤ eps * normSq (b - a))
    {tStart tEnd oStart oEnd : Canonical}
    (tStartIn : boxS.Contains tStart) (tEndIn : boxS.Contains tEnd)
    {d : Nat}
    (hD : crossChartDepth boxS p0 q0 left0.remainderBound right0.remainderBound
      uStepScale stepScale quarticScale target stepScaleNonneg quarticNonneg targetPos ≤ d)
    (u : Fin (2 ^ d + 1) → Canonical)
    (uIn : ∀ k, boxS.Contains (u k))
    (uStep : ∀ r : Fin (2 ^ d), normSq (u r.succ - u r.castSucc) ≤ uStepScale * (1 / 4 : Rational) ^ d)
    (uValStep : ∀ r : Fin (2 ^ d),
      normSq (pS (u r.succ) - pS (u r.castSucc)) ≤ stepScale * (1 / 4 : Rational) ^ d ∧
      normSq (qS (u r.succ) - qS (u r.castSucc)) ≤ stepScale * (1 / 4 : Rational) ^ d)
    (oValStep : ∀ r : Fin (2 ^ d),
      let a := dyadicPoint oEnd oStart d r.castSucc
      let b := dyadicPoint oEnd oStart d r.succ
      normSq ((pairO b).left - (pairO a).left) ≤ stepScale * (1 / 4 : Rational) ^ d ∧
      normSq ((pairO b).right - (pairO a).right) ≤ stepScale * (1 / 4 : Rational) ^ d)
    (incDiff : ∀ r : Fin (2 ^ d),
      let a := dyadicPoint oEnd oStart d r.castSucc
      let b := dyadicPoint oEnd oStart d r.succ
      let diffB := linScale * (1 / 4 : Rational) ^ d +
        quarticScale * ((1 / 4 : Rational) ^ d) ^ 2 + residScale
      normSq ((pS (u r.succ) - pS (u r.castSucc)) + ((pairO a).left - (pairO b).left)) ≤ diffB ∧
      normSq ((qS (u r.succ) - qS (u r.castSucc)) + ((pairO a).right - (pairO b).right)) ≤ diffB)
    (hEpsPaid :
      let cellScale : Rational := 8 * (max uStepScale boxS.diagonalSq + boxS.diagonalSq)
      384 * M * eps * cellScale ^ 2 ≤ target / 18)
    (hEndStartPaid : 16 * M ^ 2 * boxS.diagonalSq * normSq (tStart - u 0) ≤ target / 18)
    (hEndFinishPaid : 12 * M ^ 2 * boxS.diagonalSq * normSq (tEnd - u (Fin.last (2 ^ d))) ≤ target / 18)
    (hLinPaid : 16 * stepScale * linScale ≤ target / 27)
    (hResidPaid : 16 * ((2 ^ d : Nat) : Rational) ^ 2 * stepScale * residScale ≤ target / 27) :
    let pairS (z : Canonical) : PrimitivePoint := ⟨pS z, qS z⟩
    normSq (dyadicEdgeWedge (fun z => (pairS z).sub (pairS tStart)) tStart tEnd d +
      dyadicEdgeWedge (fun z => (pairO z).sub (pairO oStart)) oStart oEnd d) ≤ target := by
  intro pairS
  let t (k : Fin (2 ^ d + 1)) : Canonical := dyadicPoint tStart tEnd d k
  let oRev (k : Fin (2 ^ d + 1)) : Canonical := dyadicPoint oEnd oStart d k
  let gS (z : Canonical) : PrimitivePoint := (pairS z).sub (pairS (u 0))
  let gT (z : Canonical) : PrimitivePoint := (pairS z).sub (pairS tStart)
  let gO (z : Canonical) : PrimitivePoint := (pairO z).sub (pairO oEnd)
  have hEdgeT : dyadicEdgeWedge gT tStart tEnd d =
      sumFin (fun r : Fin (2 ^ d) => edgeArea (gT (t r.castSucc)) (gT (t r.succ))) :=
    dyadicEdgeWedge_eq_polyline gT tStart tEnd d
  have hEdgeO : dyadicEdgeWedge (fun z => (pairO z).sub (pairO oStart)) oStart oEnd d =
      -sumFin (fun r : Fin (2 ^ d) => edgeArea (gO (oRev r.castSucc)) (gO (oRev r.succ))) := by
    rw [dyadicEdgeWedge_sub_start_eq_sub_finish pairO oStart oEnd d, dyadicEdgeWedge_reverse gO oEnd oStart d,
      dyadicEdgeWedge_eq_polyline gO oEnd oStart d]
  let T1 : Canonical :=
    sumFin (fun r : Fin (2 ^ d) => edgeArea (gT (t r.castSucc)) (gT (t r.succ))) -
      sumFin (fun r : Fin (2 ^ d) => edgeArea (gS (t r.castSucc)) (gS (t r.succ)))
  let T2 : Canonical :=
    sumFin (fun r : Fin (2 ^ d) => edgeArea (gS (t r.castSucc)) (gS (t r.succ))) -
      sumFin (fun r : Fin (2 ^ d) => edgeArea (gS (u r.castSucc)) (gS (u r.succ)))
  let T3 : Canonical :=
    sumFin (fun r : Fin (2 ^ d) => edgeArea (gS (u r.castSucc)) (gS (u r.succ))) -
      sumFin (fun r : Fin (2 ^ d) => edgeArea (gO (oRev r.castSucc)) (gO (oRev r.succ)))
  have hSplit : dyadicEdgeWedge gT tStart tEnd d +
      dyadicEdgeWedge (fun z => (pairO z).sub (pairO oStart)) oStart oEnd d = T1 + T2 + T3 := by
    rw [hEdgeT, hEdgeO]; dsimp only [T1, T2, T3]; ring1
  rw [hSplit]
  -- Bound T1 (anchor shift from tStart to u 0)
  have hT1 : normSq T1 ≤ 4 * M ^ 2 * boxS.diagonalSq * normSq (tStart - u 0) := by
    let shift : PrimitivePoint := (pairS (u 0)).sub (pairS tStart)
    have hShiftEq (z : Canonical) : gT z = (gS z).add shift := by
      unfold gT gS shift PrimitivePoint.sub PrimitivePoint.add
      exact congrArg₂ PrimitivePoint.mk (by ring1) (by ring1)
    have hSumEq : T1 = shift.left * ((gS (t (Fin.last (2 ^ d)))).right - (gS (t 0)).right) -
        shift.right * ((gS (t (Fin.last (2 ^ d)))).left - (gS (t 0)).left) := by
      dsimp only [T1]
      have hCongr : sumFin (fun r : Fin (2 ^ d) => edgeArea (gT (t r.castSucc)) (gT (t r.succ))) =
          sumFin (fun r : Fin (2 ^ d) => edgeArea ((gS (t r.castSucc)).add shift) ((gS (t r.succ)).add shift)) :=
        sumFin_congr fun r => by rw [hShiftEq, hShiftEq]
      rw [hCongr]
      exact sumFin_edgeArea_shift shift (fun k => gS (t k))
    have hT0 : t 0 = tStart := dyadicPoint_zero tStart tEnd d
    have hTL : t (Fin.last (2 ^ d)) = tEnd := dyadicPoint_last tStart tEnd d
    have hSL : normSq shift.left ≤ M * normSq (tStart - u 0) :=
      (lipPS tStartIn (uIn 0)).trans_eq (congrArg (M * ·) (normSq_sub_symm (u 0) tStart))
    have hSR : normSq shift.right ≤ M * normSq (tStart - u 0) :=
      (lipQS tStartIn (uIn 0)).trans_eq (congrArg (M * ·) (normSq_sub_symm (u 0) tStart))
    have hDL : normSq ((gS (t (Fin.last (2 ^ d)))).left - (gS (t 0)).left) ≤ M * boxS.diagonalSq := by
      have hE : (gS (t (Fin.last (2 ^ d)))).left - (gS (t 0)).left = pS tEnd - pS tStart := by
        rw [hTL, hT0]; unfold gS PrimitivePoint.sub; ring1
      rw [hE]
      exact (lipPS tStartIn tEndIn).trans
        (Arithmetic.mul_le_mul_of_nonneg_left_direct (boxS.normSq_sub_le_diagonalSq tEndIn tStartIn) mNonneg)
    have hDR : normSq ((gS (t (Fin.last (2 ^ d)))).right - (gS (t 0)).right) ≤ M * boxS.diagonalSq := by
      have hE : (gS (t (Fin.last (2 ^ d)))).right - (gS (t 0)).right = qS tEnd - qS tStart := by
        rw [hTL, hT0]; unfold gS PrimitivePoint.sub; ring1
      rw [hE]
      exact (lipQS tStartIn tEndIn).trans
        (Arithmetic.mul_le_mul_of_nonneg_left_direct (boxS.normSq_sub_le_diagonalSq tEndIn tStartIn) mNonneg)
    have hSub2 (x y : Canonical) : normSq (x - y) ≤ 2 * (normSq x + normSq y) := by
      have hE : x - y = x + (-y) := by ring1
      rw [hE]; exact (normSq_add_le_two x (-y)).trans_eq (by rw [normSq_neg])
    have hMNormNonneg : 0 ≤ M * normSq (tStart - u 0) := Arithmetic.mul_nonneg_direct mNonneg (normSq_nonneg _)
    have hProd1 : normSq (shift.left * ((gS (t (Fin.last (2 ^ d)))).right - (gS (t 0)).right)) ≤
        M ^ 2 * boxS.diagonalSq * normSq (tStart - u 0) := by
      rw [normSq_mul]
      exact (Arithmetic.mul_le_mul_direct hSL hDR (normSq_nonneg _) hMNormNonneg).trans_eq (by ring1)
    have hProd2 : normSq (shift.right * ((gS (t (Fin.last (2 ^ d)))).left - (gS (t 0)).left)) ≤
        M ^ 2 * boxS.diagonalSq * normSq (tStart - u 0) := by
      rw [normSq_mul]
      exact (Arithmetic.mul_le_mul_direct hSR hDL (normSq_nonneg _) hMNormNonneg).trans_eq (by ring1)
    rw [hSumEq]
    exact (hSub2 _ _).trans
      ((Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct hProd1 hProd2) (by decide)).trans_eq
        (by ring1))
  -- Unpack crossChartDepth selections
  let coeff := max 0 (max (denseEvalNormBound p0 boxS) (denseEvalNormBound q0 boxS))
  let rem := max 0 (max left0.remainderBound right0.remainderBound)
  let factor : Rational := 16 * (2 * coeff * rem + rem ^ 2)
  let stepBase : Rational := max uStepScale boxS.diagonalSq
  let cellScale : Rational := 8 * (stepBase + boxS.diagonalSq)
  let geomScale : Rational := 24 * factor * cellScale ^ 3
  let qScale : Rational := 16 * stepScale * quarticScale
  have hSpecs := crossChartDepth_specs boxS p0 q0 left0.remainderBound right0.remainderBound
    uStepScale stepScale quarticScale target stepScaleNonneg quarticNonneg targetPos hD
  -- Bound T2 via gridHomotopy_normSq_le
  let stepSq : Rational := stepBase * (1 / 4 : Rational) ^ d
  have hStepSqNonneg : 0 ≤ stepSq :=
    Arithmetic.mul_nonneg_direct (boxS.diagonalSq_nonneg.trans (Basic.le_max_right _ _))
      (Arithmetic.pow_nonneg_direct (by decide) d)
  have hCellDiamEq : 8 * (stepSq + quarterRadius boxS.diagonalSq d) = cellScale * (1 / 4 : Rational) ^ d := by
    rw [quarterRadius_eq_mul_pow]; dsimp only [stepSq, cellScale]; ring1
  have hCellUnit : 8 * (stepSq + quarterRadius boxS.diagonalSq d) ≤ 1 := hCellDiamEq ▸ hSpecs.1
  have hCoeffOk : ∀ z, boxS.Contains z → max (normSq (p0.eval z)) (normSq (q0.eval z)) ≤ coeff := fun z hz =>
    Basic.max_le
      ((normSq_eval_le_denseEvalNormBound p0 hz).trans ((Basic.le_max_left _ _).trans (Basic.le_max_right _ _)))
      ((normSq_eval_le_denseEvalNormBound q0 hz).trans ((Basic.le_max_right _ _).trans (Basic.le_max_right _ _)))
  have hRemOk : max left0.remainderBound right0.remainderBound ≤ rem := Basic.le_max_right _ _
  have hTIn : ∀ k, boxS.Contains (t k) := fun k => dyadicPoint_in_box tStartIn tEndIn d k
  have hUStep : ∀ r : Fin (2 ^ d), normSq (u r.succ - u r.castSucc) ≤ stepSq := fun r =>
    (uStep r).trans (Arithmetic.mul_le_mul_of_nonneg_right_direct (Basic.le_max_left _ _)
      (Arithmetic.pow_nonneg_direct (by decide) d))
  have hTStep : ∀ r : Fin (2 ^ d), normSq (t r.succ - t r.castSucc) ≤ stepSq := fun r => by
    dsimp only [t]; rw [dyadicPoint_step_normSq, quarterRadius_eq_mul_pow]
    exact Arithmetic.mul_le_mul_of_nonneg_right_direct
      ((boxS.normSq_sub_le_diagonalSq tEndIn tStartIn).trans (Basic.le_max_right _ _))
      (Arithmetic.pow_nonneg_direct (by decide) d)
  have hGridRaw := gridHomotopy_normSq_le left0 right0 pS qS hCoeffOk hRemOk mNonneg epsNonneg hStepSqNonneg
    lipPS lipQS lipP0 lipQ0 gapP gapQ u t uIn hTIn hUStep hTStep d hCellUnit
  dsimp only at hGridRaw
  have hT2Raw : normSq T2 ≤
      3 * ((((2 ^ d : Nat) : Rational) ^ 2 * (((2 ^ d : Nat) : Rational) ^ 2 *
          (4 * (2 * (factor * (cellScale * (1 / 4 : Rational) ^ d) ^ 3) +
            32 * M * eps * (cellScale * (1 / 4 : Rational) ^ d) ^ 2)))) +
        4 * M ^ 2 * boxS.diagonalSq * normSq (tEnd - u (Fin.last (2 ^ d))) +
        4 * M ^ 2 * boxS.diagonalSq * normSq (tStart - u 0)) := by
    have hNeg : T2 = -(sumFin (fun r : Fin (2 ^ d) => edgeArea (gS (u r.castSucc)) (gS (u r.succ))) -
        sumFin (fun r : Fin (2 ^ d) => edgeArea (gS (t r.castSucc)) (gS (t r.succ)))) := by
      dsimp only [T2]; ring1
    rw [hNeg, normSq_neg]
    have hT0 : t 0 = tStart := dyadicPoint_zero tStart tEnd d
    have hTL : t (Fin.last (2 ^ d)) = tEnd := dyadicPoint_last tStart tEnd d
    rw [hCellDiamEq, hT0, hTL] at hGridRaw
    exact hGridRaw
  have hGridSimp :
      3 * ((((2 ^ d : Nat) : Rational) ^ 2 * (((2 ^ d : Nat) : Rational) ^ 2 *
          (4 * (2 * (factor * (cellScale * (1 / 4 : Rational) ^ d) ^ 3) +
            32 * M * eps * (cellScale * (1 / 4 : Rational) ^ d) ^ 2))))) =
      geomScale * (1 / 4 : Rational) ^ d + 384 * M * eps * cellScale ^ 2 := by
    have hPow := cross_pow_two_sq_mul_quarter_pow d
    dsimp only [geomScale]
    calc
      3 * (((2 ^ d : Nat) : Rational) ^ 2 * (((2 ^ d : Nat) : Rational) ^ 2 *
          (4 * (2 * (factor * (cellScale * (1 / 4 : Rational) ^ d) ^ 3) +
            32 * M * eps * (cellScale * (1 / 4 : Rational) ^ d) ^ 2))))
        = (((2 ^ d : Nat) : Rational) ^ 2 * (1 / 4 : Rational) ^ d) ^ 2 *
            (24 * factor * cellScale ^ 3 * (1 / 4 : Rational) ^ d + 384 * M * eps * cellScale ^ 2) := by ring1
      _ = 1 ^ 2 * (24 * factor * cellScale ^ 3 * (1 / 4 : Rational) ^ d + 384 * M * eps * cellScale ^ 2) := by
            rw [hPow]
      _ = 24 * factor * cellScale ^ 3 * (1 / 4 : Rational) ^ d + 384 * M * eps * cellScale ^ 2 := by ring1
  have hGeomPaid : geomScale * (1 / 4 : Rational) ^ d ≤ target / 18 := hSpecs.2.1
  -- Bound T3 via polylineWedge_diff_normSq_le
  let stepB : Rational := stepScale * (1 / 4 : Rational) ^ d
  let diffB : Rational := linScale * (1 / 4 : Rational) ^ d +
    quarticScale * ((1 / 4 : Rational) ^ d) ^ 2 + residScale
  have hStepBNonneg : 0 ≤ stepB :=
    Arithmetic.mul_nonneg_direct stepScaleNonneg (Arithmetic.pow_nonneg_direct (by decide) d)
  have hDiffBNonneg : 0 ≤ diffB :=
    add_nonneg
      (add_nonneg
        (Arithmetic.mul_nonneg_direct linNonneg (Arithmetic.pow_nonneg_direct (by decide) d))
        (Arithmetic.mul_nonneg_direct quarticNonneg (Arithmetic.sq_nonneg_direct _)))
      residNonneg
  have hGSV0 : gS (u 0) = PrimitivePoint.zero := by
    unfold gS PrimitivePoint.sub PrimitivePoint.zero
    exact congrArg₂ PrimitivePoint.mk (by ring1) (by ring1)
  have hGOV0 : gO (oRev 0) = PrimitivePoint.zero := by
    dsimp only [oRev]; rw [dyadicPoint_zero]
    unfold gO PrimitivePoint.sub PrimitivePoint.zero
    exact congrArg₂ PrimitivePoint.mk (by ring1) (by ring1)
  have hVStep : ∀ r : Fin (2 ^ d),
      normSq ((gS (u r.succ)).left - (gS (u r.castSucc)).left) ≤ stepB ∧
      normSq ((gS (u r.succ)).right - (gS (u r.castSucc)).right) ≤ stepB := fun r => by
    have hL : (gS (u r.succ)).left - (gS (u r.castSucc)).left = pS (u r.succ) - pS (u r.castSucc) := by
      unfold gS PrimitivePoint.sub; ring1
    have hR : (gS (u r.succ)).right - (gS (u r.castSucc)).right = qS (u r.succ) - qS (u r.castSucc) := by
      unfold gS PrimitivePoint.sub; ring1
    rw [hL, hR]; exact uValStep r
  have hWStep : ∀ r : Fin (2 ^ d),
      normSq ((gO (oRev r.succ)).left - (gO (oRev r.castSucc)).left) ≤ stepB ∧
      normSq ((gO (oRev r.succ)).right - (gO (oRev r.castSucc)).right) ≤ stepB := fun r => by
    have hL : (gO (oRev r.succ)).left - (gO (oRev r.castSucc)).left =
        (pairO (oRev r.succ)).left - (pairO (oRev r.castSucc)).left := by
      unfold gO PrimitivePoint.sub; ring1
    have hR : (gO (oRev r.succ)).right - (gO (oRev r.castSucc)).right =
        (pairO (oRev r.succ)).right - (pairO (oRev r.castSucc)).right := by
      unfold gO PrimitivePoint.sub; ring1
    rw [hL, hR]; exact oValStep r
  have hIncDiff : ∀ r : Fin (2 ^ d),
      normSq (((gS (u r.succ)).left - (gS (u r.castSucc)).left) -
        ((gO (oRev r.succ)).left - (gO (oRev r.castSucc)).left)) ≤ diffB ∧
      normSq (((gS (u r.succ)).right - (gS (u r.castSucc)).right) -
        ((gO (oRev r.succ)).right - (gO (oRev r.castSucc)).right)) ≤ diffB := fun r => by
    have hL : ((gS (u r.succ)).left - (gS (u r.castSucc)).left) -
        ((gO (oRev r.succ)).left - (gO (oRev r.castSucc)).left) =
        (pS (u r.succ) - pS (u r.castSucc)) + ((pairO (oRev r.castSucc)).left - (pairO (oRev r.succ)).left) := by
      unfold gS gO PrimitivePoint.sub; ring1
    have hR : ((gS (u r.succ)).right - (gS (u r.castSucc)).right) -
        ((gO (oRev r.succ)).right - (gO (oRev r.castSucc)).right) =
        (qS (u r.succ) - qS (u r.castSucc)) + ((pairO (oRev r.castSucc)).right - (pairO (oRev r.succ)).right) := by
      unfold gS gO PrimitivePoint.sub; ring1
    rw [hL, hR]; exact incDiff r
  have hT3Raw := polylineWedge_diff_normSq_le (fun k => gS (u k)) (fun k => gO (oRev k))
    hGSV0 hGOV0 hStepBNonneg hDiffBNonneg hVStep hWStep hIncDiff
  have hT3Simp : 16 * ((2 ^ d : Nat) : Rational) ^ 4 * stepB * diffB =
      16 * stepScale * linScale + qScale * (1 / 4 : Rational) ^ d +
        16 * ((2 ^ d : Nat) : Rational) ^ 2 * stepScale * residScale := by
    have hPow := cross_pow_two_sq_mul_quarter_pow d
    dsimp only [stepB, diffB, qScale]
    calc
      16 * ((2 ^ d : Nat) : Rational) ^ 4 * (stepScale * (1 / 4 : Rational) ^ d) *
          (linScale * (1 / 4 : Rational) ^ d + quarticScale * ((1 / 4 : Rational) ^ d) ^ 2 + residScale)
        = (((2 ^ d : Nat) : Rational) ^ 2 * (1 / 4 : Rational) ^ d) ^ 2 *
            (16 * stepScale * linScale + 16 * stepScale * quarticScale * (1 / 4 : Rational) ^ d) +
          (((2 ^ d : Nat) : Rational) ^ 2 * (1 / 4 : Rational) ^ d) *
            (16 * ((2 ^ d : Nat) : Rational) ^ 2 * stepScale * residScale) := by ring1
      _ = 1 ^ 2 * (16 * stepScale * linScale + 16 * stepScale * quarticScale * (1 / 4 : Rational) ^ d) +
          1 * (16 * ((2 ^ d : Nat) : Rational) ^ 2 * stepScale * residScale) := by rw [hPow]
      _ = 16 * stepScale * linScale + 16 * stepScale * quarticScale * (1 / 4 : Rational) ^ d +
          16 * ((2 ^ d : Nat) : Rational) ^ 2 * stepScale * residScale := by ring1
  have hQuarticPaid : qScale * (1 / 4 : Rational) ^ d ≤ target / 27 := hSpecs.2.2
  have hT3 : normSq T3 ≤ target / 9 := by
    have hSum : target / 27 + target / 27 + target / 27 = target / 9 := by
      have h27 := Rat.Fraction.Field.div_mul_cancel_of_ne target 27 (by decide +kernel : (27 : Rational) ≠ 0)
      have h9 := Rat.Fraction.Field.div_mul_cancel_of_ne target 9 (by decide +kernel : (9 : Rational) ≠ 0)
      apply Rat.Fraction.Field.mul_right_cancel_of_ne (by decide +kernel : (27 : Rational) ≠ 0)
      calc
        (target / 27 + target / 27 + target / 27) * 27 =
            (target / 27) * 27 + (target / 27) * 27 + (target / 27) * 27 := by ring1
        _ = target + target + target := by rw [h27]
        _ = ((target / 9) * 9) * 3 := by rw [h9]; ring1
        _ = (target / 9) * 27 := by ring1
    exact (hT3Raw.trans_eq hT3Simp).trans
      ((Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct hLinPaid hQuarticPaid) hResidPaid).trans_eq hSum)
  have hT12 : normSq T1 + normSq T2 ≤ target / 18 + target / 18 + target / 18 + target / 18 := by
    have hT2Expanded : normSq T2 ≤
        (geomScale * (1 / 4 : Rational) ^ d + 384 * M * eps * cellScale ^ 2) +
          12 * M ^ 2 * boxS.diagonalSq * normSq (tEnd - u (Fin.last (2 ^ d))) +
          12 * M ^ 2 * boxS.diagonalSq * normSq (tStart - u 0) :=
      hT2Raw.trans_eq (by
        have hDist :
            3 * ((((2 ^ d : Nat) : Rational) ^ 2 * (((2 ^ d : Nat) : Rational) ^ 2 *
                (4 * (2 * (factor * (cellScale * (1 / 4 : Rational) ^ d) ^ 3) +
                  32 * M * eps * (cellScale * (1 / 4 : Rational) ^ d) ^ 2)))) +
              4 * M ^ 2 * boxS.diagonalSq * normSq (tEnd - u (Fin.last (2 ^ d))) +
              4 * M ^ 2 * boxS.diagonalSq * normSq (tStart - u 0)) =
            3 * ((((2 ^ d : Nat) : Rational) ^ 2 * (((2 ^ d : Nat) : Rational) ^ 2 *
                (4 * (2 * (factor * (cellScale * (1 / 4 : Rational) ^ d) ^ 3) +
                  32 * M * eps * (cellScale * (1 / 4 : Rational) ^ d) ^ 2))))) +
              12 * M ^ 2 * boxS.diagonalSq * normSq (tEnd - u (Fin.last (2 ^ d))) +
              12 * M ^ 2 * boxS.diagonalSq * normSq (tStart - u 0) := by ring1
        rw [hDist, hGridSimp])
    have hCombine :
        4 * M ^ 2 * boxS.diagonalSq * normSq (tStart - u 0) +
          ((geomScale * (1 / 4 : Rational) ^ d + 384 * M * eps * cellScale ^ 2) +
            12 * M ^ 2 * boxS.diagonalSq * normSq (tEnd - u (Fin.last (2 ^ d))) +
            12 * M ^ 2 * boxS.diagonalSq * normSq (tStart - u 0)) =
        geomScale * (1 / 4 : Rational) ^ d + 384 * M * eps * cellScale ^ 2 +
          12 * M ^ 2 * boxS.diagonalSq * normSq (tEnd - u (Fin.last (2 ^ d))) +
          16 * M ^ 2 * boxS.diagonalSq * normSq (tStart - u 0) := by ring1
    exact ((Arithmetic.add_le_add_direct hT1 hT2Expanded).trans_eq hCombine).trans
      (Arithmetic.add_le_add_direct
        (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct hGeomPaid hEpsPaid) hEndFinishPaid)
        hEndStartPaid)
  have hTotalEq : 3 * (target / 18 + target / 18 + target / 18 + target / 18 + target / 9) = target := by
    have h18 := Rat.Fraction.Field.div_mul_cancel_of_ne target 18 (by decide +kernel : (18 : Rational) ≠ 0)
    have h9 := Rat.Fraction.Field.div_mul_cancel_of_ne target 9 (by decide +kernel : (9 : Rational) ≠ 0)
    apply Rat.Fraction.Field.mul_right_cancel_of_ne (by decide +kernel : (6 : Rational) ≠ 0)
    calc
      3 * (target / 18 + target / 18 + target / 18 + target / 18 + target / 9) * 6 =
          (target / 18) * 18 * 4 + (target / 9) * 9 * 2 := by ring1
      _ = target * 4 + target * 2 := by rw [h18, h9]
      _ = target * 6 := by ring1
  exact (cross_normSq_three_sum_le T1 T2 T3).trans
    ((Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_direct hT12 hT3) (by decide : (0 : Rational) ≤ 3)).trans_eq hTotalEq)

open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision midpoint midpoint_inside)

/-- Exact length `2 ^ depth + 1` of any `EndpointWord`. -/
public theorem endpointWord_length_eq {depth : Nat} {left right : Subdivision.Endpoint}
    (word : Subdivision.EndpointWord depth left right) :
    word.val.length = 2 ^ depth + 1 :=
  word.length_eq.trans (congrArg (· + 1) (Subdivision.dyadicEdges_length depth left right))

/-- Identity `((2^d : Nat) : Rational) * (1/2)^d = 1`. -/
private theorem cross_pow_two_mul_half_pow (d : Nat) :
    ((2 ^ d : Nat) : Rational) * (1 / 2 : Rational) ^ d = 1 := by
  induction d with
  | zero => decide +kernel
  | succ m ih =>
    have h2 : ((2 ^ (m + 1) : Nat) : Rational) = ((2 ^ m : Nat) : Rational) * 2 := by
      have hN : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := (Nat.pow_succ 2 m).trans (Nat.mul_two (2 ^ m))
      rw [hN, cross_natCast_add_rat]; ring1
    rw [h2, pow_succ]
    have hTwoHalf : (2 : Rational) * (1 / 2 : Rational) = 1 := by decide +kernel
    calc
      ((2 ^ m : Nat) : Rational) * 2 * ((1 / 2 : Rational) ^ m * (1 / 2 : Rational))
        = (((2 ^ m : Nat) : Rational) * (1 / 2 : Rational) ^ m) * (2 * (1 / 2 : Rational)) := by ring1
      _ = 1 * 1 := by rw [ih, hTwoHalf]
      _ = 1 := by ring1

/-- Constructive index congruence for `List.getElem` without `propext`. -/
private theorem list_getElem_congr {α : Type _} (xs : List α) {i j : Nat}
    (hij : i = j) (hi : i < xs.length) (hj : j < xs.length) :
    xs[i]'hi = xs[j]'hj := by
  cases hij; rfl

/-- Constructive left-append indexing without `propext`. -/
private theorem list_getElem_append_left {α : Type _} :
    ∀ (xs ys : List α) {i : Nat} (hi : i < xs.length) (hxy : i < (xs ++ ys).length),
      (xs ++ ys)[i]'hxy = xs[i]'hi
  | [], _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | _ :: _, _, 0, _, _ => rfl
  | _ :: xs, ys, _ + 1, hi, hxy =>
      list_getElem_append_left xs ys (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hxy)

/-- Constructive right-append indexing without `propext`. -/
private theorem list_getElem_append_right {α : Type _} :
    ∀ (xs ys : List α) {i : Nat}, xs.length ≤ i →
      ∀ (hxy : i < (xs ++ ys).length) (hy : i - xs.length < ys.length),
      (xs ++ ys)[i]'hxy = ys[i - xs.length]'hy
  | [], ys, i, _, hxy, hy => list_getElem_congr ys (Nat.sub_zero i).symm hxy hy
  | _ :: _, _, 0, hge, _, _ => absurd hge (Nat.not_le_of_lt (Nat.succ_pos _))
  | _ :: xs, ys, i + 1, hge, hxy, hy =>
      (list_getElem_append_right xs ys (Nat.le_of_succ_le_succ hge) (Nat.lt_of_succ_lt_succ hxy)
        ((Nat.succ_sub_succ i xs.length) ▸ hy)).trans
        (list_getElem_congr ys (Nat.succ_sub_succ i xs.length).symm _ hy)

/-- Exact parameter formula for `dyadicTargets` at position `k : Fin (2 ^ depth)`. -/
private theorem dyadicTargets_get_parameter :
    ∀ (depth : Nat) (left right : Subdivision.Endpoint) (k : Fin (2 ^ depth)),
      ((Subdivision.dyadicTargets depth left right)[k.val]'(k.isLt.trans_eq
        (Subdivision.dyadicTargets_length depth left right).symm)).parameter =
        left.parameter + ((k.val + 1 : Nat) : Rational) * (1 / 2 : Rational) ^ depth *
          (right.parameter - left.parameter)
  | 0, left, right, k => by
    have hk0 : k.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ k.isLt)
    have hGet : (Subdivision.dyadicTargets 0 left right)[k.val]'(k.isLt.trans_eq
          (Subdivision.dyadicTargets_length 0 left right).symm) = right :=
      list_getElem_congr [right] hk0 _ (Nat.succ_pos 0)
    rw [hGet, hk0]
    change right.parameter = left.parameter + (1 : Rational) * 1 * (right.parameter - left.parameter)
    ring1
  | d + 1, left, right, k => by
    let middle : Subdivision.Endpoint :=
      ⟨midpoint left.parameter right.parameter,
        midpoint_inside left.inside right.inside⟩
    have hMid : middle.parameter = left.parameter + (1 / 2 : Rational) * (right.parameter - left.parameter) := by
      change (left.parameter + right.parameter) / 2 = _
      have h2 := Rat.Fraction.Field.div_mul_cancel_of_ne (left.parameter + right.parameter) 2 (by decide)
      apply Rat.Fraction.Field.mul_right_cancel_of_ne (by decide : (2 : Rational) ≠ 0)
      have hHalf : (1 / 2 : Rational) * 2 = 1 := by decide +kernel
      calc
        ((left.parameter + right.parameter) / 2) * 2 = left.parameter + right.parameter := h2
        _ = left.parameter * 2 + 1 * (right.parameter - left.parameter) := by ring1
        _ = left.parameter * 2 + ((1 / 2 : Rational) * 2) * (right.parameter - left.parameter) := by rw [hHalf]
        _ = (left.parameter + (1 / 2 : Rational) * (right.parameter - left.parameter)) * 2 := by ring1
    have hLenL : (Subdivision.dyadicTargets d left middle).length = 2 ^ d :=
      Subdivision.dyadicTargets_length d left middle
    have hHalfEq : (1 / 2 : Rational) ^ (d + 1) = (1 / 2 : Rational) ^ d * (1 / 2 : Rational) := pow_succ _ d
    by_cases hLt : k.val < 2 ^ d
    · have hLtL : k.val < (Subdivision.dyadicTargets d left middle).length := hLt.trans_eq hLenL.symm
      have hGet : (Subdivision.dyadicTargets (d + 1) left right)[k.val]'(k.isLt.trans_eq
            (Subdivision.dyadicTargets_length (d + 1) left right).symm) =
          (Subdivision.dyadicTargets d left middle)[k.val]'hLtL :=
        list_getElem_append_left (Subdivision.dyadicTargets d left middle)
          (Subdivision.dyadicTargets d middle right) hLtL _
      rw [hGet, dyadicTargets_get_parameter d left middle ⟨k.val, hLt⟩, hMid, hHalfEq]
      ring1
    · have hGeL : (Subdivision.dyadicTargets d left middle).length ≤ k.val :=
        hLenL.symm ▸ Nat.le_of_not_lt hLt
      have hSubLt : k.val - 2 ^ d < 2 ^ d :=
        Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hLt)
          (k.isLt.trans_eq ((Nat.pow_succ 2 d).trans (Nat.mul_two (2 ^ d))))
      have hSubLtLen : k.val - (Subdivision.dyadicTargets d left middle).length <
          (Subdivision.dyadicTargets d middle right).length := by
        rw [hLenL, Subdivision.dyadicTargets_length]; exact hSubLt
      have hGet : (Subdivision.dyadicTargets (d + 1) left right)[k.val]'(k.isLt.trans_eq
            (Subdivision.dyadicTargets_length (d + 1) left right).symm) =
          (Subdivision.dyadicTargets d middle right)[
            k.val - (Subdivision.dyadicTargets d left middle).length]'hSubLtLen :=
        list_getElem_append_right (Subdivision.dyadicTargets d left middle)
          (Subdivision.dyadicTargets d middle right) hGeL _ hSubLtLen
      have hIdxEq : k.val - (Subdivision.dyadicTargets d left middle).length = k.val - 2 ^ d := by rw [hLenL]
      have hGet2 : (Subdivision.dyadicTargets (d + 1) left right)[k.val]'(k.isLt.trans_eq
            (Subdivision.dyadicTargets_length (d + 1) left right).symm) =
          (Subdivision.dyadicTargets d middle right)[k.val - 2 ^ d]'(hSubLt.trans_eq
            (Subdivision.dyadicTargets_length d middle right).symm) :=
        hGet.trans (list_getElem_congr (Subdivision.dyadicTargets d middle right) hIdxEq hSubLtLen _)
      rw [hGet2, dyadicTargets_get_parameter d middle right ⟨k.val - 2 ^ d, hSubLt⟩, hMid, hHalfEq]
      have hNatSplit : k.val + 1 = 2 ^ d + (k.val - 2 ^ d + 1) := by
        rw [← Nat.add_assoc, Nat.add_sub_of_le (Nat.le_of_not_lt hLt)]
      have hCast : ((k.val + 1 : Nat) : Rational) =
          ((2 ^ d : Nat) : Rational) + ((k.val - 2 ^ d + 1 : Nat) : Rational) := by
        rw [hNatSplit, cross_natCast_add_rat]
      have hPowHalf := cross_pow_two_mul_half_pow d
      have hOneSubHalf : (1 : Rational) - (1 / 2 : Rational) = 1 / 2 := by decide +kernel
      rw [hCast]
      calc
        left.parameter + (1 / 2 : Rational) * (right.parameter - left.parameter) +
            ((k.val - 2 ^ d + 1 : Nat) : Rational) * (1 / 2 : Rational) ^ d *
              (right.parameter - (left.parameter + (1 / 2 : Rational) * (right.parameter - left.parameter)))
          = left.parameter + 1 * (1 / 2 : Rational) * (right.parameter - left.parameter) +
              ((k.val - 2 ^ d + 1 : Nat) : Rational) * (1 / 2 : Rational) ^ d *
                ((1 - (1 / 2 : Rational)) * (right.parameter - left.parameter)) := by ring1
        _ = left.parameter + (((2 ^ d : Nat) : Rational) * (1 / 2 : Rational) ^ d) * (1 / 2 : Rational) *
              (right.parameter - left.parameter) +
              ((k.val - 2 ^ d + 1 : Nat) : Rational) * (1 / 2 : Rational) ^ d *
                ((1 / 2 : Rational) * (right.parameter - left.parameter)) := by rw [hPowHalf, hOneSubHalf]
        _ = left.parameter +
              (((2 ^ d : Nat) : Rational) + ((k.val - 2 ^ d + 1 : Nat) : Rational)) *
                ((1 / 2 : Rational) ^ d * (1 / 2 : Rational)) * (right.parameter - left.parameter) := by ring1

/-- Exact parameter formula for any `EndpointWord` at position `k : Fin (2 ^ depth + 1)`. -/
public theorem endpointWord_get_parameter {depth : Nat} {left right : Subdivision.Endpoint}
    (word : Subdivision.EndpointWord depth left right) (k : Fin (2 ^ depth + 1)) :
    (word.get (Fin.cast (endpointWord_length_eq word).symm k)).parameter =
      left.parameter + (k.val : Rational) * (1 / 2 : Rational) ^ depth * (right.parameter - left.parameter) := by
  cases word with
  | mk points hPts =>
    cases hPts
    cases k with
    | mk kv hk =>
      cases kv with
      | zero =>
        change left.parameter = left.parameter + (0 : Rational) * _ * _
        ring1
      | succ j =>
        have hjLt : j < 2 ^ depth := Nat.lt_of_succ_lt_succ hk
        exact dyadicTargets_get_parameter depth left right ⟨j, hjLt⟩

private theorem ofCoord_sub (x y : Rational) :
    Gaussian.Cast.Path.ofCoordinate (x - y) = Gaussian.Cast.Path.ofCoordinate x - Gaussian.Cast.Path.ofCoordinate y :=
  Gaussian.Basic.Canonical.ext rfl (by change (0 : Rational) = 0 - 0; ring1)

/-- Affine line evaluated at reversed unit `EndpointWord` (`1 - param`) equals `dyadicPoint b a`. -/
public theorem affineLine_rev_unit_endpointWord_eq_dyadicPoint (a b : Canonical)
    {depth : Nat} (word : Subdivision.EndpointWord depth Subdivision.Endpoint.first Subdivision.Endpoint.last)
    (k : Fin (2 ^ depth + 1)) :
    line a (b - a)
      (1 - (word.get (Fin.cast (endpointWord_length_eq word).symm k)).parameter) =
      dyadicPoint b a depth k := by
  rw [endpointWord_get_parameter word k]
  have hParam : (1 : Rational) - (Subdivision.Endpoint.first.parameter +
      (k.val : Rational) * (1 / 2 : Rational) ^ depth *
        (Subdivision.Endpoint.last.parameter - Subdivision.Endpoint.first.parameter)) =
      1 - (k.val : Rational) * (1 / 2 : Rational) ^ depth := by
    change 1 - (0 + (k.val : Rational) * (1 / 2 : Rational) ^ depth * (1 - 0)) = _; ring1
  rw [hParam]
  unfold dyadicPoint line
  rw [ofCoord_sub]
  have hOne : Gaussian.Cast.Path.ofCoordinate 1 = (1 : Canonical) := rfl
  rw [hOne]
  ring1

end Purelib.Curves.Superelliptic.Periods.HigherDegree
