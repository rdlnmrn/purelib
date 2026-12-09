module

import Purelib.Curves.Superelliptic.Infinity.Reciprocal.Primitive
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Radial.Parameter
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Polynomial.Dense.Gaussian.Primitive.Segment.Bounds
import Purelib.Geometry.Rational.Box.Segment
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Rat.Fraction.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Tactic.Ring

/-! # Uniform primitive rates on the original moving reciprocal endpoint programs -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

open Purelib
open Purelib.Data.Rat.Geometric.QuarterRadius
  (quarterRadius quarterRadius_antitone quarterRadius_eq_mul_pow quarterRadius_nonneg)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_nonneg)
open Purelib.Data.Gaussian.Norm.Bounds (normSq_sub_le_two normSq_sub_le_via)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order (add_nonnegative)
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Geometry.Rational
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box
  (denseEvalNormBound normSq_eval_le_denseEvalNormBound)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Segment.Bounds.DensePrimitive (segment_increment_le)
open BoundaryGrid.ComponentPoint (ChartParameter)

variable {sheets : Nat} {curve : Curve sheets} {products : RootProducts curve}
  {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}
  {start : Nat} {charts : ComponentCoordinates products}

/-- A uniform quadrance ceiling for the complete mixed coefficient on its original chart domain.

The stage-zero model supplies the reference polynomial. The original
same-component coefficient comparison pays every later model against it.
-/
public def movingCoefficientBound (retained : ReciprocalPreparation charts rows start)
    (chart : Fin products.components.components.length) (zero : retained.Mixed chart 0) : Rational :=
  2 * (4 * retained.modelScale chart + denseEvalNormBound zero.polynomial (retained.seed chart).domain)

/-- All finite models obey the same retained stage-zero coefficient ceiling. -/
public theorem mixed_coefficient_le_movingBound (retained : ReciprocalPreparation charts rows start)
    (chart : Fin products.components.components.length) (zero : retained.Mixed chart 0)
    {index : Nat} (mixed : retained.Mixed chart index) {point : Canonical}
    (inside : (retained.seed chart).domain.Contains point) :
    normSq (mixed.polynomial.eval point) ≤ retained.movingCoefficientBound chart zero := by
  let scale := retained.modelScale chart
  have atZero : quarterRadius scale 0 = scale := by
    rw [quarterRadius_eq_mul_pow, pow_zero, Data.Rat.Fraction.Field.mul_one_direct]
  have later : quarterRadius scale index ≤ scale :=
    (quarterRadius_antitone (retained.modelScale_nonnegative chart) (Nat.zero_le index)).trans_eq atZero
  have gap := retained.mixed_coefficient_gap retained chart index 0 mixed zero point inside inside
  have close : normSq (mixed.polynomial.eval point - zero.polynomial.eval point) ≤ 4 * scale := by
    refine gap.trans ((mul_le_mul_of_nonneg_left_direct (add_le_add_direct later atZero.le) (by decide)).trans_eq ?_)
    ring1
  have reference := normSq_eval_le_denseEvalNormBound zero.polynomial inside
  have via := normSq_sub_le_via (mixed.polynomial.eval point) (zero.polynomial.eval point) 0
  rw [Data.Gaussian.Basic.sub_zero, Data.Gaussian.Basic.sub_zero] at via
  exact via.trans (mul_le_mul_of_nonneg_left_direct (add_le_add_direct close reference) (by decide))

/-- Move one endpoint of any actual mixed primitive at the same stage-independent price.

Both coordinates remain in the original convex Model domain. The finite
segment estimate uses the same full mixed coefficient bound for every
model.
-/
public theorem mixed_endpointMove_le (retained : ReciprocalPreparation charts rows start)
    (chart : Fin products.components.components.length) (zero : retained.Mixed chart 0)
    {index : Nat} (mixed : retained.Mixed chart index) {first last : Canonical}
    (firstInside : (retained.seed chart).domain.Contains first)
    (lastInside : (retained.seed chart).domain.Contains last) :
    normSq (mixed.primitive.value.eval last - mixed.primitive.value.eval first) ≤
      2 * retained.movingCoefficientBound chart zero * normSq (last - first) := by
  let interval : Data.Rat.Interval.Bounds := ⟨0, 1, by decide⟩
  have lineInside (point : Rational) (unit : interval.Contains point) := Box.contains_line firstInside lastInside unit
  have estimate := segment_increment_le mixed.primitive first (last - first) interval lineInside
    (retained.movingCoefficientBound chart zero) (fun point unit =>
      retained.mixed_coefficient_le_movingBound chart zero mixed (lineInside point unit))
    (first := 1) (last := 0) (by decide) (by decide)
  rw [Affine.line_one, Affine.line_zero, show (1 - 0 : Rational) ^ 2 = 1 by decide,
    Data.Rat.Fraction.Field.mul_one_direct] at estimate
  exact estimate

/-- The common rate for the same two directed original endpoint programs and chart refinements.

The original squared magnitude bounds pay the segment width. The two
independent endpoint scales pay the original clocks, and the reference
model supplies one bound for all endpoint movements.
-/
public def movingIncrementScale (retained : ReciprocalPreparation charts rows start)
    (chart : Fin products.components.components.length) (zero : retained.Mixed chart 0)
    (first last : ChartParameter retained chart) : Rational :=
  let width := 2 * (first.val.centerBound + last.val.centerBound)
  16 * retained.modelScale chart * width +
    8 * retained.movingCoefficientBound chart zero * (first.val.errorScale + last.val.errorScale)

/-- Compare the signed primitive increments on the same moving endpoint programs.

The original observation clocks can differ from the two model indices.
Each of those indices and both observations are at or above the rate's
requested stage. Only the two ordered observation clocks need be compared.
-/
public theorem movingIncrement_close (retained : ReciprocalPreparation charts rows start)
    (chart : Fin products.components.components.length) (zero : retained.Mixed chart 0)
    (first last : ChartParameter retained chart)
    {earlierModel laterModel earlierObservation laterObservation stage : Nat}
    (earlier : retained.Mixed chart earlierModel) (later : retained.Mixed chart laterModel)
    (earlierModelFloor : stage ≤ earlierModel) (laterModelFloor : stage ≤ laterModel)
    (observationFloor : stage ≤ earlierObservation) (observationOrder : earlierObservation ≤ laterObservation) :
    let startEarly := first.val.sample earlierObservation
    let finishEarly := last.val.sample earlierObservation
    let startLater := first.val.sample laterObservation
    let finishLater := last.val.sample laterObservation
    let earlyValue := earlier.primitive.value
    let lateValue := later.primitive.value
    normSq ((lateValue.eval finishLater - lateValue.eval startLater) -
      (earlyValue.eval finishEarly - earlyValue.eval startEarly)) ≤
      quarterRadius (retained.movingIncrementScale chart zero first last) stage := by
  intro startEarly finishEarly startLater finishLater earlyValue lateValue
  let scale := retained.modelScale chart
  let width := 2 * (first.val.centerBound + last.val.centerBound)
  let ceiling := retained.movingCoefficientBound chart zero
  have ceilingNonnegative : 0 ≤ ceiling :=
    (normSq_nonneg _).trans
      (retained.mixed_coefficient_le_movingBound chart zero later (first.property laterObservation))
  have widthBound : normSq (finishEarly - startEarly) ≤ width :=
    (normSq_sub_le_two finishEarly startEarly).trans (by
      have read := add_le_add_direct (last.val.sample_bounded earlierObservation)
        (first.val.sample_bounded earlierObservation)
      exact (mul_le_mul_of_nonneg_left_direct read (by decide : (0 : Rational) ≤ 2)).trans_eq (by
        unfold width
        ring1))
  have firstTail := first.val.later_close observationOrder
  have lastTail := last.val.later_close observationOrder
  have firstGap : normSq (startLater - startEarly) ≤ quarterRadius first.val.errorScale stage :=
    firstTail.trans (quarterRadius_antitone first.val.errorScale_nonneg observationFloor)
  have lastGap : normSq (finishLater - finishEarly) ≤ quarterRadius last.val.errorScale stage :=
    lastTail.trans (quarterRadius_antitone last.val.errorScale_nonneg observationFloor)
  have nonnegative : 0 ≤ 2 * ceiling := mul_nonneg_direct (by decide) ceilingNonnegative
  have startMove := (retained.mixed_endpointMove_le chart zero later (first.property earlierObservation)
    (first.property laterObservation)).trans (mul_le_mul_of_nonneg_left_direct firstGap nonnegative)
  have finishMove := (retained.mixed_endpointMove_le chart zero later (last.property earlierObservation)
    (last.property laterObservation)).trans (mul_le_mul_of_nonneg_left_direct lastGap nonnegative)
  let laterSample := lateValue.eval finishLater - lateValue.eval startLater
  let middle := lateValue.eval finishEarly - lateValue.eval startEarly
  let earlierSample := earlyValue.eval finishEarly - earlyValue.eval startEarly
  have regroup : laterSample - middle = (lateValue.eval finishLater - lateValue.eval finishEarly) -
      (lateValue.eval startLater - lateValue.eval startEarly) := by
    dsimp only [laterSample, middle]
    ring1
  have moved : normSq (laterSample - middle) ≤ 4 * ceiling *
      (quarterRadius first.val.errorScale stage + quarterRadius last.val.errorScale stage) := by
    rw [regroup]
    refine (normSq_sub_le_two _ _).trans
      ((mul_le_mul_of_nonneg_left_direct (add_le_add_direct finishMove startMove) (by decide)).trans_eq ?_)
    ring1
  have models := retained.mixed_increment_gap retained chart laterModel earlierModel later earlier
    startEarly finishEarly (first.property earlierObservation) (last.property earlierObservation)
    (first.property earlierObservation) (last.property earlierObservation)
  have modelNonnegative := retained.modelScale_nonnegative chart
  have modelTails := add_le_add_direct (quarterRadius_antitone modelNonnegative laterModelFloor)
    (quarterRadius_antitone modelNonnegative earlierModelFloor)
  have modelGap : normSq (middle - earlierSample) ≤ 8 * quarterRadius scale stage * width := by
    refine models.trans ?_
    calc
      _ ≤ 4 * (quarterRadius scale stage + quarterRadius scale stage) * normSq (finishEarly - startEarly) :=
        mul_le_mul_of_nonneg_right_direct (mul_le_mul_of_nonneg_left_direct modelTails (by decide)) (normSq_nonneg _)
      _ ≤ 4 * (quarterRadius scale stage + quarterRadius scale stage) * width :=
        mul_le_mul_of_nonneg_left_direct widthBound (mul_nonneg_direct (by decide)
          (add_nonnegative (quarterRadius_nonneg modelNonnegative _) (quarterRadius_nonneg modelNonnegative _)))
      _ = _ := by ring1
  exact (normSq_sub_le_via laterSample middle earlierSample).trans
    ((mul_le_mul_of_nonneg_left_direct (add_le_add_direct moved modelGap) (by decide)).trans_eq (by
      unfold movingIncrementScale
      simp only [quarterRadius_eq_mul_pow]
      dsimp only [scale, width, ceiling]
      ring1))

end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
