module

public import Purelib.Curves.Superelliptic.Infinity.Reciprocal
public import Purelib.Integration.CertifiedProgram
public import Purelib.Integration.CCL.Program
import Purelib.Polynomial.Dense.Gaussian.Primitive.Segment.Comparison
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Geometry.Rational.Box.Segment
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Nat.Order
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive.InverseModel
import Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive.Value
import Purelib.Tactic.Ring

/-!
# Productive centered primitives of the retained infinity unit Models

Two actual Model refinements are compared to one original unit stream.
One finite quarter-radius request removes its common observation tail.
The original whole-segment primitive comparison then supplies productive
cached increments, normalized at the same retained parameter origin.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

open Purelib
open Purelib.Data
open Purelib.Curves.Superelliptic.Curve.RowPolynomials
open Purelib.Curves.Superelliptic.Curve.RowPolynomials.InfinityRows.Value (ReciprocalProgram)
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Polynomial
open Dense.Gaussian
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Geometry.Rational
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent Equivalent)
open Purelib.Approximation.Rational.Geometric
open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Algebra.FiniteSum.Fin
open Purelib.Integration
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive (ValuePreparation)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {coefficients : GaussianVector curve.differentialDimension}
  {charts : ComponentCoordinates prepared} {rows : curve.RowPolynomials coefficients} {start : Nat}

/-- The actual saved full-row Model-error scale after its same positive unit-reading floor. -/
@[expose] def modelScale (retained : ReciprocalPreparation charts rows start)
    (component : Fin prepared.components.components.length) : Fraction.Rational :=
  ((retained.payment component).2.2.val / (retained.payment component).1.val) *
    (retained.constants.allowance / 4)

/-- The actual saved full-row observation-error scale at the same original radicand floor. -/
@[expose] def readingScale (retained : ReciprocalPreparation charts rows start)
    (component : Fin prepared.components.components.length) : Fraction.Rational :=
  ((retained.payment component).2.2.val / (retained.payment component).1.val) *
    (64 * normSq retained.constants.inverse / retained.bound.val)

/-- The Model-error scale is nonnegative, including an identically zero weighted row family. -/
theorem modelScale_nonnegative (retained : ReciprocalPreparation charts rows start)
    (component : Fin prepared.components.components.length) : 0 ≤ retained.modelScale component :=
  Arithmetic.mul_nonneg_direct
    (Field.div_nonneg_direct (retained.payment component).2.2.property.2
      (retained.payment component).1.property.2.le)
    (Field.div_nonneg_direct retained.constants.allowance_positive.le (by decide))

/-- The independent unit-observation scale is nonnegative. -/
theorem readingScale_nonnegative (retained : ReciprocalPreparation charts rows start)
    (component : Fin prepared.components.components.length) : 0 ≤ retained.readingScale component :=
  Arithmetic.mul_nonneg_direct
    (Field.div_nonneg_direct (retained.payment component).2.2.property.2
      (retained.payment component).1.property.2.le)
    (Field.div_nonneg_direct (Arithmetic.mul_nonneg_direct
      (Fraction.Cast.Order.natCast_pos_direct (n := 64) (by decide)).le
      (Gaussian.Norm.Basic.normSq_nonneg _)) retained.bound.property.2.le)

/-- Scaling the sum of two quarter tails gives the sum of their individually scaled tails. -/
private theorem scale_quarter_tails (weight floor allowance inverseNorm bound : Fraction.Rational)
    (index stage : Nat) :
    weight * ((quarterRadius (allowance / 4) index +
      64 * inverseNorm * (quarterRadius 1 stage / bound)) / floor) =
      quarterRadius ((weight / floor) * (allowance / 4)) index +
        quarterRadius ((weight / floor) * (64 * inverseNorm / bound)) stage := by
  simp only [quarterRadius_eq_mul_pow, Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- The SAME saved unit observation bounds one complete weighted coefficient by two independent quarter tails. -/
theorem mixed_uniform_error (retained : ReciprocalPreparation charts rows start)
    (component : Fin prepared.components.components.length) (index : Nat)
    (mixed : retained.Mixed component index) {input : GeometricApproximation}
    {inside : ∀ stage, (charts.coordinates component).box.Contains (input.sample stage)}
    (output : (charts.coordinates component).Progressive input inside)
    (stage : Nat) (later : (retained.request component).stage ≤ stage)
    (pointInside : (retained.seed component).domain.Contains (input.sample stage)) :
    normSq (mixed.polynomial.eval (input.sample stage) -
      sumFin (fun row => (retained.weighted.val row).eval (input.sample stage) *
        ((output.geometric.sample stage)⁻¹) ^ (row.val + 1))) ≤
      quarterRadius (retained.modelScale component) index +
        quarterRadius (retained.readingScale component) stage := by
  let bounds := retained.payment component
  have stagePaid : (retained.seed component).request.stage ≤ stage :=
    (retained.request component).lower.trans later
  have floorPaid : retained.floor.val ≤ stage :=
    ((Data.Nat.Order.le_max_left retained.floor.val start).trans
      (retained.seed component).request.lower).trans stagePaid
  have lower : bounds.1.val ≤ normSq (output.geometric.sample stage) :=
    (retained.payment_lower_eq component).trans_le
      (retained.lower.property.1.trans_le
        (RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive.ValuePreparation.sample_lower
          (coordinates := charts.coordinates component) retained.floor output stage floorPaid))
  have numeratorNonnegative : 0 ≤ quarterRadius (retained.constants.allowance / 4) index +
      64 * normSq retained.constants.inverse * (quarterRadius 1 stage / retained.bound.val) :=
    Fraction.Order.add_nonnegative
      (quarterRadius_nonneg (Field.div_nonneg_direct retained.constants.allowance_positive.le (by decide)) _)
      (Arithmetic.mul_nonneg_direct
        (Arithmetic.mul_nonneg_direct
          (Fraction.Cast.Order.natCast_pos_direct (n := 64) (by decide)).le
          (Gaussian.Norm.Basic.normSq_nonneg _))
        (Field.div_nonneg_direct (quarterRadius_nonneg (by decide) _) retained.bound.property.2.le))
  have divided := Field.div_le_div_of_nonneg_left_direct numeratorNonnegative bounds.1.property.2 lower
  have multiplied := Arithmetic.mul_le_mul_of_nonneg_left_direct divided bounds.2.2.property.2
  have scalar := scale_quarter_tails bounds.2.2.val bounds.1.val retained.constants.allowance
    (normSq retained.constants.inverse) retained.bound.val index stage
  exact (retained.mixed_reading_error component index mixed output stage later pointInside).trans
    (multiplied.trans_eq scalar)

/-- Two retained weighted row vectors have the same original ordered scalar target at one actual unit reading. -/
private theorem weighted_target_eq {otherStart : Nat}
    (left : ReciprocalPreparation charts rows start) (right : ReciprocalPreparation charts rows otherStart)
    (point root : Canonical) :
    sumFin (fun row => (left.weighted.val row).eval point * root ^ (row.val + 1)) =
      sumFin (fun row => (right.weighted.val row).eval point * root ^ (row.val + 1)) :=
  sumFin_congr fun row => congrArg (fun polynomial : CoefficientPolynomial =>
    polynomial.eval point * root ^ (row.val + 1))
      ((left.weighted.property row).trans (right.weighted.property row).symm)

/-- Two actual refinements on the SAME saved component have a uniform full-coefficient Cauchy bound.

Their Model indices remain independent. Both compare with the same exact-input
unit bank; a finite quarter request removes only that bank's common observation
error. Weighted row identities preserve every original coefficient occurrence.
-/
theorem mixed_coefficient_gap {otherStart : Nat}
    (left : ReciprocalPreparation charts rows start) (right : ReciprocalPreparation charts rows otherStart)
    (component : Fin prepared.components.components.length) (leftIndex rightIndex : Nat)
    (leftMixed : left.Mixed component leftIndex) (rightMixed : right.Mixed component rightIndex)
    (point : Canonical) (leftInside : (left.seed component).domain.Contains point)
    (rightInside : (right.seed component).domain.Contains point) :
    normSq (leftMixed.polynomial.eval point - rightMixed.polynomial.eval point) ≤
      2 * (quarterRadius (left.modelScale component) leftIndex +
        quarterRadius (right.modelScale component) rightIndex) := by
  let output := charts.prepareInput component (GeometricApproximation.exact point)
    (fun _ => (left.seed component).domain_refines.contains leftInside)
  let first := (left.request component).stage
  let last := (right.request component).stage
  let floor := max first last
  let scale := 2 * (left.readingScale component + right.readingScale component)
  have scaleNonnegative : 0 ≤ scale := Arithmetic.mul_nonneg_direct (by decide)
    (Fraction.Order.add_nonnegative (left.readingScale_nonnegative component)
      (right.readingScale_nonnegative component))
  apply Search.le_of_later_add_quarterRadius scaleNonnegative floor
  intro stage stageLater
  have firstLater : first ≤ stage := (Data.Nat.Order.le_max_left first last).trans stageLater
  have lastLater : last ≤ stage := (Data.Nat.Order.le_max_right first last).trans stageLater
  have firstBound := left.mixed_uniform_error component leftIndex leftMixed output stage firstLater leftInside
  have lastBound := right.mixed_uniform_error component rightIndex rightMixed output stage lastLater rightInside
  have same := weighted_target_eq left right point ((output.geometric.sample stage)⁻¹)
  have reversed : normSq
      (sumFin (fun row => (left.weighted.val row).eval point *
        ((output.geometric.sample stage)⁻¹) ^ (row.val + 1)) - rightMixed.polynomial.eval point) ≤
      quarterRadius (right.modelScale component) rightIndex +
        quarterRadius (right.readingScale component) stage := by
    have targetSame := congrArg (fun target : Canonical =>
      normSq (target - rightMixed.polynomial.eval point)) same
    exact (targetSame.trans (Gaussian.Norm.Bounds.normSq_sub_symm _ _)).trans_le lastBound
  have total := (Gaussian.Norm.Bounds.normSq_sub_le_via (leftMixed.polynomial.eval point)
    (sumFin (fun row => (left.weighted.val row).eval point *
      ((output.geometric.sample stage)⁻¹) ^ (row.val + 1))) (rightMixed.polynomial.eval point)).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_direct firstBound reversed) (by decide))
  exact total.trans_eq (by
    simp only [quarterRadius_eq_mul_pow]
    dsimp only [scale]
    ring1)

/-- The original whole-segment comparison bounds the two centered primitive increments.

Each endpoint lies in both actual retained Model domains. Their common
component supplies the internal coefficient comparison throughout the segment;
no equality of separately prepared primitive constants is assumed.
-/
theorem mixed_increment_gap {otherStart : Nat}
    (left : ReciprocalPreparation charts rows start) (right : ReciprocalPreparation charts rows otherStart)
    (component : Fin prepared.components.components.length) (leftIndex rightIndex : Nat)
    (leftMixed : left.Mixed component leftIndex) (rightMixed : right.Mixed component rightIndex)
    (origin finish : Canonical)
    (leftOrigin : (left.seed component).domain.Contains origin)
    (leftFinish : (left.seed component).domain.Contains finish)
    (rightOrigin : (right.seed component).domain.Contains origin)
    (rightFinish : (right.seed component).domain.Contains finish) :
    normSq ((leftMixed.primitive.value.eval finish - leftMixed.primitive.value.eval origin) -
      (rightMixed.primitive.value.eval finish - rightMixed.primitive.value.eval origin)) ≤
      4 * (quarterRadius (left.modelScale component) leftIndex +
        quarterRadius (right.modelScale component) rightIndex) * normSq (finish - origin) := by
  have leftInside (time : Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1) :=
    Box.contains_line leftOrigin leftFinish unit
  have rightInside (time : Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1) :=
    Box.contains_line rightOrigin rightFinish unit
  have coefficients (time : Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1) :=
    left.mixed_coefficient_gap right component leftIndex rightIndex leftMixed rightMixed
      (Affine.line origin (finish - origin) time) (leftInside time unit) (rightInside time unit)
  have original := Primitive.Segment.Comparison.DensePrimitive.difference_increment_le
    leftMixed.primitive rightMixed.primitive (1 : Canonical) origin (finish - origin)
    Gaussian.Norm.Basic.normSq_one (⟨0, 1, by decide⟩ : Interval.Bounds) leftInside rightInside
    (2 * (quarterRadius (left.modelScale component) leftIndex +
      quarterRadius (right.modelScale component) rightIndex))
    (fun time unit => by simpa only [_root_.one_mul] using coefficients time unit)
    (first := 1) (last := 0) (by decide) (by decide)
  have normalized : normSq
      ((leftMixed.primitive.value.eval finish - leftMixed.primitive.value.eval origin) -
        (rightMixed.primitive.value.eval finish - rightMixed.primitive.value.eval origin)) ≤
      2 * (2 * (quarterRadius (left.modelScale component) leftIndex +
        quarterRadius (right.modelScale component) rightIndex)) * normSq (finish - origin) * (1 - 0) ^ 2 := by
    simpa only [Affine.line_one, Affine.line_zero, _root_.one_mul,
      Gaussian.Norm.Basic.normSq_eq_canonical] using original
  exact normalized.trans_eq (by ring1)

/-- Compare two same-component primitive increments at independently restaged endpoints.

The left endpoints lie in both Model domains. The right endpoints are
the original right readings, with their own right-domain certificates.
The existing whole-segment coefficient comparison pays the left chord,
and the exact right primitive's finite box slope pays its two endpoint
readbacks.
-/
theorem mixed_increment_gap_of_restaging {otherStart : Nat}
    (left : ReciprocalPreparation charts rows start) (right : ReciprocalPreparation charts rows otherStart)
    (component : Fin prepared.components.components.length) (leftIndex rightIndex : Nat)
    (leftMixed : left.Mixed component leftIndex) (rightMixed : right.Mixed component rightIndex)
    {origin finish rightOrigin rightFinish : Canonical}
    (leftOrigin : (left.seed component).domain.Contains origin)
    (leftFinish : (left.seed component).domain.Contains finish)
    (commonOrigin : (right.seed component).domain.Contains origin)
    (commonFinish : (right.seed component).domain.Contains finish)
    (rightOriginInside : (right.seed component).domain.Contains rightOrigin)
    (rightFinishInside : (right.seed component).domain.Contains rightFinish)
    {originError finishError : Fraction.Rational}
    (originGap : normSq (origin - rightOrigin) ≤ originError)
    (finishGap : normSq (finish - rightFinish) ≤ finishError) :
    normSq ((leftMixed.primitive.value.eval finish - leftMixed.primitive.value.eval origin) -
      (rightMixed.primitive.value.eval rightFinish - rightMixed.primitive.value.eval rightOrigin)) ≤
      2 * (4 * (quarterRadius (left.modelScale component) leftIndex +
        quarterRadius (right.modelScale component) rightIndex) * normSq (finish - origin) +
        2 * (Bounds.Box.denseLipschitzBound rightMixed.primitive.value (right.seed component).domain *
          (originError + finishError))) := by
  let value := rightMixed.primitive.value
  let slope := Bounds.Box.denseLipschitzBound value (right.seed component).domain
  have slopeNonnegative : 0 ≤ slope :=
    (Bounds.Box.denseLipschitzBound_pos value (right.seed component).domain).le
  have originMove : normSq (value.eval origin - value.eval rightOrigin) ≤ slope * originError :=
    (Bounds.Box.normSq_eval_sub_eval_le_denseLipschitzBound value commonOrigin rightOriginInside).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct originGap slopeNonnegative)
  have finishMove : normSq (value.eval finish - value.eval rightFinish) ≤ slope * finishError :=
    (Bounds.Box.normSq_eval_sub_eval_le_denseLipschitzBound value commonFinish rightFinishInside).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct finishGap slopeNonnegative)
  have reversedOrigin : normSq (value.eval rightOrigin - value.eval origin) ≤ slope * originError :=
    (Gaussian.Norm.Bounds.normSq_sub_symm _ _).trans_le originMove
  have moved : normSq ((value.eval finish - value.eval origin) -
      (value.eval rightFinish - value.eval rightOrigin)) ≤
      2 * (slope * (originError + finishError)) := by
    have regroup : (value.eval finish - value.eval origin) - (value.eval rightFinish - value.eval rightOrigin) =
        (value.eval finish - value.eval rightFinish) + (value.eval rightOrigin - value.eval origin) := by
      ring1
    rw [regroup]
    exact (Gaussian.Norm.Bounds.normSq_add_le_two _ _).trans
      ((Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct finishMove reversedOrigin) (by decide)).trans_eq (by ring1))
  have common := left.mixed_increment_gap right component leftIndex rightIndex leftMixed rightMixed
    origin finish leftOrigin leftFinish commonOrigin commonFinish
  exact (Gaussian.Norm.Bounds.normSq_sub_le_via
    (leftMixed.primitive.value.eval finish - leftMixed.primitive.value.eval origin)
    (value.eval finish - value.eval origin)
    (value.eval rightFinish - value.eval rightOrigin)).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct common moved) (by decide))

/-- An indexed actual mixed primitive, retaining its original refinement index and complete cache. -/
@[expose] def PrimitiveModel (retained : ReciprocalPreparation charts rows start)
    (component : Fin prepared.components.components.length) : Type :=
  (index : Nat) × retained.Mixed component index

/-- Exact centered sample and quarter-allowance operations on the SAME retained primitive Model. -/
@[expose] def primitiveOperations (retained : ReciprocalPreparation charts rows start)
    (component : Fin prepared.components.components.length) (origin point : Canonical)
    (scale : Fraction.Rational) : CertifiedProgram.ModelOperations (retained.PrimitiveModel component) :=
  ⟨fun model => model.2.primitive.value.eval point - model.2.primitive.value.eval origin,
    fun model => quarterRadius scale model.1⟩

/-- The existing retained-producer View for these original indexed mixed Models and centered primitive caches. -/
@[expose] def PrimitiveProgram (retained : ReciprocalPreparation charts rows start)
    (component : Fin prepared.components.components.length) (origin point : Canonical)
    (scale : Fraction.Rational) : Type :=
  CertifiedProgram.View ((index : Nat) → retained.Mixed component index)
    (retained.primitiveOperations component origin point scale)
    (fun producer index => ⟨index, producer index⟩)

/-- Read one actual centered sample through the existing cache and producer identities; no Model is rebuilt. -/
theorem PrimitiveProgram.sample_eq {retained : ReciprocalPreparation charts rows start}
    {component : Fin prepared.components.components.length} {origin point : Canonical} {scale : Fraction.Rational}
    (value : retained.PrimitiveProgram component origin point scale) (index : Nat) :
    (value.program.stage index).sample = (value.producer index).primitive.value.eval point -
      (value.producer index).primitive.value.eval origin := by
  exact CertifiedProgram.View.sample_eq value index

/-- A productive request retains the SAME selected Model index inside its actual model cache. -/
theorem PrimitiveProgram.prepared_index {retained : ReciprocalPreparation charts rows start}
    {component : Fin prepared.components.components.length} {origin point : Canonical} {scale : Fraction.Rational}
    (value : retained.PrimitiveProgram component origin point scale) {request : CertifiedProgram.Request}
    (selected : CertifiedProgram.Program.Prepared value.program request) :
    selected.cache.model.1 = selected.index :=
  (congrArg (fun cache => cache.model.1) selected.cache_eq).trans
    (congrArg (fun model : retained.PrimitiveModel component => model.1) (value.model_eq selected.index))

/-- A productive request reads its SAME cached centered primitive sample at the retained selected index. -/
theorem PrimitiveProgram.prepared_sample {retained : ReciprocalPreparation charts rows start}
    {component : Fin prepared.components.components.length} {origin point : Canonical} {scale : Fraction.Rational}
    (value : retained.PrimitiveProgram component origin point scale) {request : CertifiedProgram.Request}
    (selected : CertifiedProgram.Program.Prepared value.program request) :
    selected.cache.sample = (value.producer selected.index).primitive.value.eval point -
      (value.producer selected.index).primitive.value.eval origin :=
  (congrArg (fun cache => cache.sample) selected.cache_eq).trans (value.sample_eq selected.index)

/-- Prepare one actual Model refinement and retain both of its exact centered numerical readbacks. -/
private def prepareStage (retained : ReciprocalPreparation charts rows start)
    (component : Fin prepared.components.components.length) (origin point : Canonical)
    (scale : Fraction.Rational) (producer : (index : Nat) → retained.Mixed component index)
    (index : Nat) :
    CertifiedProgram.CachedModel (retained.primitiveOperations component origin point scale) :=
  let mixed := producer index
  let sample := mixed.primitive.value.eval point - mixed.primitive.value.eval origin
  let allowance := quarterRadius scale index
  ⟨⟨index, mixed⟩, sample, rfl, allowance, rfl⟩

/-- Assemble the productive cached primitive from the original actual endpoints and containment proofs. -/
private def prepareProgramFrom (retained : ReciprocalPreparation charts rows start)
    (component : Fin prepared.components.components.length) (origin point : Canonical)
    (originInside : (retained.seed component).domain.Contains origin)
    (pointInside : (retained.seed component).domain.Contains point)
    (producer : (index : Nat) → retained.Mixed component index) :
    retained.PrimitiveProgram component origin point
      (8 * retained.modelScale component * normSq (point - origin)) := by
  let scale := 8 * retained.modelScale component * normSq (point - origin)
  have scaleNonnegative : 0 ≤ scale := Arithmetic.mul_nonneg_direct
    (Arithmetic.mul_nonneg_direct (by decide) (retained.modelScale_nonnegative component))
    (Gaussian.Norm.Basic.normSq_nonneg _)
  let initial := prepareStage retained component origin point scale producer 0
  let stage : Nat → CertifiedProgram.CachedModel
      (retained.primitiveOperations component origin point scale)
    | 0 => initial
    | index + 1 => prepareStage retained component origin point scale producer (index + 1)
  have stageRead (index : Nat) :
      (stage index).sample = (producer index).primitive.value.eval point -
        (producer index).primitive.value.eval origin := by
    cases index <;> rfl
  have allowance (index : Nat) : (stage index).allowance = quarterRadius scale index := by
    cases index <;> rfl
  have close {earlier later : Nat} (order : earlier ≤ later) :
      normSq ((stage later).sample - (stage earlier).sample) ≤ quarterRadius scale earlier := by
    have original := retained.mixed_increment_gap retained component later earlier
      (producer later) (producer earlier)
      origin point originInside pointInside originInside pointInside
    have smaller := quarterRadius_antitone (retained.modelScale_nonnegative component) order
    have sum := Arithmetic.add_le_add_direct smaller
      (Basic.le_refl (quarterRadius (retained.modelScale component) earlier))
    have scaled := Arithmetic.mul_le_mul_of_nonneg_right_direct
      (Arithmetic.mul_le_mul_of_nonneg_left_direct sum (by decide : (0 : Fraction.Rational) ≤ 4))
      (Gaussian.Norm.Basic.normSq_nonneg (point - origin))
    have sampleSame := congrArg₂ (fun first last : Canonical => normSq (first - last))
      (stageRead later) (stageRead earlier)
    exact sampleSame.trans_le (original.trans (scaled.trans_eq (by
      simp only [quarterRadius_eq_mul_pow]
      dsimp only [scale]
      ring1)))
  let centerBound := 2 * (scale + normSq initial.sample)
  have centerNonnegative : 0 ≤ centerBound := Arithmetic.mul_nonneg_direct (by decide)
    (Fraction.Order.add_nonnegative scaleNonnegative (Gaussian.Norm.Basic.normSq_nonneg _))
  have bounded (index : Nat) : normSq (stage index).sample ≤ centerBound := by
    have movement := close (earlier := 0) (later := index) (Nat.zero_le index)
    have zeroRadius : quarterRadius scale 0 = scale := by
      rw [quarterRadius_eq_mul_pow, pow_zero, Fraction.Field.mul_one_direct]
    have moved : normSq ((stage index).sample - initial.sample) ≤ scale := movement.trans_eq zeroRadius
    have via := Gaussian.Norm.Bounds.normSq_sub_le_via (stage index).sample initial.sample (0 : Canonical)
    have normalized : normSq (stage index).sample ≤
        2 * (normSq ((stage index).sample - initial.sample) + normSq initial.sample) :=
      ((congrArg normSq (Gaussian.Basic.sub_zero (stage index).sample)).symm.trans_le via).trans_eq
        (congrArg (fun sample : Canonical => 2 * (normSq ((stage index).sample - initial.sample) + normSq sample))
          (Gaussian.Basic.sub_zero initial.sample))
    exact normalized.trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct moved (Basic.le_refl _)) (by decide))
  exact ⟨producer, ⟨stage, scale, scaleNonnegative, fun index => (allowance index).le,
    close, centerBound, centerNonnegative, bounded⟩, fun index => by cases index <;> rfl⟩

/-- Prepare the segment with the original refinements of the retained reciprocal component. -/
private def prepareProgramAt (retained : ReciprocalPreparation charts rows start)
    (component : Fin prepared.components.components.length) (origin point : Canonical)
    (originInside : (retained.seed component).domain.Contains origin)
    (pointInside : (retained.seed component).domain.Contains point) :
    retained.PrimitiveProgram component origin point
      (8 * retained.modelScale component * normSq (point - origin)) :=
  prepareProgramFrom retained component origin point originInside pointInside (retained.prepareMixed component)

/-- Refine the primitive on one fixed directed segment and reuse its already retained base model.

The two displayed endpoints remain fixed. The base stage uses the supplied
model of this same original component. Every other stage uses the original
refinement producer, with the existing whole-segment rate and center bound.
-/
def prepareSegmentProgram (retained : ReciprocalPreparation charts rows start)
    (component : Fin prepared.components.components.length) (origin point : Canonical)
    (originInside : (retained.seed component).domain.Contains origin)
    (pointInside : (retained.seed component).domain.Contains point)
    (base : Nat) (saved : retained.Mixed component base) :
    retained.PrimitiveProgram component origin point
      (8 * retained.modelScale component * normSq (point - origin)) :=
  prepareProgramFrom retained component origin point originInside pointInside fun index =>
    if equal : base = index then equal ▸ saved else retained.prepareMixed component index

/-- The base stage of the segment program retains the original supplied mixed model. -/
theorem prepareSegmentProgram_base (retained : ReciprocalPreparation charts rows start)
    (component : Fin prepared.components.components.length) (origin point : Canonical)
    (originInside : (retained.seed component).domain.Contains origin)
    (pointInside : (retained.seed component).domain.Contains point)
    (base : Nat) (saved : retained.Mixed component base) :
    ((retained.prepareSegmentProgram component origin point originInside pointInside base saved).program.stage
      base).model = ⟨base, saved⟩ := by
  let program := retained.prepareSegmentProgram component origin point originInside pointInside base saved
  have read := program.model_eq base
  change (program.program.stage base).model =
    (⟨base, if equal : base = base then equal ▸ saved else retained.prepareMixed component base⟩ :
      retained.PrimitiveModel component) at read
  exact read.trans (congrArg (fun mixed => (⟨base, mixed⟩ : retained.PrimitiveModel component)) (dite_eq_left rfl))

/-- Construct the original productive primitive Program centered at the SAME saved infinity observation.

The actual chart bank is a value argument. Its original parameter origin is
read once; stage zero is prepared once and reused by the stage callback.
Later requests retain the actual mixed Model, sample and allowance through
CertifiedProgram.Program.prepare. No caller coherence certificate is accepted.
-/
def preparePrimitiveProgram (actual : ComponentCoordinates prepared)
    (retained : ReciprocalPreparation actual rows start)
    (component : Fin prepared.components.components.length) (point : Canonical)
    (inside : (retained.seed component).domain.Contains point) :
    retained.PrimitiveProgram component actual.site.val.center point
      (8 * retained.modelScale component * normSq (point - actual.site.val.center)) :=
  let origin := actual.site.val.center
  prepareProgramAt retained component origin point (retained.seed component).center_inside inside

/-- The original Program's actual sample is the centered value of its SAME saved mixed primitive. -/
theorem primitiveProgram_sample (actual : ComponentCoordinates prepared)
    (retained : ReciprocalPreparation actual rows start)
    (component : Fin prepared.components.components.length) (point : Canonical)
    (inside : (retained.seed component).domain.Contains point) (index : Nat) :
    ((preparePrimitiveProgram actual retained component point inside).program.stage index).sample =
      (retained.prepareMixed component index).primitive.value.eval point -
        (retained.prepareMixed component index).primitive.value.eval actual.site.val.center := by
  cases index <;> rfl

/-- The same actual cached primitive is exactly zero at its retained parameter origin. -/
theorem primitiveProgram_origin_sample (actual : ComponentCoordinates prepared)
    (retained : ReciprocalPreparation actual rows start)
    (component : Fin prepared.components.components.length) (index : Nat) :
    ((preparePrimitiveProgram actual retained component actual.site.val.center
      (retained.seed component).center_inside).program.stage index).sample = 0 :=
  (primitiveProgram_sample actual retained component actual.site.val.center
    (retained.seed component).center_inside index).trans (_root_.sub_self _)

/-- Two saved preparations on the SAME actual component yield equivalent productive centered primitive outputs.

Both output programs are actual supplied retained Views. Their owned scalar
stage sample identities are used, preserving their original request starts,
independently selected Model indices and normalized parameter origin.
-/
def primitive_outputs_equivalent {otherStart : Nat} (actual : ComponentCoordinates prepared)
    (left : ReciprocalPreparation actual rows start) (right : ReciprocalPreparation actual rows otherStart)
    (component : Fin prepared.components.components.length) (point : Canonical)
    (leftInside : (left.seed component).domain.Contains point)
    (rightInside : (right.seed component).domain.Contains point)
    (leftProgram : left.PrimitiveProgram component actual.site.val.center point
      (8 * left.modelScale component * normSq (point - actual.site.val.center)))
    (rightProgram : right.PrimitiveProgram component actual.site.val.center point
      (8 * right.modelScale component * normSq (point - actual.site.val.center))) :
    NamedEquivalent leftProgram.program.output.name rightProgram.program.output.name := by
  let distance := normSq (point - actual.site.val.center)
  let leftScale := 4 * left.modelScale component * distance
  let rightScale := 4 * right.modelScale component * distance
  have leftNonnegative : 0 ≤ leftScale := Arithmetic.mul_nonneg_direct
    (Arithmetic.mul_nonneg_direct (by decide) (left.modelScale_nonnegative component))
    (Gaussian.Norm.Basic.normSq_nonneg _)
  have rightNonnegative : 0 ≤ rightScale := Arithmetic.mul_nonneg_direct
    (Arithmetic.mul_nonneg_direct (by decide) (right.modelScale_nonnegative component))
    (Gaussian.Norm.Basic.normSq_nonneg _)
  have equivalent : Equivalent leftProgram.program.approximation rightProgram.program.approximation := by
    refine ⟨?_⟩
    intro leftStart rightStart target positive
    have paidPositive : 0 < target / 4 := Field.div_pos_direct positive (by decide)
    let first := Search.Selection.build leftScale leftNonnegative leftStart (target / 4) paidPositive
    let last := Search.Selection.build rightScale rightNonnegative rightStart (target / 4) paidPositive
    refine ⟨first.stage, last.stage, first.lower, last.lower, ?_⟩
    intro firstLater lastLater firstOrder lastOrder
    have gap := left.mixed_increment_gap right component firstLater lastLater
      (leftProgram.producer firstLater) (rightProgram.producer lastLater)
      actual.site.val.center point (left.seed component).center_inside leftInside
      (right.seed component).center_inside rightInside
    have scalar : 4 * (quarterRadius (left.modelScale component) firstLater +
        quarterRadius (right.modelScale component) lastLater) * normSq (point - actual.site.val.center) =
        quarterRadius leftScale firstLater + quarterRadius rightScale lastLater := by
      simp only [quarterRadius_eq_mul_pow]
      dsimp only [leftScale, rightScale, distance]
      ring1
    have small := Arithmetic.add_lt_add_direct
      (first.later_accurate firstOrder) (last.later_accurate lastOrder)
    have half : target / 4 + target / 4 = target / 2 := by
      have four : (4 : Fraction.Rational) ≠ 0 := by decide
      have two : (2 : Fraction.Rational) ≠ 0 := by decide
      apply Fraction.Field.mul_right_cancel_of_ne (c := (4 : Fraction.Rational)) four
      calc
        (target / 4 + target / 4) * 4 = (target / 4) * 4 + (target / 4) * 4 := by ring1
        _ = target + target := congrArg₂ (fun first last : Fraction.Rational => first + last)
          (Fraction.Field.div_mul_cancel_of_ne target 4 four)
          (Fraction.Field.div_mul_cancel_of_ne target 4 four)
        _ = target * 2 := by ring1
        _ = ((target / 2) * 2) * 2 :=
          (congrArg (fun value : Fraction.Rational => value * 2)
            (Fraction.Field.div_mul_cancel_of_ne target 2 two)).symm
        _ = (target / 2) * 4 := by ring1
    have below := small.trans_eq half
    change normSq ((leftProgram.program.stage firstLater).sample -
      (rightProgram.program.stage lastLater).sample) < target
    have sampleSame := congrArg₂ (fun first last : Canonical => normSq (first - last))
      (PrimitiveProgram.sample_eq leftProgram firstLater) (PrimitiveProgram.sample_eq rightProgram lastLater)
    exact sampleSame.trans_lt ((gap.trans_eq scalar).trans_lt (below.trans (Field.half_lt_self positive)))
  exact Equivalent.toNamed equivalent

namespace PointCoefficient

variable {retained : ReciprocalPreparation charts rows start}
  {component : Fin prepared.components.components.length} {point : Canonical}
  {inside : (charts.coordinates component).box.Contains point}
  {output : (charts.coordinates component).Progressive (GeometricApproximation.exact point) (fun _ => inside)}

/-- Compare the actual saved coefficient with one synchronized reciprocal sum of the SAME saved unit stream.

The original floor tail, candidate apartness and retained unit comparison
are derived internally. The saved unit, weighted evaluations and coefficient
name are the supplied values; auxiliary named comparisons retain their
original quotient and addition protocols.
-/
def prepareReciprocalProgram (retained : ReciprocalPreparation charts rows start)
    (output : (charts.coordinates component).Progressive (GeometricApproximation.exact point) (fun _ => inside))
    (coefficient : retained.PointCoefficient component point inside output) :
    ReciprocalProgram coefficient.2 (ValuePreparation.retained retained.floor output) :=
  let source := ValuePreparation.retained retained.floor output
  let apart := ValuePreparation.possibleApart retained.floor output
  let equivalent :=
    (Sequence.Name.Equivalence.approximationEquivalent_toNamed
      (output.geometric.tail_equivalent retained.floor.val)).symm.trans coefficient.1.equivalent
  InfinityRows.Value.prepareReciprocalProgram coefficient.1.unit coefficient.1.apart
    coefficient.2 source apart equivalent

/-- The retained synchronized program reads the full weighted rows at the original maximum unit clock. -/
theorem reciprocal_sample (coefficient : retained.PointCoefficient component point inside output)
    (program : ReciprocalProgram coefficient.2 (ValuePreparation.retained retained.floor output)) (index : Nat) :
    (ReciprocalProgram.stream program).sample index =
      sumFin (fun row => (retained.weighted.val row).eval point *
        ((output.geometric.sample (max retained.floor.val index))⁻¹) ^ (row.val + 1)) :=
  (ReciprocalProgram.sample program index).trans (sumFin_congr fun row =>
    congrArg₂ (fun coefficient unit : Canonical => coefficient * (unit⁻¹) ^ (row.val + 1))
      (coefficient.2.1.property row) (ValuePreparation.retained_sample retained.floor output index))

end PointCoefficient

/-- One paid comparison gives the complete Model error against the actual saved named-coefficient sampler.

The synchronized source and canonical coefficient keep independent indices.
The original unit source is read at its retained maximum floor, and the
same full weighted polynomial is evaluated at the exact supplied point.
-/
theorem mixed_named_error (retained : ReciprocalPreparation charts rows start)
    (component : Fin prepared.components.components.length) (index : Nat)
    (mixed : retained.Mixed component index) {point : Canonical}
    {inside : (charts.coordinates component).box.Contains point}
    {output : (charts.coordinates component).Progressive (GeometricApproximation.exact point) (fun _ => inside)}
    (coefficient : retained.PointCoefficient component point inside output)
    (program : ReciprocalProgram coefficient.2 (ValuePreparation.retained retained.floor output))
    {programStart coefficientStart : Nat} {target : Fraction.Rational}
    (comparison : Equivalence.Comparison (ReciprocalProgram.stream program).toApproximation
      (Name.Sampling.approximation coefficient.2.name.name) programStart coefficientStart target)
    (paid : (retained.request component).stage ≤ programStart)
    (pointInside : (retained.seed component).domain.Contains point) :
    normSq (mixed.polynomial.eval point -
      (Name.Sampling.approximation coefficient.2.name.name).sample comparison.rightIndex) ≤
      2 * ((quarterRadius (retained.modelScale component) index +
        quarterRadius (retained.readingScale component) (max retained.floor.val comparison.leftIndex)) + target) := by
  let stage := max retained.floor.val comparison.leftIndex
  have later : (retained.request component).stage ≤ stage :=
    (paid.trans comparison.left_ge).trans (Data.Nat.Order.le_max_right _ _)
  have finite := retained.mixed_uniform_error component index mixed output stage later pointInside
  have read := PointCoefficient.reciprocal_sample coefficient program comparison.leftIndex
  have actual : normSq (mixed.polynomial.eval point -
      (ReciprocalProgram.stream program).sample comparison.leftIndex) ≤
      quarterRadius (retained.modelScale component) index +
        quarterRadius (retained.readingScale component) stage :=
    (congrArg (fun actual : Canonical => normSq (mixed.polynomial.eval point - actual)) read).trans_le finite
  have close := comparison.close (Nat.le_refl comparison.leftIndex) (Nat.le_refl comparison.rightIndex)
  exact (Gaussian.Norm.Bounds.normSq_sub_le_via (mixed.polynomial.eval point)
    ((ReciprocalProgram.stream program).sample comparison.leftIndex)
    ((Name.Sampling.approximation coefficient.2.name.name).sample comparison.rightIndex)).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct actual close.le) (by decide))

/-- A fixed original Model supplies the Taylor factor while an independent refinement supplies the primitive increment.

Both endpoints stay in the SAME retained component domain. The original
finite segment comparison controls the difference of primitive increments,
then the fixed Model's own Taylor law uses the actual paid named coefficient.
No uniform bound on all refinement remainder factors is assumed.
-/
theorem mixed_named_taylor_error (retained : ReciprocalPreparation charts rows start)
    (component : Fin prepared.components.components.length) (fixedIndex laterIndex : Nat)
    (fixed : retained.Mixed component fixedIndex) (laterMixed : retained.Mixed component laterIndex)
    {point : Canonical} {inside : (charts.coordinates component).box.Contains point}
    {output : (charts.coordinates component).Progressive (GeometricApproximation.exact point) (fun _ => inside)}
    (coefficient : retained.PointCoefficient component point inside output)
    (program : ReciprocalProgram coefficient.2 (ValuePreparation.retained retained.floor output))
    {programStart coefficientStart : Nat} {target : Fraction.Rational}
    (comparison : Equivalence.Comparison (ReciprocalProgram.stream program).toApproximation
      (Name.Sampling.approximation coefficient.2.name.name) programStart coefficientStart target)
    (paid : (retained.request component).stage ≤ programStart)
    (pointInside : (retained.seed component).domain.Contains point)
    (finish : Canonical) (finishInside : (retained.seed component).domain.Contains finish) :
    normSq ((laterMixed.primitive.value.eval finish - laterMixed.primitive.value.eval point) -
      (Name.Sampling.approximation coefficient.2.name.name).sample comparison.rightIndex * (finish - point)) ≤
      2 * (4 * (quarterRadius (retained.modelScale component) laterIndex +
          quarterRadius (retained.modelScale component) fixedIndex) * normSq (finish - point) +
        2 * (fixed.primitive.remainderBound * normSq (finish - point) ^ 2 +
          (2 * ((quarterRadius (retained.modelScale component) fixedIndex +
            quarterRadius (retained.readingScale component) (max retained.floor.val comparison.leftIndex)) +
              target)) * normSq (finish - point))) := by
  have gap := retained.mixed_increment_gap retained component laterIndex fixedIndex laterMixed fixed
    point finish pointInside finishInside pointInside finishInside
  have coefficientBound := retained.mixed_named_error component fixedIndex fixed coefficient program
    comparison paid pointInside
  have taylor := fixed.primitive.increment_bound_of_coefficient_error pointInside finishInside coefficientBound
  exact (Gaussian.Norm.Bounds.normSq_sub_le_via
    (laterMixed.primitive.value.eval finish - laterMixed.primitive.value.eval point)
    (fixed.primitive.value.eval finish - fixed.primitive.value.eval point)
    ((Name.Sampling.approximation coefficient.2.name.name).sample comparison.rightIndex * (finish - point))).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct gap taylor) (by decide))

end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
