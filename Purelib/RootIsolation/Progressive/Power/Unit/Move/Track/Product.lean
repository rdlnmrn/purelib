module

public import Purelib.RootIsolation.Progressive.Power.Unit.Move.Track.Bounds
public import Purelib.RootIsolation.Power.Localization.Product
public import Purelib.RootIsolation.Power.Unit.Nonidentity
public import Purelib.RootIsolation.Power.Unit.Circuit.Point
import Purelib.RootIsolation.Power.Unit.Box
import Purelib.RootIsolation.Power.Unit.Box.Residual
import Purelib.RootIsolation.Power.Unit.Source
import Purelib.RootIsolation.Power.Unit.Radius
import Purelib.RootIsolation.Power.Unit.Newton
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Geometric
import Purelib.Approximation.Gaussian.Sequence.Name.Equivalence
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Nat.Order
import Purelib.RootIsolation.Track.Comparison.Refinement
import Purelib.RootIsolation.Exact.Ownership.Comparison
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Geometry.Rational.Box.Square.Centered
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-!
# Product entry for the retained unit-circuit root programs

The same original source product selection identifies one canonical owner.
Its original small source state supplies a fixed reference reading within
half the robust Newton radius. The already paid circuit step controls the
movement of the actual root cache, and the retained unit-root multiplier
has its original all-stage magnitude bound. One finite source comparison
therefore puts the moved product in that same robust source owner box.
-/

namespace Purelib.RootIsolation.Progressive.Power.Unit.Move.Track

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction
open Purelib.Data.Gaussian
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Bounds
open Purelib.Polynomial.Approximation.Gaussian
open Purelib.Geometry.Rational
open Purelib.RootIsolation
open Purelib.RootIsolation.Track.Basic (WindingOneTrack)
open Purelib.RootIsolation.Residual.Global
open Purelib.RootIsolation.Power.Unit.Circuit
open Purelib.Riemann.RootContinuation
open Purelib.RootIsolation.Power.Unit.Move.Budget (UnitMoveSmall)
open Purelib.Geometry.Gaussian.UnitCircle.Quarter (UnitCircuitQuarter)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric
open Purelib.Approximation.Gaussian.Equivalence

/-- Paid movement of the original cached root programs gives a tail of their same retained product in its source owner.

The squared step payment is the quantitative law of the unchanged circuit.
The source selection is the original RootSelection of the actual saved
source product, and no containment or owner-action assumption is supplied.
-/
private def product_entry_tail_of_paid
    (source target : Basic.Canonical)
    (sourceUnit : Norm.Basic.normSq source = 1) (targetUnit : Norm.Basic.normSq target = 1)
    (degree : Nat.Positive.RootDegree) (atLeastTwo : 2 ≤ degree.value)
    (small : UnitMoveSmall sourceUnit targetUnit degree atLeastTwo) (index : Fin degree.value)
    {sourceAmbient : Box}
    (sourceTrack : WindingOneTrack
      (Power.Gaussian.rootPolynomial source degree) sourceAmbient)
    (source_eq : sourceTrack.initial.box =
      Power.Unit.Box.unitRobustBox (Norm.Nonzero.nonzero_of_normSq_eq_one sourceUnit)
        sourceUnit degree atLeastTwo index)
    (sourceProgram : CoherentRoot.CertifiedName sourceTrack)
    (sourceOutput : {value : GeometricApproximation // value = sourceProgram.geometric})
    (targetTrack : {value : WindingOneTrack
        (Power.Gaussian.rootPolynomial target degree)
        (RootRadius.Box.largeSquareBox (Power.Gaussian.rootPolynomial target degree)) //
      value = unitTransportedIsolatedTrack sourceUnit targetUnit degree atLeastTwo small index})
    (targetProgram : CoherentRoot.CertifiedName targetTrack.val)
    (targetOutput : {value : GeometricApproximation // value = targetProgram.geometric})
    {family : Owner.Family.Basic.OwnerFamily (Power.Gaussian.rootPolynomial 1 degree) degree.value}
    (selected : Power.Unit.Nonidentity degree family)
    (factor : {value : GeometricApproximation // value = selected.geometric})
    (prepared : Assignment.Preparation
      (Power.Isolation.isolationInput (Norm.Nonzero.nonzero_of_normSq_eq_one sourceUnit) degree atLeastTwo))
    (sourceProduct : {value : GeometricApproximation // value = sourceOutput.val.mul factor.val})
    (sourceSelection : prepared.RootSelection sourceProduct.val)
    (targetProduct : {value : GeometricApproximation // value = targetOutput.val.mul factor.val})
    (paid : Norm.Basic.normSq (target - source) <
      Power.Unit.Radius.unitRobustRadius sourceUnit degree atLeastTwo ^ 2 / (512 * 128 * 4))
    (start : Nat) :
    {floor : Nat // start ≤ floor ∧ ∀ stage, floor ≤ stage →
      (Power.Unit.Box.unitRobustBox (Norm.Nonzero.nonzero_of_normSq_eq_one sourceUnit)
        sourceUnit degree atLeastTwo (Power.Localization.ownerIndex sourceSelection)).Contains
          (targetProduct.val.sample stage)} := by
  let radius := Power.Unit.Radius.unitRobustRadius sourceUnit degree atLeastTwo
  have radiusPositive := Power.Unit.Radius.unitRobustRadius_pos sourceUnit degree atLeastTwo
  have squarePositive : 0 < radius ^ 2 := Order.Arithmetic.pow_pos_direct radiusPositive 2
  have allowancePositive : 0 < radius ^ 2 / 2048 := Fraction.Order.Field.div_pos_direct squarePositive
    (Fraction.Cast.Order.natCast_pos_direct (n := 2048) (by decide))
  let movement := cached_samples_displacement_tail (source := source) (target := target)
    sourceUnit targetUnit degree atLeastTwo small index
    sourceTrack source_eq sourceProgram targetTrack targetProgram start allowancePositive
  let originalIndex := Power.Localization.ownerIndex sourceSelection
  let original := prepared.ownerTrack sourceSelection.1.2.owner
  let sourceRadius := Power.Unit.Radius.unitRobustSourceRadius sourceUnit degree atLeastTwo
  let state := original.refine original.initial sourceRadius
    (Power.Unit.Radius.unitRobustSourceRadius_pos sourceUnit degree atLeastTwo)
  have stateReadback : state = Power.Unit.Source.unitRobustSourceState
      (Norm.Nonzero.nonzero_of_normSq_eq_one sourceUnit) sourceUnit degree atLeastTwo originalIndex :=
    congrArg (fun track : WindingOneTrack
      (Power.Gaussian.rootPolynomial source degree)
      (RootRadius.Box.largeSquareBox (Power.Gaussian.rootPolynomial source degree)) =>
        track.refine track.initial sourceRadius
          (Power.Unit.Radius.unitRobustSourceRadius_pos sourceUnit degree atLeastTwo))
      (Power.Localization.ownerTrack_eq_isolatedTrack sourceSelection)
  let common := original.startingAt state
  have sourceToOriginal : NamedEquivalent sourceProduct.val.toApproximation.toNamed
      (CoherentRoot.named original).name :=
    Sequence.Name.Equivalence.approximationEquivalent_toNamed sourceSelection.2
  have commonRefines : common.initial.box.Refines original.initial.box :=
    original.nested original.initial sourceRadius
      (Power.Unit.Radius.unitRobustSourceRadius_pos sourceUnit degree atLeastTwo)
  let originalToCommon := RootIsolation.Track.Comparison.namedEquivalent_of_initial_refines
    (Power.Isolation.isolationInput (Norm.Nonzero.nonzero_of_normSq_eq_one sourceUnit) degree atLeastTwo)
    prepared.elimination (.canonical prepared.elimination) original common commonRefines
  let sourceToCommon := sourceToOriginal.trans originalToCommon
  let commonSamples := CoherentRoot.approximation common
  let sampled := Equivalent.trans (Equivalent.toNamed_sampling sourceProduct.val.toApproximation).symm
    (Equivalent.trans sourceToCommon (Equivalent.toNamed_sampling commonSamples))
  have comparisonPositive : 0 < radius ^ 2 / 64 := Fraction.Order.Field.div_pos_direct squarePositive
    (Fraction.Cast.Order.natCast_pos_direct (n := 64) (by decide))
  let comparison := sampled.compare movement.val 0 (radius ^ 2 / 64) comparisonPositive
  let reference := commonSamples.sample comparison.rightIndex
  have referenceInside : state.box.Contains reference := by
    change common.initial.box.Contains ((CoherentRoot.approximation common).sample comparison.rightIndex)
    rw [CoherentRoot.approximation_sample]
    exact (CoherentRoot.state_refines_of_le common (Nat.zero_le comparison.rightIndex)).contains
      (CoherentRoot.state common comparison.rightIndex).box.contains_anchor
  have referenceOriginalInside := Eq.mp
    (congrArg (fun value => value.box.Contains reference) stateReadback) referenceInside
  have referenceCenter := Power.Unit.Box.source_normSq_sub_newton_le
    (Norm.Nonzero.nonzero_of_normSq_eq_one sourceUnit) sourceUnit degree atLeastTwo originalIndex
      referenceOriginalInside
  refine ⟨comparison.leftIndex, movement.property.1.trans comparison.left_ge, ?_⟩
  intro stage later
  have moved := movement.property.2 stage stage (comparison.left_ge.trans later) (comparison.left_ge.trans later)
  have scaleDivision (value factor denominator : Fraction.Rational) (nonzero : factor ≠ 0) :
      factor * (value / (factor * denominator)) = value / denominator := by
    calc
      _ = (factor * value) / (factor * denominator) := by
        rewrite [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
        ring1
      _ = _ := Fraction.Field.mul_div_mul_left_direct factor value denominator nonzero
  have stepScalar : 128 * (radius ^ 2 / (512 * 128 * 4)) = radius ^ 2 / 2048 :=
    (congrArg (fun denominator : Fraction.Rational => 128 * (radius ^ 2 / denominator))
      (show (512 * 128 * 4 : Fraction.Rational) = 128 * 2048 by ring1)).trans
        (scaleDivision (radius ^ 2) 128 2048
          (Fraction.Cast.Order.natCast_pos_direct (n := 128) (by decide)).ne')
  have rootScalar : radius ^ 2 / 2048 + radius ^ 2 / 2048 = radius ^ 2 / 1024 :=
    (show radius ^ 2 / 2048 + radius ^ 2 / 2048 = 2 * (radius ^ 2 / 2048) by ring1).trans
      ((congrArg (fun denominator : Fraction.Rational => 2 * (radius ^ 2 / denominator))
        (show (2048 : Fraction.Rational) = 2 * 1024 by ring1)).trans
          (scaleDivision (radius ^ 2) 2 1024
            (Fraction.Cast.Order.natCast_pos_direct (n := 2) (by decide)).ne'))
  have stepTerm : 128 * Norm.Basic.normSq (target - source) < radius ^ 2 / 2048 :=
    (Order.Arithmetic.mul_lt_mul_of_pos_left_direct
      (Fraction.Cast.Order.natCast_pos_direct (n := 128) (by decide)) paid).trans_eq stepScalar
  have rootMovement : Norm.Basic.normSq (targetProgram.approximation.sample stage -
      sourceProgram.approximation.sample stage) < radius ^ 2 / 1024 :=
    (moved.trans (Order.Arithmetic.add_lt_add_right_direct stepTerm (radius ^ 2 / 2048))).trans_eq
      rootScalar
  have factorBound : Norm.Basic.normSq (factor.val.sample stage) ≤ (5 / 2 : Fraction.Rational) :=
    Eq.mpr (congrArg (fun value : GeometricApproximation =>
      Norm.Basic.normSq (value.sample stage) ≤ (5 / 2 : Fraction.Rational)) factor.property)
      (selected.geometric_normSq_le stage)
  have targetReading : targetOutput.val.sample stage = targetProgram.approximation.sample stage :=
    congrArg (fun value : GeometricApproximation => value.sample stage) targetOutput.property
  have sourceReading : sourceOutput.val.sample stage = sourceProgram.approximation.sample stage :=
    congrArg (fun value : GeometricApproximation => value.sample stage) sourceOutput.property
  have productDifference : targetProduct.val.sample stage - sourceProduct.val.sample stage =
      (targetProgram.approximation.sample stage - sourceProgram.approximation.sample stage) *
        factor.val.sample stage := by
    rewrite [congrArg (fun value : GeometricApproximation => value.sample stage) targetProduct.property,
      congrArg (fun value : GeometricApproximation => value.sample stage) sourceProduct.property,
      GeometricApproximation.mul_sample, GeometricApproximation.mul_sample, targetReading, sourceReading]
    ring1
  have productMovement : Norm.Basic.normSq
      (targetProduct.val.sample stage - sourceProduct.val.sample stage) < radius ^ 2 / 64 := by
    rewrite [productDifference, Norm.Basic.normSq_mul]
    have factorFour := factorBound.trans (show (5 / 2 : Fraction.Rational) ≤ 4 by decide)
    have bound := (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct factorFour
      (Norm.Basic.normSq_nonneg _)).trans_lt
      (Order.Arithmetic.mul_lt_mul_of_pos_right_direct rootMovement (by decide))
    have weaken : radius ^ 2 / 256 ≤ radius ^ 2 / 64 :=
      Fraction.Order.Field.div_le_div_of_nonneg_left_direct
        (Order.Arithmetic.sq_nonneg_direct radius)
        (Fraction.Cast.Order.natCast_pos_direct (n := 64) (by decide))
        (Fraction.Cast.Order.natCast_le_direct (m := 64) (n := 256) (by decide))
    have factorScalar : (radius ^ 2 / 1024) * 4 = radius ^ 2 / 256 :=
      (show (radius ^ 2 / 1024) * 4 = 4 * (radius ^ 2 / 1024) by ring1).trans
        ((congrArg (fun denominator : Fraction.Rational => 4 * (radius ^ 2 / denominator))
          (show (1024 : Fraction.Rational) = 4 * 256 by ring1)).trans
            (scaleDivision (radius ^ 2) 4 256
              (Fraction.Cast.Order.natCast_pos_direct (n := 4) (by decide)).ne'))
    exact (bound.trans_eq factorScalar).trans_le weaken
  have sourceClose : Norm.Basic.normSq (sourceProduct.val.sample stage - reference) < radius ^ 2 / 64 :=
    comparison.close later (Nat.le_refl comparison.rightIndex)
  have referenceScalar : 2 * (radius ^ 2 / 64 + radius ^ 2 / 64) = radius ^ 2 / 16 :=
    (show 2 * (radius ^ 2 / 64 + radius ^ 2 / 64) = 4 * (radius ^ 2 / 64) by ring1).trans
      ((congrArg (fun denominator : Fraction.Rational => 4 * (radius ^ 2 / denominator))
        (show (64 : Fraction.Rational) = 4 * 16 by ring1)).trans
          (scaleDivision (radius ^ 2) 4 16
            (Fraction.Cast.Order.natCast_pos_direct (n := 4) (by decide)).ne'))
  have referenceClose : Norm.Basic.normSq (targetProduct.val.sample stage - reference) ≤ radius ^ 2 / 16 :=
    ((Norm.Bounds.normSq_sub_le_via (targetProduct.val.sample stage) (sourceProduct.val.sample stage)
      reference).trans (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Order.Arithmetic.add_le_add_direct productMovement.le sourceClose.le) (by decide))).trans_eq
      referenceScalar
  apply Box.Square.Centered.centeredBox_contains_of_normSq_sub_le radiusPositive.le
  have centerBound := (Norm.Bounds.normSq_sub_le_via (targetProduct.val.sample stage) reference
    (Power.Unit.Newton.unitRobustNewton (Norm.Nonzero.nonzero_of_normSq_eq_one sourceUnit)
      sourceUnit degree atLeastTwo originalIndex).point).trans
      (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Order.Arithmetic.add_le_add_direct referenceClose referenceCenter) (by decide))
  have centerScalar (value : Fraction.Rational) :
      2 * (value ^ 2 / 16 + (value / 2) ^ 2) = (5 / 8 : Fraction.Rational) * value ^ 2 := by
    have square : (value / 2) ^ 2 = value ^ 2 / 4 := by
      calc
        _ = (value / 2) * (value / 2) := by ring1
        _ = (value * value) / (2 * 2) := Fraction.Field.div_mul_div_direct value 2 value 2
        _ = value ^ 2 / 4 := by
          rewrite [show value * value = value ^ 2 by ring1,
            show (2 * 2 : Fraction.Rational) = 4 by ring1]
          rfl
    have fourth : value ^ 2 / 4 = 4 * (value ^ 2 / 16) :=
      ((congrArg (fun denominator : Fraction.Rational => 4 * (value ^ 2 / denominator))
        (show (16 : Fraction.Rational) = 4 * 4 by ring1)).trans
          (scaleDivision (value ^ 2) 4 4
            (Fraction.Cast.Order.natCast_pos_direct (n := 4) (by decide)).ne')).symm
    have twice : 2 * (value ^ 2 / 16) = value ^ 2 / 8 :=
      (congrArg (fun denominator : Fraction.Rational => 2 * (value ^ 2 / denominator))
        (show (16 : Fraction.Rational) = 2 * 8 by ring1)).trans
          (scaleDivision (value ^ 2) 2 8
            (Fraction.Cast.Order.natCast_pos_direct (n := 2) (by decide)).ne')
    calc
      _ = 2 * (value ^ 2 / 16 + 4 * (value ^ 2 / 16)) :=
        congrArg (fun reading : Fraction.Rational => 2 * (value ^ 2 / 16 + reading)) (square.trans fourth)
      _ = 5 * (2 * (value ^ 2 / 16)) := by ring1
      _ = 5 * (value ^ 2 / 8) := congrArg (fun reading : Fraction.Rational => 5 * reading) twice
      _ = 5 * (value ^ 2 * (8 : Fraction.Rational)⁻¹) :=
        congrArg (fun reading : Fraction.Rational => 5 * reading)
          (Fraction.Field.div_eq_mul_inv_direct (value ^ 2) 8)
      _ = (5 * (8 : Fraction.Rational)⁻¹) * value ^ 2 := by ring1
      _ = (5 / 8 : Fraction.Rational) * value ^ 2 :=
        congrArg (fun reading : Fraction.Rational => reading * value ^ 2)
          (Fraction.Field.div_eq_mul_inv_direct 5 8).symm
  have scalar := centerScalar radius
  exact (centerBound.trans_eq scalar).trans
    ((Order.Arithmetic.mul_le_mul_of_nonneg_right_direct
      (show (5 / 8 : Fraction.Rational) ≤ 1 by decide)
      (Order.Arithmetic.sq_nonneg_direct radius)).trans_eq (Fraction.Field.one_mul _))

/-- Compute a cofinal product-entry floor along the same original consecutive circuit points.

The two point readbacks identify the actual original quarter and interval;
they preserve the supplied small-move witness, source and target root caches,
multiplier, saved products, and source RootSelection. The unchanged circuit
pays the squared-radius bound internally, without a caller containment,
action or extra step-payment certificate.
-/
public def circuit_product_entry_tail
    (source target : Basic.Canonical)
    (sourceUnit : Norm.Basic.normSq source = 1) (targetUnit : Norm.Basic.normSq target = 1)
    (degree : Nat.Positive.RootDegree) (atLeastTwo : 2 ≤ degree.value)
    (small : UnitMoveSmall sourceUnit targetUnit degree atLeastTwo) (index : Fin degree.value)
    {sourceAmbient : Box}
    (sourceTrack : WindingOneTrack
      (Power.Gaussian.rootPolynomial source degree) sourceAmbient)
    (source_eq : sourceTrack.initial.box =
      Power.Unit.Box.unitRobustBox (Norm.Nonzero.nonzero_of_normSq_eq_one sourceUnit)
        sourceUnit degree atLeastTwo index)
    (sourceProgram : CoherentRoot.CertifiedName sourceTrack)
    (sourceOutput : {value : GeometricApproximation // value = sourceProgram.geometric})
    (targetTrack : {value : WindingOneTrack
        (Power.Gaussian.rootPolynomial target degree)
        (RootRadius.Box.largeSquareBox (Power.Gaussian.rootPolynomial target degree)) //
      value = unitTransportedIsolatedTrack sourceUnit targetUnit degree atLeastTwo small index})
    (targetProgram : CoherentRoot.CertifiedName targetTrack.val)
    (targetOutput : {value : GeometricApproximation // value = targetProgram.geometric})
    {family : Owner.Family.Basic.OwnerFamily (Power.Gaussian.rootPolynomial 1 degree) degree.value}
    (selected : Power.Unit.Nonidentity degree family)
    (factor : {value : GeometricApproximation // value = selected.geometric})
    (prepared : Assignment.Preparation
      (Power.Isolation.isolationInput (Norm.Nonzero.nonzero_of_normSq_eq_one sourceUnit) degree atLeastTwo))
    (sourceProduct : {value : GeometricApproximation // value = sourceOutput.val.mul factor.val})
    (sourceSelection : prepared.RootSelection sourceProduct.val)
    (targetProduct : {value : GeometricApproximation // value = targetOutput.val.mul factor.val})
    (quarter : UnitCircuitQuarter) (position : Nat)
    (source_point : source = Point.unitCircuitPoint quarter degree atLeastTwo position)
    (target_point : target = Point.unitCircuitPoint quarter degree atLeastTwo (position + 1))
    (start : Nat) :
    {floor : Nat // start ≤ floor ∧ ∀ stage, floor ≤ stage →
      (Power.Unit.Box.unitRobustBox (Norm.Nonzero.nonzero_of_normSq_eq_one sourceUnit)
        sourceUnit degree atLeastTwo (Power.Localization.ownerIndex sourceSelection)).Contains
          (targetProduct.val.sample stage)} := by
  have paid : Norm.Basic.normSq (target - source) <
      Power.Unit.Radius.unitRobustRadius sourceUnit degree atLeastTwo ^ 2 / (512 * 128 * 4) := by
    cases source_point
    cases target_point
    rewrite [Norm.Bounds.normSq_sub_symm]
    exact Point.unitCircuitSubdivision_radius_sq quarter degree atLeastTwo position
  exact product_entry_tail_of_paid source target sourceUnit targetUnit degree atLeastTwo small index
    sourceTrack source_eq
    sourceProgram sourceOutput targetTrack targetProgram targetOutput selected factor prepared sourceProduct
    sourceSelection targetProduct paid start

/-- Compare actual power readings inside one original source box through their same retained residual comparison.

The entry floor and both sample-containment laws concern the supplied
geometric outputs. The original residual witness chooses the same maximum
start, tolerance divided by32, indices and independent later-stage bounds.
-/
private def equivalent_of_source_box
    (source target : Basic.Canonical) (sourceUnit : Norm.Basic.normSq source = 1)
    (degree : Nat.Positive.RootDegree) (atLeastTwo : 2 ≤ degree.value) (index : Fin degree.value)
    (first last : GeometricApproximation) (entryFloor : Nat)
    (firstContained : ∀ stage, entryFloor ≤ stage →
      (Power.Unit.Box.unitRobustBox (Norm.Nonzero.nonzero_of_normSq_eq_one sourceUnit)
        sourceUnit degree atLeastTwo index).Contains (first.sample stage))
    (lastContained : ∀ stage,
      (Power.Unit.Box.unitRobustBox (Norm.Nonzero.nonzero_of_normSq_eq_one sourceUnit)
        sourceUnit degree atLeastTwo index).Contains (last.sample stage))
    (residuals : Equivalent
      (Evaluation.Geometric.polynomialEval (Power.Gaussian.rootPolynomial target degree) first).toApproximation
      (Evaluation.Geometric.polynomialEval (Power.Gaussian.rootPolynomial target degree) last).toApproximation) :
    Equivalent first.toApproximation last.toApproximation :=
    { compare := by
        intro firstStart secondStart tolerance positive
        have smallerPositive : 0 < tolerance / 32 := Fraction.Order.Field.div_pos_direct positive
          (Fraction.Cast.Order.natCast_pos_direct (n := 32) (by decide))
        let comparison := residuals.compare (Nat.max firstStart entryFloor) secondStart
          (tolerance / 32) smallerPositive
        exact
          { leftIndex := comparison.leftIndex
            rightIndex := comparison.rightIndex
            left_ge := (Nat.Order.le_max_left firstStart entryFloor).trans comparison.left_ge
            right_ge := comparison.right_ge
            close := by
              intro firstLater secondLater firstOrder secondOrder
              have firstInside := firstContained firstLater
                ((Nat.Order.le_max_right firstStart entryFloor).trans (comparison.left_ge.trans firstOrder))
              have secondInside := lastContained secondLater
              have close := comparison.close firstOrder secondOrder
              change Norm.Basic.normSq
                ((Evaluation.Geometric.polynomialEval (Power.Gaussian.rootPolynomial target degree)
                    first).sample firstLater -
                  (Evaluation.Geometric.polynomialEval (Power.Gaussian.rootPolynomial target degree)
                    last).sample secondLater) < tolerance / 32 at close
              rewrite [Evaluation.Geometric.polynomialEval_sample, Evaluation.Geometric.polynomialEval_sample] at close
              have identity :
                  (Power.Gaussian.rootPolynomial source degree).eval (first.sample firstLater) -
                    (Power.Gaussian.rootPolynomial source degree).eval (last.sample secondLater) =
                  (Power.Gaussian.rootPolynomial target degree).eval (first.sample firstLater) -
                    (Power.Gaussian.rootPolynomial target degree).eval (last.sample secondLater) := by
                rewrite [Power.Gaussian.rootPolynomial_eval, Power.Gaussian.rootPolynomial_eval,
                  Power.Gaussian.rootPolynomial_eval, Power.Gaussian.rootPolynomial_eval]
                ring1
              have sourceValues := Eq.mpr (congrArg (fun value => Norm.Basic.normSq value < tolerance / 32)
                identity) close
              have bound := (Power.Unit.Box.Residual.normSq_sub_le_value_difference
                (Norm.Nonzero.nonzero_of_normSq_eq_one sourceUnit) sourceUnit degree atLeastTwo
                index firstInside secondInside).trans_lt
                  (Order.Arithmetic.mul_lt_mul_of_pos_left_direct
                    (Fraction.Cast.Order.natCast_pos_direct (n := 32) (by decide)) sourceValues)
              have scalar : 32 * (tolerance / 32) = tolerance :=
                (show 32 * (tolerance / 32) = (tolerance / 32) * 32 by ring1).trans
                  (Fraction.Field.div_mul_cancel_of_ne tolerance 32
                    (Fraction.Cast.Order.natCast_pos_direct (n := 32) (by decide)).ne')
              exact bound.trans_eq scalar
          }
    }

/-- Paid movement and the same target power equations compare the saved product with its original transported owner.

This common operation serves actual consecutive circuit edges and the
stationary quarter joins. Each public caller derives its step payment
internally; both routes retain the same original programs and selection.
-/
public def product_equivalent_of_paid
    (source target : Basic.Canonical)
    (sourceUnit : Norm.Basic.normSq source = 1) (targetUnit : Norm.Basic.normSq target = 1)
    (degree : Nat.Positive.RootDegree) (atLeastTwo : 2 ≤ degree.value)
    (small : UnitMoveSmall sourceUnit targetUnit degree atLeastTwo) (index : Fin degree.value)
    {sourceAmbient : Box}
    (sourceTrack : WindingOneTrack
      (Power.Gaussian.rootPolynomial source degree) sourceAmbient)
    (source_eq : sourceTrack.initial.box =
      Power.Unit.Box.unitRobustBox (Norm.Nonzero.nonzero_of_normSq_eq_one sourceUnit)
        sourceUnit degree atLeastTwo index)
    (sourceProgram : CoherentRoot.CertifiedName sourceTrack)
    (sourceOutput : {value : GeometricApproximation // value = sourceProgram.geometric})
    (targetTrack : {value : WindingOneTrack
        (Power.Gaussian.rootPolynomial target degree)
        (RootRadius.Box.largeSquareBox (Power.Gaussian.rootPolynomial target degree)) //
      value = unitTransportedIsolatedTrack sourceUnit targetUnit degree atLeastTwo small index})
    (targetProgram : CoherentRoot.CertifiedName targetTrack.val)
    (targetOutput : {value : GeometricApproximation // value = targetProgram.geometric})
    {family : Owner.Family.Basic.OwnerFamily (Power.Gaussian.rootPolynomial 1 degree) degree.value}
    (selected : Power.Unit.Nonidentity degree family)
    (factor : {value : GeometricApproximation // value = selected.geometric})
    (prepared : Assignment.Preparation
      (Power.Isolation.isolationInput (Norm.Nonzero.nonzero_of_normSq_eq_one sourceUnit) degree atLeastTwo))
    (sourceProduct : {value : GeometricApproximation // value = sourceOutput.val.mul factor.val})
    (sourceSelection : prepared.RootSelection sourceProduct.val)
    (targetProduct : {value : GeometricApproximation // value = targetOutput.val.mul factor.val})
    (paid : Norm.Basic.normSq (target - source) <
      Power.Unit.Radius.unitRobustRadius sourceUnit degree atLeastTwo ^ 2 / (512 * 128 * 4))
    (unit : Provenance.Power.PowerIdentity
      (Name.Coherent.CoherentNamed.ofApproximation factor.val.toApproximation) degree.value 1)
    (actionTrack : {value : WindingOneTrack
        (Power.Gaussian.rootPolynomial target degree)
        (RootRadius.Box.largeSquareBox (Power.Gaussian.rootPolynomial target degree)) //
      value = unitTransportedIsolatedTrack sourceUnit targetUnit degree atLeastTwo small
        (Power.Localization.ownerIndex sourceSelection)})
    (actionProgram : CoherentRoot.CertifiedName actionTrack.val)
    (actionOutput : {value : GeometricApproximation // value = actionProgram.geometric}) :
    NamedEquivalent targetProduct.val.toApproximation.toNamed actionProgram.value.name := by
  let entry := product_entry_tail_of_paid source target sourceUnit targetUnit degree atLeastTwo small index
    sourceTrack source_eq
    sourceProgram sourceOutput targetTrack targetProgram targetOutput selected factor prepared sourceProduct
    sourceSelection targetProduct paid 0
  let equation := Power.Localization.productEquation targetProgram targetOutput factor.val unit targetProduct
  let productResidual := Power.Localization.residualEquivalent target degree targetProduct.val equation
  let outputAgreement := actionProgram.geometric_agreesWith actionOutput.val (fun stage =>
    congrArg (fun value : GeometricApproximation => value.sample stage) actionOutput.property)
  let actionEquation : Provenance.Power.PowerIdentity
      (Name.Coherent.CoherentNamed.ofApproximation actionOutput.val.toApproximation) degree.value target :=
    actionProgram.power_identity.transport outputAgreement.symm
  let actionResidual := Power.Localization.residualEquivalent target degree actionOutput.val actionEquation
  let residuals := Equivalent.trans productResidual (Equivalent.symm actionResidual)
  have actionRefines : actionTrack.val.initial.box.Refines
      (Power.Unit.Box.unitRobustBox (Norm.Nonzero.nonzero_of_normSq_eq_one sourceUnit)
        sourceUnit degree atLeastTwo (Power.Localization.ownerIndex sourceSelection)) := by
    have original :
        (unitTransportedIsolatedTrack sourceUnit targetUnit degree atLeastTwo small
          (Power.Localization.ownerIndex sourceSelection)).initial.box.Refines
            (Power.Unit.Box.unitRobustBox (Norm.Nonzero.nonzero_of_normSq_eq_one sourceUnit)
              sourceUnit degree atLeastTwo (Power.Localization.ownerIndex sourceSelection)) := by
      change (unitTransportedIsolatedState sourceUnit targetUnit degree atLeastTwo small
        (Power.Localization.ownerIndex sourceSelection)).box.Refines _
      exact Box.Refinement.StrictInterior.refines
        (unitTransportedIsolatedState_refines sourceUnit targetUnit degree atLeastTwo small
          (Power.Localization.ownerIndex sourceSelection))
    exact Eq.mpr (congrArg (fun track => track.initial.box.Refines
      (Power.Unit.Box.unitRobustBox (Norm.Nonzero.nonzero_of_normSq_eq_one sourceUnit)
        sourceUnit degree atLeastTwo (Power.Localization.ownerIndex sourceSelection))) actionTrack.property) original
  have actionContained (stage : Nat) :
      (Power.Unit.Box.unitRobustBox (Norm.Nonzero.nonzero_of_normSq_eq_one sourceUnit)
        sourceUnit degree atLeastTwo (Power.Localization.ownerIndex sourceSelection)).Contains
          (actionOutput.val.sample stage) :=
    Eq.mpr (congrArg (fun value : GeometricApproximation =>
      (Power.Unit.Box.unitRobustBox (Norm.Nonzero.nonzero_of_normSq_eq_one sourceUnit)
        sourceUnit degree atLeastTwo (Power.Localization.ownerIndex sourceSelection)).Contains (value.sample stage))
      actionOutput.property) (actionRefines.contains (actionProgram.sample_initial_inside stage))
  let agreement := equivalent_of_source_box source target sourceUnit degree atLeastTwo
    (Power.Localization.ownerIndex sourceSelection) targetProduct.val actionOutput.val entry.val
    entry.property.2 actionContained residuals
  exact (Sequence.Name.Equivalence.approximationEquivalent_toNamed agreement).trans outputAgreement.symm

/-- The moved saved product agrees with the actual legacy transport of its same selected source owner.

Product entry is computed from the unchanged circuit and original source
selection. Both target programs satisfy the same target power equation;
constant cancellation compares their values under the original source
polynomial. Its paid robust-box inverse bound identifies the actual two
programs, preserving the supplied multiplier equation and certified caches.
-/
public def circuit_product_equivalent
    (source target : Basic.Canonical)
    (sourceUnit : Norm.Basic.normSq source = 1) (targetUnit : Norm.Basic.normSq target = 1)
    (degree : Nat.Positive.RootDegree) (atLeastTwo : 2 ≤ degree.value)
    (small : UnitMoveSmall sourceUnit targetUnit degree atLeastTwo) (index : Fin degree.value)
    {sourceAmbient : Box}
    (sourceTrack : WindingOneTrack
      (Power.Gaussian.rootPolynomial source degree) sourceAmbient)
    (source_eq : sourceTrack.initial.box =
      Power.Unit.Box.unitRobustBox (Norm.Nonzero.nonzero_of_normSq_eq_one sourceUnit)
        sourceUnit degree atLeastTwo index)
    (sourceProgram : CoherentRoot.CertifiedName sourceTrack)
    (sourceOutput : {value : GeometricApproximation // value = sourceProgram.geometric})
    (targetTrack : {value : WindingOneTrack
        (Power.Gaussian.rootPolynomial target degree)
        (RootRadius.Box.largeSquareBox (Power.Gaussian.rootPolynomial target degree)) //
      value = unitTransportedIsolatedTrack sourceUnit targetUnit degree atLeastTwo small index})
    (targetProgram : CoherentRoot.CertifiedName targetTrack.val)
    (targetOutput : {value : GeometricApproximation // value = targetProgram.geometric})
    {family : Owner.Family.Basic.OwnerFamily (Power.Gaussian.rootPolynomial 1 degree) degree.value}
    (selected : Power.Unit.Nonidentity degree family)
    (factor : {value : GeometricApproximation // value = selected.geometric})
    (prepared : Assignment.Preparation
      (Power.Isolation.isolationInput (Norm.Nonzero.nonzero_of_normSq_eq_one sourceUnit) degree atLeastTwo))
    (sourceProduct : {value : GeometricApproximation // value = sourceOutput.val.mul factor.val})
    (sourceSelection : prepared.RootSelection sourceProduct.val)
    (targetProduct : {value : GeometricApproximation // value = targetOutput.val.mul factor.val})
    (quarter : UnitCircuitQuarter) (position : Nat)
    (source_point : source = Point.unitCircuitPoint quarter degree atLeastTwo position)
    (target_point : target = Point.unitCircuitPoint quarter degree atLeastTwo (position + 1))
    (unit : Provenance.Power.PowerIdentity
      (Name.Coherent.CoherentNamed.ofApproximation factor.val.toApproximation) degree.value 1)
    (actionTrack : {value : WindingOneTrack
        (Power.Gaussian.rootPolynomial target degree)
        (RootRadius.Box.largeSquareBox (Power.Gaussian.rootPolynomial target degree)) //
      value = unitTransportedIsolatedTrack sourceUnit targetUnit degree atLeastTwo small
        (Power.Localization.ownerIndex sourceSelection)})
    (actionProgram : CoherentRoot.CertifiedName actionTrack.val)
    (actionOutput : {value : GeometricApproximation // value = actionProgram.geometric}) :
    NamedEquivalent targetProduct.val.toApproximation.toNamed actionProgram.value.name := by
  have paid : Norm.Basic.normSq (target - source) <
      Power.Unit.Radius.unitRobustRadius sourceUnit degree atLeastTwo ^ 2 / (512 * 128 * 4) := by
    cases source_point
    cases target_point
    rewrite [Norm.Bounds.normSq_sub_symm]
    exact Point.unitCircuitSubdivision_radius_sq quarter degree atLeastTwo position
  exact product_equivalent_of_paid source target sourceUnit targetUnit degree atLeastTwo small index
    sourceTrack source_eq sourceProgram sourceOutput targetTrack targetProgram targetOutput selected factor prepared
    sourceProduct sourceSelection targetProduct paid unit actionTrack actionProgram actionOutput

/-- The same saved product agrees with the transported selected owner across an original stationary unit join.

The exact source/target parameter equality pays the step with zero squared
displacement. The original small move, both actual root caches, saved
products and original RootSelection are retained without reindexing.
-/
public def stationary_product_equivalent
    (source target : Basic.Canonical)
    (sourceUnit : Norm.Basic.normSq source = 1) (targetUnit : Norm.Basic.normSq target = 1)
    (degree : Nat.Positive.RootDegree) (atLeastTwo : 2 ≤ degree.value)
    (small : UnitMoveSmall sourceUnit targetUnit degree atLeastTwo) (index : Fin degree.value)
    {sourceAmbient : Box}
    (sourceTrack : WindingOneTrack
      (Power.Gaussian.rootPolynomial source degree) sourceAmbient)
    (source_eq : sourceTrack.initial.box =
      Power.Unit.Box.unitRobustBox (Norm.Nonzero.nonzero_of_normSq_eq_one sourceUnit)
        sourceUnit degree atLeastTwo index)
    (sourceProgram : CoherentRoot.CertifiedName sourceTrack)
    (sourceOutput : {value : GeometricApproximation // value = sourceProgram.geometric})
    (targetTrack : {value : WindingOneTrack
        (Power.Gaussian.rootPolynomial target degree)
        (RootRadius.Box.largeSquareBox (Power.Gaussian.rootPolynomial target degree)) //
      value = unitTransportedIsolatedTrack sourceUnit targetUnit degree atLeastTwo small index})
    (targetProgram : CoherentRoot.CertifiedName targetTrack.val)
    (targetOutput : {value : GeometricApproximation // value = targetProgram.geometric})
    {family : Owner.Family.Basic.OwnerFamily (Power.Gaussian.rootPolynomial 1 degree) degree.value}
    (selected : Power.Unit.Nonidentity degree family)
    (factor : {value : GeometricApproximation // value = selected.geometric})
    (prepared : Assignment.Preparation
      (Power.Isolation.isolationInput (Norm.Nonzero.nonzero_of_normSq_eq_one sourceUnit) degree atLeastTwo))
    (sourceProduct : {value : GeometricApproximation // value = sourceOutput.val.mul factor.val})
    (sourceSelection : prepared.RootSelection sourceProduct.val)
    (targetProduct : {value : GeometricApproximation // value = targetOutput.val.mul factor.val})
    (same : source = target)
    (unit : Provenance.Power.PowerIdentity
      (Name.Coherent.CoherentNamed.ofApproximation factor.val.toApproximation) degree.value 1)
    (actionTrack : {value : WindingOneTrack
        (Power.Gaussian.rootPolynomial target degree)
        (RootRadius.Box.largeSquareBox (Power.Gaussian.rootPolynomial target degree)) //
      value = unitTransportedIsolatedTrack sourceUnit targetUnit degree atLeastTwo small
        (Power.Localization.ownerIndex sourceSelection)})
    (actionProgram : CoherentRoot.CertifiedName actionTrack.val)
    (actionOutput : {value : GeometricApproximation // value = actionProgram.geometric}) :
    NamedEquivalent targetProduct.val.toApproximation.toNamed actionProgram.value.name := by
  have difference : target - source = 0 :=
    (congrArg (fun value => target - value) same).trans (Basic.sub_self target)
  have zero : Norm.Basic.normSq (target - source) = 0 :=
    (congrArg Norm.Basic.normSq difference).trans Norm.Basic.normSq_zero
  have radiusPositive := Power.Unit.Radius.unitRobustRadius_pos sourceUnit degree atLeastTwo
  have denominatorPositive : (0 : Fraction.Rational) < 512 * 128 * 4 :=
    Order.Arithmetic.mul_pos_direct
      (Order.Arithmetic.mul_pos_direct
        (Fraction.Cast.Order.natCast_pos_direct (n := 512) (by decide))
        (Fraction.Cast.Order.natCast_pos_direct (n := 128) (by decide))) (by decide)
  have paid : Norm.Basic.normSq (target - source) <
      Power.Unit.Radius.unitRobustRadius sourceUnit degree atLeastTwo ^ 2 / (512 * 128 * 4) :=
    zero.trans_lt (Fraction.Order.Field.div_pos_direct
      (Order.Arithmetic.pow_pos_direct radiusPositive 2) denominatorPositive)
  exact product_equivalent_of_paid source target sourceUnit targetUnit degree atLeastTwo small index
    sourceTrack source_eq sourceProgram sourceOutput targetTrack targetProgram targetOutput selected factor prepared
    sourceProduct sourceSelection targetProduct paid unit actionTrack actionProgram actionOutput

/-- The same target product selects the owner retained by the legacy transport of its selected source owner.

The supplied owner is the existing target-partition OwnerSelection of the
actual transported track. Product entry and the two original power equations
construct the operational agreement internally. The original owner selection
then identifies the target index, without a caller commutation or action law.
-/
public theorem circuit_product_ownerIndex
    (source target : Basic.Canonical)
    (sourceUnit : Norm.Basic.normSq source = 1) (targetUnit : Norm.Basic.normSq target = 1)
    (degree : Nat.Positive.RootDegree) (atLeastTwo : 2 ≤ degree.value)
    (small : UnitMoveSmall sourceUnit targetUnit degree atLeastTwo) (index : Fin degree.value)
    {sourceAmbient : Box}
    (sourceTrack : WindingOneTrack
      (Power.Gaussian.rootPolynomial source degree) sourceAmbient)
    (source_eq : sourceTrack.initial.box =
      Power.Unit.Box.unitRobustBox (Norm.Nonzero.nonzero_of_normSq_eq_one sourceUnit)
        sourceUnit degree atLeastTwo index)
    (sourceProgram : CoherentRoot.CertifiedName sourceTrack)
    (sourceOutput : {value : GeometricApproximation // value = sourceProgram.geometric})
    (targetTrack : {value : WindingOneTrack
        (Power.Gaussian.rootPolynomial target degree)
        (RootRadius.Box.largeSquareBox (Power.Gaussian.rootPolynomial target degree)) //
      value = unitTransportedIsolatedTrack sourceUnit targetUnit degree atLeastTwo small index})
    (targetProgram : CoherentRoot.CertifiedName targetTrack.val)
    (targetOutput : {value : GeometricApproximation // value = targetProgram.geometric})
    {family : Owner.Family.Basic.OwnerFamily (Power.Gaussian.rootPolynomial 1 degree) degree.value}
    (selected : Power.Unit.Nonidentity degree family)
    (factor : {value : GeometricApproximation // value = selected.geometric})
    (prepared : Assignment.Preparation
      (Power.Isolation.isolationInput (Norm.Nonzero.nonzero_of_normSq_eq_one sourceUnit) degree atLeastTwo))
    (sourceProduct : {value : GeometricApproximation // value = sourceOutput.val.mul factor.val})
    (sourceSelection : prepared.RootSelection sourceProduct.val)
    (targetProduct : {value : GeometricApproximation // value = targetOutput.val.mul factor.val})
    (quarter : UnitCircuitQuarter) (position : Nat)
    (source_point : source = Point.unitCircuitPoint quarter degree atLeastTwo position)
    (target_point : target = Point.unitCircuitPoint quarter degree atLeastTwo (position + 1))
    (unit : Provenance.Power.PowerIdentity
      (Name.Coherent.CoherentNamed.ofApproximation factor.val.toApproximation) degree.value 1)
    (actionTrack : {value : WindingOneTrack
        (Power.Gaussian.rootPolynomial target degree)
        (RootRadius.Box.largeSquareBox (Power.Gaussian.rootPolynomial target degree)) //
      value = unitTransportedIsolatedTrack sourceUnit targetUnit degree atLeastTwo small
        (Power.Localization.ownerIndex sourceSelection)})
    (actionProgram : CoherentRoot.CertifiedName actionTrack.val)
    (actionOutput : {value : GeometricApproximation // value = actionProgram.geometric})
    (targetPrepared : Assignment.Preparation
      (Power.Isolation.isolationInput (Norm.Nonzero.nonzero_of_normSq_eq_one targetUnit) degree atLeastTwo))
    (targetSelection : targetPrepared.RootSelection targetProduct.val)
    (actionOwner : Exact.Ownership.Basic.OwnerSelection
      (Power.Isolation.isolationResult (Norm.Nonzero.nonzero_of_normSq_eq_one targetUnit)
        degree atLeastTwo).boxes.isolation actionTrack.val) :
    Power.Localization.ownerIndex targetSelection =
      Fin.cast ((Power.Isolation.isolationResult (Norm.Nonzero.nonzero_of_normSq_eq_one targetUnit)
        degree atLeastTwo).boxes.isolation.tracks_length.trans (Power.Gaussian.rootPolynomial_degree target degree))
        actionOwner.owner := by
  let same := circuit_product_equivalent source target sourceUnit targetUnit degree atLeastTwo small index
    sourceTrack source_eq
    sourceProgram sourceOutput targetTrack targetProgram targetOutput selected factor prepared sourceProduct
    sourceSelection targetProduct quarter position source_point target_point unit actionTrack actionProgram actionOutput
  have sameTrack : NamedEquivalent targetProduct.val.toApproximation.toNamed
      (CoherentRoot.named actionTrack.val).name :=
    Eq.mp (congrArg (fun value : Name.Coherent.CoherentNamed =>
      NamedEquivalent targetProduct.val.toApproximation.toNamed value.name) actionProgram.value_eq) same
  let output := (Power.Isolation.isolationResult (Norm.Nonzero.nonzero_of_normSq_eq_one targetUnit)
    degree atLeastTwo).boxes.isolation
  let originalIndex := Fin.cast (output.tracks_length.trans (Power.Gaussian.rootPolynomial_degree target degree))
    actionOwner.owner
  have ownerTrackReadback : output.tracks.get actionOwner.owner =
      Power.Isolation.Track.isolatedTrack (Norm.Nonzero.nonzero_of_normSq_eq_one targetUnit)
        degree atLeastTwo originalIndex := by
    change output.tracks.get actionOwner.owner = output.tracks.get _
    apply congrArg (fun owner => output.tracks.get owner)
    apply Fin.ext
    rfl
  let ownerAgreement := actionOwner.namedEquivalent
    (Power.Isolation.isolationInput (Norm.Nonzero.nonzero_of_normSq_eq_one targetUnit) degree atLeastTwo)
    targetPrepared.elimination (.canonical targetPrepared.elimination)
  have canonical : NamedEquivalent targetProduct.val.toApproximation.toNamed
      (CoherentRoot.named (Power.Isolation.Track.isolatedTrack
        (Norm.Nonzero.nonzero_of_normSq_eq_one targetUnit) degree atLeastTwo originalIndex)).name :=
    Eq.mp (congrArg (fun track => NamedEquivalent targetProduct.val.toApproximation.toNamed
      (CoherentRoot.named track).name) ownerTrackReadback) (sameTrack.trans ownerAgreement)
  exact Power.Localization.ownerIndex_eq_of_named_equivalent targetSelection originalIndex canonical

end Purelib.RootIsolation.Progressive.Power.Unit.Move.Track
