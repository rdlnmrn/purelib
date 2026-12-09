module

public import Purelib.Integration.Polynomial.Gaussian.Pullback.Signed.Observation.Payment
public import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.EndpointWord.Increment.Payment
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # The signed primitive increment across an original dyadic endpoint word -/

namespace Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.EndpointWord

open Purelib.Approximation.Rational.Geometric.Search (Selection)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic (add_le_add_direct)
open Purelib.Geometry.Rational (Box)
open Purelib.Integration.Polynomial.Gaussian.Cell.Primitive
  (signedStepQuartic signedStepResidual signed_pullback_increment_le_of_observed_step
    prepareSignedStepObservationError)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)

variable {qPolynomial xPolynomial : CoefficientPolynomial} {qBox xBox : Box}

/-- Pay the observed signed primitive residual from the same dyadic word's squared count allowance. -/
public def prepareSignedObservationError
    (reciprocal : DensePrimitive qPolynomial qBox) (ordinary : DensePrimitive xPolynomial xBox)
    (coefficientBound chordFactor : Rational) (depth : Nat)
    (target : Rational) (positive : 0 < target) :
    {error : Rational // 0 < error ∧ 0 < error / 8 ∧
      signedStepResidual reciprocal ordinary 0 coefficientBound chordFactor (8 * error ^ 2) (8 * (error / 8)) ≤
        incrementObservationAllowance depth target} :=
  prepareSignedStepObservationError reciprocal ordinary coefficientBound chordFactor
    (incrementObservationAllowance depth target) (incrementObservationAllowance_positive depth positive)

/-- Regroup the signed primitive difference at the same four original readings. -/
private theorem difference_read (q₀ q₁ x₀ x₁ : Canonical) :
    (x₁ - q₁) - (x₀ - q₀) = (q₀ - q₁) + (x₁ - x₀) := by ring1

set_option cleanup.letToHave false in
/-- Sum the measured opposing increments over the same retained ordered endpoint word.

Each coefficient reading is at the actual right endpoint. Both
primitive remainders keep the original model stages through their
primitive values. The dyadic depth pays the fourth-order term,
and the additive reading error is paid at the original squared count.
-/
public theorem signedPrimitiveIncrement_lt {left right : Endpoint}
    (reciprocal : DensePrimitive qPolynomial qBox) (ordinary : DensePrimitive xPolynomial xBox)
    {sourceScale targetScale chordFactor sourceResidual chordResidual coefficientBound target : Rational}
    {initialDepth : Nat}
    (payment : Selection (signedStepQuartic reciprocal ordinary sourceScale targetScale chordFactor *
      ((right.parameter - left.parameter) ^ 2) ^ 2) initialDepth (target / 2))
    (word : EndpointWord payment.stage left right)
    (q x tangent : Fin word.val.length → Canonical)
    (qInside : ∀ vertex, qBox.Contains (q vertex))
    (xInside : ∀ vertex, xBox.Contains (x vertex))
    (chordNonnegative : 0 ≤ chordFactor)
    (sourceMovement : ∀ index : Fin (dyadicEdges payment.stage left right).length,
      let edge := (dyadicEdges payment.stage left right).get index
      let width := edge.right.parameter - edge.left.parameter
      normSq (q (word.leftIndex index) - q (word.rightIndex index)) ≤ sourceScale * width ^ 2 + sourceResidual)
    (targetMovement : ∀ index : Fin (dyadicEdges payment.stage left right).length,
      let edge := (dyadicEdges payment.stage left right).get index
      let width := edge.right.parameter - edge.left.parameter
      normSq (x (word.leftIndex index) - x (word.rightIndex index)) ≤ targetScale * width ^ 2)
    (chord : ∀ index : Fin (dyadicEdges payment.stage left right).length,
      let first := word.leftIndex index
      let last := word.rightIndex index
      normSq (x first - x last - tangent last * (q first - q last)) ≤
        chordFactor * normSq (q first - q last) ^ 2 + chordResidual)
    (coefficient : ∀ index : Fin (dyadicEdges payment.stage left right).length,
      let last := word.rightIndex index
      normSq (qPolynomial.eval (q last) - xPolynomial.eval (x last) * tangent last) ≤ coefficientBound)
    (residual : signedStepResidual reciprocal ordinary 0 coefficientBound chordFactor sourceResidual chordResidual ≤
      incrementObservationAllowance payment.stage target) :
    let value (index : Fin word.val.length) := ordinary.value.eval (x index) - reciprocal.value.eval (q index)
    normSq (value word.last - value word.first) <
      (4 * coefficientBound * sourceScale) * (right.parameter - left.parameter) ^ 2 + target := by
  intro value
  apply increment_lt_of_paid_edges payment word value (4 * coefficientBound * sourceScale)
  intro index edge square
  let first := word.leftIndex index
  let last := word.rightIndex index
  let width := edge.right.parameter - edge.left.parameter
  let reading := qPolynomial.eval (q last)
  have zeroWidth : normSq (reading - reading) ≤ (0 : Rational) :=
    (congrArg normSq (Purelib.Data.Gaussian.Basic.sub_self _)).trans_le
      (Purelib.Data.Gaussian.Norm.Basic.normSq_zero.trans_le
        (Purelib.Data.Rat.Fraction.Order.Basic.le_refl 0))
  have measured := signed_pullback_increment_le_of_observed_step reciprocal ordinary
    (sourceStart := q last) (sourceStop := q first) (targetStart := x first) (targetStop := x last)
    (tangent := tangent last) (reading := reading) (qInside last) (qInside first) (xInside first) (xInside last)
    (widthError := 0) (coefficientBound := coefficientBound) (sourceScale := sourceScale)
    (targetScale := targetScale) (chordFactor := chordFactor) (sourceResidual := sourceResidual)
    (chordResidual := chordResidual) (step := width)
    zeroWidth (coefficient index) chordNonnegative (chord index) (sourceMovement index) (targetMovement index)
  have values :
      value last - value first =
        (reciprocal.value.eval (q first) - reciprocal.value.eval (q last)) +
          (ordinary.value.eval (x last) - ordinary.value.eval (x first)) :=
    difference_read (reciprocal.value.eval (q first)) (reciprocal.value.eval (q last))
      (ordinary.value.eval (x first)) (ordinary.value.eval (x last))
  have linear : 4 * (0 + coefficientBound) * sourceScale = 4 * coefficientBound * sourceScale := by ring1
  let spatial (factor : Rational) := factor * square +
    signedStepQuartic reciprocal ordinary sourceScale targetScale chordFactor * square ^ 2
  let charge := signedStepResidual reciprocal ordinary 0 coefficientBound chordFactor sourceResidual chordResidual
  have fixed : normSq (value last - value first) ≤ spatial (4 * coefficientBound * sourceScale) + charge :=
    (congrArg normSq values).trans_le
      (measured.trans_eq (congrArg (fun factor => spatial factor + charge) linear))
  exact fixed.trans (add_le_add_direct (Purelib.Data.Rat.Fraction.Order.Basic.le_refl _) residual)

end Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.EndpointWord
