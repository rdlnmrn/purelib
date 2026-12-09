module

public import Purelib.RootIsolation.Track.Inverse
public import Purelib.RootIsolation.Owner.Local.Fibre.Derivative
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Gaussian.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Data.Rat.Fraction

/-!
# Quantitative inverse estimates for retained coordinate samples

Both inverse coordinates belong to the same original small branch occurrence.
Their stored input samples and translated-fibre residual allowances control
movement in the original polynomial's target coordinate. Derivative preparation
computes a finite sampling floor; inverse jets consume the same cached readings
and the original neighborhood's retained Taylor coefficient.
-/

public section

namespace Purelib.RootIsolation.Track.Inverse.Neighborhood

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.Geometry.Rational
open Purelib.RootIsolation
open Purelib.RootIsolation.Owner.Local.Fibre.Neighborhood
open Purelib.Riemann.RootContinuation

variable {polynomial : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial} {ambient : Box}
  {track : Basic.WindingOneTrack polynomial ambient}
  {separation : Dense.Gaussian.Derivative.Separation.Basic.Certificate polynomial ambient}
  {neighborhood : Neighborhood track separation}
  {firstTarget secondTarget : Gaussian.Basic.Canonical}
  {firstInside : neighborhood.fibre.box.Contains firstTarget}
  {secondInside : neighborhood.fibre.box.Contains secondTarget}

/-- The original translated-fibre residual allowance for one retained inverse-coordinate sample. -/
@[expose] def residualAllowance {target : Gaussian.Basic.Canonical}
    {inside : neighborhood.fibre.box.Contains target}
    (coordinate : Coordinate neighborhood.fibre target inside) (index : Nat) :
    Fraction.Rational :=
  quarterRadius
    (CoherentRoot.residualScale (Dense.Gaussian.Fibre.polynomial polynomial target) neighborhood.state.box
      coordinate.source) index

/-- Original polynomial-value displacement is bounded by target displacement and both retained sample residuals. -/
theorem sample_value_difference_le
    (first : Coordinate neighborhood.fibre firstTarget firstInside)
    (second : Coordinate neighborhood.fibre secondTarget secondInside)
    (firstIndex secondIndex : Nat) :
    Gaussian.Norm.Basic.normSq
        (polynomial.eval (first.input.sample firstIndex) - polynomial.eval (second.input.sample secondIndex)) ≤
      4 * (Gaussian.Norm.Basic.normSq (firstTarget - secondTarget) +
        residualAllowance first firstIndex + residualAllowance second secondIndex) := by
  let firstValue := polynomial.eval (first.input.sample firstIndex)
  let secondValue := polynomial.eval (second.input.sample secondIndex)
  let difference := Gaussian.Norm.Basic.normSq (firstTarget - secondTarget)
  let residuals := residualAllowance first firstIndex + residualAllowance second secondIndex
  have identity : firstValue - secondValue =
      (firstTarget - secondTarget) + ((firstValue - firstTarget) - (secondValue - secondTarget)) := by ring1
  have residualBound : Gaussian.Norm.Basic.normSq
      ((firstValue - firstTarget) - (secondValue - secondTarget)) ≤ 2 * residuals :=
    (Gaussian.Norm.Bounds.normSq_sub_le_two _ _).trans
      (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Order.Arithmetic.add_le_add_direct
          (Coordinate.input_residual first firstIndex)
          (Coordinate.input_residual second secondIndex)) (by decide))
  calc
    Gaussian.Norm.Basic.normSq (firstValue - secondValue) =
        Gaussian.Norm.Basic.normSq
          ((firstTarget - secondTarget) + ((firstValue - firstTarget) - (secondValue - secondTarget))) := by
      rw [identity]
    _ ≤ 2 * (difference + Gaussian.Norm.Basic.normSq
        ((firstValue - firstTarget) - (secondValue - secondTarget))) :=
      Gaussian.Norm.Bounds.normSq_add_le_two _ _
    _ ≤ 2 * (difference + 2 * residuals) :=
      Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Order.Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl difference) residualBound)
        (by decide)
    _ = 2 * difference + 4 * residuals := by ring1
    _ ≤ 4 * difference + 4 * residuals :=
      Order.Arithmetic.add_le_add_direct
        (Order.Arithmetic.mul_le_mul_of_nonneg_right_direct (by decide)
          (Gaussian.Norm.Basic.normSq_nonneg _)) (Fraction.Order.Basic.le_refl _)
    _ = 4 * (Gaussian.Norm.Basic.normSq (firstTarget - secondTarget) +
        residualAllowance first firstIndex + residualAllowance second secondIndex) := by
      unfold difference residuals
      ring1

/-- Actual cached inverse samples have a uniform movement bound in their original target coordinate.

The second sample pays its computed derivative floor. Both original sample
residuals are retained in the bound, allowing later finite requests to refine
them without substituting exact roots or recomputing the coordinate programs.
-/
theorem sample_inverse_bound
    (first : Coordinate neighborhood.fibre firstTarget firstInside)
    (second : Coordinate neighborhood.fibre secondTarget secondInside)
    (firstIndex secondStart : Nat) :
    Gaussian.Norm.Basic.normSq
        (first.input.sample firstIndex - second.input.sample (second.derivativeIndex secondStart)) ≤
      16 * (Gaussian.Norm.Basic.normSq (firstTarget - secondTarget) + residualAllowance first firstIndex +
        residualAllowance second (second.derivativeIndex secondStart)) / separation.margin := by
  have diagonal : neighborhood.state.box.diagonalSq ≤
      separation.margin / (4 * Dense.Gaussian.Bounds.Box.Taylor.denseTaylorRemainderBound polynomial ambient) := by
    rw [← neighborhood.remainder_eq]
    exact neighborhood.diagonal
  have movement := Dense.Gaussian.Bounds.Box.Inverse.normSq_sub_le polynomial neighborhood.state.refinesAmbient
    separation.margin_pos diagonal (first.input_inside firstIndex)
    (second.input_inside (second.derivativeIndex secondStart))
    (Coordinate.input_derivative_lower second secondStart)
  have values := sample_value_difference_le first second firstIndex (second.derivativeIndex secondStart)
  have scaled := Order.Arithmetic.mul_le_mul_of_nonneg_right_direct
    (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct values (show (0 : Fraction.Rational) ≤ 4 by decide))
    (Fraction.Order.Field.inv_pos_direct separation.margin_pos).le
  calc
    _ ≤ 4 * Gaussian.Norm.Basic.normSq
        (polynomial.eval (first.input.sample firstIndex) -
          polynomial.eval (second.input.sample (second.derivativeIndex secondStart))) / separation.margin := movement
    _ ≤ 4 * (4 * (Gaussian.Norm.Basic.normSq (firstTarget - secondTarget) + residualAllowance first firstIndex +
        residualAllowance second (second.derivativeIndex secondStart))) / separation.margin := scaled
    _ = 16 * (Gaussian.Norm.Basic.normSq (firstTarget - secondTarget) + residualAllowance first firstIndex +
        residualAllowance second (second.derivativeIndex secondStart)) / separation.margin := by
      rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
      ring1

/-- Build the uniform polynomial inverse jet from the same actual cached coordinate samples.

The base index pays the second coordinate's computed derivative floor.
The displayed output and base are the two retained samples, and the factor
consumes the original neighborhood's cached ambient Taylor coefficient.
-/
@[expose] def sampleJet
    (first : Coordinate neighborhood.fibre firstTarget firstInside)
    (second : Coordinate neighborhood.fibre secondTarget secondInside)
    (firstIndex secondStart : Nat) :
    Calculus.Jet.Quadratic.Basic.Certificate
      (polynomial.eval (first.input.sample firstIndex) -
        polynomial.eval (second.input.sample (second.derivativeIndex secondStart))) :=
  let firstValue := first.input.sample firstIndex
  let secondValue := second.input.sample (second.derivativeIndex secondStart)
  Dense.Gaussian.Bounds.Box.Inverse.inverseJet polynomial neighborhood.state.refinesAmbient separation.margin_pos
    neighborhood.remainder neighborhood.remainder_eq neighborhood.diagonal
    (show neighborhood.state.box.Contains firstValue from first.input_inside firstIndex)
    (show neighborhood.state.box.Contains secondValue from second.input_inside _)
    (Coordinate.input_derivative_lower second secondStart)

/-- Actual cached inverse-sample jets retain the same original point-independent quadratic factor. -/
theorem sampleJet_factor
    (first : Coordinate neighborhood.fibre firstTarget firstInside)
    (second : Coordinate neighborhood.fibre secondTarget secondInside)
    (firstIndex secondStart : Nat) :
    (sampleJet first second firstIndex secondStart).factor =
      16 * neighborhood.remainder / separation.margin ^ 3 := rfl

/-- The actual target-coordinate first-order error has a uniform quadratic bound and both finite residual payments.

The retained samples and reciprocal of the actual derivative determine the
displayed error. Its bound separates the quadratic target-displacement term
from the two original translated-fibre residual allowances; neither allowance
is discarded by treating a finite reading as an exact inverse value.
-/
theorem sample_inverse_remainder_le
    (first : Coordinate neighborhood.fibre firstTarget firstInside)
    (second : Coordinate neighborhood.fibre secondTarget secondInside)
    (firstIndex secondStart : Nat) :
    Gaussian.Norm.Basic.normSq
        (first.input.sample firstIndex - second.input.sample (second.derivativeIndex secondStart) -
          (firstTarget - secondTarget) /
            (Dense.Gaussian.GCD.derivative polynomial).eval
              (second.input.sample (second.derivativeIndex secondStart))) ≤
      32 * (16 * neighborhood.remainder / separation.margin ^ 3) *
          (Gaussian.Norm.Basic.normSq (firstTarget - secondTarget) + residualAllowance first firstIndex +
            residualAllowance second (second.derivativeIndex secondStart)) ^ 2 +
        4 * (residualAllowance first firstIndex +
          residualAllowance second (second.derivativeIndex secondStart)) / separation.margin := by
  let firstValue := first.input.sample firstIndex
  let secondIndex := second.derivativeIndex secondStart
  let secondValue := second.input.sample secondIndex
  let slope := (Dense.Gaussian.GCD.derivative polynomial).eval secondValue
  let valueDifference := polynomial.eval firstValue - polynomial.eval secondValue
  let targetDifference := firstTarget - secondTarget
  let residual := valueDifference - targetDifference
  let residuals := residualAllowance first firstIndex + residualAllowance second secondIndex
  let total := Gaussian.Norm.Basic.normSq targetDifference + residuals
  let factor := 16 * neighborhood.remainder / separation.margin ^ 3
  let jet := sampleJet first second firstIndex secondStart
  have jetBound := jet.remainder_le
  change Gaussian.Basic.Canonical.normSq (firstValue - secondValue - valueDifference / slope) ≤
    factor * Gaussian.Basic.Canonical.normSq valueDifference ^ 2 at jetBound
  rw [← Gaussian.Norm.Basic.normSq_eq_canonical (firstValue - secondValue - valueDifference / slope),
    ← Gaussian.Norm.Basic.normSq_eq_canonical valueDifference] at jetBound
  have values : Gaussian.Norm.Basic.normSq valueDifference ≤ 4 * total := by
    have bound := sample_value_difference_le first second firstIndex secondIndex
    exact bound.trans_eq (by unfold total residuals; ring1)
  have squared := Order.Arithmetic.pow_le_pow_direct (Gaussian.Norm.Basic.normSq_nonneg _) values 2
  have scaled := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct squared jet.factor_nonneg
  change factor * Gaussian.Norm.Basic.normSq valueDifference ^ 2 ≤ factor * (4 * total) ^ 2 at scaled
  have jetEstimate : Gaussian.Norm.Basic.normSq (firstValue - secondValue - valueDifference / slope) ≤
      16 * factor * total ^ 2 := (jetBound.trans scaled).trans_eq (by ring1)
  have lower : separation.margin ≤ Gaussian.Norm.Basic.normSq slope :=
    Coordinate.input_derivative_lower second secondStart
  have slopePositive := separation.margin_pos.trans_le lower
  have slopeNonzero : slope ≠ 0 := by
    intro zero
    rw [zero, Gaussian.Norm.Basic.normSq_zero] at slopePositive
    exact (by decide : ¬ (0 : Fraction.Rational) < 0) slopePositive
  have residualIdentity : residual =
      (polynomial.eval firstValue - firstTarget) - (polynomial.eval secondValue - secondTarget) := by
    unfold residual valueDifference targetDifference
    ring1
  have residualBound : Gaussian.Norm.Basic.normSq residual ≤ 2 * residuals := by
    rw [residualIdentity]
    exact (Gaussian.Norm.Bounds.normSq_sub_le_two _ _).trans
      (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Order.Arithmetic.add_le_add_direct
          (Coordinate.input_residual first firstIndex)
          (Coordinate.input_residual second secondIndex)) (by decide))
  have residualEstimate : Gaussian.Norm.Basic.normSq (residual / slope) ≤
      2 * residuals / separation.margin := by
    rw [Gaussian.Field.normSq_div _ _ slopeNonzero]
    calc
      Gaussian.Norm.Basic.normSq residual * (Gaussian.Norm.Basic.normSq slope)⁻¹ =
          Gaussian.Norm.Basic.normSq residual / Gaussian.Norm.Basic.normSq slope :=
        (Fraction.Field.div_eq_mul_inv_direct _ _).symm
      _ ≤ Gaussian.Norm.Basic.normSq residual / separation.margin :=
        Fraction.Order.Field.div_le_div_of_nonneg_left_direct
          (Gaussian.Norm.Basic.normSq_nonneg _) separation.margin_pos lower
      _ ≤ 2 * residuals / separation.margin :=
        Order.Arithmetic.mul_le_mul_of_nonneg_right_direct residualBound
          (Fraction.Order.Field.inv_pos_direct separation.margin_pos).le
  have identity : firstValue - secondValue - targetDifference / slope =
      (firstValue - secondValue - valueDifference / slope) + residual / slope := by
    change firstValue - secondValue - targetDifference * slope⁻¹ =
      (firstValue - secondValue - valueDifference * slope⁻¹) + residual * slope⁻¹
    unfold residual
    ring1
  calc
    _ = Gaussian.Norm.Basic.normSq
        ((firstValue - secondValue - valueDifference / slope) + residual / slope) := by rw [identity]
    _ ≤ 2 * (Gaussian.Norm.Basic.normSq (firstValue - secondValue - valueDifference / slope) +
        Gaussian.Norm.Basic.normSq (residual / slope)) := Gaussian.Norm.Bounds.normSq_add_le_two _ _
    _ ≤ 2 * (16 * factor * total ^ 2 + 2 * residuals / separation.margin) :=
      Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Order.Arithmetic.add_le_add_direct jetEstimate residualEstimate) (by decide)
    _ = 32 * factor * total ^ 2 + 4 * residuals / separation.margin := by
      rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
      ring1
    _ = _ := by unfold factor total residuals; ring1

end Purelib.RootIsolation.Track.Inverse.Neighborhood
