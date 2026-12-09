module

public import Purelib.Polynomial.Dense.Gaussian.Bounds.Box.Taylor
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Power
import Purelib.Polynomial.Dense.Gaussian.Substitution.Composition
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Inverse refinement with a fixed derivative on a small box -/

namespace Purelib.Polynomial.Dense.Gaussian.Bounds.Box.Inverse

open Purelib.Data
open Gaussian.Basic (Canonical)
open Gaussian.Norm.Basic (normSq normSq_nonneg normSq_mul)
open Rat.Fraction (Rational)
open Rat.Fraction.Order
open Purelib.Geometry.Rational (Box)
open Dense.Basic (DensePolynomial)
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Dense.Gaussian.Substitution.Composition (compose eval_compose)

/-- Move a finite inverse estimate by its target residual times the retained inverse slope. -/
private def fixedSlopeStep (polynomial : CoefficientPolynomial) (inverseSlope target current : Canonical) :
    Canonical :=
  current + (target - polynomial.eval current) * inverseSlope

/-- The same fixed slope contracts the two inverse updates on a sufficiently small source box.

Both readings and the derivative anchor belong to this box. The original
ambient Taylor coefficient pays variation at the two readings and at the
anchor. The estimate compares updates at the same target.
-/
private theorem fixedSlopeStep_gap_le (polynomial : CoefficientPolynomial) {ambient small : Box}
    (refines : small.Refines ambient) {anchor first last : Canonical}
    (anchorInside : small.Contains anchor) (firstInside : small.Contains first) (lastInside : small.Contains last)
    {margin : Rational} (positive : 0 < margin)
    (slopeLower : margin ≤ normSq ((GCD.derivative polynomial).eval anchor))
    (target : Canonical) :
    normSq (fixedSlopeStep polynomial ((GCD.derivative polynomial).eval anchor)⁻¹ target first -
      fixedSlopeStep polynomial ((GCD.derivative polynomial).eval anchor)⁻¹ target last) ≤
      (10 * Taylor.denseTaylorRemainderBound polynomial ambient * small.diagonalSq / margin) *
        normSq (first - last) := by
  let slope := (GCD.derivative polynomial).eval anchor
  let localSlope := (GCD.derivative polynomial).eval last
  let movement := first - last
  let distance := normSq movement
  let coefficient := Taylor.denseTaylorRemainderBound polynomial ambient
  let remainder := polynomial.eval first - polynomial.eval last - localSlope * movement
  let discrepancy := (slope - localSlope) * movement
  have slopePositive : 0 < normSq slope := positive.trans_le slopeLower
  have slopeNonzero : slope ≠ 0 := by
    intro zero
    rw [zero, Gaussian.Norm.Basic.normSq_zero] at slopePositive
    exact (by decide : ¬ (0 : Rational) < 0) slopePositive
  have remainderBound : normSq remainder ≤ coefficient * distance ^ 2 :=
    Taylor.normSq_dense_taylor_remainder_le_denseTaylorRemainderBound polynomial
      (refines.contains firstInside) (refines.contains lastInside)
  have distanceBound : distance ≤ small.diagonalSq := small.normSq_sub_le_diagonalSq firstInside lastInside
  have distanceNonnegative : 0 ≤ distance := normSq_nonneg _
  have coefficientNonnegative : 0 ≤ coefficient := (Taylor.denseTaylorRemainderBound_pos polynomial ambient).le
  have remainderSmall : normSq remainder ≤ coefficient * small.diagonalSq * distance := by
    apply remainderBound.trans
    rw [pow_two, ← Rat.Fraction.Field.mul_assoc]
    exact Arithmetic.mul_le_mul_of_nonneg_right_direct
      (Arithmetic.mul_le_mul_of_nonneg_left_direct distanceBound coefficientNonnegative) distanceNonnegative
  have slopeDifference := Taylor.normSq_derivative_sub_le_four_mul_taylor polynomial
    (refines.contains anchorInside) (refines.contains lastInside)
  have discrepancyBound : normSq discrepancy ≤ 4 * coefficient * small.diagonalSq * distance := by
    change normSq ((slope - localSlope) * movement) ≤ _
    rw [normSq_mul]
    exact Arithmetic.mul_le_mul_of_nonneg_right_direct
      (slopeDifference.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct
        (small.normSq_sub_le_diagonalSq anchorInside lastInside)
        (Arithmetic.mul_nonneg_direct (by decide) coefficientNonnegative))) distanceNonnegative
  have residualBound : normSq (discrepancy - remainder) ≤ 10 * coefficient * small.diagonalSq * distance := by
    calc
      _ ≤ 2 * (normSq discrepancy + normSq remainder) := Gaussian.Norm.Bounds.normSq_sub_le_two _ _
      _ ≤ 2 * (4 * coefficient * small.diagonalSq * distance + coefficient * small.diagonalSq * distance) :=
        Arithmetic.mul_le_mul_of_nonneg_left_direct
          (Arithmetic.add_le_add_direct discrepancyBound remainderSmall) (by decide)
      _ = _ := by ring1
  have cancelled : movement * (slope * slope⁻¹) = movement := by
    rw [Gaussian.Basic.Canonical.mul_inv_cancel slope slopeNonzero, Gaussian.Basic.mul_one]
  have identity : fixedSlopeStep polynomial slope⁻¹ target first - fixedSlopeStep polynomial slope⁻¹ target last =
      (discrepancy - remainder) / slope := by
    change (first + (target - polynomial.eval first) * slope⁻¹) -
      (last + (target - polynomial.eval last) * slope⁻¹) = (discrepancy - remainder) * slope⁻¹
    calc
      _ = movement + (polynomial.eval last - polynomial.eval first) * slope⁻¹ := by unfold movement; ring1
      _ = movement * (slope * slope⁻¹) + (polynomial.eval last - polynomial.eval first) * slope⁻¹ := by
        rw [cancelled]
      _ = _ := by unfold discrepancy remainder; ring1
  rw [identity, Gaussian.Field.normSq_div _ _ slopeNonzero]
  calc
    _ ≤ (10 * coefficient * small.diagonalSq * distance) / normSq slope :=
      Arithmetic.mul_le_mul_of_nonneg_right_direct residualBound (Field.inv_pos_direct slopePositive).le
    _ ≤ (10 * coefficient * small.diagonalSq * distance) / margin :=
      Field.div_le_div_of_nonneg_left_direct ((normSq_nonneg _).trans residualBound) positive slopeLower
    _ = _ := by
      simp only [Rat.Fraction.Field.div_eq_mul_inv_direct]
      ring1

/-- Bound one fixed-slope update relative to a paid approximate root.

The current point, the paid root reading and the slope anchor lie in the
same original small box. The root’s own residual remains in the output
bound and is charged against the saved derivative margin.
-/
private theorem fixedSlopeStep_error_le (polynomial : CoefficientPolynomial) {ambient small : Box}
    (refines : small.Refines ambient) {anchor current root target : Canonical}
    (anchorInside : small.Contains anchor) (currentInside : small.Contains current) (rootInside : small.Contains root)
    {margin residual : Rational} (positive : 0 < margin)
    (slopeLower : margin ≤ normSq ((GCD.derivative polynomial).eval anchor))
    (contraction : 10 * Taylor.denseTaylorRemainderBound polynomial ambient * small.diagonalSq / margin ≤ 1 / 4)
    (rootResidual : normSq (target - polynomial.eval root) ≤ residual) :
    normSq (fixedSlopeStep polynomial ((GCD.derivative polynomial).eval anchor)⁻¹ target current - root) ≤
      (1 / 2) * normSq (current - root) + 2 * (residual / margin) := by
  let slope := (GCD.derivative polynomial).eval anchor
  let first := fixedSlopeStep polynomial slope⁻¹ target current
  let last := fixedSlopeStep polynomial slope⁻¹ target root
  have difference : first - root = (first - last) + ((target - polynomial.eval root) / slope) := by
    unfold last fixedSlopeStep
    change first - root =
      (first - (root + (target - polynomial.eval root) * slope⁻¹)) + (target - polynomial.eval root) * slope⁻¹
    ring1
  have contracted : normSq (first - last) ≤ (1 / 4) * normSq (current - root) :=
    (fixedSlopeStep_gap_le polynomial refines anchorInside currentInside rootInside positive slopeLower target).trans
      (Arithmetic.mul_le_mul_of_nonneg_right_direct contraction (normSq_nonneg _))
  have slopePositive : 0 < normSq slope := positive.trans_le slopeLower
  have slopeNonzero : slope ≠ 0 := by
    intro zero
    rw [zero, Gaussian.Norm.Basic.normSq_zero] at slopePositive
    exact (by decide : ¬ (0 : Rational) < 0) slopePositive
  have correction : normSq ((target - polynomial.eval root) / slope) ≤ residual / margin := by
    rw [Gaussian.Field.normSq_div _ _ slopeNonzero]
    calc
      _ ≤ residual / normSq slope :=
        Arithmetic.mul_le_mul_of_nonneg_right_direct rootResidual (Field.inv_pos_direct slopePositive).le
      _ ≤ residual / margin :=
        Field.div_le_div_of_nonneg_left_direct ((normSq_nonneg _).trans rootResidual) positive slopeLower
  calc
    normSq (first - root) = normSq ((first - last) + ((target - polynomial.eval root) / slope)) :=
      congrArg normSq difference
    _ ≤ 2 * (normSq (first - last) + normSq ((target - polynomial.eval root) / slope)) :=
      Gaussian.Norm.Bounds.normSq_add_le_two _ _
    _ ≤ 2 * ((1 / 4) * normSq (current - root) + residual / margin) :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct contracted correction) (by decide)
    _ = _ := by
      have half : 2 * (1 / 4 : Rational) = 1 / 2 := by decide +kernel
      rw [mul_add, ← Rat.Fraction.Field.mul_assoc, half]

/-- Iterate the same finite correction with one retained inverse slope and one target. -/
private def fixedSlopeSteps (polynomial : CoefficientPolynomial) (inverseSlope target start : Canonical) :
    Nat → Canonical
  | 0 => start
  | steps + 1 => fixedSlopeStep polynomial inverseSlope target
      (fixedSlopeSteps polynomial inverseSlope target start steps)

/-- Every finite iterate stays in the paid source box and approaches the original approximate root.

The whole rational disk about the given root reading lies in the original
small box, and its radius square pays four root residual allowances. Each
iteration spends half the preceding error bound; the original residual
and derivative margin supply the remaining term.
-/
private theorem fixedSlopeSteps_error_le (polynomial : CoefficientPolynomial) {ambient small : Box}
    (refines : small.Refines ambient) {anchor root target start : Canonical}
    (anchorInside : small.Contains anchor) (rootInside : small.Contains root)
    {margin residual radiusSq : Rational} (positive : 0 < margin)
    (slopeLower : margin ≤ normSq ((GCD.derivative polynomial).eval anchor))
    (contraction : 10 * Taylor.denseTaylorRemainderBound polynomial ambient * small.diagonalSq / margin ≤ 1 / 4)
    (rootResidual : normSq (target - polynomial.eval root) ≤ residual)
    (rootDiskInside : ∀ point, normSq (point - root) ≤ radiusSq → small.Contains point)
    (startBound : normSq (start - root) ≤ radiusSq) (diskPayment : 4 * (residual / margin) ≤ radiusSq)
    (steps : Nat) :
    let result := fixedSlopeSteps polynomial ((GCD.derivative polynomial).eval anchor)⁻¹ target start steps
    normSq (result - root) ≤ radiusSq ∧
      normSq (result - root) ≤ (1 / 2) ^ steps * radiusSq + 4 * (residual / margin) := by
  let slope := (GCD.derivative polynomial).eval anchor
  let error := residual / margin
  have errorNonnegative : 0 ≤ error := Field.div_nonneg_direct ((normSq_nonneg _).trans rootResidual) positive.le
  have additiveNonnegative : 0 ≤ 4 * error := Arithmetic.mul_nonneg_direct (by decide) errorNonnegative
  induction steps with
  | zero =>
    change normSq (start - root) ≤ radiusSq ∧ normSq (start - root) ≤ (1 / 2) ^ 0 * radiusSq + 4 * error
    rw [pow_zero, Rat.Fraction.Field.one_mul]
    have radiusBound : radiusSq + 0 ≤ radiusSq + 4 * error :=
      Arithmetic.add_le_add_direct (Basic.le_refl _) additiveNonnegative
    rw [add_zero] at radiusBound
    exact ⟨startBound, startBound.trans radiusBound⟩
  | succ steps previous =>
    let current := fixedSlopeSteps polynomial slope⁻¹ target start steps
    let next := fixedSlopeStep polynomial slope⁻¹ target current
    have nextBound : normSq (next - root) ≤ (1 / 2) * normSq (current - root) + 2 * error :=
      fixedSlopeStep_error_le polynomial refines anchorInside (rootDiskInside current previous.1) rootInside
        positive slopeLower contraction rootResidual
    have positiveHalf : 0 ≤ (1 / 2 : Rational) := by decide
    have secondPayment : 2 * error ≤ (1 / 2) * radiusSq := by
      have scaled := Arithmetic.mul_le_mul_of_nonneg_left_direct diskPayment positiveHalf
      have factor : (1 / 2 : Rational) * 4 = 2 := by decide +kernel
      rwa [← Rat.Fraction.Field.mul_assoc, factor] at scaled
    change normSq (next - root) ≤ radiusSq ∧
      normSq (next - root) ≤ (1 / 2) ^ (steps + 1) * radiusSq + 4 * error
    constructor
    · have halfAdd : (1 / 2 : Rational) + 1 / 2 = 1 := by decide +kernel
      exact nextBound.trans ((Arithmetic.add_le_add_direct
        (Arithmetic.mul_le_mul_of_nonneg_left_direct previous.1 positiveHalf) secondPayment).trans_eq (by
          rw [← add_mul, halfAdd, Rat.Fraction.Field.one_mul]))
    · refine nextBound.trans ((Arithmetic.add_le_add_direct
        (Arithmetic.mul_le_mul_of_nonneg_left_direct previous.2 positiveHalf) (Basic.le_refl _)).trans_eq ?_)
      change (1 / 2) * ((1 / 2) ^ steps * radiusSq + 4 * error) + 2 * error =
        (1 / 2) ^ (steps + 1) * radiusSq + 4 * error
      have scaled : (1 / 2) * (4 * error) = 2 * error := by
        rw [← Rat.Fraction.Field.mul_assoc, show (1 / 2 : Rational) * 4 = 2 by decide +kernel]
      rw [pow_succ, mul_add, scaled]
      ring1

/-- Compose the finite inverse iteration over an original polynomial target.

The derivative inverse and starting point remain fixed throughout the finite
coefficient computation. The target polynomial supplies the actual target
at every input without rerunning the iteration for each input separately.
-/
public def fixedSlopePolynomialSteps (polynomial target : CoefficientPolynomial) (inverseSlope start : Canonical) :
    Nat → CoefficientPolynomial
  | 0 => DensePolynomial.constant start
  | steps + 1 =>
    let current := fixedSlopePolynomialSteps polynomial target inverseSlope start steps
    current + (target - compose polynomial current).scale inverseSlope

/-- A polynomial iterate evaluates to the same finite update on the actual input target. -/
private theorem eval_fixedSlopePolynomialSteps (polynomial target : CoefficientPolynomial)
    (inverseSlope start point : Canonical) (steps : Nat) :
    (fixedSlopePolynomialSteps polynomial target inverseSlope start steps).eval point =
      fixedSlopeSteps polynomial inverseSlope (target.eval point) start steps := by
  induction steps with
  | zero => exact DensePolynomial.eval_constant _ _
  | succ steps previous =>
    let current := fixedSlopePolynomialSteps polynomial target inverseSlope start steps
    change (current + (target - compose polynomial current).scale inverseSlope).eval point =
      fixedSlopeStep polynomial inverseSlope (target.eval point)
        (fixedSlopeSteps polynomial inverseSlope (target.eval point) start steps)
    rw [DensePolynomial.eval_add, DensePolynomial.eval_scale, DensePolynomial.eval_sub, eval_compose]
    change current.eval point + inverseSlope * (target.eval point - polynomial.eval (current.eval point)) = _
    rw [show current.eval point = fixedSlopeSteps polynomial inverseSlope (target.eval point) start steps from previous,
      fixedSlopeStep, Gaussian.Basic.mul_comm inverseSlope]

/-- Every evaluation of the polynomial model has the fixed-slope bound against an original paid inverse reading.

The local inverse request provides its actual root residual, a disk that
fits in the original contraction box, and the same saved derivative
margin. This bound can be used at each point while retaining one polynomial.
-/
public theorem fixedSlopePolynomialSteps_error_le (polynomial target : CoefficientPolynomial) {ambient small : Box}
    (refines : small.Refines ambient) {anchor root point start : Canonical}
    (anchorInside : small.Contains anchor) (rootInside : small.Contains root)
    {margin residual radiusSq : Rational} (positive : 0 < margin)
    (slopeLower : margin ≤ normSq ((GCD.derivative polynomial).eval anchor))
    (contraction : 10 * Taylor.denseTaylorRemainderBound polynomial ambient * small.diagonalSq / margin ≤ 1 / 4)
    (rootResidual : normSq (target.eval point - polynomial.eval root) ≤ residual)
    (rootDiskInside : ∀ input, normSq (input - root) ≤ radiusSq → small.Contains input)
    (startBound : normSq (start - root) ≤ radiusSq) (diskPayment : 4 * (residual / margin) ≤ radiusSq)
    (steps : Nat) :
    let approximation := (fixedSlopePolynomialSteps polynomial target
      ((GCD.derivative polynomial).eval anchor)⁻¹ start steps).eval point
    normSq (approximation - root) ≤ radiusSq ∧
      normSq (approximation - root) ≤ (1 / 2) ^ steps * radiusSq + 4 * (residual / margin) := by
  dsimp only
  rw [eval_fixedSlopePolynomialSteps]
  exact fixedSlopeSteps_error_le polynomial refines anchorInside rootInside positive slopeLower contraction
    rootResidual rootDiskInside startBound diskPayment steps

/-- Form the finite reciprocal polynomial with retained constant and correction factor.

Each step inserts the same inverse-slope coefficient and multiplies the
previous polynomial by the original correction. The finite recurrence also
covers depth zero, whose result is zero.
-/
public def reciprocalPolynomial (correction : CoefficientPolynomial) (inverseSlope : Canonical) :
    Nat → CoefficientPolynomial
  | 0 => 0
  | steps + 1 => DensePolynomial.constant inverseSlope + correction * reciprocalPolynomial correction inverseSlope steps

/-- The finite reciprocal’s exact remainder is the correction power times the original inverse.

The same point evaluates the displayed correction polynomial. Its value is
one minus the original denominator times the retained inverse slope. Only
the original denominator is required to be nonzero.
-/
private theorem reciprocalPolynomial_error (correction : CoefficientPolynomial) (inverseSlope point : Canonical)
    {denominator : Canonical} (nonzero : denominator ≠ 0)
    (identity : correction.eval point = 1 - denominator * inverseSlope) (steps : Nat) :
    (reciprocalPolynomial correction inverseSlope steps).eval point - denominator⁻¹ =
      -(correction.eval point ^ steps * denominator⁻¹) := by
  let factor := correction.eval point
  have reciprocal := Gaussian.Basic.Canonical.mul_inv_cancel denominator nonzero
  have step : inverseSlope + factor * denominator⁻¹ = denominator⁻¹ := by
    change inverseSlope + correction.eval point * denominator⁻¹ = denominator⁻¹
    rw [identity]
    calc
      _ = denominator⁻¹ + inverseSlope * (1 - denominator * denominator⁻¹) := by ring1
      _ = _ := by rw [reciprocal]; ring1
  induction steps with
  | zero =>
    change (0 : CoefficientPolynomial).eval point - denominator⁻¹ = -(factor ^ 0 * denominator⁻¹)
    rw [DensePolynomial.eval_zero, pow_zero]
    ring1
  | succ depth previous =>
    let old := (reciprocalPolynomial correction inverseSlope depth).eval point
    have read : old = denominator⁻¹ - factor ^ depth * denominator⁻¹ := by
      calc
        old = (old - denominator⁻¹) + denominator⁻¹ := by ring1
        _ = _ := by rw [show old - denominator⁻¹ = -(factor ^ depth * denominator⁻¹) from previous]; ring1
    change (DensePolynomial.constant inverseSlope + correction *
      reciprocalPolynomial correction inverseSlope depth).eval point - denominator⁻¹ = _
    rw [DensePolynomial.eval_add, DensePolynomial.eval_constant, DensePolynomial.eval_mul]
    change inverseSlope + factor * old - denominator⁻¹ = -(factor ^ (depth + 1) * denominator⁻¹)
    rw [read, pow_succ]
    calc
      _ = (inverseSlope + factor * denominator⁻¹) - denominator⁻¹ -
          factor ^ depth * factor * denominator⁻¹ := by ring1
      _ = _ := by rw [step]; ring1

/-- A bound on the original correction and a positive denominator floor pay the finite reciprocal error.

The exact polynomial remainder preserves the original denominator and
finite depth. For a correction bound below one, this estimate supplies
arbitrary requested accuracy by increasing only that depth.
-/
public theorem reciprocalPolynomial_error_le (correction : CoefficientPolynomial) (inverseSlope point : Canonical)
    {denominator : Canonical} {correctionBound margin : Rational}
    (positive : 0 < margin) (lower : margin ≤ normSq denominator)
    (identity : correction.eval point = 1 - denominator * inverseSlope)
    (correctionPaid : normSq (correction.eval point) ≤ correctionBound) (steps : Nat) :
    normSq ((reciprocalPolynomial correction inverseSlope steps).eval point - denominator⁻¹) ≤
      correctionBound ^ steps / margin := by
  have denominatorPositive : 0 < normSq denominator := positive.trans_le lower
  have nonzero : denominator ≠ 0 := by
    intro zero
    rw [zero, Gaussian.Norm.Basic.normSq_zero] at denominatorPositive
    exact (by decide : ¬ (0 : Rational) < 0) denominatorPositive
  rw [reciprocalPolynomial_error correction inverseSlope point nonzero identity steps,
    Gaussian.Norm.Basic.normSq_neg, normSq_mul, Gaussian.Power.normSq_pow, Gaussian.Field.inv_eq,
    Gaussian.Field.normSq_inv _ nonzero]
  have correctionNonnegative : 0 ≤ correctionBound := (normSq_nonneg _).trans correctionPaid
  calc
    _ ≤ correctionBound ^ steps * (normSq denominator)⁻¹ :=
      Arithmetic.mul_le_mul_of_nonneg_right_direct
        (Arithmetic.pow_le_pow_direct (normSq_nonneg _) correctionPaid steps)
        (Field.inv_pos_direct denominatorPositive).le
    _ ≤ _ := Field.div_le_div_of_nonneg_left_direct
      (Arithmetic.pow_nonneg_direct correctionNonnegative steps) positive lower

end Purelib.Polynomial.Dense.Gaussian.Bounds.Box.Inverse
