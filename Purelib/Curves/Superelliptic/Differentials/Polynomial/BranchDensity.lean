module

public import Purelib.Curves.Superelliptic.Differentials.Polynomial
public import Purelib.Curves.Superelliptic.Differentials.Polynomial.Variation
public import Purelib.RootIsolation.Track.Inverse.FixedSlope
import Purelib.Curves.Superelliptic.Differentials.Polynomial.Ceiling
import Purelib.Polynomial.Dense.Arithmetic
public import Purelib.Polynomial.Power.Gaussian
import Purelib.Data.Gaussian.Norm.Quotient
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Finite polynomial models of the variable branch density -/

namespace Purelib.Curves.Superelliptic.Curve.RowPolynomials

open Purelib.Data
open Gaussian.Basic (Canonical)
open Gaussian.Norm.Basic (normSq normSq_nonneg normSq_mul)
open Rat.Fraction (Rational)
open Rat.Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial
open Dense.Basic (DensePolynomial)
open Dense.Gaussian
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation.Owner.Local.Fibre.Neighborhood (Coordinate)
open Purelib.RootIsolation.Track.Inverse.Neighborhood (Sample FixedSlopeAnchor)
open Purelib.Data.Rat.Geometric.QuarterRadius
  (quarterRadius quarterRadius_antitone quarterRadius_eq_mul_pow quarterRadius_nonneg)
open Purelib.Approximation.Rational.Geometric.Search (Selection)
open Purelib.Approximation.Rational.Budget.Quotient (quotientBound quotientBound_mono)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {coefficients : GaussianVector curve.differentialDimension}
  {ambient : Box} {track : RootIsolation.Track.Basic.WindingOneTrack curve.polynomial ambient}
  {separation : Derivative.Separation.Basic.Certificate curve.polynomial ambient}
  {neighborhood : RootIsolation.Track.Inverse.Neighborhood track separation}
  {zeroInside : neighborhood.fibre.box.Contains 0} {center : Coordinate neighborhood.fibre 0 zeroInside}

/-- Prepare the complete branch density polynomial using one original zero-target inverse anchor.

The model substitutes its one retained polynomial inverse into each original
cleared row and into the curve derivative. The reciprocal correction uses
that same inverse model and the original derivative at the paid center.
-/
public def polynomialDensity (rows : curve.RowPolynomials coefficients) (anchor : FixedSlopeAnchor center)
    (positive : 0 < sheets) (inverseDepth reciprocalDepth : Nat) : CoefficientPolynomial :=
  let targets := Power.Gaussian.rootPolynomial 0 ⟨sheets, positive⟩
  let model := anchor.approximation targets inverseDepth
  ((rows.composeCleared model) * (anchor.inverseDerivative model reciprocalDepth)).scale (sheets : Canonical)

/-- Readback of `polynomialDensity` into its cleared composition, inverse derivative, and sheet scaling. -/
public theorem polynomialDensity_eq (rows : curve.RowPolynomials coefficients) (anchor : FixedSlopeAnchor center)
    (positive : 0 < sheets) (inverseDepth reciprocalDepth : Nat) :
    rows.polynomialDensity anchor positive inverseDepth reciprocalDepth =
      let targets := Power.Gaussian.rootPolynomial 0 ⟨sheets, positive⟩
      let model := anchor.approximation targets inverseDepth
      ((rows.composeCleared model) * (anchor.inverseDerivative model reciprocalDepth)).scale (sheets : Canonical) := by
  rfl

/-- Evaluate the branch density polynomial in terms of the original cleared polynomial and inverse derivative. -/
public theorem polynomialDensity_eval (rows : curve.RowPolynomials coefficients) (anchor : FixedSlopeAnchor center)
    (positive : 0 < sheets) (inverseDepth reciprocalDepth : Nat) (point : Canonical) :
    (rows.polynomialDensity anchor positive inverseDepth reciprocalDepth).eval point =
      let targets := Power.Gaussian.rootPolynomial 0 ⟨sheets, positive⟩
      let model := anchor.approximation targets inverseDepth
      (sheets : Canonical) *
        ((curve.clearedPolynomial coefficients rows (model.eval point)).eval point *
          (anchor.inverseDerivative model reciprocalDepth).eval point) := by
  unfold polynomialDensity
  rw [DensePolynomial.eval_scale, DensePolynomial.eval_mul, rows.composeCleared_eval]

/-- A uniform squared-norm error for the finite density model on a retained parameter box.

The original rows and ambient bound both numerators. The original
Taylor multiplier and the positive derivative floor control variable-base
error. The two model depths and the paid observation only enter through
the inverse error and the finite reciprocal remainder.
-/
public def polynomialDensityError (rows : curve.RowPolynomials coefficients) (anchor : FixedSlopeAnchor center)
    (region : Box) (inverseDepth reciprocalDepth stage : Nat) : Rational :=
  let floor := separation.margin / 4
  let movement := (1 / 2 : Rational) ^ inverseDepth * (anchor.radius ^ 2 / 4) +
    4 * (quarterRadius 1 stage / separation.margin)
  let numeratorBound := max 1 (rows.clearedHornerCeiling ambient region).value
  let denominatorBound := Bounds.Box.denseEvalNormMajorant (GCD.derivative curve.polynomial) ambient
  let derivativeMovement := 4 * neighborhood.remainder * movement
  2 * normSq (sheets : Canonical) *
    (numeratorBound * ((1 / 4) ^ reciprocalDepth / floor) +
      quotientBound (rows.xVariationBound ambient region) numeratorBound denominatorBound floor
        movement derivativeMovement)

/-- The variable density polynomial approaches the original paid branch density at each retained parameter.

The observation belongs to the same original powered target. Its paid base
and the evaluated polynomial inverse fit in the inset square. Both cleared
numerators are read through the original saved rows, and both denominators
are the original curve derivative at their corresponding base point.
-/
public theorem polynomialDensity_error_le (rows : curve.RowPolynomials coefficients) (anchor : FixedSlopeAnchor center)
    (positive : 0 < sheets) (region : Box) {parameter : Canonical} (parameterInside : region.Contains parameter)
    (inverseDepth reciprocalDepth : Nat) {stage : Nat}
    {inside : neighborhood.fibre.box.Contains (parameter ^ sheets)}
    (reading : Sample neighborhood (parameter ^ sheets) inside stage)
    (targetPaid : normSq (parameter ^ sheets) ≤ anchor.targetBudget)
    (paid : quarterRadius 1 stage ≤ anchor.targetBudget) :
    normSq ((rows.polynomialDensity anchor positive inverseDepth reciprocalDepth).eval parameter -
      (sheets : Canonical) * ((curve.clearedPolynomial coefficients rows reading.reading).eval parameter /
        (GCD.derivative curve.polynomial).eval reading.reading)) ≤
      rows.polynomialDensityError anchor region inverseDepth reciprocalDepth stage := by
  let targets := Power.Gaussian.rootPolynomial 0 ⟨sheets, positive⟩
  let model := anchor.approximation targets inverseDepth
  let point := model.eval parameter
  let derivative := GCD.derivative curve.polynomial
  let left := (rows.composeCleared model).eval parameter
  let right := (curve.clearedPolynomial coefficients rows reading.reading).eval parameter
  let leftDen := derivative.eval point
  let rightDen := derivative.eval reading.reading
  let reciprocal := (anchor.inverseDerivative model reciprocalDepth).eval parameter
  let floor := separation.margin / 4
  let movement := (1 / 2 : Rational) ^ inverseDepth * (anchor.radius ^ 2 / 4) +
    4 * (quarterRadius 1 stage / separation.margin)
  let numeratorBound := max 1 (rows.clearedHornerCeiling ambient region).value
  let denominatorBound := Bounds.Box.denseEvalNormMajorant derivative ambient
  have targetRead : targets.eval parameter = parameter ^ sheets := by
    rw [Power.Gaussian.rootPolynomial_eval, Gaussian.Basic.sub_zero]
  let transportedInside : neighborhood.fibre.box.Contains (targets.eval parameter) := targetRead.symm ▸ inside
  let transported := reading.transport (otherInside := transportedInside) targetRead.symm
  have polynomialPoint := anchor.approximation_error_le targets parameter inverseDepth transported
    (targetRead.symm ▸ targetPaid) paid
  have pointInside : anchor.box.Contains point := polynomialPoint.1
  have move : normSq (point - reading.reading) ≤ movement := by
    have exactRead := reading.transport_reading (otherInside := transportedInside) targetRead.symm
    have initial : normSq (point - transported.reading) ≤ movement := polynomialPoint.2
    rw [exactRead] at initial
    exact initial
  have rightInside := neighborhood.state.refinesAmbient.contains reading.reading_inside
  have leftInside := (anchor.source.trans neighborhood.state.refinesAmbient).contains pointInside
  have leftRead : left = (curve.clearedPolynomial coefficients rows point).eval parameter :=
    rows.composeCleared_eval model parameter
  have numeratorDifference : normSq (left - right) ≤ rows.xVariationBound ambient region * movement := by
    have bound := rows.composeCleared_error model ambient region rightInside leftInside parameterInside
    rw [Gaussian.Norm.Bounds.normSq_sub_symm, Gaussian.Norm.Bounds.normSq_sub_symm reading.reading] at bound
    exact bound.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct move (rows.xVariationBound_nonneg _ _))
  have leftNumeratorBound : normSq left ≤ numeratorBound := by
    rw [leftRead]
    exact (Bounds.Box.normSq_eval_le_denseEvalNormMajorant _ parameterInside).trans
      (rows.clearedNormMajorant_le ambient region leftInside (Basic.le_refl _))
  have rightNumeratorBound : normSq right ≤ numeratorBound :=
    (Bounds.Box.normSq_eval_le_denseEvalNormMajorant _ parameterInside).trans
      (rows.clearedNormMajorant_le ambient region rightInside (Basic.le_refl _))
  have rightDenominatorBound : normSq rightDen ≤ denominatorBound :=
    Bounds.Box.normSq_eval_le_denseEvalNormMajorant derivative rightInside
  have marginPositive : 0 < floor := Field.div_pos_direct separation.margin_pos (by decide)
  have leftLower : floor ≤ normSq leftDen := (anchor.derivative_bounds pointInside).2
  have rightLower : floor ≤ normSq rightDen := by
    have monotone : floor ≤ separation.margin := (Field.div_le_iff_pos (show (0 : Rational) < 4 by decide)).mpr
      ((Rat.Fraction.Field.mul_one_direct separation.margin).symm.trans_le
        (Arithmetic.mul_le_mul_of_nonneg_left_direct (by decide) separation.margin_pos.le))
    exact monotone.trans reading.reading_derivative_lower
  have denominatorDifference : normSq (rightDen - leftDen) ≤ 4 * neighborhood.remainder * movement := by
    have variation := Bounds.Box.Taylor.normSq_derivative_sub_le_four_mul_taylor curve.polynomial rightInside leftInside
    rw [← neighborhood.remainder_eq, Gaussian.Norm.Bounds.normSq_sub_symm reading.reading] at variation
    have positive := (Bounds.Box.Taylor.denseTaylorRemainderBound_pos curve.polynomial ambient).le
    have remainderNonnegative : 0 ≤ neighborhood.remainder := neighborhood.remainder_eq.symm ▸ positive
    exact variation.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct move
      (Arithmetic.mul_nonneg_direct (by decide) remainderNonnegative))
  have quotient := Gaussian.Norm.Quotient.ApproximationQuotientVariation.normSq_div_sub_div_le
    marginPositive numeratorDifference rightNumeratorBound rightDenominatorBound denominatorDifference
    leftLower rightLower
  have reciprocalError := anchor.inverseDerivative_error_le model parameter reciprocalDepth pointInside
  have product : normSq (left * (reciprocal - leftDen⁻¹)) ≤
      numeratorBound * ((1 / 4) ^ reciprocalDepth / floor) := by
    rw [normSq_mul]
    exact Arithmetic.mul_le_mul_direct leftNumeratorBound reciprocalError (normSq_nonneg _)
      ((normSq_nonneg _).trans leftNumeratorBound)
  have eval : (rows.polynomialDensity anchor positive inverseDepth reciprocalDepth).eval parameter =
      (sheets : Canonical) * (left * reciprocal) := by
    unfold polynomialDensity
    rw [DensePolynomial.eval_scale, DensePolynomial.eval_mul]
  rw [eval]
  have identity : (sheets : Canonical) * (left * reciprocal) - (sheets : Canonical) * (right / rightDen) =
      (sheets : Canonical) * (left * (reciprocal - leftDen⁻¹) + (left / leftDen - right / rightDen)) := by
    change (sheets : Canonical) * (left * reciprocal) - (sheets : Canonical) * (right * rightDen⁻¹) =
      (sheets : Canonical) * (left * (reciprocal - leftDen⁻¹) + (left * leftDen⁻¹ - right * rightDen⁻¹))
    ring1
  rw [identity, normSq_mul]
  let allowance := numeratorBound * ((1 / 4) ^ reciprocalDepth / floor) +
    quotientBound (rows.xVariationBound ambient region) numeratorBound denominatorBound floor
      movement (4 * neighborhood.remainder * movement)
  have estimate : normSq (left * (reciprocal - leftDen⁻¹) + (left / leftDen - right / rightDen)) ≤
      2 * allowance :=
    (Gaussian.Norm.Bounds.normSq_add_le_two _ _).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct product quotient) (by decide))
  calc
    _ ≤ normSq (sheets : Canonical) * (2 * allowance) :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct estimate (normSq_nonneg _)
    _ = _ := by
      change normSq (sheets : Canonical) * (2 * allowance) = 2 * normSq (sheets : Canonical) * allowance
      ring1

/-- The fixed-cap density error decreases at the selected common quarter rate.

Two fixed-slope steps and one reciprocal correction step use the same
quarter power. A later independent observation only improves the remaining
inverse residual. All geometry and original coefficient bounds stay fixed.
-/
public theorem polynomialDensityError_le_quarter (rows : curve.RowPolynomials coefficients)
    (anchor : FixedSlopeAnchor center) (region : Box) {depth stage : Nat} (later : depth ≤ stage) :
    rows.polynomialDensityError anchor region (2 * depth) depth stage ≤
      rows.polynomialDensityError anchor region 0 0 0 * quarterRadius 1 depth := by
  let rate := quarterRadius 1 depth
  let radiusSq := anchor.radius ^ 2 / 4
  let margin := separation.margin
  let floor := margin / 4
  let remainder := neighborhood.remainder
  let numerator := max 1 (rows.clearedHornerCeiling ambient region).value
  let denominator := Bounds.Box.denseEvalNormMajorant (GCD.derivative curve.polynomial) ambient
  let slope := rows.xVariationBound ambient region
  let movement := rate * radiusSq + 4 * (quarterRadius 1 stage / margin)
  let initial := radiusSq + 4 * (1 / margin)
  have rateEquality : rate = (1 / 4 : Rational) ^ depth := by
    unfold rate
    rw [quarterRadius_eq_mul_pow, one_mul]
  have halfPower : (1 / 2 : Rational) ^ (2 * depth) = rate := by
    rw [pow_mul, show (1 / 2 : Rational) ^ 2 = 1 / 4 by decide +kernel, rateEquality]
  have radiusNonnegative : 0 ≤ radiusSq := Field.div_nonneg_direct
    (Arithmetic.sq_nonneg_direct anchor.radius) (by decide)
  have rateNonnegative : 0 ≤ rate := quarterRadius_nonneg (by decide) depth
  have reciprocalMarginNonnegative := (Field.inv_pos_direct separation.margin_pos).le
  have stageBound : quarterRadius 1 stage ≤ rate := quarterRadius_antitone (by decide) later
  have quotientStage := Arithmetic.mul_le_mul_of_nonneg_right_direct stageBound reciprocalMarginNonnegative
  have spatialNonnegative := Arithmetic.mul_nonneg_direct rateNonnegative radiusNonnegative
  have movementNonnegative : 0 ≤ movement := add_nonneg spatialNonnegative
    (Arithmetic.mul_nonneg_direct (by decide)
      (Arithmetic.mul_nonneg_direct (quarterRadius_nonneg (by decide) stage) reciprocalMarginNonnegative))
  have movementBound : movement ≤ rate * initial := by
    apply (Arithmetic.add_le_add_direct (Basic.le_refl (rate * radiusSq))
      (Arithmetic.mul_le_mul_of_nonneg_left_direct quotientStage (by decide))).trans_eq
    dsimp only [initial]
    simp only [Rat.Fraction.Field.div_eq_mul_inv_direct, one_mul]
    ring1
  have remainderNonnegative : 0 ≤ remainder := by
    change 0 ≤ neighborhood.remainder
    rw [neighborhood.remainder_eq]
    exact (Bounds.Box.Taylor.denseTaylorRemainderBound_pos _ _).le
  have numeratorNonnegative : 0 ≤ numerator := (by decide : (0 : Rational) ≤ 1).trans (Basic.le_max_left _ _)
  have denominatorNonnegative : 0 ≤ denominator :=
    (Bounds.Box.denseEvalNormMajorant_pos (GCD.derivative curve.polynomial) ambient).le
  have floorPositive : 0 < floor := Field.div_pos_direct separation.margin_pos (by decide)
  let factor := 4 * remainder
  have factorNonnegative : 0 ≤ factor := Arithmetic.mul_nonneg_direct (by decide) remainderNonnegative
  have pointBound := quotientBound_mono (rows.xVariationBound_nonneg ambient region) numeratorNonnegative
    movementNonnegative (Arithmetic.mul_nonneg_direct factorNonnegative movementNonnegative) floorPositive
    (Basic.le_refl numerator) (Basic.le_refl denominator) movementBound
    (Arithmetic.mul_le_mul_of_nonneg_left_direct movementBound factorNonnegative) denominatorNonnegative
  have factorization : quotientBound slope numerator denominator floor (rate * initial) (factor * (rate * initial)) =
      quotientBound slope numerator denominator floor initial (factor * initial) * rate := by
    unfold quotientBound
    simp only [Rat.Fraction.Field.div_eq_mul_inv_direct]
    ring1
  have firstStage : quarterRadius 1 0 = 1 := by
    rw [quarterRadius_eq_mul_pow, pow_zero, Rat.Fraction.Field.mul_one_direct]
  unfold polynomialDensityError
  rw [halfPower, ← rateEquality, pow_zero, pow_zero, one_mul, firstStage]
  have initialRead : anchor.radius ^ 2 / 4 + 4 * (1 / separation.margin) = initial := rfl
  rw [initialRead]
  change 2 * normSq (sheets : Canonical) * (numerator * (rate / floor) +
      quotientBound slope numerator denominator floor movement (factor * movement)) ≤ _
  calc
    _ ≤ 2 * normSq (sheets : Canonical) * (numerator * (rate / floor) +
        quotientBound slope numerator denominator floor initial (factor * initial) * rate) :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct (Basic.le_refl _)
        (pointBound.trans_eq factorization)) (Arithmetic.mul_nonneg_direct (by decide) (normSq_nonneg _))
    _ = _ := by
      change 2 * normSq (sheets : Canonical) * (numerator * (rate / floor) +
          quotientBound slope numerator denominator floor initial (factor * initial) * rate) =
        (2 * normSq (sheets : Canonical) *
          (numerator * (1 / floor) + quotientBound slope numerator denominator floor initial (factor * initial))) * rate
      simp only [Rat.Fraction.Field.div_eq_mul_inv_direct, one_mul]
      ring1

/-- Select finite polynomial depths for any positive density tolerance.

The returned depth governs the inverse and reciprocal polynomials. Every
paid observation stage at or above that depth and the saved anchor stage
obeys both the fixed target-domain budget and the requested density error.
-/
public def preparePolynomialDensityDepth (rows : curve.RowPolynomials coefficients)
    (anchor : FixedSlopeAnchor center) (region : Box) (target : Rational) (positive : 0 < target) :
    { depth : Nat // ∀ stage, max depth anchor.stage ≤ stage →
      quarterRadius 1 stage ≤ anchor.targetBudget ∧
        rows.polynomialDensityError anchor region (2 * depth) depth stage ≤ target } := by
  let scale := max 1 (rows.polynomialDensityError anchor region 0 0 0)
  have scaleNonnegative : 0 ≤ scale := (by decide : (0 : Rational) ≤ 1).trans (Basic.le_max_left _ _)
  let selection := Selection.build scale scaleNonnegative 0 target positive
  refine ⟨selection.stage, ?_⟩
  intro stage later
  have depthLater : selection.stage ≤ stage := (Nat.Order.le_max_left _ _).trans later
  have anchorLater : anchor.stage ≤ stage := (Nat.Order.le_max_right _ _).trans later
  have anchorPaid := (quarterRadius_antitone (by decide) anchorLater).trans anchor.paid
  have final := (rows.polynomialDensityError_le_quarter anchor region depthLater).trans
    (Arithmetic.mul_le_mul_of_nonneg_right_direct (Basic.le_max_right (1 : Rational) _)
      (quarterRadius_nonneg (by decide) selection.stage))
  have selected : scale * quarterRadius 1 selection.stage < target := by
    have bound := selection.later_accurate (Nat.le_refl selection.stage)
    rw [quarterRadius_eq_mul_pow] at bound
    rw [quarterRadius_eq_mul_pow, one_mul]
    exact bound
  exact ⟨anchorPaid, final.trans selected.le⟩

end Purelib.Curves.Superelliptic.Curve.RowPolynomials
