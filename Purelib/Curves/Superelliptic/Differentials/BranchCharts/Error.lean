module

public import Purelib.Curves.Superelliptic.Differentials.BranchCharts
import Purelib.Curves.Superelliptic.Differentials.Polynomial.Variation
import Purelib.Curves.Superelliptic.Differentials.BranchCharts.Error.Uniform
import Purelib.Curves.Superelliptic.Differentials.BranchCharts.Span
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Data.Rat.Fraction.Compatibility
import Purelib.Data.Gaussian.Norm.Quotient
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Gaussian.Power
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box.Taylor
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-!
# Uniform error of the finite branch-center density polynomial

One rational ceiling bounds its error against original paid root and
derivative observations throughout the supplied parameter box. The
bound contains the original finite target residuals and the actual
source-neighborhood inverse and derivative variation factors.
-/

namespace Purelib.Curves.Superelliptic.Curve.RowPolynomials.BranchPolynomial

open Purelib.Data
open Gaussian.Basic (Canonical)
open Gaussian.Norm.Basic (normSq normSq_zero normSq_mul normSq_nonneg)
open Rat.Fraction (Rational)
open Rat.Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Dense.Gaussian
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.RootIsolation.Track
open Purelib.Algebra.FiniteSum.Fin
open Purelib.Approximation.Rational.Budget.Quotient
open Purelib.Data.Rat.Geometric.QuarterRadius
  (quarterRadius quarterRadius_antitone quarterRadius_nonneg quarterRadius_eq_mul_pow)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients}
  {neighborhoods : Branches.Neighborhoods curve} {index : Fin curve.polynomial.natDegree}
  {center : neighborhoods.Coordinate index 0 (neighborhoods.zero_inside index)} {stage : Nat}

/-- The common displacement ceiling for two paid observations from the center to the parameter box. -/
private def movementBound (region : Box) (sheets stage : Nat) (margin : Rational) : Rational :=
  16 * (region.normSqBound ^ sheets + quarterRadius 1 stage + quarterRadius 1 stage) / margin

/-- The mixed quotient's error ceiling from the original row, derivative and local inverse bounds. -/
private def densityBound (rows : curve.RowPolynomials coefficients) (source region : Box)
    (numerator : CoefficientPolynomial) (denominator : Canonical) (margin remainder : Rational)
    (stage : Nat) : Rational :=
  let movement := movementBound region sheets stage margin
  normSq (sheets : Canonical) * quotientBound (2 * rows.xVariationBound source region)
    (Bounds.Box.denseEvalNormMajorant numerator region) (normSq denominator) margin movement
    (4 * remainder * movement)

/-- The center density model's uniform squared error on the supplied original parameter box.

For an affine terminal the complete differential family is empty.
Otherwise the original retained source box and margin pay both finite
target residuals and the same derivative's variation.
-/
public def errorBound (model : rows.BranchPolynomial center stage) (region : Box) : Rational := by
  cases neighborhoods with
  | mk _positive roots preparation realization =>
    cases roots with
    | terminal _ _ => exact 0
    | higher _ _ =>
      let inverse := realization.get index
      exact densityBound rows inverse.state.box region model.numerator model.denominator
        preparation.2.val.margin inverse.remainder stage

/-- A positive multiplier working for every paid center stage and finer parameter box of the same branch.

The actual inverse chart supplies its fixed source box, separation margin
and derivative variation coefficient. The affine terminal has a zero
error and keeps the positive scalar floor one.
-/
public def errorGain (rows : curve.RowPolynomials coefficients) (neighborhoods : Branches.Neighborhoods curve)
    (index : Fin curve.polynomial.natDegree) (envelope : Box) : Rational := by
  cases neighborhoods with
  | mk _positive roots preparation realization =>
    cases roots with
    | terminal _ _ => exact 1
    | higher _ _ =>
      let inverse := realization.get index
      exact densityGain rows inverse.state.box envelope preparation.2.val.margin inverse.remainder

/-- The uniform error gain pays a strictly positive factor at every original branch. -/
public theorem errorGain_positive (rows : curve.RowPolynomials coefficients)
    (neighborhoods : Branches.Neighborhoods curve) (index : Fin curve.polynomial.natDegree) (envelope : Box) :
    0 < errorGain rows neighborhoods index envelope := by
  cases neighborhoods with
  | mk _positive roots preparation realization =>
    cases roots with
    | terminal _ _ => exact (by decide : (0 : Rational) < 1)
    | higher _ _ =>
      let inverse := realization.get index
      exact densityGain_positive rows inverse.state.box envelope preparation.2.val.margin inverse.remainder

/-- The exact original model error is paid by the actual parameter radius and center stage.

The stage-independent gain uses the same original branch chart and a
fixed parameter envelope. The actual polynomial, numerator, center sample
and denominator remain the supplied model's retained values.
-/
public theorem errorBound_le_gain (model : rows.BranchPolynomial center stage) (envelope region : Box)
    (radius : region.normSqBound ≤ envelope.normSqBound) :
    model.errorBound region ≤ errorGain rows neighborhoods index envelope *
      (region.normSqBound ^ sheets + quarterRadius 1 stage + quarterRadius 1 stage) := by
  cases neighborhoods with
  | mk positive roots preparation realization =>
    cases roots with
    | terminal _ _ =>
      let quarter := quarterRadius 1 stage
      have quarterNonnegative : 0 ≤ quarter := quarterRadius_nonneg (by decide) stage
      change 0 ≤ 1 * (region.normSqBound ^ sheets + quarter + quarter)
      exact Arithmetic.mul_nonneg_direct (by decide)
        (add_nonneg (add_nonneg (Arithmetic.pow_nonneg_direct region.normSqBound_nonneg sheets)
          quarterNonnegative) quarterNonnegative)
    | higher _ _ =>
      let inverse := realization.get index
      let targetInside := inverse.fibre.power_inside ⟨sheets, positive⟩ 0 inverse.fibre.powerBox_zero_inside
      let observation := Inverse.Neighborhood.Sample.ofCoordinate
        (neighborhood := inverse) (inside := targetInside) center.original stage
      have baseInside : inverse.state.box.Contains model.centerReading :=
        (congrArg inverse.state.box.Contains model.centerReading_eq).mpr observation.reading_inside
      have denom : model.denominator = (GCD.derivative curve.polynomial).eval model.centerReading :=
        model.denominator_eq.trans (congrArg (fun polynomial : CoefficientPolynomial =>
          polynomial.eval model.centerReading) model.derivative_eq)
      have remainderNonnegative : 0 ≤ inverse.remainder :=
        inverse.remainder_eq.symm ▸ (Bounds.Box.Taylor.denseTaylorRemainderBound_pos _ _).le
      have bound := density_le_gain rows inverse.state.box envelope region baseInside radius
        preparation.2.val.margin_pos remainderNonnegative stage
      change densityBound rows inverse.state.box region model.numerator model.denominator
        preparation.2.val.margin inverse.remainder stage ≤ _
      rw [model.numerator_eq, denom]
      exact bound

/-- Bound two original paid inverse observations by their target displacement and residual allowances. -/
private theorem paid_movement_le {polynomial : CoefficientPolynomial} {ambient : Box}
    {track : Basic.WindingOneTrack polynomial ambient}
    {separation : Derivative.Separation.Basic.Certificate polynomial ambient}
    {inverse : Inverse.Neighborhood track separation} {firstTarget lastTarget : Canonical}
    {firstInside : inverse.fibre.box.Contains firstTarget} {lastInside : inverse.fibre.box.Contains lastTarget}
    {firstStage lastStage : Nat} (first : Inverse.Neighborhood.Sample inverse firstTarget firstInside firstStage)
    (last : Inverse.Neighborhood.Sample inverse lastTarget lastInside lastStage)
    {targetBudget firstBudget : Rational} (targetBound : normSq (firstTarget - lastTarget) ≤ targetBudget)
    (firstPaid : quarterRadius 1 firstStage ≤ firstBudget) :
    normSq (first.reading - last.reading) ≤
      16 * (targetBudget + firstBudget + quarterRadius 1 lastStage) / separation.margin := by
  let observedStage := first.1.derivativeIndex first.2.val
  have estimate := Inverse.Neighborhood.sample_inverse_bound first.1 last.1 observedStage last.2.val
  have residuals := Arithmetic.add_le_add_direct
    (Arithmetic.add_le_add_direct targetBound (first.2.property.trans firstPaid)) last.2.property
  have scaled := Arithmetic.mul_le_mul_of_nonneg_left_direct residuals
    (show (0 : Rational) ≤ 16 by decide)
  exact estimate.trans (Arithmetic.mul_le_mul_of_nonneg_right_direct scaled
    (Rat.Fraction.Order.Field.inv_pos_direct separation.margin_pos).le)

/-- The scalar cleared numerator vanishes for the actual empty differential family of a linear curve. -/
private theorem cleared_eval_degree_one (rows : curve.RowPolynomials coefficients)
    (degree : curve.polynomial.natDegree = 1) (base parameter : Canonical) :
    (curve.clearedPolynomial coefficients rows base).eval parameter = 0 := by
  rw [rows.cleared_eval_saved]
  have noEntry (row : Fin (sheets - 1)) : curve.differentialCount (row.val + 1) = 0 := by
    cases count : curve.differentialCount (row.val + 1) with
    | zero => rfl
    | succ size =>
      let entry : Fin (curve.differentialCount (row.val + 1)) := ⟨0, count.symm ▸ Nat.zero_lt_succ size⟩
      exact ((Differential.ofFamily curve row entry).degree_one_elim degree).elim
  have rowZero (row : Fin (sheets - 1)) : (rows.val row).eval base = 0 := by
    rw [rows.row_eq row, curve.rowPolynomial_eval]
    exact (sumFin_congr_size (noEntry row)
      (fun entry => coefficients (Differential.ofFamily curve row entry).index * base ^ entry.val)
      (fun _ : Fin 0 => (0 : Canonical)) (fun _ right _ => Fin.elim0 right)).trans rfl
  have sumZero := sumFin_congr (fun row : Fin (sheets - 1) =>
    congrArg (fun value => value * parameter ^ (sheets - 1 - (row.val + 1))) (rowZero row) |>.trans
      (Gaussian.Basic.zero_mul _))
  exact sumZero.trans sumFin_zero

/-- The original row and derivative comparisons bound the scalar center approximation. -/
private theorem scalar_error_of_delta (rows : curve.RowPolynomials coefficients)
    (source ambient region : Box) (refines : source.Refines ambient)
    (reference : CoefficientPolynomial) (base anchor parameter : Canonical)
    (referenceEq : reference = curve.clearedPolynomial coefficients rows anchor)
    (baseInside : source.Contains base) (anchorInside : source.Contains anchor)
    (parameterInside : region.Contains parameter) (margin remainder : Rational)
    (positive : 0 < margin)
    (remainderEq : remainder = Bounds.Box.Taylor.denseTaylorRemainderBound curve.polynomial ambient)
    (baseLower : margin ≤ normSq ((GCD.derivative curve.polynomial).eval base))
    (anchorLower : margin ≤ normSq ((GCD.derivative curve.polynomial).eval anchor))
    (delta : Rational) (movement : normSq (base - anchor) ≤ delta) :
    normSq ((sheets : Canonical) *
        ((curve.clearedPolynomial coefficients rows base).eval parameter /
          (GCD.derivative curve.polynomial).eval base) -
      (sheets : Canonical) * (reference.eval parameter / (GCD.derivative curve.polynomial).eval anchor)) ≤
      normSq (sheets : Canonical) * quotientBound (2 * rows.xVariationBound source region)
        (Bounds.Box.denseEvalNormMajorant reference region) (normSq ((GCD.derivative curve.polynomial).eval anchor))
        margin delta (4 * remainder * delta) := by
  let slope := rows.xVariationBound source region
  let baseDenominator := (GCD.derivative curve.polynomial).eval base
  let anchorDenominator := (GCD.derivative curve.polynomial).eval anchor
  let baseNumerator := (curve.clearedPolynomial coefficients rows base).eval parameter
  let anchorNumerator := reference.eval parameter
  have numerator := rows.cleared_eval_variation source region reference base anchor parameter parameter referenceEq
    slope (Bounds.Box.denseLipschitzBound reference region) rfl rfl
    baseInside anchorInside parameterInside parameterInside
  have addZero (value : Rational) : value + 0 = value :=
    (Rat.Fraction.Field.add_comm value 0).trans (Rat.Fraction.Field.zero_add value)
  rw [Gaussian.Basic.sub_self, normSq_zero, Rat.Fraction.Field.mul_zero_direct, addZero] at numerator
  have numeratorBound : normSq (baseNumerator - anchorNumerator) ≤ (2 * slope) * delta :=
    (numerator.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.mul_le_mul_of_nonneg_left_direct movement (rows.xVariationBound_nonneg source region))
      (by decide : (0 : Rational) ≤ 2))).trans_eq (Rat.Fraction.Field.mul_assoc _ _ _).symm
  have derivative := Bounds.Box.Taylor.normSq_derivative_sub_le_four_mul_taylor curve.polynomial
    (refines.contains baseInside) (refines.contains anchorInside)
  rw [← remainderEq, Gaussian.Norm.Bounds.normSq_sub_symm] at derivative
  have remainderNonnegative : 0 ≤ remainder :=
    remainderEq.symm ▸ (Bounds.Box.Taylor.denseTaylorRemainderBound_pos curve.polynomial ambient).le
  have derivativeBound : normSq (anchorDenominator - baseDenominator) ≤ 4 * remainder * delta :=
    derivative.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct movement
      (Arithmetic.mul_nonneg_direct (by decide) remainderNonnegative))
  have quotient := Gaussian.Norm.Quotient.ApproximationQuotientVariation.normSq_div_sub_div_le
    positive numeratorBound (Bounds.Box.normSq_eval_le_denseEvalNormMajorant reference parameterInside)
    (Rat.Fraction.Order.Basic.le_refl (normSq anchorDenominator)) derivativeBound baseLower anchorLower
  have identity (first last : Canonical) :
      (sheets : Canonical) * first - (sheets : Canonical) * last = (sheets : Canonical) * (first - last) := by
    ring1
  change normSq ((sheets : Canonical) * (baseNumerator / baseDenominator) -
    (sheets : Canonical) * (anchorNumerator / anchorDenominator)) ≤ _
  rw [identity, normSq_mul]
  exact Arithmetic.mul_le_mul_of_nonneg_left_direct quotient (normSq_nonneg _)

/-- The same finite density bound holds for every later paid reading in the displayed parameter box.

Both source readings come from their own original coordinate caches.
The exact center numerator and derivative remain the values retained by
the polynomial. In particular the result includes the ramification point.
-/
public theorem errorAt (model : rows.BranchPolynomial center stage) (region : Box)
    {point : Canonical} {inside : (neighborhoods.box index).Contains point}
    (coordinate : neighborhoods.Coordinate index point inside) (contained : region.Contains point)
    (pointStage : Nat) (later : stage ≤ pointStage) :
    normSq (model.readingAt coordinate pointStage - model.polynomial.eval point) ≤ model.errorBound region := by
  have display : model.readingAt coordinate pointStage = (sheets : Canonical) *
      ((curve.clearedPolynomial coefficients rows (coordinate.paidReading pointStage)).eval point /
        (GCD.derivative curve.polynomial).eval (coordinate.paidReading pointStage)) := by
    change (sheets : Canonical) *
        ((curve.clearedPolynomial coefficients rows (coordinate.paidReading pointStage)).eval point /
          model.derivative.eval (coordinate.paidReading pointStage)) = _
    rw [model.derivative_eq]
  rw [display, model.eval point]
  cases neighborhoods with
  | mk positive roots preparation realization =>
    cases roots with
    | terminal _ degree =>
      rw [cleared_eval_degree_one rows degree, model.numerator_eq, cleared_eval_degree_one rows degree]
      change normSq ((sheets : Canonical) * (0 * _) - (sheets : Canonical) * (0 * _)) ≤ 0
      rw [Gaussian.Basic.zero_mul, Gaussian.Basic.zero_mul, Gaussian.Basic.mul_zero,
        Gaussian.Basic.sub_self, normSq_zero]
    | higher _ _ =>
      let inverse := realization.get index
      let power : Nat.Positive.RootDegree := ⟨sheets, positive⟩
      let firstInside := inverse.fibre.power_inside power point inside
      let lastInside := inverse.fibre.power_inside power 0 inverse.fibre.powerBox_zero_inside
      let first := Inverse.Neighborhood.Sample.ofCoordinate (neighborhood := inverse) (inside := firstInside)
        coordinate.original pointStage
      let last := Inverse.Neighborhood.Sample.ofCoordinate (neighborhood := inverse) (inside := lastInside)
        center.original stage
      have target : normSq (point ^ sheets - (0 : Canonical) ^ sheets) ≤ region.normSqBound ^ sheets := by
        rw [zero_pow (Nat.ne_of_gt positive), Gaussian.Basic.sub_zero, Gaussian.Power.normSq_pow]
        exact Arithmetic.pow_le_pow_direct (normSq_nonneg point) (region.normSq_le_normSqBound contained) sheets
      have baseRead : first.reading = coordinate.paidReading pointStage := rfl
      have anchorRead : last.reading = model.centerReading := model.centerReading_eq.symm
      have anchorDerivative : (GCD.derivative curve.polynomial).eval last.reading = model.denominator := by
        rw [model.denominator_eq, model.derivative_eq, anchorRead]
      have bound := scalar_error_of_delta rows inverse.state.box _ region inverse.state.refinesAmbient model.numerator
        first.reading last.reading point (model.numerator_eq.trans
          (congrArg (curve.clearedPolynomial coefficients rows) anchorRead.symm))
        first.reading_inside last.reading_inside contained preparation.2.val.margin inverse.remainder
        preparation.2.val.margin_pos inverse.remainder_eq first.reading_derivative_lower last.reading_derivative_lower
        (movementBound region sheets stage preparation.2.val.margin)
        (paid_movement_le first last target
          (quarterRadius_antitone (show (0 : Rational) ≤ 1 by decide) later))
      change normSq _ ≤ densityBound rows inverse.state.box region model.numerator
        ((GCD.derivative curve.polynomial).eval last.reading) preparation.2.val.margin inverse.remainder stage at bound
      rw [baseRead, anchorDerivative] at bound
      exact bound

/-- The paid density at a point is approximated by freezing its base coordinate at another paid observation.

The comparison keeps the exact point in the sheet powers. Its uniform
multiplier is the original branch density gain, applied to the actual
powered target displacement and the two original observation allowances.
-/
public theorem readingAt_error_from_anchor (model : rows.BranchPolynomial center stage) (region : Box)
    {point anchorPoint : Canonical} {inside : (neighborhoods.box index).Contains point}
    {anchorInside : (neighborhoods.box index).Contains anchorPoint}
    (coordinate : neighborhoods.Coordinate index point inside)
    (anchor : neighborhoods.Coordinate index anchorPoint anchorInside)
    (contained : region.Contains point) (pointStage anchorStage : Nat) :
    normSq (model.readingAt coordinate pointStage -
      (sheets : Canonical) * ((curve.clearedPolynomial coefficients rows (anchor.paidReading anchorStage)).eval
        point / model.derivative.eval (anchor.paidReading anchorStage))) ≤
      errorGain rows neighborhoods index region *
        (normSq (point ^ sheets - anchorPoint ^ sheets) +
          quarterRadius 1 pointStage + quarterRadius 1 anchorStage) := by
  let paid :=
    normSq (point ^ sheets - anchorPoint ^ sheets) + quarterRadius 1 pointStage + quarterRadius 1 anchorStage
  have paidNonnegative : 0 ≤ paid := add_nonneg (add_nonneg (normSq_nonneg _)
    (quarterRadius_nonneg (by decide) pointStage)) (quarterRadius_nonneg (by decide) anchorStage)
  have display : model.readingAt coordinate pointStage = (sheets : Canonical) *
      ((curve.clearedPolynomial coefficients rows (coordinate.paidReading pointStage)).eval point /
        (GCD.derivative curve.polynomial).eval (coordinate.paidReading pointStage)) := by
    change (sheets : Canonical) *
        ((curve.clearedPolynomial coefficients rows (coordinate.paidReading pointStage)).eval point /
          model.derivative.eval (coordinate.paidReading pointStage)) = _
    rw [model.derivative_eq]
  rw [display, model.derivative_eq]
  cases neighborhoods with
  | mk positive roots preparation realization =>
    cases roots with
    | terminal _ degree =>
      rw [cleared_eval_degree_one rows degree, cleared_eval_degree_one rows degree]
      simp only [Algebra.Field.ExplicitField.div_eq_mul_inv, Gaussian.Basic.zero_mul, Gaussian.Basic.mul_zero,
        Gaussian.Basic.sub_self, normSq_zero]
      exact Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 1) paidNonnegative
    | higher _ _ =>
      let inverse := realization.get index
      let power : Nat.Positive.RootDegree := ⟨sheets, positive⟩
      let firstInside := inverse.fibre.power_inside power point inside
      let lastInside := inverse.fibre.power_inside power anchorPoint anchorInside
      let first := Inverse.Neighborhood.Sample.ofCoordinate (neighborhood := inverse) (inside := firstInside)
        coordinate.original pointStage
      let last := Inverse.Neighborhood.Sample.ofCoordinate (neighborhood := inverse) (inside := lastInside)
        anchor.original anchorStage
      let margin := preparation.2.val.margin
      let motion := 16 * paid / margin
      have movement : normSq (first.reading - last.reading) ≤ motion :=
        paid_movement_le first last (Basic.le_refl _) (Basic.le_refl _)
      have bound := scalar_error_of_delta rows inverse.state.box _ region inverse.state.refinesAmbient
        (curve.clearedPolynomial coefficients rows last.reading) first.reading last.reading point rfl
        first.reading_inside last.reading_inside contained margin inverse.remainder
        preparation.2.val.margin_pos inverse.remainder_eq first.reading_derivative_lower last.reading_derivative_lower
        motion movement
      have remainderNonnegative : 0 ≤ inverse.remainder :=
        inverse.remainder_eq.symm ▸ (Bounds.Box.Taylor.denseTaylorRemainderBound_pos _ _).le
      exact bound.trans (density_le_gain_of_paid rows inverse.state.box region region last.reading_inside
        (Basic.le_refl _) preparation.2.val.margin_pos remainderNonnegative paid paidNonnegative)

/-- The model bounds the original point coefficient at the center's requested residual stage. -/
public theorem error (model : rows.BranchPolynomial center stage) (region : Box)
    {point : Canonical} {inside : (neighborhoods.box index).Contains point}
    (coordinate : neighborhoods.Coordinate index point inside) (contained : region.Contains point) :
    normSq (model.reading coordinate - model.polynomial.eval point) ≤ model.errorBound region :=
  model.errorAt region coordinate contained stage (Nat.le_refl _)

/-- A primitive increment has a quadratic remainder and the uniform paid branch density error.

Both endpoints lie in the same original parameter region. Its model
primitive retains the exact polynomial antiderivative and its existing
quadratic remainder ceiling. The first endpoint uses its original chart
coordinate at the same paid stage.
-/
public theorem primitive_increment_error (model : rows.BranchPolynomial center stage) {region : Box}
    (primitive : Primitive.Certificate.DensePrimitive model.polynomial region)
    {first last : Canonical} {inside : (neighborhoods.box index).Contains first}
    (coordinate : neighborhoods.Coordinate index first inside)
    (firstInside : region.Contains first) (lastInside : region.Contains last) :
    normSq (primitive.value.eval last - primitive.value.eval first - model.reading coordinate * (last - first)) ≤
      2 * (primitive.remainderBound * normSq (last - first) ^ 2 + model.errorBound region * normSq (last - first)) :=
  primitive.increment_bound_of_coefficient_error firstInside lastInside
    ((Gaussian.Norm.Bounds.normSq_sub_symm _ _).trans_le (model.error region coordinate firstInside))

/-- The stage-independent scale for reading the same branch center more accurately on a fixed parameter box.

The retained inverse stream supplies the reading scale. The uniform
cleared numerator, original derivative margin and cached Taylor coefficient
control the effect of that movement on every fixed parameter in the box.
-/
public def centerStageScale (rows : curve.RowPolynomials coefficients)
    (center : neighborhoods.Coordinate index 0 (neighborhoods.zero_inside index))
    (higher : 1 < curve.polynomial.natDegree) (region : Box) : Rational :=
  let margin := (neighborhoods.separation higher).margin
  let gain := densityGain rows (neighborhoods.ambient higher) region margin (neighborhoods.sourceTaylor higher index)
  gain * (margin / 16) * center.paidStream.errorScale

/-- The fixed branch-center variation scale is nonnegative. -/
public theorem centerStageScale_nonnegative (rows : curve.RowPolynomials coefficients)
    (center : neighborhoods.Coordinate index 0 (neighborhoods.zero_inside index))
    (higher : 1 < curve.polynomial.natDegree) (region : Box) :
    0 ≤ centerStageScale rows center higher region := by
  unfold centerStageScale
  exact Arithmetic.mul_nonneg_direct
    (Arithmetic.mul_nonneg_direct (densityGain_positive _ _ _ _ _).le
      (Field.div_nonneg_direct (neighborhoods.separation higher).margin_pos.le (by decide)))
    center.paidStream.errorScale_nonneg

set_option cleanup.letToHave false in
/-- Two paid center polynomials agree to the original geometric rate at every fixed parameter in the box.

Both supplied models retain their actual numerator and denominator values.
The earlier stage measures movement in the same original inverse stream.
The error contains only the center-stage tail.
-/
public theorem center_stage_gap_le {later : Nat}
    (first : rows.BranchPolynomial center stage) (last : rows.BranchPolynomial center later)
    (higher : 1 < curve.polynomial.natDegree) (ordered : stage ≤ later)
    {region : Box} {point : Canonical} (inside : region.Contains point) :
    normSq (last.polynomial.eval point - first.polynomial.eval point) ≤
      quarterRadius (centerStageScale rows center higher region) stage := by
  let ambient := neighborhoods.ambient higher
  let margin := (neighborhoods.separation higher).margin
  let remainder := neighborhoods.sourceTaylor higher index
  let gain := densityGain rows ambient region margin remainder
  let delta := quarterRadius center.paidStream.errorScale stage
  let paid := margin * delta / 16
  have positive := (neighborhoods.separation higher).margin_pos
  have nonnegative : 0 ≤ delta := quarterRadius_nonneg center.paidStream.errorScale_nonneg stage
  have paidNonnegative : 0 ≤ paid := Field.div_nonneg_direct
    (Arithmetic.mul_nonneg_direct positive.le nonnegative) (by decide)
  have movement : normSq (last.centerReading - first.centerReading) ≤ delta := by
    rw [last.centerReading_eq, first.centerReading_eq,
      ← center.paidStream_sample later, ← center.paidStream_sample stage]
    exact center.paidStream.later_close ordered
  have lastFixed := last.center_bounds higher
  have firstFixed := first.center_bounds higher
  have lastDenom := last.denominator_eq.trans
    (congrArg (fun polynomial : CoefficientPolynomial => polynomial.eval last.centerReading) last.derivative_eq)
  have firstDenom := first.denominator_eq.trans
    (congrArg (fun polynomial : CoefficientPolynomial => polynomial.eval first.centerReading) first.derivative_eq)
  have remainderRead : remainder = Bounds.Box.Taylor.denseTaylorRemainderBound curve.polynomial ambient :=
    (neighborhoods.sourceTaylor_eq higher index).trans
      (congrArg (Bounds.Box.Taylor.denseTaylorRemainderBound curve.polynomial)
        (neighborhoods.ambient_eq higher).symm)
  have gap := scalar_error_of_delta rows ambient ambient region (Box.refines_refl ambient)
    first.numerator last.centerReading first.centerReading point first.numerator_eq
    lastFixed.1 firstFixed.1 inside margin remainder positive remainderRead
    (lastFixed.2.trans_eq (congrArg normSq lastDenom)) (firstFixed.2.trans_eq (congrArg normSq firstDenom))
    delta movement
  have paidRead : 16 * paid / margin = delta := by
    calc
      _ = (margin * delta) / margin :=
        congrArg (fun value : Rational => value / margin)
          (Rat.Fraction.Compatibility.scale_mul_div_cancel 16 (margin * delta) (by decide))
      _ = delta := by
        rw [Rat.Fraction.Field.mul_comm margin delta,
          Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.mul_assoc,
          Rat.Fraction.Field.mul_inv_cancel _ positive.ne', Rat.Fraction.Field.mul_one_direct]
  have uniform := density_le_gain_of_paid rows ambient region region firstFixed.1 (Basic.le_refl _)
    positive (neighborhoods.sourceTaylor_positive higher index).le paid paidNonnegative
  change normSq (sheets : Canonical) * quotientBound (2 * rows.xVariationBound ambient region)
    (Bounds.Box.denseEvalNormMajorant (curve.clearedPolynomial coefficients rows first.centerReading) region)
    (normSq ((GCD.derivative curve.polynomial).eval first.centerReading)) margin
    (16 * paid / margin) (4 * remainder * (16 * paid / margin)) ≤ gain * paid at uniform
  rw [paidRead, ← first.numerator_eq] at uniform
  have exactScale : gain * paid = quarterRadius (centerStageScale rows center higher region) stage := by
    unfold paid delta centerStageScale
    rw [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
    simp only [Rat.Fraction.Field.div_eq_mul_inv_direct]
    change gain * (margin * (center.paidStream.errorScale * (1 / 4 : Rational) ^ stage) * 16⁻¹) =
      (gain * (margin * 16⁻¹) * center.paidStream.errorScale) * (1 / 4 : Rational) ^ stage
    ring1
  rw [first.eval point, last.eval point, last.numerator_eq, lastDenom, firstDenom]
  exact (gap.trans uniform).trans_eq exactScale

/-- Both paid center stages above one reported floor obey that floor's variation allowance.

The two original center models may arrive in either stage order.
Each comparison uses their actual cached readings.
-/
public theorem center_stage_gap_of_floors_le {later floor : Nat}
    (first : rows.BranchPolynomial center stage) (last : rows.BranchPolynomial center later)
    (higher : 1 < curve.polynomial.natDegree) (firstFloor : floor ≤ stage) (lastFloor : floor ≤ later)
    {region : Box} {point : Canonical} (inside : region.Contains point) :
    normSq (last.polynomial.eval point - first.polynomial.eval point) ≤
      quarterRadius (centerStageScale rows center higher region) floor := by
  have nonnegative := centerStageScale_nonnegative rows center higher region
  rcases Nat.le_total stage later with order | order
  · exact (first.center_stage_gap_le last higher order inside).trans
      (quarterRadius_antitone nonnegative firstFloor)
  · exact ((Gaussian.Norm.Bounds.normSq_sub_symm _ _).trans_le
      (last.center_stage_gap_le first higher order inside)).trans
      (quarterRadius_antitone nonnegative lastFloor)

end Purelib.Curves.Superelliptic.Curve.RowPolynomials.BranchPolynomial
