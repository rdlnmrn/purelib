module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Connection.Angular
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Euler.Chain.PeriodFrame.Side
public import Purelib.Geometry.Plane.Metric.Turning.Period
import Purelib.Geometry.Plane.Metric.Turning.Period.Corner
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Calibration of the original contact's moving first-axis metric frame -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Field Gram)
open Purelib.Geometry.Rational.Plane
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs (PeriodFrame)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature densityDerivative)

variable {level : Sparse Rational 2} {source} {cell : ClipCell level source} {depth : Nat}

/-- The same original level direction and its product-rule variation in the calibrated physical metric frame.

Both entries use one original sample, including its physical position
and both original derivatives. There is no choice of contact clock in
these two frame vectors.
-/
@[expose] public def contactFrameJet (level height : Sparse Rational 2) (grid : Quadrature)
    (tag : Canonical) :
    Pair Rational 1 × Pair Rational 1 :=
  let point : Point Rational := ⟨tag.re, tag.im⟩
  let velocity := levelVelocity level point
  let acceleration := levelAcceleration level point
  let metric := polynomialMetric height
  let data := Field.Differential.ofPoint (Field.Expressions.ofMetric metric) point
    (polynomialMetric_admitted height point)
  let row := data.form.matrix
  let variation := data.firstVariation velocity
  let determinant := data.form.determinant
  let speed := velocity.x * data.determinantDerivative 0 + velocity.y * data.determinantDerivative 1
  let quarter := grid.read 1
  let scale := grid.density determinant / quarter
  let scaleTangent := quarter⁻¹ * Cell.taggedReading grid.cells (densityDerivative determinant) * speed
  let frame := data.form.calibratedDirection grid ⟨1, 0⟩ velocity
  let tangent : Pair Rational 1 :=
    ⟨variation.a * velocity.x + variation.b * velocity.y + (row.a * acceleration.x + row.b * acceleration.y),
      scale * acceleration.y + scaleTangent * velocity.y⟩
  (frame, tangent)

/-- The first component of the actual jet is the calibrated Gram action on the same original velocity. -/
public theorem contactFrameJet_direction (level height : Sparse Rational 2) (grid : Quadrature) (tag : Canonical) :
    let point : Point Rational := ⟨tag.re, tag.im⟩
    (contactFrameJet level height grid tag).1 =
      ((polynomialMetric height).formAt point).calibratedDirection grid ⟨1, 0⟩ (levelVelocity level point) := by
  let point : Point Rational := ⟨tag.re, tag.im⟩
  let metric := polynomialMetric height
  let data := Field.Differential.ofPoint (Field.Expressions.ofMetric metric) point
    (polynomialMetric_admitted height point)
  unfold contactFrameJet
  change data.form.calibratedDirection grid ⟨1, 0⟩ (levelVelocity level point) =
    (metric.formAt point).calibratedDirection grid ⟨1, 0⟩ (levelVelocity level point)
  rw [data.form_eq]

/-- Ordinary turning of the actual calibrated contact frame, read in full turns on its original transverse clock. -/
@[expose] public def contactClockFramedAngular (piece : ContactPiece cell depth)
    (height : Sparse Rational 2) (grid : Quadrature) (tag : Canonical) : Rational :=
  let jet := contactFrameJet level height grid tag
  Turn.Differential.eta jet.1 jet.2 *
    (grid.read 1 / (contactClockSpeed piece tag * grid.fullTurnDenominator))

/-- The quarter-normalized frame rate uses the same full-turn and transverse units as the original contact source. -/
private theorem framedClockFactor_eq (grid : Quadrature) (clock : Rational) (positive : 0 < clock) :
    grid.read 1 / (clock * grid.fullTurnDenominator) = (4 * clock * grid.read 1)⁻¹ := by
  let quarter := grid.read 1
  have quarterPositive := (show (0 : Rational) < 1 by decide +kernel).trans_le grid.one_le_read_one
  have fullPositive := (show (0 : Rational) < 4 by decide +kernel).trans_le grid.four_le_fullTurnDenominator
  have first := Arithmetic.mul_pos_direct positive fullPositive
  have last := Arithmetic.mul_pos_direct
    (Arithmetic.mul_pos_direct (show (0 : Rational) < 4 by decide +kernel) positive) quarterPositive
  change quarter / (clock * grid.fullTurnDenominator) = (4 * clock * quarter)⁻¹
  have reciprocal : 1 / (4 * clock * quarter) = (4 * clock * quarter)⁻¹ := by
    rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.one_mul]
  rw [← reciprocal]
  apply Fraction.Field.div_eq_div_of_cross_mul first.ne' last.ne'
  change quarter * (4 * clock * quarter) = 1 * (clock * (4 * quarter ^ 2))
  ring1

/-- The original variable-metric angular coefficient and ordinary calibrated frame differ by a dyadic period budget.

Both readings use the actual physical point and its original first and
second jets. The period-law defect contributes the original determinant
speed. The square-law defect contributes the original unweighted
angular coefficient. Division by the positive transverse clock converts
the comparison to the exact original contact reading units.
-/
public theorem contactClockFramedAngular_error_le (piece : ContactPiece cell depth)
    (height : Sparse Rational 2) (grid : Quadrature) (tag : Canonical)
    (inside : cell.sample.box.Contains tag) (domain : Interval.Bounds)
    (domainPositive : 0 < domain.lower) (containsOne : domain.Contains 1)
    (covered : domain.Contains ((polynomialMetric height).formAt ⟨tag.re, tag.im⟩).determinant)
    (speedUpper angularUpper : Rational) :
    let point : Point Rational := ⟨tag.re, tag.im⟩
    let velocity := levelVelocity level point
    let acceleration := levelAcceleration level point
    let metric := polynomialMetric height
    let data := Field.Differential.ofPoint (Field.Expressions.ofMetric metric) point
      (polynomialMetric_admitted height point)
    let row := data.form.matrix
    let variation := data.firstVariation velocity
    let determinant := data.form.determinant
    let speed := velocity.x * data.determinantDerivative 0 + velocity.y * data.determinantDerivative 1
    let position : Pair Rational determinant := ⟨row.a * velocity.x + row.b * velocity.y, velocity.y⟩
    let tangent : Pair Rational determinant :=
      ⟨variation.a * velocity.x + variation.b * velocity.y + (row.a * acceleration.x + row.b * acceleration.y),
        acceleration.y⟩
    Fraction.abs speed ≤ speedUpper →
    Fraction.abs (Turn.Differential.VariableParameter.eta position tangent speed) ≤ angularUpper →
    Fraction.abs (contactClockFramedAngular piece height grid tag -
      (contactClockTurning height piece grid tag - contactClockConnection piece height grid tag)) ≤
      (1 / 2 : Rational) ^ grid.depth *
        (PeriodFrame.sideComparisonBudget domain speedUpper angularUpper / (4 * contactClockSpeed piece tag)) := by
  let point : Point Rational := ⟨tag.re, tag.im⟩
  let velocity := levelVelocity level point
  let acceleration := levelAcceleration level point
  let metric := polynomialMetric height
  let data := Field.Differential.ofPoint (Field.Expressions.ofMetric metric) point
    (polynomialMetric_admitted height point)
  let row := data.form.matrix
  let variation := data.firstVariation velocity
  let determinant := data.form.determinant
  let speed := velocity.x * data.determinantDerivative 0 + velocity.y * data.determinantDerivative 1
  let position : Pair Rational determinant := ⟨row.a * velocity.x + row.b * velocity.y, velocity.y⟩
  let tangent : Pair Rational determinant :=
    ⟨variation.a * velocity.x + variation.b * velocity.y + (row.a * acceleration.x + row.b * acceleration.y),
      acceleration.y⟩
  let quarter := grid.read 1
  let scale := grid.density determinant / quarter
  let scaleTangent := quarter⁻¹ * Cell.taggedReading grid.cells (densityDerivative determinant) * speed
  let image : Pair Rational 1 := ⟨position.re, scale * position.im⟩
  let imageTangent : Pair Rational 1 := ⟨tangent.re, scale * tangent.im + scaleTangent * position.im⟩
  let native := Turn.Differential.VariableParameter.eta position tangent speed
  let framed := Turn.Differential.eta image imageTangent
  let clock := contactClockSpeed piece tag
  let factor := quarter / (clock * grid.fullTurnDenominator)
  let budget := PeriodFrame.sideComparisonBudget domain speedUpper angularUpper
  let step := (1 / 2 : Rational) ^ grid.depth
  change Fraction.abs speed ≤ speedUpper → Fraction.abs native ≤ angularUpper → _
  intro speedBound angleBound
  have determinantInside : domain.Contains determinant := by
    change domain.Contains data.form.determinant
    rw [data.form_eq]
    exact covered
  have positionNonzero : position ≠ 0 := by
    intro zero
    have vertical : velocity.y = 0 := congrArg Pair.im zero
    have horizontal : row.a * velocity.x + row.b * velocity.y = 0 := congrArg Pair.re zero
    rw [vertical, Fraction.Field.mul_zero_direct, add_zero] at horizontal
    have firstZero := Fraction.mul_left_cancel_of_nonzero data.positive.1.ne'
      (horizontal.trans (Fraction.Field.mul_zero_direct _).symm)
    exact contactVelocity_ne_zero piece inside (Point.ext firstZero vertical)
  have parameterPositive := domainPositive.trans_le determinantInside.1
  have derivativePaid := grid.derivativeRatio_error_le parameterPositive quarter⁻¹ speed
    (grid.parameter_law_error domainPositive containsOne.1 determinantInside.1)
  have derivativeRead :
      Fraction.abs (scaleTangent - scale * (speed / (2 * determinant))) ≤
        Fraction.abs (quarter⁻¹ * speed / 2) *
          (step * ((domain.lower / 2)⁻¹ ^ 2 * (5 + 3 * determinant))) := by
    have scaleRead : scale = quarter⁻¹ * grid.density determinant := by
      unfold scale
      rw [Fraction.Field.div_eq_mul_inv_direct]
      ring1
    rw [scaleRead]
    exact derivativePaid
  have angularPaid : Fraction.abs (framed - scale * native) ≤ step * budget :=
    PeriodFrame.calibratedEta_error_le grid domain domainPositive containsOne determinantInside position tangent
      positionNonzero speed scaleTangent speedUpper angularUpper speedBound angleBound derivativeRead
  have clockPositive : 0 < clock :=
    (piece.port_regular false).trans_le (piece.port_derivative_inside false inside).1
  have quarterPositive : 0 < quarter :=
    (show (0 : Rational) < 1 by decide +kernel).trans_le grid.one_le_read_one
  have fourClock : 0 < 4 * clock :=
    Arithmetic.mul_pos_direct (show (0 : Rational) < 4 by decide +kernel) clockPositive
  have factorPositive : 0 < factor := by
    change 0 < quarter / (clock * grid.fullTurnDenominator)
    rw [framedClockFactor_eq grid clock clockPositive]
    exact Field.inv_pos_direct (Arithmetic.mul_pos_direct fourClock quarterPositive)
  have factorLe : factor ≤ (4 * clock)⁻¹ := by
    change quarter / (clock * grid.fullTurnDenominator) ≤ _
    rw [framedClockFactor_eq grid clock clockPositive]
    refine Field.inv_le_inv_of_pos_direct fourClock ?_
    change 4 * clock ≤ (4 * clock) * quarter
    exact (Fraction.Field.mul_one_direct (4 * clock)).symm.trans_le
      (Arithmetic.mul_le_mul_of_nonneg_left_direct grid.one_le_read_one fourClock.le)
  have framedRead : contactClockFramedAngular piece height grid tag = framed * factor := by
    unfold contactClockFramedAngular contactFrameJet
    dsimp only
    rw [Gram.calibratedDirection_axis]
  have actual := contactClockAngular_eq_eta piece height grid tag inside
  have physicalRead : contactClockTurning height piece grid tag - contactClockConnection piece height grid tag =
      (scale * native) * factor := by
    change _ = (grid.density determinant * native / clock) / grid.fullTurnDenominator at actual
    rw [actual]
    unfold scale factor
    simp only [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_mul_direct]
    calc
      _ = (grid.density determinant * native * (quarter⁻¹ * quarter)) *
          (clock⁻¹ * grid.fullTurnDenominator⁻¹) := by
        rw [Fraction.Field.inv_mul_cancel quarter quarterPositive.ne']
        ring1
      _ = _ := by ring1
  rw [framedRead, physicalRead, show framed * factor - (scale * native) * factor =
    (framed - scale * native) * factor by ring1, Bounds.Abs.abs_mul_direct,
    Bounds.Abs.abs_of_nonnegative factorPositive.le]
  have nonnegative := (Arithmetic.abs_nonneg_direct _).trans angularPaid
  exact (Arithmetic.mul_le_mul_direct angularPaid factorLe factorPositive.le nonnegative).trans_eq (by
    dsimp only [step, budget, clock]
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1)

/-- The original sample supplies its own grid-independent coefficient for the calibrated angular error.

The induced graph determinant has unit floor. The actual determinant
speed, original angular rate, and strictly positive accepted clock
supply the remaining quantities at the same retained physical sample.
-/
public def contactClockFramedAngularPayment (piece : ContactPiece cell depth)
    (height : Sparse Rational 2) (grid : Quadrature) (tag : Canonical) (inside : cell.sample.box.Contains tag) :
    {fee : Rational // 0 ≤ fee ∧
      Fraction.abs (contactClockFramedAngular piece height grid tag -
        (contactClockTurning height piece grid tag - contactClockConnection piece height grid tag)) ≤
        (1 / 2 : Rational) ^ grid.depth * fee} := by
  let point : Point Rational := ⟨tag.re, tag.im⟩
  let velocity := levelVelocity level point
  let acceleration := levelAcceleration level point
  let metric := polynomialMetric height
  let data := Field.Differential.ofPoint (Field.Expressions.ofMetric metric) point
    (polynomialMetric_admitted height point)
  let row := data.form.matrix
  let variation := data.firstVariation velocity
  let determinant := data.form.determinant
  let speed := velocity.x * data.determinantDerivative 0 + velocity.y * data.determinantDerivative 1
  let position : Pair Rational determinant := ⟨row.a * velocity.x + row.b * velocity.y, velocity.y⟩
  let tangent : Pair Rational determinant :=
    ⟨variation.a * velocity.x + variation.b * velocity.y + (row.a * acceleration.x + row.b * acceleration.y),
      acceleration.y⟩
  let angular := Turn.Differential.VariableParameter.eta position tangent speed
  have determinantFloor : 1 ≤ determinant := by
    change 1 ≤ data.form.determinant
    rw [data.form_eq, polynomialMetric_formAt]
    exact gram_determinant_floor _
  let domain : Interval.Bounds := ⟨1, determinant, determinantFloor⟩
  have covered : domain.Contains ((polynomialMetric height).formAt point).determinant := by
    rw [← data.form_eq]
    exact ⟨determinantFloor, le_rfl⟩
  let fee := PeriodFrame.sideComparisonBudget domain (Fraction.abs speed) (Fraction.abs angular) /
    (4 * contactClockSpeed piece tag)
  have paid := contactClockFramedAngular_error_le piece height grid tag inside domain
    (show (0 : Rational) < 1 by decide +kernel) ⟨le_rfl, determinantFloor⟩ covered
    (Fraction.abs speed) (Fraction.abs angular) (le_rfl) (le_rfl)
  let step := (1 / 2 : Rational) ^ grid.depth
  have stepPositive : 0 < step := Arithmetic.pow_pos_direct (by decide +kernel) _
  have nonnegative : 0 ≤ fee := by
    apply Arithmetic.le_of_mul_le_mul_right_direct (c := step) _ stepPositive
    calc
      _ = 0 := by ring1
      _ ≤ step * fee := (Arithmetic.abs_nonneg_direct _).trans paid
      _ = _ := by ring1
  exact ⟨fee, nonnegative, paid⟩

end Purelib.Geometry.Surfaces.Implicit.Graph
