module

public import Purelib.RootIsolation.Track.Inverse.CoordinateSamples
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box.FixedSlope
import Purelib.Geometry.Rational.Box.Interior
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Gaussian.Norm.OneAdd
import Purelib.Data.Gaussian.Field
import Purelib.Polynomial.Dense.Gaussian.Substitution.Composition
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-! # Fixed-slope polynomial models of an original local inverse -/

namespace Purelib.RootIsolation.Track.Inverse.Neighborhood

open Purelib.Data
open Gaussian.Basic (Canonical)
open Gaussian.Norm.Basic (normSq normSq_nonneg)
open Rat.Fraction (Rational)
open Rat.Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box
open Purelib.Geometry.Rational.Box.Square.Centered
open Purelib.Polynomial
open Dense.Basic (DensePolynomial)
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Dense.Gaussian.Substitution.Composition (compose eval_compose)
open Dense.Gaussian.Bounds.Box
open Purelib.RootIsolation.Owner.Local.Fibre.Neighborhood (Coordinate)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Approximation.Rational.Geometric.Search (Selection)
open Purelib.Riemann.RootContinuation

variable {polynomial : CoefficientPolynomial} {ambient : Box}
  {track : Track.Basic.WindingOneTrack polynomial ambient}
  {separation : Dense.Gaussian.Derivative.Separation.Basic.Certificate polynomial ambient}
  {neighborhood : Neighborhood track separation}
  {zeroInside : neighborhood.fibre.box.Contains 0}

set_option genInjectivity false in
/-- A fixed-slope anchor retaining one paid reading of the original zero-target inverse.

The inset square is centered at that reading. The original derivative
margin and cached ambient Taylor bound pay contraction throughout the
square. The same radius fixes the target and reading accuracy budgets.
-/
public structure FixedSlopeAnchor (center : Coordinate neighborhood.fibre 0 zeroInside) where
  /-- Half-width of the square centered at the retained inverse reading. -/
  radius : Rational
  /-- Positive half-width of the retained square. -/
  radiusPositive : 0 < radius
  /-- The paid observation index of the original center. -/
  stage : Nat
  /-- The same original coordinate and its paid derivative-floor reading. -/
  sample : Sample neighborhood 0 zeroInside stage
  /-- The retained observation uses the supplied coordinate cache. -/
  sample_eq : sample.1 = center
  /-- The original radius pays the residual at the saved center observation. -/
  paid : quarterRadius 1 stage ≤ separation.margin * radius ^ 2 / 256
  /-- The same centered square fits inside the original inverse source. -/
  source : (BoxTransport.centeredBox sample.reading radius radiusPositive.le).Refines neighborhood.state.box
  /-- Its diagonal pays the original fixed-derivative contraction bound. -/
  contraction : 10 * Taylor.denseTaylorRemainderBound polynomial ambient *
    (BoxTransport.centeredBox sample.reading radius radiusPositive.le).diagonalSq / separation.margin ≤ 1 / 4

constructive_injectivity FixedSlopeAnchor

namespace FixedSlopeAnchor

variable {center : Coordinate neighborhood.fibre 0 zeroInside}

/-- Read the inset square centered at the retained original inverse reading. -/
@[expose] public def box (anchor : FixedSlopeAnchor center) : Box :=
  BoxTransport.centeredBox anchor.sample.reading anchor.radius anchor.radiusPositive.le

/-- The squared-norm budget for a nearby target and each paid inverse reading. -/
@[expose] public def targetBudget (anchor : FixedSlopeAnchor center) : Rational :=
  separation.margin * anchor.radius ^ 2 / 256

/-- The original positive margin and radius give a positive finite-target budget. -/
public theorem targetBudget_positive (anchor : FixedSlopeAnchor center) : 0 < anchor.targetBudget :=
  Field.div_pos_direct (Arithmetic.mul_pos_direct separation.margin_pos
    (Arithmetic.pow_pos_direct anchor.radiusPositive 2)) (show (0 : Rational) < 256 by decide +kernel)

/-- Every point in a strictly inset box inherits its minimum outer side gap. -/
private theorem firstGap_le {inner outer : Box} {point : Canonical} (inside : inner.Contains point) :
    Interior.strictBoxGap inner outer ≤ Interior.strictCoordinateGap outer point := by
  unfold Interior.strictBoxGap Interior.strictCoordinateGap
  exact Basic.min_le_min (Arithmetic.sub_le_sub_right_direct inside.1 _)
    (Basic.min_le_min (Arithmetic.sub_le_sub_left_direct inside.2.1 _)
      (Basic.min_le_min (Arithmetic.sub_le_sub_right_direct inside.2.2.1 _)
        (Arithmetic.sub_le_sub_left_direct inside.2.2.2 _)))

/-- A centered source square satisfying the scalar radius budget pays fixed-slope contraction. -/
private theorem centered_contraction (point : Canonical) {radius coefficient margin : Rational}
    (radiusNonnegative : 0 ≤ radius) (marginPositive : 0 < margin)
    (scaled : radius ^ 2 * (320 * coefficient) ≤ margin) :
    10 * coefficient * (BoxTransport.centeredBox point radius radiusNonnegative).diagonalSq / margin ≤ 1 / 4 := by
  rw [BoxTransport.centeredBox_diagonalSq]
  apply (Field.div_le_iff_pos marginPositive).mpr
  calc
    _ = (radius ^ 2 * (320 * coefficient)) * (4 : Rational)⁻¹ := by
      calc
        _ = (radius ^ 2 * coefficient) * 80 := by ring1
        _ = (radius ^ 2 * coefficient) * (320 * (4 : Rational)⁻¹) := by
          rw [show (320 : Rational) * 4⁻¹ = 80 by decide +kernel]
        _ = _ := by ring1
    _ ≤ margin * (4 : Rational)⁻¹ :=
      Arithmetic.mul_le_mul_of_nonneg_right_direct scaled (by decide)
    _ = _ := by
      simp only [Rat.Fraction.Field.div_eq_mul_inv_direct, one_mul]
      ring1

/-- Choose the inset contraction square and its anchor from one original zero-target inverse cache.

The first strict state supplies a fixed positive margin before the reading
stage is chosen. The same finite stage payment enters that strict state and
pays the zero-target residual for the computed inset radius.
-/
public def prepare (center : Coordinate neighborhood.fibre 0 zeroInside) : FixedSlopeAnchor center := by
  let inner := (center.state 1).box
  let gap := Interior.strictBoxGap inner neighborhood.state.box
  have strict := CoordinateSamples.first_state_strict center
  have gapPositive : 0 < gap := Interior.strictBoxGap_pos strict
  let coefficient := neighborhood.remainder
  have coefficientPositive : 0 < coefficient := by
    change 0 < neighborhood.remainder
    rw [neighborhood.remainder_eq]
    exact Taylor.denseTaylorRemainderBound_pos polynomial ambient
  have divisor : 0 < 320 * coefficient :=
    Arithmetic.mul_pos_direct (show (0 : Rational) < 320 by decide +kernel) coefficientPositive
  let radius := min (gap / 4) (min 1 (separation.margin / (320 * coefficient)))
  have radiusPositive : 0 < radius := Basic.lt_min (Field.div_pos_direct gapPositive (by decide))
    (Basic.lt_min (by decide) (Field.div_pos_direct separation.margin_pos divisor))
  let budget := separation.margin * radius ^ 2 / 256
  have budgetPositive : 0 < budget := Field.div_pos_direct
    (Arithmetic.mul_pos_direct separation.margin_pos (Arithmetic.pow_pos_direct radiusPositive 2))
    (show (0 : Rational) < 256 by decide +kernel)
  let requested : Rational := min (CoherentRoot.scale center.source) budget
  let selection : Selection 1 0 requested := Selection.build 1 (by decide) 0 requested
    (Basic.lt_min (CoherentRoot.scale_positive center.source) budgetPositive)
  let sample : Sample neighborhood 0 zeroInside selection.stage := Sample.ofCoordinate center selection.stage
  have smallRequest : quarterRadius 1 selection.stage < requested :=
    selection.later_accurate (Nat.le_refl selection.stage)
  have inside : inner.Contains sample.reading := sample.reading_inside_first_state
    (smallRequest.trans_le (Basic.min_le_left _ _))
  have radiusLtGap : radius < gap := (Basic.min_le_left _ _).trans_lt
    ((Field.div_lt_iff_pos (by decide : (0 : Rational) < 4)).mpr (by
      have grow := Arithmetic.mul_lt_mul_of_pos_left_direct gapPositive
        (show (1 : Rational) < 4 by decide)
      exact (Rat.Fraction.Field.mul_one_direct gap).symm.trans_lt grow))
  have source : (BoxTransport.centeredBox sample.reading radius radiusPositive.le).Refines neighborhood.state.box :=
    Refinement.StrictInterior.refines (Interior.centeredBox_strictInterior radiusPositive.le
      (radiusLtGap.trans_le (firstGap_le (outer := neighborhood.state.box) inside)))
  have radiusLeOne : radius ≤ 1 := (Basic.min_le_right _ _).trans (Basic.min_le_left _ _)
  have squaredLe : radius ^ 2 ≤ radius := by
    rw [pow_two]
    exact (Arithmetic.mul_le_mul_of_nonneg_left_direct radiusLeOne radiusPositive.le).trans_eq
      (Rat.Fraction.Field.mul_one_direct _)
  have radiusPaid : radius ≤ separation.margin / (320 * coefficient) :=
    (Basic.min_le_right _ _).trans (Basic.min_le_right _ _)
  have scaled : radius ^ 2 * (320 * coefficient) ≤ separation.margin :=
    (Field.le_div_iff_pos divisor).mp (squaredLe.trans radiusPaid)
  have contraction := centered_contraction sample.reading radiusPositive.le separation.margin_pos scaled
  have paid : quarterRadius 1 selection.stage ≤ separation.margin * radius ^ 2 / 256 :=
    smallRequest.le.trans (Basic.min_le_right _ _)
  refine {
    radius := radius
    radiusPositive := radiusPositive
    stage := selection.stage
    sample := sample
    sample_eq := rfl
    paid := paid
    source := source
    contraction := ?_ }
  rw [← neighborhood.remainder_eq]
  exact contraction

variable {target : Canonical} {inside : neighborhood.fibre.box.Contains target} {stage : Nat}

/-- Every paid nearby original inverse sample fits the quarter-radius disk about the retained anchor.

The original inverse movement theorem charges the same target norm and
both paid residuals. All three allowances use the same prepared radius.
-/
public theorem reading_near (anchor : FixedSlopeAnchor center) (reading : Sample neighborhood target inside stage)
    (targetPaid : normSq target ≤ anchor.targetBudget) (paid : quarterRadius 1 stage ≤ anchor.targetBudget) :
    normSq (reading.reading - anchor.sample.reading) ≤ anchor.radius ^ 2 / 4 := by
  let clock := reading.1.derivativeIndex reading.2.val
  have original := sample_inverse_bound reading.1 anchor.sample.1 clock anchor.sample.2.val
  rw [Gaussian.Basic.sub_zero] at original
  have sum := Arithmetic.add_le_add_direct
    (Arithmetic.add_le_add_direct targetPaid (reading.2.property.trans paid))
    (anchor.sample.2.property.trans anchor.paid)
  apply original.trans
  calc
    _ ≤ 16 * (anchor.targetBudget + anchor.targetBudget + anchor.targetBudget) / separation.margin :=
      Arithmetic.mul_le_mul_of_nonneg_right_direct
        (Arithmetic.mul_le_mul_of_nonneg_left_direct sum (by decide))
        (Field.inv_pos_direct separation.margin_pos).le
    _ ≤ anchor.radius ^ 2 / 4 := by
      apply (Field.div_le_iff_pos separation.margin_pos).mpr
      unfold targetBudget
      have three : (16 : Rational) * (3 / 256) ≤ 1 / 4 := by decide +kernel
      have scaled := Arithmetic.mul_le_mul_of_nonneg_left_direct three
        (Arithmetic.mul_nonneg_direct separation.margin_pos.le (Arithmetic.sq_nonneg_direct anchor.radius))
      calc
        _ = (separation.margin * anchor.radius ^ 2) * (16 * (3 / 256)) := by
          simp only [Rat.Fraction.Field.div_eq_mul_inv_direct]
          ring1
        _ ≤ (separation.margin * anchor.radius ^ 2) * (1 / 4) := scaled
        _ = _ := by
          simp only [Rat.Fraction.Field.div_eq_mul_inv_direct, one_mul]
          ring1

/-- The closed disk around a paid nearby reading fits in the same selected inset square. -/
private theorem disk_inside (anchor : FixedSlopeAnchor center) {root point : Canonical}
    (rootNear : normSq (root - anchor.sample.reading) ≤ anchor.radius ^ 2 / 4)
    (pointNear : normSq (point - root) ≤ anchor.radius ^ 2 / 4) : anchor.box.Contains point := by
  apply centeredBox_contains_of_normSq_sub_le anchor.radiusPositive.le
  rw [show point - anchor.sample.reading = (point - root) + (root - anchor.sample.reading) by ring1]
  calc
    _ ≤ 2 * (normSq (point - root) + normSq (root - anchor.sample.reading)) :=
      Gaussian.Norm.Bounds.normSq_add_le_two _ _
    _ ≤ 2 * (anchor.radius ^ 2 / 4 + anchor.radius ^ 2 / 4) :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct pointNear rootNear) (by decide)
    _ = anchor.radius ^ 2 * (4 * (4 : Rational)⁻¹) := by
      simp only [Rat.Fraction.Field.div_eq_mul_inv_direct]
      ring1
    _ = _ := by rw [show (4 : Rational) * 4⁻¹ = 1 by decide +kernel, Rat.Fraction.Field.mul_one_direct]

/-- Form the polynomial inverse model centered at the one original paid zero-target sample. -/
public def approximation (anchor : FixedSlopeAnchor center) (targets : CoefficientPolynomial)
    (steps : Nat) : CoefficientPolynomial :=
  Inverse.fixedSlopePolynomialSteps polynomial targets
    ((Dense.Gaussian.GCD.derivative polynomial).eval anchor.sample.reading)⁻¹ anchor.sample.reading steps

/-- At a paid target the single retained polynomial approximates the original inverse coordinate reading.

Both the polynomial evaluation and the original paid reading belong to the
same selected inset square. Increasing the polynomial depth or paying a
later inverse reading brings the certified error down independently.
-/
public theorem approximation_error_le (anchor : FixedSlopeAnchor center) (targets : CoefficientPolynomial)
    (point : Canonical) (steps : Nat)
    {targetInside : neighborhood.fibre.box.Contains (targets.eval point)}
    (reading : Sample neighborhood (targets.eval point) targetInside stage)
    (targetPaid : normSq (targets.eval point) ≤ anchor.targetBudget)
    (paid : quarterRadius 1 stage ≤ anchor.targetBudget) :
    let approximation := (anchor.approximation targets steps).eval point
    anchor.box.Contains approximation ∧
      normSq (approximation - reading.reading) ≤
        (1 / 2) ^ steps * (anchor.radius ^ 2 / 4) + 4 * (quarterRadius 1 stage / separation.margin) := by
  let radiusSq := anchor.radius ^ 2 / 4
  have originalNear := anchor.reading_near reading targetPaid paid
  have selfNear : normSq (reading.reading - reading.reading) ≤ radiusSq := by
    rw [Gaussian.Basic.sub_self, Gaussian.Norm.Basic.normSq_zero]
    exact Field.div_nonneg_direct (Arithmetic.sq_nonneg_direct _) (by decide)
  have rootInside := anchor.disk_inside originalNear selfNear
  have centerInside : anchor.box.Contains anchor.sample.reading :=
    (centeredBox_strict_center anchor.sample.reading anchor.radiusPositive).contains
  have startBound : normSq (anchor.sample.reading - reading.reading) ≤ radiusSq :=
    (Gaussian.Norm.Bounds.normSq_sub_symm _ _).trans_le originalNear
  have residual : normSq (targets.eval point - polynomial.eval reading.reading) ≤ quarterRadius 1 stage :=
    (Gaussian.Norm.Bounds.normSq_sub_symm _ _).trans_le reading.reading_residual
  have quotient : quarterRadius 1 stage / separation.margin ≤ anchor.radius ^ 2 / 256 := by
    apply (Field.div_le_iff_pos separation.margin_pos).mpr
    exact paid.trans_eq (by
      unfold targetBudget
      simp only [Rat.Fraction.Field.div_eq_mul_inv_direct]
      ring1)
  have diskPaid : 4 * (quarterRadius 1 stage / separation.margin) ≤ radiusSq := by
    apply (Arithmetic.mul_le_mul_of_nonneg_left_direct quotient (by decide)).trans
    have quarter : (4 : Rational) * 256⁻¹ ≤ 4⁻¹ := by decide +kernel
    calc
      _ = anchor.radius ^ 2 * (4 * 256⁻¹) := by rw [Rat.Fraction.Field.div_eq_mul_inv_direct]; ring1
      _ ≤ radiusSq := Arithmetic.mul_le_mul_of_nonneg_left_direct quarter (Arithmetic.sq_nonneg_direct _)
  have approximation := Inverse.fixedSlopePolynomialSteps_error_le polynomial targets
    (anchor.source.trans neighborhood.state.refinesAmbient) centerInside rootInside separation.margin_pos
    anchor.sample.reading_derivative_lower anchor.contraction residual (fun _ => anchor.disk_inside originalNear)
    startBound diskPaid steps
  exact ⟨anchor.disk_inside originalNear approximation.1, approximation.2⟩

/-- The inset square pays the derivative correction and a positive floor for the new denominator.

The original derivative at the saved center is the common slope. The
Taylor bound compares the derivative at any point of the same square,
including points produced by the polynomial inverse approximation.
-/
public theorem derivative_bounds (anchor : FixedSlopeAnchor center) {point : Canonical}
    (pointInside : anchor.box.Contains point) :
    let derivative := Dense.Gaussian.GCD.derivative polynomial
    let slope := derivative.eval anchor.sample.reading
    let denominator := derivative.eval point
    normSq (1 - denominator * slope⁻¹) ≤ 1 / 4 ∧ separation.margin / 4 ≤ normSq denominator := by
  let derivative := Dense.Gaussian.GCD.derivative polynomial
  let slope := derivative.eval anchor.sample.reading
  let denominator := derivative.eval point
  let coefficient := Taylor.denseTaylorRemainderBound polynomial ambient
  let correction := 1 - denominator * slope⁻¹
  have centerInside : anchor.box.Contains anchor.sample.reading :=
    (centeredBox_strict_center anchor.sample.reading anchor.radiusPositive).contains
  have refines : anchor.box.Refines ambient := anchor.source.trans neighborhood.state.refinesAmbient
  have slopeLower : separation.margin ≤ normSq slope := anchor.sample.reading_derivative_lower
  have slopePositive := separation.margin_pos.trans_le slopeLower
  have slopeNonzero : slope ≠ 0 := by
    intro zero
    rw [zero, Gaussian.Norm.Basic.normSq_zero] at slopePositive
    exact (by decide : ¬ (0 : Rational) < 0) slopePositive
  have cancel := Gaussian.Basic.Canonical.mul_inv_cancel slope slopeNonzero
  have normalized : correction = (slope - denominator) / slope := by
    change 1 - denominator * slope⁻¹ = (slope - denominator) * slope⁻¹
    calc
      _ = slope * slope⁻¹ - denominator * slope⁻¹ := by rw [cancel]
      _ = _ := by ring1
  have squareNonnegative := anchor.box.diagonalSq_nonneg
  have coefficientNonnegative := (Taylor.denseTaylorRemainderBound_pos polynomial ambient).le
  have difference := Taylor.normSq_derivative_sub_le_four_mul_taylor polynomial
    (refines.contains centerInside) (refines.contains pointInside)
  have differenceBound : normSq (slope - denominator) ≤ 4 * coefficient * anchor.box.diagonalSq :=
    difference.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct
      (anchor.box.normSq_sub_le_diagonalSq centerInside pointInside)
      (Arithmetic.mul_nonneg_direct (by decide) coefficientNonnegative))
  have correctionPaid : normSq correction ≤ 1 / 4 := by
    rw [normalized, Gaussian.Field.normSq_div _ _ slopeNonzero]
    calc
      _ ≤ (4 * coefficient * anchor.box.diagonalSq) / normSq slope :=
        Arithmetic.mul_le_mul_of_nonneg_right_direct differenceBound (Field.inv_pos_direct slopePositive).le
      _ ≤ (4 * coefficient * anchor.box.diagonalSq) / separation.margin :=
        Field.div_le_div_of_nonneg_left_direct ((normSq_nonneg _).trans differenceBound)
          separation.margin_pos slopeLower
      _ ≤ (10 * coefficient * anchor.box.diagonalSq) / separation.margin := by
        apply Arithmetic.mul_le_mul_of_nonneg_right_direct _ (Field.inv_pos_direct separation.margin_pos).le
        exact Arithmetic.mul_le_mul_of_nonneg_right_direct
          (Arithmetic.mul_le_mul_of_nonneg_right_direct (by decide : (4 : Rational) ≤ 10) coefficientNonnegative)
          squareNonnegative
      _ ≤ _ := anchor.contraction
  have negatePaid : normSq (-correction) ≤ 1 / 4 := by
    rw [Gaussian.Norm.Basic.normSq_neg]
    exact correctionPaid
  have ratioLower : (1 / 4 : Rational) ≤ normSq (1 + -correction) :=
    Gaussian.Norm.OneAdd.one_add_normSq_lower negatePaid
  have reconstruct : slope * (1 + -correction) = denominator := by
    change slope * (1 + -(1 - denominator * slope⁻¹)) = denominator
    calc
      _ = denominator * (slope * slope⁻¹) := by ring1
      _ = _ := by rw [cancel, Gaussian.Basic.mul_one]
  refine ⟨correctionPaid, ?_⟩
  calc
    _ ≤ normSq slope * (1 / 4) := Arithmetic.mul_le_mul_of_nonneg_right_direct slopeLower (by decide)
    _ ≤ normSq slope * normSq (1 + -correction) :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct ratioLower (normSq_nonneg _)
    _ = _ := by rw [← Gaussian.Norm.Basic.normSq_mul, reconstruct]

/-- Form the reciprocal derivative polynomial on a supplied original inverse model.

The source derivative is composed with that retained model once. The
resulting polynomial is normalized by the same saved center slope before
the finite reciprocal recurrence starts.
-/
public def inverseDerivative (anchor : FixedSlopeAnchor center) (model : CoefficientPolynomial)
    (steps : Nat) : CoefficientPolynomial :=
  let derivative := Dense.Gaussian.GCD.derivative polynomial
  let inverseSlope := (derivative.eval anchor.sample.reading)⁻¹
  let correction := DensePolynomial.constant 1 - (compose derivative model).scale inverseSlope
  Inverse.reciprocalPolynomial correction inverseSlope steps

/-- The model's original inset containment pays the reciprocal derivative error.

The comparison uses the true derivative at the same polynomial model
value. The reciprocal depth controls the remaining correction power.
-/
public theorem inverseDerivative_error_le (anchor : FixedSlopeAnchor center) (model : CoefficientPolynomial)
    (point : Canonical) (steps : Nat) (inside : anchor.box.Contains (model.eval point)) :
    normSq ((anchor.inverseDerivative model steps).eval point -
      ((Dense.Gaussian.GCD.derivative polynomial).eval (model.eval point))⁻¹) ≤
      (1 / 4) ^ steps / (separation.margin / 4) := by
  let derivative := Dense.Gaussian.GCD.derivative polynomial
  let inverseSlope := (derivative.eval anchor.sample.reading)⁻¹
  let denominator := derivative.eval (model.eval point)
  let correction := DensePolynomial.constant 1 - (compose derivative model).scale inverseSlope
  have read : correction.eval point = 1 - denominator * inverseSlope := by
    change (DensePolynomial.constant 1 - (compose derivative model).scale inverseSlope).eval point = _
    rw [DensePolynomial.eval_sub, DensePolynomial.eval_constant, DensePolynomial.eval_scale, eval_compose]
    exact congrArg (fun value : Canonical => 1 - value) (Gaussian.Basic.mul_comm _ _)
  have bounds := anchor.derivative_bounds inside
  have paid : normSq (correction.eval point) ≤ 1 / 4 := by rw [read]; exact bounds.1
  exact Inverse.reciprocalPolynomial_error_le correction inverseSlope point
    (Field.div_pos_direct separation.margin_pos (by decide)) bounds.2 read paid steps

end FixedSlopeAnchor

end Purelib.RootIsolation.Track.Inverse.Neighborhood
