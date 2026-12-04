module

public import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Boundary.Arc.Reading
public import Purelib.Geometry.Rational.Box.Polynomial.Variation
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.NormalizedDensity
-- The direction of the original negative clock gives its original positive abscissa bounds.
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Tactic.Ring

/-! # Rational variation of both original quadrature schedules on the height-level arc -/

namespace Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Arc

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box (AbsoluteBoundsOn)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

/-- The positive original horizontal abscissa box that contains every actual original arc tag. -/
private def parameterBox (tag : Canonical) : Prop :=
  crossingSpan.Contains tag.re ∧ unit.Contains tag.im

/-- The abscissa comparison box is contained in the original unit coordinate box. -/
private theorem parameterBox_inside {tag : Canonical} (inside : parameterBox tag) : Box.unit.Contains tag :=
  ⟨(by decide +kernel : (0 : Rational) ≤ 1 / 2).trans inside.1.1, inside.1.2, inside.2.1, inside.2.2⟩

/-- The exact original abscissa square for the cleared rational coefficients. -/
private def abscissaSquare : Sparse Rational 2 := (Sparse.atom 0).mul (Sparse.atom 0)

/-- The exact original abscissa sixth power. -/
private def abscissaSixth : Sparse Rational 2 := (abscissaSquare.mul abscissaSquare).mul abscissaSquare

/-- The cleared original speed squared numerator. -/
private def speedNumerator : Sparse Rational 2 := (Sparse.constant 1).add abscissaSixth

/-- The cleared original metric determinant numerator. -/
private def determinantNumerator : Sparse Rational 2 := speedNumerator.add abscissaSquare

/-- The original arc's determinant as a quotient of its finite abscissa polynomials. -/
private def determinantModel : RationalFunction 2 := ⟨determinantNumerator, abscissaSquare⟩

/-- The unweighted signed original geodesic coefficient after cancelling powers of the arc abscissa. -/
private def tangentModel : RationalFunction 2 :=
  ⟨(Sparse.constant (-3)).mul (abscissaSquare.mul abscissaSquare), determinantNumerator.mul speedNumerator⟩

/-- The packed original coordinate environment reads the abscissa square exactly. -/
private theorem square_eval (tag : Canonical) :
    abscissaSquare.eval (⟨tag.re, tag.im⟩ : Point Rational).environment = tag.re ^ 2 := by
  simp only [-eq_self, -iff_self, abscissaSquare, Sparse.eval_mul, Sparse.eval_atom, Point.environment_zero]
  ring1

/-- The packed original coordinate environment reads the cleared speed numerator exactly. -/
private theorem speed_eval (tag : Canonical) :
    speedNumerator.eval (⟨tag.re, tag.im⟩ : Point Rational).environment = 1 + tag.re ^ 6 := by
  simp only [-eq_self, -iff_self, speedNumerator, abscissaSixth, Sparse.eval_add, Sparse.eval_mul,
    Sparse.eval_constant, square_eval]
  ring1

/-- The cleared determinant numerator retains the original abscissa square in its finite polynomial. -/
private theorem determinantNumerator_eval (tag : Canonical) :
    determinantNumerator.eval (⟨tag.re, tag.im⟩ : Point Rational).environment = 1 + tag.re ^ 2 + tag.re ^ 6 := by
  simp only [-eq_self, -iff_self, determinantNumerator, Sparse.eval_add, speed_eval, square_eval]
  ring1

/-- Clearing the original reciprocal-square floor gives the retained determinant numerator. -/
private theorem determinant_mul_sq (x : Rational) (nonzero : x ≠ 0) :
    determinant x * x ^ 2 = 1 + x ^ 2 + x ^ 6 := by
  have inverse : x * x⁻¹ = 1 := Fraction.Field.mul_inv_cancel _ nonzero
  have square : ((1 : Rational) / x) ^ 2 * x ^ 2 = 1 := by
    rw [Fraction.Field.div_eq_mul_inv_direct]
    calc
      _ = (x * x⁻¹) ^ 2 := by ring1
      _ = _ := by rw [inverse]; decide +kernel
  unfold determinant
  calc
    _ = x ^ 2 + ((1 : Rational) / x) ^ 2 * x ^ 2 + x ^ 6 := by ring1
    _ = _ := by rw [square]; ring1

/-- Clearing the original reciprocal sixth power retains the original speed-squared numerator. -/
private theorem speed_mul_sixth (x : Rational) (nonzero : x ≠ 0) :
    (1 + ((1 : Rational) / x ^ 3) ^ 2) * x ^ 6 = 1 + x ^ 6 := by
  have cube : (x ^ 3) * (x ^ 3)⁻¹ = 1 :=
    Fraction.Field.mul_inv_cancel _ (Fraction.Field.pow_ne_zero_direct x nonzero _)
  rw [Fraction.Field.div_eq_mul_inv_direct]
  calc
    _ = x ^ 6 + (x ^ 3 * (x ^ 3)⁻¹) ^ 2 := by ring1
    _ = _ := by rw [cube, show (1 : Rational) ^ 2 = 1 by decide +kernel]; ring1

/-- The original Gram determinant reads the displayed rational model throughout the actual arc. -/
private theorem determinantModel_original (tag : Canonical) (inside : parameterBox tag) :
    determinantModel.eval (⟨tag.re, tag.im⟩ : Point Rational).environment = determinant tag.re := by
  let x := tag.re
  have xPositive : 0 < x := (by decide +kernel : (0 : Rational) < 1 / 2).trans_le inside.1.1
  change determinantNumerator.eval (⟨tag.re, tag.im⟩ : Point Rational).environment /
    abscissaSquare.eval (⟨tag.re, tag.im⟩ : Point Rational).environment = _
  rw [determinantNumerator_eval, square_eval, ← determinant_mul_sq x xPositive.ne']
  have nonzero := Fraction.Field.pow_ne_zero_direct x xPositive.ne' 2
  apply Fraction.Field.mul_right_cancel_of_ne nonzero
  exact Fraction.Field.div_mul_cancel_of_ne _ _ nonzero

/-- The exact original directed arc coefficient is the cleared quotient times the same original period density. -/
private theorem coefficientModel_original (grid : Quadrature) {time : Rational} (inside : extent.Contains time) :
    let x := -time
    let point : Point Rational := ⟨x, 0⟩
    coefficient grid time =
      tangentModel.eval point.environment * grid.density (determinant x) / grid.fullTurnDenominator := by
  let x := -time
  let tag : Canonical := ⟨x, 0⟩
  let env := (⟨x, 0⟩ : Point Rational).environment
  let speed := 1 + ((1 : Rational) / x ^ 3) ^ 2
  let det := determinant x
  let inverse := x⁻¹
  have xPositive : 0 < x :=
    (by decide +kernel : (0 : Rational) < 1 / 2).trans_le (coordinate_in inside).1
  have numerator : tangentModel.numerator.eval env = -(3 * x ^ 4) := by
    change ((Sparse.constant (-3)).mul (abscissaSquare.mul abscissaSquare)).eval env = _
    have sq : abscissaSquare.eval env = x ^ 2 := square_eval tag
    rw [Sparse.eval_mul, Sparse.eval_constant, Sparse.eval_mul, sq]
    ring1
  have denominator : tangentModel.denominator.eval env = (det * x ^ 2) * (speed * x ^ 6) := by
    change (determinantNumerator.mul speedNumerator).eval env = _
    have first : determinantNumerator.eval env = 1 + x ^ 2 + x ^ 6 := determinantNumerator_eval tag
    have last : speedNumerator.eval env = 1 + x ^ 6 := speed_eval tag
    rw [Sparse.eval_mul, first, last, ← determinant_mul_sq x xPositive.ne', ← speed_mul_sixth x xPositive.ne']
  change -(grid.density det * (((3 : Rational) / x ^ 4) / det / speed) / grid.fullTurnDenominator) =
    (tangentModel.numerator.eval env / tangentModel.denominator.eval env) * grid.density det / grid.fullTurnDenominator
  rw [numerator, denominator]
  simp only [-eq_self, -iff_self, Fraction.Field.div_eq_mul_inv_direct,
    Fraction.Field.inv_mul_direct, Fraction.Field.inv_pow_direct]
  have cancellation : x ^ 4 * (inverse ^ 2 * inverse ^ 6) = inverse ^ 4 := by
    have one : x * inverse = 1 := Fraction.Field.mul_inv_cancel _ xPositive.ne'
    calc
      _ = (x * inverse) ^ 4 * inverse ^ 4 := by ring1
      _ = _ := by rw [one]; ring1
  change _ = (-(3 * x ^ 4) * ((det⁻¹ * inverse ^ 2) * (speed⁻¹ * inverse ^ 6))) *
    grid.density det * grid.fullTurnDenominator⁻¹
  calc
    _ = -(3 * inverse ^ 4) * (det⁻¹ * speed⁻¹) * grid.density det * grid.fullTurnDenominator⁻¹ := by ring1
    _ = -(3 * (x ^ 4 * (inverse ^ 2 * inverse ^ 6))) * (det⁻¹ * speed⁻¹) *
        grid.density det * grid.fullTurnDenominator⁻¹ := by rw [cancellation]
    _ = _ := by ring1

/-- The original cleared determinant stays above one at every arc tag. -/
private theorem determinantFloor (x : Rational) : 1 ≤ determinant x :=
  (show (1 : Rational) = 1 + 0 + 0 by decide +kernel).trans_le
    (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct le_rfl (Arithmetic.sq_nonneg_direct _))
      (Arithmetic.sq_nonneg_direct _))

/-- The actual arc determinant admits one executable pair of magnitude and spatial secant bounds. -/
private def determinantBounds : AbsoluteBoundsOn parameterBox (fun tag => determinant tag.re) := by
  have interior (tag : Canonical) (belongs : parameterBox tag) :
      (1 / 16 : Rational) ≤ determinantModel.denominator.eval
        (⟨tag.re, tag.im⟩ : Point Rational).environment ^ 2 := by
    change (1 / 16 : Rational) ≤
      abscissaSquare.eval (⟨tag.re, tag.im⟩ : Point Rational).environment ^ 2
    rw [square_eval]
    have squared := Arithmetic.pow_le_pow_direct (show (0 : Rational) ≤ 1 / 2 by decide +kernel) belongs.1.1 2
    exact (show (1 / 16 : Rational) = ((1 / 2) ^ 2) ^ 2 by decide +kernel).trans_le
      (Arithmetic.pow_le_pow_direct (Arithmetic.sq_nonneg_direct _) squared 2)
  let paid := AbsoluteBoundsOn.ofQuotient determinantModel Box.unit parameterBox
    (fun _ inside => parameterBox_inside inside) (1 / 16) (by decide +kernel) interior
  exact paid.congr determinantModel_original

/-- Clearing reciprocal abscissae leaves a uniformly positive denominator in the actual arc coefficient. -/
private def tangentBounds : AbsoluteBoundsOn parameterBox (fun tag =>
    tangentModel.eval (⟨tag.re, tag.im⟩ : Point Rational).environment) :=
  AbsoluteBoundsOn.ofQuotient tangentModel Box.unit parameterBox
    (fun _ inside => parameterBox_inside inside) 1 (by decide +kernel) (fun tag _ => by
      change (1 : Rational) ≤ (determinantNumerator.mul speedNumerator).eval
        (⟨tag.re, tag.im⟩ : Point Rational).environment ^ 2
      rw [Sparse.eval_mul, determinantNumerator_eval, speed_eval]
      have square := Arithmetic.sq_nonneg_direct tag.re
      have sixth := Arithmetic.sq_nonneg_direct (tag.re ^ 3)
      have sixthPositive : 0 ≤ tag.re ^ 6 := sixth.trans_eq (by ring1)
      have first : (1 : Rational) ≤ 1 + tag.re ^ 2 + tag.re ^ 6 :=
        (show (1 : Rational) = 1 + 0 + 0 by decide +kernel).trans_le
          (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct le_rfl square) sixthPositive)
      have last : (1 : Rational) ≤ 1 + tag.re ^ 6 :=
        (show (1 : Rational) = 1 + 0 by decide +kernel).trans_le
          (Arithmetic.add_le_add_direct le_rfl sixthPositive)
      have floor : (1 : Rational) ≤ (1 + tag.re ^ 2 + tag.re ^ 6) * (1 + tag.re ^ 6) :=
        (show (1 : Rational) = 1 * 1 by decide +kernel).trans_le
          (Arithmetic.mul_le_mul_direct first last (by decide +kernel)
            ((by decide +kernel : (0 : Rational) ≤ 1).trans first))
      exact (show (1 : Rational) = 1 ^ 2 by decide +kernel).trans_le
        (Arithmetic.pow_le_pow_direct (by decide +kernel) floor 2))

/-- The retained signed determinant model gives the actual positive determinant ceiling. -/
private theorem determinantUpper (tag : Canonical) (inside : parameterBox tag) :
    determinant tag.re ≤ determinantBounds.val.value := by
  have paid := determinantBounds.magnitude tag inside
  rw [abs_of_nonnegative ((by decide +kernel : (0 : Rational) ≤ 1).trans (determinantFloor tag.re))] at paid
  exact paid

/-- Each actual retained period grid has uniform bounds over the original level-arc clock. -/
private def weightBounds (grid : Quadrature) : AbsoluteBoundsOn parameterBox
    (fun tag => grid.density (determinant tag.re)) := by
  refine ⟨⟨determinantBounds.val.value * 2, 4 * determinantBounds.val.slope⟩,
    Arithmetic.mul_nonneg_direct determinantBounds.property.1 (by decide +kernel),
    Arithmetic.mul_nonneg_direct (by decide +kernel) determinantBounds.property.2.1, ?_, ?_⟩
  · intro tag inside
    have paid := grid.density_bounds (lower := 1) (by decide +kernel) le_rfl
      (determinantFloor tag.re) (determinantUpper tag inside)
    rw [abs_of_nonnegative paid.1]
    exact paid.2.trans_eq (by rw [show (((1 : Rational) / 2)⁻¹) = 2 by decide +kernel])
  · intro first last firstIn lastIn
    have paid := grid.density_secant (lower := 1) (by decide +kernel) le_rfl
      (determinantFloor first.re) (determinantFloor last.re)
    have near := determinantBounds.secant first last firstIn lastIn
    rw [show (((1 : Rational) / 2)⁻¹) ^ 2 = 4 by decide +kernel] at paid
    exact paid.trans ((Arithmetic.mul_le_mul_of_nonneg_left_direct near (by decide +kernel)).trans_eq (by ring1))

/-- Bound the actual original weighted arc coefficient before its common normalization. -/
private def weightedArcBounds (grid : Quadrature) : AbsoluteBoundsOn parameterBox
    (fun tag => tangentModel.eval (⟨tag.re, tag.im⟩ : Point Rational).environment *
      grid.density (determinant tag.re)) :=
  tangentBounds.mul (weightBounds grid)

/-- The original arc's dyadic clock retagging rate is independent of the auxiliary period depth. -/
public def clockSlope : Rational := (weightedArcBounds (Quadrature.build 0)).val.slope

/-- The retained original clock rate is nonnegative. -/
public theorem clockSlope_nonnegative : 0 ≤ clockSlope := (weightedArcBounds (Quadrature.build 0)).property.2.1

/-- The same symbolic coefficient bounds appear on every retained period grid. -/
private theorem weightedArcSlope_eq (grid : Quadrature) : (weightedArcBounds grid).val.slope = clockSlope := by
  unfold clockSlope weightedArcBounds
  rw [AbsoluteBoundsOn.mul_data, AbsoluteBoundsOn.mul_data]
  rfl

/-- Move two original tags on the negative level-arc clock with the displayed uniform rational slope. -/
public theorem coefficient_clock_sub_le (grid : Quadrature) {first last : Rational}
    (firstIn : extent.Contains first) (lastIn : extent.Contains last) :
    Fraction.abs (coefficient grid first - coefficient grid last) ≤ clockSlope * Fraction.abs (first - last) := by
  let tag (time : Rational) : Canonical := ⟨-time, 0⟩
  let raw (time : Rational) := tangentModel.eval (⟨-time, 0⟩ : Point Rational).environment *
    grid.density (determinant (-time))
  have contained (time : Rational) (inside : extent.Contains time) : parameterBox (tag time) :=
    ⟨coordinate_in inside, (by decide +kernel : unit.Contains (0 : Rational))⟩
  have rate := (weightedArcBounds grid).secant (tag first) (tag last) (contained first firstIn) (contained last lastIn)
  change Fraction.abs (raw first - raw last) ≤ (weightedArcBounds grid).val.slope *
    max (Fraction.abs ((-first) - (-last))) (Fraction.abs (0 - 0)) at rate
  rw [weightedArcSlope_eq, show (-first) - (-last) = -(first - last) by ring1,
    abs_neg_direct, show Fraction.abs ((0 : Rational) - 0) = 0 by decide +kernel,
    Basic.max_eq_left (Arithmetic.abs_nonneg_direct _)] at rate
  have full := grid.four_le_fullTurnDenominator
  have divisor := (show (0 : Rational) < 4 by decide +kernel).trans_le full
  rw [coefficientModel_original grid firstIn, coefficientModel_original grid lastIn]
  change Fraction.abs (raw first / grid.fullTurnDenominator - raw last / grid.fullTurnDenominator) ≤ _
  have difference :
      raw first / grid.fullTurnDenominator - raw last / grid.fullTurnDenominator =
        (raw first - raw last) * grid.fullTurnDenominator⁻¹ := by
    simp only [-eq_self, -iff_self, Fraction.Field.div_eq_mul_inv_direct]
    ring1
  rw [difference, abs_mul_direct, abs_of_nonnegative (Field.inv_pos_direct divisor).le]
  exact (Field.divide_le_self (Arithmetic.abs_nonneg_direct _)
    ((by decide +kernel : (1 : Rational) ≤ 4).trans full)).trans rate

/-- The same directed arc tag pays independent auxiliary periods by a uniform rational rate. -/
public def periodSlope : Rational :=
  let upper := determinantBounds.val.value
  tangentBounds.val.value * (Quadrature.densityTimeSlope 1 upper +
    upper * (1 / 2 : Rational)⁻¹ * (16 * Quadrature.densityTimeSlope 1 1))

/-- At an unchanged actual arc tag, the period error decays with both independent auxiliary widths. -/
public theorem coefficient_period_sub_le (first last : Quadrature) {time : Rational} (inside : extent.Contains time) :
    Fraction.abs (coefficient first time - coefficient last time) ≤
      periodSlope * ((1 / 2 : Rational) ^ first.depth + (1 / 2 : Rational) ^ last.depth) := by
  let x := -time
  let tag : Canonical := ⟨x, 0⟩
  let raw := tangentModel.eval (⟨x, 0⟩ : Point Rational).environment
  let weight (grid : Quadrature) := grid.density (determinant x) / grid.fullTurnDenominator
  have contained : parameterBox tag := ⟨coordinate_in inside, (by decide +kernel : unit.Contains (0 : Rational))⟩
  have signed (grid : Quadrature) : coefficient grid time = raw * weight grid := by
    rw [coefficientModel_original _ inside]
    dsimp only [weight, raw, x]
    simp only [-eq_self, -iff_self, Fraction.Field.div_eq_mul_inv_direct]
    ring1
  have rate := first.normalized_density_depth_error last (lower := 1) (by decide +kernel) le_rfl
    (determinantFloor x) (determinantUpper tag contained)
  rw [signed, signed,
    show raw * weight first - raw * weight last = raw * (weight first - weight last) by ring1, abs_mul_direct]
  exact (Arithmetic.mul_le_mul_direct (tangentBounds.magnitude tag contained) rate
    (Arithmetic.abs_nonneg_direct _) tangentBounds.property.1).trans_eq (by unfold periodSlope; ring1)

end Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Arc
