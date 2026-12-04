module

public import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Boundary.Straight.Sewn
import Purelib.Geometry.Rational.Box.Polynomial.Variation
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Integration.Partition.Interval.Reading.Split
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.NormalizedDensity
-- The variation estimate compares the exact original horizontal sum.
import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Boundary.Straight.Enclosure
import Purelib.Tactic.Ring

/-! # Retagging the original directed horizontal sides -/

namespace Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Slab

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs
open Interval (Bounds)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box (AbsoluteBounds)
open Purelib.Integration.Partition renaming Interval → Clock
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

/-- The exact polynomial for squared graph speed on a fixed original horizontal ordinate. -/
private def horizontalSpeed (y : Rational) : Sparse Rational 2 :=
  let x := Sparse.atom 0
  (Sparse.constant 1).add ((Sparse.constant ((2 * (1 + y)) ^ 2)).mul (x.mul x))

/-- The exact Gram determinant polynomial on the same horizontal side. -/
private def horizontalDeterminant (y : Rational) : Sparse Rational 2 :=
  let x : Sparse Rational 2 := Sparse.atom 0
  (horizontalSpeed y).add ((x.mul x).mul (x.mul x))

/-- Retain the horizontal turning quotient before the period weighting and direction. -/
private def horizontalQuotient (y : Rational) : RationalFunction 2 :=
  let x : Sparse Rational 2 := Sparse.atom 0
  ⟨(Sparse.constant (2 * (1 + y))).mul (x.mul x), (horizontalDeterminant y).mul (horizontalSpeed y)⟩

/-- The original retained polynomial reads the exact squared graph speed on the horizontal side. -/
private theorem horizontalSpeed_eq (y : Rational) (tag : Canonical) :
    (horizontalSpeed y).eval (⟨tag.re, tag.im⟩ : Point Rational).environment = 1 + (2 * tag.re * (1 + y)) ^ 2 := by
  simp only [-eq_self, -iff_self, horizontalSpeed, Sparse.eval_add, Sparse.eval_mul, Sparse.eval_constant,
    Sparse.eval_atom, Point.environment_zero]
  ring1

/-- Read the exact original determinant at the same horizontal tag. -/
private theorem horizontalDeterminant_eq (y : Rational) (tag : Canonical) :
    (horizontalDeterminant y).eval (⟨tag.re, tag.im⟩ : Point Rational).environment = graphDeterminant tag.re y := by
  simp only [-eq_self, -iff_self, horizontalDeterminant, Sparse.eval_add, Sparse.eval_mul, Sparse.eval_atom,
    Point.environment_zero, horizontalSpeed_eq, graphDeterminant]
  ring1

/-- The original squared speed has the same analytic unit floor on every horizontal side. -/
private theorem horizontalSpeed_floor (x y : Rational) : 1 ≤ 1 + (2 * x * (1 + y)) ^ 2 :=
  (show (1 : Rational) = 1 + 0 by decide +kernel).trans_le
    (Arithmetic.add_le_add_direct le_rfl (Arithmetic.sq_nonneg_direct _))

/-- Bound the actual horizontal turning quotient without its period or direction factors. -/
private def horizontalQuotientBounds (y : Rational) : AbsoluteBounds Box.unit
    (fun tag => (horizontalQuotient y).eval (⟨tag.re, tag.im⟩ : Point Rational).environment) :=
  AbsoluteBounds.ofQuotient (horizontalQuotient y) Box.unit 1 (by decide +kernel) fun tag _ => by
    change 1 ≤ (((horizontalDeterminant y).mul (horizontalSpeed y)).eval
      (⟨tag.re, tag.im⟩ : Point Rational).environment) ^ 2
    rw [Sparse.eval_mul, horizontalDeterminant_eq, horizontalSpeed_eq]
    have floor : 1 ≤ graphDeterminant tag.re y * (1 + (2 * tag.re * (1 + y)) ^ 2) :=
      (show (1 : Rational) = 1 * 1 by decide +kernel).trans_le
        (Arithmetic.mul_le_mul_direct (one_le_graphDeterminant tag.re y) (horizontalSpeed_floor tag.re y)
          (by decide +kernel) ((by decide +kernel : (0 : Rational) ≤ 1).trans (one_le_graphDeterminant tag.re y)))
    exact (show (1 : Rational) = 1 ^ 2 by decide +kernel).trans_le
      (Arithmetic.pow_le_pow_direct (by decide +kernel) floor 2)

/-- The slope of the exact original Gram determinant comes from its original polynomials. -/
private def horizontalDeterminantBounds (y : Rational) :=
  AbsoluteBounds.ofPolynomial (horizontalDeterminant y) Box.unit

/-- The exact original determinant is at most the same polynomial's value bound. -/
private theorem determinantCeiling (y : Rational) (tag : Canonical) (inside : Box.unit.Contains tag) :
    graphDeterminant tag.re y ≤ (horizontalDeterminantBounds y).val.value := by
  have paid := (horizontalDeterminantBounds y).magnitude tag inside
  rw [horizontalDeterminant_eq, abs_of_nonnegative
    ((by decide +kernel : (0 : Rational) ≤ 1).trans (one_le_graphDeterminant tag.re y))] at paid
  exact paid

/-- The original determinant's coefficient bounds pay the period weight at all horizontal tags. -/
private def horizontalWeightBounds (y : Rational) (grid : Quadrature) : AbsoluteBounds Box.unit
    (fun tag => grid.density (graphDeterminant tag.re y)) := by
  let det := horizontalDeterminantBounds y
  refine ⟨⟨det.val.value * 2, 4 * det.val.slope⟩,
    Arithmetic.mul_nonneg_direct det.property.1 (by decide +kernel),
    Arithmetic.mul_nonneg_direct (by decide +kernel) det.property.2.1, ?_, ?_⟩
  · intro tag inside
    have bounds := grid.density_bounds (lower := 1) (by decide +kernel) le_rfl
      (one_le_graphDeterminant tag.re y) (determinantCeiling y tag inside)
    rw [abs_of_nonnegative bounds.1]
    exact bounds.2.trans_eq (by rw [show (((1 : Rational) / 2)⁻¹) = 2 by decide +kernel])
  · intro first last firstInside lastInside
    have rate := grid.density_secant (lower := 1) (by decide +kernel) le_rfl
      (one_le_graphDeterminant first.re y) (one_le_graphDeterminant last.re y)
    have near := det.secant first last firstInside lastInside
    rw [horizontalDeterminant_eq, horizontalDeterminant_eq] at near
    exact rate.trans ((Arithmetic.mul_le_mul_of_nonneg_left_direct near (by decide +kernel)).trans_eq (by
      rw [show (((1 : Rational) / 2)⁻¹) ^ 2 = 4 by decide +kernel]
      ring1))

/-- The exact unsigned-clock coefficient times its retained density before common period normalization. -/
private def weightedHorizontalBounds (y : Rational) (grid : Quadrature) : AbsoluteBounds Box.unit (fun tag =>
    grid.density (graphDeterminant tag.re y) *
      (horizontalQuotient y).eval (⟨tag.re, tag.im⟩ : Point Rational).environment) :=
  (horizontalWeightBounds y grid).mul (horizontalQuotientBounds y)

/-- The horizontal variation rate comes from the original squared speed and determinant floors. -/
public def horizontalReadingSlope (y : Rational) : Rational :=
  (weightedHorizontalBounds y (Quadrature.build 0)).val.slope

/-- The original horizontal slope is nonnegative. -/
public theorem horizontalReadingSlope_nonnegative (y : Rational) : 0 ≤ horizontalReadingSlope y :=
  (weightedHorizontalBounds y (Quadrature.build 0)).property.2.1

/-- Both original coefficient tables provide the same slope at every auxiliary depth. -/
private theorem weightedHorizontal_slope_eq (y : Rational) (grid : Quadrature) :
    (weightedHorizontalBounds y grid).val.slope = horizontalReadingSlope y := by
  unfold horizontalReadingSlope weightedHorizontalBounds
  rw [AbsoluteBounds.mul_data, AbsoluteBounds.mul_data]
  rfl

/-- The original directed tagged coefficient retains the exact signed horizontal polynomial quotient. -/
private theorem horizontalModel_eq (grid : Quadrature) (direction x y : Rational) :
    horizontalCoefficient grid direction x y =
      direction * (grid.density (graphDeterminant x y) *
        (horizontalQuotient y).eval (⟨x, 0⟩ : Point Rational).environment / grid.fullTurnDenominator) := by
  unfold horizontalCoefficient RationalFunction.eval
  let tag : Canonical := ⟨x, 0⟩
  let env := (⟨tag.re, tag.im⟩ : Point Rational).environment
  have numerator : (horizontalQuotient y).numerator.eval env = 2 * (1 + y) * x ^ 2 := by
    unfold horizontalQuotient
    simp only [-eq_self, -iff_self, Sparse.eval_mul, Sparse.eval_constant, Sparse.eval_atom]
    dsimp only [env, tag]
    rw [Point.environment_zero]
    ring1
  have denominator : (horizontalQuotient y).denominator.eval env =
      graphDeterminant x y * (1 + (2 * x * (1 + y)) ^ 2) := by
    change ((horizontalDeterminant y).mul (horizontalSpeed y)).eval _ = _
    rw [Sparse.eval_mul, horizontalDeterminant_eq, horizontalSpeed_eq]
  change _ = direction * (grid.density (graphDeterminant x y) *
    ((horizontalQuotient y).numerator.eval env / (horizontalQuotient y).denominator.eval env) /
      grid.fullTurnDenominator)
  rw [numerator, denominator]
  simp only [-eq_self, -iff_self, Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_mul_direct]
  ring1

/-- Spatial motion on an original horizontal side pays only its actual abscissa change. -/
public theorem horizontalCoefficient_clock_sub_le (grid : Quadrature) (direction y : Rational)
    {first last : Rational} (firstInside : unit.Contains first) (lastInside : unit.Contains last) :
    Fraction.abs (horizontalCoefficient grid direction first y - horizontalCoefficient grid direction last y) ≤
      Fraction.abs direction * (horizontalReadingSlope y * Fraction.abs (first - last)) := by
  let values := weightedHorizontalBounds y grid
  let tag (x : Rational) : Canonical := ⟨x, 0⟩
  let raw (x : Rational) : Rational := grid.density (graphDeterminant x y) *
    (horizontalQuotient y).eval (⟨x, 0⟩ : Point Rational).environment
  have inside (x : Rational) (within : unit.Contains x) : Box.unit.Contains (tag x) :=
    ⟨within.1, within.2, (by decide +kernel : (0 : Rational) ≤ 0), (by decide +kernel : (0 : Rational) ≤ 1)⟩
  have near := values.secant (tag first) (tag last) (inside first firstInside) (inside last lastInside)
  change Fraction.abs (raw first - raw last) ≤
    (weightedHorizontalBounds y grid).val.slope * max (Fraction.abs (first - last)) (Fraction.abs (0 - 0)) at near
  rw [weightedHorizontal_slope_eq, show Fraction.abs ((0 : Rational) - 0) = 0 by decide +kernel,
    Basic.max_eq_left (Arithmetic.abs_nonneg_direct _)] at near
  let den := grid.fullTurnDenominator
  have divisor := grid.four_le_fullTurnDenominator
  have ratio (a b : Rational) : Fraction.abs (a / den - b / den) ≤ Fraction.abs (a - b) := by
    rw [show a / den - b / den = (a - b) * den⁻¹ by
      simp only [-eq_self, -iff_self, Fraction.Field.div_eq_mul_inv_direct]; ring1, abs_mul_direct,
      abs_of_nonnegative (Field.inv_pos_direct ((by decide +kernel : (0 : Rational) < 4).trans_le divisor)).le]
    exact Field.divide_le_self (Arithmetic.abs_nonneg_direct _) ((by decide +kernel : (1 : Rational) ≤ 4).trans divisor)
  rw [horizontalModel_eq, horizontalModel_eq]
  change Fraction.abs (direction * (raw first / den) - direction * (raw last / den)) ≤ _
  rw [show direction * (raw first / den) - direction * (raw last / den) =
    direction * (raw first / den - raw last / den) by ring1, abs_mul_direct]
  exact Arithmetic.mul_le_mul_of_nonneg_left_direct ((ratio (raw first) (raw last)).trans near)
    (Arithmetic.abs_nonneg_direct _)

/-- The original horizontal reading's rational rate for changing only its period grid. -/
public def horizontalReadingPeriodSlope (y : Rational) : Rational :=
  let upper := (horizontalDeterminantBounds y).val.value
  (horizontalQuotientBounds y).val.value * (Quadrature.densityTimeSlope 1 upper +
    upper * (1 / 2 : Rational)⁻¹ * (16 * Quadrature.densityTimeSlope 1 1))

/-- At any unchanged actual horizontal tag the independent period depth pays its original signed rate. -/
public theorem horizontalCoefficient_period_sub_le (first last : Quadrature) (direction y : Rational)
    {x : Rational} (inside : unit.Contains x) :
    Fraction.abs (horizontalCoefficient first direction x y - horizontalCoefficient last direction x y) ≤
      Fraction.abs direction * (horizontalReadingPeriodSlope y *
        ((1 / 2 : Rational) ^ first.depth + (1 / 2 : Rational) ^ last.depth)) := by
  let tag : Canonical := ⟨x, 0⟩
  let raw := (horizontalQuotient y).eval (⟨x, 0⟩ : Point Rational).environment
  let weight (grid : Quadrature) := grid.density (graphDeterminant x y) / grid.fullTurnDenominator
  have boxed : Box.unit.Contains tag :=
    ⟨inside.1, inside.2, (by decide +kernel : (0 : Rational) ≤ 0), (by decide +kernel : (0 : Rational) ≤ 1)⟩
  have bound := (horizontalQuotientBounds y).magnitude tag boxed
  have firstBound := first.normalized_density_depth_error last (lower := 1) (by decide +kernel) le_rfl
    (one_le_graphDeterminant x y) (determinantCeiling y tag boxed)
  have exactClock (grid : Quadrature) : horizontalCoefficient grid direction x y = direction * (raw * weight grid) := by
    rw [horizontalModel_eq]
    dsimp only [raw, weight]
    simp only [-eq_self, -iff_self, Fraction.Field.div_eq_mul_inv_direct]
    ring1
  rw [exactClock, exactClock,
    show direction * (raw * weight first) - direction * (raw * weight last) =
      direction * (raw * (weight first - weight last)) by ring1, abs_mul_direct, abs_mul_direct]
  exact Arithmetic.mul_le_mul_of_nonneg_left_direct
    ((Arithmetic.mul_le_mul_direct bound firstBound (Arithmetic.abs_nonneg_direct _)
      (horizontalQuotientBounds y).property.1).trans_eq (by unfold horizontalReadingPeriodSlope; ring1))
    (Arithmetic.abs_nonneg_direct _)

/-- The previously retained bottom rate is the rate at original ordinate zero. -/
public def bottomReadingSlope : Rational := horizontalReadingSlope 0

/-- The bottom rate is nonnegative. -/
public theorem bottomReadingSlope_nonnegative : 0 ≤ bottomReadingSlope := horizontalReadingSlope_nonnegative 0

/-- Moving two original bottom tags pays their original horizontal displacement. -/
public theorem horizontalBottom_secant (grid : Quadrature) {first last : Rational}
    (firstInside : unit.Contains first) (lastInside : unit.Contains last) :
    Fraction.abs (horizontalCoefficient grid 1 (1 * first) 0 - horizontalCoefficient grid 1 (1 * last) 0) ≤
      bottomReadingSlope * Fraction.abs (first - last) := by
  have paid := horizontalCoefficient_clock_sub_le grid 1 0 firstInside lastInside
  rw [show (1 : Rational) * first = first by ring1, show (1 : Rational) * last = last by ring1]
  rw [show Fraction.abs (1 : Rational) = 1 by decide +kernel, Fraction.Field.one_mul] at paid
  exact paid

/-- The original whole bottom sum and the two actual sewn bottom sums differ by a certified retagging error. -/
public theorem bottomReading_split_le {depth : Nat} (saved : Slab unit depth)
    (grid : Quadrature) (wholeDepth leftDepth rightDepth : Nat) :
    Fraction.abs (readHorizontal grid 1 0 StraightSide.bottomLeftSpan leftDepth +
      readHorizontal grid 1 0 (StraightSide.bottomRightSpan saved) rightDepth -
      readHorizontal grid 1 0 saved.bottomSpan wholeDepth) ≤
      saved.bottomSpan.width * (bottomReadingSlope *
        (saved.bottomSpan.width * ((1 / 2 : Rational) ^ wholeDepth +
          max ((1 / 2 : Rational) ^ leftDepth) ((1 / 2 : Rational) ^ rightDepth)))) := by
  have cut : saved.bottomSpan.Contains (1 / 2) :=
    ⟨by change (0 : Rational) ≤ 1 / 2; decide +kernel, saved.refines.1.1⟩
  have contained {tag : Rational} (inside : saved.bottomSpan.Contains tag) : unit.Contains tag :=
    ⟨inside.1, inside.2.trans (saved.lower.interval.valid.trans
      (saved.refines.1.2.trans (by decide +kernel)))⟩
  exact Clock.taggedReading_split_error saved.bottomSpan cut wholeDepth leftDepth rightDepth
    (fun time => horizontalCoefficient grid 1 (1 * time) 0)
    bottomReadingSlope bottomReadingSlope_nonnegative (fun _ _ first last =>
      horizontalBottom_secant grid (contained first) (contained last))

end Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Slab
