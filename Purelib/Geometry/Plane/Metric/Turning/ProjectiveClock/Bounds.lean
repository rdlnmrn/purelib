module

public import Purelib.Geometry.Plane.Metric.Turning.ProjectiveClock.Reading
public import Purelib.Polynomial.Bounds.Horner
-- The same original corner numerator and the Gram floor conversion supply the computed bound.
import Purelib.Geometry.Plane.Metric.Turning.Period.Corner
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Integration.Partition.Interval.Reading
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.NormalizedDensity
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Computed variation bounds for the original fixed-metric corner coefficient -/

namespace Purelib.Geometry.Plane.Metric.Gram.CornerClock

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Affine (affineCombination)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature span)
open Purelib.Polynomial.Bounds (Horner)

/-- The signed normalized numerator is constant along the original affine connector. -/
private def weightedNumerator (form : Gram Rational) (grid : Quadrature) (first last : Point Rational) : Rational :=
  grid.density form.determinant * positionDeterminant first last / grid.fullTurnDenominator

/-- The actual reference coefficient has the same original Gram quadrance as its denominator. -/
private theorem normalizedCoefficient_eq (form : Gram Rational) (grid : Quadrature)
    (first last : Point Rational) (time : Rational) :
    normalizedCoefficient form grid first last time = weightedNumerator form grid first last /
      form.quadrance (affineCombination (1 - time) first time last) := by
  unfold normalizedCoefficient affineTurningForm turningForm weightedNumerator
  rw [cornerNumerator]
  simp only [-eq_self, -iff_self, Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- A collinear corner has identically zero original coefficient. -/
public theorem normalizedCoefficient_collinear (form : Gram Rational) (grid : Quadrature)
    (first last : Point Rational) (collinear : positionDeterminant first last = 0) (time : Rational) :
    normalizedCoefficient form grid first last time = 0 := by
  rw [normalizedCoefficient_eq]
  unfold weightedNumerator
  rw [collinear, Fraction.Field.mul_zero_direct, Fraction.Field.zero_div_direct,
    Fraction.Field.zero_div_direct]

/-- The rate of the original affine connector quadrance uses its exact first and second coefficients. -/
private def quadranceRate (form : Gram Rational) (first last : Point Rational) : Rational :=
  let change : Point Rational := ⟨last.x - first.x, last.y - first.y⟩
  2 * (Fraction.abs (form.pairing first change) + Fraction.abs (form.quadrance change))

/-- The computed affine quadrance rate is nonnegative. -/
private theorem quadranceRate_nonnegative (form : Gram Rational) (first last : Point Rational) :
    0 ≤ quadranceRate form first last :=
  Arithmetic.mul_nonneg_direct (by decide +kernel)
    ((show (0 : Rational) = 0 + 0 by decide +kernel).trans_le
      (Arithmetic.add_le_add_direct (Arithmetic.abs_nonneg_direct _) (Arithmetic.abs_nonneg_direct _)))

/-- The same fixed original Gram affine quadrance admits an explicit uniform secant. -/
private theorem affineQuadrance_secant (form : Gram Rational) (first last : Point Rational)
    {a b : Rational} (firstIn : span.Contains a) (lastIn : span.Contains b) :
    Fraction.abs (form.quadrance (affineCombination (1 - a) first a last) -
      form.quadrance (affineCombination (1 - b) first b last)) ≤
        quadranceRate form first last * Fraction.abs (a - b) := by
  let change : Point Rational := ⟨last.x - first.x, last.y - first.y⟩
  let mixed := form.pairing first change
  let square := form.quadrance change
  have identity :
      form.quadrance (affineCombination (1 - a) first a last) -
        form.quadrance (affineCombination (1 - b) first b last) =
      (a - b) * (2 * mixed + (a + b) * square) := by
    dsimp only [Gram.quadrance, Gram.pairing, affineCombination, mixed, square, change]
    rw [form.symmetric]
    ring1
  have sumNonnegative : 0 ≤ a + b :=
    (show (0 : Rational) = 0 + 0 by decide +kernel).trans_le
      (Arithmetic.add_le_add_direct firstIn.1 lastIn.1)
  have sumLe : a + b ≤ 2 := (Arithmetic.add_le_add_direct firstIn.2 lastIn.2).trans_eq (by decide +kernel)
  have bracket : Fraction.abs (2 * mixed + (a + b) * square) ≤ quadranceRate form first last := by
    refine (abs_add_le_direct _ _).trans ?_
    rw [abs_mul_direct, abs_mul_direct, abs_of_nonnegative (by decide +kernel : (0 : Rational) ≤ 2),
      abs_of_nonnegative sumNonnegative]
    exact (Arithmetic.add_le_add_direct le_rfl
      (Arithmetic.mul_le_mul_of_nonneg_right_direct sumLe (Arithmetic.abs_nonneg_direct _))).trans_eq
        (by dsimp only [quadranceRate, change, mixed, square]; ring1)
  rw [identity, abs_mul_direct]
  exact (Arithmetic.mul_le_mul_of_nonneg_left_direct bracket (Arithmetic.abs_nonneg_direct _)).trans_eq (by ring1)

/-- Compute a bound for the signed normalized coefficient on an original affine corner.

The bound uses the actual determinant and the original two rays. A
collinear pair reads zero throughout its clock. Otherwise their original
Euclidean clearance supplies a positive Gram quadrance floor.
-/
public def coefficientBounds (form : Gram Rational) (grid : Quadrature) (first last : Point Rational)
    (positive : form.Positive) :
    {bounds : Horner // 0 ≤ bounds.value ∧ 0 ≤ bounds.slope ∧
      (∀ time, span.Contains time →
        Fraction.abs (normalizedCoefficient form grid first last time) ≤ bounds.value) ∧
      ∀ a b, span.Contains a → span.Contains b →
        Fraction.abs (normalizedCoefficient form grid first last a - normalizedCoefficient form grid first last b) ≤
          bounds.slope * Fraction.abs (a - b)} := by
  by_cases collinear : positionDeterminant first last = 0
  · refine ⟨⟨0, 0⟩, le_rfl, le_rfl, ?_, ?_⟩
    · intro time _
      rw [normalizedCoefficient_collinear form grid first last collinear]
      decide +kernel
    · intro a b _ _
      rw [normalizedCoefficient_collinear form grid first last collinear,
        normalizedCoefficient_collinear form grid first last collinear, Fraction.Field.zero_mul_direct]
      decide +kernel
  · let saved := affineCornerFloor first last collinear
    let floor := cornerQuadranceFloor form saved.val
    let numerator := weightedNumerator form grid first last
    let magnitude := Fraction.abs numerator
    let speed := quadranceRate form first last
    let q (time : Rational) := form.quadrance (affineCombination (1 - time) first time last)
    have floorPositive : 0 < floor := cornerQuadranceFloor_pos form positive saved.property.1
    have lower (time : Rational) (inside : span.Contains time) : floor ≤ q time :=
      cornerQuadranceFloor_le form positive _ (saved.property.2 time inside.1 inside.2)
    have rootless := Field.inv_pos_direct floorPositive
    have slopeNonnegative : 0 ≤ magnitude * speed * (floor⁻¹) ^ 2 :=
      Arithmetic.mul_nonneg_direct
        (Arithmetic.mul_nonneg_direct (Arithmetic.abs_nonneg_direct _) (quadranceRate_nonnegative _ _ _))
        (Arithmetic.sq_nonneg_direct _)
    refine ⟨⟨magnitude / floor, magnitude * speed * (floor⁻¹) ^ 2⟩,
      Field.div_nonneg_direct (Arithmetic.abs_nonneg_direct _) floorPositive.le, slopeNonnegative, ?_, ?_⟩
    · intro time inside
      have qPositive := floorPositive.trans_le (lower time inside)
      rw [normalizedCoefficient_eq]
      change Fraction.abs (numerator / q time) ≤ magnitude / floor
      rw [Fraction.Field.div_eq_mul_inv_direct, abs_mul_direct, abs_of_nonnegative (Field.inv_pos_direct qPositive).le]
      exact Field.div_le_div_of_nonneg_left_direct (Arithmetic.abs_nonneg_direct _) floorPositive (lower time inside)
    · intro a b firstIn lastIn
      have aPositive := floorPositive.trans_le (lower a firstIn)
      have bPositive := floorPositive.trans_le (lower b lastIn)
      rw [normalizedCoefficient_eq, normalizedCoefficient_eq]
      change Fraction.abs (numerator / q a - numerator / q b) ≤
        magnitude * speed * (floor⁻¹) ^ 2 * Fraction.abs (a - b)
      rw [Fraction.Field.div_sub_div_direct _ _ _ _ aPositive.ne' bPositive.ne',
        show numerator * q b - numerator * q a = numerator * (q b - q a) by ring1,
        Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_mul_direct, abs_mul_direct, abs_mul_direct,
        abs_of_nonnegative (Arithmetic.mul_nonneg_direct (Field.inv_pos_direct aPositive).le
          (Field.inv_pos_direct bPositive).le),
        abs_sub_comm_direct (q b) (q a)]
      have changeBound := affineQuadrance_secant form first last firstIn lastIn
      have invBound := Arithmetic.mul_le_mul_direct
        (Field.inv_le_inv_of_pos_direct floorPositive (lower a firstIn))
        (Field.inv_le_inv_of_pos_direct floorPositive (lower b lastIn))
        (Field.inv_pos_direct bPositive).le rootless.le
      have invSq : (q a)⁻¹ * (q b)⁻¹ ≤ (floor⁻¹) ^ 2 := invBound.trans_eq (by ring1)
      have product := Arithmetic.mul_le_mul_direct
        (Arithmetic.mul_le_mul_of_nonneg_left_direct changeBound (Arithmetic.abs_nonneg_direct numerator)) invSq
        (Arithmetic.mul_nonneg_direct (Field.inv_pos_direct aPositive).le (Field.inv_pos_direct bPositive).le)
        (Arithmetic.mul_nonneg_direct (Arithmetic.abs_nonneg_direct numerator) (Arithmetic.mul_nonneg_direct
          (quadranceRate_nonnegative _ _ _) (Arithmetic.abs_nonneg_direct (a - b))))
      exact product.trans_eq (by dsimp only [magnitude, speed]; ring1)

/-- Compute the independent positive-ray clock payment from its actual Gram form and original rays. -/
public def rayReadingAllowance (form : Gram Rational) (grid sourceClock targetClock : Quadrature)
    (first last : Point Rational) (initial terminal : Rational) (positive : form.Positive) : Rational :=
  let floor := min initial terminal
  let bounds := (coefficientBounds form grid first last positive).val
  (1 / 2 : Rational) ^ sourceClock.depth *
    (initial * terminal * Fraction.abs (initial - terminal) * (floor⁻¹) ^ 3) * bounds.value +
  bounds.slope * ((initial * terminal / floor ^ 2) * (1 / 2 : Rational) ^ sourceClock.depth +
    (1 / 2 : Rational) ^ targetClock.depth)

/-- The actual corner comparison pays its computed bounds without user-supplied coefficient estimates. -/
public theorem affineCornerReading_sub_le_allowance (form : Gram Rational) (grid sourceClock targetClock : Quadrature)
    (first last : Point Rational) {initial terminal : Rational} (positive : form.Positive)
    (firstPositive : 0 < initial) (lastPositive : 0 < terminal) :
    Fraction.abs (form.affineCornerReading grid sourceClock ⟨initial * first.x, initial * first.y⟩
        ⟨terminal * last.x, terminal * last.y⟩ - form.affineCornerReading grid targetClock first last) ≤
      rayReadingAllowance form grid sourceClock targetClock first last initial terminal positive := by
  let bounds := coefficientBounds form grid first last positive
  have floorPositive : 0 < min initial terminal := by
    by_cases ordered : initial ≤ terminal
    · rw [Basic.min_eq_left ordered]
      exact firstPositive
    · rw [Basic.min_eq_right (Arithmetic.lt_of_not_ge_direct ordered).le]
      exact lastPositive
  exact affineCornerReading_sub_le form grid sourceClock targetClock first last floorPositive
    (Basic.min_le_left _ _) (Basic.min_le_right _ _) bounds.val.value bounds.val.slope bounds.property.2.1
    bounds.property.2.2.1 bounds.property.2.2.2

/-- A single original positive determinant has a common floor with the Euclidean normalization. -/
private def determinantFloor (form : Gram Rational) : Rational := min 1 form.determinant

/-- The original positive determinant floor remains positive after including the Euclidean reference. -/
private theorem determinantFloor_positive (form : Gram Rational) (positive : form.Positive) :
    0 < determinantFloor form := Basic.lt_min (by decide +kernel) positive.2

/-- A uniform ceiling for the density on the original corner determinant. -/
private def densityCeiling (form : Gram Rational) : Rational :=
  form.determinant * (determinantFloor form / 2)⁻¹

/-- The actual normalized signed numerator is bounded independently of the auxiliary grid. -/
private theorem weightedNumerator_uniform (form : Gram Rational) (grid : Quadrature) (first last : Point Rational)
    (positive : form.Positive) :
    Fraction.abs (weightedNumerator form grid first last) ≤
      densityCeiling form * Fraction.abs (positionDeterminant first last) := by
  have density := grid.density_bounds (determinantFloor_positive form positive)
    (Basic.min_le_left 1 form.determinant) (Basic.min_le_right 1 form.determinant) le_rfl
  have divisor := (by decide +kernel : (1 : Rational) ≤ 4).trans grid.four_le_fullTurnDenominator
  have divisorPositive := (by decide +kernel : (0 : Rational) < 1).trans_le divisor
  have numeratorNonnegative := Arithmetic.mul_nonneg_direct density.1
    (Arithmetic.abs_nonneg_direct (positionDeterminant first last))
  unfold weightedNumerator
  rw [Fraction.Field.div_eq_mul_inv_direct, abs_mul_direct, abs_mul_direct,
    abs_of_nonnegative density.1, abs_of_nonnegative (Field.inv_pos_direct divisorPositive).le]
  exact (Field.divide_le_self numeratorNonnegative divisor).trans
    (Arithmetic.mul_le_mul_of_nonneg_right_direct density.2 (Arithmetic.abs_nonneg_direct _))

/-- A common rate for moving original affine corner tags with any auxiliary period grid. -/
public def refinementClockSlope (form : Gram Rational) (first last : Point Rational)
    (noncollinear : positionDeterminant first last ≠ 0) : Rational :=
  let floor := cornerQuadranceFloor form (affineCornerFloor first last noncollinear).val
  densityCeiling form * Fraction.abs (positionDeterminant first last) *
    quadranceRate form first last * (floor⁻¹) ^ 2

/-- The actual coefficient's computed shift rate is uniformly paid by the original rays. -/
private theorem coefficientSlope_le (form : Gram Rational) (grid : Quadrature) (first last : Point Rational)
    (positive : form.Positive) (noncollinear : positionDeterminant first last ≠ 0) :
    (coefficientBounds form grid first last positive).val.slope ≤
      refinementClockSlope form first last noncollinear := by
  unfold coefficientBounds
  rw [dite_eq_right noncollinear]
  exact Arithmetic.mul_le_mul_of_nonneg_right_direct
    (Arithmetic.mul_le_mul_of_nonneg_right_direct (weightedNumerator_uniform form grid first last positive)
      (quadranceRate_nonnegative form first last)) (Arithmetic.sq_nonneg_direct _)

/-- The fixed original Gram form and both rays pay changes to only the auxiliary period. -/
public def refinementPeriodSlope (form : Gram Rational) (first last : Point Rational)
    (noncollinear : positionDeterminant first last ≠ 0) : Rational :=
  let floor := (affineCornerFloor first last noncollinear).val
  form.cornerCoefficientCeiling first last floor *
    (Quadrature.densityTimeSlope (determinantFloor form) form.determinant +
      densityCeiling form * (16 * Quadrature.densityTimeSlope 1 1))

/-- Changing the full-turn period observes the same actual affine corner tags and pays their original weights. -/
private theorem affineCorner_period_sub_le (form : Gram Rational) (firstGrid lastGrid clock : Quadrature)
    (first last : Point Rational) (positive : form.Positive) (noncollinear : positionDeterminant first last ≠ 0) :
    Fraction.abs (form.affineCornerReading firstGrid clock first last -
      form.affineCornerReading lastGrid clock first last) ≤
      refinementPeriodSlope form first last noncollinear *
        ((1 / 2 : Rational) ^ firstGrid.depth + (1 / 2 : Rational) ^ lastGrid.depth) := by
  let floor := affineCornerFloor first last noncollinear
  let raw := form.affineTurningForm first last
  let weight (grid : Quadrature) := grid.density form.determinant / grid.fullTurnDenominator
  have density := firstGrid.normalized_density_depth_error lastGrid (determinantFloor_positive form positive)
    (Basic.min_le_left 1 form.determinant) (Basic.min_le_right 1 form.determinant) le_rfl
  have coeff (grid : Quadrature) (time : Rational) :
      normalizedCoefficient form grid first last time = raw time * weight grid := by
    unfold normalizedCoefficient
    dsimp only [raw, weight]
    simp only [-eq_self, -iff_self, Fraction.Field.div_eq_mul_inv_direct]
    ring1
  have localBound (cell : Cell) (member : cell ∈ clock.cells) :
      Fraction.abs (normalizedCoefficient form firstGrid first last cell.start -
        normalizedCoefficient form lastGrid first last cell.start) ≤
        refinementPeriodSlope form first last noncollinear *
          ((1 / 2 : Rational) ^ firstGrid.depth + (1 / 2 : Rational) ^ lastGrid.depth) := by
    have inside := (clock.contained member).1
    have rawBound := form.affineTurningForm_abs_le first last positive floor.val floor.property.1 cell.start
      (floor.property.2 cell.start inside.1 inside.2)
    rw [coeff, coeff, show raw cell.start * weight firstGrid - raw cell.start * weight lastGrid =
      raw cell.start * (weight firstGrid - weight lastGrid) by ring1, abs_mul_direct]
    exact (Arithmetic.mul_le_mul_direct rawBound density
      (Arithmetic.abs_nonneg_direct _) ((Arithmetic.abs_nonneg_direct _).trans rawBound)).trans_eq
      (by unfold refinementPeriodSlope densityCeiling; ring1)
  have paid := clock.chain.weightedReading_sub_le clock.ordered
    (fun cell => normalizedCoefficient form firstGrid first last cell.start)
    (fun cell => normalizedCoefficient form lastGrid first last cell.start) localBound
  unfold affineCornerReading
  rw [← Cell.taggedReading_div, ← Cell.taggedReading_div]
  exact paid.trans_eq (by rw [show (1 : Rational) - 0 = 1 by decide +kernel, Fraction.Field.one_mul])

/-- Two actual original corner readings can independently refine their corner and auxiliary period clocks.

The determinant, original rays and their computable quadrance floor
are shared. Both readings retain their own exact rational weights,
and each clock pays its own mesh width.
-/
public theorem affineCornerReading_refinement (form : Gram Rational)
    (firstGrid lastGrid firstClock lastClock : Quadrature) (first last : Point Rational)
    (positive : form.Positive) (noncollinear : positionDeterminant first last ≠ 0) :
    Fraction.abs (form.affineCornerReading firstGrid firstClock first last -
      form.affineCornerReading lastGrid lastClock first last) ≤
      refinementClockSlope form first last noncollinear *
        ((1 / 2 : Rational) ^ firstClock.depth + (1 / 2 : Rational) ^ lastClock.depth) +
      refinementPeriodSlope form first last noncollinear *
        ((1 / 2 : Rational) ^ firstGrid.depth + (1 / 2 : Rational) ^ lastGrid.depth) := by
  let a := form.affineCornerReading firstGrid firstClock first last
  let b := form.affineCornerReading firstGrid lastClock first last
  let c := form.affineCornerReading lastGrid lastClock first last
  let widths := (1 / 2 : Rational) ^ firstClock.depth + (1 / 2 : Rational) ^ lastClock.depth
  have sameRay (ray : Point Rational) : (⟨1 * ray.x, 1 * ray.y⟩ : Point Rational) = ray :=
    Point.ext (Fraction.Field.one_mul _) (Fraction.Field.one_mul _)
  have paid := affineCornerReading_sub_le_allowance form firstGrid firstClock lastClock first last
    (initial := 1) (terminal := 1) positive (by decide +kernel) (by decide +kernel)
  rw [sameRay, sameRay] at paid
  have allowance : rayReadingAllowance form firstGrid firstClock lastClock first last 1 1 positive =
      (coefficientBounds form firstGrid first last positive).val.slope * widths := by
    unfold rayReadingAllowance widths
    rw [show min (1 : Rational) 1 = 1 by decide +kernel, show Fraction.abs ((1 : Rational) - 1) = 0 by decide +kernel]
    dsimp only
    rw [show (1 : Rational) * 1 / 1 ^ 2 = 1 by decide +kernel]
    ring1
  rw [allowance] at paid
  have widthsNonnegative : 0 ≤ widths :=
    (show (0 : Rational) = 0 + 0 by decide +kernel).trans_le
      (Arithmetic.add_le_add_direct (Arithmetic.pow_nonneg_direct (by decide +kernel) _)
        (Arithmetic.pow_nonneg_direct (by decide +kernel) _))
  change Fraction.abs (a - c) ≤ _
  rw [show a - c = (a - b) + (b - c) by ring1]
  exact (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct
    (paid.trans (Arithmetic.mul_le_mul_of_nonneg_right_direct
      (coefficientSlope_le form firstGrid first last positive noncollinear) widthsNonnegative))
    (affineCorner_period_sub_le form firstGrid lastGrid lastClock first last positive noncollinear))

end Purelib.Geometry.Plane.Metric.Gram.CornerClock
