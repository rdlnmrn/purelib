module

public import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Boundary.Cap.Clock
import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Boundary.Straight
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Original induced curvature turn converges as the physical cap shrinks -/

namespace Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Cap

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Affine (affineCombination)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Surfaces.Implicit.Graph
open Purelib.Integration.Partition renaming Interval → Clock
open Purelib.LinearAlgebra.Coordinates3 (Vector)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

/-- The vertical chart component of the original outgoing cap connector. -/
private def ordinate (x y time : Rational) : Rational :=
  cutTime x * (1 - time) + (1 + y) * time

/-- The original outgoing affine norm in the graph metric, with its vertical lift factored exactly. -/
private def squaredNorm (x y time : Rational) : Rational :=
  (-(x / 2) * time) ^ 2 + (ordinate x y time) ^ 2 + (x ^ 2 * cutTime x * (1 - time)) ^ 2

/-- The exact constant signed numerator of the outgoing cap connector. -/
private def numerator (x : Rational) : Rational := cutTime x * (x / 2)

/-- The rational formula reads the true outgoing cap metric at its actual height. -/
private theorem affine_readback (x y time : Rational) :
    ((polynomialMetric height).formAt ⟨x, y⟩).affineTurningForm (ray x) (levelRay ⟨x, y⟩) time =
      numerator x / squaredNorm x y time := by
  let point := affineCombination (1 - time) (ray x) time (levelRay ⟨x, y⟩)
  have sign : positionDeterminant point ⟨(levelRay ⟨x, y⟩).x - (ray x).x,
      (levelRay ⟨x, y⟩).y - (ray x).y⟩ = numerator x := by
    dsimp only [point, positionDeterminant, affineCombination, ray, levelRay, numerator]
    ring1
  have cancel : x / 2 * 2 = x := Fraction.Field.div_mul_cancel_of_ne x 2 (by decide +kernel)
  have vertical :
      2 * x * (1 + y) * (-(x / 2) * time) + x ^ 2 * ordinate x y time = x ^ 2 * cutTime x * (1 - time) := by
    calc
      _ = x ^ 2 * cutTime x * (1 - time) + (x - (x / 2) * 2) * x * (1 + y) * time := by
        unfold ordinate
        ring1
      _ = _ := by rw [cancel]; ring1
  have norm : ((polynomialMetric height).formAt ⟨x, y⟩).quadrance point = squaredNorm x y time := by
    rw [polynomialMetric_formAt, slope_eq]
    dsimp only [Gram.quadrance, Gram.pairing]
    rw [gram, Gram.ofCoefficients_matrix]
    dsimp only [tangentX, tangentY, Vector.dot, point, affineCombination, ray, levelRay]
    calc
      _ = (-(x / 2) * time) ^ 2 + (ordinate x y time) ^ 2 +
          (2 * x * (1 + y) * (-(x / 2) * time) + x ^ 2 * ordinate x y time) ^ 2 := by unfold ordinate; ring1
      _ = _ := by rw [vertical]; rfl
  unfold Gram.affineTurningForm Gram.turningForm
  rw [sign, norm]

/-- Every original outgoing tag has a vertical component bounded between a half and two. -/
private theorem ordinate_bounds {x y time : Rational} (xInside : unit.Contains x)
    (yInside : unit.Contains y) (tag : unit.Contains time) :
    (1 / 2 : Rational) ≤ ordinate x y time ∧ ordinate x y time ≤ 2 := by
  have t : 0 ≤ time := tag.1
  have rest : 0 ≤ 1 - time := Arithmetic.sub_nonneg_direct tag.2
  have cut := cutTime_bounds xInside
  have heightLow : (1 / 2 : Rational) ≤ 1 + y :=
    (show (1 / 2 : Rational) ≤ 1 + 0 by decide +kernel).trans
      (Arithmetic.add_le_add_direct le_rfl yInside.1)
  have heightHigh : 1 + y ≤ 2 :=
    (Arithmetic.add_le_add_direct le_rfl yInside.2).trans_eq (by decide +kernel)
  have lower := Arithmetic.add_le_add_direct
    (Arithmetic.mul_le_mul_of_nonneg_right_direct
      ((show (1 / 2 : Rational) ≤ 2 / 3 by decide +kernel).trans cut.1) rest)
    (Arithmetic.mul_le_mul_of_nonneg_right_direct heightLow t)
  have upper := Arithmetic.add_le_add_direct
    (Arithmetic.mul_le_mul_of_nonneg_right_direct (cut.2.trans (by decide +kernel : (1 : Rational) ≤ 2)) rest)
    (Arithmetic.mul_le_mul_of_nonneg_right_direct heightHigh t)
  exact ⟨(show (1 / 2 : Rational) = (1 / 2) * (1 - time) + (1 / 2) * time by ring1).trans_le lower,
    upper.trans_eq (by ring1)⟩

/-- The outgoing connector stays uniformly separated from zero at all cap heights. -/
private theorem norm_floor {x y time : Rational} (xInside : unit.Contains x)
    (yInside : unit.Contains y) (tag : unit.Contains time) : (1 / 4 : Rational) ≤ squaredNorm x y time := by
  have square : (1 / 4 : Rational) ≤ (ordinate x y time) ^ 2 :=
    (show (1 / 4 : Rational) = (1 / 2 : Rational) ^ 2 by decide +kernel).trans_le
      (Arithmetic.pow_le_pow_direct (by decide +kernel) (ordinate_bounds xInside yInside tag).1 2)
  exact (show (1 / 4 : Rational) = 0 + 1 / 4 + 0 by decide +kernel).trans_le
    (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct _) square)
      (Arithmetic.sq_nonneg_direct _))

/-- The original norm difference is paid by four times the physical cap height. -/
private theorem norm_sub_le {x y time : Rational} (xInside : unit.Contains x)
    (yInside : unit.Contains y) (tag : unit.Contains time) :
    Fraction.abs (squaredNorm x y time - squaredNorm x 0 time) ≤ 4 * y := by
  let a := ordinate x y time
  let b := ordinate x 0 time
  have delta : a - b = time * y := by dsimp only [a, b, ordinate]; ring1
  have exactDifference : squaredNorm x y time - squaredNorm x 0 time = (time * y) * (a + b) := by
    calc
      _ = (a - b) * (a + b) := by dsimp only [squaredNorm, a, b]; ring1
      _ = _ := by rw [delta]
  have aBounds := ordinate_bounds xInside yInside tag
  have bBounds := ordinate_bounds xInside (by decide +kernel : unit.Contains 0) tag
  have bothLow : 0 ≤ a + b :=
    (show (0 : Rational) = 0 + 0 by decide +kernel).trans_le
      (Arithmetic.add_le_add_direct ((by decide +kernel : (0 : Rational) ≤ 1 / 2).trans aBounds.1)
        ((by decide +kernel : (0 : Rational) ≤ 1 / 2).trans bBounds.1))
  have bothHigh : a + b ≤ 4 := (Arithmetic.add_le_add_direct aBounds.2 bBounds.2).trans_eq (by decide +kernel)
  have productLow := Arithmetic.mul_nonneg_direct tag.1 yInside.1
  have productHigh : time * y ≤ y :=
    (Arithmetic.mul_le_mul_of_nonneg_right_direct tag.2 yInside.1).trans_eq (Fraction.Field.one_mul _)
  rw [exactDifference, abs_of_nonnegative (Arithmetic.mul_nonneg_direct productLow bothLow)]
  exact (Arithmetic.mul_le_mul_direct productHigh bothHigh bothLow yInside.1).trans_eq (by ring1)

/-- Every original determinant over the cap uses a uniform positive range. -/
private theorem determinant_bounds {x y : Rational} (xInside : unit.Contains x) (yInside : unit.Contains y) :
    1 ≤ graphDeterminant x y ∧ graphDeterminant x y ≤ 18 := by
  have two : (0 : Rational) ≤ 2 := by decide +kernel
  have first : 0 ≤ 2 * x := Arithmetic.mul_nonneg_direct two xInside.1
  have firstUpper : 2 * x ≤ 2 :=
    (Arithmetic.mul_le_mul_of_nonneg_left_direct xInside.2 two).trans_eq (by decide +kernel)
  have last : 0 ≤ 1 + y := (show (0 : Rational) ≤ 1 + 0 by decide +kernel).trans
    (Arithmetic.add_le_add_direct le_rfl yInside.1)
  have lastUpper : 1 + y ≤ 2 :=
    (Arithmetic.add_le_add_direct le_rfl yInside.2).trans_eq (by decide +kernel)
  have slope := Arithmetic.mul_le_mul_direct firstUpper lastUpper last two
  have slopeSq := Arithmetic.pow_le_pow_direct (Arithmetic.mul_nonneg_direct first last) slope 2
  have xSq : x ^ 2 ≤ 1 := (Arithmetic.pow_le_pow_direct xInside.1 xInside.2 2).trans_eq (by decide +kernel)
  have lastSq := Arithmetic.pow_le_pow_direct (Arithmetic.sq_nonneg_direct x) xSq 2
  exact ⟨one_le_graphDeterminant x y,
    (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct le_rfl slopeSq) lastSq).trans_eq (by decide +kernel)⟩

/-- The original determinant changes by at most twelve times the physical cap height. -/
private theorem determinant_sub_le {x y : Rational} (xInside : unit.Contains x) (yInside : unit.Contains y) :
    Fraction.abs (graphDeterminant x y - graphDeterminant x 0) ≤ 12 * y := by
  have xSq : x ^ 2 ≤ 1 := (Arithmetic.pow_le_pow_direct xInside.1 xInside.2 2).trans_eq (by decide +kernel)
  have cap : 2 + y ≤ 3 := (Arithmetic.add_le_add_direct le_rfl yInside.2).trans_eq (by decide +kernel)
  have heightPos : 0 ≤ 2 + y := (show (0 : Rational) ≤ 2 + 0 by decide +kernel).trans
    (Arithmetic.add_le_add_direct le_rfl yInside.1)
  have factor (value : Rational) : graphDeterminant x value - graphDeterminant x 0 =
      (4 * x ^ 2 * (2 + value)) * value := by unfold graphDeterminant; ring1
  rw [factor, abs_of_nonnegative (Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct
    (Arithmetic.mul_nonneg_direct (by decide +kernel) (Arithmetic.sq_nonneg_direct _)) heightPos) yInside.1)]
  have coeff := Arithmetic.mul_le_mul_direct
    (Arithmetic.mul_le_mul_of_nonneg_left_direct xSq (by decide +kernel : (0 : Rational) ≤ 4)) cap heightPos
    (by decide +kernel)
  exact Arithmetic.mul_le_mul_of_nonneg_right_direct (coeff.trans_eq (by decide +kernel)) yInside.1

/-- Two reciprocals with a common quarter floor differ by at most sixteen times the original difference. -/
private theorem inverse_sub_le {first last : Rational} (firstFloor : (1 / 4 : Rational) ≤ first)
    (lastFloor : (1 / 4 : Rational) ≤ last) :
    Fraction.abs (first⁻¹ - last⁻¹) ≤ 16 * Fraction.abs (first - last) := by
  have quarter : (0 : Rational) < 1 / 4 := by decide +kernel
  have firstPos := quarter.trans_le firstFloor
  have lastPos := quarter.trans_le lastFloor
  have exactDifference := Fraction.Field.div_sub_div_direct 1 first 1 last firstPos.ne' lastPos.ne'
  rw [Fraction.Field.div_eq_mul_inv_direct 1 first, Fraction.Field.div_eq_mul_inv_direct 1 last,
    Fraction.Field.one_mul, Fraction.Field.one_mul, Fraction.Field.div_eq_mul_inv_direct,
    Fraction.Field.inv_mul_direct] at exactDifference
  have identity : first⁻¹ - last⁻¹ = (last - first) * (first⁻¹ * last⁻¹) :=
    exactDifference.trans (by ring1)
  rw [identity, abs_mul_direct, abs_sub_comm_direct last first,
    abs_of_nonnegative (Arithmetic.mul_nonneg_direct
      (Field.inv_pos_direct firstPos).le (Field.inv_pos_direct lastPos).le)]
  have a := Field.inv_le_inv_of_pos_direct quarter firstFloor
  have b := Field.inv_le_inv_of_pos_direct quarter lastFloor
  have n := Field.inv_pos_direct quarter
  have product := Arithmetic.mul_le_mul_direct a b (Field.inv_pos_direct lastPos).le n.le
  have sixteen : ((1 / 4 : Rational)⁻¹) * ((1 / 4 : Rational)⁻¹) = 16 := by decide +kernel
  exact (Arithmetic.mul_le_mul_of_nonneg_left_direct (product.trans_eq sixteen)
    (Arithmetic.abs_nonneg_direct _)).trans_eq (by ring1)

/-- The signed numerator uses a uniform nonnegative magnitude throughout the original cap. -/
private theorem numerator_bounds {x : Rational} (inside : unit.Contains x) :
    0 ≤ numerator x ∧ numerator x ≤ 1 := by
  have two : (0 : Rational) < 2 := by decide +kernel
  have nonnegative := Field.div_nonneg_direct inside.1 two.le
  have upper : x / 2 ≤ 1 :=
    (Field.div_le_iff_pos two).mpr (inside.2.trans (by decide +kernel))
  have cut := cutTime_bounds inside
  have positive := (show (0 : Rational) ≤ 2 / 3 by decide +kernel).trans cut.1
  exact ⟨Arithmetic.mul_nonneg_direct positive nonnegative,
    (Arithmetic.mul_le_mul_direct cut.2 upper nonnegative (by decide +kernel)).trans_eq (by decide +kernel)⟩

/-- The weighted outgoing tag read on the actual induced metric before dividing by its period. -/
private def upperTag (grid : Quadrature) (x y time : Rational) : Rational :=
  grid.density (graphDeterminant x y) * (numerator x / squaredNorm x y time)

/-- Read the retained quadratic clock in the actual original cap geometry. -/
private theorem upperCorner_eq_tag (grid clock : Quadrature) (x y : Rational) :
    upperCorner grid clock x y = Clock.taggedReading clock.cells (upperTag grid x y) / grid.fullTurnDenominator := by
  rw [upperCorner_eq]
  unfold Gram.affineCornerReading
  rw [graphDeterminant_eq]
  apply congrArg (fun value : Rational => value / grid.fullTurnDenominator)
  apply Clock.taggedReading_congr
  intro cell _
  rw [upperTag, affine_readback]

/-- The physical cap height variation rate for its original raw outgoing tag. -/
public def upperRate : Rational := 48 * 4 + 36 * (16 * 4)

/-- The budget uses only positive rational constants. -/
public theorem upperRate_nonnegative : 0 ≤ upperRate := by unfold upperRate; decide +kernel

/-- The actual upper cap turn changes by a uniform rate times the physical cap height at a common tag. -/
private theorem upperTag_sub_le (grid : Quadrature) {x y time : Rational} (xInside : unit.Contains x)
    (yInside : unit.Contains y) (tag : unit.Contains time) :
    Fraction.abs (upperTag grid x y time - upperTag grid x 0 time) ≤ upperRate * y := by
  let q₁ := (squaredNorm x y time)⁻¹
  let q₀ := (squaredNorm x 0 time)⁻¹
  let w₁ := grid.density (graphDeterminant x y)
  let w₀ := grid.density (graphDeterminant x 0)
  let n := numerator x
  have zeroInside : unit.Contains 0 := by decide +kernel
  have d₁ := determinant_bounds xInside yInside
  have d₀ := determinant_bounds xInside zeroInside
  have weight := grid.density_bounds (lower := 1) (upper := 18) (by decide +kernel) le_rfl d₀.1 d₀.2
  have w₀Upper : w₀ ≤ 36 := weight.2.trans_eq (by decide +kernel)
  have weightNear := grid.density_secant (lower := 1) (by decide +kernel) le_rfl d₁.1 d₀.1
  rw [show ((1 : Rational) / 2)⁻¹ ^ 2 = 4 by decide +kernel] at weightNear
  have wNear : Fraction.abs (w₁ - w₀) ≤ 48 * y :=
    weightNear.trans ((Arithmetic.mul_le_mul_of_nonneg_left_direct (determinant_sub_le xInside yInside)
      (by decide +kernel)).trans_eq (by ring1))
  have firstFloor := norm_floor xInside yInside tag
  have lastFloor := norm_floor xInside zeroInside tag
  have posQuarter : (0 : Rational) < 1 / 4 := by decide +kernel
  have q₁Pos := Field.inv_pos_direct (posQuarter.trans_le firstFloor)
  have q₁Upper : q₁ ≤ 4 := (Field.inv_le_inv_of_pos_direct posQuarter firstFloor).trans_eq (by decide +kernel)
  have qNear : Fraction.abs (q₁ - q₀) ≤ (16 * 4) * y :=
    (inverse_sub_le firstFloor lastFloor).trans
      ((Arithmetic.mul_le_mul_of_nonneg_left_direct (norm_sub_le xInside yInside tag) (by decide +kernel)).trans_eq
        (by ring1))
  unfold upperTag
  rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
  change Fraction.abs (w₁ * (n * q₁) - w₀ * (n * q₀)) ≤ _
  have nBounds := numerator_bounds xInside
  rw [show w₁ * (n * q₁) - w₀ * (n * q₀) =
    n * ((w₁ - w₀) * q₁ + w₀ * (q₁ - q₀)) by ring1, abs_mul_direct, abs_of_nonnegative nBounds.1]
  have sum : Fraction.abs ((w₁ - w₀) * q₁ + w₀ * (q₁ - q₀)) ≤ upperRate * y := by
    refine (abs_add_le_direct _ _).trans ?_
    rw [abs_mul_direct, abs_mul_direct, abs_of_nonnegative q₁Pos.le, abs_of_nonnegative weight.1]
    have first := Arithmetic.mul_le_mul_direct wNear q₁Upper q₁Pos.le
      ((Arithmetic.abs_nonneg_direct _).trans wNear)
    have last := Arithmetic.mul_le_mul_direct w₀Upper qNear (Arithmetic.abs_nonneg_direct _) (by decide +kernel)
    exact (Arithmetic.add_le_add_direct first last).trans_eq (by unfold upperRate; ring1)
  exact (Arithmetic.mul_le_mul_direct nBounds.2 sum (Arithmetic.abs_nonneg_direct _) (by decide +kernel)).trans_eq
    (Fraction.Field.one_mul _)

/-- Moving the upper corner down by the actual cap height preserves a signed reading within the paid error. -/
public theorem upperCorner_sub_le (grid clock : Quadrature) {x y : Rational}
    (xInside : unit.Contains x) (yInside : unit.Contains y) :
    Fraction.abs (upperCorner grid clock x y - upperCorner grid clock x 0) ≤ (upperRate * y) * (1 / 4) := by
  let a := Clock.taggedReading clock.cells (upperTag grid x y)
  let b := Clock.taggedReading clock.cells (upperTag grid x 0)
  let d := grid.fullTurnDenominator
  have raw := clock.chain.weightedReading_sub_le clock.ordered
    (fun cell => upperTag grid x y cell.start) (fun cell => upperTag grid x 0 cell.start)
    (fun cell member => upperTag_sub_le grid xInside yInside (clock.contained member).1)
  rw [show (1 : Rational) - 0 = 1 by decide +kernel, Fraction.Field.one_mul] at raw
  rw [upperCorner_eq_tag, upperCorner_eq_tag]
  change Fraction.abs (a / d - b / d) ≤ _
  have pos : (0 : Rational) < 4 := by decide +kernel
  have inversePos := Field.inv_pos_direct (pos.trans_le grid.four_le_fullTurnDenominator)
  have ceiling : d⁻¹ ≤ 1 / 4 :=
    (Field.inv_le_inv_of_pos_direct pos grid.four_le_fullTurnDenominator).trans_eq (by decide +kernel)
  rw [Fraction.Field.div_eq_mul_inv_direct a, Fraction.Field.div_eq_mul_inv_direct b,
    show a * d⁻¹ - b * d⁻¹ = (a - b) * d⁻¹ by ring1, abs_mul_direct, abs_of_nonnegative inversePos.le]
  exact Arithmetic.mul_le_mul_direct raw ceiling inversePos.le ((Arithmetic.abs_nonneg_direct _).trans raw)

end Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Cap
