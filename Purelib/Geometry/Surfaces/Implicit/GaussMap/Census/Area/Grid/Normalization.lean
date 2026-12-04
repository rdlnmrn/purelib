module

public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Area.Grid
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Observation.Trisection
import Purelib.Data.Rat.Geometric.Depth
import Purelib.Geometry.Surfaces.Implicit.GaussMap.Area.EdgePrimitive
import Purelib.Geometry.Surfaces.Implicit.GaussMap.Area.Symmetry
import Purelib.Geometry.Rational.Box.Dimensions
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric
/-! # Normalize the original inverse grid on one dominant projective chart -/

namespace Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Named.DyadicGrid

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions (horizontalSpan verticalSpan)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Content (boxContent boxContent_nonneg)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

private theorem abs_div_sub_third_le {signed positive denominator reflectionRate quadrantRate : Rational}
    (floor : 0 < denominator)
    (reflected : Fraction.abs (signed - 4 * positive) ≤ reflectionRate)
    (quadrants : Fraction.abs (12 * positive - denominator) ≤ quadrantRate) :
    Fraction.abs (signed / denominator - 1 / 3) ≤ (3 * reflectionRate + quadrantRate) / (3 * denominator) := by
  have threePos : (0 : Rational) < 3 := by decide +kernel
  have joinedPos := Arithmetic.mul_pos_direct threePos floor
  have numerator : Fraction.abs (3 * signed - denominator) ≤ 3 * reflectionRate + quadrantRate := by
    have alter : 3 * signed - denominator = 3 * (signed - 4 * positive) + (12 * positive - denominator) := by ring1
    have first := Arithmetic.mul_le_mul_of_nonneg_left_direct reflected threePos.le
    rw [← Bounds.Abs.abs_of_nonnegative threePos.le, ← Bounds.Abs.abs_mul_direct] at first
    rw [alter]
    exact (Bounds.Abs.abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct first quadrants)
  have identity : signed / denominator - 1 / 3 = (3 * signed - denominator) / (3 * denominator) := by
    apply Fraction.Field.mul_right_cancel_of_ne joinedPos.ne'
    rw [Fraction.Field.div_mul_cancel_of_ne _ _ joinedPos.ne']
    calc
      _ = (signed / denominator * denominator) * 3 - ((1 : Rational) / 3 * 3) * denominator := by ring1
      _ = _ := by
        rw [Fraction.Field.div_mul_cancel_of_ne _ _ floor.ne',
          Fraction.Field.div_mul_cancel_of_ne _ _ threePos.ne']
        ring1
  rw [identity]
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  have scale := (Field.inv_pos_direct joinedPos).le
  rw [Bounds.Abs.abs_mul_direct, Bounds.Abs.abs_of_nonnegative scale]
  exact Arithmetic.mul_le_mul_of_nonneg_right_direct numerator scale

private theorem coordinate_abs_le_one {x : Rational} (lower : -1 ≤ x) (upper : x ≤ 1) :
    Fraction.abs x ≤ 1 := by
  change max x (-x) ≤ 1
  exact Basic.max_le upper ((Arithmetic.neg_le_neg_direct lower).trans_eq (by decide +kernel))

/-- The actual chart grid's retagging, reflection, and rational area normalization allowances. -/
public def normalizationAllowance (target : Box) (depth : Nat) (period : QuarterPeriod.Quadrature) : Rational :=
  (112 * (target.widthX + target.widthY) * (1 / 2 : Rational) ^ (depth + 1) /
    (2 * period.fullTurnDenominator)) * boxContent target +
  (3 * (8 * (1 / 2 : Rational) ^ depth) +
    (12 * (1266 * (1 / 2 : Rational) ^ depth + 44 * (1 / 2 : Rational) ^ depth +
      256 * (1 / 2 : Rational) ^ period.depth) +
      4 * QuarterPeriod.Quadrature.thirdProductRate * (1 / 2 : Rational) ^ period.depth)) /
    (3 * period.fullTurnDenominator)

/-- The part of the normalization allowance that decreases with spatial comparison depth. -/
public def normalizationSpatialRate (target : Box) (period : QuarterPeriod.Quadrature) : Rational :=
  (112 * (target.widthX + target.widthY) * (1 / 2) / (2 * period.fullTurnDenominator)) * boxContent target +
    (3 * 8 + 12 * (1266 + 44)) / (3 * period.fullTurnDenominator)

/-- The numerator coefficient of the normalization error of the original auxiliary period. -/
private def quarterCoefficient : Rational := 12 * 256 + 4 * QuarterPeriod.Quadrature.thirdProductRate

/-- The exact normalization allowance from the actual auxiliary period grid alone. -/
public def normalizationQuarterAllowance (period : QuarterPeriod.Quadrature) : Rational :=
  (quarterCoefficient / (3 * period.fullTurnDenominator)) * (1 / 2 : Rational) ^ period.depth

/-- The geometric normalization decomposes into independent spatial and auxiliary errors. -/
public theorem normalizationAllowance_eq_split (target : Box) (depth : Nat) (period : QuarterPeriod.Quadrature) :
    normalizationAllowance target depth period =
      normalizationQuarterAllowance period + normalizationSpatialRate target period * (1 / 2 : Rational) ^ depth := by
  unfold normalizationAllowance normalizationQuarterAllowance normalizationSpatialRate quarterCoefficient
  rw [pow_succ]
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- The spatial normalization coefficient is nonnegative on the original rectangle. -/
public theorem normalizationSpatialRate_nonnegative (target : Box) (period : QuarterPeriod.Quadrature) :
    0 ≤ normalizationSpatialRate target period := by
  let d := period.fullTurnDenominator
  have positive : 0 < d := (show (0 : Rational) < 4 by decide +kernel).trans_le period.four_le_fullTurnDenominator
  have two : (0 : Rational) < 2 := by decide +kernel
  have three : (0 : Rational) < 3 := by decide +kernel
  have widths : 0 ≤ target.widthX + target.widthY := by
    have paid := Arithmetic.add_le_add_direct target.widthX_nonneg target.widthY_nonneg
    rw [show (0 : Rational) + 0 = 0 by decide +kernel] at paid
    exact paid
  have retag := Field.div_nonneg_direct (Arithmetic.mul_nonneg_direct
    (Arithmetic.mul_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 112) widths)
    (by decide +kernel : (0 : Rational) ≤ 1 / 2)) (Arithmetic.mul_pos_direct two positive).le
  have reflected := Field.div_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 3 * 8 + 12 * (1266 + 44))
    (Arithmetic.mul_pos_direct three positive).le
  have joined := Arithmetic.add_le_add_direct
    (Arithmetic.mul_nonneg_direct retag (boxContent_nonneg target)) reflected
  rw [show (0 : Rational) + 0 = 0 by decide +kernel] at joined
  exact joined

/-- A uniform coefficient for auxiliary normalization uses the original positive full-turn floor. -/
public def normalizationQuarterRate : Rational := max 0 quarterCoefficient / 12

/-- The uniform rate is nonnegative independently of the original period depth. -/
public theorem normalizationQuarterRate_nonnegative : 0 ≤ normalizationQuarterRate :=
  Field.div_nonneg_direct (Basic.le_max_left 0 quarterCoefficient) (by decide +kernel)

/-- The original auxiliary period allowance decays at its own dyadic grid depth. -/
public theorem normalizationQuarterAllowance_le_rate (period : QuarterPeriod.Quadrature) :
    normalizationQuarterAllowance period ≤ normalizationQuarterRate * (1 / 2 : Rational) ^ period.depth := by
  let d := period.fullTurnDenominator
  let coefficient := max 0 quarterCoefficient
  have lower : (12 : Rational) ≤ 3 * d :=
    (show (12 : Rational) = 3 * 4 by decide +kernel).trans_le
      (Arithmetic.mul_le_mul_of_nonneg_left_direct period.four_le_fullTurnDenominator (by decide +kernel))
  have three : (0 : Rational) < 3 := by decide +kernel
  have positive : 0 < d := (show (0 : Rational) < 4 by decide +kernel).trans_le period.four_le_fullTurnDenominator
  have paid := (Field.divide_mono (Basic.le_max_right 0 quarterCoefficient)
    (Arithmetic.mul_pos_direct three positive)).trans
    (Field.div_le_div_of_nonneg_left_direct (Basic.le_max_left 0 quarterCoefficient) (by decide +kernel) lower)
  exact Arithmetic.mul_le_mul_of_nonneg_right_direct paid (Arithmetic.pow_nonneg_direct (by decide +kernel) _)

/-- Select a sufficient auxiliary depth from the remaining positive linear budget. -/
public def normalizationQuarterDepthFor (multiplier tolerance : Rational) : Nat :=
  Depth.geometricDepth (multiplier * normalizationQuarterRate) (tolerance / 2)

/-- At the selected depth the actual auxiliary normalization spends less than the remaining budget. -/
public theorem scaled_normalizationQuarterAllowance_lt_of_depth (period : QuarterPeriod.Quadrature)
    {multiplier tolerance : Rational} (nonnegative : 0 ≤ multiplier) (positive : 0 < tolerance)
    (sufficient : normalizationQuarterDepthFor multiplier tolerance ≤ period.depth) :
    multiplier * normalizationQuarterAllowance period < tolerance := by
  let coefficient := multiplier * normalizationQuarterRate
  have coefficientNonnegative : 0 ≤ coefficient :=
    Arithmetic.mul_nonneg_direct nonnegative normalizationQuarterRate_nonnegative
  have halfPositive := Field.div_pos_direct positive (by decide +kernel : (0 : Rational) < 2)
  have contraction := Depth.geometricDepth_sufficient coefficientNonnegative halfPositive
  have later := Depth.power_antitone (by decide +kernel : (0 : Rational) ≤ 2 / 3)
    (by decide +kernel : (2 / 3 : Rational) ≤ 1) sufficient
  have compared := Arithmetic.pow_le_pow_direct (by decide +kernel : (0 : Rational) ≤ 1 / 2)
    (by decide +kernel : (1 / 2 : Rational) ≤ 2 / 3) period.depth
  calc
    _ ≤ multiplier * (normalizationQuarterRate * (1 / 2 : Rational) ^ period.depth) :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct (normalizationQuarterAllowance_le_rate period) nonnegative
    _ = (1 / 2 : Rational) ^ period.depth * coefficient := by unfold coefficient; ring1
    _ ≤ (2 / 3 : Rational) ^ normalizationQuarterDepthFor multiplier tolerance * coefficient :=
      Arithmetic.mul_le_mul_of_nonneg_right_direct (compared.trans later) coefficientNonnegative
    _ ≤ tolerance / 2 := contraction
    _ < tolerance := Field.half_lt_self positive

/-- The signed projective chart's actual two-anchor grid weight approaches one third of a full turn.

The three axes use the same square. This compares the actual inverse-cell
tags using the original quarter bank, without exact angle evaluation or a
square root. The spatial and quarter depths remain independent.
-/
public theorem abs_targetWeight_sub_third_le (target : Box) (depth : Nat) (period : QuarterPeriod.Quadrature)
    (left : target.xLower = -1) (right : target.xUpper = 1)
    (bottom : target.yLower = -1) (top : target.yUpper = 1) :
    Fraction.abs (targetWeight (depth + 1) target period - 1 / 3) ≤ normalizationAllowance target depth period := by
  let tags := lowerTag (depth + 1) target
  let actual := targetWeight (depth + 1) target period
  let reference := retaggedWeight (depth + 1) target period tags
  have bounded (p : Point Rational) (inside : target.Contains ⟨p.x, p.y⟩) :
      Fraction.abs p.x ≤ 1 ∧ Fraction.abs p.y ≤ 1 := by
    constructor
    · exact coordinate_abs_le_one (by rw [← left]; exact inside.1) (by rw [← right]; exact inside.2.1)
    · exact coordinate_abs_le_one (by rw [← bottom]; exact inside.2.2.1) (by rw [← top]; exact inside.2.2.2)
  have retag := abs_targetWeight_sub_retaggedWeight_le (depth + 1) target period tags
    (lowerTag_inside (depth + 1) target) bounded
  have reflected := abs_projectiveSignedSquareArea_sub_four_unit_le
    (horizontalSpan target) (verticalSpan target) left right bottom top depth period
  have quarter := projectiveUnitSquareArea_normalization_error
    (QuarterPeriod.Quadrature.build depth) (QuarterPeriod.Quadrature.build depth) period
  rw [QuarterPeriod.Quadrature.build_depth] at quarter
  have denominatorPos := (show (0 : Rational) < 4 by decide +kernel).trans_le period.four_le_fullTurnDenominator
  have normalized := abs_div_sub_third_le denominatorPos reflected quarter
  rw [← retaggedWeight_lower_eq_product (depth + 1) target period] at normalized
  change Fraction.abs (actual - 1 / 3) ≤ _
  rw [show actual - (1 : Rational) / 3 = (actual - reference) + (reference - 1 / 3) by ring1]
  exact (Bounds.Abs.abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct retag normalized)

end Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Named.DyadicGrid
