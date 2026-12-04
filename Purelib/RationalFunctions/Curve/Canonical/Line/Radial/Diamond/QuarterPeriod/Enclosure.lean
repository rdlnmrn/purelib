module

public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Quadrature
public import Purelib.Data.Rat.Interval.Basic
import Purelib.Integration.Partition.Interval.Reading.Enclosure
import Purelib.Data.Rat.Interval.Arithmetic.Reciprocal
import Purelib.Data.Rat.Interval.Arithmetic.Square

/-! # Rational enclosures of the original positive-quarter clock -/

namespace Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Interval.Arithmetic (constant add sub mul scale add_contains sub_contains mul_contains
  scale_contains reciprocal reciprocal_contains)
open Purelib.Integration.Partition renaming Interval → Cell

/-- Evaluate the exact quadratic norm by enclosing its original two squared terms. -/
private def normRange (parameter time : Bounds) : Bounds :=
  add (sub (constant 1) time).square (mul parameter time.square)

/-- Each contained parameter and clock point has its original norm in the computed range. -/
private theorem normRange_contains {parameter time : Bounds} {p t : Rational}
    (parameterInside : parameter.Contains p) (timeInside : time.Contains t) :
    (normRange parameter time).Contains (norm p t) :=
  add_contains _ _
    (Bounds.square_contains (sub_contains ⟨le_rfl, le_rfl⟩ timeInside))
    (mul_contains _ _ parameterInside (Bounds.square_contains timeInside))

/-- Retain the known positive lower bound when inverting an interval computation of the norm. -/
private def positiveNormRange (parameter time : Bounds) : Bounds :=
  ⟨max (1 / 2) (normRange parameter time).lower, max (1 / 2) (normRange parameter time).upper,
    Basic.max_le (Basic.le_max_left _ _) ((normRange parameter time).valid.trans (Basic.le_max_right _ _))⟩

/-- Enclose the exact density kernel over one original clock cell. -/
private def densityCell (parameter time : Bounds) : Bounds :=
  let values := positiveNormRange parameter time
  mul parameter (reciprocal values ((by decide +kernel : (0 : Rational) < 1 / 2).trans_le
    (Basic.le_max_left _ _)))

/-- The density cell contains the original weighted reciprocal at every enclosed source point. -/
private theorem densityCell_contains {parameter time : Bounds} {p t : Rational}
    (parameterInside : parameter.Contains p) (floor : 1 ≤ p) (timeInside : time.Contains t) :
    (densityCell parameter time).Contains (densityKernel p t) := by
  have raw := normRange_contains parameterInside timeInside
  have bounded : (positiveNormRange parameter time).Contains (norm p t) :=
    ⟨Basic.max_le (floor_le_norm (lower := 1) (by decide +kernel) le_rfl floor t) raw.1,
      raw.2.trans (Basic.le_max_right _ _)⟩
  exact mul_contains _ _ parameterInside (reciprocal_contains _ _ bounded)

/-- Enclose quarter-turn density across the supplied interval of original positive weights.

Each retained subdivision bounds its own weighted reciprocal kernel
without choosing a sample or a square root.
-/
public def densityEnclosure (parameter : Bounds) (depth : Nat) : Bounds :=
  Cell.dyadicEnclosure (densityCell parameter) span depth

/-- The enclosure contains all subsequent tagged readings of each original weight at least one. -/
public theorem densityEnclosure_contains {parameter : Bounds} {p : Rational}
    (inside : parameter.Contains p) (floor : 1 ≤ p) (depth extra : Nat) :
    (densityEnclosure parameter depth).Contains ((Quadrature.build (depth + extra)).density p) := by
  rw [Quadrature.density_eq_tagged, (Quadrature.build (depth + extra)).cells_eq, Quadrature.build_depth]
  change (Cell.dyadicEnclosure (densityCell parameter) span depth).Contains
    (Cell.taggedReading (Cell.dyadic span (depth + extra)) (densityKernel p))
  exact Cell.dyadicEnclosure_contains (densityKernel p) (densityCell parameter) span depth extra
    (fun _ _ _ timeInside => densityCell_contains inside floor timeInside)

/-- Enclose the normalizer that converts original quarter-density readings to full turns.

The left endpoint retains the analytic lower bound four, so every
contained normalizer has a usable reciprocal.
-/
public def normalizerEnclosure (depth : Nat) : {values : Bounds // 4 ≤ values.lower} :=
  let raw := scale 4 (densityEnclosure (constant 1) depth).square
  ⟨⟨max 4 raw.lower, max 4 raw.upper,
    Basic.max_le (Basic.le_max_left _ _) (raw.valid.trans (Basic.le_max_right _ _))⟩, Basic.le_max_left _ _⟩

/-- Each later dyadic normalizer lies in the original interval of full-turn denominators. -/
public theorem normalizerEnclosure_contains (depth extra : Nat) :
    (normalizerEnclosure depth).val.Contains (Quadrature.build (depth + extra)).fullTurnDenominator := by
  let grid := Quadrature.build (depth + extra)
  have unit := densityEnclosure_contains (parameter := constant 1) (p := 1)
    ⟨le_rfl, le_rfl⟩ le_rfl depth extra
  have density : grid.density 1 = grid.read 1 := Fraction.Field.one_mul _
  change (densityEnclosure (constant 1) depth).Contains (grid.density 1) at unit
  rw [density] at unit
  have raw := scale_contains 4 _ (Bounds.square_contains unit)
  exact ⟨Basic.max_le grid.four_le_fullTurnDenominator raw.1, raw.2.trans (Basic.le_max_right _ _)⟩

end Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod
