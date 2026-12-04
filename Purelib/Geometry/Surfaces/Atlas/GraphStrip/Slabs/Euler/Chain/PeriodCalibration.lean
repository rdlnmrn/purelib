module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Euler.Chain.PeriodClock
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Observation
import Purelib.Data.Rat.Geometric.Depth
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Dyadic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric
/-! # Compare the complete framed word with its retained original period grid -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Prepared.UncutAngular

open Purelib.Approximation.Rational
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius_eq_mul_pow quarterRadius_antitone)
open Purelib.Approximation.Rational.Geometric.Search (firstQuarterBelow firstQuarterBelow_accurate)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs
open Purelib.Geometry.Plane.Metric (Field)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open Purelib.RationalFunctions.Multivariate (RationalFunction)

variable {strip : GraphStrip} {cuts : List Rational} {depth : Nat}
variable {checked : Prepared strip cuts depth} {metric : Field} {density : RationalFunction 2}
variable {frame : UncutFrame checked metric density}

/-- The unit full-turn rate follows from the original two quarter meshes. -/
private def unitTurnScale : Rational :=
  8 * ((1 : Rational)⁻¹ * QuarterPeriod.Quadrature.densityTimeSlope 1 1)

/-- Select the original period grid before the angular geometry is materialized. -/
public def calibrationDepth (tolerance : Rational) : Nat :=
  firstQuarterBelow (unitTurnScale ^ 2) 0 ((tolerance / 2) ^ 2)

/-- Two original grids compare the same Euclidean winding when the first pays the calibration tolerance. -/
private theorem unitTurn_refinement (grid later : QuarterPeriod.Quadrature) (tolerance : Rational)
    (positive : 0 < tolerance) (paid : calibrationDepth tolerance ≤ grid.depth)
    (order : grid.depth ≤ later.depth) :
    Fraction.abs (4 * later.read 1 - 4 * grid.read 1) ≤ tolerance / 2 := by
  let slope := (1 : Rational)⁻¹ * QuarterPeriod.Quadrature.densityTimeSlope 1 1
  have slopeNonnegative : 0 ≤ slope := Arithmetic.mul_nonneg_direct
    (Field.inv_pos_direct (by decide +kernel : (0 : Rational) < 1)).le
    (QuarterPeriod.Quadrature.densityTimeSlope_nonnegative (by decide +kernel : (0 : Rational) ≤ 1))
  have observed := later.read_depth_error grid (lower := 1) (parameter := 1) (by decide +kernel)
    (Basic.le_refl _) (Basic.le_refl _)
  have decrease := Depth.power_antitone (show (0 : Rational) ≤ 1 / 2 by decide +kernel)
    (show (1 / 2 : Rational) ≤ 1 by decide +kernel) order
  have close := observed.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_direct decrease (Basic.le_refl _)) slopeNonnegative)
  have same : 4 * later.read 1 - 4 * grid.read 1 = 4 * (later.read 1 - grid.read 1) := by ring1
  rw [same, abs_mul_direct, abs_of_nonnegative (by decide +kernel : (0 : Rational) ≤ 4)]
  have rate : 4 * Fraction.abs (later.read 1 - grid.read 1) ≤ (1 / 2 : Rational) ^ grid.depth * unitTurnScale := by
    refine (Arithmetic.mul_le_mul_of_nonneg_left_direct close (by decide +kernel)).trans_eq ?_
    change 4 * (slope * ((1 / 2 : Rational) ^ grid.depth + (1 / 2 : Rational) ^ grid.depth)) = _
    unfold unitTurnScale slope
    ring1
  have halfPositive : 0 < tolerance / 2 := Field.div_pos_direct positive (by decide +kernel)
  have squareNonnegative := Arithmetic.sq_nonneg_direct unitTurnScale
  have small := (quarterRadius_antitone squareNonnegative paid).trans
    (firstQuarterBelow_accurate _ squareNonnegative 0 _ (Arithmetic.exact_rational_sq_pos halfPositive.ne')).le
  refine rate.trans (Arithmetic.le_of_sq_le_sq_direct halfPositive.le ?_)
  rw [Fraction.Field.mul_pow_direct, Dyadic.half_pow_sq, Fraction.Field.mul_comm, ← quarterRadius_eq_mul_pow]
  exact small

/-- Select a sample stage paying the winding comparison against the already retained period grid.

A later reference index pays the operational winding comparison. The uniform
quarter-rate comparison transports the result back to the actual original
normalizer, without replacing that normalizer or rebuilding the frame.
-/
@[noinline] public def windingStage (saved : UncutAngular frame 1) (grid : QuarterPeriod.Quadrature)
    (tolerance : Rational) (positive : 0 < tolerance) (paid : calibrationDepth tolerance ≤ grid.depth) :
    {stage : Nat // ∀ later, stage ≤ later →
      Fraction.abs (saved.wholeSample later - 4 * grid.read 1) ≤ tolerance} := by
  let radius := tolerance / 2
  have radiusPositive : 0 < radius := Field.div_pos_direct positive (by decide +kernel)
  let cutoffs := saved.windingSampleCutoffs radius radiusPositive
  let fineDepth := max cutoffs.val.2 grid.depth
  let fine := QuarterPeriod.Quadrature.build fineDepth
  have cutoffFine : cutoffs.val.2 ≤ fineDepth := Data.Nat.Order.le_max_left _ _
  have originalFine : grid.depth ≤ fine.depth :=
    (Data.Nat.Order.le_max_right cutoffs.val.2 grid.depth).trans_eq (QuarterPeriod.Quadrature.build_depth _).symm
  exact ⟨cutoffs.val.1, fun stage later => by
    let observed := saved.wholeSample stage
    have winding := cutoffs.property stage fineDepth later cutoffFine
    have calibration := unitTurn_refinement grid fine tolerance positive paid originalFine
    change Fraction.abs (observed - 4 * grid.read 1) ≤ tolerance
    rw [show observed - 4 * grid.read 1 =
      (observed - 4 * fine.read 1) + (4 * fine.read 1 - 4 * grid.read 1) by ring1]
    exact (abs_add_le_direct _ _).trans ((Arithmetic.add_le_add_direct winding calibration).trans_eq
      (calc
        tolerance / 2 + tolerance / 2 = tolerance * ((2 : Rational)⁻¹ + 2⁻¹) := by
          simp only [Fraction.Field.div_eq_mul_inv_direct]
          ring1
        _ = tolerance := by
          rw [show (2 : Rational)⁻¹ + 2⁻¹ = 1 by decide +kernel, Fraction.Field.mul_one_direct]))⟩

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Prepared.UncutAngular
