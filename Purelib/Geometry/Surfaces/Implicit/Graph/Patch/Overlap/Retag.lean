module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Overlap
public import Purelib.Geometry.Surfaces.Implicit.Curvature.Period.Jet
import Purelib.Geometry.Surfaces.Implicit.Curvature.Area.Patch.Variation
import Purelib.Integration.Partition.Interval.Reading
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Interval.Arithmetic.Width
import Purelib.Tactic.Ring

/-! # Retagging a signed curvature reading at the projected point of an overlapping graph chart -/

namespace Purelib.Geometry.Surfaces.Implicit

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_mul_direct abs_of_nonnegative abs_of_nonpositive abs_sq_direct)
open Purelib.Geometry.Space (Box)
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {equation : Sparse Rational 3} {box : Box} {ranges : DerivativeRanges equation box} {normal : Fin 3}

/-- The common finite period grid pays a change between actual ambient points by its original spatial variation.

The supplied squared radius bounds each coordinate of the actual
displacement. The error is measured in normalized full-turn units.
-/
public theorem PolynomialJet.fullTurnValue_abs_sub_le (jet : PolynomialJet ranges)
    (variation : PeriodVariation jet normal) (grid : QuarterPeriod.Quadrature)
    {first last : Fin 3 → Rational} (firstInside : box.Contains first) (lastInside : box.Contains last)
    {distanceSq error : Rational} (distance : 0 ≤ distanceSq) (nonnegative : 0 ≤ error)
    (coordinates : ∀ axis, (first axis - last axis) ^ 2 ≤ distanceSq)
    (paid : variation.spatial * distanceSq ≤ (grid.fullTurnDenominator * error) ^ 2) :
    Fraction.abs (jet.fullTurnValue normal grid first - jet.fullTurnValue normal grid last) ≤ error := by
  let denominator := grid.fullTurnDenominator
  have positive : 0 < denominator :=
    (by decide +kernel : (0 : Rational) < 4).trans_le grid.four_le_fullTurnDenominator
  let left := jet.periodValue normal first
  let right := jet.periodValue normal last
  have perClock (clock : Cell) (member : clock ∈ grid.cells) :
      Fraction.abs (left clock.start - right clock.start) ≤ denominator * error := by
    have inside := (grid.contained member).1
    have localBound := variation.paid first last clock.start clock.start distanceSq firstInside lastInside
      inside.1 inside.2 inside.1 inside.2 distance coordinates
    rw [sub_self, show (0 : Rational) ^ 2 = 0 by decide +kernel, mul_zero, add_zero] at localBound
    apply Arithmetic.nonnegative_le_of_sq_le_sq (Arithmetic.mul_nonneg_direct positive.le nonnegative)
    rw [abs_sq_direct]
    exact localBound.trans paid
  have folded := grid.chain.weightedReading_sub_le grid.ordered
    (fun clock => left clock.start) (fun clock => right clock.start) perClock
  change Fraction.abs (Cell.taggedReading grid.cells left - Cell.taggedReading grid.cells right) ≤
    (1 - 0) * (denominator * error) at folded
  rw [show (1 : Rational) - 0 = 1 by decide +kernel, one_mul] at folded
  rw [jet.fullTurnValue_periodReading, jet.fullTurnValue_periodReading]
  let first := Cell.taggedReading grid.cells left
  let last := Cell.taggedReading grid.cells right
  have difference : first / denominator - last / denominator = (first - last) / denominator := by
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  change Fraction.abs (first / denominator - last / denominator) ≤ error
  rw [difference, Fraction.Field.div_eq_mul_inv_direct, abs_mul_direct,
    abs_of_nonnegative (Field.inv_pos_direct positive).le, ← Fraction.Field.div_eq_mul_inv_direct]
  exact (Field.div_le_iff_pos positive).mpr (folded.trans_eq (by ring1))

namespace Graph.Patch

/-- The orientation of the original implicit patch relative to its positive cyclic parameter order. -/
private def orientationFactor (patch : Patch equation box normal) : Rational :=
  match patch.orientation with
  | .positive _ => 1
  | .negative _ => -1

/-- The retained orientation factor has unit magnitude. -/
private theorem abs_orientationFactor (patch : Patch equation box normal) :
    Fraction.abs patch.orientationFactor = 1 := by
  unfold orientationFactor
  split <;> decide +kernel

/-- The oriented original finite normalized curvature coefficient. -/
public def orientedFullTurnAt (patch : Patch equation box normal) (jet : PolynomialJet ranges)
    (grid : QuarterPeriod.Quadrature) (point : Fin 3 → Rational) : Rational :=
  patch.orientationFactor * jet.fullTurnValue normal grid point

/-- The retained patch orientation reads the evaluated pivot sign at every original in-box point. -/
public theorem orientedFullTurnAt_eq (patch : Patch equation box normal) (jet : PolynomialJet ranges)
    (grid : QuarterPeriod.Quadrature) {point : Fin 3 → Rational} (inside : box.Contains point) :
    let pivot := (equation.coordinateDerivative normal).eval point
    patch.orientedFullTurnAt jet grid point = (Fraction.abs pivot / pivot) * jet.fullTurnValue normal grid point := by
  let pivot := (equation.coordinateDerivative normal).eval point
  have inRange : (patch.tests.secants normal).range.Contains pivot := by
    unfold pivot
    rw [← PolynomialJet.gradient_pivot ranges normal point]
    exact patch.gradient_pivot_mem ranges inside
  have read : patch.orientationFactor = Fraction.abs pivot / pivot := by
    unfold orientationFactor
    split
    · rename_i positive _
      have yes := positive.trans_le inRange.1
      rw [abs_of_nonnegative yes.le, Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.mul_inv_cancel _ yes.ne']
    · rename_i negative _
      have yes := lt_of_le_of_lt inRange.2 negative
      rw [abs_of_nonpositive yes.le, Fraction.Field.div_eq_mul_inv_direct,
        show -pivot * pivot⁻¹ = -(pivot * pivot⁻¹) by ring1, Fraction.Field.mul_inv_cancel _ yes.ne]
  unfold orientedFullTurnAt
  rw [read]

/-- The original graph's oriented finite value moves by the same certified variation as its unsigned orientation. -/
public theorem orientedFullTurnAt_abs_sub_le (patch : Patch equation box normal) (jet : PolynomialJet ranges)
    (variation : PolynomialJet.PeriodVariation jet normal) (grid : QuarterPeriod.Quadrature)
    {first last : Fin 3 → Rational} (firstInside : box.Contains first) (lastInside : box.Contains last)
    {distanceSq error : Rational} (distance : 0 ≤ distanceSq) (nonnegative : 0 ≤ error)
    (coordinates : ∀ axis, (first axis - last axis) ^ 2 ≤ distanceSq)
    (paid : variation.spatial * distanceSq ≤ (grid.fullTurnDenominator * error) ^ 2) :
    Fraction.abs (patch.orientedFullTurnAt jet grid first - patch.orientedFullTurnAt jet grid last) ≤ error := by
  unfold orientedFullTurnAt
  rw [show patch.orientationFactor * jet.fullTurnValue normal grid first -
    patch.orientationFactor * jet.fullTurnValue normal grid last =
    patch.orientationFactor * (jet.fullTurnValue normal grid first - jet.fullTurnValue normal grid last) by ring1,
    abs_mul_direct, patch.abs_orientationFactor, one_mul]
  exact jet.fullTurnValue_abs_sub_le variation grid firstInside lastInside distance nonnegative coordinates paid

/-- The retained whole-box curvature enclosure also pays the magnitude of each oriented reading. -/
public theorem orientedFullTurnAt_abs_le_magnitude (patch : Patch equation box normal)
    (jet : PolynomialJet ranges) (grid : QuarterPeriod.Quadrature) {point : Fin 3 → Rational}
    (inside : box.Contains point) :
    Fraction.abs (patch.orientedFullTurnAt jet grid point) ≤ (patch.curvatureRange jet grid).val.magnitude := by
  unfold orientedFullTurnAt
  rw [abs_mul_direct, patch.abs_orientationFactor, one_mul]
  exact Interval.Bounds.abs_le_magnitude ((patch.curvatureRange jet grid).property point inside)

/-- The finite original target-chart lift of a common projected tag pays only the target normal shift.

The source supplies the original equation residual at the same common
anchor. The target's retained bracket width and secant margin
determine the squared displacement threshold for its own curvature
variation, without a rational square-root operation.
-/
public theorem orientedFullTurnAt_projected_abs_sub_le (patch : Patch equation box normal)
    (jet : PolynomialJet ranges) (variation : PolynomialJet.PeriodVariation jet normal)
    (grid : QuarterPeriod.Quadrature) {anchor : Fin 3 → Rational} (inside : box.Contains anchor)
    {residual : Rational} (small : Fraction.abs (equation.eval anchor) ≤ residual) (depth : Nat)
    {error : Rational} (nonnegative : 0 ≤ error)
    (paid : variation.spatial * patch.liftAtAllowance residual depth normal ^ 2 ≤
      (grid.fullTurnDenominator * error) ^ 2) :
    let moved := patch.liftAt (patch.project anchor) (patch.project_inside inside) depth
    Fraction.abs (patch.orientedFullTurnAt jet grid moved - patch.orientedFullTurnAt jet grid anchor) ≤ error := by
  let moved := patch.liftAt (patch.project anchor) (patch.project_inside inside) depth
  let radius := patch.liftAtAllowance residual depth normal
  change Fraction.abs (patch.orientedFullTurnAt jet grid moved - patch.orientedFullTurnAt jet grid anchor) ≤ error
  apply patch.orientedFullTurnAt_abs_sub_le jet variation grid (patch.liftAt_inside _ _ _) inside
    (Arithmetic.sq_nonneg_direct radius) nonnegative _ paid
  intro axis
  by_cases same : axis = normal
  · subst axis
    rw [← abs_sq_direct]
    exact Arithmetic.pow_le_pow_direct (Arithmetic.abs_nonneg_direct _)
      (patch.liftAtAllowance_covers inside small depth normal) 2
  · change (moved axis - anchor axis) ^ 2 ≤ radius ^ 2
    unfold moved
    rw [patch.liftAt_project_transverse inside depth axis same, sub_self,
      show (0 : Rational) ^ 2 = 0 by decide +kernel]
    exact Arithmetic.sq_nonneg_direct radius

end Graph.Patch

end Purelib.Geometry.Surfaces.Implicit
