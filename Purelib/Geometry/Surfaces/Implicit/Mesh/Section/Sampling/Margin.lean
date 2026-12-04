module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Sampling
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Lift.Tangent
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Inspection.Clearance
import Purelib.Tactic.Ring

/-! # Uniform separation of the original sampled fiber clocks from their endpoints -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift

open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Data.Rat.Geometric.QuarterRadius
  (quarterRadius quarterRadius_add quarterRadius_antitone quarterRadius_eq_mul_pow)
open Purelib.Data.Fin (divNat modNat)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Surfaces.Implicit.TetrahedronInspection (Inspection)
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {index : Fin prepared.flat.faceCount} {weights : Fin 3 → Rational}

/-- Half of the original face clearance divided by one plus the retained slope magnitude. -/
public def clockMargin (lifted : FaceLift prepared index weights) : Rational :=
  ((Inspection.mixed lifted.readings lifted.attempt).clearance / 2) / (lifted.attempt.slopeMagnitude + 1)

/-- The original retained slope magnitude plus one is positive. -/
private theorem enlargedSlope_pos (lifted : FaceLift prepared index weights) :
    0 < lifted.attempt.slopeMagnitude + 1 :=
  Arithmetic.add_pos_of_nonneg_of_pos_direct lifted.attempt.slopeMagnitude_nonnegative (by decide +kernel)

/-- The checked original face clearance gives a strictly positive margin for the clock. -/
public theorem clockMargin_pos (lifted : FaceLift prepared index weights) : 0 < lifted.clockMargin :=
  Field.div_pos_direct (Field.div_pos_direct
    ((Inspection.mixed lifted.readings lifted.attempt).clearance_pos lifted.admitted) (by decide +kernel))
    lifted.enlargedSlope_pos

/-- Reweighting the same original face retains the same clock margin. -/
public theorem clockMargin_reweight (seed : FaceLift prepared index weights) (newWeights : Fin 3 → Rational)
    (nonnegative : ∀ index, 0 ≤ newWeights index) (total : sumFin newWeights = 1) :
    (seed.reweight newWeights nonnegative total).clockMargin = seed.clockMargin := (rfl)

/-- One additional round past admission halves the same original residual allowance. -/
public theorem CrossingSample.residual_lt_half_clearance {lifted : FaceLift prepared index weights} {depth : Nat}
    (sample : lifted.CrossingSample depth) (sufficient : lifted.interiorDepth + 1 ≤ depth) :
    Fraction.abs sample.bracket.lowerValue < lifted.samplingClearance / 2 := by
  let scale := lifted.attempt.slope.magnitude ^ 2
  let margin := lifted.samplingClearance
  have nonnegative : 0 ≤ scale := Arithmetic.sq_nonneg_direct _
  have initial := lifted.interiorDepth_residualAllowance
  have contracted : quarterRadius scale (lifted.interiorDepth + 1) < (margin / 2) ^ 2 := by
    rw [quarterRadius_add, quarterRadius_eq_mul_pow _ 1, pow_one]
    have paid := Arithmetic.mul_lt_mul_of_pos_right_direct initial (by decide +kernel : (0 : Rational) < 1 / 4)
    exact paid.trans_eq (by
      change margin ^ 2 * (1 / 4) = (margin / 2) ^ 2
      rw [Fraction.Field.div_eq_mul_inv_direct margin 2, Fraction.Field.mul_pow_direct]
      exact congrArg (fun value : Rational => margin ^ 2 * value) (by decide +kernel))
  have squared := sample.residualSq_le_quarterRadius.trans_lt
    ((quarterRadius_antitone nonnegative sufficient).trans_lt contracted)
  rw [← Bounds.Abs.abs_sq_direct] at squared
  exact Bounds.Square.lt_of_sq_lt_sq_of_nonneg
    (Field.div_nonneg_direct lifted.samplingClearance_pos.le (by decide +kernel)) squared

/-- The actual two original face observations and slope magnitude bound both saved clock distances. -/
public theorem CrossingSample.clockMargin_le {lifted : FaceLift prepared index weights} {depth : Nat}
    (sample : lifted.CrossingSample depth) (sufficient : lifted.interiorDepth + 1 ≤ depth) :
    lifted.clockMargin ≤ sample.bracket.interval.lower ∧
      lifted.clockMargin ≤ 1 - sample.bracket.interval.lower := by
  let child := input.partition.leaves.get (divNat lifted.cell)
  let native := modNat lifted.cell
  let vertices := child.tetrahedronVertices native
  let fiber := lifted.point.fiber lifted.readings.label lifted.mixed
  let read := fiber.restrict vertices (spatialEval equation)
  let clock := sample.bracket.interval.lower
  let inspection := Inspection.mixed lifted.readings lifted.attempt
  let cutoff := inspection.clearance
  let magnitude := lifted.attempt.slopeMagnitude
  have bounded := (sample.residual_lt_half_clearance sufficient).trans_le
    (Field.divide_mono lifted.samplingClearance_le (by decide +kernel))
  rw [Bounds.Abs.abs_of_nonpositive sample.bracket.below, sample.bracket.lower_eq] at bounded
  have negative : read clock ≤ 0 :=
    Eq.mp (congrArg (fun value : Rational => value ≤ 0) sample.bracket.lower_eq) sample.bracket.below
  have lowerRead : -(cutoff / 2) ≤ read clock := by
    have changed := Arithmetic.neg_le_neg_direct bounded.le
    exact changed.trans_eq (by ring1)
  have separation := (Inspection.clearance_mixed lifted.readings lifted.attempt).le
  have firstEndpoint : read 0 ≤ -cutoff := by
    have membership := lifted.attempt.firstRange.contains fiber.first
      (fun vertex outside => fiber.first_off vertex (complementaryLabel outside))
    have clear := separation.trans (Basic.min_le_left _ _)
    have signed := Arithmetic.neg_le_neg_direct clear
    have lower := (show lifted.attempt.firstRange.range.upper =
      -(-lifted.attempt.firstRange.range.upper) by ring1).trans_le signed
    change fiber.restrict vertices (spatialEval equation) 0 ≤ -cutoff
    rw [fiber.restrict_zero]
    exact membership.2.trans lower
  have lastEndpoint : cutoff ≤ read 1 := by
    have membership := lifted.attempt.lastRange.contains fiber.last
      (fun vertex outside => fiber.last_off vertex (complementaryLabel outside))
    change cutoff ≤ fiber.restrict vertices (spatialEval equation) 1
    rw [fiber.restrict_one]
    exact (separation.trans (Basic.min_le_right _ _)).trans membership.1
  have cutoffPositive : 0 < cutoff := inspection.clearance_pos lifted.admitted
  have halfPositive : 0 < cutoff / 2 := Field.div_pos_direct cutoffPositive (by decide +kernel)
  have half : cutoff / 2 ≤ cutoff := by
    apply (Field.div_le_iff_pos (by decide +kernel : (0 : Rational) < 2)).2
    have twice := Arithmetic.add_le_add_direct (Basic.le_refl cutoff) cutoffPositive.le
    exact ((show cutoff = cutoff + 0 by ring1).trans_le twice).trans_eq (by ring1)
  have firstGap : cutoff / 2 ≤ read clock - read 0 := by
    have difference := Arithmetic.sub_le_sub_direct lowerRead firstEndpoint
    have twice : cutoff / 2 + cutoff / 2 = cutoff := by
      exact (show cutoff / 2 + cutoff / 2 = (cutoff / 2) * 2 by ring1).trans
        (Fraction.Field.div_mul_cancel_of_ne cutoff 2 (by decide +kernel))
    exact (show cutoff / 2 = -(cutoff / 2) - -cutoff from
      (show cutoff / 2 = -(cutoff / 2) + (cutoff / 2 + cutoff / 2) by ring1).trans
        (by rw [twice]; ring1)).trans_le difference
  have lastGap : cutoff / 2 ≤ read 1 - read clock :=
    half.trans ((show cutoff = cutoff - 0 by ring1).trans_le
      (Arithmetic.sub_le_sub_direct lastEndpoint negative))
  have firstBound := lifted.attempt.restrict_abs_sub_le fiber
    (first := 0) (last := clock) ⟨by decide +kernel, by decide +kernel⟩ sample.clock
  have lastBound := lifted.attempt.restrict_abs_sub_le fiber
    (first := clock) (last := 1) sample.clock ⟨by decide +kernel, by decide +kernel⟩
  rw [Bounds.Abs.abs_of_nonnegative (halfPositive.trans_le firstGap).le,
    show clock - 0 = clock by ring1, Bounds.Abs.abs_of_nonnegative sample.clock.1] at firstBound
  have remaining := Arithmetic.sub_nonneg_direct sample.clock.2
  rw [Bounds.Abs.abs_of_nonnegative (halfPositive.trans_le lastGap).le,
    Bounds.Abs.abs_of_nonnegative remaining] at lastBound
  have slopeLe : magnitude ≤ magnitude + 1 :=
    (show magnitude = magnitude + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl _) (by decide +kernel : (0 : Rational) ≤ 1))
  exact ⟨(Field.div_le_iff_pos lifted.enlargedSlope_pos).2
      ((firstGap.trans firstBound).trans (Arithmetic.mul_le_mul_of_nonneg_left_direct slopeLe sample.clock.1)),
    (Field.div_le_iff_pos lifted.enlargedSlope_pos).2
      ((lastGap.trans lastBound).trans (Arithmetic.mul_le_mul_of_nonneg_left_direct slopeLe remaining))⟩

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift
