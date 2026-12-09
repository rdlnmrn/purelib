module

public import Purelib.Geometry.Surfaces.Implicit.Curvature.Period.Transversal.Calibration
public import Purelib.Geometry.Surfaces.Implicit.Curvature.Period.Transversal.Variation
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.DeterminantRange
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Finite variation of the original implicit quarter from its sampled scalar factors -/

namespace Purelib.Geometry.Surfaces.Implicit.Transversal

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_of_nonnegative abs_mul_direct abs_add_le_direct)
open Purelib.Integration.Partition renaming Interval → ClockCell
open Purelib.LinearAlgebra.Coordinates3 (Matrix3)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

/-- Bound a sampled density product using the exact changes of its signed weight and positive determinant. -/
private def compareDensityProduct (grid : QuarterPeriod.Quadrature)
    (firstWeight lastWeight firstDet lastDet : Rational)
    (firstPositive : 0 < firstDet) (lastPositive : 0 < lastDet) :
    {bound : Rational //
      Fraction.abs (lastWeight * grid.density lastDet - firstWeight * grid.density firstDet) ≤ bound} := by
  let upper := max firstDet lastDet
  let period := grid.readFast upper
  let weightGap := Fraction.abs (lastWeight - firstWeight)
  let determinantGap := Fraction.abs (lastDet - firstDet)
  refine ⟨(weightGap * upper + Fraction.abs firstWeight * determinantGap) * period, ?_⟩
  have lastFloor : 0 < min 1 lastDet := Basic.lt_min (by decide +kernel) lastPositive
  have lastDensity : 0 ≤ grid.density lastDet :=
    (grid.density_bounds lastFloor (Basic.min_le_left _ _) (Basic.min_le_right _ _) (Basic.le_refl _)).1
  have densityChange := grid.density_abs_sub_le_read firstPositive lastPositive
  have ceiling := grid.density_mono lastPositive (Basic.le_max_right firstDet lastDet)
  change Fraction.abs (lastWeight * grid.density lastDet - firstWeight * grid.density firstDet) ≤ _
  have split : lastWeight * grid.density lastDet - firstWeight * grid.density firstDet =
      (lastWeight - firstWeight) * grid.density lastDet +
        firstWeight * (grid.density lastDet - grid.density firstDet) :=
    by ring1
  rw [split]
  apply (abs_add_le_direct _ _).trans
  rw [abs_mul_direct, abs_of_nonnegative lastDensity, abs_mul_direct]
  have combined := Arithmetic.add_le_add_direct
    (Arithmetic.mul_le_mul_of_nonneg_left_direct ceiling (Arithmetic.abs_nonneg_direct (lastWeight - firstWeight)))
    (Arithmetic.mul_le_mul_of_nonneg_left_direct densityChange (Arithmetic.abs_nonneg_direct firstWeight))
  exact combined.trans_eq (by
    dsimp only [weightGap, determinantGap, period, upper, QuarterPeriod.Quadrature.density]
    rw [grid.readFast_eq]
    ring1)

namespace WeightedInput

/-- The unweighted original density of the retained frame and jet at a supplied auxiliary time. -/
@[expose] public def readPeriod (input : WeightedInput) : Rational → Rational :=
  periodDensity input.gradient input.transversal input.first input.second input.hessian

/-- A finite quarter comparison uses one original unweighted reading and exact sampled scalar changes.

The two determinant and Gaussian differences use the actual evaluated
frames and jets. The retained reading is taken at the larger actual
determinant. This gives a root-free finite estimate for the same grid.
-/
public def compareQuarter (first last : WeightedInput) (grid : QuarterPeriod.Quadrature)
    (firstFrame : Vector3.determinant first.first first.second first.transversal ≠ 0)
    (lastFrame : Vector3.determinant last.first last.second last.transversal ≠ 0) :
    {bound : Rational // Fraction.abs (ClockCell.taggedReading grid.cells last.readPeriod -
      ClockCell.taggedReading grid.cells first.readPeriod) ≤ bound} := by
  let firstGauss := gaussian first.gradient first.hessian
  let lastGauss := gaussian last.gradient last.hessian
  let firstDet := (gram first.gradient first.transversal first.first first.second).determinant
  let lastDet := (gram last.gradient last.transversal last.first last.second).determinant
  have firstPositive : 0 < firstDet :=
    (gram_positive first.gradient first.transversal first.first first.second firstFrame).2
  have lastPositive : 0 < lastDet :=
    (gram_positive last.gradient last.transversal last.first last.second lastFrame).2
  let compared := compareDensityProduct grid firstGauss lastGauss firstDet lastDet firstPositive lastPositive
  refine ⟨compared.val, ?_⟩
  unfold readPeriod
  rw [frameQuarter_eq _ _ _ _ _ _ firstFrame, frameQuarter_eq _ _ _ _ _ _ lastFrame]
  exact compared.property

end WeightedInput

/-- Bound the two normal quarters from their actual Gaussian and normalized quadrance changes.

Both ambient sample jets are retained. Only one original clock reading
at the larger actual normalized quadrance pays the kernel difference.
-/
public def evaluatedNormalQuarterGap (grid : QuarterPeriod.Quadrature)
    (firstGradient lastGradient : Vector3 Rational) (firstHessian lastHessian : Matrix3 Rational)
    (firstPositive : 0 < firstGradient.quadrance) (lastPositive : 0 < lastGradient.quadrance) :
    {bound : Rational // Fraction.abs (normalQuarter grid lastGradient lastHessian -
      normalQuarter grid firstGradient firstHessian) ≤ bound} := by
  let firstScale := min 1 firstGradient.quadrance
  let lastScale := min 1 lastGradient.quadrance
  let firstWeight := gaussian firstGradient firstHessian * firstScale
  let lastWeight := gaussian lastGradient lastHessian * lastScale
  let firstDet := firstGradient.quadrance / firstScale ^ 2
  let lastDet := lastGradient.quadrance / lastScale ^ 2
  have unit : (0 : Rational) < 1 := by decide +kernel
  have firstDetPositive : 0 < firstDet :=
    Field.div_pos_direct firstPositive (Arithmetic.pow_pos_direct (Basic.lt_min unit firstPositive) 2)
  have lastDetPositive : 0 < lastDet :=
    Field.div_pos_direct lastPositive (Arithmetic.pow_pos_direct (Basic.lt_min unit lastPositive) 2)
  let compared := compareDensityProduct grid firstWeight lastWeight firstDet lastDet firstDetPositive lastDetPositive
  refine ⟨compared.val, ?_⟩
  rw [normalQuarter_eq, normalQuarter_eq]
  exact compared.property

namespace WeightedInput

/-- Bound the calibrated pair by separating the corrected area change and the ambient quarter change.

The two chart determinants transport their own corrected frames to
the common coordinates. The area comparison uses those evaluated
scales and the ambient comparison uses the retained gradient and Hessian.
-/
public def comparePulledNormalQuarter (first last : WeightedInput) (grid : QuarterPeriod.Quadrature)
    (firstJacobian lastJacobian : Rational) (firstPositive : 0 < first.gradient.quadrance)
    (lastPositive : 0 < last.gradient.quadrance) :
    let firstArea := Fraction.abs firstJacobian *
      frameAreaScale first.gradient first.transversal first.first first.second
    let lastArea := Fraction.abs lastJacobian *
      frameAreaScale last.gradient last.transversal last.first last.second
    {bound : Rational // Fraction.abs (lastArea * normalQuarter grid last.gradient last.hessian -
      firstArea * normalQuarter grid first.gradient first.hessian) ≤ bound} := by
  intro firstArea lastArea
  let firstQuarter := gaussian first.gradient first.hessian * normalScale first.gradient *
    grid.densityFast (normalParameter first.gradient)
  let variation := evaluatedNormalQuarterGap grid first.gradient last.gradient first.hessian last.hessian
    firstPositive lastPositive
  refine ⟨Fraction.abs lastArea * variation.val +
    Fraction.abs (lastArea - firstArea) * Fraction.abs firstQuarter, ?_⟩
  have firstEq : firstQuarter = normalQuarter grid first.gradient first.hessian := by
    dsimp only [firstQuarter]
    rw [grid.densityFast_eq]
    rfl
  rw [firstEq]
  let lastQuarter := normalQuarter grid last.gradient last.hessian
  change Fraction.abs (lastArea * lastQuarter - firstArea * normalQuarter grid first.gradient first.hessian) ≤ _
  have split : lastArea * lastQuarter - firstArea * normalQuarter grid first.gradient first.hessian =
      lastArea * (lastQuarter - normalQuarter grid first.gradient first.hessian) +
        (lastArea - firstArea) * normalQuarter grid first.gradient first.hessian := by ring1
  rw [split]
  apply (abs_add_le_direct _ _).trans
  rw [abs_mul_direct lastArea (lastQuarter - normalQuarter grid first.gradient first.hessian),
    abs_mul_direct (lastArea - firstArea) (normalQuarter grid first.gradient first.hessian)]
  exact Arithmetic.add_le_add_direct
    (Arithmetic.mul_le_mul_of_nonneg_left_direct variation.property (Arithmetic.abs_nonneg_direct _))
    (Basic.le_refl _)

end WeightedInput

end Purelib.Geometry.Surfaces.Implicit.Transversal
