module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Curvature.Reading.GaussMap
public import Purelib.Geometry.Surfaces.Implicit.Curvature.Period.GaussMap.Projective.Transversal
import Purelib.Data.Nat.Order
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Lift.Tangent.Frame
import Purelib.Integration.Partition.Interval.Reading
import Purelib.Tactic.Ring

/-! # Projective target-area readback on an original retained implicit sample -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.CurvatureObservation.Sample

open Purelib.Data.Fin (divNat)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {index : Fin prepared.flat.faceCount} {weights : Fin 3 → Rational}
  {seed : FaceLift prepared index weights}
  {first : DerivativeRanges equation (input.partition.leaves.get (divNat seed.cell))}
  {jet : PolynomialJet first} {quarter : QuarterPeriod.Quadrature} {extraDepth : Nat} {scale chord : Cell}

/-- Evaluate the projective target-area pullback at the same original ambient sample and quarter grid. -/
public def projectiveQuarter (sample : Sample seed jet quarter extraDepth scale chord) : Rational :=
  let time := sample.crossing.bracket.interval.lower
  GaussMap.targetAreaReading quarter (PolynomialJet.gradient first 2 sample.crossing.point) sample.lift.clockDirection
    (sample.lift.chartTangent 0 time) (sample.lift.chartTangent 1 time) (jet.hessian 2 sample.crossing.point)

/-- The target quarter reading factors into the exact outward Jacobian and its actual retained projective tags. -/
public theorem projectiveQuarter_factor (sample : Sample seed jet quarter extraDepth scale chord) :
    let time := sample.crossing.bracket.interval.lower
    let normal := PolynomialJet.gradient first 2 sample.crossing.point
    sample.projectiveQuarter = GaussMap.outwardProjectiveJacobian normal sample.lift.clockDirection
        (sample.lift.chartTangent 0 time) (sample.lift.chartTangent 1 time) (jet.hessian 2 sample.crossing.point) *
      Cell.taggedReading quarter.cells (GaussMap.projectiveAreaSlice (GaussMap.projectiveCoordinates normal)) := by
  dsimp only
  rw [projectiveQuarter, GaussMap.targetAreaReading_eq, GaussMap.projectiveAreaReading_eq]
  rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- The actual chart Jacobian and the same calibrated period interval give the finite target-area residual allowance. -/
public def projectiveAllowance (sample : Sample seed jet quarter extraDepth scale chord)
    (domain : Interval.Bounds) : Rational :=
  let time := sample.crossing.bracket.interval.lower
  let gradient := PolynomialJet.gradient first 2 sample.crossing.point
  GaussMap.projectivePeriodAllowance quarter gradient sample.lift.clockDirection
    (sample.lift.chartTangent 0 time) (sample.lift.chartTangent 1 time) (jet.hessian 2 sample.crossing.point) domain

/-- The original cached curvature sum approximates the target-area pullback with the displayed rational allowance.

The image uses the unchanged original gradient, Hessian, spatial tag,
clock and auxiliary tags. The supplied original third derivative selects
an admitted projective normal chart; its two area parameters use the
same positive calibration interval.
-/
public theorem quarterRead_sub_projective_le (sample : Sample seed jet quarter extraDepth scale chord)
    (domain : Interval.Bounds) (positive : 0 < domain.lower) (unit : domain.Contains 1)
    (regular : (PolynomialJet.gradient first 2 sample.crossing.point).s ≠ 0)
    (sourceIn : let time := sample.crossing.bracket.interval.lower
      domain.Contains (Transversal.gram (PolynomialJet.gradient first 2 sample.crossing.point)
        sample.lift.clockDirection (sample.lift.chartTangent 0 time) (sample.lift.chartTangent 1 time)).determinant)
    (targetIn : domain.Contains (GaussMap.projectiveQuadrance
      (GaussMap.projectiveCoordinates (PolynomialJet.gradient first 2 sample.crossing.point)))) :
    Fraction.abs (sample.quarterRead - sample.projectiveQuarter) ≤ sample.projectiveAllowance domain := by
  let time := sample.crossing.bracket.interval.lower
  let gradient := PolynomialJet.gradient first 2 sample.crossing.point
  let period := Transversal.periodDensity gradient sample.lift.clockDirection
    (sample.lift.chartTangent 0 time) (sample.lift.chartTangent 1 time) (jet.hessian 2 sample.crossing.point)
  have raw : sample.quarterRead = Cell.taggedReading quarter.cells period :=
    sample.quarterRead_eq.trans (Cell.taggedReading_congr _ (fun cell _ => sample.period_eq cell.start))
  rw [raw]
  have interior := sample.crossing.clock_interior (Nat.le_add_right sample.lift.interiorDepth extraDepth)
  exact GaussMap.transversalPeriodReading_sub_target_le quarter gradient sample.lift.clockDirection
    (sample.lift.chartTangent 0 time) (sample.lift.chartTangent 1 time) (jet.hessian 2 sample.crossing.point)
    regular sample.gradient_clock_pos.ne' (sample.lift.chartFrame_ne_zero time interior.1 interior.2)
    domain positive unit sourceIn targetIn

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.CurvatureObservation.Sample
