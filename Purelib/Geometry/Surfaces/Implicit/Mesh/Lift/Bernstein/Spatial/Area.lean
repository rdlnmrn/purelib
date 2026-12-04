module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Lift.Bernstein.Spatial.Tangent
public import Purelib.Approximation.Rational.Bernstein.Triangle.Metric.Curvature
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Observation.Scale
import Purelib.Data.List.Rat.Linear
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Comparing an original implicit area tag with its contracted quadratic face

The actual Green expression uses the same induced chart as the
quadratic boundary. The original finite implicit sample contributes
its own retained polynomial jet and period source. The stated
allowance reads their actual curvature, Gram and finite period-scale
differences in the same unnormalized units.
-/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.BernsteinFace.Subtriangle

open Purelib.Data.Fin (divNat)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_add_le_direct abs_mul_direct abs_of_nonnegative)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Connection Curvature Field)
open Purelib.Geometry.Plane.Metric.Curvature.Expressions.Density.Period (areaAt)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Surfaces
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open QuarterPeriod (Quadrature)
open FaceLift (ConvexWeights)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {face : Fin prepared.flat.faceCount} {weights : Fin 3 → Rational}
  {seed : FaceLift prepared face weights} {anchor reference : ConvexWeights} {depth clockDepth queryDepth : Nat}

/-- Fold the exact original crossing's retained period function into its Gaussian and Gram readings. -/
private theorem sampleQuarter_eq
    (query : (seed.withWeights (subtriangleWeights anchor depth reference)).CrossingSample queryDepth)
    {derivatives : DerivativeRanges equation (input.partition.leaves.get (divNat seed.cell))}
    (jet : PolynomialJet derivatives)
    (sufficient : (seed.withWeights (subtriangleWeights anchor depth reference)).interiorDepth ≤ queryDepth)
    (grid : Quadrature) :
    let lift := seed.withWeights (subtriangleWeights anchor depth reference)
    let time := query.bracket.interval.lower
    let gradient := PolynomialJet.gradient derivatives 2 query.point
    let first := lift.chartTangent 0 time
    let last := lift.chartTangent 1 time
    let det := (Transversal.gram gradient lift.clockDirection first last).determinant
    Cell.taggedReading grid.cells (query.preparePeriodDensity jet sufficient).val =
      Implicit.gaussian gradient (jet.hessian 2 query.point) * grid.density det := by
  dsimp only
  let lift := seed.withWeights (subtriangleWeights anchor depth reference)
  let time := query.bracket.interval.lower
  let gradient := PolynomialJet.gradient derivatives 2 query.point
  let first := lift.chartTangent 0 time
  let last := lift.chartTangent 1 time
  let det := (Transversal.gram gradient lift.clockDirection first last).determinant
  let ambient := jet.hessian 2 query.point
  let curvature := Implicit.gaussian gradient ambient
  let saved := query.preparePeriodDensity jet sufficient
  have interior := query.clock_interior sufficient
  have frame := lift.chartFrame_ne_zero time interior.1 interior.2
  have exactTag (tag : Rational) : saved.val tag = curvature * QuarterPeriod.densityKernel det tag := by
    rw [saved.property, Transversal.periodDensity_chart _ _ _ _ _ _ frame, Transversal.chart_form]
    rfl
  calc
    _ = Cell.taggedReading grid.cells (fun tag => curvature * QuarterPeriod.densityKernel det tag) :=
      Cell.taggedReading_congr _ (fun cell _ => exactTag cell.start)
    _ = (grid.cells.map fun cell => (cell.signedLength *
        QuarterPeriod.densityKernel det cell.start) * curvature).sum := by
      apply congrArg List.sum
      exact Purelib.Data.List.Map.map_congr_left (fun cell _ => by ring1)
    _ = _ := by
      rw [Purelib.Data.List.Rat.Linear.sum_mul_right, grid.density_eq_tagged]
      exact mul_comm _ _

/-- The finite density gap uses its real determinant secant and the common positive rescaling payment. -/
private theorem density_gap_le (grid : Quadrature) (band : Interval.Bounds)
    (positive : 0 < band.lower) (unit : band.Contains 1) {source target scale : Rational}
    (scaledPositive : 0 < scale) (sourceInside : band.Contains source)
    (targetInside : band.Contains target) (scaledInside : band.Contains (scale ^ 2 * target)) :
    Fraction.abs (grid.density source - scale * grid.density target) ≤
      ((band.lower / 2)⁻¹) ^ 2 * Fraction.abs (source - scale ^ 2 * target) +
        2 * (1 + band.upper) *
          ((1 / 2 : Rational) ^ grid.depth * Quadrature.squareScale band band.lower) := by
  let aligned := scale ^ 2 * target
  rw [show grid.density source - scale * grid.density target =
    (grid.density source - grid.density aligned) +
      (grid.density aligned - scale * grid.density target) by ring1]
  exact (abs_add_le_direct _ _).trans
    (Arithmetic.add_le_add_direct (grid.density_secant positive unit.1 sourceInside.1 scaledInside.1)
      (grid.density_scale_error band positive unit targetInside scaledInside scaledPositive rfl))

/-- The atlas area tag and original implicit tag have an explicit measured discrepancy.

The chosen point is the same local reference used for the actual
original contracted sample. The curvature term reads the original
polynomial normal second form. The two remaining terms pay the measured
metric discrepancy and the finite rescaling of the common period grid.
-/
public theorem areaAt_gap_le (saved : Subtriangle seed anchor depth clockDepth)
    (query : (seed.withWeights (subtriangleWeights anchor depth reference)).CrossingSample queryDepth)
    {derivatives : DerivativeRanges equation (input.partition.leaves.get (divNat seed.cell))}
    (jet : PolynomialJet derivatives)
    (sufficient : (seed.withWeights (subtriangleWeights anchor depth reference)).interiorDepth ≤ queryDepth)
    {partials : Field.Expressions saved.controls.metric}
    {connection : Connection.Expressions saved.controls.metric partials} (curvature : Curvature.Expressions connection)
    (grid : Quadrature) (band : Interval.Bounds) (positive : 0 < band.lower) (unit : band.Contains 1)
    (admitted : saved.controls.metric.Admitted ⟨parameter reference 0, parameter reference 1⟩) :
    let point : Point Rational := ⟨parameter reference 0, parameter reference 1⟩
    let lift := seed.withWeights (subtriangleWeights anchor depth reference)
    let time := query.bracket.interval.lower
    let gradient := PolynomialJet.gradient derivatives 2 query.point
    let det := (Transversal.gram gradient lift.clockDirection
      (lift.chartTangent 0 time) (lift.chartTangent 1 time)).determinant
    let chartDet := (saved.controls.metric.formAt point).determinant
    let width := (1 / 2 : Rational) ^ depth
    let geometric := Implicit.gaussian gradient (jet.hessian 2 query.point)
    let polynomial := (saved.controls.normalSecondForm point).determinant / chartDet ^ 2
    let reciprocal := (band.lower / 2)⁻¹
    band.Contains det → band.Contains chartDet → band.Contains ((width ^ 2) ^ 2 * det) →
    Fraction.abs (-areaAt curvature grid point -
      width ^ 2 * Cell.taggedReading grid.cells (query.preparePeriodDensity jet sufficient).val) ≤
      Fraction.abs (polynomial - geometric) * (band.upper * reciprocal) +
        Fraction.abs geometric * (reciprocal ^ 2 * Fraction.abs (chartDet - (width ^ 2) ^ 2 * det) +
          2 * (1 + band.upper) *
            ((1 / 2 : Rational) ^ grid.depth * Quadrature.squareScale band band.lower)) := by
  dsimp only
  intro originalInside chartInside scaledInside
  rw [saved.controls.areaAt_eq_normalSecondForm curvature grid _ admitted,
    sampleQuarter_eq query jet sufficient grid]
  let point : Point Rational := ⟨parameter reference 0, parameter reference 1⟩
  let lift := seed.withWeights (subtriangleWeights anchor depth reference)
  let time := query.bracket.interval.lower
  let gradient := PolynomialJet.gradient derivatives 2 query.point
  let det := (Transversal.gram gradient lift.clockDirection
    (lift.chartTangent 0 time) (lift.chartTangent 1 time)).determinant
  let chartDet := (saved.controls.metric.formAt point).determinant
  let width := (1 / 2 : Rational) ^ depth
  let geometric := Implicit.gaussian gradient (jet.hessian 2 query.point)
  let polynomial := (saved.controls.normalSecondForm point).determinant / chartDet ^ 2
  have widthPositive : 0 < width := Arithmetic.pow_pos_direct (by decide +kernel) depth
  have density := grid.density_bounds positive unit.1 chartInside.1 chartInside.2
  have gap := density_gap_le grid band positive unit (Arithmetic.pow_pos_direct widthPositive 2)
    chartInside originalInside scaledInside
  change Fraction.abs (-(-polynomial * grid.density chartDet) - width ^ 2 *
    (geometric * grid.density det)) ≤ _
  rw [show -(-polynomial * grid.density chartDet) - width ^ 2 * (geometric * grid.density det) =
    (polynomial - geometric) * grid.density chartDet +
      geometric * (grid.density chartDet - width ^ 2 * grid.density det) by ring1]
  refine (abs_add_le_direct _ _).trans ?_
  rw [abs_mul_direct, abs_mul_direct, abs_of_nonnegative density.1]
  exact Arithmetic.add_le_add_direct
    (Arithmetic.mul_le_mul_of_nonneg_left_direct density.2 (Arithmetic.abs_nonneg_direct _))
    (Arithmetic.mul_le_mul_of_nonneg_left_direct gap (Arithmetic.abs_nonneg_direct _))

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.BernsteinFace.Subtriangle
