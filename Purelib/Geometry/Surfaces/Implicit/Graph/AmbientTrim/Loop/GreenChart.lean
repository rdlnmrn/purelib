module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.Area
public import Purelib.Geometry.Plane.Metric.Curvature.Density.Period.Chart
public import Purelib.Geometry.Plane.Point.RationalMap.Polynomial
import Purelib.Geometry.Plane.Metric.Curvature.Density.Period.Bounds
import Purelib.Geometry.Plane.Metric.Curvature.Values
import Purelib.Geometry.Plane.Point.RationalMap.OneForm.Bounds
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Vector.Basic
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Tactic.Ring

/-! # The signed period Green reading of an original polynomial chart of the graph plane -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_mul_direct abs_of_nonnegative)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.Geometry.Plane.Metric (Curvature)
open Purelib.Geometry.Plane.Metric.Curvature.Expressions.Density (periodConnection periodExteriorDefectScale)
open Purelib.Geometry.Plane.Metric.Curvature.Expressions.Density.Period
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Tagged)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

/-- Reuse the exact original polynomial graph curvature expressions on every admitted chart. -/
@[expose] public def graphCurvature (height : Sparse Rational 2) :=
  Curvature.Expressions.ofConnection (polynomialConnection height)

/-- The original normalized pullback sample has the actual Gaussian source and the actual chart determinant. -/
public theorem graphMappedCurvature_eval (height : Sparse Rational 2) {map : RationalMap}
    (chart : RationalMap.Expressions map) (grid : Quadrature) (tag : Canonical) :
    let native : Point Rational := ⟨tag.re, tag.im⟩
    let physical := map.eval native
    mappedCurvature chart (graphCurvature height) grid tag / grid.fullTurnDenominator =
      graphGaussianPeriodSource height grid ⟨physical.x, physical.y⟩ * chart.determinant.eval native.environment := by
  dsimp only
  rw [graphGaussianPeriodSource_eq height grid _ (graphCurvature height)]
  unfold mappedCurvature
  dsimp only
  let physical := map.eval ⟨tag.re, tag.im⟩
  have determinant : (polynomialMetric height).determinant.eval physical.environment =
      ((polynomialMetric height).formAt physical).determinant := by
    rw [← (polynomialConnection height).determinant_eq]
    exact (polynomialConnection height).determinant_eval physical (polynomialMetric_admitted height physical).1
  rw [determinant]
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- The original area anchor fold with the same graph Gaussian source and native box tags as mapped Green. -/
public def graphMappedArea (sourceBox : Box) (height : Sparse Rational 2) {map : RationalMap}
    (chart : RationalMap.Expressions map) (grid : Quadrature) (depth : Nat) : Rational :=
  (Mesh.uniform sourceBox depth).reading (mappedCurvature chart (graphCurvature height) grid) /
    grid.fullTurnDenominator

/-- A constant rational scalar commutes with all unchanged signed tags of the original mesh. -/
private theorem meshReading_div {box : Box} (mesh : Mesh box) (source : Canonical → Rational) (divisor : Rational) :
    mesh.reading source / divisor = mesh.reading (fun tag => source tag / divisor) := by
  induction mesh with
  | leaf tag =>
    unfold Mesh.reading Tagged.reading
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  | vertical cut inside left right ihLeft ihRight =>
    change (left.reading source + right.reading source) / divisor = _
    rw [show (left.reading source + right.reading source) / divisor =
      left.reading source / divisor + right.reading source / divisor by
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1, ihLeft, ihRight]
    rfl
  | horizontal cut inside lower upper ihLower ihUpper =>
    change (lower.reading source + upper.reading source) / divisor = _
    rw [show (lower.reading source + upper.reading source) / divisor =
      lower.reading source / divisor + upper.reading source / divisor by
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1, ihLower, ihUpper]
    rfl

/-- The mapped area keeps the actual lower-anchor graph Gaussian evaluations and their physical Jacobian. -/
public theorem graphMappedArea_eq (sourceBox : Box) (height : Sparse Rational 2) {map : RationalMap}
    (chart : RationalMap.Expressions map) (grid : Quadrature) (depth : Nat) :
    graphMappedArea sourceBox height chart grid depth = (Mesh.uniform sourceBox depth).reading (fun tag =>
      let native : Point Rational := ⟨tag.re, tag.im⟩
      let image := map.eval native
      graphGaussianPeriodSource height grid ⟨image.x, image.y⟩ * chart.determinant.eval native.environment) := by
  unfold graphMappedArea
  rw [meshReading_div]
  exact (Mesh.uniform sourceBox depth).reading_congr _ _ (fun tag _ => graphMappedCurvature_eval height chart grid tag)

/-- The original normalized directed native boundary of that very same graph chart. -/
@[expose] public def graphMappedBoundary (sourceBox : Box) (height : Sparse Rational 2)
    {map : RationalMap}
    (chart : RationalMap.Expressions map) (grid clock : Quadrature) : Rational :=
  directedPeriod sourceBox chart (graphCurvature height) grid clock.cells / grid.fullTurnDenominator

/-- A unit-denominator chart carries an exact positive squared floor in each original coordinate. -/
private theorem polynomialCoordinateFloors (sourceBox : Box) {map : RationalMap} (unit : map.UnitDenominators) :
    RationalMap.DenominatorFloors sourceBox (vectorOfFn (environment map)) (vectorOfFn fun _ => 1) := by
  intro direction
  rw [vectorOfFn_apply, vectorOfFn_apply]
  refine ⟨by decide +kernel, fun tag _ => ?_⟩
  rw [unit.coordinate_denominator direction, Sparse.eval_constant]
  decide +kernel

/-- The graph metric admits an automatic Green fee for an enclosed polynomial chart.

The source keeps its entire native rectangle, including collapsed boundary
edges. The actual Jacobian magnitude pays the period defect on that same
chart. The spatial fee uses the original pulled coefficient floors.
-/
@[noinline] public def graphMappedGreen (sourceBox : Box) (height : Sparse Rational 2) {map : RationalMap}
    (chart : RationalMap.Expressions map) (unit : map.UnitDenominators) (physical : Box)
    (enclosed : ∀ tag : Canonical, sourceBox.Contains tag →
      physical.Contains ⟨(map.eval ⟨tag.re, tag.im⟩).x, (map.eval ⟨tag.re, tag.im⟩).y⟩)
    (scale : Rational)
    (jacobianBound : ∀ tag : Canonical, sourceBox.Contains tag →
      Fraction.abs (chart.determinant.eval (environment (⟨tag.re, tag.im⟩ : Point Rational))) ≤ scale)
    (grid clock : Quadrature) :
    {fee : Rational // 0 ≤ fee ∧
        Fraction.abs (graphMappedArea sourceBox height chart grid clock.depth +
          graphMappedBoundary sourceBox height chart grid clock) ≤ fee} := by
  let original := graphCurvature height
  let admission := polynomialMetric_admission height (fun point => physical.Contains ⟨point.x, point.y⟩)
  let coefficientFloors := connectionFloors original admission
  have defined (tag : Canonical) (_ : sourceBox.Contains tag) : map.Defined ⟨tag.re, tag.im⟩ :=
    unit.defined _
  have admitted (tag : Canonical) (inside : sourceBox.Contains tag) :=
    admission.admitted (map.eval ⟨tag.re, tag.im⟩) (enclosed tag inside)
  let floors (time : Rational) :
      {lower : VectorData Rational 2 //
        RationalMap.DenominatorFloors sourceBox (pulledForms chart original time) lower} :=
    let originalFloors := vectorOfFn fun direction => (coefficientFloors time direction).val
    RationalMap.pullbackFormFloors sourceBox chart (periodConnection original time) (vectorOfFn fun _ => 1)
      (polynomialCoordinateFloors sourceBox unit) defined originalFloors
      (fun direction => by
        dsimp only [originalFloors]
        rw [vectorOfFn_apply]
        exact (coefficientFloors time direction).property.1)
      (fun tag inside direction => by
        dsimp only [originalFloors]
        rw [vectorOfFn_apply]
        exact (coefficientFloors time direction).property.2 _ (enclosed tag inside))
  let upper := admission.determinantDenominator.magnitudeCeiling physical (fun _ inside => inside)
  let defect := defectCeiling original admission physical (fun _ inside => inside)
  have determinantBounds (tag : Canonical) (inside : sourceBox.Contains tag) :
      let point := map.eval ⟨tag.re, tag.im⟩
      1 ≤ (polynomialConnection height).determinant.eval point.environment ∧
        (polynomialConnection height).determinant.eval point.environment ≤ upper.val := by
    let point := map.eval ⟨tag.re, tag.im⟩
    dsimp only
    constructor
    · rw [(polynomialConnection height).determinant_eval point (admitted tag inside).1, polynomialMetric_formAt]
      exact gram_determinant_floor _
    · rw [(polynomialConnection height).determinant_eq]
      exact (Basic.le_max_left _ _).trans (upper.property.2 point (enclosed tag inside))
  have defectBound (tag : Canonical) (inside : sourceBox.Contains tag) :
      Fraction.abs (periodExteriorDefectScale
          (Curvature.Values.ofExpressions (polynomialConnection height) _ (admitted tag inside)).differential) *
        Fraction.abs (chart.determinant.eval (environment (⟨tag.re, tag.im⟩ : Point Rational))) ≤
          defect.val * scale :=
    Arithmetic.mul_le_mul_direct (defect.property.2 _ (enclosed tag inside)) (jacobianBound tag inside)
      (Arithmetic.abs_nonneg_direct _) defect.property.1
  have estimate := uniform_curvature_add_directed_le sourceBox chart original grid clock defined admitted floors
    (by decide +kernel : (0 : Rational) < 1) le_rfl determinantBounds defectBound
  let area := (Mesh.uniform sourceBox clock.depth).reading (mappedCurvature chart original grid)
  let edge := directedPeriod sourceBox chart original grid clock.cells
  let denominator := grid.fullTurnDenominator
  have positive : 0 < denominator := (by decide +kernel : (0 : Rational) < 4).trans_le grid.four_le_fullTurnDenominator
  have bound := Arithmetic.mul_le_mul_of_nonneg_right_direct estimate (Field.inv_pos_direct positive).le
  rw [← abs_of_nonnegative (Field.inv_pos_direct positive).le, ← abs_mul_direct] at bound
  change Fraction.abs ((area + edge) * denominator⁻¹) ≤ _ at bound
  have same : graphMappedArea sourceBox height chart grid clock.depth +
      graphMappedBoundary sourceBox height chart grid clock = (area + edge) * denominator⁻¹ := by
    unfold graphMappedArea graphMappedBoundary
    change area / denominator + edge / denominator = _
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  rw [← same] at bound
  exact ⟨_, (Arithmetic.abs_nonneg_direct _).trans bound, bound⟩

end Purelib.Geometry.Surfaces.Implicit.Graph
