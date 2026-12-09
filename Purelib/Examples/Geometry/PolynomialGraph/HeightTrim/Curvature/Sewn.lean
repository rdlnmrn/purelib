module

public import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Topology.Sewing
public import Purelib.Geometry.Plane.Metric.Turning.Period.Budget
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Preparation
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Metric
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Period.Winding.Calibration
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Winding.Preparation
public import Purelib.Geometry.Surfaces.Implicit.Graph.Polynomial
public import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Curvature
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Period
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Tagged.Period
import Purelib.Data.Rat.Fraction.Field
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Mask
import Purelib.Tactic.Ring

/-! # Read the original implicit curvature on the actual sewn chart tags -/

namespace Purelib.Examples.Geometry.PolynomialGraph.HeightTrim

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Connection Curvature Field)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Tagged)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Geometry.Surfaces.Atlas (GraphStrip)
open Purelib.Geometry.Surfaces.Atlas.GraphStrip
open Slabs (Sewing)
open Purelib.Geometry.Surfaces.Implicit.Graph (polynomialMetric polynomialMetric_defined)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

/-- The actual native tag reads the same ambient curvature divided into the same full-turn units. -/
public theorem chartPeriodCurvature_eq (grid : Quadrature) (strip : GraphStrip)
    (chart : RationalMap.Expressions strip.forward) (tag : Canonical)
    {partials : Field.Expressions (polynomialMetric height)}
    {connection : Connection.Expressions (polynomialMetric height) partials}
    (expression : Curvature.Expressions connection) :
    Sewing.chartPeriodCurvature expression grid strip chart tag / grid.fullTurnDenominator =
      densityPullback strip chart (curvatureSource grid) tag := by
  let metric := polynomialMetric height
  let determinant (tag : Canonical) := metric.determinant.eval (⟨tag.re, tag.im⟩ : Point Rational).environment
  let gaussian (tag : Canonical) := expression.gaussian.eval (⟨tag.re, tag.im⟩ : Point Rational).environment
  let image := strip.forward.eval (⟨tag.re, tag.im⟩ : Point Rational)
  have admitted := polynomialMetric_defined height image
  have det := connection.determinant_eval image admitted
  rw [connection.determinant_eq] at det
  change periodDensity grid (periodParameterPullback strip determinant) (densityPullback strip chart gaussian) tag /
    grid.fullTurnDenominator = _
  rw [← densityPullback_periodDensity]
  unfold densityPullback periodDensity
  change (gaussian ⟨image.x, image.y⟩ * grid.density (determinant ⟨image.x, image.y⟩)) *
      chart.determinant.eval (⟨tag.re, tag.im⟩ : Point Rational).environment / grid.fullTurnDenominator =
    curvatureSource grid ⟨image.x, image.y⟩ * chart.determinant.eval (⟨tag.re, tag.im⟩ : Point Rational).environment
  rw [curvatureSource_intrinsic expression grid]
  unfold determinant gaussian
  change (_ * grid.density (metric.determinant.eval image.environment)) * _ / _ =
    (_ * grid.density (metric.formAt image).determinant / _) * _
  rw [det]
  simp only [-eq_self, -iff_self, Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- Dividing a finite reading by a common normalization divides every retained tag value. -/
private theorem meshReading_div {box : Box} (mesh : Mesh box) (source : Canonical → Rational) (scale : Rational) :
    mesh.reading source / scale = mesh.reading (fun tag => source tag / scale) := by
  induction mesh with
  | leaf tag =>
    dsimp only [Mesh.reading, Tagged.reading]
    simp only [-eq_self, -iff_self, Fraction.Field.div_eq_mul_inv_direct]
    ring1
  | vertical cut inside left right leftIH rightIH =>
    change (left.reading source + right.reading source) / scale =
      left.reading (fun tag => source tag / scale) + right.reading (fun tag => source tag / scale)
    rw [← leftIH, ← rightIH]
    simp only [-eq_self, -iff_self, Fraction.Field.div_eq_mul_inv_direct]
    ring1
  | horizontal cut inside lower upper lowerIH upperIH =>
    change (lower.reading source + upper.reading source) / scale =
      lower.reading (fun tag => source tag / scale) + upper.reading (fun tag => source tag / scale)
    rw [← lowerIH, ← upperIH]
    simp only [-eq_self, -iff_self, Fraction.Field.div_eq_mul_inv_direct]
    ring1

namespace Slab

variable {depth : Nat} {saved : Slab unit depth}
variable {proper : (1 / 2 : Rational) < saved.lower.interval.lower}
variable {grid clock : Quadrature} {spatial : Nat}

/-- Read an actual sewn cell area using the original implicit curvature on the same tags. -/
public theorem periodCurvature_cell_original
    (samples : Sewing.PeriodSamples (saved.sewnDiskRegion proper) (polynomialMetric height) grid clock spatial)
    (bank : Fin 2) (cell : ((saved.sewnDiskLayout proper).banks bank).Cell) :
    let strip := ((saved.sewnDiskLayout proper).banks bank).stripAt cell
    ((samples.areas.get bank).get cell).total / samples.divisorCache.value =
      (Mesh.uniform strip.box spatial).reading (densityPullback strip
        (samples.toPeriodSources.cellChart bank cell) (curvatureSource grid)) := by
  let strip := ((saved.sewnDiskLayout proper).banks bank).stripAt cell
  let chart := samples.toPeriodSources.cellChart bank cell
  let mesh := Mesh.uniform strip.box spatial
  let actual := (samples.areas.get bank).get cell
  change actual.total / samples.divisorCache.value = mesh.reading _
  rw [actual.total_reading, samples.divisorCache.eq, meshReading_div]
  exact mesh.reading_congr _ _ (fun tag _ => chartPeriodCurvature_eq grid strip chart tag samples.curvatureExpressions)

/-- Compare the actual normalized sewn cell and a Cartesian mask of the same original physical cell.

The original cell fixes both horizontal clocks and the actual ordinate
fiber. The physical reading keeps its own genuine lower tags. The
existing affine-fiber comparison pays their difference by the retained
height-curvature bounds on the unit square.
-/
public theorem periodCurvature_cell_mask
    (samples : Sewing.PeriodSamples (saved.sewnDiskRegion proper) (polynomialMetric height) grid clock spatial)
    (bank : Fin 2) (cell : ((saved.sewnDiskLayout proper).banks bank).Cell) :
    let strip := ((saved.sewnDiskLayout proper).banks bank).stripAt cell
    let source := curvatureSource grid
    let physical := (Mesh.uniform strip.box spatial).observe source
    let bounds := curvatureSpatialBounds grid
    Fraction.abs (((samples.areas.get bank).get cell).total / samples.divisorCache.value -
      (physical.mask fun tag => strip.Contains ⟨tag.re, tag.im⟩).total) ≤
      strip.horizontal.width * fibreError strip.box bounds.val.slope bounds.val.value spatial := by
  let layout := saved.sewnDiskLayout proper
  let bankSlabs := layout.banks bank
  let strip := bankSlabs.stripAt cell
  let regular := bankSlabs.regularAt (layout.regular bank) cell
  have original (tag : Canonical) (inside : strip.Contains ⟨tag.re, tag.im⟩) : Box.unit.Contains tag := by
    have member := bankSlabs.contains_parent cell inside
    have capped := (saved.diskStrip_covers ⟨tag.re, tag.im⟩).mpr ⟨bank, member⟩
    exact ((trimmed_position _).mp capped.1).1
  have enclosed (x : Rational) (inside : strip.horizontal.Contains x) :
      strip.box.yLower ≤ strip.lowerAt x ∧ strip.upperAt x ≤ strip.box.yUpper := by
    have ordered := regular.ordered x inside
    have atBottom := original ⟨x, strip.lowerAt x⟩ ⟨inside, le_rfl, ordered.le⟩
    have atTop := original ⟨x, strip.upperAt x⟩ ⟨inside, ordered.le, le_rfl⟩
    exact ⟨atBottom.2.2.1, atTop.2.2.2⟩
  let source := curvatureSource grid
  let physical := (Mesh.uniform strip.box spatial).observe source
  let bounds := curvatureSpatialBounds grid
  have compared := uniform_pullback_mask_le_onStrip regular (samples.toPeriodSources.cellChart bank cell) strip.box
    ⟨rfl, rfl⟩ enclosed spatial physical bounds.val.slope bounds.val.value bounds.property.2.1 bounds.property.1
      (fun tag inside => bounds.magnitude tag (original tag inside))
      (fun x y z first last => bounds.vertical x y z (original _ first) (original _ last))
  dsimp only
  rw [periodCurvature_cell_original samples bank cell]
  exact compared

end Slab

end Purelib.Examples.Geometry.PolynomialGraph.HeightTrim
