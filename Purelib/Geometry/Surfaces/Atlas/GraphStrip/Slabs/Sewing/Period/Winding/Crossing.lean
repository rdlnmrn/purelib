module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Period.Winding.Boundary
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Segment.Directions
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Frame
import Purelib.Polynomial.Dense.Gaussian.Path.Segment.Coordinate
import Purelib.Algebra.Quadratic.Pair.Scale
import Purelib.Data.List.Map
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Crossing counts of the original and calibrated exterior directions -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.BoundaryJets

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.List
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Fin.Bijection (Component)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (environment)
open Purelib.Geometry.Plane.Metric (Connection Field Gram)
open Purelib.Geometry.Plane.Metric.Connection.Geodesic (calibratedDensity calibratedDensity_readings)
open Purelib.Geometry.Rational.Plane.Turn
open Path.Winding (Comparison)
open Purelib.Polynomial.Dense.Gaussian.Path.Segment (coordinate_parameters coordinate_real coordinate_imaginary)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {bankCount vertexCount : Nat}
  {strips : Fin bankCount → GraphStrip} {cuts : Fin bankCount → List Rational}
  {points : Fin vertexCount → Point Rational} {layout : Sewing strips cuts points}
  {identifications : layout.Identifications} {prepared : layout.Preparation identifications}
  {accepted : prepared.Accepted}

/-- The original affine corner joins the actual incoming and outgoing boundary tangents. -/
@[expose] public def nativeCornerEdge (saved : BoundaryJets prepared accepted)
    (index : Fin layout.triangulation.boundary.length) : PolynomialEdge :=
  Comparison.raySegment (parameter := 1)
    ⟨(saved.incomingRay index).x, (saved.incomingRay index).y⟩
    ⟨(saved.outgoingRay index).x, (saved.outgoingRay index).y⟩

/-- An original ray segment reads both endpoint coordinates with its affine weights. -/
private theorem raySegmentValue (first last : Point Rational) (time : Rational) :
    let point := Point.Affine.affineCombination (1 - time) first time last
    Path.value (Comparison.raySegment (parameter := 1) ⟨first.x, first.y⟩ ⟨last.x, last.y⟩) 1 time =
      ⟨point.x, point.y⟩ := by
  have horizontal : first.x + time * (last.x - first.x) =
      (Point.Affine.affineCombination (1 - time) first time last).x := by
    rw [Point.Affine.affineCombination_x]
    ring1
  have vertical : first.y + time * (last.y - first.y) =
      (Point.Affine.affineCombination (1 - time) first time last).y := by
    rw [Point.Affine.affineCombination_y]
    ring1
  dsimp only
  rw [Path.value, Comparison.raySegment, coordinate_real, coordinate_imaginary, horizontal, vertical]

/-- The first-coordinate base writes the calibrated Gram action as a positive triangular matrix. -/
private theorem calibratedDirection_first (form : Gram Rational) (grid : Quadrature) (point : Point Rational) :
    form.calibratedDirection grid ⟨1, 0⟩ point =
      ⟨form.matrix.a * point.x + form.matrix.b * point.y, (grid.density form.determinant / grid.read 1) * point.y⟩ := by
  apply Pair.ext <;>
    dsimp only [Gram.calibratedDirection, Gram.turn, Gram.pairing, Point.Determinant.positionDeterminant] <;>
    ring1

/-- The original corner polynomial reads the affine combination of the same two boundary tangents. -/
public theorem nativeCorner_value (saved : BoundaryJets prepared accepted)
    (index : Fin layout.triangulation.boundary.length) (time : Rational) :
    let point := Point.Affine.affineCombination (1 - time) (saved.incomingRay index) time (saved.outgoingRay index)
    Path.value (saved.nativeCornerEdge index) 1 time = ⟨point.x, point.y⟩ :=
  raySegmentValue (saved.incomingRay index) (saved.outgoingRay index) time

/-- The native corner comparison retains the actual parameters zero and one. -/
public theorem nativeCorner_unit (saved : BoundaryJets prepared accepted)
    (index : Fin layout.triangulation.boundary.length) (native : Comparison (saved.nativeCornerEdge index) 1) :
    native.interval.lower = 0 ∧ native.interval.upper = 1 :=
  let first := saved.incomingRay index
  let last := saved.outgoingRay index
  let endpoints := coordinate_parameters (⟨first.x, first.y⟩ : Canonical) ⟨last.x, last.y⟩
  ⟨native.start_eq.trans endpoints.1, native.stop_eq.trans endpoints.2⟩

/-- Unit denominator clearing leaves the original calibrated corner position unchanged. -/
public theorem calibratedCorner_position_value (saved : BoundaryJets prepared accepted)
    (metric : Field) (grid : Quadrature) (index : Fin layout.triangulation.boundary.length) (time : Rational) :
    let source := saved.calibratedCornerSource metric grid index
    Path.value source.edge 1 time = source.position 1 time := by
  let source := saved.calibratedCornerSource metric grid index
  have defined : (saved.calibratedCorner metric grid index).denominatorAt time ≠ 0 :=
    Line.segment_defined _ _ _
  have unit : ((saved.calibratedCorner metric grid index).denominatorAt time).normSq = 1 := by
    change ((Line.segment _ _).denominatorAt time).normSq = 1
    rw [Line.segment_denominator]
    decide +kernel
  dsimp only
  rw [source.value_eq 1 time defined, unit, Pair.scale_one]

/-- The exact polynomial of the calibrated corner applies the fixed triangular action to its native polynomial.

The original framed affine segment has unit denominator. Its cleared
polynomial therefore reads the same point with no time-dependent rescaling.
-/
public theorem calibratedCorner_value (saved : BoundaryJets prepared accepted)
    (metric : Field) (grid : Quadrature) (index : Fin layout.triangulation.boundary.length) (time : Rational) :
    let form := metric.formAt (saved.cornerPoint index)
    let raw := Path.value (saved.nativeCornerEdge index) 1 time
    Path.value (saved.calibratedCornerSource metric grid index).edge 1 time =
      ⟨form.matrix.a * raw.re + form.matrix.b * raw.im,
        (grid.density form.determinant / grid.read 1) * raw.im⟩ := by
  dsimp only
  rw [saved.calibratedCorner_position_value metric grid index time,
    (saved.calibratedCornerSource_jet metric grid index time).1, saved.nativeCorner_value index time,
    calibratedDirection_first]

/-- The sampled fixed coframe preserves the crossing count of the actual affine corner.

Both supplied scans use the original rays at the shared physical vertex. The
original scan uses the original coordinate segment and the calibrated scan
uses the exact image segment with positive denominator clearing.
-/
public theorem calibratedCorner_crossings_eq (saved : BoundaryJets prepared accepted)
    (metric : Field) (grid : Quadrature) (index : Fin layout.triangulation.boundary.length)
    (admitted : metric.Admitted (saved.cornerPoint index))
    (native : Comparison (saved.nativeCornerEdge index) 1)
    (framed : Comparison (saved.calibratedCornerSource metric grid index).edge 1) :
    framed.traversal.crossings = native.traversal.crossings := by
  let form := metric.formAt (saved.cornerPoint index)
  let source := saved.calibratedCornerSource metric grid index
  let scale := grid.density form.determinant / grid.read 1
  have nativeUnit := saved.nativeCorner_unit index native
  have framedUnit := Boundary.comparison_unit source framed
  have same : framed.interval = native.interval :=
    (Interval.Bounds.mk.injEq _ _ _ _ _ _).mpr
      ⟨framedUnit.1.trans nativeUnit.1.symm, framedUnit.2.trans nativeUnit.2.symm⟩
  have proper : native.interval.lower < native.interval.upper := by
    rw [nativeUnit.1, nativeUnit.2]
    decide +kernel
  refine (native.positive_triangular_readings framed same proper (fun _ => form.matrix.a) (fun _ => form.matrix.b)
    (fun _ => scale) (fun _ => 1) form.matrix.a scale (form.matrix.b ^ 2) admitted.2.1
    (Gram.calibratedScale_positive grid admitted.2.2) (Arithmetic.sq_nonneg_direct _)
    (fun _ _ => ⟨Basic.le_refl _, Basic.le_refl _, Basic.le_refl _⟩) (fun _ _ => by decide +kernel) ?_).1
  intro time _
  rw [Pair.scale_one]
  exact saved.calibratedCorner_value metric grid index time

/-- The original side and its varying sampled frame have the same signed crossing count.

The supplied metric and scale floors apply on the actual original position
map. Both scans retain their own denominator clearings on the unit clock.
-/
public theorem calibratedSide_crossings_eq (saved : BoundaryJets prepared accepted)
    {metric : Field} {partials : Field.Expressions metric} (connection : Connection.Expressions metric partials)
    (grid : Quadrature) (index : Fin layout.triangulation.boundary.length)
    (native : Comparison (saved.edges.get index).tangentSource.edge 1)
    (framed : Comparison (saved.calibratedSource metric grid (.inl index)).2.edge 1)
    (lowerA lowerD mixedSquared : Rational) (positiveA : 0 < lowerA) (positiveD : 0 < lowerD)
    (mixedNonnegative : 0 ≤ mixedSquared)
    (admitted : ∀ time, 0 ≤ time → time ≤ 1 →
      metric.Admitted ((layout.edgeMap (layout.incidence.property.boundaryCorner index)).eval ⟨time, 0⟩))
    (bounds : ∀ time, 0 ≤ time → time ≤ 1 →
      let point := (layout.edgeMap (layout.incidence.property.boundaryCorner index)).eval ⟨time, 0⟩
      lowerA ≤ (metric.formAt point).matrix.a ∧
        lowerD ≤ grid.density (metric.formAt point).determinant / grid.read 1 ∧
        (metric.formAt point).matrix.b ^ 2 ≤ mixedSquared) :
    framed.traversal.crossings = native.traversal.crossings := by
  let corner := layout.incidence.property.boundaryCorner index
  let jet := saved.edges.get index
  let density := calibratedDensity metric grid (grid.read 1)
  let image := jet.frame metric density
  exact image.crossings_eq_of_domains native framed
    (fun time lower upper => jet.first.tangentCurve_defined time (jet.defined time lower upper))
    (fun time lower upper => layout.edgeMap_defined corner time lower upper)
    admitted
    (fun time lower upper =>
      (calibratedDensity_readings connection grid (grid.read 1) ((layout.edgeMap corner).eval ⟨time, 0⟩)
        (admitted time lower upper) 0).1)
    lowerA lowerD mixedSquared positiveA positiveD mixedNonnegative
    (fun time lower upper => by
      let point := (layout.edgeMap corner).eval ⟨time, 0⟩
      have measured := bounds time lower upper
      have reading := calibratedDensity_readings connection grid (grid.read 1) point (admitted time lower upper) 0
      refine ⟨measured.1, ?_, measured.2.2⟩
      have value : density.eval (environment point) = grid.density (metric.formAt point).determinant / grid.read 1 := by
        change (calibratedDensity metric grid (grid.read 1)).eval (environment point) = _
        rw [reading.2.1, Fraction.Field.div_eq_mul_inv_direct]
        ring1
      exact measured.2.1.trans_eq value.symm)

/-- The native edge of each original side or following corner in the exterior component word. -/
@[expose] public def nativeSourceEdge (saved : BoundaryJets prepared accepted) :
    Sum (Fin layout.triangulation.boundary.length) (Fin layout.triangulation.boundary.length) → PolynomialEdge
  | .inl index => (saved.edges.get index).tangentSource.edge
  | .inr index => saved.nativeCornerEdge index

/-- Each original exterior observation has the same exact crossing count in the sampled coframe.

The side uses the variable coframe evaluated along its own position map.
The following affine corner uses that coframe at the common physical vertex.
-/
public theorem calibratedSource_crossings_eq (saved : BoundaryJets prepared accepted)
    {metric : Field} {partials : Field.Expressions metric} (connection : Connection.Expressions metric partials)
    (grid : Quadrature)
    (native : ∀ item, Comparison (saved.nativeSourceEdge item) 1)
    (framed : ∀ item, Comparison (saved.calibratedSource metric grid item).2.edge 1)
    (lowerA lowerD mixedSquared : Rational) (positiveA : 0 < lowerA) (positiveD : 0 < lowerD)
    (mixedNonnegative : 0 ≤ mixedSquared)
    (admitted : ∀ index : Fin layout.triangulation.boundary.length, ∀ time, 0 ≤ time → time ≤ 1 →
      metric.Admitted ((layout.edgeMap (layout.incidence.property.boundaryCorner index)).eval ⟨time, 0⟩))
    (bounds : ∀ index : Fin layout.triangulation.boundary.length, ∀ time, 0 ≤ time → time ≤ 1 →
      let point := (layout.edgeMap (layout.incidence.property.boundaryCorner index)).eval ⟨time, 0⟩
      lowerA ≤ (metric.formAt point).matrix.a ∧
        lowerD ≤ grid.density (metric.formAt point).determinant / grid.read 1 ∧
        (metric.formAt point).matrix.b ^ 2 ≤ mixedSquared)
    (item : Sum (Fin layout.triangulation.boundary.length) (Fin layout.triangulation.boundary.length)) :
    (framed item).traversal.crossings = (native item).traversal.crossings := by
  cases item with
  | inl index =>
    exact saved.calibratedSide_crossings_eq connection grid index (native (.inl index)) (framed (.inl index))
      lowerA lowerD mixedSquared positiveA positiveD mixedNonnegative (admitted index) (bounds index)
  | inr index =>
    have physical := (saved.edges.get index).point_eq_map 1 (by decide +kernel) (by decide +kernel)
    change saved.cornerPoint index = _ at physical
    have atCorner : metric.Admitted (saved.cornerPoint index) :=
      physical.symm ▸ admitted index 1 (by decide +kernel) (by decide +kernel)
    exact saved.calibratedCorner_crossings_eq metric grid index atCorner (native (.inr index)) (framed (.inr index))

/-- Pointwise crossing agreement transports the signed fold on the original component word.

Both folds read the same chronological occurrences with their input scans.
The component inventory and its order stay fixed.
-/
public theorem calibratedComponent_crossings_eq (saved : BoundaryJets prepared accepted)
    (metric : Field) (grid : Quadrature)
    (native : ∀ item, Comparison (saved.nativeSourceEdge item) 1)
    (framed : ∀ item, Comparison (saved.calibratedSource metric grid item).2.edge 1)
    (component : Component saved.boundary.traversal)
    (crossings : ∀ item ∈ saved.calibratedComponentWord component,
      (framed item).traversal.crossings = (native item).traversal.crossings) :
    let items := saved.calibratedComponentWord component
    (items.map fun item => (framed item).traversal.crossings).foldl Int.add 0 =
      (items.map fun item => (native item).traversal.crossings).foldl Int.add 0 :=
  congrArg (fun counts : List Int => counts.foldl Int.add 0) (Map.map_congr_left crossings)

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.BoundaryJets
