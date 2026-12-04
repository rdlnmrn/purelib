module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Period.Winding.Reader
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Period.Winding.Clearance
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Period.Winding.Corner
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Period.Winding.Side
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Euler.Chain.PeriodFrame.Side
import Purelib.Geometry.Plane.Metric.Field.Angular
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Vector.Dependent

/-! # Calibrate the original metric against the retained geometric winding -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing

open Purelib.Data.Fin.Bijection (Component)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (environment)
open Purelib.Geometry.Plane.Metric (Field Connection)
open Purelib.Geometry.Plane.Metric.Connection.Geodesic (calibratedDensity)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {bankCount vertexCount : Nat}
  {strips : Fin bankCount → GraphStrip} {cuts : Fin bankCount → List Rational}
  {points : Fin vertexCount → Point Rational} {layout : Sewing strips cuts points}
  {identifications : layout.Identifications} {prepared : layout.Preparation identifications}
  {inside : Point Rational → Prop} {region : Region prepared inside}
  {metric : Field} {partials : Field.Expressions metric} {sources : PeriodSources layout metric}

namespace BoundaryJets

/-- The signed count of the actual original side and corner scans of one component. -/
@[expose] public def componentCharge {accepted : prepared.Accepted} (jets : BoundaryJets prepared accepted)
    (native : ∀ item, Comparison (jets.nativeSourceEdge item) 1)
    (component : Component jets.boundary.traversal) : Int :=
  ((jets.calibratedComponentWord component).map (fun item => (native item).traversal.crossings)).foldl Int.add 0

end BoundaryJets

/-- Computed metric row magnitude bounds the original mixed coefficient's square. -/
private theorem mixed_sq_bound {strip : GraphStrip} {admission : MetricAdmission strip metric}
    (coefficients : admission.AngularCeilings) (point : Point Rational)
    (inside : strip.Contains point) (admitted : metric.Admitted point) (partials : Field.Expressions metric) :
    (metric.formAt point).matrix.b ^ 2 ≤ coefficients.row ^ 2 := by
  let data := Field.Differential.ofPoint partials point admitted
  have magnitude := (coefficients.paid data inside).1.2
  rw [data.form_eq] at magnitude
  exact (Bounds.Abs.abs_sq_direct _).symm.trans_le
    (Arithmetic.pow_le_pow_direct (Arithmetic.abs_nonneg_direct _) magnitude 2)

/-- Prepare the actual framed exterior using the checked geometry's original metric-free winding.

The native scans certify each component against the physical geometry.
The original jet and metric bounds supply every framed denominator and
direction floor, and the same original fields pay the angular samples.
-/
@[noinline] public def PeriodSources.ExteriorWinding.ofNative (sources : PeriodSources layout metric)
    (region : Region prepared inside)
    (banks : (bank : Fin bankCount) → (depth : Nat) × Prepared (strips bank) (cuts bank) depth)
    (ambient : Box)
    (enclosed : ∀ bank point, (strips bank).Contains point → ambient.Contains ⟨point.x, point.y⟩)
    (native : ∀ item, Comparison ((sources.exteriorJets region).nativeSourceEdge item) 1)
    (euler : ((((sources.exteriorJets region).boundary.decomposition.components.map
      ((sources.exteriorJets region).componentCharge native)).foldl Int.add 0)) =
      layout.triangulation.eulerCharacteristic) : PeriodSources.ExteriorWinding sources region := by
  let jets := sources.exteriorJets region
  let corner (index : Fin layout.triangulation.boundary.length) := layout.incidence.property.boundaryCorner index
  let bank (index : Fin layout.triangulation.boundary.length) := (layout.source (corner index).face).1
  let coefficients := DependentVector.ofFn (fun index : Fin bankCount =>
    (sources.admission index).angularCeilings ambient (enclosed index))
  let domains := DependentVector.ofFn (fun index : Fin bankCount =>
    (sources.admission index).determinantDomain sources.connection ambient (enclosed index))
  let domain (index : Fin layout.triangulation.boundary.length) := domains.get (bank index)
  let velocities := DependentVector.ofFn (fun index : Fin layout.triangulation.boundary.length =>
    (jets.edges.get index).jetBounds (banks (bank index)).2)
  let angular := DependentVector.ofFn (fun index : Fin layout.triangulation.boundary.length =>
    (jets.edges.get index).angularBoundsOfJets (velocities.get index) (coefficients.get (bank index)))
  have pointInside (index : Fin layout.triangulation.boundary.length)
      (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      (strips (bank index)).Contains ((layout.edgeMap (corner index)).eval ⟨time, 0⟩) := by
    rw [layout.edgeMap_eval (corner index) time lower upper]
    exact layout.edgePoint_mem (corner index) time lower upper
  have cornerPoint (index : Fin layout.triangulation.boundary.length) :
      jets.cornerPoint index = (layout.edgeMap (corner index)).eval ⟨1, 0⟩ := by
    exact (jets.edges.get index).point_eq_map 1 (by decide +kernel) (by decide +kernel)
  have cornerAdmitted (index : Fin layout.triangulation.boundary.length) :
      metric.Admitted (jets.cornerPoint index) :=
    (cornerPoint index).symm ▸ sources.edgeAdmitted index 1 (by decide +kernel) (by decide +kernel)
  let scans (grid : Quadrature) (item) : Comparison (jets.calibratedSource metric grid item).2.edge 1 :=
    match item with
    | .inl index =>
      let jet := jets.edges.get index
      let image := jet.frame metric (calibratedDensity metric grid (grid.read 1))
      let saved := domain index
      jet.calibratedScan (velocities.get index) (banks (bank index)).2 (coefficients.get (bank index))
        grid image saved.val saved.property.1 saved.property.2.1 saved.property.2.2
    | .inr index => jets.calibratedCornerScan metric grid index (cornerAdmitted index) (native (.inr index))
  let rate (item : Sum (Fin layout.triangulation.boundary.length) (Fin layout.triangulation.boundary.length)) :=
    match item with
    | .inl index => PeriodFrame.sideComparisonBudget (domain index).val
        (angular.get index).speed (angular.get index).angular
    | .inr index => jets.cornerAngularBudget metric (domain index).val index (native (.inr index))
  refine ⟨jets.componentCharge native, euler, scans, ?_, rate, ?_⟩
  · intro grid component
    apply jets.calibratedComponent_crossings_eq metric grid native (scans grid) component
    intro item _
    cases item with
    | inr index =>
      exact jets.calibratedCorner_crossings_eq metric grid index (cornerAdmitted index)
        (native (.inr index)) (scans grid (.inr index))
    | inl index =>
      let saved := domain index
      let coefficient := coefficients.get (bank index)
      let admission := sources.admission (bank index)
      have scalePositive := (PeriodFrame.calibratedScale_bounds grid saved.val saved.property.1
        saved.property.2.1 saved.property.2.1).1
      apply jets.calibratedSide_crossings_eq sources.connection grid index (native (.inl index))
        (scans grid (.inl index)) admission.firstLower (PeriodFrame.calibratedScaleFloor saved.val)
        (coefficient.row ^ 2) admission.first.property.1 scalePositive (Arithmetic.sq_nonneg_direct _)
        (sources.edgeAdmitted index)
      intro time lower upper
      let point := (layout.edgeMap (corner index)).eval ⟨time, 0⟩
      have isInside := pointInside index time lower upper
      have admitted := sources.edgeAdmitted index time lower upper
      have covered := saved.property.2.2 point isInside
      exact ⟨admission.first.property.2 point isInside,
        (PeriodFrame.calibratedScale_bounds grid saved.val saved.property.1 saved.property.2.1 covered).2.1,
        mixed_sq_bound coefficient point isInside admitted sources.partials⟩
  · intro grid item time lower upper
    cases item with
    | inr index =>
      let saved := domain index
      have inside := pointInside index 1 (by decide +kernel) (by decide +kernel)
      rw [← cornerPoint index] at inside
      exact jets.calibratedCornerSource_uniform_error_le metric grid index saved.val saved.property.1
        saved.property.2.1 (cornerAdmitted index) (saved.property.2.2 _ inside)
        (native (.inr index)) time lower upper
    | inl index =>
      let jet := jets.edges.get index
      let saved := domain index
      let bounds := angular.get index
      have paid := bounds.paid sources.connection time lower upper
      exact jet.calibratedFrame_error_le sources.connection grid saved.val saved.property.1 saved.property.2.1
        time lower upper paid.1 paid.2.1 bounds.speed bounds.angular
        (saved.property.2.2 _ (pointInside index time lower upper)) paid.2.2.1 paid.2.2.2

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing
