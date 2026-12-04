module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Metric
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Edge.Bounds
public import Purelib.Geometry.Plane.Metric.Field.Angular
public import Purelib.Geometry.Plane.Metric.Connection.Geodesic.VariableParameter
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Frame.SideBounds
import Purelib.Data.Gaussian.Basic

/-! # Determinant speed and native angular bounds of an original sewn edge -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.EdgeJet

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (environment)
open Purelib.Geometry.Plane.Metric (Connection Field)
open Purelib.Geometry.Plane.Metric.Connection.Geodesic (weightedAngularCoefficient weightedAngularCoefficient_eq_eta)
open Purelib.Geometry.Rational (Box)
open Purelib.Topology.Surface.Triangulation (Corner)

variable {bankCount vertexCount : Nat}
  {strips : Fin bankCount → GraphStrip} {cuts : Fin bankCount → List Rational}
  {points : Fin vertexCount → Point Rational} {layout : Sewing strips cuts points}
  {corner : Corner layout.triangulation} {metric : Field}

/-- Contract the original determinant derivatives against the actual edge's first quotient jet. -/
@[expose] public def determinantSpeed (jet : EdgeJet layout corner) (metric : Field) (time : Rational) : Rational :=
  let point := (layout.edgeMap corner).eval ⟨time, 0⟩
  let velocity := jet.first.tangent time
  velocity.re * (metric.determinant.derivative 0).eval (environment point) +
    velocity.im * (metric.determinant.derivative 1).eval (environment point)

set_option genInjectivity false in
/-- Bound both actual angular inputs of a directed sewn edge independently of the period quadrature. -/
public structure AngularBounds (jet : EdgeJet layout corner) (metric : Field) where
  /-- The certified magnitude of the actual determinant speed. -/
  speed : Rational
  /-- The certified magnitude of the original unweighted angular coefficient. -/
  angular : Rational
  /-- Both bounds hold at every unit tag with the original metric and tangent admitted. -/
  paid : ∀ {partials : Field.Expressions metric} (connection : Connection.Expressions metric partials)
    time, 0 ≤ time → time ≤ 1 →
    metric.Admitted ((layout.edgeMap corner).eval ⟨time, 0⟩) ∧ jet.first.tangent time ≠ 0 ∧
      Fraction.abs (jet.determinantSpeed metric time) ≤ speed ∧
        Fraction.abs (weightedAngularCoefficient jet.first jet.second connection (fun _ => 1) time) ≤ angular

/-- Compute the exact edge's angular input bounds from its original chart and admitted metric.

The kinetic bounds control the retained quotient derivatives. The metric
admission supplies the same physical domain, positive Gram floors and
literal quotient data at every point of the edge.
-/
@[noinline] public def angularBoundsOfJets (jet : EdgeJet layout corner) (jets : JetBounds jet)
    {admission : MetricAdmission (strips (layout.source corner.face).1) metric}
    (coefficients : admission.AngularCeilings) : AngularBounds jet metric := by
  let magnitude := Boundary.Frame.nativeAngularMagnitude coefficients.row coefficients.derivative
    coefficients.determinantDerivative jets.velocity jets.acceleration jets.floor
    admission.firstLower admission.determinantLower coefficients.trace
  refine ⟨2 * (jets.velocity * coefficients.determinantDerivative), magnitude, ?_⟩
  intro partials connection time lower upper
  let point := (layout.edgeMap corner).eval ⟨time, 0⟩
  have inside : (strips (layout.source corner.face).1).Contains point := by
    unfold point
    rw [layout.edgeMap_eval corner time lower upper]
    exact layout.edgePoint_mem corner time lower upper
  have admitted := admission.admitted point inside
  let data := Field.Differential.ofPoint partials point admitted
  let velocity : Point Rational := ⟨(jet.first.tangent time).re, (jet.first.tangent time).im⟩
  let acceleration : Point Rational := ⟨(jet.second.tangent time).re, (jet.second.tangent time).im⟩
  have metricBounds := coefficients.paid data inside
  have supplied := jets.paid time lower upper
  have actual := Boundary.Frame.nativeAngularMagnitude_le data velocity acceleration coefficients.row
    coefficients.derivative coefficients.determinantDerivative jets.velocity jets.acceleration jets.floor
    admission.firstLower admission.determinantLower coefficients.trace jets.positive
    admission.first.property.1 admission.determinant.property.1 supplied.2.2
    (admission.first.property.2 point inside) (admission.determinant.property.2 point inside)
    metricBounds.2.2.2 metricBounds.1 metricBounds.2.1 metricBounds.2.2.1 supplied.1 supplied.2.1
  have nonzero := jets.tangent_ne_zero time lower upper
  have curvePoint := EdgeJet.point layout corner jet time lower upper
  have original : (⟨(jet.curve.point time).re, (jet.curve.point time).im⟩ : Point Rational) = point :=
    (Point.ext (congrArg Canonical.re curvePoint) (congrArg Canonical.im curvePoint)).trans
      (layout.edgeMap_eval corner time lower upper).symm
  have angular := weightedAngularCoefficient_eq_eta jet.first jet.second connection (fun _ => 1) time
    point original admitted nonzero
  dsimp only at actual angular
  rw [Fraction.Field.one_mul] at angular
  refine ⟨admitted, nonzero, ?_, ?_⟩
  · dsimp only [determinantSpeed]
    rw [data.determinant_derivative 0, data.determinant_derivative 1]
    exact actual.1
  · rw [angular]
    exact actual.2

/-- Derive both original angular bounds from the retained bank admission and edge geometry. -/
public def angularBounds (jet : EdgeJet layout corner) {depth : Nat}
    (checked : Prepared (strips (layout.source corner.face).1) (cuts (layout.source corner.face).1) depth)
    (admission : MetricAdmission (strips (layout.source corner.face).1) metric) (ambient : Box)
    (enclosed : ∀ point, (strips (layout.source corner.face).1).Contains point →
      ambient.Contains ⟨point.x, point.y⟩) : AngularBounds jet metric :=
  jet.angularBoundsOfJets (jet.jetBounds checked) (admission.angularCeilings ambient enclosed)

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.EdgeJet
