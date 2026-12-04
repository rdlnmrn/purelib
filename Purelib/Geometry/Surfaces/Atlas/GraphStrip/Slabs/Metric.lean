module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Preparation
public import Purelib.Geometry.Plane.Metric.Field.Admission.BoxCheck
import Purelib.Geometry.Plane.Metric.Connection.Expressions
import Purelib.RationalFunctions.Multivariate.Composition
import Purelib.RationalFunctions.Multivariate.Reciprocal.Bounds

/-! # Admission of the original rational metric on a prepared graph strip -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Connection Field)
open Purelib.Geometry.Plane.Metric.Field (Admission)
open Purelib.Geometry.Plane.Point (environment)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

/-- An explicit positive lower bound for a reading on the original strip. -/
public abbrev MetricFloor (strip : GraphStrip) (read : Point Rational → Rational) :=
  Field.FloorOn strip.Contains read

/-- The original selected metric's retained positive margins on the original strip. -/
public abbrev MetricAdmission (strip : GraphStrip) (metric : Field) :=
  Field.Admission metric strip.Contains

/-- Five original scalar readings whose positivity certifies the metric. -/
public abbrev MetricObligation := Admission.Obligation

/-- Pull the original expression back along the graph map, retaining exact coefficient domains. -/
public def MetricObligation.pullback (strip : GraphStrip) (metric : Field)
    (obligation : MetricObligation) : RationalFunction 2 :=
  (obligation.expression metric).compose (environment strip.forward)

/-- The original quotient's actual squared secant budget from its local denominator clearance. -/
public abbrev metricQuotientVariation := Admission.quotientVariation

/-- A leaf's unresolved test retains the original quotient and its actual failed margin. -/
public abbrev MetricMargin := Admission.Margin

/-- A failed check retains its exact parameter box and its original metric expression. -/
public abbrev MetricUnresolved (strip : GraphStrip) (metric : Field) :=
  Admission.Unresolved (MetricObligation.pullback strip metric)

/-- The exact original domain or positivity failure witnessed by a given metric obligation. -/
public abbrev MetricObligation.Failure := Admission.Obligation.Failure

/-- A physical point witnessing failure of metric domain or positive definiteness. -/
public abbrev MetricViolation (strip : GraphStrip) (metric : Field) :=
  Admission.Violation strip.Contains metric

/-- Read the exact ordered unresolved checks of the original metric and permitted mesh. -/
public abbrev MetricUnresolved.scan (strip : GraphStrip) (metric : Field) (mesh : Mesh strip.box) :
    List (MetricUnresolved strip metric) :=
  Admission.Unresolved.scan (MetricObligation.pullback strip metric) mesh

/-- The original bounded metric inspection and all its unresolved leaf obligations. -/
public abbrev MetricAttempt (strip : GraphStrip) (metric : Field) (depth : Nat) :=
  Admission.Attempt strip.box (MetricObligation.pullback strip metric) depth

/-- A bounded metric inspection either certifies all the floors or retains its actual failure. -/
public abbrev MetricCheck (strip : GraphStrip) (metric : Field) (depth : Nat) :=
  Admission.Check strip.Contains strip.box (MetricObligation.pullback strip metric) metric depth

/-- Transport a certified pulled lower bound to the same original physical expression on the strip. -/
private def physicalFloor {strip : GraphStrip} (regular : strip.Regular) (expr : RationalFunction 2)
    (bound : Admission.QuotientFloor (expr.compose (environment strip.forward)) strip.box)
    {read : Point Rational → Rational}
    (defined : ∀ point, strip.Contains point → expr.Defined (environment point))
    (same : ∀ point, strip.Contains point → expr.eval (environment point) = read point) : MetricFloor strip read := by
  refine ⟨bound.val, bound.property.1, ?_⟩
  intro point inside
  let chart := GraphStrip.chart regular
  let parameter := strip.inverse.eval point
  let coordinates := environment strip.forward
  have within := chart.coordinates_mem point inside
  have mapDefined := GraphStrip.forward_defined regular parameter ⟨within.1, within.2.1⟩
  have image := chart.position_coordinates point inside
  have environment_eq (index : Fin 2) : (coordinates index).eval (environment parameter) =
      environment point index :=
    (strip.forward.coordinate_eval parameter index).symm.trans (congrArg (fun image => environment image index) image)
  have original := expr.defined_congr (environment point)
    (fun index => (coordinates index).eval (environment parameter)) (fun index => (environment_eq index).symm)
    (defined point inside)
  have composition := expr.eval_compose coordinates (environment parameter)
    (strip.forward.coordinate_defined parameter mapDefined) original
  exact (bound.property.2 ⟨parameter.x, parameter.y⟩ within).trans_eq
    (composition.trans ((expr.eval_congr _ _ environment_eq).trans (same point inside)))

/-- Adopt the actual three original pulled polynomial floors and the two principal-minor floors. -/
private def admissionOfFloors {strip : GraphStrip} (regular : strip.Regular) (metric : Field)
    (xx : Admission.QuotientFloor (MetricObligation.pullback strip metric .xxDenominator) strip.box)
    (xy : Admission.QuotientFloor (MetricObligation.pullback strip metric .xyDenominator) strip.box)
    (yy : Admission.QuotientFloor (MetricObligation.pullback strip metric .yyDenominator) strip.box)
    (first : Admission.QuotientFloor (MetricObligation.pullback strip metric .first) strip.box)
    (determinant : Admission.QuotientFloor (MetricObligation.pullback strip metric .determinant) strip.box) :
    MetricAdmission strip metric := by
  let denominator (input : RationalFunction 2)
      (floor : Admission.QuotientFloor ((Admission.denominatorSquare input).compose (environment strip.forward))
        strip.box) :
      MetricFloor strip (fun point => input.denominator.eval (environment point) ^ 2) :=
    physicalFloor regular (Admission.denominatorSquare input) floor
      (fun point _ => Admission.denominatorSquare_defined input point)
      (fun point _ => Admission.denominatorSquare_eval input point)
  let xxBound := denominator metric.xx xx
  let xyBound := denominator metric.xy xy
  let yyBound := denominator metric.yy yy
  have domain (point : Point Rational) (inside : strip.Contains point) : metric.Defined point :=
    ⟨metric.xx.defined_of_square_lower _ _ xxBound.property.1 (xxBound.property.2 point inside),
      metric.xy.defined_of_square_lower _ _ xyBound.property.1 (xyBound.property.2 point inside),
      metric.yy.defined_of_square_lower _ _ yyBound.property.1 (yyBound.property.2 point inside)⟩
  let connection := Connection.Expressions.ofPartials (Field.Expressions.ofMetric metric)
  exact ⟨xxBound, xyBound, yyBound,
    physicalFloor regular metric.xx first (fun point inside => (domain point inside).1) (fun _ _ => rfl),
    physicalFloor regular metric.determinant determinant
      (fun point inside => connection.determinant_defined point (domain point inside))
      (fun point inside => connection.determinant_eval point (domain point inside))⟩

/-- Inspect the original selected metric on a regular strip at the proposed finite depth.

The original graph chart restricts all five obligations to the actual strip.
The inspection refines unresolved quotient denominator and signed anchor
margins. A successful inspection carries uniform positive floors. A failed
inspection retains its original physical exclusion or all unresolved cells.
-/
public def prepareMetric {strip : GraphStrip} (regular : strip.Regular)
    (metric : Field) (depth : Nat) : MetricCheck strip metric depth :=
  Admission.prepareOn strip.box (MetricObligation.pullback strip metric) metric depth
    (fun anchor => strip.forward.eval ⟨anchor.re, anchor.im⟩)
    (fun point => by infer_instance)
    (admissionOfFloors regular metric)

namespace Prepared

/-- Run the original metric inspection using the retained strip admission. -/
public def prepareMetric {strip : GraphStrip} {cuts : List Rational} {stripDepth : Nat}
    (prepared : Prepared strip cuts stripDepth) (metric : Field) (depth : Nat) : MetricCheck strip metric depth :=
  Slabs.prepareMetric prepared.regular metric depth

/-- The checked strip and its regular-chart view run the same metric inspection. -/
public theorem prepareMetric_eq {strip : GraphStrip} {cuts : List Rational} {stripDepth : Nat}
    (prepared : Prepared strip cuts stripDepth) (metric : Field) (depth : Nat) :
    prepared.prepareMetric metric depth = Slabs.prepareMetric (strip := strip) prepared.regular metric depth := (rfl)

end Prepared

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs
