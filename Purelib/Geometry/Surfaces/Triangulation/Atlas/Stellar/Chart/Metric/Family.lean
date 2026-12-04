module

public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Chart.Metric.Radial
public import Purelib.Geometry.Plane.Metric.Field.Admission.Inventory
import Purelib.Geometry.Plane.Metric.Field.Admission

/-! # Exact bounded metric inspection for the original chart family -/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Charts

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Field)
open Purelib.Geometry.Plane.Metric.Field (Admission)
open Purelib.Geometry.Rational (Box)

variable {faces : Nat} {Ambient : Type u}

/-- The exact bounded metric checks on the original triangular chart family.

Each cached row uses the chart's recorded field and positive parameter
triangle. The radial square covers that exact triangle.
-/
abbrev MetricInspection (charts : Charts faces Ambient (fun _ => Field)) (depth : Nat) :=
  Admission.BoxInventory (fun _ => Box.unit)
    (fun face => (charts.observed face).compose (charts.triangles face).radialMap) depth
    (fun face => (charts.triangles face).checkRadialMetric (charts.observed face) depth)

/-- Inspect every original metric at the supplied depth and classify the saved results.

The outcome gives floors on the whole family, an actual failed original
chart point, or the complete ordered list of unresolved inspections. The
original chart, observed field, and attempted depth remain accessible.
-/
def prepareMetric (charts : Charts faces Ambient (fun _ => Field)) (depth : Nat) :
    (saved : charts.MetricInspection depth) × saved.Outcome :=
  let saved : charts.MetricInspection depth := Admission.CheckInventory.ofChecks
    (fun face => (charts.triangles face).checkRadialMetric (charts.observed face) depth)
  ⟨saved, saved.outcome⟩

namespace MetricInspection

variable {depth : Nat}

/-- Transport the saved face floors to the actual original field on its closed parameter triangle. -/
def chartAdmission (charts : Charts faces Ambient (fun _ => Field)) (saved : charts.MetricInspection depth)
    (paid : saved.Certified) (face : Fin faces) :
    (charts.observed face).Admission (charts.triangles face).Contains :=
  (charts.triangles face).radialMetricAdmission (saved.admission paid face)

/-- Locate the excluded original parameter point of a checked failed chart metric.

The witness and its radial coordinates are the same ones kept by the family
outcome. Its image lies inside the original chart triangle and excludes the
original chart field there.
-/
def invalidPoint (charts : Charts faces Ambient (fun _ => Field)) (saved : charts.MetricInspection depth)
    (face : Fin faces)
    (witness : Admission.BoxViolation Box.unit
      ((charts.observed face).compose (charts.triangles face).radialMap))
    (_original : saved.entries.get face = .invalid witness) :
    {point : Point Rational // (charts.triangles face).Contains point ∧ ¬ (charts.observed face).Admitted point} :=
  ⟨(charts.triangles face).radialMap.eval witness.point,
    (charts.triangles face).radialMetricViolation (charts.observed face) witness⟩

end MetricInspection

end Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Charts

end
