module

public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar
public import Purelib.Geometry.Plane.Metric.Field.Pullback.Compatibility
public import Purelib.Geometry.Plane.Metric.Field.Admission
import Purelib.Geometry.Plane.Metric.Field
import Purelib.Geometry.Plane.Point.RationalMap

/-! # Metric comparison on the original rational chart overlaps -/

namespace Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Charts

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Metric (Field)
open Purelib.Geometry.Surfaces.Atlas (Transition)

universe u

variable {count : Nat} {Ambient : Type u}

/-- The supplied overlap map reads the original target coordinates on the original source domain. -/
public abbrev Overlap (charts : Charts count Ambient (fun _ => Field)) (first last : Fin count)
    (map : RationalMap) : Prop :=
  Transition (charts.position first) (charts.coordinates last) (charts.triangles first).Contains
    (charts.regions last) map

/-- Check the original coefficient compatibility along a supplied chart overlap map.

The retained map agrees with the actual coordinate transition and the
pullback materializes the three original target coefficient expressions.
The result keeps the corresponding geometric overlap certificate.
-/
public def prepareMetricOverlap (charts : Charts count Ambient (fun _ => Field)) (first last : Fin count)
    {map : RationalMap} (original : charts.Overlap first last map) :
    (pullback : Field.Pullback (charts.observed last) (RationalMap.Expressions.ofMap map)) ×
      {_comparison : Field.CoefficientComparison (charts.observed first) pullback.source //
        charts.Overlap first last map} :=
  let compared := Field.Pullback.prepareCompatibility (charts.observed first) (charts.observed last)
    (RationalMap.Expressions.ofMap map)
  ⟨compared.1, compared.2, original⟩

/-- The bounded chart comparison retains the literal pullback of its original target field. -/
public theorem prepareMetricOverlap_pullback (charts : Charts count Ambient (fun _ => Field))
    (first last : Fin count) {map : RationalMap} (original : charts.Overlap first last map) :
    (charts.prepareMetricOverlap first last original).1 =
      Field.Pullback.ofMap (charts.observed last) (RationalMap.Expressions.ofMap map) :=
  Field.Pullback.prepareCompatibility_pullback _ _ _

/-- Certified identities give actual Gram compatibility at every admitted regular point of that chart overlap.

The original target chart supplies membership of the transition image.
The two metric admissions supply the original scalar domains, and the
pullback uses the same original chart map and its retained Jacobian.
-/
public theorem metricOverlap_form (charts : Charts count Ambient (fun _ => Field)) (first last : Fin count)
    {map : RationalMap} (original : charts.Overlap first last map)
    (pullback : Field.Pullback (charts.observed last) (RationalMap.Expressions.ofMap map))
    (identities : Field.CoefficientIdentities (charts.observed first) pullback.source)
    (firstMetric : (charts.observed first).Admission (charts.triangles first).Contains)
    (lastMetric : (charts.observed last).Admission (charts.triangles last).Contains)
    (point : Point Rational) (inside : (charts.triangles first).Contains point)
    (overlap : charts.regions last (charts.position first point))
    (regular : (RationalMap.Expressions.ofMap map).Admitted point) :
    let mapData := RationalMap.Differential.ofPoint (RationalMap.Expressions.ofMap map) point regular
    (charts.observed first).formAt point =
      ((charts.observed last).formAt mapData.image).pullback mapData.jacobian := by
  let mapData := RationalMap.Differential.ofPoint (RationalMap.Expressions.ofMap map) point regular
  have native := firstMetric.admitted point inside
  have targetMember := original.target_mem (charts.chart last) point inside overlap
  have target := lastMetric.admitted mapData.image (mapData.image_eq.symm ▸ targetMember)
  let firstData := Field.Differential.ofPoint (Field.Expressions.ofMetric (charts.observed first)) point native
  let lastData := Field.Differential.ofPoint (Field.Expressions.ofMetric (charts.observed last)) mapData.image target
  have retained := pullback.source_cache_of_identities mapData lastData firstData identities
  rw [firstData.form_eq, lastData.form_eq] at retained
  exact retained

end Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Charts
