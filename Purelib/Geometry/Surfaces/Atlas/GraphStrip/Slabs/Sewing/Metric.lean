module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Metric.Inventory
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Region

/-!
# Bounded metric inspection of a sewn graph-strip region

Every original bank runs the strip metric test once at the requested depth.
The outcome reads that stored bank of tests, retaining a genuine exclusion,
an ordered list of all unresolved strip reports, or the positive floors of
the same original tests.
-/

public section

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Field)

variable {bankCount vertexCount : Nat}
  {strips : Fin bankCount → GraphStrip} {cuts : Fin bankCount → List Rational}
  {points : Fin vertexCount → Point Rational} {layout : Sewing strips cuts points}
  {identifications : layout.Identifications} {prepared : layout.Preparation identifications}
  {inside : Point Rational → Prop} {region : Region prepared inside}
  {metric : Field} {depth : Nat}

/-- The retained original sewn metric tests use the common exact inventory at the same depth. -/
abbrev MetricInspection (_region : Region prepared inside) (metric : Field) (depth : Nat) :=
  MetricInventory strips (fun _ => metric) depth (fun bank => Slabs.prepareMetric (layout.regular bank) metric depth)

namespace MetricInspection

/-- The same field is defined and positive on the independently specified whole sewn region. -/
theorem admitted (saved : MetricInspection region metric depth) (paid : saved.Certified)
    (point : Point Rational) (member : inside point) : metric.Admitted point := by
  obtain ⟨bank, original⟩ := (region.covers point).mp member
  exact (saved.admission paid bank).admitted point original

/-- A stored physical exclusion is a counterexample in the independent sewn region. -/
theorem violation_inRegion (region : Region prepared inside)
    (bank : Fin bankCount) (witness : MetricViolation (strips bank) metric) :
    inside witness.point :=
  (region.covers witness.point).mpr ⟨bank, witness.inside⟩

end MetricInspection

/-- Check the selected original metric on every original bank of the sewn region.

The retained strip regularity supplies the existing metric checker directly.
All result projections use the stored tests at the supplied common depth.
-/
def Region.prepareMetric (region : Region prepared inside) (metric : Field) (depth : Nat) :
    (saved : MetricInspection region metric depth) × saved.Outcome :=
  let inspect (bank : Fin bankCount) := Slabs.prepareMetric (layout.regular bank) metric depth
  let saved : MetricInspection region metric depth := MetricInventory.ofChecks inspect
  ⟨saved, saved.outcome⟩

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing
