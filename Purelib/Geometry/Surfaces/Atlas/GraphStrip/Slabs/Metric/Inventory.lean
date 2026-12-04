module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Metric
public import Purelib.Geometry.Plane.Metric.Field.Admission.Inventory

/-! # Exact finite inventories of original strip metric tests -/

public section

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs

open Purelib.Geometry.Plane.Metric (Field)
open Purelib.Geometry.Plane.Metric.Field (Admission)

/-- The exact finite inventory of original indexed strip metric checks. -/
abbrev MetricInventory {count : Nat} (strips : Fin count → GraphStrip) (metrics : Fin count → Field)
    (depth : Nat) (inspect : (index : Fin count) → MetricCheck (strips index) (metrics index) depth) :=
  Admission.CheckInventory (fun index => (strips index).Contains) (fun index => (strips index).box)
    (fun index => MetricObligation.pullback (strips index) (metrics index)) metrics depth inspect

/-- One recorded unresolved result keeps its original bank and strip report. -/
abbrev MetricReport {count : Nat} (strips : Fin count → GraphStrip) (metrics : Fin count → Field) (depth : Nat) :=
  Admission.CheckReport (fun index => (strips index).box)
    (fun index => MetricObligation.pullback (strips index) (metrics index)) depth

namespace MetricInventory

/-- Compute and retain every indexed original strip metric check once. -/
abbrev ofChecks {count depth : Nat} {strips : Fin count → GraphStrip} {metrics : Fin count → Field}
    (inspect : (index : Fin count) → MetricCheck (strips index) (metrics index) depth) :
    MetricInventory strips metrics depth inspect :=
  Admission.CheckInventory.ofChecks inspect

end MetricInventory

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs

end
