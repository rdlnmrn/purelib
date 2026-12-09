module

public import Purelib.Geometry.Surfaces.Triangulation.Turning.Path.Source
import Purelib.Geometry.Plane.Metric.Connection.Scaled.Integral.Area

/-!
# Physical chart-area views of original face source banks

The original physical face is retained through its exact source-bank
specialization. The chart data and operations have one mathematical owner
at Scaled.Sources; no source bank or physical owner is copied.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Face.CoframeSources.PhysicalInputs

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane.Metric.Connection (Scaled)
open Purelib.Geometry.Plane.Metric.Connection.Scaled.Sources renaming ChartArea → SourceArea

variable {parameter : Rational}

/-- The original face's chart-area data is the same source-bank-indexed record. -/
abbrev ChartArea (input : PhysicalInputs parameter) :=
  Scaled.Sources.ChartArea input.filling.sources.curvatureSources

namespace ChartArea

/-- Construct the original face-specialized area view from its per-cell bundles. -/
abbrev mk {input : PhysicalInputs parameter}
    (cells : ∀ cell : Fin input.filling.cellCount,
      SourceArea.Cell (input.filling.cells cell).metric.connection
        (input.filling.cells cell).metric.parameter (input.filling.cells cell).metric.density
        (input.filling.cells cell).geometry.box (input.filling.cells cell).geometry.regionPartials) :
    ChartArea input :=
  ⟨cells⟩

/-- Read the original face-specialized per-cell bundles from the same retained area view. -/
abbrev cells {input : PhysicalInputs parameter} (view : ChartArea input) :=
  SourceArea.cells view

/-- Read the original face-specialized localAdmitted from the same retained area view. -/
abbrev localAdmitted {input : PhysicalInputs parameter} (view : ChartArea input) :=
  SourceArea.localAdmitted view

/-- Read the original face-specialized sources from the same retained area view. -/
abbrev sources {input : PhysicalInputs parameter} (view : ChartArea input) :=
  SourceArea.sources view

/-- Read the original face-specialized sources_bank from the same retained area view. -/
abbrev sources_bank {input : PhysicalInputs parameter} (view : ChartArea input) :=
  SourceArea.sources_bank view

/-- Read the original face-specialized integrates_ofSources from the same retained area view. -/
abbrev integrates_ofSources {input : PhysicalInputs parameter} (view : ChartArea input) :=
  SourceArea.integrates_ofSources view

/-- The original local source type specializes the same retained chart-area view. -/
abbrev Sources {input : PhysicalInputs parameter} (view : ChartArea input) :=
  SourceArea.Source view

end ChartArea

end Purelib.Geometry.Surfaces.Triangulation.Face.CoframeSources.PhysicalInputs

end
