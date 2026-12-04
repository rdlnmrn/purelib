module

public import Purelib.Geometry.Plane.Metric.Field
public import Init.System.IO
import Purelib.Examples.Geometry.GraphStrip.UnitSquare

/-! # Environment selection of the graph-strip metric presets -/

public section

namespace Purelib.Examples.Geometry.GraphStrip.MetricSelection

open Purelib.Geometry.Plane.Metric (Field)

/-- A named metric available to the graph-strip executable. -/
inductive Preset where
  /-- The constant Euclidean metric. -/
  | euclidean
  /-- The diagonal metric with entries one and one plus the first coordinate. -/
  | varying

/-- The exact original coefficient field of a named metric. -/
def Preset.metric : Preset → Field
  | .euclidean => UnitSquare.Euclidean.metric
  | .varying => UnitSquare.metric

set_option genInjectivity false in
/-- The runtime origin of the selected coefficient field. -/
inductive Source where
  /-- The environment override was unset. -/
  | default
  /-- The override named a supported preset. -/
  | preset (preset : Preset)

/-- Describe the origin used by an executable reading. -/
def Source.describe : Source → String
  | .default => "euclidean (default)"
  | .preset .euclidean => "euclidean"
  | .preset .varying => "varying"

/-- An unset override selects the Euclidean preset. -/
def Source.selectedPreset : Source → Preset
  | .default => .euclidean
  | .preset selected => selected

set_option genInjectivity false in
/-- An environment override that could not select a metric preset. -/
inductive Error where
  /-- The override was present with an empty value. -/
  | emptyOverride
  /-- The override named an unsupported preset. -/
  | unknownPreset (name : String)

/-- Render the original override error and name the supported presets. -/
def Error.message : Error → String
  | .emptyOverride => "PURELIB_GAUSS_BONNET_METRIC needs a preset name (euclidean or varying)"
  | .unknownPreset name => s!"Unknown Gauss–Bonnet metric preset '{name}'. Expected euclidean or varying."

/-- Read the optional `PURELIB_GAUSS_BONNET_METRIC` preset override. -/
def resolve : IO (Except Error Source) := do
  match ← IO.getEnv "PURELIB_GAUSS_BONNET_METRIC" with
  | none => pure (.ok .default)
  | some "euclidean" => pure (.ok (.preset .euclidean))
  | some "varying" => pure (.ok (.preset .varying))
  | some "" => pure (.error .emptyOverride)
  | some name => pure (.error (.unknownPreset name))

end Purelib.Examples.Geometry.GraphStrip.MetricSelection
