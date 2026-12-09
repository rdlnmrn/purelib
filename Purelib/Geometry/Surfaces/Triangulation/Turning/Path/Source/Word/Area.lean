module

public import Purelib.Geometry.Surfaces.Triangulation.Turning.Path.Source.Word
import Purelib.Geometry.Plane.Metric.Connection.Scaled.Integral.Area
import Purelib.Data.List.OfFn.Basic
import Purelib.Integration.Program.Gaussian.Combination

/-!
# Independent-word face area views

Both area views are exact specializations at the original independent
face's retained source bank. Original metrics, regions, parameters,
programmes and numerical controllers keep their existing owners.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Face.CoframeSources.WordPhysicalInputs

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane.Metric.Connection (Scaled)
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Family)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)

variable {parameter : Rational}

/-- The same-chart view retains this original independent face's source and scaled cache. -/
abbrev SameChartArea (input : WordPhysicalInputs parameter) :=
  Scaled.Sources.SameChartArea input.filling.sources.curvatureSources input.physicalMetric.scaled

/-- The chart-area view retains each original independent face cell and its programme bank. -/
abbrev ChartArea (input : WordPhysicalInputs parameter) :=
  Scaled.Sources.ChartArea input.filling.sources.curvatureSources

/-- The original mapped-curvature bank sews to its actual retained physical connection word.

The original region bank, signed cell word, complete observations, physical
form admissions, genuine reverse incidences and collapsed-side geometry
supply the same Green sewing operation. No area/boundary, period or local
excess comparison is assumed, and no programme or observation is rebuilt.
-/
def area_boundary (input : WordPhysicalInputs parameter) :
    NamedEquivalent input.areaHead.name input.folds.connectionWhole.value.name := by
  let fill := input.filling
  let al := input.alignment
  let connectionPrograms := fun position =>
    Family.SourceComparison.occurrenceProgram fill.sources.sidePrograms (al.labels position)
  have observed := RefinementProgram.observedFold_output connectionPrograms al.connectionObservations
    ([0, 1, 2] : List (Fin 3)) input.folds.connectionWhole
  have chronological : input.folds.connectionWhole.value = RefinementProgram.outputSum
      ((fill.walk.walk.readSteps fill.walk.active).map
        (Family.SourceComparison.occurrenceProgram fill.sources.sidePrograms)) := by
    rewrite (config := {transparency := .default}) [input.walkOriginal, Purelib.Data.List.OfFn.Basic.map_ofFn]
    exact observed
  exact fill.sources.curvatureSources.sewn_path_ofObservations fill.mesh.meshCells fill.mesh.area
    input.physicalMetric.scaled.forms fill.mesh.cellCurves fill.mesh.cellDifferentials al.cellAdmitted
    fill.mesh.cellHeads fill.mesh.cellHeadOriginal fill.mesh.cellViews fill.mesh.cellViewsOriginal
    fill.walk.walk fill.walk.active fill.incidence.collapsed fill.incidence.collapsedGeometry
    fill.incidence.collapsedAdmitted fill.incidence.pairs fill.incidence.incidence
    fill.incidence.seamOpposite input.folds.connectionWhole.value chronological

end Purelib.Geometry.Surfaces.Triangulation.Face.CoframeSources.WordPhysicalInputs

end
