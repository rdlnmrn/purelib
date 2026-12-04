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
  Scaled.Sources.SameChartArea input.curvatureSources input.scaled

/-- The chart-area view retains each original independent face cell and its programme bank. -/
abbrev ChartArea (input : WordPhysicalInputs parameter) := Scaled.Sources.ChartArea input.curvatureSources

/-- The original mapped-curvature bank sews to its actual retained physical connection word.

The original region bank, signed cell word, complete observations, physical
form admissions, genuine reverse incidences and collapsed-side geometry
supply the same Green sewing operation. No area/boundary, period or local
excess comparison is assumed, and no programme or observation is rebuilt.
-/
def area_boundary (input : WordPhysicalInputs parameter) :
    NamedEquivalent input.areaHead.name input.connectionWhole.1.name := by
  let connectionPrograms := fun position =>
    Family.SourceComparison.occurrenceProgram input.sidePrograms (input.labels position)
  have observed := RefinementProgram.observedFold_output connectionPrograms input.connectionObservations
    ([0, 1, 2] : List (Fin 3)) input.connectionWhole
  have chronological : input.connectionWhole.1 = RefinementProgram.outputSum
      ((input.walk.readSteps input.active).map
        (Family.SourceComparison.occurrenceProgram input.sidePrograms)) := by
    rewrite (config := {transparency := .default}) [input.walkOriginal, Purelib.Data.List.OfFn.Basic.map_ofFn]
    exact observed
  exact input.curvatureSources.sewn_path_ofObservations input.meshCells input.area input.scaled.forms
    input.cellCurves input.cellDifferentials input.cellAdmitted input.cellHeads input.cellHeadOriginal
    input.cellViews input.cellViewsOriginal input.walk input.active input.collapsed input.collapsedGeometry
    input.collapsedAdmitted input.pairs input.incidence input.seamOpposite input.connectionWhole.1 chronological

end Purelib.Geometry.Surfaces.Triangulation.Face.CoframeSources.WordPhysicalInputs

end
