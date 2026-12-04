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
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Metric.Connection (Scaled)
open Purelib.Geometry.Plane.Metric.Field (DeterminantFactor)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Family)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Geometry.Plane.Metric.Connection.Scaled.Sources renaming ChartArea → SourceArea

variable {parameter : Rational}

/-- The original face's chart-area data is the same source-bank-indexed record. -/
abbrev ChartArea (input : PhysicalInputs parameter) := Scaled.Sources.ChartArea input.curvatureSources

namespace ChartArea

/-- Construct the original face-specialized area view from the same supplied fields. -/
abbrev mk {input : PhysicalInputs parameter}
    (physicalMetrics : Fin input.cellCount → Metric.Field)
    (physicalPartials : ∀ cell, Metric.Field.Expressions (physicalMetrics cell))
    (physicalConnections : ∀ cell, Metric.Connection.Expressions (physicalMetrics cell) (physicalPartials cell))
    (physicalCurvatures : ∀ cell, Metric.Curvature.Expressions (physicalConnections cell))
    (physicalDensities : Fin input.cellCount → RationalFunction 2)
    (physicalFactors : ∀ cell, DeterminantFactor.Factorization
      (physicalMetrics cell) (input.cellParameters cell) (physicalDensities cell))
    (physicalScaled : ∀ cell, Scaled (physicalCurvatures cell) (physicalFactors cell))
    (charts : Fin input.cellCount → RationalMap)
    (chartExpressions : ∀ cell, RationalMap.Expressions (charts cell))
    (pullbacks : ∀ cell, Metric.Field.Pullback (physicalMetrics cell) (chartExpressions cell))
    (localPartials : ∀ cell, Metric.Field.Expressions (pullbacks cell).source)
    (localConnections : ∀ cell, Metric.Connection.Expressions (pullbacks cell).source (localPartials cell))
    (localCurvatures : ∀ cell, Metric.Curvature.Expressions (localConnections cell))
    (localDensities : Fin input.cellCount → RationalFunction 2)
    (localFactors : ∀ cell, DeterminantFactor.Factorization
      (pullbacks cell).source (input.cellParameters cell) (localDensities cell))
    (localScaled : ∀ cell, Scaled (localCurvatures cell) (localFactors cell))
    (xx : ∀ cell, (input.cellMetrics cell).xx.Identity (pullbacks cell).source.xx)
    (xy : ∀ cell, (input.cellMetrics cell).xy.Identity (pullbacks cell).source.xy)
    (yy : ∀ cell, (input.cellMetrics cell).yy.Identity (pullbacks cell).source.yy)
    (regionDefined : ∀ cell (point : Canonical), (input.boxes cell).Contains point →
      (input.regions cell).Defined ⟨point.re, point.im⟩)
    (chartAdmitted : ∀ cell (point : Canonical), (input.boxes cell).Contains point →
      (chartExpressions cell).Admitted ((input.regions cell).eval ⟨point.re, point.im⟩))
    (chartData : ∀ cell (point : Canonical) (inside : (input.boxes cell).Contains point),
      RationalMap.Differential (chartExpressions cell) ((input.regions cell).eval ⟨point.re, point.im⟩)
        (chartAdmitted cell point inside))
    (third : ∀ cell, RationalMap.ThirdDerivatives (chartExpressions cell))
    (thirdValues : ∀ cell (point : Canonical) (inside : (input.boxes cell).Contains point),
      (third cell).Values (chartData cell point inside))
    (cellAdmitted : ∀ cell (point : Canonical), (input.boxes cell).Contains point →
      (input.cellMetrics cell).Admitted ((input.regions cell).eval ⟨point.re, point.im⟩))
    (cellValues : ∀ cell (point : Canonical) (inside : (input.boxes cell).Contains point),
      Metric.Curvature.Values (input.cellConnections cell) ((input.regions cell).eval ⟨point.re, point.im⟩)
        (cellAdmitted cell point inside))
    (physicalAdmitted : ∀ cell (point : Canonical) (inside : (input.boxes cell).Contains point),
      (physicalMetrics cell).Admitted (chartData cell point inside).image)
    (physicalValues : ∀ cell (point : Canonical) (inside : (input.boxes cell).Contains point),
      Metric.Curvature.Values (physicalConnections cell) (chartData cell point inside).image
        (physicalAdmitted cell point inside))
    (localValues : ∀ cell (point : Canonical) (inside : (input.boxes cell).Contains point),
      Metric.Curvature.Values (localConnections cell) ((input.regions cell).eval ⟨point.re, point.im⟩)
        ((pullbacks cell).source_admitted (chartData cell point inside) (physicalAdmitted cell point inside)))
    (cellDefined : ∀ cell (point : Canonical), (input.boxes cell).Contains point →
      (input.cellDensities cell).Defined (Point.environment ((input.regions cell).eval ⟨point.re, point.im⟩)))
    (localDefined : ∀ cell (point : Canonical), (input.boxes cell).Contains point →
      (localDensities cell).Defined (Point.environment ((input.regions cell).eval ⟨point.re, point.im⟩)))
    (physicalDefined : ∀ cell (point : Canonical) (inside : (input.boxes cell).Contains point),
      (physicalDensities cell).Defined (Point.environment (chartData cell point inside).image))
    (cellPositive : ∀ cell (point : Canonical), (input.boxes cell).Contains point →
      0 < (input.cellDensities cell).eval (Point.environment ((input.regions cell).eval ⟨point.re, point.im⟩)))
    (localPositive : ∀ cell (point : Canonical), (input.boxes cell).Contains point →
      0 < (localDensities cell).eval (Point.environment ((input.regions cell).eval ⟨point.re, point.im⟩)))
    (physicalPositive : ∀ cell (point : Canonical) (inside : (input.boxes cell).Contains point),
      0 < (physicalDensities cell).eval (Point.environment (chartData cell point inside).image))
    (composites : Fin input.cellCount → RationalMap)
    (compositeExpressions : ∀ cell, RationalMap.Expressions (composites cell))
    (compositeDefined : ∀ cell (point : Canonical), (input.boxes cell).Contains point →
      (composites cell).Defined ⟨point.re, point.im⟩)
    (compositeImage : ∀ cell (point : Canonical) (inside : (input.boxes cell).Contains point),
      (composites cell).eval ⟨point.re, point.im⟩ = (chartData cell point inside).image)
    (compositeJacobian : ∀ cell (point : Canonical) (inside : (input.boxes cell).Contains point),
      Matrix2.RationalFunctions.eval (Point.environment ⟨point.re, point.im⟩) (compositeExpressions cell).jacobian =
        Matrix2.mul (chartData cell point inside).jacobian
          (Matrix2.RationalFunctions.eval (Point.environment ⟨point.re, point.im⟩) (input.regionPartials
            cell).jacobian))
    (orientation : Fin input.cellCount → Rational)
    (orientationSquare : ∀ cell, orientation cell * orientation cell = 1)
    (orientationPositive : ∀ cell (point : Canonical) (inside : (input.boxes cell).Contains point),
      0 < orientation cell * (chartData cell point inside).factor)
    : ChartArea input :=
  ⟨physicalMetrics, physicalPartials, physicalConnections, physicalCurvatures, physicalDensities,
    physicalFactors, physicalScaled, charts, chartExpressions, pullbacks, localPartials, localConnections,
    localCurvatures, localDensities, localFactors, localScaled, xx, xy, yy, regionDefined, chartAdmitted,
    chartData, third, thirdValues, cellAdmitted, cellValues, physicalAdmitted, physicalValues, localValues,
    cellDefined, localDefined, physicalDefined, cellPositive, localPositive, physicalPositive, composites,
    compositeExpressions, compositeDefined, compositeImage, compositeJacobian, orientation, orientationSquare,
    orientationPositive⟩

/-- Read the original face-specialized physicalMetrics from the same retained area view. -/
abbrev physicalMetrics {input : PhysicalInputs parameter} (view : ChartArea input) :=
  SourceArea.physicalMetrics view

/-- Read the original face-specialized physicalPartials from the same retained area view. -/
abbrev physicalPartials {input : PhysicalInputs parameter} (view : ChartArea input) :=
  SourceArea.physicalPartials view

/-- Read the original face-specialized physicalConnections from the same retained area view. -/
abbrev physicalConnections {input : PhysicalInputs parameter} (view : ChartArea input) :=
  SourceArea.physicalConnections view

/-- Read the original face-specialized physicalCurvatures from the same retained area view. -/
abbrev physicalCurvatures {input : PhysicalInputs parameter} (view : ChartArea input) :=
  SourceArea.physicalCurvatures view

/-- Read the original face-specialized physicalDensities from the same retained area view. -/
abbrev physicalDensities {input : PhysicalInputs parameter} (view : ChartArea input) :=
  SourceArea.physicalDensities view

/-- Read the original face-specialized physicalFactors from the same retained area view. -/
abbrev physicalFactors {input : PhysicalInputs parameter} (view : ChartArea input) :=
  SourceArea.physicalFactors view

/-- Read the original face-specialized physicalScaled from the same retained area view. -/
abbrev physicalScaled {input : PhysicalInputs parameter} (view : ChartArea input) :=
  SourceArea.physicalScaled view

/-- Read the original face-specialized charts from the same retained area view. -/
abbrev charts {input : PhysicalInputs parameter} (view : ChartArea input) :=
  SourceArea.charts view

/-- Read the original face-specialized chartExpressions from the same retained area view. -/
abbrev chartExpressions {input : PhysicalInputs parameter} (view : ChartArea input) :=
  SourceArea.chartExpressions view

/-- Read the original face-specialized pullbacks from the same retained area view. -/
abbrev pullbacks {input : PhysicalInputs parameter} (view : ChartArea input) :=
  SourceArea.pullbacks view

/-- Read the original face-specialized localPartials from the same retained area view. -/
abbrev localPartials {input : PhysicalInputs parameter} (view : ChartArea input) :=
  SourceArea.localPartials view

/-- Read the original face-specialized localConnections from the same retained area view. -/
abbrev localConnections {input : PhysicalInputs parameter} (view : ChartArea input) :=
  SourceArea.localConnections view

/-- Read the original face-specialized localCurvatures from the same retained area view. -/
abbrev localCurvatures {input : PhysicalInputs parameter} (view : ChartArea input) :=
  SourceArea.localCurvatures view

/-- Read the original face-specialized localDensities from the same retained area view. -/
abbrev localDensities {input : PhysicalInputs parameter} (view : ChartArea input) :=
  SourceArea.localDensities view

/-- Read the original face-specialized localFactors from the same retained area view. -/
abbrev localFactors {input : PhysicalInputs parameter} (view : ChartArea input) :=
  SourceArea.localFactors view

/-- Read the original face-specialized localScaled from the same retained area view. -/
abbrev localScaled {input : PhysicalInputs parameter} (view : ChartArea input) :=
  SourceArea.localScaled view

/-- Read the original face-specialized xx from the same retained area view. -/
abbrev xx {input : PhysicalInputs parameter} (view : ChartArea input) :=
  SourceArea.xx view

/-- Read the original face-specialized xy from the same retained area view. -/
abbrev xy {input : PhysicalInputs parameter} (view : ChartArea input) :=
  SourceArea.xy view

/-- Read the original face-specialized yy from the same retained area view. -/
abbrev yy {input : PhysicalInputs parameter} (view : ChartArea input) :=
  SourceArea.yy view

/-- Read the original face-specialized regionDefined from the same retained area view. -/
abbrev regionDefined {input : PhysicalInputs parameter} (view : ChartArea input) :=
  SourceArea.regionDefined view

/-- Read the original face-specialized chartAdmitted from the same retained area view. -/
abbrev chartAdmitted {input : PhysicalInputs parameter} (view : ChartArea input) :=
  SourceArea.chartAdmitted view

/-- Read the original face-specialized chartData from the same retained area view. -/
abbrev chartData {input : PhysicalInputs parameter} (view : ChartArea input) :=
  SourceArea.chartData view

/-- Read the original face-specialized third from the same retained area view. -/
abbrev third {input : PhysicalInputs parameter} (view : ChartArea input) :=
  SourceArea.third view

/-- Read the original face-specialized thirdValues from the same retained area view. -/
abbrev thirdValues {input : PhysicalInputs parameter} (view : ChartArea input) :=
  SourceArea.thirdValues view

/-- Read the original face-specialized cellAdmitted from the same retained area view. -/
abbrev cellAdmitted {input : PhysicalInputs parameter} (view : ChartArea input) :=
  SourceArea.cellAdmitted view

/-- Read the original face-specialized cellValues from the same retained area view. -/
abbrev cellValues {input : PhysicalInputs parameter} (view : ChartArea input) :=
  SourceArea.cellValues view

/-- Read the original face-specialized physicalAdmitted from the same retained area view. -/
abbrev physicalAdmitted {input : PhysicalInputs parameter} (view : ChartArea input) :=
  SourceArea.physicalAdmitted view

/-- Read the original face-specialized physicalValues from the same retained area view. -/
abbrev physicalValues {input : PhysicalInputs parameter} (view : ChartArea input) :=
  SourceArea.physicalValues view

/-- Read the original face-specialized localValues from the same retained area view. -/
abbrev localValues {input : PhysicalInputs parameter} (view : ChartArea input) :=
  SourceArea.localValues view

/-- Read the original face-specialized cellDefined from the same retained area view. -/
abbrev cellDefined {input : PhysicalInputs parameter} (view : ChartArea input) :=
  SourceArea.cellDefined view

/-- Read the original face-specialized localDefined from the same retained area view. -/
abbrev localDefined {input : PhysicalInputs parameter} (view : ChartArea input) :=
  SourceArea.localDefined view

/-- Read the original face-specialized physicalDefined from the same retained area view. -/
abbrev physicalDefined {input : PhysicalInputs parameter} (view : ChartArea input) :=
  SourceArea.physicalDefined view

/-- Read the original face-specialized cellPositive from the same retained area view. -/
abbrev cellPositive {input : PhysicalInputs parameter} (view : ChartArea input) :=
  SourceArea.cellPositive view

/-- Read the original face-specialized localPositive from the same retained area view. -/
abbrev localPositive {input : PhysicalInputs parameter} (view : ChartArea input) :=
  SourceArea.localPositive view

/-- Read the original face-specialized physicalPositive from the same retained area view. -/
abbrev physicalPositive {input : PhysicalInputs parameter} (view : ChartArea input) :=
  SourceArea.physicalPositive view

/-- Read the original face-specialized composites from the same retained area view. -/
abbrev composites {input : PhysicalInputs parameter} (view : ChartArea input) :=
  SourceArea.composites view

/-- Read the original face-specialized compositeExpressions from the same retained area view. -/
abbrev compositeExpressions {input : PhysicalInputs parameter} (view : ChartArea input) :=
  SourceArea.compositeExpressions view

/-- Read the original face-specialized compositeDefined from the same retained area view. -/
abbrev compositeDefined {input : PhysicalInputs parameter} (view : ChartArea input) :=
  SourceArea.compositeDefined view

/-- Read the original face-specialized compositeImage from the same retained area view. -/
abbrev compositeImage {input : PhysicalInputs parameter} (view : ChartArea input) :=
  SourceArea.compositeImage view

/-- Read the original face-specialized compositeJacobian from the same retained area view. -/
abbrev compositeJacobian {input : PhysicalInputs parameter} (view : ChartArea input) :=
  SourceArea.compositeJacobian view

/-- Read the original face-specialized orientation from the same retained area view. -/
abbrev orientation {input : PhysicalInputs parameter} (view : ChartArea input) :=
  SourceArea.orientation view

/-- Read the original face-specialized orientationSquare from the same retained area view. -/
abbrev orientationSquare {input : PhysicalInputs parameter} (view : ChartArea input) :=
  SourceArea.orientationSquare view

/-- Read the original face-specialized orientationPositive from the same retained area view. -/
abbrev orientationPositive {input : PhysicalInputs parameter} (view : ChartArea input) :=
  SourceArea.orientationPositive view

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
