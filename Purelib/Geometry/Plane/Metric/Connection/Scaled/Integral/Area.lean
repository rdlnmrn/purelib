module

public import Purelib.Geometry.Plane.Metric.Connection.Scaled.Integral.Sewing
public import Purelib.Geometry.Plane.Point.RationalMap.ThirdDerivatives
public import Purelib.RationalFunctions.Curve.Turning.Map
public import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Plane.Metric.Curvature.Values
import Purelib.Geometry.Plane.Metric.Field.DeterminantFactor.Frame
import Purelib.Geometry.Plane.Metric.Connection.Scaled
import Purelib.RationalFunctions.Curve.Turning.Map.Differential
public import Purelib.Geometry.Rational.Box.Segment
import Purelib.Geometry.Rational.Box.Gaussian.Corners
import Purelib.Integration.Program.Gaussian.Admission
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
import Purelib.Algebra.Quadratic.Pair.Parameter
import Purelib.Tactic.Ring
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-!
# Physical area views of original mapped-curvature source banks

Same-chart identities and actual chart-after-region jets retain the
original cell source bank, programmes, families and signed Jacobians.
These views preserve every original cell parameter and establish local
programme meaning separately from coverage and signed multiplicity.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Scaled.Sources

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Metric.Connection (Scaled)
open Purelib.Geometry.Plane.Metric.Field (DeterminantFactor)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Family)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Data renaming Vector → VectorData
open Purelib.Integration.Program.Gaussian.Cached.Basic (CachedProgram)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)

variable {count : Nat}
  {metrics : Fin count → Metric.Field} {metricPartials : ∀ cell, Metric.Field.Expressions (metrics cell)}
  {connections : ∀ cell, Metric.Connection.Expressions (metrics cell) (metricPartials cell)}
  {curvatures : ∀ cell, Metric.Curvature.Expressions (connections cell)}
  {frameParameters : Fin count → Rational} {densities : Fin count → RationalFunction 2}
  {factors : ∀ cell, DeterminantFactor.Factorization (metrics cell) (frameParameters cell) (densities cell)}
  {scaled : ∀ cell, Scaled (curvatures cell) (factors cell)}
  {boxes : Fin count → Box} {horizontal vertical : Fin count → Nat → Sparse Rational 2}
  {maps : Fin count → RationalMap} {expressions : ∀ cell, RationalMap.Expressions (maps cell)}
  {families : ∀ cell, Family (box := boxes cell) (horizontal cell) (vertical cell)}
  {curlScales : Fin count → Rational} {areas : VectorData CachedProgram count}
  {programs : VectorData (VectorData RefinementProgram 4) count}
  {input : Scaled.Sources scaled boxes horizontal vertical maps expressions families curlScales areas programs}

section SameChart

variable {parameter : Rational} {faceMetric : Metric.Field} {facePartials : Metric.Field.Expressions faceMetric}
  {faceConnections : Metric.Connection.Expressions faceMetric facePartials}
  {faceCurvature : Metric.Curvature.Expressions faceConnections} {faceDensity : RationalFunction 2}
  {faceFactor : DeterminantFactor.Factorization faceMetric parameter faceDensity}
  {faceScaled : Scaled faceCurvature faceFactor}

set_option genInjectivity false in
/-- Actual same-chart, equal-parameter metric identities attach original area programmes to their original face metric.

Each original cell parameter equals the supplied face parameter. Three
rational metric identities concern the same actual region points. Both
original curvature value caches and their true admitted density domains
and positive readings remain retained; no curvature-coefficient equality,
Integrates result or source balance is a field. Region denominators are
certified separately from their Jacobians, which may vanish. This local
meaning establishes no physical coverage of an intended face.
-/
structure SameChartArea
    (input : Scaled.Sources scaled boxes horizontal vertical maps expressions families curlScales areas programs)
    (faceScaled : Scaled faceCurvature faceFactor) where
  /-- Every original cell has the same actual quadratic parameter as the original face. -/
  parameters : ∀ cell, frameParameters cell = parameter
  /-- The original first metric coefficients agree as rational expressions in the same chart. -/
  xx : ∀ cell, (metrics cell).xx.Identity faceMetric.xx
  /-- The original mixed metric coefficients agree as rational expressions in the same chart. -/
  xy : ∀ cell, (metrics cell).xy.Identity faceMetric.xy
  /-- The original last metric coefficients agree as rational expressions in the same chart. -/
  yy : ∀ cell, (metrics cell).yy.Identity faceMetric.yy
  /-- The original region map is defined throughout its actual parameter box, including collapsed boundaries. -/
  regionDefined : ∀ cell (point : Canonical), (boxes cell).Contains point →
    (maps cell).Defined ⟨point.re, point.im⟩
  /-- The original cell metric is admitted at every actual region point. -/
  cellAdmitted : ∀ cell (point : Canonical), (boxes cell).Contains point →
    (metrics cell).Admitted ((maps cell).eval ⟨point.re, point.im⟩)
  /-- The original face metric is admitted at those same actual region points. -/
  faceAdmitted : ∀ cell (point : Canonical), (boxes cell).Contains point →
    faceMetric.Admitted ((maps cell).eval ⟨point.re, point.im⟩)
  /-- Both cell derivatives and curvature retain their complete original value cache at that same point. -/
  cellValues : ∀ cell (point : Canonical) (inside : (boxes cell).Contains point),
    Metric.Curvature.Values (connections cell) ((maps cell).eval ⟨point.re, point.im⟩)
      (cellAdmitted cell point inside)
  /-- Both face derivatives and curvature retain their complete original value cache at that same point. -/
  faceValues : ∀ cell (point : Canonical) (inside : (boxes cell).Contains point),
    Metric.Curvature.Values faceConnections ((maps cell).eval ⟨point.re, point.im⟩)
      (faceAdmitted cell point inside)
  /-- The original cell density denominator is genuinely nonzero at the actual region point. -/
  cellDefined : ∀ cell (point : Canonical), (boxes cell).Contains point →
    (densities cell).Defined (Point.environment ((maps cell).eval ⟨point.re, point.im⟩))
  /-- The original face density denominator is genuinely nonzero at that same point. -/
  faceDefined : ∀ cell (point : Canonical), (boxes cell).Contains point →
    faceDensity.Defined (Point.environment ((maps cell).eval ⟨point.re, point.im⟩))
  /-- The original cell density has its actual positive reading on the retained box domain. -/
  cellPositive : ∀ cell (point : Canonical), (boxes cell).Contains point →
    0 < (densities cell).eval (Point.environment ((maps cell).eval ⟨point.re, point.im⟩))
  /-- The original face density has its actual positive reading on that same domain. -/
  facePositive : ∀ cell (point : Canonical), (boxes cell).Contains point →
    0 < faceDensity.eval (Point.environment ((maps cell).eval ⟨point.re, point.im⟩))

namespace SameChartArea

/-- Read the same original face determinant certificate at a genuinely equal original cell parameter. -/
theorem factorAt (view : SameChartArea input faceScaled) (cell : Fin count) :
    DeterminantFactor.Factorization faceMetric (frameParameters cell) faceDensity :=
  Eq.mp (congrArg (fun value => DeterminantFactor.Factorization faceMetric value faceDensity)
    (view.parameters cell).symm) faceFactor

/-- Adopt the same original face scaled cache at the equal original cell parameter. -/
def scaledAt (view : SameChartArea input faceScaled) (cell : Fin count) :
    Scaled faceCurvature (view.factorAt cell) := faceScaled.castParameter (view.parameters cell).symm

/-- The equal-parameter view retains the complete original face scaled value. -/
theorem scaledAt_original (view : SameChartArea input faceScaled) (cell : Fin count) :
    HEq (view.scaledAt cell) faceScaled := faceScaled.castParameter_original (view.parameters cell).symm

/-- The equal-parameter view reads the exact original face curvature expression. -/
theorem curvature_original (view : SameChartArea input faceScaled) (cell : Fin count) :
    (view.scaledAt cell).curvatureCoefficient = faceScaled.curvatureCoefficient :=
  faceScaled.castParameter_curvatureCoefficient (view.parameters cell).symm

/-- Original metric identities attach the same area source bank to its original face curvature chain.

The existing metric-identity constructor consumes both saved curvature
chains and true local density witnesses. All original maps, signed
Jacobians, area programmes, residual scales, families and bank controllers
remain unchanged, including zero region Jacobians.
-/
def sources (view : SameChartArea input faceScaled) :
    Scaled.Sources view.scaledAt boxes horizontal vertical maps expressions
      families curlScales areas programs :=
  Scaled.Sources.of_metric_identities view.scaledAt view.xx view.xy view.yy
    view.cellAdmitted view.faceAdmitted view.cellValues view.faceValues
    view.cellDefined view.faceDefined view.cellPositive view.facePositive input

/-- Metric interpretation retains the complete original area and side comparison-bank pointer. -/
theorem sources_bank (view : SameChartArea input faceScaled) : view.sources.bank = input.bank :=
  Scaled.Sources.of_metric_identities_bank view.scaledAt view.xx view.xy view.yy
    view.cellAdmitted view.faceAdmitted view.cellValues view.faceValues
    view.cellDefined view.faceDefined view.cellPositive view.facePositive input

/-- Read original face-curvature meaning from the same already retained metric-identity source bank.

The supplied bank keeps its original area programmes, families, regions
and scales. Only the original equal-parameter curvature readback changes
its coefficient index; no source builder or observation is invoked.
-/
theorem integrates_ofSources (view : SameChartArea input faceScaled) (retained :
      Scaled.Sources view.scaledAt boxes horizontal vertical maps expressions
        families curlScales areas programs) (cell : Fin count) :
    Family.Integrates (families cell)
      (fun point => -faceScaled.curvatureCoefficient.eval
        (Point.environment ((maps cell).eval ⟨point.re, point.im⟩)) *
          (expressions cell).determinant.eval
            (fun component => if component.val = 0 then point.re else point.im))
      (curlScales cell) (areas.get cell) :=
  Eq.mp (congrArg (fun coefficient : RationalFunction 2 => Family.Integrates (families cell)
    (fun point => -coefficient.eval (Point.environment ((maps cell).eval ⟨point.re, point.im⟩)) *
      (expressions cell).determinant.eval
        (fun component => if component.val = 0 then point.re else point.im))
    (curlScales cell) (areas.get cell)) (view.curvature_original cell))
      (retained.integrates cell)

/-- The same original area programme integrates the original face curvature density at its genuine region points.

Both original metric/curvature chains and their exactly equal quadratic
parameters remain operands. The same area programme, family, samples,
residual scale and request payment are transported through actual metric
identities. No integral equality or physical coverage is supplied or inferred.
-/
theorem integrates (view : SameChartArea input faceScaled) (cell : Fin count) :
    Family.Integrates (families cell)
      (fun point => -faceScaled.curvatureCoefficient.eval
        (Point.environment ((maps cell).eval ⟨point.re, point.im⟩)) *
          (expressions cell).determinant.eval
            (fun component => if component.val = 0 then point.re else point.im))
      (curlScales cell) (areas.get cell) :=
  integrates_ofSources view view.sources cell

/-- The same original side programme admits the actual cell-metric connection coefficient.

The full mapped-side point and tangent geometry selects the original box
side at each time. Equal quadratic parameters, the original coefficient
identities and both retained metric jets and positive density domains
identify the two connection readings there. The original programme and
its admission payments are retained; neither metric owner is replaced.
-/
theorem side_admitted (view : SameChartArea input faceScaled) (cell : Fin count) (side : Fin 4)
    {curve : RationalCurve} (differential : curve.Differential)
    (geometry : TransportGeometry (boxes := boxes) (maps := maps) (expressions := expressions)
      cell side differential)
    (admitted : ((programs.get cell).get side).Admits
      (RationalForm.coefficient faceScaled.forms curve differential)) :
    ((programs.get cell).get side).Admits
      (RationalForm.coefficient (scaled cell).forms curve differential) := by
  apply admitted.congr
  intro time lower upper
  obtain ⟨point, velocity, _, onSide, _, curvePoint, _⟩ := geometry time lower upper
  let original : Canonical := ⟨point.x, point.y⟩
  have inside : (boxes cell).Contains original := by
    change (boxes cell).Contains (⟨point.x, point.y⟩ : Canonical)
    rewrite [onSide]
    exact Box.contains_line (Corners.sideStart_inside (boxes cell) side) (Corners.sideFinish_inside (boxes cell) side)
      ⟨lower, upper⟩
  have values := Scaled.value_eq_of_identities (view.cellValues cell original inside).differential
    (view.faceValues cell original inside).differential (scaled cell) (view.scaledAt cell)
    (view.xx cell) (view.xy cell) (view.yy cell) (view.cellDefined cell original inside)
    (view.faceDefined cell original inside) (view.cellPositive cell original inside)
    (view.facePositive cell original inside)
    ⟨(differential.tangent time).re, (differential.tangent time).im⟩
  have forms : (view.scaledAt cell).forms = faceScaled.forms := by
    change (faceScaled.castParameter (view.parameters cell).symm).forms = faceScaled.forms
    exact faceScaled.castParameter_forms (view.parameters cell).symm
  rewrite [forms] at values
  dsimp only [RationalForm.coefficient]
  rewrite [curvePoint]
  exact congrArg (fun reading : Rational => (⟨reading, 0⟩ : Canonical)) values.symm

/-- The original side programme also admits the actual horizontal word-path coefficient.

Genuine mapped-side geometry and the original face-form admission first
identify the same cell-metric coefficient. The original denominator and
supplied first-partial equations then identify the converted horizontal
curve and tangent at every unit parameter. The programme and its admitted
model cells are unchanged; neither curve owner is replaced.
-/
theorem horizontal_side_admitted (view : SameChartArea input faceScaled) (cell : Fin count) (side : Fin 4)
    {curve : RationalCurve} {start stop : Rational} (prepared : Prepared curve start stop)
    (horizontal : RationalMap.Horizontal (prepared.rationalMap 0) 0)
    (differential : horizontal.curve.Differential) (partials : RationalMap.FirstDerivatives)
    (equations : RationalMap.FirstDerivatives.Equations (prepared.rationalMap 0) partials)
    (defined : ∀ time, 0 ≤ time → time ≤ 1 → curve.denominatorAt time ≠ 0)
    (geometry : TransportGeometry (boxes := boxes) (maps := maps) (expressions := expressions)
      cell side prepared.differential)
    (admitted : ((programs.get cell).get side).Admits
      (RationalForm.coefficient faceScaled.forms curve prepared.differential)) :
    ((programs.get cell).get side).Admits
      (RationalForm.coefficient (scaled cell).forms horizontal.curve differential) := by
  have source := view.side_admitted cell side prepared.differential geometry admitted
  apply source.congr
  intro time lower upper
  have same := prepared.horizontal_original horizontal differential partials equations time (defined time lower upper)
  exact RationalForm.coefficient_eq_of_point_tangent_eq (scaled cell).forms prepared.differential differential
    time time same.2.1.symm same.2.2.symm

/-- Construct the original cell connection datum and locally positive frame at an actual box-side point.

The side coordinate is computed from the original box and occurrence.
The supplied same-chart view provides its retained numeric curvature chain,
admission and density evidence at that point. Its original metric datum
and connection differential are adopted without rebuilding them; the
parameter equality only transports the original factorization index.
-/
def sideFrame (view : SameChartArea input faceScaled) (cell : Fin count) (side : Fin 4)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    let box := boxes cell
    let sample := Rational.Affine.line (Corners.sideStart box side)
      (Corners.sideFinish box side - Corners.sideStart box side) time
    let inside : box.Contains sample := Box.contains_line (Corners.sideStart_inside box side)
      (Corners.sideFinish_inside box side) ⟨lower, upper⟩
    let point := (maps cell).eval ⟨sample.re, sample.im⟩
    let admitted := view.cellAdmitted cell sample inside
    (numeric : Connection.Values (connections cell) point admitted) ×
    (change : {value : Pair.ParameterMap Rational numeric.data.form.determinant parameter //
      value.factor = (densities cell).eval (Point.environment point)}) ×
      Metric.Gram.Frame numeric.data.form change.val (⟨1, 0⟩ : Point Rational) := by
  let box := boxes cell
  let sample := Rational.Affine.line (Corners.sideStart box side)
    (Corners.sideFinish box side - Corners.sideStart box side) time
  let inside : box.Contains sample := Box.contains_line (Corners.sideStart_inside box side)
    (Corners.sideFinish_inside box side) ⟨lower, upper⟩
  let point := (maps cell).eval ⟨sample.re, sample.im⟩
  let admitted := view.cellAdmitted cell sample inside
  let original := view.cellValues cell sample inside
  let factorization : DeterminantFactor.Factorization (metrics cell) parameter (densities cell) := Eq.mp
    (congrArg (fun actual => DeterminantFactor.Factorization (metrics cell) actual (densities cell))
      (view.parameters cell)) (factors cell)
  have localFactor : DeterminantFactor.On (metrics cell) parameter (densities cell)
      (fun actual => actual = point) := by
    refine ⟨factorization.parameter_positive, ?_, ?_, factorization.identity⟩
    · intro actual same _
      cases same
      exact view.cellDefined cell sample inside
    · intro actual same _
      cases same
      exact view.cellPositive cell sample inside
  let numeric : Connection.Values (connections cell) point admitted :=
    Connection.Values.ofDifferential original.differential
  let change := localFactor.parameterMap numeric.data rfl
  let frame := localFactor.frame numeric.data rfl
  exact ⟨numeric, ⟨change, localFactor.parameterMap_factor numeric.data rfl⟩, frame⟩

/-- The side-frame producer retains the original cell connection differential at its actual point. -/
theorem sideFrame_numeric (view : SameChartArea input faceScaled) (cell : Fin count) (side : Fin 4)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    let box := boxes cell
    let sample := Rational.Affine.line (Corners.sideStart box side)
      (Corners.sideFinish box side - Corners.sideStart box side) time
    let inside : box.Contains sample := Box.contains_line (Corners.sideStart_inside box side)
      (Corners.sideFinish_inside box side) ⟨lower, upper⟩
    (view.sideFrame cell side time lower upper).1 =
      Connection.Values.ofDifferential (view.cellValues cell sample inside).differential := by rfl

end SameChartArea

end SameChart

set_option genInjectivity false in
/-- Actual chart and curvature caches interpret original cell programmes in their retained physical charts.

The local and physical factors of each chart use that original cell's
parameter, independently of the face word's parameter. Three genuine
metric identities adopt an independently retained original native field
without replacing its owner. Complete third jets, curvature values,
density domains, orientations and composite image/Jacobian readbacks are
construction operands; no Integrates or curvature-equality conclusion is a field.
-/
structure ChartArea
    (input : Scaled.Sources scaled boxes horizontal vertical maps expressions families curlScales areas programs) where
  /-- The original physical metric in each retained cell chart. -/
  physicalMetrics : Fin count → Metric.Field
  /-- The actual original physical metric first banks. -/
  physicalPartials : ∀ cell, Metric.Field.Expressions (physicalMetrics cell)
  /-- The actual original physical connection banks. -/
  physicalConnections : ∀ cell, Metric.Connection.Expressions (physicalMetrics cell) (physicalPartials cell)
  /-- The original physical curvature expression banks. -/
  physicalCurvatures : ∀ cell, Metric.Curvature.Expressions (physicalConnections cell)
  /-- The original physical signed density expressions. -/
  physicalDensities : Fin count → RationalFunction 2
  /-- Each physical factor retains the same parameter as its original native cell. -/
  physicalFactors : ∀ cell, DeterminantFactor.Factorization
    (physicalMetrics cell) (frameParameters cell) (physicalDensities cell)
  /-- The actual original physical scaled curvature caches. -/
  physicalScaled : ∀ cell, Scaled (physicalCurvatures cell) (physicalFactors cell)
  /-- The retained actual outer chart maps. -/
  charts : Fin count → RationalMap
  /-- The original first and second banks of those same outer charts. -/
  chartExpressions : ∀ cell, RationalMap.Expressions (charts cell)
  /-- The actual original metric pullbacks through those charts. -/
  pullbacks : ∀ cell, Metric.Field.Pullback (physicalMetrics cell) (chartExpressions cell)
  /-- The retained first metric banks on the literal original pullback fields. -/
  localPartials : ∀ cell, Metric.Field.Expressions (pullbacks cell).source
  /-- The retained local connection banks on those same pullback fields. -/
  localConnections : ∀ cell, Metric.Connection.Expressions (pullbacks cell).source (localPartials cell)
  /-- The retained local curvature expression banks. -/
  localCurvatures : ∀ cell, Metric.Curvature.Expressions (localConnections cell)
  /-- The retained original local signed density expressions. -/
  localDensities : Fin count → RationalFunction 2
  /-- The actual local factors retain each original cell parameter. -/
  localFactors : ∀ cell, DeterminantFactor.Factorization
    (pullbacks cell).source (frameParameters cell) (localDensities cell)
  /-- The actual original local scaled curvature caches. -/
  localScaled : ∀ cell, Scaled (localCurvatures cell) (localFactors cell)
  /-- Actual first-coefficient identities preserve the independent original native metric owners. -/
  xx : ∀ cell, (metrics cell).xx.Identity (pullbacks cell).source.xx
  /-- Actual mixed-coefficient identities preserve the independent original native metric owners. -/
  xy : ∀ cell, (metrics cell).xy.Identity (pullbacks cell).source.xy
  /-- Actual last-coefficient identities preserve the independent original native metric owners. -/
  yy : ∀ cell, (metrics cell).yy.Identity (pullbacks cell).source.yy
  /-- The original forward region maps are defined on their full closed parameter boxes. -/
  regionDefined : ∀ cell (point : Canonical), (boxes cell).Contains point →
    (maps cell).Defined ⟨point.re, point.im⟩
  /-- The actual outer charts are admitted at the original region points. -/
  chartAdmitted : ∀ cell (point : Canonical), (boxes cell).Contains point →
    (chartExpressions cell).Admitted ((maps cell).eval ⟨point.re, point.im⟩)
  /-- The actual retained outer chart differentials at those same original points. -/
  chartData : ∀ cell (point : Canonical) (inside : (boxes cell).Contains point),
    RationalMap.Differential (chartExpressions cell) ((maps cell).eval ⟨point.re, point.im⟩)
      (chartAdmitted cell point inside)
  /-- The original outer chart third-derivative tables. -/
  third : ∀ cell, RationalMap.ThirdDerivatives (chartExpressions cell)
  /-- The original third-jet value caches over those same retained differentials. -/
  thirdValues : ∀ cell (point : Canonical) (inside : (boxes cell).Contains point),
    (third cell).Values (chartData cell point inside)
  /-- The original native metrics are admitted at their actual region points. -/
  cellAdmitted : ∀ cell (point : Canonical), (boxes cell).Contains point →
    (metrics cell).Admitted ((maps cell).eval ⟨point.re, point.im⟩)
  /-- The retained original native curvature values. -/
  cellValues : ∀ cell (point : Canonical) (inside : (boxes cell).Contains point),
    Metric.Curvature.Values (connections cell) ((maps cell).eval ⟨point.re, point.im⟩)
      (cellAdmitted cell point inside)
  /-- The original physical metrics are admitted at the actual retained chart images. -/
  physicalAdmitted : ∀ cell (point : Canonical) (inside : (boxes cell).Contains point),
    (physicalMetrics cell).Admitted (chartData cell point inside).image
  /-- The retained original physical curvature values. -/
  physicalValues : ∀ cell (point : Canonical) (inside : (boxes cell).Contains point),
    Metric.Curvature.Values (physicalConnections cell) (chartData cell point inside).image
      (physicalAdmitted cell point inside)
  /-- The retained original local curvature values on the literal pullback owners. -/
  localValues : ∀ cell (point : Canonical) (inside : (boxes cell).Contains point),
    Metric.Curvature.Values (localConnections cell) ((maps cell).eval ⟨point.re, point.im⟩)
      ((pullbacks cell).source_admitted (chartData cell point inside) (physicalAdmitted cell point inside))
  /-- The original cell density denominators are nonzero at actual region points. -/
  cellDefined : ∀ cell (point : Canonical), (boxes cell).Contains point →
    (densities cell).Defined (Point.environment ((maps cell).eval ⟨point.re, point.im⟩))
  /-- The original local density denominators are nonzero at those same points. -/
  localDefined : ∀ cell (point : Canonical), (boxes cell).Contains point →
    (localDensities cell).Defined (Point.environment ((maps cell).eval ⟨point.re, point.im⟩))
  /-- The original physical density denominators are nonzero at actual chart images. -/
  physicalDefined : ∀ cell (point : Canonical) (inside : (boxes cell).Contains point),
    (physicalDensities cell).Defined (Point.environment (chartData cell point inside).image)
  /-- The original cell density readings are genuinely positive on the actual box domain. -/
  cellPositive : ∀ cell (point : Canonical), (boxes cell).Contains point →
    0 < (densities cell).eval (Point.environment ((maps cell).eval ⟨point.re, point.im⟩))
  /-- The original local density readings are genuinely positive on that same domain. -/
  localPositive : ∀ cell (point : Canonical), (boxes cell).Contains point →
    0 < (localDensities cell).eval (Point.environment ((maps cell).eval ⟨point.re, point.im⟩))
  /-- The original physical density readings are genuinely positive at actual chart images. -/
  physicalPositive : ∀ cell (point : Canonical) (inside : (boxes cell).Contains point),
    0 < (physicalDensities cell).eval (Point.environment (chartData cell point inside).image)
  /-- The original forward composite region maps in the physical charts. -/
  composites : Fin count → RationalMap
  /-- The original first and second banks of those same composites. -/
  compositeExpressions : ∀ cell, RationalMap.Expressions (composites cell)
  /-- The same composites are defined on the whole original closed box. -/
  compositeDefined : ∀ cell (point : Canonical), (boxes cell).Contains point →
    (composites cell).Defined ⟨point.re, point.im⟩
  /-- The original composite maps read the genuine retained chart images. -/
  compositeImage : ∀ cell (point : Canonical) (inside : (boxes cell).Contains point),
    (composites cell).eval ⟨point.re, point.im⟩ = (chartData cell point inside).image
  /-- The whole original composite Jacobian is the true chart-times-region Jacobian product. -/
  compositeJacobian : ∀ cell (point : Canonical) (inside : (boxes cell).Contains point),
    Matrix2.RationalFunctions.eval (Point.environment ⟨point.re, point.im⟩) (compositeExpressions cell).jacobian =
      Matrix2.mul (chartData cell point inside).jacobian
        (Matrix2.RationalFunctions.eval (Point.environment ⟨point.re, point.im⟩) (expressions cell).jacobian)
  /-- The retained signed orientation of each actual chart. -/
  orientation : Fin count → Rational
  /-- Each original orientation is a true signed unit. -/
  orientationSquare : ∀ cell, orientation cell * orientation cell = 1
  /-- The signed actual chart determinant is genuinely positive. -/
  orientationPositive : ∀ cell (point : Canonical) (inside : (boxes cell).Contains point),
    0 < orientation cell * (chartData cell point inside).factor

namespace ChartArea

/-- The actual pullback admits the same original region point without a global density extension. -/
theorem localAdmitted (view : ChartArea input) (cell : Fin count)
    (point : Canonical) (inside : (boxes cell).Contains point) :
    (view.pullbacks cell).source.Admitted ((maps cell).eval ⟨point.re, point.im⟩) :=
  (view.pullbacks cell).source_admitted (view.chartData cell point inside) (view.physicalAdmitted cell point inside)

/-- The original native-side programme admits the same side in the actual chart-pullback metric.

The original mapped-side geometry selects a genuine point of the retained
parameter box. The native and pullback metric identities, their retained
connection jets and their positive density witnesses identify the two
coefficient readings without replacing the programme, curve or metric owners.
-/
theorem side_admitted (view : ChartArea input) (cell : Fin count) (side : Fin 4)
    {curve : RationalCurve} (differential : curve.Differential)
    (geometry : TransportGeometry (boxes := boxes) (maps := maps) (expressions := expressions)
      cell side differential)
    (admitted : ((programs.get cell).get side).Admits
      (RationalForm.coefficient (scaled cell).forms curve differential)) :
    ((programs.get cell).get side).Admits
      (RationalForm.coefficient (view.localScaled cell).forms curve differential) := by
  apply admitted.congr
  intro time lower upper
  obtain ⟨point, velocity, _, onSide, _, curvePoint, _⟩ := geometry time lower upper
  let original : Canonical := ⟨point.x, point.y⟩
  have inside : (boxes cell).Contains original := by
    change (boxes cell).Contains (⟨point.x, point.y⟩ : Canonical)
    rewrite [onSide]
    exact Box.contains_line (Corners.sideStart_inside (boxes cell) side) (Corners.sideFinish_inside (boxes cell) side)
      ⟨lower, upper⟩
  have values := Scaled.value_eq_of_identities (view.cellValues cell original inside).differential
    (view.localValues cell original inside).differential (scaled cell) (view.localScaled cell)
    (view.xx cell) (view.xy cell) (view.yy cell) (view.cellDefined cell original inside)
    (view.localDefined cell original inside) (view.cellPositive cell original inside)
    (view.localPositive cell original inside)
    ⟨(differential.tangent time).re, (differential.tangent time).im⟩
  dsimp only [RationalForm.coefficient]
  rewrite [curvePoint]
  exact congrArg (fun reading : Rational => (⟨reading, 0⟩ : Canonical)) values

/-- The original local source-bank type retains each actual original cell parameter. -/
abbrev Source (view : ChartArea input) :=
  Scaled.Sources view.localScaled boxes horizontal vertical maps expressions
    families curlScales areas programs

/-- Genuine native metric identities retain the original bank under its actual chart-pullback owners. -/
def sources (view : ChartArea input) : view.Source :=
  Scaled.Sources.of_metric_identities view.localScaled view.xx view.xy view.yy
    view.cellAdmitted view.localAdmitted view.cellValues view.localValues
    view.cellDefined view.localDefined view.cellPositive view.localPositive input

/-- Chart interpretation preserves the complete original programme/source comparison bank. -/
theorem sources_bank (view : ChartArea input) : view.sources.bank = input.bank :=
  Scaled.Sources.of_metric_identities_bank view.localScaled view.xx view.xy view.yy
    view.cellAdmitted view.localAdmitted view.cellValues view.localValues
    view.cellDefined view.localDefined view.cellPositive view.localPositive input

/-- Actual chart-after-region jets interpret the same cached programme in its retained physical curvature chain.

Only the outer chart differential is invertible. The original region's
Jacobian may vanish; its true full product is retained in the physical
composite. Original programmes, families, samples, scales and signs remain
unchanged, and no integral equality or multiplicity is assumed.
-/
theorem integrates_ofSources (view : ChartArea input) (retained : view.Source) (cell : Fin count) :
    Family.Integrates (families cell)
      (fun point => -(view.orientation cell) * (view.physicalScaled cell).curvatureCoefficient.eval
        (Point.environment ((view.composites cell).eval ⟨point.re, point.im⟩)) *
          (view.compositeExpressions cell).determinant.eval
            (fun component => if component.val = 0 then point.re else point.im))
      (curlScales cell) (areas.get cell) :=
  Scaled.Sources.integrates_chart
    (physicalScaled := view.physicalScaled) (chartPartials := view.chartExpressions) (pullbacks := view.pullbacks)
    (localScaled := view.localScaled) (regionPartials := expressions)
    (compositePartials := view.compositeExpressions) (regionDefined := view.regionDefined)
    (chartAdmitted := view.chartAdmitted) (chartData := view.chartData)
    (compositeDefined := view.compositeDefined) (compositeImage := view.compositeImage)
    (compositeJacobian := view.compositeJacobian) (third := view.third) (thirdValues := view.thirdValues)
    (physicalAdmitted := view.physicalAdmitted) (physicalValues := view.physicalValues)
    (localValues := view.localValues) (physicalDefined := view.physicalDefined) (localDefined := view.localDefined)
    (physicalPositive := view.physicalPositive) (localPositive := view.localPositive)
    (orientation := view.orientation) (orientationSquare := view.orientationSquare)
    (orientationPositive := view.orientationPositive) retained cell

/-- A genuine positive parameter map gives the same original area programme its physical face-unit meaning.

Both original metric and curvature chains are read at the same true chart
image. Their actual identities and density domains derive the coefficient
scaling. The existing scalar family/programme view retains every old
stage and request payment, with squared residual scaling; the chart sign
and whole composite Jacobian remain unchanged, including collapsed samples.
The conclusion concerns the scalar view; it does not identify the original
unweighted source whole with a weighted physical total.
-/
theorem integrates_units_ofSources (view : ChartArea input) (retained : view.Source) (cell : Fin count)
    {unitParameter : Rational} {unitMetric : Metric.Field} {unitPartials : Metric.Field.Expressions unitMetric}
    {unitConnections : Metric.Connection.Expressions unitMetric unitPartials}
    {unitCurvature : Metric.Curvature.Expressions unitConnections} {unitDensity : RationalFunction 2}
    {unitFactor : DeterminantFactor.Factorization unitMetric unitParameter unitDensity}
    (unitScaled : Scaled unitCurvature unitFactor)
    (change : Pair.ParameterMap Rational (frameParameters cell) unitParameter) (positive : 0 < change.factor)
    (xx : (view.physicalMetrics cell).xx.Identity unitMetric.xx)
    (xy : (view.physicalMetrics cell).xy.Identity unitMetric.xy)
    (yy : (view.physicalMetrics cell).yy.Identity unitMetric.yy)
    (unitAdmitted : (point : Canonical) → (inside : (boxes cell).Contains point) →
      unitMetric.Admitted (view.chartData cell point inside).image)
    (unitValues : (point : Canonical) → (inside : (boxes cell).Contains point) →
      Metric.Curvature.Values unitConnections (view.chartData cell point inside).image (unitAdmitted point inside))
    (unitDefined : ∀ (point : Canonical) (inside : (boxes cell).Contains point),
      unitDensity.Defined (Point.environment (view.chartData cell point inside).image))
    (unitPositive : ∀ (point : Canonical) (inside : (boxes cell).Contains point),
      0 < unitDensity.eval (Point.environment (view.chartData cell point inside).image))
    (factor : Canonical) (factorOriginal : factor = ⟨change.factor, 0⟩) :
    Family.Integrates ((families cell).scale change.factor positive.ne')
      (fun point => -(view.orientation cell) * unitScaled.curvatureCoefficient.eval
        (Point.environment ((view.composites cell).eval ⟨point.re, point.im⟩)) *
          (view.compositeExpressions cell).determinant.eval
            (fun component => if component.val = 0 then point.re else point.im))
      (change.factor * change.factor * curlScales cell) ((areas.get cell).scale factor) := by
  have original := (view.integrates_ofSources retained cell).scale change.factor positive.ne'
  have interpreted : Family.Integrates ((families cell).scale change.factor positive.ne')
      (fun point => -(view.orientation cell) * unitScaled.curvatureCoefficient.eval
        (Point.environment ((view.composites cell).eval ⟨point.re, point.im⟩)) *
          (view.compositeExpressions cell).determinant.eval
            (fun component => if component.val = 0 then point.re else point.im))
      (change.factor * change.factor * curlScales cell)
      ((areas.get cell).scale (⟨change.factor, 0⟩ : Canonical)) := by
    refine ⟨original.nonnegative, original.scale_le, original.sample, ?_⟩
    intro stage point inside
    have actual := (view.physicalScaled cell).curvature_scale_of_identities unitScaled
      change.factor positive change.parameter_eq (view.physicalValues cell point inside).curvature
      (unitValues point inside).curvature xx xy yy (view.physicalDefined cell point inside)
      (unitDefined point inside) (view.physicalPositive cell point inside) (unitPositive point inside)
    have coefficient : unitScaled.curvatureCoefficient.eval
        (Point.environment ((view.composites cell).eval ⟨point.re, point.im⟩)) =
          change.factor * (view.physicalScaled cell).curvatureCoefficient.eval
            (Point.environment ((view.composites cell).eval ⟨point.re, point.im⟩)) := by
      rewrite [view.compositeImage cell point inside]
      exact actual
    have signed : -(view.orientation cell) * unitScaled.curvatureCoefficient.eval
        (Point.environment ((view.composites cell).eval ⟨point.re, point.im⟩)) *
          (view.compositeExpressions cell).determinant.eval
            (fun component => if component.val = 0 then point.re else point.im) =
        change.factor * (-(view.orientation cell) * (view.physicalScaled cell).curvatureCoefficient.eval
          (Point.environment ((view.composites cell).eval ⟨point.re, point.im⟩)) *
            (view.compositeExpressions cell).determinant.eval
              (fun component => if component.val = 0 then point.re else point.im)) := by
      rewrite [coefficient]
      ring1
    rewrite [signed]
    exact original.residual stage point inside
  rewrite [factorOriginal]
  exact interpreted

/-- The retained composite first bank reads the product of its actual chart and native-region determinants.

Both original map domains are retained, including collapsed parameter
boundaries. No inverse for the region Jacobian is required.
-/
theorem composite_determinant (view : ChartArea input) (cell : Fin count) (point : Canonical)
    (inside : (boxes cell).Contains point) :
    (view.compositeExpressions cell).determinant.eval (Point.environment ⟨point.re, point.im⟩) =
      (view.chartData cell point inside).factor * (expressions cell).determinant.eval
        (Point.environment ⟨point.re, point.im⟩) := by
  calc
    _ = (Matrix2.RationalFunctions.eval (Point.environment ⟨point.re, point.im⟩)
        (view.compositeExpressions cell).jacobian).determinant :=
      (view.compositeExpressions cell).determinant_eval _ (view.compositeDefined cell point inside)
    _ = ((view.chartData cell point inside).jacobian.mul
        (Matrix2.RationalFunctions.eval (Point.environment ⟨point.re, point.im⟩)
          (expressions cell).jacobian)).determinant :=
      congrArg Matrix2.determinant (view.compositeJacobian cell point inside)
    _ = (view.chartData cell point inside).jacobian.determinant *
        (Matrix2.RationalFunctions.eval (Point.environment ⟨point.re, point.im⟩)
          (expressions cell).jacobian).determinant := Matrix2.determinant_mul _ _
    _ = _ := congrArg₂ (fun first last : Rational => first * last)
      (view.chartData cell point inside).factor_eq.symm
      ((expressions cell).determinant_eval _ (view.regionDefined cell point inside)).symm

/-- A genuine orientation-compatible native determinant makes the actual composite Jacobian positive.

The original chart sign is retained. Its square-one certificate combines
its signed chart determinant with the signed region determinant. Positivity
is needed only at the queried parameter; collapsed boundaries stay intact.
-/
theorem composite_positive (view : ChartArea input) (cell : Fin count) (point : Canonical)
    (inside : (boxes cell).Contains point)
    (regionPositive : 0 < view.orientation cell * (expressions cell).determinant.eval
      (Point.environment ⟨point.re, point.im⟩)) :
    0 < (view.compositeExpressions cell).determinant.eval (Point.environment ⟨point.re, point.im⟩) := by
  have paid := Arithmetic.mul_pos_direct
    (view.orientationPositive cell point inside) regionPositive
  have product (orientation first last : Rational) (square : orientation * orientation = 1) :
      (orientation * first) * (orientation * last) = first * last := by
    calc
      _ = (orientation * orientation) * (first * last) := by ring1
      _ = _ := by rewrite [square]; ring1
  rewrite [product _ _ _ (view.orientationSquare cell)] at paid
  exact Eq.mpr (congrArg (fun value : Rational => 0 < value) (view.composite_determinant cell point inside)) paid

open Purelib.Geometry.Rational.Affine

/-- Transport the same chart and physical curvature caches between equal original points. -/
private def transportChartData {chart : RationalMap} (expressions : RationalMap.Expressions chart)
    {first last : Point Rational} (same : first = last) (admitted : expressions.Admitted last)
    (data : RationalMap.Differential expressions last admitted) (metric : Metric.Field)
    (partials : Metric.Field.Expressions metric) (connections : Metric.Connection.Expressions metric partials)
    (physicalAdmitted : metric.Admitted data.image)
    (values : Metric.Curvature.Values connections data.image physicalAdmitted) :
    PSigma fun result : expressions.Admitted first =>
      PSigma fun actual : RationalMap.Differential expressions first result =>
      PSigma fun physical : metric.Admitted actual.image =>
      {retained : Metric.Curvature.Values connections actual.image physical //
        HEq actual data ∧ HEq retained values} := by
  cases same
  exact ⟨admitted, data, physicalAdmitted, ⟨values, HEq.rfl, HEq.rfl⟩⟩

/-- The actual chart jet at a native side point retains the original chart data.

The genuine original side denominator and geometry identify the native curve point with the retained
box-side region image. The chart differential and complete physical curvature chain are transported from the
same caches.
-/
def sideChartData (view : ChartArea input) (cell : Fin count) (side : Fin 4) {curve : RationalCurve}
    (prepared : Prepared curve 0 1)
    (geometry : TransportGeometry (boxes := boxes) (maps := maps) (expressions := expressions)
      cell side prepared.differential)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) (sourceDefined : curve.denominatorAt time ≠ 0) :
    let point := line (Corners.sideStart (boxes cell) side)
      (Corners.sideFinish (boxes cell) side - Corners.sideStart (boxes cell) side) time
    let inside : (boxes cell).Contains point := Box.contains_line
      (Corners.sideStart_inside (boxes cell) side) (Corners.sideFinish_inside (boxes cell) side) ⟨lower, upper⟩
    PSigma fun admitted : (view.chartExpressions cell).Admitted (prepared.chartPoint time) =>
      PSigma fun data : RationalMap.Differential (view.chartExpressions cell)
        (prepared.chartPoint time) admitted =>
      PSigma fun physical : (view.physicalMetrics cell).Admitted data.image =>
      {values : Metric.Curvature.Values (view.physicalConnections cell) data.image physical //
        HEq data (view.chartData cell point inside) ∧ HEq values (view.physicalValues cell point inside)} := by
  let point := line (Corners.sideStart (boxes cell) side)
    (Corners.sideFinish (boxes cell) side - Corners.sideStart (boxes cell) side) time
  let inside : (boxes cell).Contains point := Box.contains_line
    (Corners.sideStart_inside (boxes cell) side) (Corners.sideFinish_inside (boxes cell) side) ⟨lower, upper⟩
  have coordinatePoint := prepared.rationalMap_eval 0 (⟨time, 0⟩ : Point Rational) sourceDefined
  rw [Point.environment_zero] at coordinatePoint
  have sourcePoint : prepared.chartPoint time = (maps cell).eval ⟨point.re, point.im⟩ := coordinatePoint.symm.trans
    (TransportGeometry.base_eval prepared cell side geometry time lower upper sourceDefined)
  exact transportChartData (view.chartExpressions cell) sourcePoint
    (view.chartAdmitted cell point inside) (view.chartData cell point inside) (view.physicalMetrics cell)
    (view.physicalPartials cell) (view.physicalConnections cell) (view.physicalAdmitted cell point inside)
    (view.physicalValues cell point inside)

/-- Transport the existing local chain and pointwise density evidence through the same chart jet. -/
private def transportLocal {metric : Metric.Field} {map : RationalMap}
    {expressions : RationalMap.Expressions map} (pullback : Metric.Field.Pullback metric expressions)
    {localPartials : Metric.Field.Expressions pullback.source}
    (localConnections : Metric.Connection.Expressions pullback.source localPartials)
    (localDensity physicalDensity : RationalFunction 2) (orientation : Rational)
    {first last : Point Rational} (same : first = last)
    {firstAdmitted : expressions.Admitted first} {lastAdmitted : expressions.Admitted last}
    (firstChart : RationalMap.Differential expressions first firstAdmitted)
    (lastChart : RationalMap.Differential expressions last lastAdmitted) (sameChart : HEq firstChart lastChart)
    (firstPhysical : metric.Admitted firstChart.image) (lastPhysical : metric.Admitted lastChart.image)
    (old : Metric.Curvature.Values localConnections last (pullback.source_admitted lastChart lastPhysical))
    (localDefined : localDensity.Defined (Point.environment last))
    (localPositive : 0 < localDensity.eval (Point.environment last))
    (physicalDefined : physicalDensity.Defined (Point.environment lastChart.image))
    (physicalPositive : 0 < physicalDensity.eval (Point.environment lastChart.image))
    (orientationPositive : 0 < orientation * lastChart.factor) :
    {values : Metric.Curvature.Values localConnections first (pullback.source_admitted firstChart firstPhysical) //
      HEq values old ∧ localDensity.Defined (Point.environment first) ∧
      0 < localDensity.eval (Point.environment first) ∧
      physicalDensity.Defined (Point.environment firstChart.image) ∧
      0 < physicalDensity.eval (Point.environment firstChart.image) ∧ 0 < orientation * firstChart.factor} := by
  cases same
  have chartEq : firstChart = lastChart := eq_of_heq sameChart
  cases chartEq
  exact ⟨old, HEq.rfl, localDefined, localPositive, physicalDefined, physicalPositive, orientationPositive⟩

/-- Adopt the original local curvature chain at the exact retained side-chart jet.

The supplied side-chart result includes its original physical chain. The local
chain and density and orientation evidence are transported from the same actual closed-box side point.
-/
def sideLocalValues (view : ChartArea input) (cell : Fin count) (side : Fin 4) {curve : RationalCurve}
    (prepared : Prepared curve 0 1)
    (geometry : TransportGeometry (boxes := boxes) (maps := maps) (expressions := expressions)
      cell side prepared.differential)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) (sourceDefined : curve.denominatorAt time ≠ 0)
    (retained : PSigma fun admitted : (view.chartExpressions cell).Admitted (prepared.chartPoint time) =>
      PSigma fun data : RationalMap.Differential (view.chartExpressions cell) (prepared.chartPoint time) admitted =>
      PSigma fun physical : (view.physicalMetrics cell).Admitted data.image =>
      {values : Metric.Curvature.Values (view.physicalConnections cell) data.image physical //
        let point := line (Corners.sideStart (boxes cell) side)
          (Corners.sideFinish (boxes cell) side - Corners.sideStart (boxes cell) side) time
        let inside : (boxes cell).Contains point := Box.contains_line
          (Corners.sideStart_inside (boxes cell) side) (Corners.sideFinish_inside (boxes cell) side) ⟨lower, upper⟩
        HEq data (view.chartData cell point inside) ∧ HEq values (view.physicalValues cell point inside)})
    :
    let point := line (Corners.sideStart (boxes cell) side)
      (Corners.sideFinish (boxes cell) side - Corners.sideStart (boxes cell) side) time
    let inside : (boxes cell).Contains point := Box.contains_line
      (Corners.sideStart_inside (boxes cell) side) (Corners.sideFinish_inside (boxes cell) side) ⟨lower, upper⟩
    {values : Metric.Curvature.Values (view.localConnections cell) (prepared.chartPoint time)
      ((view.pullbacks cell).source_admitted retained.2.1 retained.2.2.1) //
      HEq values (view.localValues cell point inside) ∧
      (view.localDensities cell).Defined (Point.environment (prepared.chartPoint time)) ∧
      0 < (view.localDensities cell).eval (Point.environment (prepared.chartPoint time)) ∧
      (view.physicalDensities cell).Defined (Point.environment retained.2.1.image) ∧
      0 < (view.physicalDensities cell).eval (Point.environment retained.2.1.image) ∧
      0 < view.orientation cell * retained.2.1.factor} := by
  let point := line (Corners.sideStart (boxes cell) side)
    (Corners.sideFinish (boxes cell) side - Corners.sideStart (boxes cell) side) time
  let inside : (boxes cell).Contains point := Box.contains_line
    (Corners.sideStart_inside (boxes cell) side) (Corners.sideFinish_inside (boxes cell) side) ⟨lower, upper⟩
  have coordinatePoint := prepared.rationalMap_eval 0 (⟨time, 0⟩ : Point Rational) sourceDefined
  rw [Point.environment_zero] at coordinatePoint
  have sourcePoint : prepared.chartPoint time = (maps cell).eval ⟨point.re, point.im⟩ := coordinatePoint.symm.trans
    (TransportGeometry.base_eval prepared cell side geometry time lower upper sourceDefined)
  exact transportLocal (view.pullbacks cell) (view.localConnections cell) (view.localDensities cell)
    (view.physicalDensities cell) (view.orientation cell) sourcePoint retained.2.1 (view.chartData cell point inside)
    retained.2.2.2.property.1 retained.2.2.1 (view.physicalAdmitted cell point inside)
    (view.localValues cell point inside) (view.localDefined cell point inside) (view.localPositive cell point inside)
    (view.physicalDefined cell point inside) (view.physicalPositive cell point inside)
    (view.orientationPositive cell point inside)

/-- Construct a pointwise physical frame from the original side chart and numeric values.

The same chart, physical and local curvature chains remain operands. The density domain and positivity are
required only at the supplied chart image and no original numeric curvature cache is rebuilt.
-/
def sideFrame (view : ChartArea input) (cell : Fin count) {point : Point Rational}
    {chartAdmitted : (view.chartExpressions cell).Admitted point}
    (chart : RationalMap.Differential (view.chartExpressions cell) point chartAdmitted)
    (physical : (view.physicalMetrics cell).Admitted chart.image)
    (physicalValues : Metric.Curvature.Values (view.physicalConnections cell) chart.image physical)
    (localValues : Metric.Curvature.Values (view.localConnections cell) point
      ((view.pullbacks cell).source_admitted chart physical))
    (defined : (view.physicalDensities cell).Defined (Point.environment chart.image))
    (positive : 0 < (view.physicalDensities cell).eval (Point.environment chart.image)) :
    {saved : RationalMap.Differential (view.chartExpressions cell) point chartAdmitted // saved = chart} ×
    {saved : Metric.Curvature.Values (view.physicalConnections cell) chart.image physical // saved = physicalValues} ×
    {saved : Metric.Curvature.Values (view.localConnections cell) point
      ((view.pullbacks cell).source_admitted chart physical) // saved = localValues} ×
    (change : Pair.ParameterMap Rational physicalValues.data.form.determinant
      (frameParameters cell)) ×
    {_frame : Metric.Gram.Frame physicalValues.data.form change (⟨1, 0⟩ : Point Rational) //
      change.factor = (view.physicalDensities cell).eval (Point.environment chart.image)} := by
  let domain : Point Rational → Prop := fun candidate => candidate = chart.image
  have on : DeterminantFactor.On (view.physicalMetrics cell) (frameParameters cell)
      (view.physicalDensities cell) domain :=
    DeterminantFactor.On.ofIdentity (view.physicalFactors cell).parameter_positive
      (fun candidate same _ => same.symm ▸ defined) (fun candidate same _ => same.symm ▸ positive)
      (view.physicalFactors cell).identity
  let change := on.parameterMap physicalValues.data rfl
  have factorOriginal := on.parameterMap_factor physicalValues.data rfl
  let frame := on.frameOfMap physicalValues.data rfl change factorOriginal
  exact ⟨⟨chart, rfl⟩, ⟨physicalValues, rfl⟩, ⟨localValues, rfl⟩, change, ⟨frame, factorOriginal⟩⟩

/-- Adopt an actual image composition and certify both original and image curve domains.

The original side preparation, supplied chart composition and chart view
remain the same values. The side denominator exclusion is genuine input;
the image denominator follows from the retained chart domain and geometry.
An absent composition may be supplied by `Prepared.Composition.prepare`.
-/
def imageSide (view : ChartArea input) (cell : Fin count) (side : Fin 4) {curve : RationalCurve}
    (prepared : Prepared curve 0 1)
    (geometry : TransportGeometry (boxes := boxes) (maps := maps) (expressions := expressions)
      cell side prepared.differential)
    (sourceDefined : ∀ time, 0 ≤ time → time ≤ 1 → curve.denominatorAt time ≠ 0)
    (value : prepared.Composition (view.charts cell)) :
    {image : prepared.Composition (view.charts cell) // image = value ∧
      ∀ time, 0 ≤ time → time ≤ 1 → curve.denominatorAt time ≠ 0 ∧
        image.target.curve.denominatorAt time ≠ 0} := by
  refine ⟨value, rfl, ?_⟩
  intro time lower upper
  let point := line (Corners.sideStart (boxes cell) side)
    (Corners.sideFinish (boxes cell) side - Corners.sideStart (boxes cell) side) time
  have inside : (boxes cell).Contains point := Box.contains_line
    (Corners.sideStart_inside (boxes cell) side) (Corners.sideFinish_inside (boxes cell) side) ⟨lower, upper⟩
  have coordinatePoint := prepared.rationalMap_eval 0 (⟨time, 0⟩ : Point Rational)
    (sourceDefined time lower upper)
  rw [Point.environment_zero] at coordinatePoint
  have sourcePoint : prepared.chartPoint time = (maps cell).eval ⟨point.re, point.im⟩ := coordinatePoint.symm.trans
    (TransportGeometry.base_eval prepared cell side geometry time lower upper (sourceDefined time lower upper))
  have chartDefined : (view.charts cell).Defined (prepared.chartPoint time) :=
    Eq.mpr (congrArg (view.charts cell).Defined sourcePoint) (view.chartAdmitted cell point inside).1
  exact ⟨sourceDefined time lower upper, value.defined time (sourceDefined time lower upper) chartDefined⟩

/-- The retained image curve has the same point and tangent as the original chart's retained numeric jet.

The first-bank witnesses belong to the supplied composition's original
coordinate and target maps. The chart differential is the original cached
chartData at the actual deterministic side sample, without reconstruction.
-/
theorem imageSide_readback (view : ChartArea input) (cell : Fin count) (side : Fin 4) {curve : RationalCurve}
    (prepared : Prepared curve 0 1)
    (geometry : TransportGeometry (boxes := boxes) (maps := maps) (expressions := expressions)
      cell side prepared.differential)
    (value : prepared.Composition (view.charts cell))
    (sourceFirst : RationalMap.FirstDerivatives)
    (sourceEquations : RationalMap.FirstDerivatives.Equations value.coordinates.val sourceFirst)
    (targetFirst : RationalMap.FirstDerivatives)
    (targetEquations : RationalMap.FirstDerivatives.Equations value.actual.1 targetFirst)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) (sourceDefined : curve.denominatorAt time ≠ 0) :
    let point := line (Corners.sideStart (boxes cell) side)
      (Corners.sideFinish (boxes cell) side - Corners.sideStart (boxes cell) side) time
    let inside : (boxes cell).Contains point := Box.contains_line
      (Corners.sideStart_inside (boxes cell) side) (Corners.sideFinish_inside (boxes cell) side) ⟨lower, upper⟩
    let data := view.chartData cell point inside
    (⟨(value.target.curve.point time).re, (value.target.curve.point time).im⟩ : Point Rational) = data.image ∧
      (⟨(value.differential.tangent time).re, (value.differential.tangent time).im⟩ : Point Rational) =
        Point.Vector.transform data.jacobian (prepared.chartTangent time) := by
  let point := line (Corners.sideStart (boxes cell) side)
    (Corners.sideFinish (boxes cell) side - Corners.sideStart (boxes cell) side) time
  let inside : (boxes cell).Contains point := Box.contains_line
    (Corners.sideStart_inside (boxes cell) side) (Corners.sideFinish_inside (boxes cell) side) ⟨lower, upper⟩
  let data := view.chartData cell point inside
  have coordinatePoint := prepared.rationalMap_eval 0 (⟨time, 0⟩ : Point Rational) sourceDefined
  rw [Point.environment_zero] at coordinatePoint
  have sourcePoint : prepared.chartPoint time = (maps cell).eval ⟨point.re, point.im⟩ := coordinatePoint.symm.trans
    (TransportGeometry.base_eval prepared cell side geometry time lower upper sourceDefined)
  have chartDefined : (view.charts cell).Defined (prepared.chartPoint time) :=
    Eq.mpr (congrArg (view.charts cell).Defined sourcePoint) (view.chartAdmitted cell point inside).1
  have pointReading := value.target.point time (value.result_defined time sourceDefined chartDefined)
  rw [value.result_eval time sourceDefined chartDefined, sourcePoint, ← data.image_eq] at pointReading
  refine ⟨Point.ext (congrArg Canonical.re pointReading) (congrArg Canonical.im pointReading), ?_⟩
  exact value.tangent_at (view.chartExpressions cell) data sourceFirst sourceEquations targetFirst
    targetEquations time sourceDefined sourcePoint

/-- Equal retained chart jets have the same image and Jacobian readings. -/
private theorem chartData_readings {chart : RationalMap} {expressions : RationalMap.Expressions chart}
    {first last : Point Rational} {firstAdmitted : expressions.Admitted first}
    {lastAdmitted : expressions.Admitted last}
    {firstData : RationalMap.Differential expressions first firstAdmitted}
    {lastData : RationalMap.Differential expressions last lastAdmitted} (pointSame : first = last)
    (same : HEq firstData lastData) :
    firstData.image = lastData.image ∧ firstData.jacobian = lastData.jacobian := by
  cases pointSame
  have original : firstData = lastData := eq_of_heq same
  cases original
  exact ⟨rfl, rfl⟩

/-- The actual image point and tangent read through the transported original chart jet.

The side preparation, image composition and the chart and physical cache supplied by `sideChartData`
remain the original owners. Both sides of the point and velocity relation use the same retained jet.
-/
theorem imageSide_sideChartData (view : ChartArea input) (cell : Fin count) (side : Fin 4) {curve : RationalCurve}
    (prepared : Prepared curve 0 1)
    (geometry : TransportGeometry (boxes := boxes) (maps := maps) (expressions := expressions)
      cell side prepared.differential)
    (value : prepared.Composition (view.charts cell))
    (sourceFirst : RationalMap.FirstDerivatives)
    (sourceEquations : RationalMap.FirstDerivatives.Equations value.coordinates.val sourceFirst)
    (targetFirst : RationalMap.FirstDerivatives)
    (targetEquations : RationalMap.FirstDerivatives.Equations value.actual.1 targetFirst)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) (sourceDefined : curve.denominatorAt time ≠ 0) :
    let retained := view.sideChartData cell side prepared geometry time lower upper sourceDefined
    let data := retained.2.1
    (⟨(value.target.curve.point time).re, (value.target.curve.point time).im⟩ : Point Rational) = data.image ∧
      (⟨(value.differential.tangent time).re, (value.differential.tangent time).im⟩ : Point Rational) =
        Point.Vector.transform data.jacobian (prepared.chartTangent time) := by
  let retained := view.sideChartData cell side prepared geometry time lower upper sourceDefined
  let point := line (Corners.sideStart (boxes cell) side)
    (Corners.sideFinish (boxes cell) side - Corners.sideStart (boxes cell) side) time
  have coordinatePoint := prepared.rationalMap_eval 0 (⟨time, 0⟩ : Point Rational) sourceDefined
  rw [Point.environment_zero] at coordinatePoint
  have sourcePoint : prepared.chartPoint time = (maps cell).eval ⟨point.re, point.im⟩ := coordinatePoint.symm.trans
    (TransportGeometry.base_eval prepared cell side geometry time lower upper sourceDefined)
  have same := chartData_readings sourcePoint retained.2.2.2.property.1
  have actual := view.imageSide_readback cell side prepared geometry value sourceFirst sourceEquations targetFirst
    targetEquations time lower upper sourceDefined
  exact ⟨actual.1.trans same.1.symm, actual.2.trans (congrArg (fun jacobian =>
    Point.Vector.transform jacobian (prepared.chartTangent time)) same.2.symm)⟩

end ChartArea

end Purelib.Geometry.Plane.Metric.Connection.Scaled.Sources

end
