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

namespace SameChartArea

set_option genInjectivity false in
/-- Rational coefficient identities linking one cell metric to the face metric in the same chart. -/
structure MetricIdentities (first last : Metric.Field) : Prop where
  /-- The original first metric coefficients agree as rational expressions in the same chart. -/
  xx : first.xx.Identity last.xx
  /-- The original mixed metric coefficients agree as rational expressions in the same chart. -/
  xy : first.xy.Identity last.xy
  /-- The original last metric coefficients agree as rational expressions in the same chart. -/
  yy : first.yy.Identity last.yy

set_option genInjectivity false in
/-- Pointwise region domain, metric admissions and retained curvature value caches at one box point. -/
structure PointJets {cellMetric : Metric.Field} {cellPartials : Metric.Field.Expressions cellMetric}
    (cellConnection : Metric.Connection.Expressions cellMetric cellPartials)
    {targetMetric : Metric.Field} {targetPartials : Metric.Field.Expressions targetMetric}
    (targetConnection : Metric.Connection.Expressions targetMetric targetPartials)
    (region : RationalMap) (point : Canonical) where
  /-- The original region map is defined at this box point, including collapsed boundaries. -/
  regionDefined : region.Defined ⟨point.re, point.im⟩
  /-- The original cell metric is admitted at the actual region point. -/
  cellAdmitted : cellMetric.Admitted (region.eval ⟨point.re, point.im⟩)
  /-- The original face metric is admitted at that same actual region point. -/
  faceAdmitted : targetMetric.Admitted (region.eval ⟨point.re, point.im⟩)
  /-- Both cell derivatives and curvature retain their complete original value cache at that same point. -/
  cellValues : Metric.Curvature.Values cellConnection (region.eval ⟨point.re, point.im⟩) cellAdmitted
  /-- Both face derivatives and curvature retain their complete original value cache at that same point. -/
  faceValues : Metric.Curvature.Values targetConnection (region.eval ⟨point.re, point.im⟩) faceAdmitted

set_option genInjectivity false in
/-- Pointwise cell and face density-domain and positivity witnesses at one mapped region point. -/
structure PointDensities (cellDensity targetDensity : RationalFunction 2) (point : Point Rational) : Prop where
  /-- The original cell density denominator is genuinely nonzero at the actual region point. -/
  cellDefined : cellDensity.Defined (Point.environment point)
  /-- The original face density denominator is genuinely nonzero at that same point. -/
  faceDefined : targetDensity.Defined (Point.environment point)
  /-- The original cell density has its actual positive reading at that point. -/
  cellPositive : 0 < cellDensity.eval (Point.environment point)
  /-- The original face density has its actual positive reading at that same point. -/
  facePositive : 0 < targetDensity.eval (Point.environment point)

end SameChartArea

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
  /-- Actual rational metric identities linking each cell metric to the face metric. -/
  identities : ∀ cell, SameChartArea.MetricIdentities (metrics cell) faceMetric
  /-- Pointwise region domains, metric admissions and curvature value caches across each closed box. -/
  jets : ∀ cell (point : Canonical), (boxes cell).Contains point →
    SameChartArea.PointJets (connections cell) faceConnections (maps cell) point
  /-- Pointwise cell and face density-domain and positivity witnesses across each closed box. -/
  pointDensities : ∀ cell (point : Canonical), (boxes cell).Contains point →
    SameChartArea.PointDensities (densities cell) faceDensity ((maps cell).eval ⟨point.re, point.im⟩)

namespace SameChartArea

/-- The original first metric coefficients agree as rational expressions in the same chart. -/
theorem xx (view : SameChartArea input faceScaled) (cell : Fin count) :
    (metrics cell).xx.Identity faceMetric.xx :=
  (view.identities cell).xx

/-- The original mixed metric coefficients agree as rational expressions in the same chart. -/
theorem xy (view : SameChartArea input faceScaled) (cell : Fin count) :
    (metrics cell).xy.Identity faceMetric.xy :=
  (view.identities cell).xy

/-- The original last metric coefficients agree as rational expressions in the same chart. -/
theorem yy (view : SameChartArea input faceScaled) (cell : Fin count) :
    (metrics cell).yy.Identity faceMetric.yy :=
  (view.identities cell).yy

/-- The original region map is defined throughout its actual parameter box, including collapsed boundaries. -/
theorem regionDefined (view : SameChartArea input faceScaled) (cell : Fin count) (point : Canonical)
    (inside : (boxes cell).Contains point) : (maps cell).Defined ⟨point.re, point.im⟩ :=
  (view.jets cell point inside).regionDefined

/-- The original cell metric is admitted at every actual region point. -/
theorem cellAdmitted (view : SameChartArea input faceScaled) (cell : Fin count) (point : Canonical)
    (inside : (boxes cell).Contains point) :
    (metrics cell).Admitted ((maps cell).eval ⟨point.re, point.im⟩) :=
  (view.jets cell point inside).cellAdmitted

/-- The original face metric is admitted at those same actual region points. -/
theorem faceAdmitted (view : SameChartArea input faceScaled) (cell : Fin count) (point : Canonical)
    (inside : (boxes cell).Contains point) :
    faceMetric.Admitted ((maps cell).eval ⟨point.re, point.im⟩) :=
  (view.jets cell point inside).faceAdmitted

/-- Both cell derivatives and curvature retain their complete original value cache at that same point. -/
abbrev cellValues (view : SameChartArea input faceScaled) (cell : Fin count) (point : Canonical)
    (inside : (boxes cell).Contains point) :
    Metric.Curvature.Values (connections cell) ((maps cell).eval ⟨point.re, point.im⟩)
      (view.cellAdmitted cell point inside) :=
  (view.jets cell point inside).cellValues

/-- Both face derivatives and curvature retain their complete original value cache at that same point. -/
abbrev faceValues (view : SameChartArea input faceScaled) (cell : Fin count) (point : Canonical)
    (inside : (boxes cell).Contains point) :
    Metric.Curvature.Values faceConnections ((maps cell).eval ⟨point.re, point.im⟩)
      (view.faceAdmitted cell point inside) :=
  (view.jets cell point inside).faceValues

/-- The original cell density denominator is genuinely nonzero at the actual region point. -/
theorem cellDefined (view : SameChartArea input faceScaled) (cell : Fin count) (point : Canonical)
    (inside : (boxes cell).Contains point) :
    (densities cell).Defined (Point.environment ((maps cell).eval ⟨point.re, point.im⟩)) :=
  (view.pointDensities cell point inside).cellDefined

/-- The original face density denominator is genuinely nonzero at that same point. -/
theorem faceDefined (view : SameChartArea input faceScaled) (cell : Fin count) (point : Canonical)
    (inside : (boxes cell).Contains point) :
    faceDensity.Defined (Point.environment ((maps cell).eval ⟨point.re, point.im⟩)) :=
  (view.pointDensities cell point inside).faceDefined

/-- The original cell density has its actual positive reading on the retained box domain. -/
theorem cellPositive (view : SameChartArea input faceScaled) (cell : Fin count) (point : Canonical)
    (inside : (boxes cell).Contains point) :
    0 < (densities cell).eval (Point.environment ((maps cell).eval ⟨point.re, point.im⟩)) :=
  (view.pointDensities cell point inside).cellPositive

/-- The original face density has its actual positive reading on that same domain. -/
theorem facePositive (view : SameChartArea input faceScaled) (cell : Fin count) (point : Canonical)
    (inside : (boxes cell).Contains point) :
    0 < faceDensity.eval (Point.environment ((maps cell).eval ⟨point.re, point.im⟩)) :=
  (view.pointDensities cell point inside).facePositive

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

namespace ChartArea

set_option genInjectivity false in
/-- Retained derivative, curvature, determinant-factor and scaled-connection banks for one metric and parameter. -/
structure ScaledMetric (metric : Metric.Field) (parameter : Rational) where
  /-- The retained metric first-derivative bank. -/
  partials : Metric.Field.Expressions metric
  /-- The retained metric connection-expression bank. -/
  connection : Metric.Connection.Expressions metric partials
  /-- The retained metric curvature-expression bank. -/
  curvature : Metric.Curvature.Expressions connection
  /-- The retained signed determinant-density expression. -/
  density : RationalFunction 2
  /-- The retained determinant factorization at the cell parameter. -/
  factor : DeterminantFactor.Factorization metric parameter density
  /-- The retained scaled curvature and connection-form cache. -/
  scaled : Scaled curvature factor

set_option genInjectivity false in
/-- Retained outer chart map, derivative tables and metric pullback for one cell. -/
structure OuterChart (physicalMetric : Metric.Field) where
  /-- The retained actual outer chart map. -/
  map : RationalMap
  /-- The original first and second banks of that outer chart. -/
  expressions : RationalMap.Expressions map
  /-- The original outer chart third-derivative table. -/
  third : RationalMap.ThirdDerivatives expressions
  /-- The actual original metric pullback through that chart. -/
  pullback : Metric.Field.Pullback physicalMetric expressions

set_option genInjectivity false in
/-- Actual rational coefficient identities between two metric fields in the same chart. -/
structure MetricIdentities (first last : Metric.Field) : Prop where
  /-- Actual first-coefficient identity preserving the independent original metric owners. -/
  xx : first.xx.Identity last.xx
  /-- Actual mixed-coefficient identity preserving the independent original metric owners. -/
  xy : first.xy.Identity last.xy
  /-- Actual last-coefficient identity preserving the independent original metric owners. -/
  yy : first.yy.Identity last.yy

set_option genInjectivity false in
/-- Pointwise region, chart-jet, third-derivative and curvature value caches at one box point. -/
structure PointJets {metric : Metric.Field} {partials : Metric.Field.Expressions metric}
    (connection : Metric.Connection.Expressions metric partials)
    {physicalMetric : Metric.Field} {physicalPartials : Metric.Field.Expressions physicalMetric}
    (physicalConnection : Metric.Connection.Expressions physicalMetric physicalPartials)
    (outer : OuterChart physicalMetric)
    {localPartials : Metric.Field.Expressions outer.pullback.source}
    (localConnection : Metric.Connection.Expressions outer.pullback.source localPartials)
    (region : RationalMap) (point : Canonical) where
  /-- The original forward region map is defined at this box point. -/
  regionDefined : region.Defined ⟨point.re, point.im⟩
  /-- The actual outer chart is admitted at the original region point. -/
  chartAdmitted : outer.expressions.Admitted (region.eval ⟨point.re, point.im⟩)
  /-- The actual retained outer chart differential at that original point. -/
  chartData : RationalMap.Differential outer.expressions (region.eval ⟨point.re, point.im⟩) chartAdmitted
  /-- The original third-jet value cache over that retained differential. -/
  thirdValues : outer.third.Values chartData
  /-- The original native metric is admitted at its actual region point. -/
  cellAdmitted : metric.Admitted (region.eval ⟨point.re, point.im⟩)
  /-- The retained original native curvature values at that point. -/
  cellValues : Metric.Curvature.Values connection (region.eval ⟨point.re, point.im⟩) cellAdmitted
  /-- The original physical metric is admitted at the actual retained chart image. -/
  physicalAdmitted : physicalMetric.Admitted chartData.image
  /-- The retained original physical curvature values at that image. -/
  physicalValues : Metric.Curvature.Values physicalConnection chartData.image physicalAdmitted
  /-- The retained original local curvature values on the literal pullback owner. -/
  localValues : Metric.Curvature.Values localConnection (region.eval ⟨point.re, point.im⟩)
    (outer.pullback.source_admitted chartData physicalAdmitted)

set_option genInjectivity false in
/-- Pointwise density-domain and positivity certificates for native, pullback and physical metrics. -/
structure PointDensities (cellDensity localDensity physicalDensity : RationalFunction 2)
    (sourcePoint chartImage : Point Rational) : Prop where
  /-- The original cell density denominator is nonzero at the actual region point. -/
  cellDefined : cellDensity.Defined (Point.environment sourcePoint)
  /-- The original local density denominator is nonzero at that same point. -/
  localDefined : localDensity.Defined (Point.environment sourcePoint)
  /-- The original physical density denominator is nonzero at the actual chart image. -/
  physicalDefined : physicalDensity.Defined (Point.environment chartImage)
  /-- The original cell density reading is genuinely positive at that point. -/
  cellPositive : 0 < cellDensity.eval (Point.environment sourcePoint)
  /-- The original local density reading is genuinely positive at that same point. -/
  localPositive : 0 < localDensity.eval (Point.environment sourcePoint)
  /-- The original physical density reading is genuinely positive at the actual chart image. -/
  physicalPositive : 0 < physicalDensity.eval (Point.environment chartImage)

set_option genInjectivity false in
/-- Retained forward composite region map, derivative bank and chart-product readbacks for one cell. -/
structure CompositeMap (box : Box) {region : RationalMap} (regionExpressions : RationalMap.Expressions region)
    (chartImage : ∀ (point : Canonical), box.Contains point → Point Rational)
    (chartJacobian : ∀ (point : Canonical), box.Contains point → Matrix2 Rational) where
  /-- The original forward composite region map in the physical chart. -/
  map : RationalMap
  /-- The original first and second banks of that composite map. -/
  expressions : RationalMap.Expressions map
  /-- The composite map is defined on the whole original closed box. -/
  defined : ∀ (point : Canonical), box.Contains point → map.Defined ⟨point.re, point.im⟩
  /-- The original composite map reads the genuine retained chart image. -/
  image : ∀ (point : Canonical) (inside : box.Contains point), map.eval ⟨point.re, point.im⟩ = chartImage point inside
  /-- The whole original composite Jacobian is the true chart-times-region Jacobian product. -/
  jacobian : ∀ (point : Canonical) (inside : box.Contains point),
    Matrix2.RationalFunctions.eval (Point.environment ⟨point.re, point.im⟩) expressions.jacobian =
      Matrix2.mul (chartJacobian point inside)
        (Matrix2.RationalFunctions.eval (Point.environment ⟨point.re, point.im⟩) regionExpressions.jacobian)

set_option genInjectivity false in
/-- Retained signed orientation unit and chart-determinant positivity for one cell. -/
structure Orientation (box : Box) (chartFactor : ∀ (point : Canonical), box.Contains point → Rational) where
  /-- The retained signed orientation of the actual chart. -/
  sign : Rational
  /-- The original orientation is a true signed unit. -/
  square : sign * sign = 1
  /-- The signed actual chart determinant is genuinely positive across the box. -/
  positive : ∀ (point : Canonical) (inside : box.Contains point), 0 < sign * chartFactor point inside

set_option genInjectivity false in
/-- Complete per-cell physical chart, curvature, composite and orientation bundle. -/
structure Cell {metric : Metric.Field} {partials : Metric.Field.Expressions metric}
    (connection : Metric.Connection.Expressions metric partials)
    (parameter : Rational) (density : RationalFunction 2)
    (box : Box) {region : RationalMap} (regionExpressions : RationalMap.Expressions region) where
  /-- The original physical metric in this retained cell chart. -/
  physicalMetric : Metric.Field
  /-- The retained physical derivative, curvature, factor and scaled-connection chain. -/
  physical : ScaledMetric physicalMetric parameter
  /-- The retained outer chart map, derivative banks and metric pullback. -/
  chart : OuterChart physicalMetric
  /-- The retained local derivative, curvature, factor and scaled-connection chain on the pullback metric. -/
  localMetric : ScaledMetric chart.pullback.source parameter
  /-- Actual rational metric identities linking the original native metric to the literal pullback metric. -/
  identities : MetricIdentities metric chart.pullback.source
  /-- Pointwise region, chart-jet, third-jet and curvature value caches across the closed box. -/
  jets : ∀ (point : Canonical), box.Contains point →
    PointJets connection physical.connection chart localMetric.connection region point
  /-- Pointwise native, local and physical density-domain and positivity witnesses across the closed box. -/
  densities : ∀ (point : Canonical) (inside : box.Contains point),
    PointDensities density localMetric.density physical.density
      (region.eval ⟨point.re, point.im⟩) (jets point inside).chartData.image
  /-- The retained forward composite map, derivative bank and Jacobian-product laws. -/
  composite : CompositeMap box regionExpressions
    (fun point inside => (jets point inside).chartData.image)
    (fun point inside => (jets point inside).chartData.jacobian)
  /-- The retained signed chart orientation and determinant-positivity laws. -/
  orientation : Orientation box (fun point inside => (jets point inside).chartData.factor)

end ChartArea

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
  /-- The retained per-cell physical chart, curvature, composite and orientation bundles. -/
  cells : ∀ cell : Fin count, ChartArea.Cell (connections cell) (frameParameters cell) (densities cell)
    (boxes cell) (expressions cell)

namespace ChartArea

/-- The actual pullback admits the same original region point without a global density extension. -/
theorem localAdmitted (view : ChartArea input) (cell : Fin count)
    (point : Canonical) (inside : (boxes cell).Contains point) :
    (view.cells cell).chart.pullback.source.Admitted ((maps cell).eval ⟨point.re, point.im⟩) :=
  (view.cells cell).chart.pullback.source_admitted
    ((view.cells cell).jets point inside).chartData
    ((view.cells cell).jets point inside).physicalAdmitted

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
      (RationalForm.coefficient (view.cells cell).localMetric.scaled.forms curve differential) := by
  apply admitted.congr
  intro time lower upper
  obtain ⟨point, velocity, _, onSide, _, curvePoint, _⟩ := geometry time lower upper
  let original : Canonical := ⟨point.x, point.y⟩
  have inside : (boxes cell).Contains original := by
    change (boxes cell).Contains (⟨point.x, point.y⟩ : Canonical)
    rewrite [onSide]
    exact Box.contains_line (Corners.sideStart_inside (boxes cell) side) (Corners.sideFinish_inside (boxes cell) side)
      ⟨lower, upper⟩
  let cellView := view.cells cell
  let jet := cellView.jets original inside
  let densityData := cellView.densities original inside
  have values := Scaled.value_eq_of_identities jet.cellValues.differential
    jet.localValues.differential (scaled cell) cellView.localMetric.scaled
    cellView.identities.xx cellView.identities.xy cellView.identities.yy densityData.cellDefined
    densityData.localDefined densityData.cellPositive densityData.localPositive
    ⟨(differential.tangent time).re, (differential.tangent time).im⟩
  dsimp only [RationalForm.coefficient]
  rewrite [curvePoint]
  exact congrArg (fun reading : Rational => (⟨reading, 0⟩ : Canonical)) values

/-- The original local source-bank type retains each actual original cell parameter. -/
abbrev Source (view : ChartArea input) :=
  Scaled.Sources (fun cell => (view.cells cell).localMetric.scaled) boxes horizontal vertical maps expressions
    families curlScales areas programs

/-- Genuine native metric identities retain the original bank under its actual chart-pullback owners. -/
def sources (view : ChartArea input) : view.Source :=
  Scaled.Sources.of_metric_identities (fun cell => (view.cells cell).localMetric.scaled)
    (fun cell => (view.cells cell).identities.xx)
    (fun cell => (view.cells cell).identities.xy)
    (fun cell => (view.cells cell).identities.yy)
    (fun cell point inside => ((view.cells cell).jets point inside).cellAdmitted)
    view.localAdmitted
    (fun cell point inside => ((view.cells cell).jets point inside).cellValues)
    (fun cell point inside => ((view.cells cell).jets point inside).localValues)
    (fun cell point inside => ((view.cells cell).densities point inside).cellDefined)
    (fun cell point inside => ((view.cells cell).densities point inside).localDefined)
    (fun cell point inside => ((view.cells cell).densities point inside).cellPositive)
    (fun cell point inside => ((view.cells cell).densities point inside).localPositive)
    input

/-- Chart interpretation preserves the complete original programme/source comparison bank. -/
theorem sources_bank (view : ChartArea input) : view.sources.bank = input.bank :=
  Scaled.Sources.of_metric_identities_bank (fun cell => (view.cells cell).localMetric.scaled)
    (fun cell => (view.cells cell).identities.xx)
    (fun cell => (view.cells cell).identities.xy)
    (fun cell => (view.cells cell).identities.yy)
    (fun cell point inside => ((view.cells cell).jets point inside).cellAdmitted)
    view.localAdmitted
    (fun cell point inside => ((view.cells cell).jets point inside).cellValues)
    (fun cell point inside => ((view.cells cell).jets point inside).localValues)
    (fun cell point inside => ((view.cells cell).densities point inside).cellDefined)
    (fun cell point inside => ((view.cells cell).densities point inside).localDefined)
    (fun cell point inside => ((view.cells cell).densities point inside).cellPositive)
    (fun cell point inside => ((view.cells cell).densities point inside).localPositive)
    input

/-- Actual chart-after-region jets interpret the same cached programme in its retained physical curvature chain.

Only the outer chart differential is invertible. The original region's
Jacobian may vanish; its true full product is retained in the physical
composite. Original programmes, families, samples, scales and signs remain
unchanged, and no integral equality or multiplicity is assumed.
-/
theorem integrates_ofSources (view : ChartArea input) (retained : view.Source) (cell : Fin count) :
    Family.Integrates (families cell)
      (fun point => -(view.cells cell).orientation.sign *
        (view.cells cell).physical.scaled.curvatureCoefficient.eval
          (Point.environment ((view.cells cell).composite.map.eval ⟨point.re, point.im⟩)) *
          (view.cells cell).composite.expressions.determinant.eval
            (fun component => if component.val = 0 then point.re else point.im))
      (curlScales cell) (areas.get cell) :=
  Scaled.Sources.integrates_chart
    (physicalScaled := fun cell => (view.cells cell).physical.scaled)
    (chartPartials := fun cell => (view.cells cell).chart.expressions)
    (pullbacks := fun cell => (view.cells cell).chart.pullback)
    (localScaled := fun cell => (view.cells cell).localMetric.scaled)
    (regionPartials := expressions)
    (compositePartials := fun cell => (view.cells cell).composite.expressions)
    (regionDefined := fun cell point inside => ((view.cells cell).jets point inside).regionDefined)
    (chartAdmitted := fun cell point inside => ((view.cells cell).jets point inside).chartAdmitted)
    (chartData := fun cell point inside => ((view.cells cell).jets point inside).chartData)
    (compositeDefined := fun cell => (view.cells cell).composite.defined)
    (compositeImage := fun cell => (view.cells cell).composite.image)
    (compositeJacobian := fun cell => (view.cells cell).composite.jacobian)
    (third := fun cell => (view.cells cell).chart.third)
    (thirdValues := fun cell point inside => ((view.cells cell).jets point inside).thirdValues)
    (physicalAdmitted := fun cell point inside => ((view.cells cell).jets point inside).physicalAdmitted)
    (physicalValues := fun cell point inside => ((view.cells cell).jets point inside).physicalValues)
    (localValues := fun cell point inside => ((view.cells cell).jets point inside).localValues)
    (physicalDefined := fun cell point inside => ((view.cells cell).densities point inside).physicalDefined)
    (localDefined := fun cell point inside => ((view.cells cell).densities point inside).localDefined)
    (physicalPositive := fun cell point inside => ((view.cells cell).densities point inside).physicalPositive)
    (localPositive := fun cell point inside => ((view.cells cell).densities point inside).localPositive)
    (orientation := fun cell => (view.cells cell).orientation.sign)
    (orientationSquare := fun cell => (view.cells cell).orientation.square)
    (orientationPositive := fun cell => (view.cells cell).orientation.positive)
    retained cell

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
    (xx : (view.cells cell).physicalMetric.xx.Identity unitMetric.xx)
    (xy : (view.cells cell).physicalMetric.xy.Identity unitMetric.xy)
    (yy : (view.cells cell).physicalMetric.yy.Identity unitMetric.yy)
    (unitAdmitted : (point : Canonical) → (inside : (boxes cell).Contains point) →
      unitMetric.Admitted ((view.cells cell).jets point inside).chartData.image)
    (unitValues : (point : Canonical) → (inside : (boxes cell).Contains point) →
      Metric.Curvature.Values unitConnections ((view.cells cell).jets point inside).chartData.image
        (unitAdmitted point inside))
    (unitDefined : ∀ (point : Canonical) (inside : (boxes cell).Contains point),
      unitDensity.Defined (Point.environment ((view.cells cell).jets point inside).chartData.image))
    (unitPositive : ∀ (point : Canonical) (inside : (boxes cell).Contains point),
      0 < unitDensity.eval (Point.environment ((view.cells cell).jets point inside).chartData.image))
    (factor : Canonical) (factorOriginal : factor = ⟨change.factor, 0⟩) :
    Family.Integrates ((families cell).scale change.factor positive.ne')
      (fun point => -(view.cells cell).orientation.sign * unitScaled.curvatureCoefficient.eval
        (Point.environment ((view.cells cell).composite.map.eval ⟨point.re, point.im⟩)) *
          (view.cells cell).composite.expressions.determinant.eval
            (fun component => if component.val = 0 then point.re else point.im))
      (change.factor * change.factor * curlScales cell) ((areas.get cell).scale factor) := by
  let cellView := view.cells cell
  have original := (view.integrates_ofSources retained cell).scale change.factor positive.ne'
  have interpreted : Family.Integrates ((families cell).scale change.factor positive.ne')
      (fun point => -cellView.orientation.sign * unitScaled.curvatureCoefficient.eval
        (Point.environment (cellView.composite.map.eval ⟨point.re, point.im⟩)) *
          cellView.composite.expressions.determinant.eval
            (fun component => if component.val = 0 then point.re else point.im))
      (change.factor * change.factor * curlScales cell)
      ((areas.get cell).scale (⟨change.factor, 0⟩ : Canonical)) := by
    refine ⟨original.nonnegative, original.scale_le, original.sample, ?_⟩
    intro stage point inside
    have actual := cellView.physical.scaled.curvature_scale_of_identities unitScaled
      change.factor positive change.parameter_eq (cellView.jets point inside).physicalValues.curvature
      (unitValues point inside).curvature xx xy yy (cellView.densities point inside).physicalDefined
      (unitDefined point inside) (cellView.densities point inside).physicalPositive (unitPositive point inside)
    have coefficient : unitScaled.curvatureCoefficient.eval
        (Point.environment (cellView.composite.map.eval ⟨point.re, point.im⟩)) =
          change.factor * cellView.physical.scaled.curvatureCoefficient.eval
            (Point.environment (cellView.composite.map.eval ⟨point.re, point.im⟩)) := by
      rewrite [cellView.composite.image point inside]
      exact actual
    have signed : -cellView.orientation.sign * unitScaled.curvatureCoefficient.eval
        (Point.environment (cellView.composite.map.eval ⟨point.re, point.im⟩)) *
          cellView.composite.expressions.determinant.eval
            (fun component => if component.val = 0 then point.re else point.im) =
        change.factor * (-cellView.orientation.sign * cellView.physical.scaled.curvatureCoefficient.eval
          (Point.environment (cellView.composite.map.eval ⟨point.re, point.im⟩)) *
            cellView.composite.expressions.determinant.eval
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
    (view.cells cell).composite.expressions.determinant.eval (Point.environment ⟨point.re, point.im⟩) =
      ((view.cells cell).jets point inside).chartData.factor * (expressions cell).determinant.eval
        (Point.environment ⟨point.re, point.im⟩) := by
  let cellView := view.cells cell
  let jet := cellView.jets point inside
  calc
    _ = (Matrix2.RationalFunctions.eval (Point.environment ⟨point.re, point.im⟩)
        cellView.composite.expressions.jacobian).determinant :=
      cellView.composite.expressions.determinant_eval _ (cellView.composite.defined point inside)
    _ = (jet.chartData.jacobian.mul
        (Matrix2.RationalFunctions.eval (Point.environment ⟨point.re, point.im⟩)
          (expressions cell).jacobian)).determinant :=
      congrArg Matrix2.determinant (cellView.composite.jacobian point inside)
    _ = jet.chartData.jacobian.determinant *
        (Matrix2.RationalFunctions.eval (Point.environment ⟨point.re, point.im⟩)
          (expressions cell).jacobian).determinant := Matrix2.determinant_mul _ _
    _ = _ := congrArg₂ (fun first last : Rational => first * last)
      jet.chartData.factor_eq.symm
      ((expressions cell).determinant_eval _ jet.regionDefined).symm

/-- A genuine orientation-compatible native determinant makes the actual composite Jacobian positive.

The original chart sign is retained. Its square-one certificate combines
its signed chart determinant with the signed region determinant. Positivity
is needed only at the queried parameter; collapsed boundaries stay intact.
-/
theorem composite_positive (view : ChartArea input) (cell : Fin count) (point : Canonical)
    (inside : (boxes cell).Contains point)
    (regionPositive : 0 < (view.cells cell).orientation.sign * (expressions cell).determinant.eval
      (Point.environment ⟨point.re, point.im⟩)) :
    0 < (view.cells cell).composite.expressions.determinant.eval (Point.environment ⟨point.re, point.im⟩) := by
  have paid := Arithmetic.mul_pos_direct
    ((view.cells cell).orientation.positive point inside) regionPositive
  have product (orientation first last : Rational) (square : orientation * orientation = 1) :
      (orientation * first) * (orientation * last) = first * last := by
    calc
      _ = (orientation * orientation) * (first * last) := by ring1
      _ = _ := by rewrite [square]; ring1
  rewrite [product _ _ _ (view.cells cell).orientation.square] at paid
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
    PSigma fun admitted : (view.cells cell).chart.expressions.Admitted (prepared.chartPoint time) =>
      PSigma fun data : RationalMap.Differential (view.cells cell).chart.expressions
        (prepared.chartPoint time) admitted =>
      PSigma fun physical : (view.cells cell).physicalMetric.Admitted data.image =>
      {values : Metric.Curvature.Values (view.cells cell).physical.connection data.image physical //
        HEq data ((view.cells cell).jets point inside).chartData ∧
          HEq values ((view.cells cell).jets point inside).physicalValues} := by
  let point := line (Corners.sideStart (boxes cell) side)
    (Corners.sideFinish (boxes cell) side - Corners.sideStart (boxes cell) side) time
  let inside : (boxes cell).Contains point := Box.contains_line
    (Corners.sideStart_inside (boxes cell) side) (Corners.sideFinish_inside (boxes cell) side) ⟨lower, upper⟩
  let cellView := view.cells cell
  let jet := cellView.jets point inside
  have coordinatePoint := prepared.rationalMap_eval 0 (⟨time, 0⟩ : Point Rational) sourceDefined
  rw [Point.environment_zero] at coordinatePoint
  have sourcePoint : prepared.chartPoint time = (maps cell).eval ⟨point.re, point.im⟩ := coordinatePoint.symm.trans
    (TransportGeometry.base_eval prepared cell side geometry time lower upper sourceDefined)
  exact transportChartData cellView.chart.expressions sourcePoint
    jet.chartAdmitted jet.chartData cellView.physicalMetric
    cellView.physical.partials cellView.physical.connection jet.physicalAdmitted
    jet.physicalValues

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
    (retained : PSigma fun admitted : (view.cells cell).chart.expressions.Admitted (prepared.chartPoint time) =>
      PSigma fun data : RationalMap.Differential (view.cells cell).chart.expressions
        (prepared.chartPoint time) admitted =>
      PSigma fun physical : (view.cells cell).physicalMetric.Admitted data.image =>
      {values : Metric.Curvature.Values (view.cells cell).physical.connection data.image physical //
        let point := line (Corners.sideStart (boxes cell) side)
          (Corners.sideFinish (boxes cell) side - Corners.sideStart (boxes cell) side) time
        let inside : (boxes cell).Contains point := Box.contains_line
          (Corners.sideStart_inside (boxes cell) side) (Corners.sideFinish_inside (boxes cell) side) ⟨lower, upper⟩
        HEq data ((view.cells cell).jets point inside).chartData ∧
          HEq values ((view.cells cell).jets point inside).physicalValues})
    :
    let point := line (Corners.sideStart (boxes cell) side)
      (Corners.sideFinish (boxes cell) side - Corners.sideStart (boxes cell) side) time
    let inside : (boxes cell).Contains point := Box.contains_line
      (Corners.sideStart_inside (boxes cell) side) (Corners.sideFinish_inside (boxes cell) side) ⟨lower, upper⟩
    {values : Metric.Curvature.Values (view.cells cell).localMetric.connection (prepared.chartPoint time)
      ((view.cells cell).chart.pullback.source_admitted retained.2.1 retained.2.2.1) //
      HEq values ((view.cells cell).jets point inside).localValues ∧
      (view.cells cell).localMetric.density.Defined (Point.environment (prepared.chartPoint time)) ∧
      0 < (view.cells cell).localMetric.density.eval (Point.environment (prepared.chartPoint time)) ∧
      (view.cells cell).physical.density.Defined (Point.environment retained.2.1.image) ∧
      0 < (view.cells cell).physical.density.eval (Point.environment retained.2.1.image) ∧
      0 < (view.cells cell).orientation.sign * retained.2.1.factor} := by
  let point := line (Corners.sideStart (boxes cell) side)
    (Corners.sideFinish (boxes cell) side - Corners.sideStart (boxes cell) side) time
  let inside : (boxes cell).Contains point := Box.contains_line
    (Corners.sideStart_inside (boxes cell) side) (Corners.sideFinish_inside (boxes cell) side) ⟨lower, upper⟩
  let cellView := view.cells cell
  let jet := cellView.jets point inside
  let densityData := cellView.densities point inside
  have coordinatePoint := prepared.rationalMap_eval 0 (⟨time, 0⟩ : Point Rational) sourceDefined
  rw [Point.environment_zero] at coordinatePoint
  have sourcePoint : prepared.chartPoint time = (maps cell).eval ⟨point.re, point.im⟩ := coordinatePoint.symm.trans
    (TransportGeometry.base_eval prepared cell side geometry time lower upper sourceDefined)
  exact transportLocal cellView.chart.pullback cellView.localMetric.connection cellView.localMetric.density
    cellView.physical.density cellView.orientation.sign sourcePoint retained.2.1 jet.chartData
    retained.2.2.2.property.1 retained.2.2.1 jet.physicalAdmitted
    jet.localValues densityData.localDefined densityData.localPositive
    densityData.physicalDefined densityData.physicalPositive
    (cellView.orientation.positive point inside)

/-- Construct a pointwise physical frame from the original side chart and numeric values.

The same chart, physical and local curvature chains remain operands. The density domain and positivity are
required only at the supplied chart image and no original numeric curvature cache is rebuilt.
-/
def sideFrame (view : ChartArea input) (cell : Fin count) {point : Point Rational}
    {chartAdmitted : (view.cells cell).chart.expressions.Admitted point}
    (chart : RationalMap.Differential (view.cells cell).chart.expressions point chartAdmitted)
    (physical : (view.cells cell).physicalMetric.Admitted chart.image)
    (physicalValues : Metric.Curvature.Values (view.cells cell).physical.connection chart.image physical)
    (localValues : Metric.Curvature.Values (view.cells cell).localMetric.connection point
      ((view.cells cell).chart.pullback.source_admitted chart physical))
    (defined : (view.cells cell).physical.density.Defined (Point.environment chart.image))
    (positive : 0 < (view.cells cell).physical.density.eval (Point.environment chart.image)) :
    {saved : RationalMap.Differential (view.cells cell).chart.expressions point chartAdmitted // saved = chart} ×
    {saved : Metric.Curvature.Values (view.cells cell).physical.connection chart.image physical //
      saved = physicalValues} ×
    {saved : Metric.Curvature.Values (view.cells cell).localMetric.connection point
      ((view.cells cell).chart.pullback.source_admitted chart physical) // saved = localValues} ×
    (change : Pair.ParameterMap Rational physicalValues.data.form.determinant
      (frameParameters cell)) ×
    {_frame : Metric.Gram.Frame physicalValues.data.form change (⟨1, 0⟩ : Point Rational) //
      change.factor = (view.cells cell).physical.density.eval (Point.environment chart.image)} := by
  let cellView := view.cells cell
  let domain : Point Rational → Prop := fun candidate => candidate = chart.image
  have on : DeterminantFactor.On cellView.physicalMetric (frameParameters cell)
      cellView.physical.density domain :=
    DeterminantFactor.On.ofIdentity cellView.physical.factor.parameter_positive
      (fun candidate same _ => same.symm ▸ defined) (fun candidate same _ => same.symm ▸ positive)
      cellView.physical.factor.identity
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
    (value : prepared.Composition (view.cells cell).chart.map) :
    {image : prepared.Composition (view.cells cell).chart.map // image = value ∧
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
  have chartDefined : (view.cells cell).chart.map.Defined (prepared.chartPoint time) :=
    Eq.mpr (congrArg (view.cells cell).chart.map.Defined sourcePoint)
      ((view.cells cell).jets point inside).chartAdmitted.1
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
    (value : prepared.Composition (view.cells cell).chart.map)
    (sourceFirst : RationalMap.FirstDerivatives)
    (sourceEquations : RationalMap.FirstDerivatives.Equations value.coordinates.val sourceFirst)
    (targetFirst : RationalMap.FirstDerivatives)
    (targetEquations : RationalMap.FirstDerivatives.Equations value.actual.1 targetFirst)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) (sourceDefined : curve.denominatorAt time ≠ 0) :
    let point := line (Corners.sideStart (boxes cell) side)
      (Corners.sideFinish (boxes cell) side - Corners.sideStart (boxes cell) side) time
    let inside : (boxes cell).Contains point := Box.contains_line
      (Corners.sideStart_inside (boxes cell) side) (Corners.sideFinish_inside (boxes cell) side) ⟨lower, upper⟩
    let data := ((view.cells cell).jets point inside).chartData
    (⟨(value.target.curve.point time).re, (value.target.curve.point time).im⟩ : Point Rational) = data.image ∧
      (⟨(value.differential.tangent time).re, (value.differential.tangent time).im⟩ : Point Rational) =
        Point.Vector.transform data.jacobian (prepared.chartTangent time) := by
  let point := line (Corners.sideStart (boxes cell) side)
    (Corners.sideFinish (boxes cell) side - Corners.sideStart (boxes cell) side) time
  let inside : (boxes cell).Contains point := Box.contains_line
    (Corners.sideStart_inside (boxes cell) side) (Corners.sideFinish_inside (boxes cell) side) ⟨lower, upper⟩
  let cellView := view.cells cell
  let data := (cellView.jets point inside).chartData
  have coordinatePoint := prepared.rationalMap_eval 0 (⟨time, 0⟩ : Point Rational) sourceDefined
  rw [Point.environment_zero] at coordinatePoint
  have sourcePoint : prepared.chartPoint time = (maps cell).eval ⟨point.re, point.im⟩ := coordinatePoint.symm.trans
    (TransportGeometry.base_eval prepared cell side geometry time lower upper sourceDefined)
  have chartDefined : cellView.chart.map.Defined (prepared.chartPoint time) :=
    Eq.mpr (congrArg cellView.chart.map.Defined sourcePoint) (cellView.jets point inside).chartAdmitted.1
  have pointReading := value.target.point time (value.result_defined time sourceDefined chartDefined)
  rw [value.result_eval time sourceDefined chartDefined, sourcePoint, ← data.image_eq] at pointReading
  refine ⟨Point.ext (congrArg Canonical.re pointReading) (congrArg Canonical.im pointReading), ?_⟩
  exact value.tangent_at cellView.chart.expressions data sourceFirst sourceEquations targetFirst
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
    (value : prepared.Composition (view.cells cell).chart.map)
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
