module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Period.Geodesic
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Metric
public import Purelib.Geometry.Plane.Metric.Curvature.Expressions
public import Purelib.Approximation.Gaussian.Observation.Transcript
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Tagged.Period
public import Purelib.Topology.Surface.Triangulation.Euler
public import Purelib.Approximation.Rational.Request.Square
public import Purelib.Data.Cached
import Purelib.Geometry.Plane.Metric.Turning.Period.Budget
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-! # Rational-period observations of a sewn planar region -/

public section

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Rational.Request
open Purelib.Data (Cached)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Connection Curvature Field)
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {bankCount vertexCount : Nat}
  {strips : Fin bankCount → GraphStrip} {cuts : Fin bankCount → List Rational}
  {points : Fin vertexCount → Point Rational} {layout : Sewing strips cuts points}
  {identifications : layout.Identifications} {prepared : layout.Preparation identifications}
  {inside : Point Rational → Prop} {region : Region prepared inside}
  {metric : Field} {grid clock : QuarterPeriod.Quadrature} {spatial : Nat}

/-- The signed curvature on an original chart, with the common rational period weight. -/
@[expose] def chartPeriodCurvature {partials : Field.Expressions metric}
    {connection : Connection.Expressions metric partials} (curvature : Curvature.Expressions connection)
    (grid : QuarterPeriod.Quadrature) (strip : GraphStrip) (chart : RationalMap.Expressions strip.forward)
    (tag : Canonical) : Rational :=
  let determinantAt (point : Canonical) := metric.determinant.eval (environment (⟨point.re, point.im⟩ : Point Rational))
  let gaussianAt (point : Canonical) := curvature.gaussian.eval (environment (⟨point.re, point.im⟩ : Point Rational))
  periodDensity grid (periodParameterPullback strip determinantAt) (densityPullback strip chart gaussianAt) tag

set_option genInjectivity false in
/-- Retain the original selected metric and reusable chart and curve data of a sewn region.

The same exact chart and two edge-jet tables are used for rate selection
and for the signed observations at the resulting grid depths.
-/
structure PeriodSources (layout : Sewing strips cuts points) (metric : Field) where
  /-- The one selected field is admitted on every original strip. -/
  admission : ∀ bank, MetricAdmission (strips bank) metric
  /-- The field's retained partial expressions. -/
  partials : Field.Expressions metric
  /-- The actual connection from those same partials. -/
  connection : Connection.Expressions metric partials
  /-- The curvature of the original retained connection. -/
  curvatureExpressions : Curvature.Expressions connection
  /-- The retained exact chart expressions of the original strip banks. -/
  charts : DependentVector (fun bank : Fin bankCount => RationalMap.Expressions (strips bank).forward)
  /-- The actual directed occurrence jets, shared by both smooth readings. -/
  occurrences : EdgeJetBank layout

namespace PeriodSources

/-- Add the admitted metric and chart expressions to the already retained original geometry jets. -/
@[noinline] def ofEdgeJets (occurrences : EdgeJetBank layout) (metric : Field)
    (admission : ∀ bank, MetricAdmission (strips bank) metric) : PeriodSources layout metric :=
  let partials := Field.Expressions.ofMetric metric
  let connection := Connection.Expressions.ofPartials partials
  let curvature := Curvature.Expressions.ofConnection connection
  let charts := DependentVector.ofFn fun bank => RationalMap.Expressions.ofMap (strips bank).forward
  ⟨admission, partials, connection, curvature, charts, occurrences⟩

/-- Preparing a metric reuses the supplied geometric occurrence bank exactly. -/
theorem ofEdgeJets_occurrences (occurrences : EdgeJetBank layout) (metric : Field)
    (admission : ∀ bank, MetricAdmission (strips bank) metric) :
    (ofEdgeJets occurrences metric admission).occurrences = occurrences := by rfl

/-- Construct the original geometry jets and attach the selected metric. -/
@[noinline] def ofMetric (layout : Sewing strips cuts points) (metric : Field)
    (admission : ∀ bank, MetricAdmission (strips bank) metric) : PeriodSources layout metric :=
  ofEdgeJets (EdgeJetBank.ofLayout layout) metric admission

/-- The child's chart is the same original rational map and retains the bank's actual derivative tables. -/
@[expose] def cellChart (sources : PeriodSources layout metric)
    (bank : Fin bankCount) (cell : (layout.banks bank).Cell) :
    RationalMap.Expressions ((layout.banks bank).stripAt cell).forward :=
  have sameChart : (strips bank).forward = ((layout.banks bank).stripAt cell).forward :=
    GraphStrip.forward_eq_of_ordinates rfl rfl
  sameChart ▸ sources.charts.get bank

/-- The original bank's metric floors apply on any of its generated cells. -/
def cellAdmission (sources : PeriodSources layout metric)
    (bank : Fin bankCount) (cell : (layout.banks bank).Cell) :
    MetricAdmission ((layout.banks bank).stripAt cell) metric := by
  let before := sources.admission bank
  let restrict {read : Point Rational → Rational} (floor : MetricFloor (strips bank) read) :
      MetricFloor ((layout.banks bank).stripAt cell) read :=
    ⟨floor.val, floor.property.1,
      fun point inside => floor.property.2 point ((layout.banks bank).contains_parent cell inside)⟩
  exact ⟨restrict before.xxDenominator, restrict before.xyDenominator, restrict before.yyDenominator,
    restrict before.first, restrict before.determinant⟩

end PeriodSources

set_option genInjectivity false in
/-- Paired geodesic and connection observations on the retained directed occurrence jets. -/
structure OccurrenceSamples (occurrences : EdgeJetBank layout) {partials : Field.Expressions metric}
    (connection : Connection.Expressions metric partials) (grid clock : QuarterPeriod.Quadrature) where
  /-- The observed intrinsic geodesic coefficient on those same occurrence jets. -/
  geodesic : GeodesicSamples occurrences connection grid clock
  /-- The observed first-axis connection on those same occurrence jets. -/
  connections : ConnectionSamples occurrences connection grid clock

set_option genInjectivity false in
/-- Signed rational observations of the original cell areas, exterior sides, and exterior corners.

Each area sample uses the metric of the same original region. The boundary
jets and all their samples follow the accepted exterior cycles of the sewing.
-/
structure PeriodSamples (region : Region prepared inside) (metric : Field)
    (grid clock : QuarterPeriod.Quadrature) (spatial : Nat) extends PeriodSources layout metric where
  /-- The original signed curvature observations of each generated cell in its original bank chart. -/
  areas : DependentVector (fun bank : Fin bankCount =>
    DependentVector (fun cell : (layout.banks bank).Cell =>
      let child := (layout.banks bank).stripAt cell
      Mesh.Observation (Mesh.uniform child.box spatial)
        (chartPeriodCurvature curvatureExpressions grid child (toPeriodSources.cellChart bank cell))))
  /-- The paired geodesic and first-axis connection observations on the original occurrence jets. -/
  occurrenceSamples : OccurrenceSamples occurrences connection grid clock
  /-- The retained actual exterior order and its original jets, linked to the occurrence bank. -/
  jetsCache : Cached (occurrences.exterior prepared region.accepted)
  /-- The actual smooth and corner observations of that exterior. -/
  exterior : jetsCache.value.Samples connection grid clock
  /-- The exterior selects the already measured occurrence values and their directed corners. -/
  exterior_eq : exterior = occurrenceSamples.geodesic.exteriorSamples
    occurrenceSamples.connections jetsCache.value jetsCache.eq
  /-- The shared positive normalization from the original Euclidean quarter and its grid identity. -/
  divisorCache : Cached grid.fullTurnDenominator

namespace PeriodSamples

/-- Observe the sewn cells and the accepted exterior with the exact saved reusable sources. -/
@[noinline] def observeFrom (region : Region prepared inside) (sources : PeriodSources layout metric)
    (grid clock : QuarterPeriod.Quadrature) (spatial : Nat) :
    {samples : PeriodSamples region metric grid clock spatial // samples.toPeriodSources = sources} :=
  let areas := DependentVector.ofFn fun bank => DependentVector.ofFn fun cell =>
    let child := (layout.banks bank).stripAt cell
    (Mesh.uniform child.box spatial).observe
      (chartPeriodCurvature sources.curvatureExpressions grid child (sources.cellChart bank cell))
  let smooth := GeodesicSamples.observe sources.occurrences sources.connection grid clock
  let connections := ConnectionSamples.observe sources.occurrences sources.connection grid clock
  let jets := sources.occurrences.exterior prepared region.accepted
  let exterior := smooth.exteriorSamples connections jets rfl
  ⟨{ toPeriodSources := sources
     areas := areas
     occurrenceSamples := ⟨smooth, connections⟩
     jetsCache := ⟨jets, rfl⟩
     exterior := exterior
     exterior_eq := rfl
     divisorCache := ⟨grid.fullTurnDenominator, rfl⟩ }, rfl⟩

/-- Observe the actual sewn cells and the accepted directed exterior on the supplied finite grids. -/
@[noinline] def observe (region : Region prepared inside) (metric : Field)
    (admission : ∀ bank, MetricAdmission (strips bank) metric)
    (grid clock : QuarterPeriod.Quadrature) (spatial : Nat) : PeriodSamples region metric grid clock spatial :=
  (observeFrom region (.ofMetric layout metric admission) grid clock spatial).val

/-- The sum of the original area samples before period normalization. -/
@[expose] def rawCurvature (samples : PeriodSamples region metric grid clock spatial) : Rational :=
  (List.ofFn fun bank => (List.ofFn fun cell => ((samples.areas.get bank).get cell).total).sum).sum

/-- The directed exterior smooth sum before period normalization. -/
def rawGeodesic (samples : PeriodSamples region metric grid clock spatial) : Rational :=
  (List.ofFn samples.exterior.smooth.get).sum

/-- The exterior connection sum at the same tags before period normalization. -/
def rawConnection (samples : PeriodSamples region metric grid clock spatial) : Rational :=
  (List.ofFn samples.exterior.connections.get).sum

/-- The raw intrinsic geodesic reading uses the directed original exterior slots. -/
theorem rawGeodesic_eq (samples : PeriodSamples region metric grid clock spatial) :
    samples.rawGeodesic = (List.ofFn samples.exterior.smooth.get).sum := by
  unfold rawGeodesic
  rfl

/-- The raw connection reading uses the same directed original exterior slots. -/
theorem rawConnection_eq (samples : PeriodSamples region metric grid clock spatial) :
    samples.rawConnection = (List.ofFn samples.exterior.connections.get).sum := by
  unfold rawConnection
  rfl

/-- The directed exterior geodesic sum selects the same stored original occurrence values. -/
theorem rawGeodesic_eq_exterior (samples : PeriodSamples region metric grid clock spatial) :
    samples.rawGeodesic = EdgeSamples.exterior samples.occurrenceSamples.geodesic := by
  unfold rawGeodesic
  rw [samples.exterior_eq, GeodesicSamples.exteriorSamples_smooth]
  exact EdgeSamples.boundaryValues_sum samples.occurrenceSamples.geodesic

/-- The directed exterior connection sum selects the same stored original occurrence values. -/
theorem rawConnection_eq_exterior (samples : PeriodSamples region metric grid clock spatial) :
    samples.rawConnection = EdgeSamples.exterior samples.occurrenceSamples.connections := by
  unfold rawConnection
  rw [samples.exterior_eq, GeodesicSamples.exteriorSamples_connections]
  exact EdgeSamples.boundaryValues_sum samples.occurrenceSamples.connections

/-- The signed connection seam correction is computed from the same original occurrence jets. -/
theorem connection_seam_residual (samples : PeriodSamples region metric grid clock spatial) :
    EdgeSamples.whole samples.occurrenceSamples.connections - samples.rawConnection =
      (1 / 2 : Rational) ^ clock.depth * EdgeSamples.seamEndpointTotal samples.occurrences
        (fun _ jet => jet.connectionCoefficient samples.connection grid) := by
  rw [samples.rawConnection_eq_exterior]
  exact samples.occurrenceSamples.connections.whole_sub_exterior_eq prepared region.accepted

/-- The exterior angular part of the same original geodesic sum. -/
def rawAngular (samples : PeriodSamples region metric grid clock spatial) : Rational :=
  samples.rawGeodesic - samples.rawConnection

/-- The raw angular reading subtracts the connection recorded at the same original tags. -/
theorem rawAngular_eq (samples : PeriodSamples region metric grid clock spatial) :
    samples.rawAngular = samples.rawGeodesic - samples.rawConnection := by
  unfold rawAngular
  rfl

/-- The exterior fixed-metric corners before period normalization. -/
def rawCorners (samples : PeriodSamples region metric grid clock spatial) : Rational :=
  (List.ofFn samples.exterior.corners.get).sum

/-- The sum of the original area samples in full-turn units. -/
@[expose] def curvature (samples : PeriodSamples region metric grid clock spatial) : Rational :=
  samples.rawCurvature / samples.divisorCache.value

/-- The directed smooth boundary contribution in full-turn units. -/
@[expose] def geodesic (samples : PeriodSamples region metric grid clock spatial) : Rational :=
  samples.rawGeodesic / samples.divisorCache.value

/-- The actual signed exterior corners in full-turn units. -/
@[expose] def corners (samples : PeriodSamples region metric grid clock spatial) : Rational :=
  samples.rawCorners / samples.divisorCache.value

/-- The normalized corner sum includes each original retained occurrence exactly once. -/
theorem corners_eq (samples : PeriodSamples region metric grid clock spatial) :
    samples.corners = (List.ofFn samples.exterior.corners.get).sum / samples.divisorCache.value := by
  unfold corners rawCorners
  rfl

/-- Multiplying the normalized corner reading by its own positive period recovers the raw sum. -/
theorem rawCorners_eq (samples : PeriodSamples region metric grid clock spatial) :
    samples.rawCorners = samples.corners * samples.divisorCache.value := by
  have positive : 0 < samples.divisorCache.value :=
    (by decide +kernel : (0 : Rational) < 4).trans_le
      (samples.divisorCache.eq.symm ▸ grid.four_le_fullTurnDenominator)
  unfold corners
  exact (Fraction.Field.div_mul_cancel_of_ne _ _ positive.ne').symm

/-- The actual signed corner contribution of one original exterior cycle in full-turn units. -/
def cornerComponent (samples : PeriodSamples region metric grid clock spatial)
    (index : Fin samples.jetsCache.value.boundary.decomposition.components.length) : Rational :=
  samples.exterior.cornerComponent index / samples.divisorCache.value

/-- The normalized corner component divides the same original cycle's retained signed entries. -/
theorem cornerComponent_eq (samples : PeriodSamples region metric grid clock spatial)
    (index : Fin samples.jetsCache.value.boundary.decomposition.components.length) :
    samples.cornerComponent index =
      (((samples.jetsCache.value.boundary.component index).nodes).map samples.exterior.corners.get).sum /
        samples.divisorCache.value := by
  unfold cornerComponent
  rw [samples.exterior.cornerComponent_eq]

/-- Compare the exact observed signed sum to the independent sewn Euler count. -/
@[expose] def residualSq (samples : PeriodSamples region metric grid clock spatial) : Rational :=
  (samples.curvature + samples.geodesic + samples.corners - (layout.triangulation.eulerCharacteristic : Rational)) ^ 2

/-- Observations of two metrics on the same certified surface agree within their original Euler errors.

The two metrics keep their own exact signed samples and their own mesh,
period and clock. The common Euler count comes from the original sewing.
-/
theorem metricTotals_sub_sq_le {otherMetric : Field} {otherGrid otherClock : QuarterPeriod.Quadrature}
    {otherSpatial : Nat} (first : PeriodSamples region metric grid clock spatial)
    (last : PeriodSamples region otherMetric otherGrid otherClock otherSpatial) :
    (first.curvature + first.geodesic + first.corners - (last.curvature + last.geodesic + last.corners)) ^ 2 ≤
      2 * (first.residualSq + last.residualSq) := by
  let euler := (layout.triangulation.eulerCharacteristic : Rational)
  let firstTotal := first.curvature + first.geodesic + first.corners
  let lastTotal := last.curvature + last.geodesic + last.corners
  change (firstTotal - lastTotal) ^ 2 ≤ 2 * ((firstTotal - euler) ^ 2 + (lastTotal - euler) ^ 2)
  rw [show firstTotal - lastTotal = (firstTotal - euler) + (euler - lastTotal) by ring1]
  exact (Bounds.Square.sq_add_le_two (firstTotal - euler) (euler - lastTotal)).trans_eq (by ring1)

/-- Independent requests at one quarter of a positive squared target pay the metric comparison. -/
theorem metricTotals_sub_sq_lt {otherMetric : Field} {otherGrid otherClock : QuarterPeriod.Quadrature}
    {otherSpatial : Nat} (first : PeriodSamples region metric grid clock spatial)
    (last : PeriodSamples region otherMetric otherGrid otherClock otherSpatial) (target : Rational)
    (firstPaid : first.residualSq < target / 4) (lastPaid : last.residualSq < target / 4) :
    (first.curvature + first.geodesic + first.corners - (last.curvature + last.geodesic + last.corners)) ^ 2 < target :=
  (first.metricTotals_sub_sq_le last).trans_lt (Plane.Metric.Turning.Period.Budget.two_quarter_lt firstPaid lastPaid)

/-- The exact original Green and winding residuals pay the normalized sewn Euler request. -/
theorem paid (samples : PeriodSamples region metric grid clock spatial) (request : Observation.Request)
    (green : Fraction.abs (samples.rawCurvature + samples.rawConnection) ≤ Square.pairTarget 4 1 request.targetSq)
    (winding : Fraction.abs (samples.rawAngular + samples.rawCorners -
      (layout.triangulation.eulerCharacteristic : Rational) * samples.divisorCache.value) ≤
      Square.pairTarget 4 1 request.targetSq) :
    samples.residualSq < request.targetSq := by
  have positive : (0 : Rational) < 4 := by decide +kernel
  have periodFloor : 4 ≤ samples.divisorCache.value :=
    samples.divisorCache.eq.symm ▸ grid.four_le_fullTurnDenominator
  have smooth : samples.rawGeodesic = samples.rawAngular + samples.rawConnection := by
    unfold rawAngular
    ring1
  have normalized := Plane.Metric.Turning.Period.Budget.paidPeriodEuler samples.rawCurvature
    samples.rawGeodesic samples.rawCorners
    samples.rawAngular samples.rawConnection samples.divisorCache.value layout.triangulation.eulerCharacteristic
    4 request.targetSq positive periodFloor request.positive smooth green winding
  have sum_eq : samples.curvature + samples.geodesic + samples.corners =
      (samples.rawCurvature + samples.rawGeodesic + samples.rawCorners) / samples.divisorCache.value := by
    unfold curvature geodesic corners
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  unfold residualSq
  rw [sum_eq]
  exact normalized

end PeriodSamples

set_option genInjectivity false in
/-- A paid reading keeps both of its selected grids and the original signed observations. -/
structure PaidPeriodReading (region : Region prepared inside) (metric : Field) (request : Observation.Request) where
  /-- The selected quarter-period quadrature grid. -/
  grid : QuarterPeriod.Quadrature
  /-- The selected boundary clock quadrature grid. -/
  clock : QuarterPeriod.Quadrature
  /-- The retained signed period samples on those grids. -/
  samples : PeriodSamples region metric grid clock clock.depth
  /-- The retained samples satisfy the requested squared error bound. -/
  within : samples.residualSq < request.targetSq

namespace PeriodSources

/-- Check the independent Green and winding allowances at the supplied common depths. -/
private def firstPaid (sources : PeriodSources layout metric) (region : Region prepared inside)
    (request : Observation.Request) : List Nat → Option (PaidPeriodReading region metric request)
  | [] => none
  | depth :: remaining =>
    let grid := QuarterPeriod.Quadrature.build depth
    let samples := (PeriodSamples.observeFrom region sources grid grid grid.depth).val
    let allowance := Square.pairTarget 4 1 request.targetSq
    if paid : Fraction.abs (samples.rawCurvature + samples.rawConnection) ≤ allowance ∧
        Fraction.abs (samples.rawAngular + samples.rawCorners -
          (layout.triangulation.eulerCharacteristic : Rational) * samples.divisorCache.value) ≤ allowance then
      some ⟨grid, grid, samples, samples.paid request paid.1 paid.2⟩
    else firstPaid sources region request remaining

/-- Use initial shared grids when their independent residuals pay the supplied accuracy.

The fallback is a complete reading of the same original region and
metric. It runs when none of the four initial common grids pays both
residuals with the actual retained observations.
-/
@[noinline] def readWithInitialGrids (sources : PeriodSources layout metric) (region : Region prepared inside)
    (request : Observation.Request) (fallback : Unit → PaidPeriodReading region metric request) :
    PaidPeriodReading region metric request :=
  match firstPaid sources region request [0, 1, 2, 3] with
  | some reading => reading
  | none => fallback ()

end PeriodSources

set_option genInjectivity false in
/-- A finite comparison with the original sewn Euler count at the requested squared error.

Both cases retain the exact constituent observations obtained with the
same original period, spatial mesh depth and directed boundary clock.
-/
inductive PeriodOutcome (region : Region prepared inside) (metric : Field)
    (grid clock : QuarterPeriod.Quadrature) (spatial : Nat) (request : Observation.Request) where
  /-- The retained finite signed sum pays the original squared request. -/
  | paid (samples : PeriodSamples region metric grid clock spatial) (within : samples.residualSq < request.targetSq)
  /-- The retained finite observations do not yet pay the original squared request. -/
  | inconclusive (samples : PeriodSamples region metric grid clock spatial)
      (outside : request.targetSq ≤ samples.residualSq)

/-- Check a squared request against the original signed samples already retained on the sewn region. -/
def PeriodSamples.check (samples : PeriodSamples region metric grid clock spatial)
    (request : Observation.Request) : PeriodOutcome region metric grid clock spatial request :=
  if within : samples.residualSq < request.targetSq then .paid samples within
  else .inconclusive samples (Arithmetic.le_of_not_gt_direct within)

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing
