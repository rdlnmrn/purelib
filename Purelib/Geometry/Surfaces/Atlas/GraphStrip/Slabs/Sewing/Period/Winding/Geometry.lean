module

public import Purelib.Geometry.Plane.Metric.Turning.Period.Budget
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Preparation
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Metric
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Period.Winding.Calibration
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Winding.Preparation
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Period.Winding.Native
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Period

/-! # Retain the original metric-free winding across readings of the same surface -/

public section

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing

open Purelib.Approximation.Gaussian
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Field)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)

variable {bankCount vertexCount : Nat}
  {strips : Fin bankCount → GraphStrip} {cuts : Fin bankCount → List Rational}
  {points : Fin vertexCount → Point Rational} {layout : Sewing strips cuts points}
  {identifications : layout.Identifications} {prepared : layout.Preparation identifications}
  {inside : Point Rational → Prop} {region : Region prepared inside}

set_option genInjectivity false in
/-- The original unframed boundary scans and their checked topological total.

The total uses the same oriented components as the original exterior
traversal. The count is the Euler characteristic of the original sewn
triangulation and requires no metric.
-/
structure BoundaryJets.TopologicalWinding {accepted : prepared.Accepted} (jets : BoundaryJets prepared accepted) where
  /-- The actual original boundary side and corner directions. -/
  scans : ∀ item, Comparison (jets.nativeSourceEdge item) 1
  /-- The original components add to the Euler characteristic of the same surface. -/
  euler : (jets.boundary.decomposition.components.map (jets.componentCharge scans)).foldl Int.add 0 =
    layout.triangulation.eulerCharacteristic

set_option genInjectivity false in
/-- The unframed winding and the same original occurrence and exterior caches it used. -/
structure NativeWinding (region : Region prepared inside) where
  /-- The complete original directed jet bank. -/
  occurrences : EdgeJetBank layout
  /-- The retained checked exterior used by the native and metric readings. -/
  exterior : BoundaryJets prepared region.accepted
  /-- The exterior is the original selection from that very occurrence bank. -/
  exterior_eq : exterior = occurrences.exterior prepared region.accepted
  /-- The original metric-free winding uses this retained exterior. -/
  winding : exterior.TopologicalWinding

namespace NativeWinding

/-- Read the original signed components in their retained boundary order. -/
def componentCharges (native : NativeWinding region) : List Int :=
  native.exterior.boundary.decomposition.components.map (native.exterior.componentCharge native.winding.scans)

/-- The stored component charges read precisely the original boundary component list and scans. -/
theorem componentCharges_original (native : NativeWinding region) :
    native.componentCharges =
      native.exterior.boundary.decomposition.components.map (native.exterior.componentCharge native.winding.scans) :=
  (rfl)

/-- The metric-free total of those exact original charges is the sewn Euler characteristic. -/
theorem componentCharges_euler (native : NativeWinding region) :
    native.componentCharges.foldl Int.add 0 = layout.triangulation.eulerCharacteristic :=
  native.winding.euler

/-- An accuracy-driven reading retains both selected grids and the original paid signed samples. -/
abbrev Reading (region : Region prepared inside) (metric : Field) (request : Observation.Request) :=
  PaidPeriodReading region metric request

/-- Read with the physical enclosure already computed for the checked original chart banks. -/
@[noinline] private def readIn (native : NativeWinding region) (banks : CheckedBanks layout)
    (ambient : {box : Box // ∀ bank point, (strips bank).Contains point → box.Contains ⟨point.x, point.y⟩})
    (metric : Field) (admission : ∀ bank, MetricAdmission (strips bank) metric) (request : Observation.Request) :
    Reading region metric request := by
  let sources := PeriodSources.ofEdgeJets native.occurrences metric admission
  apply sources.readWithInitialGrids region request
  intro _
  let bounds := PeriodSources.Green.ofBanks sources banks ambient.val ambient.property
  have original : sources.exteriorJets region = native.exterior :=
    (congrArg (fun jets => jets.exterior prepared region.accepted)
      (PeriodSources.ofEdgeJets_occurrences native.occurrences metric admission)).trans native.exterior_eq.symm
  let winding : (sources.exteriorJets region).TopologicalWinding := original.symm ▸ native.winding
  let calibration := PeriodSources.ExteriorWinding.ofNative sources region banks ambient.val ambient.property
    winding.scans winding.euler
  exact calibration.read bounds request

/-- Read the three signed contributions using any admitted metric and the same original geometry.

The checked chart banks supply a physical enclosing box and all geometric
floors. The selected metric is applied to the exact retained jets whose
unframed winding gives the topological count.
-/
@[noinline] def read (native : NativeWinding region) (banks : CheckedBanks layout) (metric : Field)
    (admission : ∀ bank, MetricAdmission (strips bank) metric) (request : Observation.Request) :
    Reading region metric request :=
  let ambient := banks.enclosure
  readIn native banks ambient metric admission request

/-- Read the displayed original signed total in common full-turn units. -/
@[expose] def Reading.total {metric : Field} {request : Observation.Request} (reading : Reading region metric request) :
    Rational :=
  let samples := reading.samples
  samples.curvature + samples.geodesic + samples.corners

/-- Reserve one quarter of the squared comparison error for an original metric reading. -/
abbrev metricComparisonRequest := Plane.Metric.Turning.Period.Budget.quarterRequest

/-- Read two admitted metrics of the same certified surface at one shared comparison request.

Both values keep their original metric and signed terms. Their squared
total difference is paid through the same independently counted Euler
characteristic, using quarter-size requests and the retained enclosure.
-/
@[noinline] def compareMetrics (native : NativeWinding region) (banks : CheckedBanks layout)
    (first : Field) (firstAdmission : ∀ bank, MetricAdmission (strips bank) first)
    (last : Field) (lastAdmission : ∀ bank, MetricAdmission (strips bank) last) (request : Observation.Request) :
    (left : Reading region first (metricComparisonRequest request)) ×
      {right : Reading region last (metricComparisonRequest request) //
        (left.total - right.total) ^ 2 < request.targetSq} :=
  let ambient := banks.enclosure
  let localRequest := metricComparisonRequest request
  let left := readIn native banks ambient first firstAdmission localRequest
  let right := readIn native banks ambient last lastAdmission localRequest
  ⟨left, right, left.samples.metricTotals_sub_sq_lt right.samples request.targetSq left.within right.within⟩

/-- An admitted outcome contributes a paid reading, while the retained check describes either obstruction. -/
abbrev MetricReading {metric : Field} {depth : Nat} {saved : MetricInspection region metric depth}
    (outcome : saved.Outcome) (request : Observation.Request) : Type 2 :=
  match outcome with
  | .certified _ => Reading region metric request
  | .invalid .. => PUnit.{3}
  | .inconclusive .. => PUnit.{3}

set_option genInjectivity false in
/-- A bounded metric inspection, its outcome, and its paid reading when certified. -/
structure ReadyMetricAttempt (region : Region prepared inside) (metric : Field) (depth : Nat)
    (request : Observation.Request) : Type 2 where
  /-- The retained finite metric inspection of every original bank at the requested depth. -/
  saved : MetricInspection region metric depth
  /-- The verified admission, exclusion, or inconclusive outcome of that inspection. -/
  outcome : saved.Outcome
  /-- The paid period reading when the metric inspection is certified. -/
  reading : MetricReading outcome request

/-- Inspect the selected metric at the supplied finite depth and read from its exact successful floors.

Every outcome keeps the original stored bank inspections. A violated
metric condition keeps its point witness, and an inconclusive inspection
keeps the same ordered unresolved obligations.
-/
@[noinline] def tryRead (native : NativeWinding region) (banks : CheckedBanks layout) (metric : Field)
    (depth : Nat) (request : Observation.Request) :
    ReadyMetricAttempt region metric depth request :=
  let checked := region.prepareMetric metric depth
  match checked.2 with
  | .certified paid => ⟨checked.1, .certified paid, native.read banks metric (checked.1.admission paid) request⟩
  | .invalid bank witness original => ⟨checked.1, .invalid bank witness original, PUnit.unit⟩
  | .inconclusive reports original remaining noInvalid =>
    ⟨checked.1, .inconclusive reports original remaining noInvalid, PUnit.unit⟩

end NativeWinding

set_option genInjectivity false in
/-- A metric-free preparation retains the actual chart and boundary inspection outcomes.

Successful preparation certifies the original native winding of the
surface. Its failure branches keep the attempted original charts or an
exact antipodal joint where the directed affine corner scan is singular.
-/
inductive WindingPreparation (region : Region prepared inside) (depth : Nat) where
  /-- All original charts and the native exterior winding have been certified. -/
  | ready (inspection : BankInspection layout depth) (paid : inspection.Certified) (native : NativeWinding region)
  /-- The original finite chart inspection has unresolved banks. -/
  | chartsUnresolved (inspection : BankInspection layout depth) (banks : List (Fin bankCount))
      (original : banks = inspection.unresolved) (nonempty : 0 < banks.length)
  /-- At this original joint the affine tangent connector passes through zero. -/
  | antipodal (inspection : BankInspection layout depth) (paid : inspection.Certified)
      (occurrences : EdgeJetBank layout) (sides : EdgeJetBank.NativeScans occurrences)
      (index : Fin layout.triangulation.boundary.length)
      (original : (occurrences.exterior prepared region.accepted).Antipodal
        (sides.exterior (accepted := region.accepted)) index)

/-- Compute the complete native winding from the accepted original region.

The ordinary finite chart inspection supplies chart and tangent floors.
The stored exterior rays are checked before constructing their affine
corner scans. Their whole winding theorem uses the original cell and
vertex incidence to identify the independent Euler count.
-/
@[noinline] def Region.prepareWinding (region : Region prepared inside) (depth : Nat) :
    WindingPreparation region depth := by
  let checked := region.inspectBanks depth
  match checked.2 with
  | .unresolved banks original nonempty => exact .chartsUnresolved checked.1 banks original nonempty
  | .certified paid =>
    let charts := checked.1.checked paid
    let occurrences := EdgeJetBank.ofLayout layout
    let sides := EdgeJetBank.NativeScans.ofBanks occurrences charts
    let exterior := occurrences.exterior prepared region.accepted
    let exteriorSides := sides.exterior (accepted := region.accepted)
    match exterior.checkCorners exteriorSides with
    | .invalid index failed =>
      exact .antipodal checked.1 paid occurrences sides index
        (BoundaryJets.antipodal_of_failed exteriorSides index failed)
    | .valid allowed =>
      let corners := exterior.nativeCorners exteriorSides allowed
      let scans := exterior.retainNativeScans exteriorSides corners
      have selected (index : Fin layout.triangulation.boundary.length) :
          (scans (.inl index)).traversal.turn =
            (sides.atCorner (layout.incidence.property.boundaryCorner index)).traversal.turn :=
        sides.exterior_turn (accepted := region.accepted) index
      have total := EdgeJetBank.nativeCharges_eq_euler region occurrences scans sides.atCorner selected
        (fun index => allowed index)
      exact .ready checked.1 paid ⟨occurrences, exterior, rfl, scans, total⟩

namespace WindingPreparation

/-- The selected geometry produces a bounded metric attempt after success. -/
abbrev MetricAttempt {chartDepth : Nat} (geometry : WindingPreparation region chartDepth)
    (metric : Field) (metricDepth : Nat) (request : Observation.Request) : Type 2 :=
  match geometry with
  | .ready .. => NativeWinding.ReadyMetricAttempt region metric metricDepth request
  | .chartsUnresolved .. => PUnit.{3}
  | .antipodal .. => PUnit.{3}

/-- Inspect a field and read using the exact preparation of the original geometry. -/
def tryMetric {chartDepth : Nat} (geometry : WindingPreparation region chartDepth)
    (metric : Field) (metricDepth : Nat) (request : Observation.Request) :
    geometry.MetricAttempt metric metricDepth request :=
  match geometry with
  | .ready charts paid native => native.tryRead (charts.checked paid) metric metricDepth request
  | .chartsUnresolved .. => PUnit.unit
  | .antipodal .. => PUnit.unit

end WindingPreparation

/-- Prepare the original region, inspect the caller's metric and read the requested Euler result. -/
def Region.tryReadPeriod (region : Region prepared inside) (chartDepth : Nat) (metric : Field)
    (metricDepth : Nat) (request : Observation.Request) :
    (geometry : WindingPreparation region chartDepth) × geometry.MetricAttempt metric metricDepth request :=
  let geometry := region.prepareWinding chartDepth
  ⟨geometry, geometry.tryMetric metric metricDepth request⟩

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing

end
