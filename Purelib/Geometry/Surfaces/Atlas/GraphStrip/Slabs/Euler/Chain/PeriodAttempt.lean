module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Euler.Chain.PeriodReading
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Enclosure
import Purelib.Geometry.Plane.Metric.Connection.Expressions
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Tagged
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Uniform
import Purelib.Approximation.Rational.Request.Square

/-! # Exact comparisons of bounded observations of the original strip metric -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Rational.Request
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Geometry.Plane.Metric (Connection Curvature Field)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {strip : GraphStrip} {cuts : List Rational} {depth : Nat}
variable {checked : Prepared strip cuts depth} {metric : Field}

set_option genInjectivity false in
/-- The three finite subdivision depths for a caller's original sample attempt. -/
public structure PeriodEulerDepths where
  /-- The shared auxiliary turning-period depth. -/
  period : Nat
  /-- The depth shared by the native chart and independent physical meshes. -/
  spatial : Nat
  /-- The depth of the original directed side and corner clock. -/
  clock : Nat

namespace PeriodEulerSources

/-- Read the original physical curvature at active strip tags, and zero elsewhere. -/
public def maskedPhysicalCurvature {grid : QuarterPeriod.Quadrature}
    (saved : PeriodEulerSources checked metric grid) (tag : Canonical) : Rational :=
  if strip.Contains ⟨tag.re, tag.im⟩ then saved.physicalCurvature tag else 0

end PeriodEulerSources

set_option genInjectivity false in
/-- The three exact cached discrepancies of one bounded graph-strip sample attempt. -/
public structure PeriodEulerResiduals {grid : QuarterPeriod.Quadrature}
    {sources : PeriodEulerSources checked metric grid} (signed : PeriodEulerSamples sources)
    {enclosure : PhysicalEnclosure strip} {spatial : Nat}
    (physical : Mesh.Observation (Mesh.uniform enclosure.box spatial) sources.maskedPhysicalCurvature) where
  /-- The absolute raw discrepancy of the original area and connection observations. -/
  green : Rational
  /-- The exact Green discrepancy is formed from the cached native area and connection terms. -/
  green_eq : green = Fraction.abs (signed.curvature.total + signed.connection)
  /-- The absolute discrepancy of the retained turning word from the expected Euclidean full turns. -/
  winding : Rational
  /-- The exact winding discrepancy uses the original Euler count and period grid. -/
  winding_eq : winding = Fraction.abs (signed.angular + signed.corner -
    (checked.slabs.triangulation.eulerCharacteristic : Rational) * sources.fullTurnDenominator)
  /-- The square of the raw discrepancy of the original native and physical samples. -/
  physicalSq : Rational
  /-- The exact squared discrepancy uses the same independently masked physical cache. -/
  physicalSq_eq : physicalSq = (signed.curvature.total - physical.total) ^ 2

set_option genInjectivity false in
/-- The retained metric admission, physical enclosure, period grid and derived sources for a sample attempt. -/
public structure PeriodEulerSampleSetup (checked : Prepared strip cuts depth) (metric : Field) where
  /-- The exact admission of the original caller-selected metric. -/
  admission : MetricAdmission strip metric
  /-- The actual physical rectangle containing the original strip. -/
  enclosure : PhysicalEnclosure strip
  /-- The one auxiliary period grid used by all observations. -/
  grid : QuarterPeriod.Quadrature
  /-- The original metric's chart, curvature and boundary sources. -/
  sources : PeriodEulerSources checked metric grid

set_option genInjectivity false in
/-- Depth and mesh agreement laws for `PeriodEulerSampleAttempt`. -/
public structure PeriodEulerSampleLaws (depths : PeriodEulerDepths) {grid : QuarterPeriod.Quadrature}
    {sources : PeriodEulerSources checked metric grid} (signed : PeriodEulerSamples sources)
    (clock : QuarterPeriod.Quadrature) : Prop where
  /-- The grid uses the supplied period depth. -/
  period_eq : grid.depth = depths.period
  /-- The native curvature observation uses the original chart mesh at the supplied depth. -/
  native_eq : signed.mesh = Mesh.uniform strip.box depths.spatial
  /-- The clock uses the supplied boundary depth. -/
  clockDepth_eq : clock.depth = depths.clock
  /-- The original boundary readings use the actual retained clock cells. -/
  clock_eq : signed.clock = clock.cells

set_option genInjectivity false in
/-- Actual original metric observations and exact residuals at the supplied finite depths.

The original chart mesh and the separately tagged physical rectangle share
a depth. The auxiliary period and boundary clock use their own supplied
depths. The three stored discrepancies concern these exact observations.
-/
public structure PeriodEulerSampleAttempt (checked : Prepared strip cuts depth) (metric : Field)
    (depths : PeriodEulerDepths) where
  /-- The retained metric admission, physical enclosure, period grid and derived sources. -/
  setup : PeriodEulerSampleSetup checked metric
  /-- The original native curvature and signed boundary terms. -/
  signed : PeriodEulerSamples setup.sources
  /-- The actual original side and corner clock. -/
  clock : QuarterPeriod.Quadrature
  /-- The independently observed, masked physical curvature on its own original tags. -/
  physical : Mesh.Observation (Mesh.uniform setup.enclosure.box depths.spatial) setup.sources.maskedPhysicalCurvature
  /-- The three cached exact discrepancies of these original observations. -/
  residuals : PeriodEulerResiduals signed physical
  /-- Depth and mesh agreement laws for the retained observations. -/
  laws : PeriodEulerSampleLaws depths signed clock

namespace PeriodEulerSampleAttempt

variable {depths : PeriodEulerDepths}

/-- The exact admission of the original caller-selected metric. -/
public abbrev admission (attempt : PeriodEulerSampleAttempt checked metric depths) : MetricAdmission strip metric :=
  attempt.setup.admission

/-- The actual physical rectangle containing the original strip. -/
public abbrev enclosure (attempt : PeriodEulerSampleAttempt checked metric depths) : PhysicalEnclosure strip :=
  attempt.setup.enclosure

/-- The one auxiliary period grid used by all observations. -/
public abbrev grid (attempt : PeriodEulerSampleAttempt checked metric depths) : QuarterPeriod.Quadrature :=
  attempt.setup.grid

/-- The original metric's chart, curvature and boundary sources. -/
public abbrev sources (attempt : PeriodEulerSampleAttempt checked metric depths) :
    PeriodEulerSources checked metric attempt.grid :=
  attempt.setup.sources

/-- The grid uses the supplied period depth. -/
public theorem period_eq (attempt : PeriodEulerSampleAttempt checked metric depths) :
    attempt.grid.depth = depths.period :=
  attempt.laws.period_eq

/-- The native curvature observation uses the original chart mesh at the supplied depth. -/
public theorem native_eq (attempt : PeriodEulerSampleAttempt checked metric depths) :
    attempt.signed.mesh = Mesh.uniform strip.box depths.spatial :=
  attempt.laws.native_eq

/-- The clock uses the supplied boundary depth. -/
public theorem clockDepth_eq (attempt : PeriodEulerSampleAttempt checked metric depths) :
    attempt.clock.depth = depths.clock :=
  attempt.laws.clockDepth_eq

/-- The original boundary readings use the actual retained clock cells. -/
public theorem clock_eq (attempt : PeriodEulerSampleAttempt checked metric depths) :
    attempt.signed.clock = attempt.clock.cells :=
  attempt.laws.clock_eq

/-- Observe the caller's original metric and strip once at each of the three supplied depths. -/
@[noinline] public def observe (checked : Prepared strip cuts depth) (metric : Field)
    (admission : MetricAdmission strip metric) (depths : PeriodEulerDepths) :
    PeriodEulerSampleAttempt checked metric depths := by
  let enclosing := checked.enclosingBox
  let grid := QuarterPeriod.Quadrature.build depths.period
  let chart := RationalMap.Expressions.ofMap strip.forward
  let partials := Field.Expressions.ofMetric metric
  let connection := Connection.Expressions.ofPartials partials
  let curvature := Curvature.Expressions.ofConnection connection
  let sources := PeriodEulerSources.ofExpressions checked admission grid enclosing.box
    (fun point inside => contains_in_rect enclosing.across enclosing.encloses ⟨point.x, point.y⟩ inside)
    chart curvature
  let mesh := Mesh.uniform strip.box depths.spatial
  let area := mesh.observe sources.nativeCurvature
  let clock := QuarterPeriod.Quadrature.build depths.clock
  let signed := PeriodEulerSamples.observe sources area clock.cells
  let physical := (Mesh.uniform enclosing.box depths.spatial).observe sources.maskedPhysicalCurvature
  let count := (checked.slabs.triangulation.eulerCharacteristic : Rational)
  let residuals : PeriodEulerResiduals signed physical :=
    ⟨Fraction.abs (signed.curvature.total + signed.connection), rfl,
      Fraction.abs (signed.angular + signed.corner - count * sources.fullTurnDenominator), rfl,
      (signed.curvature.total - physical.total) ^ 2, rfl⟩
  exact ⟨⟨admission, enclosing, grid, sources⟩, signed, clock, physical, residuals,
    ⟨QuarterPeriod.Quadrature.build_depth _, PeriodEulerSamples.observe_mesh area clock.cells,
      QuarterPeriod.Quadrature.build_depth _, PeriodEulerSamples.observe_clock area clock.cells⟩⟩

/-- The two exact raw comparisons pay the requested squared error against the original Euler count. -/
public theorem paid (attempt : PeriodEulerSampleAttempt checked metric depths) (request : Observation.Request)
    (threshold : Rational) (threshold_eq : threshold = Square.pairTarget 4 1 request.targetSq)
    (green : attempt.residuals.green ≤ threshold) (winding : attempt.residuals.winding ≤ threshold) :
    (attempt.signed.curvatureTurns + attempt.signed.geodesicTurns + attempt.signed.cornerTurns -
      (checked.slabs.triangulation.eulerCharacteristic : Rational)) ^ 2 < request.targetSq := by
  have wound : Fraction.abs (attempt.signed.angular + attempt.signed.corner -
      (checked.slabs.triangulation.eulerCharacteristic : Rational) * attempt.sources.fullTurnDenominator) ≤
    threshold := attempt.residuals.winding_eq ▸ winding
  rw [attempt.sources.fullTurnDenominator_eq] at wound
  exact attempt.signed.paid request ((attempt.residuals.green_eq ▸ green).trans_eq threshold_eq)
    (wound.trans_eq threshold_eq)

end PeriodEulerSampleAttempt

set_option genInjectivity false in
/-- Exact payment or an inconclusive finite sample attempt at the original depths.

Both cases return the original observations. An inconclusive attempt
retains each exact comparison and evidence that at least one failed.
-/
public inductive PeriodEulerSampleOutcome (checked : Prepared strip cuts depth) (metric : Field)
    (request : Observation.Request) (depths : PeriodEulerDepths) where
  /-- Both Euler comparisons and the independent physical curvature discrepancy pay the request. -/
  | paid (attempt : PeriodEulerSampleAttempt checked metric depths)
      (threshold : Rational) (threshold_eq : threshold = Square.pairTarget 4 1 request.targetSq)
      (green : attempt.residuals.green ≤ threshold) (winding : attempt.residuals.winding ≤ threshold)
      (physical : attempt.residuals.physicalSq < request.targetSq)
  /-- Retain all checked comparisons and the failing condition at these original depths. -/
  | inconclusive (attempt : PeriodEulerSampleAttempt checked metric depths)
      (threshold : Rational) (threshold_eq : threshold = Square.pairTarget 4 1 request.targetSq)
      (green : Decidable (attempt.residuals.green ≤ threshold))
      (winding : Decidable (attempt.residuals.winding ≤ threshold))
      (physical : Decidable (attempt.residuals.physicalSq < request.targetSq))
      (failed : ¬ (attempt.residuals.green ≤ threshold ∧ attempt.residuals.winding ≤ threshold ∧
        attempt.residuals.physicalSq < request.targetSq))

namespace PeriodEulerSampleAttempt

/-- Check a new request against the same cached original samples and discrepancies. -/
public def check {depths : PeriodEulerDepths} (attempt : PeriodEulerSampleAttempt checked metric depths)
    (request : Observation.Request) : PeriodEulerSampleOutcome checked metric request depths :=
  let threshold := Square.pairTarget 4 1 request.targetSq
  let green : Decidable (attempt.residuals.green ≤ threshold) := inferInstance
  let winding : Decidable (attempt.residuals.winding ≤ threshold) := inferInstance
  let physical : Decidable (attempt.residuals.physicalSq < request.targetSq) := inferInstance
  match green, winding, physical with
  | .isFalse outside, w, p => .inconclusive attempt threshold rfl (.isFalse outside) w p (fun paid => outside paid.1)
  | .isTrue g, .isFalse outside, p =>
    .inconclusive attempt threshold rfl (.isTrue g) (.isFalse outside) p (fun paid => outside paid.2.1)
  | .isTrue g, .isTrue w, .isFalse outside =>
    .inconclusive attempt threshold rfl (.isTrue g) (.isTrue w) (.isFalse outside) (fun paid => outside paid.2.2)
  | .isTrue g, .isTrue w, .isTrue p => .paid attempt threshold rfl g w p

end PeriodEulerSampleAttempt

/-- Observe the original admitted metric at the supplied depths and check its exact discrepancies. -/
@[noinline] public def Prepared.tryPeriodEulerSamples (checked : Prepared strip cuts depth) (metric : Field)
    (admission : MetricAdmission strip metric) (request : Observation.Request) (depths : PeriodEulerDepths) :
    PeriodEulerSampleOutcome checked metric request depths :=
  (PeriodEulerSampleAttempt.observe checked metric admission depths).check request

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs
