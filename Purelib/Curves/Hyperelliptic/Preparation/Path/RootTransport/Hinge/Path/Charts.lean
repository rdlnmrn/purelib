module

public import Purelib.Curves.Hyperelliptic.Preparation.Path.RootTransport.Hinge.Path
public import Purelib.Curves.Hyperelliptic.Preparation.Path.RootTransport.Hinge.Phase.Words.TwoLegs
public import Purelib.Curves.Hyperelliptic.Preparation.Path.RootTransport.Projection.Trace.Words
import Purelib.Geometry.Rational.Affine

/-! # Chart transitions through an original finite affine path -/

namespace Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat (Interval)
open Purelib.Geometry.Rational
open Purelib.Polynomial.Dense.Bivariate.Basic (DenseBivariate)
open Purelib.RootIsolation.Owner.Family.Basic (OwnerFamily)
open RootFamilyTrace (Projected)
open RootFamilyTrace.Projected (PhaseTransport)
open RootFamilyTrace.Projected.PhaseTransport (WordTransport)

namespace RootHinge.Following

set_option genInjectivity false in
/-- Exact junction, phase-transport, word-transport and terminal-chart laws for `LegCharts`. -/
public structure LegChartsLaws {family : DenseBivariate Canonical} {count : Nat}
    (frame : IncomingFrame family count) {nextOrigin nextDirection : Canonical}
    {nextInterval : Interval.Bounds}
    {meeting : Affine.line frame.origin frame.direction frame.interval.upper =
      Affine.line nextOrigin nextDirection nextInterval.lower}
    {next : Prepared family nextOrigin nextDirection nextInterval}
    (leg : RootHinge.Leg frame.fibre frame.owners meeting next) (incoming : OwnerChart frame.owners)
    (junction : leg.SeamedChange)
    (inside : PhaseTransport (leg.baseline.forProjection count) count leg.charts)
    (signed : WordTransport (leg.baseline.forProjection count) count inside)
    (terminal : OwnerChart leg.terminalOwners) : Prop where
  /-- The stored junction is produced from the exact incoming chart. -/
  junction_eq : junction = leg.junction incoming
  /-- The stored phases are those of this leg's original projected trace. -/
  inside_eq : inside = leg.charts.preparePhases
  /-- The stored words are prepared from `inside`. -/
  signed_eq : signed = inside.prepareWords
  /-- The terminal chart is this leg's actual last chart. -/
  terminal_eq : terminal = leg.terminalChart

set_option genInjectivity false in
/-- Retained junction, cell phases, signed words, and terminal chart for one continued hinge leg. -/
public structure LegCharts {family : DenseBivariate Canonical} {count : Nat}
    (frame : IncomingFrame family count) {nextOrigin nextDirection : Canonical}
    {nextInterval : Interval.Bounds}
    {meeting : Affine.line frame.origin frame.direction frame.interval.upper =
      Affine.line nextOrigin nextDirection nextInterval.lower}
    {next : Prepared family nextOrigin nextDirection nextInterval}
    (leg : RootHinge.Leg frame.fibre frame.owners meeting next) (incoming : OwnerChart frame.owners) where
  /-- Seam-normalized junction between the incoming chart and this leg's first chart. -/
  junction : leg.SeamedChange
  /-- Ordered cell switches along this leg's paid projection charts. -/
  inside : PhaseTransport (leg.baseline.forProjection count) count leg.charts
  /-- Signed word comparisons at every cell of `inside`. -/
  signed : WordTransport (leg.baseline.forProjection count) count inside
  /-- Terminal chart handed off to the remaining affine path. -/
  terminal : OwnerChart leg.terminalOwners
  /-- Exact junction, phase-transport, word-transport and terminal-chart laws for this leg. -/
  laws : LegChartsLaws frame leg incoming junction inside signed terminal

namespace LegCharts

/-- The stored junction is produced from the exact incoming chart. -/
public theorem junction_eq {family : DenseBivariate Canonical} {count : Nat}
    {frame : IncomingFrame family count} {nextOrigin nextDirection : Canonical}
    {nextInterval : Interval.Bounds}
    {meeting : Affine.line frame.origin frame.direction frame.interval.upper =
      Affine.line nextOrigin nextDirection nextInterval.lower}
    {next : Prepared family nextOrigin nextDirection nextInterval}
    {leg : RootHinge.Leg frame.fibre frame.owners meeting next} {incoming : OwnerChart frame.owners}
    (charts : LegCharts frame leg incoming) :
    charts.junction = leg.junction incoming :=
  charts.laws.junction_eq

/-- The stored phases are those of this leg's original projected trace. -/
public theorem inside_eq {family : DenseBivariate Canonical} {count : Nat}
    {frame : IncomingFrame family count} {nextOrigin nextDirection : Canonical}
    {nextInterval : Interval.Bounds}
    {meeting : Affine.line frame.origin frame.direction frame.interval.upper =
      Affine.line nextOrigin nextDirection nextInterval.lower}
    {next : Prepared family nextOrigin nextDirection nextInterval}
    {leg : RootHinge.Leg frame.fibre frame.owners meeting next} {incoming : OwnerChart frame.owners}
    (charts : LegCharts frame leg incoming) :
    charts.inside = leg.charts.preparePhases :=
  charts.laws.inside_eq

/-- The stored words are prepared from `inside`. -/
public theorem signed_eq {family : DenseBivariate Canonical} {count : Nat}
    {frame : IncomingFrame family count} {nextOrigin nextDirection : Canonical}
    {nextInterval : Interval.Bounds}
    {meeting : Affine.line frame.origin frame.direction frame.interval.upper =
      Affine.line nextOrigin nextDirection nextInterval.lower}
    {next : Prepared family nextOrigin nextDirection nextInterval}
    {leg : RootHinge.Leg frame.fibre frame.owners meeting next} {incoming : OwnerChart frame.owners}
    (charts : LegCharts frame leg incoming) :
    charts.signed = charts.inside.prepareWords :=
  charts.laws.signed_eq

/-- The terminal chart is this leg's actual last chart. -/
public theorem terminal_eq {family : DenseBivariate Canonical} {count : Nat}
    {frame : IncomingFrame family count} {nextOrigin nextDirection : Canonical}
    {nextInterval : Interval.Bounds}
    {meeting : Affine.line frame.origin frame.direction frame.interval.upper =
      Affine.line nextOrigin nextDirection nextInterval.lower}
    {next : Prepared family nextOrigin nextDirection nextInterval}
    {leg : RootHinge.Leg frame.fibre frame.owners meeting next} {incoming : OwnerChart frame.owners}
    (charts : LegCharts frame leg incoming) :
    charts.terminal = leg.terminalChart :=
  charts.laws.terminal_eq

end LegCharts

set_option genInjectivity false in
/-- Exact original cell switches and paid junctions on one finite retained affine path.

Within each successful leg its phase transport follows the literal
paid cells. The preceding terminal chart and the next first chart
give one seam-normalized junction before that leg. The actual
terminal chart supplies the remaining original path's incoming chart.
-/
public inductive ChartTransport (family : DenseBivariate Canonical) (count : Nat) :
    {origin direction : Canonical} → {interval : Interval.Bounds} →
    {previous : Prepared family origin direction interval} →
    {fibre : RootFibre previous interval.upper} →
    {owners : OwnerFamily (previous.polynomialAt interval.upper) count} →
    {start finish : Canonical} → {path : AffineChain family start finish} →
    {arrival : Affine.line origin direction interval.upper = start} →
    Following family count fibre owners path arrival → OwnerChart owners → Type 3 where
  /-- The final endpoint retains its incoming chart and has no further switch. -/
  | nil {origin direction point : Canonical} {interval : Interval.Bounds}
      {previous : Prepared family origin direction interval}
      {fibre : RootFibre previous interval.upper}
      {owners : OwnerFamily (previous.polynomialAt interval.upper) count}
      {arrival : Affine.line origin direction interval.upper = point}
      (incoming : OwnerChart owners) :
      ChartTransport family count (.nil fibre owners arrival) incoming
  /-- A rejected original affine occurrence retains its original scalar obstruction and preceding chart. -/
  | blocked {frame : IncomingFrame family count} {step : PathStep family}
      {arrival : Affine.line frame.origin frame.direction frame.interval.upper = step.start}
      (incoming : OwnerChart frame.owners) (obstruction : step.data.ExactObstruction) :
      ChartTransport family count (Following.blocked frame step arrival obstruction) incoming
  /-- Retain the exact junction, all switches of this original leg, and the ordered original following comparisons. -/
  | continued {frame : IncomingFrame family count} {step : PathStep family}
      {arrival : Affine.line frame.origin frame.direction frame.interval.upper = step.start}
      {retained : {next : Prepared family step.origin step.direction step.interval // next.Regular}}
      {leg : RootHinge.Leg frame.fibre frame.owners (arrival.trans step.meeting) retained.val}
      {following : Following family count leg.terminalFibre leg.terminalOwners step.tail rfl}
      (incoming : OwnerChart frame.owners)
      (charts : LegCharts frame leg incoming)
      (rest : ChartTransport family count following charts.terminal) :
      ChartTransport family count
        (Following.continued frame step arrival retained leg following) incoming

variable {family : DenseBivariate Canonical} {count : Nat}

/-- Carry the exact incoming chart through the original affine attempt without rebuilding its fibre or chart choices. -/
public def prepareCharts {origin direction : Canonical} {interval : Interval.Bounds}
    {previous : Prepared family origin direction interval}
    {fibre : RootFibre previous interval.upper}
    {owners : OwnerFamily (previous.polynomialAt interval.upper) count}
    {start finish : Canonical} {path : AffineChain family start finish}
    {arrival : Affine.line origin direction interval.upper = start}
    (attempt : Following family count fibre owners path arrival) :
    (incoming : OwnerChart owners) → ChartTransport family count attempt incoming :=
  match attempt with
  | .nil _ _ _ => fun incoming => .nil incoming
  | .blocked _ _ _ obstruction => fun incoming => .blocked incoming obstruction
  | .continued _ _ _ _ leg tail => fun incoming =>
    let junction := leg.junction incoming
    let inside := leg.charts.preparePhases
    let signed := inside.prepareWords
    let terminal := leg.terminalChart
    .continued incoming ⟨junction, inside, signed, terminal, ⟨rfl, rfl, rfl, rfl⟩⟩ (prepareCharts tail terminal)

end RootHinge.Following

namespace RootContinuation

variable {family : DenseBivariate Canonical} {origin direction : Canonical} {interval : Interval.Bounds}
  {initial : Prepared family origin direction interval} (first : initial.RootContinuation)
  (charts : Projected first.budget (initial.polynomialAt interval.lower).natDegree first.trace first.initialFibre)
  {finish : Canonical} {path : AffineChain family (Affine.line origin direction interval.upper) finish}
  (following : RootHinge.Following family (initial.polynomialAt interval.lower).natDegree
    first.terminalFibre first.terminal.val path rfl)

set_option genInjectivity false in
/-- Keep the original first leg's cells with the junctions and cell switches of the retained tail. -/
public structure PathChartTransport where
  /-- The actual first leg's original ordered cell switches. -/
  firstPhases : PhaseTransport first.budget (initial.polynomialAt interval.lower).natDegree charts
  /-- The stored switches are those of the original projected trace. -/
  firstPhases_eq : firstPhases = charts.preparePhases
  /-- The first leg's original class results remain at their exact original cell indices. -/
  firstWords : WordTransport first.budget (initial.polynomialAt interval.lower).natDegree firstPhases
  /-- The original cell phases are the exact inputs of their saved signed comparisons. -/
  firstWords_eq : firstWords = firstPhases.prepareWords
  /-- The original first leg hands its actual last chart to the following trace. -/
  endpoint : OwnerChart first.terminal.val
  /-- The charged chart is the exact existing terminal chart on the same owner family. -/
  endpoint_eq : endpoint = first.terminalChart charts
  /-- The exact original suffix beginning with any first inter-leg chart junction. -/
  rest : RootHinge.Following.ChartTransport family (initial.polynomialAt interval.lower).natDegree following endpoint

/-- Assemble the actual first paid cells and all original following leg and cell boundaries. -/
public def preparePathCharts : PathChartTransport first charts following :=
  let endpoint := first.terminalChart charts
  let phases := charts.preparePhases
  ⟨phases, rfl, phases.prepareWords, rfl, endpoint, rfl, following.prepareCharts endpoint⟩

end RootContinuation

end Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared
