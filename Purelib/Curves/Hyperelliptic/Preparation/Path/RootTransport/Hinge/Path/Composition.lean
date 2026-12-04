module

public import Purelib.Curves.Hyperelliptic.Preparation.Path.RootTransport.Hinge.Path.Charts
import Purelib.Geometry.Rational.Affine

/-! # Ordered word composition on an original affine path -/

namespace Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat (Interval)
open Purelib.Geometry.Rational
open Purelib.Polynomial.Dense.Bivariate.Basic (DenseBivariate)
open Purelib.RootIsolation.Owner.Family.Basic (OwnerFamily)
open RootHinge (WordComparison appendWords RefinedNormalization)
open RootFamilyTrace (Projected)
open RootFamilyTrace.Projected (PhaseTransport)
open RootFamilyTrace.Projected.PhaseTransport (WordTransport)

namespace AffineChain

/-- Count the actual affine occurrences in the original ordered path. -/
private def length {family : DenseBivariate Canonical} {start finish : Canonical}
    (path : AffineChain family start finish) : Nat :=
  match path with
  | .nil _ => 0
  | .cons _ _ tail => Nat.succ tail.length
termination_by structural path

end AffineChain

namespace RootHinge.Following.ChartTransport

variable {family : DenseBivariate Canonical} {count : Nat}

/-- A word reader for chart suffixes with the given exact count of original affine occurrences. -/
private abbrev Reader (family : DenseBivariate Canonical) (count length : Nat) :=
  {origin direction : Canonical} → {interval : Interval.Bounds} →
    {previous : Prepared family origin direction interval} →
    {fibre : RootFibre previous interval.upper} →
    {owners : OwnerFamily (previous.polynomialAt interval.upper) count} →
    {start finish : Canonical} → {path : AffineChain family start finish} →
    {arrival : Affine.line origin direction interval.upper = start} →
    {attempt : Following family count fibre owners path arrival} → {incoming : OwnerChart owners} →
    ChartTransport family count attempt incoming → length = path.length → Option (WordComparison count)

/-- Read one original paid junction and cell bank before a reader for the exact remaining suffix. -/
private def readStep (length : Nat) (restWords : Reader family count length) : Reader family count length.succ :=
  fun transport =>
    match transport with
    | .nil _ => fun impossible => Nat.noConfusion impossible
    | .blocked _ _ => fun _ => none
    | .continued _ junction _ _ _ signed _ _ _ rest => fun full =>
      let hinge : Option (WordComparison count) := RefinedNormalization.words? junction.2
      let cells : Option (WordComparison count) := WordTransport.words? signed
      appendWords [hinge, cells, restWords rest (Nat.succ.inj full)]

/-- Compose a finite original chart suffix using its exact length. -/
private def readAll : (length : Nat) → Reader family count length
  | 0 => fun _ _ => some ⟨[], ⟨[], .refl []⟩⟩
  | n + 1 => readStep n (@readAll n)

/-- Compose paid words from every original attempted junction and cell of the exact suffix. -/
public def words? {origin direction : Canonical} {interval : Interval.Bounds}
    {previous : Prepared family origin direction interval}
    {fibre : RootFibre previous interval.upper}
    {owners : OwnerFamily (previous.polynomialAt interval.upper) count}
    {start finish : Canonical} {path : AffineChain family start finish}
    {arrival : Affine.line origin direction interval.upper = start}
    {attempt : Following family count fibre owners path arrival} {incoming : OwnerChart owners}
    (transport : ChartTransport family count attempt incoming) : Option (WordComparison count) :=
  readAll path.length transport rfl

/-- The retained terminal chart contributes the empty word pair. -/
public theorem words?_nil {origin direction point : Canonical} {interval : Interval.Bounds}
    {previous : Prepared family origin direction interval}
    {fibre : RootFibre previous interval.upper}
    {owners : OwnerFamily (previous.polynomialAt interval.upper) count}
    {arrival : Affine.line origin direction interval.upper = point} (incoming : OwnerChart owners) :
    words? (ChartTransport.nil (fibre := fibre) (arrival := arrival) incoming) =
      some ⟨[], ⟨[], .refl []⟩⟩ := (rfl)

/-- The word fold stops at an obstruction on the exact original affine occurrence. -/
public theorem words?_blocked {origin direction nextOrigin nextDirection start finish : Canonical}
    {interval nextInterval : Interval.Bounds} {previous : Prepared family origin direction interval}
    {fibre : RootFibre previous interval.upper}
    {owners : OwnerFamily (previous.polynomialAt interval.upper) count}
    {data : Prepared family nextOrigin nextDirection nextInterval}
    {meeting : start = Affine.line nextOrigin nextDirection nextInterval.lower}
    {arrival : Affine.line origin direction interval.upper = start}
    {tail : AffineChain family (Affine.line nextOrigin nextDirection nextInterval.upper) finish}
    (incoming : OwnerChart owners) (obstruction : data.ExactObstruction) :
    words? (ChartTransport.blocked (fibre := fibre) (meeting := meeting) (arrival := arrival)
      (tail := tail) incoming obstruction) = none := (rfl)

/-- At the actual next affine occurrence, compose its junction, its own cells and the original suffix in that order. -/
public theorem words?_continued {origin direction nextOrigin nextDirection start finish : Canonical}
    {interval nextInterval : Interval.Bounds} {previous : Prepared family origin direction interval}
    {fibre : RootFibre previous interval.upper}
    {owners : OwnerFamily (previous.polynomialAt interval.upper) count}
    {data : Prepared family nextOrigin nextDirection nextInterval}
    {meeting : start = Affine.line nextOrigin nextDirection nextInterval.lower}
    {arrival : Affine.line origin direction interval.upper = start}
    {tail : AffineChain family (Affine.line nextOrigin nextDirection nextInterval.upper) finish}
    {retained : {next : Prepared family nextOrigin nextDirection nextInterval // next.Regular}}
    {leg : RootHinge.Leg fibre owners (arrival.trans meeting) retained.val}
    {following : Following family count leg.terminalFibre leg.terminalOwners tail rfl}
    (incoming : OwnerChart owners) (junction : leg.SeamedChange) (junction_eq : junction = leg.junction incoming)
    (inside : PhaseTransport (leg.baseline.forProjection count) count leg.charts)
    (inside_eq : inside = leg.charts.preparePhases)
    (signed : WordTransport (leg.baseline.forProjection count) count inside)
    (signed_eq : signed = inside.prepareWords)
    (terminal : OwnerChart leg.terminalOwners) (terminal_eq : terminal = leg.terminalChart)
    (rest : ChartTransport family count following terminal) :
    words? (ChartTransport.continued (data := data) (meeting := meeting) (arrival := arrival)
      incoming junction junction_eq inside inside_eq signed signed_eq terminal terminal_eq rest) =
      appendWords [RefinedNormalization.words? junction.2, WordTransport.words? signed, rest.words?] := (rfl)

end RootHinge.Following.ChartTransport

namespace RootContinuation

variable {family : DenseBivariate Canonical} {origin direction : Canonical} {interval : Interval.Bounds}
  {initial : Prepared family origin direction interval}
  {first : initial.RootContinuation}
  {charts : Projected first.budget (initial.polynomialAt interval.lower).natDegree first.trace first.initialFibre}
  {finish : Canonical} {path : AffineChain family (Affine.line origin direction interval.upper) finish}
  {following : RootHinge.Following family (initial.polynomialAt interval.lower).natDegree
    first.terminalFibre first.terminal.val path rfl}

/-- Compose the original first leg and every subsequent affine occurrence across their retained hinges.

Each junction contributes its words before the original cells of its new leg.
An empty suffix contributes the identity words.
If any part is unavailable, its original obstruction remains in the transport.
-/
public def PathChartTransport.words? (transport : PathChartTransport first charts following) :
    Option (WordComparison (initial.polynomialAt interval.lower).natDegree) :=
  appendWords [WordTransport.words? transport.firstWords, transport.rest.words?]

/-- Read the first original cell words before the words of the actual following path. -/
public theorem PathChartTransport.words?_eq (transport : PathChartTransport first charts following) :
    transport.words? = appendWords [WordTransport.words? transport.firstWords, transport.rest.words?] := (rfl)

end RootContinuation

end Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared
