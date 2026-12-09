module

public import Purelib.Curves.Hyperelliptic.Preparation.Path.RootTransport.Hinge
public import Purelib.Curves.Hyperelliptic.Preparation.Path.Exact
import Purelib.Geometry.Rational.Affine
meta import Purelib.Elab.ConstructiveInjectivity

/-! # Continue the original terminal family along the next cleared affine leg -/

namespace Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat (Interval)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational
open Purelib.Polynomial.Dense.Bivariate
open Purelib.RootIsolation.Owner.Family.Basic (OwnerFamily)

variable {family : Basic.DenseBivariate Canonical} {origin direction nextOrigin nextDirection : Canonical}
  {interval nextInterval : Interval.Bounds}
  {first : Prepared family origin direction interval} {next : Prepared family nextOrigin nextDirection nextInterval}

/-- At the same physical parameter endpoint both original affine legs specialize the same table. -/
public theorem polynomialAt_sameEndpoint {left right : Rational}
    (meeting : Affine.line origin direction left = Affine.line nextOrigin nextDirection right) :
    first.polynomialAt left = next.polynomialAt right :=
  congrArg (fun parameter => Specialization.atInner parameter family) meeting

namespace RootHinge

set_option genInjectivity false in
/-- The regular interval, root enclosure, baseline budget, schedule and fibre route for a hinge leg. -/
public structure LegSetup (count : Nat) (next : Prepared family nextOrigin nextDirection nextInterval) where
  /-- The actual next interval has both original scalar floors. -/
  regular : next.Regular
  /-- One retained enclosure over this next original affine interval. -/
  bounds : next.RootBounds
  /-- The original next-leg budget before narrowing for all projection pairs. -/
  baseline : RootStepBudget bounds
  /-- The exact next-leg schedule after paying the narrowed radius. -/
  schedule : RootSchedule bounds (baseline.forProjection count).movement (baseline.forProjection count).floor
  /-- The exact next-leg fibre inputs at the retained original occurrences. -/
  route : RootFibreRoute (baseline.forProjection count) nextInterval.lower nextInterval.upper schedule.parts

set_option genInjectivity false in
/-- The next original affine leg, starting from the same labelled terminal owner family.

Its initial fibre reads the previous leg's original cached input and
elimination, while its new regular interval supplies its own bounds and
narrow chart radius. Every source restart and the full resulting route
and charts remain indexed by the exact preceding root labels.
-/
public structure Leg (previousFibre : RootFibre first interval.upper)
    {count : Nat} (owners : OwnerFamily (first.polynomialAt interval.upper) count)
    (meeting : Affine.line origin direction interval.upper = Affine.line nextOrigin nextDirection nextInterval.lower)
    (next : Prepared family nextOrigin nextDirection nextInterval) where
  /-- The regular interval, root enclosure, baseline budget, schedule and fibre route of this next leg. -/
  setup : LegSetup count next
  /-- The original lower endpoint belongs to the closed next interval. -/
  startInside : nextInterval.Contains nextInterval.lower
  /-- The cached fibre at the common endpoint of the two original legs. -/
  initialFibre : RootFibre next nextInterval.lower
  /-- The cached fibre is the literal previous end, with only its displayed polynomial index changed. -/
  initialFibre_eq : initialFibre = previousFibre.reindex (polynomialAt_sameEndpoint meeting)
  /-- The new source retains one exact overlap with each previous terminal owner at the same label. -/
  hinge : RootHinge owners (polynomialAt_sameEndpoint meeting) initialFibre (setup.baseline.forProjection count)
    startInside
  /-- The next leg's original ordered root steps use the paid hinge frame. -/
  trace : RootFamilyTrace (setup.baseline.forProjection count) count setup.route hinge.target
  /-- The independent paid charts are attached to those exact next-leg root occurrences. -/
  charts : RootFamilyTrace.Projected (setup.baseline.forProjection count) count trace initialFibre

constructive_injectivity Leg

variable {count : Nat}
    {previousFibre : RootFibre first interval.upper} {owners : OwnerFamily (first.polynomialAt interval.upper) count}
    {meeting : Affine.line origin direction interval.upper = Affine.line nextOrigin nextDirection nextInterval.lower}

/-- The actual next interval has both original scalar floors. -/
public abbrev Leg.regular (leg : Leg previousFibre owners meeting next) : next.Regular :=
  leg.setup.regular

/-- One retained enclosure over this next original affine interval. -/
public abbrev Leg.bounds (leg : Leg previousFibre owners meeting next) : next.RootBounds :=
  leg.setup.bounds

/-- The original next-leg budget before narrowing for all projection pairs. -/
public abbrev Leg.baseline (leg : Leg previousFibre owners meeting next) : RootStepBudget leg.bounds :=
  leg.setup.baseline

/-- The exact next-leg schedule after paying the narrowed radius. -/
public abbrev Leg.schedule (leg : Leg previousFibre owners meeting next) :
    RootSchedule leg.bounds (leg.baseline.forProjection count).movement (leg.baseline.forProjection count).floor :=
  leg.setup.schedule

/-- The exact next-leg fibre inputs at the retained original occurrences. -/
public abbrev Leg.route (leg : Leg previousFibre owners meeting next) :
    RootFibreRoute (leg.baseline.forProjection count) nextInterval.lower nextInterval.upper leg.schedule.parts :=
  leg.setup.route

/-- Reuse the exact terminal cache and owner indices at the initial endpoint, then prepare the original next leg. -/
public def Leg.build (previousFibre : RootFibre first interval.upper)
    (owners : OwnerFamily (first.polynomialAt interval.upper) count)
    (meeting : Affine.line origin direction interval.upper = Affine.line nextOrigin nextDirection nextInterval.lower)
    (regular : next.Regular) (degreeAtLeastTwo : 2 ≤ family.coeffs.length - 1) :
    Leg previousFibre owners meeting next :=
  let degreePositive := (show 0 < (2 : Nat) by decide +kernel).trans_le degreeAtLeastTwo
  let bounds := regular.prepareRootBounds degreePositive
  let baseline := RootStepBudget.build bounds
  let budget := baseline.forProjection count
  let schedule := budget.schedule
  let route := RootFibreRoute.prepare regular degreeAtLeastTwo schedule
  let startInside : nextInterval.Contains nextInterval.lower := ⟨le_rfl, nextInterval.valid⟩
  let same := polynomialAt_sameEndpoint (first := first) (next := next) meeting
  let initialFibre := previousFibre.reindex same
  let hinge := RootHinge.build owners same initialFibre budget startInside
  let trace := RootFamilyTrace.build regular route hinge.target
  let charts := trace.project baseline count initialFibre (hinge.projectionBounds baseline)
  ⟨⟨regular, bounds, baseline, schedule, route⟩, startInside, initialFibre, rfl, hinge, trace, charts⟩

/-- Read the next leg's terminal cached fibre from its actual original route. -/
public def Leg.terminalFibre (leg : Leg previousFibre owners meeting next) : RootFibre next nextInterval.upper :=
  leg.route.terminalFibre leg.initialFibre

/-- Read the next leg's terminal root owners at exactly the original root labels. -/
public def Leg.terminalOwners (leg : Leg previousFibre owners meeting next) :
    OwnerFamily (next.polynomialAt nextInterval.upper) count :=
  leg.trace.terminal.val

/-- The terminal owner family is the original labelled family of the retained root trace. -/
public theorem Leg.terminalOwners_trace (leg : Leg previousFibre owners meeting next) :
    leg.terminalOwners = leg.trace.terminal.val := by
  unfold terminalOwners
  rfl

/-- The new leg's first fibre is exactly the previous terminal squarefree input and axis elimination. -/
public theorem Leg.initialFibre_cache (leg : Leg previousFibre owners meeting next) :
    HEq leg.initialFibre.input previousFibre.input ∧ HEq leg.initialFibre.elimination previousFibre.elimination := by
  rw [leg.initialFibre_eq]
  exact previousFibre.reindex_cache _

end RootHinge

/-- Inspect an original next leg and carry the actual preceding terminal family through a regular hinge.

A success retains the exact scalar cache that paid the new leg. An
obstruction remains indexed by the supplied original next affine data,
including the first scalar that fails.
-/
public def inspectFromTerminal {count : Nat} (previousFibre : RootFibre first interval.upper)
    (owners : OwnerFamily (first.polynomialAt interval.upper) count)
    (meeting : Affine.line origin direction interval.upper = Affine.line nextOrigin nextDirection nextInterval.lower)
    (next : Prepared family nextOrigin nextDirection nextInterval) (degreeAtLeastTwo : 2 ≤ family.coeffs.length - 1) :
    Sum ((retained : {data : Prepared family nextOrigin nextDirection nextInterval // data.Regular}) ×
      RootHinge.Leg previousFibre owners meeting retained.val) next.ExactObstruction :=
  match next.inspectExact with
  | .inl retained =>
    .inl ⟨retained, RootHinge.Leg.build previousFibre owners meeting retained.property degreeAtLeastTwo⟩
  | .inr obstruction => .inr obstruction

/-- The second original leg starts from the given first leg's literal terminal owners and cached fibre. -/
public def RootContinuation.inspectNext (continuation : first.RootContinuation)
    (meeting : Affine.line origin direction interval.upper = Affine.line nextOrigin nextDirection nextInterval.lower)
    (next : Prepared family nextOrigin nextDirection nextInterval) (degreeAtLeastTwo : 2 ≤ family.coeffs.length - 1) :=
  inspectFromTerminal continuation.terminalFibre continuation.terminal.val meeting next degreeAtLeastTwo

end Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared
