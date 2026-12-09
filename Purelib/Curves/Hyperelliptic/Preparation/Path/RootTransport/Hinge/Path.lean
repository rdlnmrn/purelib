module

public import Purelib.Curves.Hyperelliptic.Preparation.Path.RootTransport.Hinge.Leg
import Purelib.Geometry.Rational.Affine

/-! # Carry the same original root labels along a finite affine path -/

namespace Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat (Interval)
open Purelib.Geometry.Rational
open Purelib.Polynomial.Dense.Bivariate
open Basic (DenseBivariate)
open Purelib.RootIsolation.Owner.Family.Basic (OwnerFamily)
open Purelib.RootIsolation.Owner.Family.Transport (castOwnerFamily)

set_option genInjectivity false in
/-- An ordered finite path of the original affine preparations of one family.

The original directions and parameter intervals remain separate at each
occurrence. The displayed endpoint identification is between the actual
two affine parameter values, including for stationary or reversed legs.
-/
public inductive AffineChain (family : DenseBivariate Canonical) : Canonical → Canonical → Type where
  /-- A path with no further leg keeps its common endpoint. -/
  | nil (point : Canonical) : AffineChain family point point
  /-- The next exact affine occurrence precedes the remaining original path. -/
  | cons {start finish origin direction : Canonical} {interval : Interval.Bounds}
      (data : Prepared family origin direction interval)
      (meeting : start = Affine.line origin direction interval.lower)
      (tail : AffineChain family (Affine.line origin direction interval.upper) finish) :
      AffineChain family start finish

namespace RootHinge

set_option genInjectivity false in
/-- The preceding prepared affine leg together with its terminal root fibre and owner family. -/
public structure IncomingFrame (family : DenseBivariate Canonical) (count : Nat) where
  /-- Origin of the preceding affine leg. -/
  origin : Canonical
  /-- Direction of the preceding affine leg. -/
  direction : Canonical
  /-- Parameter interval of the preceding affine leg. -/
  interval : Interval.Bounds
  /-- Prepared data of the preceding affine leg. -/
  previous : Prepared family origin direction interval
  /-- Cached terminal root fibre at `interval.upper`. -/
  fibre : RootFibre previous interval.upper
  /-- Retained labelled root owners at `interval.upper`. -/
  owners : OwnerFamily (previous.polynomialAt interval.upper) count

set_option genInjectivity false in
/-- One affine leg occurrence together with its entry seam and remaining affine path. -/
public structure PathStep (family : DenseBivariate Canonical) where
  /-- Entry parameter of this affine step. -/
  start : Canonical
  /-- Final parameter of the remaining affine path. -/
  finish : Canonical
  /-- Origin of this affine leg. -/
  origin : Canonical
  /-- Direction of this affine leg. -/
  direction : Canonical
  /-- Parameter interval of this affine leg. -/
  interval : Interval.Bounds
  /-- Prepared affine data for this leg. -/
  data : Prepared family origin direction interval
  /-- Entry coincidence between `start` and this leg's lower endpoint. -/
  meeting : start = Affine.line origin direction interval.lower
  /-- Remaining affine path from this leg's upper endpoint to `finish`. -/
  tail : AffineChain family (Affine.line origin direction interval.upper) finish

set_option genInjectivity false in
/-- The retained leg-by-leg attempt after an exact original terminal frame.

Each successful original occurrence retains its paid root trace, hinge
and projection charts. An obstruction identifies the first blocked
affine occurrence, with the unattempted original tail still indexed
by the very same input path.
-/
public inductive Following (family : DenseBivariate Canonical) (count : Nat) :
    {origin direction : Canonical} → {interval : Interval.Bounds} →
    {previous : Prepared family origin direction interval} →
    (fibre : RootFibre previous interval.upper) →
    (owners : OwnerFamily (previous.polynomialAt interval.upper) count) →
    {start finish : Canonical} →
    AffineChain family start finish → Affine.line origin direction interval.upper = start →
    Type 2 where
  /-- At the final endpoint the actual preceding terminal owners remain the resulting owners. -/
  | nil {origin direction point : Canonical} {interval : Interval.Bounds}
      {previous : Prepared family origin direction interval}
      (fibre : RootFibre previous interval.upper)
      (owners : OwnerFamily (previous.polynomialAt interval.upper) count)
      (arrival : Affine.line origin direction interval.upper = point) :
      Following family count fibre owners (.nil point) arrival
  /-- A genuine original scalar obstruction stops at this affine occurrence. -/
  | blocked (frame : IncomingFrame family count) (step : PathStep family)
      (arrival : Affine.line frame.origin frame.direction frame.interval.upper = step.start)
      (obstruction : step.data.ExactObstruction) :
      Following family count frame.fibre frame.owners (.cons step.data step.meeting step.tail) arrival
  /-- The exact terminal family and elimination become the inputs of the next attempt. -/
  | continued (frame : IncomingFrame family count) (step : PathStep family)
      (arrival : Affine.line frame.origin frame.direction frame.interval.upper = step.start)
      (retained : {next : Prepared family step.origin step.direction step.interval // next.Regular})
      (leg : RootHinge.Leg frame.fibre frame.owners (arrival.trans step.meeting) retained.val)
      (following : Following family count leg.terminalFibre leg.terminalOwners step.tail rfl) :
      Following family count frame.fibre frame.owners (.cons step.data step.meeting step.tail) arrival

variable {family : DenseBivariate Canonical} {count : Nat}

/-- Inspect and continue all original affine occurrences from the preceding exact labelled family. -/
public def Following.build (degreeAtLeastTwo : 2 ≤ family.coeffs.length - 1)
    {origin direction : Canonical} {interval : Interval.Bounds}
    {previous : Prepared family origin direction interval}
    (fibre : RootFibre previous interval.upper)
    (owners : OwnerFamily (previous.polynomialAt interval.upper) count)
    {start finish : Canonical} (path : AffineChain family start finish)
    (arrival : Affine.line origin direction interval.upper = start) :
    Following family count fibre owners path arrival :=
  match path with
  | .nil _ => .nil fibre owners arrival
  | .cons (origin := nextOrigin) (direction := nextDirection) (interval := nextInterval) data meeting tail =>
    let frame : IncomingFrame family count := ⟨origin, direction, interval, previous, fibre, owners⟩
    let step : PathStep family := ⟨start, finish, nextOrigin, nextDirection, nextInterval, data, meeting, tail⟩
    match inspectFromTerminal fibre owners (arrival.trans meeting) data degreeAtLeastTwo with
    | .inr obstruction => .blocked frame step arrival obstruction
    | .inl ⟨retained, leg⟩ =>
      .continued frame step arrival retained leg
        (build degreeAtLeastTwo leg.terminalFibre leg.terminalOwners tail rfl)
termination_by structural path

/-- Read the literal terminal family of a completed attempt at the exact final parameter.

The terminal reading only changes its displayed polynomial index. A
blocked attempt keeps the original obstruction in the trace itself.
-/
public def Following.terminalOwners {origin direction : Canonical} {interval : Interval.Bounds}
    {previous : Prepared family origin direction interval}
    {fibre : RootFibre previous interval.upper}
    {owners : OwnerFamily (previous.polynomialAt interval.upper) count}
    {start finish : Canonical} {path : AffineChain family start finish}
    {arrival : Affine.line origin direction interval.upper = start}
    (attempt : Following family count fibre owners path arrival) :
    Option (OwnerFamily (Specialization.atInner finish family) count) :=
  match attempt with
  | .nil _ owners same =>
    some (castOwnerFamily (congrArg (fun point => Specialization.atInner point family) same) owners)
  | .blocked _ _ _ _ => none
  | .continued _ _ _ _ _ tail => tail.terminalOwners

/-- At an empty affine suffix, `terminalOwners` returns the arrival-cast incoming owners. -/
public theorem Following.terminalOwners_nil {origin direction point : Canonical}
    {interval : Interval.Bounds} {previous : Prepared family origin direction interval}
    (fibre : RootFibre previous interval.upper)
    (owners : OwnerFamily (previous.polynomialAt interval.upper) count)
    (arrival : Affine.line origin direction interval.upper = point) :
    (Following.nil (family := family) fibre owners arrival).terminalOwners =
      some (castOwnerFamily (congrArg (fun p => Specialization.atInner p family) arrival) owners) := by
  rfl

/-- Along a continued affine leg, `terminalOwners` delegates to the remaining suffix. -/
public theorem Following.terminalOwners_continued
    (frame : IncomingFrame family count) (step : PathStep family)
    (arrival : Affine.line frame.origin frame.direction frame.interval.upper = step.start)
    (retained : {next : Prepared family step.origin step.direction step.interval // next.Regular})
    (leg : RootHinge.Leg frame.fibre frame.owners (arrival.trans step.meeting) retained.val)
    (following : Following family count leg.terminalFibre leg.terminalOwners step.tail rfl) :
    (Following.continued frame step arrival retained leg following).terminalOwners = following.terminalOwners := by
  rfl

end RootHinge

variable {family : DenseBivariate Canonical}

/-- Retain the paid charts of the initial leg and then carry its same root labels through the remaining path. -/
public def RootContinuation.follow (degreeAtLeastTwo : 2 ≤ family.coeffs.length - 1)
    {origin direction : Canonical} {interval : Interval.Bounds}
    {initial : Prepared family origin direction interval} (first : initial.RootContinuation)
    (charts : RootFamilyTrace.Projected first.budget (initial.polynomialAt interval.lower).natDegree
      first.trace first.initialFibre)
    {finish : Canonical} (tail : AffineChain family (Affine.line origin direction interval.upper) finish) :=
  (charts, RootHinge.Following.build degreeAtLeastTwo first.terminalFibre first.terminal.val tail rfl)

/-- Inspect the original first affine leg, then carry its single isolation along the original finite path.

The first leg either returns its own exact scalar obstruction or retains
its exact preparation, root transport and projection charts. Later
obstructions remain in the corresponding original path occurrence.
-/
public def inspectProjectedPath {origin direction : Canonical} {interval : Interval.Bounds}
    (initial : Prepared family origin direction interval)
    {finish : Canonical} (tail : AffineChain family (Affine.line origin direction interval.upper) finish)
    (degreeAtLeastTwo : 2 ≤ family.coeffs.length - 1) :
    Sum ((retained : {data : Prepared family origin direction interval // data.Regular}) ×
      (first : retained.val.RootContinuation) ×
      RootFamilyTrace.Projected first.budget (retained.val.polynomialAt interval.lower).natDegree
        first.trace first.initialFibre ×
      RootHinge.Following family (retained.val.polynomialAt interval.lower).natDegree
        first.terminalFibre first.terminal.val tail rfl) initial.ExactObstruction :=
  match initial.inspectExact with
  | .inr obstruction => .inr obstruction
  | .inl retained =>
    let first := retained.property.continueRootsWithProjections degreeAtLeastTwo
    .inl ⟨retained, first.1, RootContinuation.follow degreeAtLeastTwo first.1 first.2 tail⟩

end Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared
