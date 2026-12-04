module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.TrimBoundary.QuadratureArc
public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Endpoint.Cycle
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Fin.Check

/-! # Signed boundary totals on the original closed implicit trim orbit -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.ChartArc

open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Data.Fin (Check)
open Purelib.Data.Fin.Bijection (Orbit)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)
open Boundary (ReadingRequest TurningTerms)

variable {equation trim : Sparse Rational 3} {count : Nat} {bank : Fin count → ChartArc equation trim}

set_option genInjectivity false in
/-- The original reading of one arc with its actual weighted totals and terminal allowances. -/
public structure Observation (arc : ChartArc equation trim) (request : ReadingRequest arc.patch trim) where
  /-- The exact bounded attempt on the source chart's original clock. -/
  reading : arc.Reading request
  /-- The attempt was computed from precisely this original source and request. -/
  reading_eq : reading = arc.inspectReading request
  /-- A completed original sampling attempt supplies the weighted signed terms. -/
  terms : Option TurningTerms
  /-- The stored terms come from the same original attempt. -/
  terms_eq : terms = reading.totals
  /-- The omitted terminal allowances for geodesic and connection terms. -/
  allowance : Rational × Rational
  /-- Both allowances use the original arc terminal bracket and chart. -/
  allowance_eq : allowance = arc.terminalAllowance request

/-- Compute the actual signed read and its two retained terminal allowances once for this original arc. -/
public def observe (arc : ChartArc equation trim) (request : ReadingRequest arc.patch trim) : Observation arc request :=
  let reading := arc.inspectReading request
  ⟨reading, rfl, reading.totals, rfl, arc.terminalAllowance request, rfl⟩

namespace ClosedBank

variable {attempts : FaceAttempts bank} {closed : ClosedBank attempts} {start : Fin count}
variable {orbit : Orbit closed.permutation start}

/-- Every orbit position reads its exact original chart in the retained cyclic order. -/
public abbrev BoundaryObservation (orbit : Orbit closed.permutation start)
    (request : ∀ position : Fin orbit.length, ReadingRequest (bank (orbit.node position)).patch trim) :=
  DependentVector fun position : Fin orbit.length => Observation (bank (orbit.node position)) (request position)

/-- Evaluate the actual original chart at each position of its certified closed orbit. -/
public def observeBoundary (orbit : Orbit closed.permutation start)
    (request : ∀ position : Fin orbit.length, ReadingRequest (bank (orbit.node position)).patch trim) :
    BoundaryObservation orbit request :=
  DependentVector.ofFn fun position => (bank (orbit.node position)).observe (request position)

variable {request : ∀ position : Fin orbit.length, ReadingRequest (bank (orbit.node position)).patch trim}

/-- Every original arc on the orbit has retained completed signed terms. -/
public abbrev Complete (observed : BoundaryObservation orbit request) : Prop :=
  ∀ position, (observed.get position).terms.isSome = true

set_option genInjectivity false in
/-- The signed totals and terminal allowances of the original complete closed orbit. -/
public structure BoundaryTotal (observed : BoundaryObservation orbit request) where
  /-- Every original position contributes an actual completed reading. -/
  complete : Complete observed
  /-- The full-turn angular and connection totals in the positive chart convention. -/
  terms : TurningTerms
  /-- The signed angular terms are summed over the original occurrences. -/
  angular_eq : terms.angular =
    sumFin fun position => ((observed.get position).terms.get (complete position)).angular
  /-- The signed connection terms are summed over the same original occurrences. -/
  connection_eq : terms.connection =
    sumFin fun position => ((observed.get position).terms.get (complete position)).connection
  /-- The omitted terminal geodesic allowance of the original closed boundary. -/
  terminalGeodesic : Rational
  /-- Only the original retained per-arc allowances are summed. -/
  terminalGeodesic_eq : terminalGeodesic = sumFin fun position => (observed.get position).allowance.1
  /-- The omitted terminal connection allowance over the same original arcs. -/
  terminalConnection : Rational
  /-- The connection allowance is accumulated from the exact same row bank. -/
  terminalConnection_eq : terminalConnection = sumFin fun position => (observed.get position).allowance.2

set_option genInjectivity false in
/-- A finite closed boundary read returns its full signed total or a retained unresolved arc. -/
public inductive BoundaryOutcome (observed : BoundaryObservation orbit request) where
  /-- An original position has a typed unresolved quadrature sample in the retained row bank. -/
  | unresolved (position : Fin orbit.length) (failed : ¬ (observed.get position).terms.isSome = true)
  /-- Every original row completed and its actual terms contribute to the total. -/
  | ready (total : BoundaryTotal observed)

/-- Fold the stored terms of a completed original orbit without re-evaluating its samples. -/
public def BoundaryTotal.ofComplete (observed : BoundaryObservation orbit request)
    (complete : Complete observed) : BoundaryTotal observed :=
  let angular := sumFin fun position => ((observed.get position).terms.get (complete position)).angular
  let connection := sumFin fun position => ((observed.get position).terms.get (complete position)).connection
  let geodesicFee := sumFin fun position => (observed.get position).allowance.1
  let connectionFee := sumFin fun position => (observed.get position).allowance.2
  ⟨complete, ⟨angular, connection⟩, rfl, rfl, geodesicFee, rfl, connectionFee, rfl⟩

/-- Sum only the stored signed terms of the original successful rows. -/
public def checkBoundary (observed : BoundaryObservation orbit request) : BoundaryOutcome observed :=
  match Check.check (fun position => (observed.get position).terms.isSome = true) with
  | .invalid position failed => .unresolved position failed
  | .valid complete => .ready (BoundaryTotal.ofComplete observed complete)

/-- Read the original closed orbit with one rational period grid and one set of finite depths. -/
public def inspectBoundary (orbit : Orbit closed.permutation start)
    (grid : Quadrature) (clockDepth heightDepth solveDepth : Nat) :
    let request := fun position : Fin orbit.length =>
      ReadingRequest.ofEquations (bank (orbit.node position)).patch trim grid clockDepth heightDepth solveDepth
    (observed : BoundaryObservation orbit request) × BoundaryOutcome observed :=
  let request := fun position : Fin orbit.length =>
    ReadingRequest.ofEquations (bank (orbit.node position)).patch trim grid clockDepth heightDepth solveDepth
  let observed := observeBoundary orbit request
  ⟨observed, checkBoundary observed⟩

end ClosedBank

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.ChartArc
