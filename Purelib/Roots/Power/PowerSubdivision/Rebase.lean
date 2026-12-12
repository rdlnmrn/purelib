module

public import Purelib.Roots.Power.PowerTraversal
import Purelib.Roots.Power.PowerEndpoints.Rebase

open Purelib.Roots.Coherent.CoherentRoot
open Purelib.Roots.Coherent.CoherentRoot.Chamber

open Purelib.Roots.Progressive.Power.Unit.Move.Path

open Purelib.Roots.Progressive.Power.Unit.Move

/-!
# Ordered points on a retained rebase bridge

The original rebase endpoint programs supply the endpoints of the same
ordered clock word. Each intervening point is built once and shared with
its next neighbor, and each payment compares the actual anchored products.
-/

namespace Purelib.Roots.Coherent.CoherentRoot.Chamber.Power.Interior

open Purelib
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)
open Purelib.Roots.Progressive.Power
open Purelib.Roots.Power.Unit.Move.Budget (UnitMoveSmall)
open Purelib.Roots.Owner.Bridge.Basic (OwnerBridge)
open Purelib.Polynomial.ClearSheetContinuation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

/-- Complete callable type for a point on the supplied rebase bridge. -/
@[expose] public def PrepareRebasePoint : Type _ :=
  ∀ {source target : UnitVertex} {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {small : UnitMoveSmall source.unit target.unit degree degreeTwo}
    (first : UnitVertex.Prepared source degree degreeTwo)
    (last : UnitVertex.Prepared target degree degreeTwo)
    (edge : Preparation.Prepared source.unit target.unit degree degreeTwo small
      first.frame last.canonical last.frame)
    (roots : Preparation.Prepared.RootFamily edge last.roots)
    (phases : edge.Phases) (sourceIndex : first.frame.val.Index) (leftStart rightStart : Nat)
    (rebase : EdgeRebaseEndpoints first last edge roots phases sourceIndex leftStart rightStart)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (clock : Subdivision.Endpoint),
    EndpointPoint (phases.rebaseBridge sourceIndex) rebase.inputs denominator apart anchor clock

/-- Build one point from the saved rebase bridge and endpoint coefficient readings.

The supplied endpoint packet retains the original inputs. Its endpoint
polynomials provide the literal bridge coefficient values used by the new
point cache, program, quotient and anchored product.
-/
public def prepareRebasePoint : PrepareRebasePoint := by
  intro source target degree degreeTwo small first last edge roots phases sourceIndex leftStart rightStart rebase
    denominator apart anchor clock
  let bridge := phases.rebaseBridge sourceIndex
  let initial := rebase.initial
  let terminal := rebase.terminal
  let firstReading : {value : GaussianPolynomial // value =
      (Unit.Move.Frame.unitTransportedFrame source.unit target.unit degree degreeTwo small).polynomial} :=
    ⟨initial.polynomial.val, initial.polynomial.property.trans bridge.connection.at_zero⟩
  let lastReading : {value : GaussianPolynomial // value = last.canonical.frame.polynomial} :=
    ⟨terminal.polynomial.val, terminal.polynomial.property.trans bridge.connection.at_one⟩
  exact pointFromReadings bridge rebase.inputs firstReading lastReading denominator apart anchor clock

/-- Complete callable type for comparing two supplied rebase point products. -/
@[expose] public def CompareRebasePoints : Type _ :=
  ∀ {source target : UnitVertex} {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {small : UnitMoveSmall source.unit target.unit degree degreeTwo}
    (first : UnitVertex.Prepared source degree degreeTwo)
    (last : UnitVertex.Prepared target degree degreeTwo)
    (edge : Preparation.Prepared source.unit target.unit degree degreeTwo small
      first.frame last.canonical last.frame)
    (roots : Preparation.Prepared.RootFamily edge last.roots)
    (phases : edge.Phases)
    (_aligned : (⟨edge, phases⟩ : (prepared : Preparation.Prepared
        source.unit target.unit degree degreeTwo small first.frame last.canonical last.frame) × prepared.Phases) =
      Path.Preparation.prepareWithPhases source.unit target.unit degree degreeTwo small
        first.frame last.canonical last.frame first.sourceOwners last.sourceStates)
    (sourceIndex : first.frame.val.Index) (leftStart rightStart : Nat)
    (rebase : EdgeRebaseEndpoints first last edge roots phases sourceIndex leftStart rightStart)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (sourceClock targetClock : Subdivision.Endpoint)
    (sourcePoint : EndpointPoint (phases.rebaseBridge sourceIndex) rebase.inputs denominator apart anchor sourceClock)
    (targetPoint : EndpointPoint (phases.rebaseBridge sourceIndex) rebase.inputs denominator apart anchor targetClock)
    (requested : Rational), 0 < requested → ∀ (targetStart sourceStart : Nat),
      NeighborPayment sourcePoint targetPoint requested targetStart sourceStart

/-- Compare two actual anchored rebase points through their retained root programs.

The original factor region compares both root programs at the supplied
clocks. The same denominator and anchor lift that relation to a finite
comparison of the two supplied products.
-/
public def compareRebasePoints : CompareRebasePoints := by
  intro source target degree degreeTwo small first last edge roots phases aligned sourceIndex leftStart rightStart
    rebase denominator apart anchor sourceClock targetClock sourcePoint targetPoint requested positive
    targetStart sourceStart
  let compared := compareRebaseClocks first last edge roots phases aligned sourceIndex leftStart rightStart rebase
    targetClock.parameter targetClock.inside targetPoint.1 targetPoint.2.1
    sourceClock.parameter sourceClock.inside sourcePoint.1 sourcePoint.2.1
  exact anchoredPaymentOfRoot sourcePoint targetPoint compared requested positive targetStart sourceStart

/-- Saved endpoints and shared adjacent payments over the supplied original rebase clock word.

The endpoint programs are the exact packet programs. The ordered targets are
supplied as a value with their original dyadic-word identity, and the final
point is the same supplied terminal point.
-/
@[expose] public def RebasePointPath
    {source target : UnitVertex} {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {small : UnitMoveSmall source.unit target.unit degree degreeTwo}
    (first : UnitVertex.Prepared source degree degreeTwo)
    (last : UnitVertex.Prepared target degree degreeTwo)
    (edge : Preparation.Prepared source.unit target.unit degree degreeTwo small
      first.frame last.canonical last.frame)
    (roots : Preparation.Prepared.RootFamily edge last.roots)
    (phases : edge.Phases) (sourceIndex : first.frame.val.Index) (leftStart rightStart : Nat)
    (rebase : EdgeRebaseEndpoints first last edge roots phases sourceIndex leftStart rightStart)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (requested : Rational) (targetStart sourceStart : Nat)
    (targets : List Subdivision.Endpoint) : Type _ :=
  AnchoredPointPath (phases.rebaseBridge sourceIndex) rebase.inputs
    rebase.initial rebase.initialProgram rebase.terminal rebase.terminalProgram
    denominator apart anchor requested targetStart sourceStart targets

/-- Callable type for the original ordered dyadic rebase traversal. -/
@[expose] public def PrepareRebasePointPath : Type _ :=
  ∀ {source target : UnitVertex} {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {small : UnitMoveSmall source.unit target.unit degree degreeTwo}
    (first : UnitVertex.Prepared source degree degreeTwo)
    (last : UnitVertex.Prepared target degree degreeTwo)
    (edge : Preparation.Prepared source.unit target.unit degree degreeTwo small
      first.frame last.canonical last.frame)
    (roots : Preparation.Prepared.RootFamily edge last.roots)
    (phases : edge.Phases)
    (_aligned : (⟨edge, phases⟩ : (prepared : Preparation.Prepared
        source.unit target.unit degree degreeTwo small first.frame last.canonical last.frame) × prepared.Phases) =
      Path.Preparation.prepareWithPhases source.unit target.unit degree degreeTwo small
        first.frame last.canonical last.frame first.sourceOwners last.sourceStates)
    (sourceIndex : first.frame.val.Index) (leftStart rightStart : Nat)
    (rebase : EdgeRebaseEndpoints first last edge roots phases sourceIndex leftStart rightStart)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (requested : Rational), 0 < requested → ∀ (targetStart sourceStart stage : Nat)
      (targets : {value : List Subdivision.Endpoint // value = Subdivision.dyadicTargets stage
        ⟨0, InteriorStep.zero_inside⟩ ⟨1, InteriorStep.one_inside⟩}),
      RebasePointPath first last edge roots phases sourceIndex leftStart rightStart rebase
        denominator apart anchor requested targetStart sourceStart targets.val

/-- Build the ordered rebase path on the supplied original clock word.

Each interior point is constructed once; both saved endpoint programs and
all consecutive product payments are retained by the resulting path.
-/
public def prepareRebasePointPath : PrepareRebasePointPath := by
  intro source target degree degreeTwo small first last edge roots phases aligned sourceIndex leftStart rightStart
    rebase denominator apart anchor requested positive targetStart sourceStart stage targets
  let zero : Subdivision.Endpoint := ⟨0, InteriorStep.zero_inside⟩
  let one : Subdivision.Endpoint := ⟨1, InteriorStep.one_inside⟩
  let bridge := phases.rebaseBridge sourceIndex
  let inputs := rebase.inputs
  let initialCache := rebase.initial
  let terminalCache := rebase.terminal
  let firstReading : {value : GaussianPolynomial // value =
      (Unit.Move.Frame.unitTransportedFrame source.unit target.unit degree degreeTwo small).polynomial} :=
    ⟨initialCache.polynomial.val, initialCache.polynomial.property.trans bridge.connection.at_zero⟩
  let lastReading : {value : GaussianPolynomial // value = last.canonical.frame.polynomial} :=
    ⟨terminalCache.polynomial.val, terminalCache.polynomial.property.trans bridge.connection.at_one⟩
  let whole := Subdivision.dyadicEdges stage zero one
  let pay : NeighborFactory bridge inputs denominator apart anchor requested targetStart sourceStart whole := by
    intro current next point nextPoint _member
    exact compareRebasePoints first last edge roots phases aligned sourceIndex leftStart rightStart rebase
      denominator apart anchor current next point nextPoint requested positive targetStart sourceStart
  exact prepareAnchoredPointPath bridge inputs firstReading lastReading
    initialCache rebase.initialProgram terminalCache rebase.terminalProgram
    denominator apart anchor requested targetStart sourceStart stage targets pay

/-- Retain one edge's original rebase packet, ordered path and paid move handoff.

The supplied move terminal and target word are the actual retained values.
The original rebase packet, its root handoff and path are retained beside
one product comparison at the independently supplied request.
-/
@[expose] public def RebasePointContinuation
    {source target : UnitVertex} {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {small : UnitMoveSmall source.unit target.unit degree degreeTwo}
    (first : UnitVertex.Prepared source degree degreeTwo)
    (last : UnitVertex.Prepared target degree degreeTwo)
    (edge : Preparation.Prepared source.unit target.unit degree degreeTwo small
      first.frame last.canonical last.frame)
    (roots : Preparation.Prepared.RootFamily edge last.roots)
    (phase : edge.Phases) (label : Fin degree.value) (moveLeft moveRight : Nat)
    (movePacket : EdgeMoveEndpoints first last edge roots label moveLeft moveRight)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (moveTerminal : {value : AnchoredPoint movePacket.actualBridge.val movePacket.actualInputs 1 InteriorStep.one_inside
        denominator apart anchor //
      value = AnchoredPoint.ofProgram movePacket.lastPoint movePacket.lastProgram denominator apart anchor})
    (targets : List Subdivision.Endpoint) (requested : Rational) (targetStart sourceStart : Nat)
    (rebaseLeft rebaseRight handoffTarget handoffSource : Nat) (tolerance : Rational) (positive : 0 < tolerance) :=
  let sourceIndex := Fin.cast first.frame_degree.symm label
  (packet : EdgeRebaseEndpoints first last edge roots phase sourceIndex rebaseLeft rebaseRight) ×
    (_rootHandoff : Equivalence.NamedEquivalent movePacket.lastProgram.root.value.name
      packet.initialProgram.root.value.name) ×
      (path : RebasePointPath first last edge roots phase sourceIndex rebaseLeft rebaseRight packet
        denominator apart anchor requested targetStart sourceStart targets) ×
        AnchoredProductPayment moveTerminal.val.2.2.2.2.val path.startPoint.val.2.2.2.2.val
          handoffTarget handoffSource tolerance positive

/-- Prepare the saved rebase path and pay its join to the supplied move terminal.

The original phase, move packet, terminal point and target word are supplied
as values. The produced packet and path are each built once and retained with
both their root relation and requested product comparison.
-/
public def prepareRebasePointContinuation
    {source target : UnitVertex} {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {small : UnitMoveSmall source.unit target.unit degree degreeTwo}
    (first : UnitVertex.Prepared source degree degreeTwo)
    (last : UnitVertex.Prepared target degree degreeTwo)
    (edge : Preparation.Prepared source.unit target.unit degree degreeTwo small
      first.frame last.canonical last.frame)
    (roots : Preparation.Prepared.RootFamily edge last.roots)
    (phase : edge.Phases)
    (aligned : (⟨edge, phase⟩ : (prepared : Preparation.Prepared
        source.unit target.unit degree degreeTwo small first.frame last.canonical last.frame) × prepared.Phases) =
      Path.Preparation.prepareWithPhases source.unit target.unit degree degreeTwo small
        first.frame last.canonical last.frame first.sourceOwners last.sourceStates)
    (label : Fin degree.value) (moveLeft moveRight : Nat)
    (movePacket : EdgeMoveEndpoints first last edge roots label moveLeft moveRight)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (moveTerminal : {value : AnchoredPoint movePacket.actualBridge.val movePacket.actualInputs 1 InteriorStep.one_inside
        denominator apart anchor //
      value = AnchoredPoint.ofProgram movePacket.lastPoint movePacket.lastProgram denominator apart anchor})
    (requested : Rational) (requestedPositive : 0 < requested) (targetStart sourceStart stage : Nat)
    (targets : {value : List Subdivision.Endpoint // value = Subdivision.dyadicTargets stage
      ⟨0, InteriorStep.zero_inside⟩ ⟨1, InteriorStep.one_inside⟩})
    (rebaseLeft rebaseRight handoffTarget handoffSource : Nat) (tolerance : Rational) (positive : 0 < tolerance) :
    RebasePointContinuation first last edge roots phase label moveLeft moveRight movePacket denominator apart anchor
      moveTerminal targets.val requested targetStart sourceStart rebaseLeft rebaseRight
      handoffTarget handoffSource tolerance positive := by
  let sourceIndex := Fin.cast first.frame_degree.symm label
  let packet := prepareEdgeRebaseEndpoints first last edge roots phase aligned sourceIndex rebaseLeft rebaseRight
  let rootHandoff := edgeMoveRebaseHandoff first last edge roots phase aligned label moveLeft moveRight
    rebaseLeft rebaseRight movePacket packet
  let path := prepareRebasePointPath first last edge roots phase aligned sourceIndex rebaseLeft rebaseRight packet
    denominator apart anchor requested requestedPositive targetStart sourceStart stage targets
  let payment := payAnchoredProgramHandoff denominator apart anchor
    movePacket.lastPoint movePacket.lastProgram moveTerminal
    packet.initial packet.initialProgram path.startPoint rootHandoff handoffTarget handoffSource tolerance positive
  exact ⟨packet, rootHandoff, path, payment⟩

end Purelib.Roots.Coherent.CoherentRoot.Chamber.Power.Interior
