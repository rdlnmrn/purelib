module

public import Purelib.Riemann.RootContinuation.PowerTraversal
public import Purelib.Riemann.RootContinuation.PowerEndpoints.Robust

open Purelib.RootIsolation.Progressive.Power.Unit.Move

/-!
# Ordered points on a retained robust bridge

The saved bridge and endpoint programs provide an ordered point path whose
adjacent product comparisons use the original protected root region.
-/

namespace Purelib.Riemann.RootContinuation.CoherentRoot.Chamber.Power.Interior

open Purelib
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)
open Purelib.RootIsolation.Progressive.Power
open Purelib.RootIsolation.Power.Unit.Move.Budget (UnitMoveSmall)
open Purelib.RootIsolation.Owner.Bridge.Basic (OwnerBridge)
open Purelib.Riemann.Branches.ClearSheetContinuation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

/-- The same retained robust endpoint programs and original ordered clock word. -/
@[expose] public def RobustPointPath
    {source target : UnitVertex} {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {small : UnitMoveSmall source.unit target.unit degree degreeTwo}
    (first : UnitVertex.Prepared source degree degreeTwo)
    (last : UnitVertex.Prepared target degree degreeTwo)
    (edge : Path.Preparation.Prepared source.unit target.unit degree degreeTwo small
      first.frame last.canonical last.frame)
    (phases : edge.Phases) (sourceIndex : first.frame.val.Index) (leftStart rightStart : Nat)
    (robust : EdgeRobustEndpoints first last edge phases sourceIndex leftStart rightStart)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (requested : Rational) (targetStart sourceStart : Nat) (targets : List Subdivision.Endpoint) : Type _ :=
  AnchoredPointPath (phases.robustBridge sourceIndex) robust.1
    robust.2.1 robust.2.2.2.1 robust.2.2.1 robust.2.2.2.2.1
    denominator apart anchor requested targetStart sourceStart targets

/-- Construct the ordered robust path using the supplied endpoint packet and target word.

Every clock root comparison uses this packet's original protected initial
region. Both endpoint points contain the same original endpoint programs.
-/
public def prepareRobustPointPath
    {source target : UnitVertex} {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {small : UnitMoveSmall source.unit target.unit degree degreeTwo}
    (first : UnitVertex.Prepared source degree degreeTwo)
    (last : UnitVertex.Prepared target degree degreeTwo)
    (edge : Path.Preparation.Prepared source.unit target.unit degree degreeTwo small
      first.frame last.canonical last.frame)
    (phases : edge.Phases)
    (aligned : (⟨edge, phases⟩ : (prepared : Path.Preparation.Prepared
        source.unit target.unit degree degreeTwo small first.frame last.canonical last.frame) × prepared.Phases) =
      Path.Preparation.prepareWithPhases source.unit target.unit degree degreeTwo small
        first.frame last.canonical last.frame first.sourceOwners last.sourceStates)
    (sourceIndex : first.frame.val.Index) (leftStart rightStart : Nat)
    (robust : EdgeRobustEndpoints first last edge phases sourceIndex leftStart rightStart)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (requested : Rational) (positive : 0 < requested) (targetStart sourceStart stage : Nat)
    (targets : {value : List Subdivision.Endpoint // value = Subdivision.dyadicTargets stage
      ⟨0, InteriorStep.zero_inside⟩ ⟨1, InteriorStep.one_inside⟩}) :
    RobustPointPath first last edge phases sourceIndex leftStart rightStart robust
      denominator apart anchor requested targetStart sourceStart targets.val := by
  let bridge := phases.robustBridge sourceIndex
  let inputs := robust.1
  let initial := robust.2.1
  let terminal := robust.2.2.1
  let firstReading : {value : GaussianPolynomial // value = last.canonical.frame.polynomial} :=
    ⟨initial.polynomial.val, initial.polynomial.property.trans bridge.connection.at_zero⟩
  let lastReading : {value : GaussianPolynomial // value = last.frame.val.polynomial} :=
    ⟨terminal.polynomial.val, terminal.polynomial.property.trans bridge.connection.at_one⟩
  let zero : Subdivision.Endpoint := ⟨0, InteriorStep.zero_inside⟩
  let one : Subdivision.Endpoint := ⟨1, InteriorStep.one_inside⟩
  let whole := Subdivision.dyadicEdges stage zero one
  let pay : NeighborFactory bridge inputs denominator apart anchor requested targetStart sourceStart whole := by
    intro current next point nextPoint _member
    let rootsSame := compareRobustClocks first last edge phases aligned sourceIndex leftStart rightStart robust
      next.parameter next.inside nextPoint.1 nextPoint.2.1
      current.parameter current.inside point.1 point.2.1
    exact anchoredPaymentOfRoot point nextPoint rootsSame requested positive targetStart sourceStart
  exact prepareAnchoredPointPath bridge inputs firstReading lastReading initial robust.2.2.2.1
    terminal robust.2.2.2.2.1 denominator apart anchor requested targetStart sourceStart stage targets pay

/-- Retain one edge's robust packet, ordered path and paid rebase handoff.

The supplied rebase terminal and target word are the actual retained values.
The original robust packet, its root handoff and path are retained beside
one product comparison at the independently supplied request.
-/
@[expose] public def RobustPointContinuation
    {source target : UnitVertex} {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {small : UnitMoveSmall source.unit target.unit degree degreeTwo}
    (first : UnitVertex.Prepared source degree degreeTwo)
    (last : UnitVertex.Prepared target degree degreeTwo)
    (edge : Path.Preparation.Prepared source.unit target.unit degree degreeTwo small
      first.frame last.canonical last.frame)
    (roots : Path.Preparation.Prepared.Roots edge last.roots)
    (phase : edge.Phases) (sourceIndex : first.frame.val.Index) (rebaseLeft rebaseRight : Nat)
    (rebase : EdgeRebaseEndpoints first last edge roots phase sourceIndex rebaseLeft rebaseRight)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (rebaseTerminal : {value : AnchoredPoint (phase.rebaseBridge sourceIndex) rebase.inputs 1 InteriorStep.one_inside
        denominator apart anchor //
      value = AnchoredPoint.ofProgram rebase.terminal rebase.terminalProgram denominator apart anchor})
    (targets : List Subdivision.Endpoint) (requested : Rational) (targetStart sourceStart : Nat)
    (robustLeft robustRight handoffTarget handoffSource : Nat) (tolerance : Rational) (positive : 0 < tolerance) :=
  (packet : EdgeRobustEndpoints first last edge phase sourceIndex robustLeft robustRight) ×
    (_rootHandoff : Equivalence.NamedEquivalent rebase.terminalProgram.root.value.name
      packet.2.2.2.1.root.value.name) ×
      (path : RobustPointPath first last edge phase sourceIndex robustLeft robustRight packet
        denominator apart anchor requested targetStart sourceStart targets) ×
        AnchoredProductPayment rebaseTerminal.val.2.2.2.2.val path.startPoint.val.2.2.2.2.val
          handoffTarget handoffSource tolerance positive

/-- Prepare the saved robust path and pay its join to the supplied rebase terminal.

The original phase, rebase packet, terminal point and target word are supplied
as values. The produced packet and path are each built once and retained with
both their root relation and requested product comparison.
-/
public def prepareRobustPointContinuation
    {source target : UnitVertex} {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {small : UnitMoveSmall source.unit target.unit degree degreeTwo}
    (first : UnitVertex.Prepared source degree degreeTwo)
    (last : UnitVertex.Prepared target degree degreeTwo)
    (edge : Path.Preparation.Prepared source.unit target.unit degree degreeTwo small
      first.frame last.canonical last.frame)
    (roots : Path.Preparation.Prepared.Roots edge last.roots)
    (phase : edge.Phases)
    (aligned : (⟨edge, phase⟩ : (prepared : Path.Preparation.Prepared
        source.unit target.unit degree degreeTwo small first.frame last.canonical last.frame) × prepared.Phases) =
      Path.Preparation.prepareWithPhases source.unit target.unit degree degreeTwo small
        first.frame last.canonical last.frame first.sourceOwners last.sourceStates)
    (sourceIndex : first.frame.val.Index) (rebaseLeft rebaseRight : Nat)
    (rebase : EdgeRebaseEndpoints first last edge roots phase sourceIndex rebaseLeft rebaseRight)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (rebaseTerminal : {value : AnchoredPoint (phase.rebaseBridge sourceIndex) rebase.inputs 1 InteriorStep.one_inside
        denominator apart anchor //
      value = AnchoredPoint.ofProgram rebase.terminal rebase.terminalProgram denominator apart anchor})
    (requested : Rational) (requestedPositive : 0 < requested) (targetStart sourceStart stage : Nat)
    (targets : {value : List Subdivision.Endpoint // value = Subdivision.dyadicTargets stage
      ⟨0, InteriorStep.zero_inside⟩ ⟨1, InteriorStep.one_inside⟩})
    (robustLeft robustRight handoffTarget handoffSource : Nat) (tolerance : Rational) (positive : 0 < tolerance) :
    RobustPointContinuation first last edge roots phase sourceIndex rebaseLeft rebaseRight rebase
      denominator apart anchor rebaseTerminal targets.val requested targetStart sourceStart robustLeft robustRight
      handoffTarget handoffSource tolerance positive := by
  let retained := prepareEdgeRobustHandoff first last edge roots phase aligned sourceIndex
    rebaseLeft rebaseRight robustLeft robustRight rebase
  let path := prepareRobustPointPath first last edge phase aligned sourceIndex robustLeft robustRight retained.1
    denominator apart anchor requested requestedPositive targetStart sourceStart stage targets
  let payment := payAnchoredProgramHandoff denominator apart anchor
    rebase.terminal rebase.terminalProgram rebaseTerminal
    retained.1.2.1 retained.1.2.2.2.1 path.startPoint retained.2 handoffTarget handoffSource tolerance positive
  exact ⟨retained.1, retained.2, path, payment⟩

end Purelib.Riemann.RootContinuation.CoherentRoot.Chamber.Power.Interior
