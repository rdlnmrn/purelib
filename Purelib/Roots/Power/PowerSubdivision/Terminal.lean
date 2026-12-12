module

public import Purelib.Roots.Power.PowerSubdivision.Rebase
public import Purelib.Roots.Power.PowerSubdivision.Robust

open Purelib.Roots.Coherent.CoherentRoot
open Purelib.Roots.Coherent.CoherentRoot.Chamber

open Purelib.Roots.Progressive.Power.Unit.Move
open Purelib.Roots.Progressive.Power.Unit.Move.Path

/-!
# Terminal points of retained anchored paths

Each reader returns the original certified point or product at the supplied
path’s terminal program. The precise endpoint type retains its bridge,
program and normalization.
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

/-- Read the supplied anchored path's original certified terminal point. -/
@[expose] public def AnchoredPointPath.terminalPoint {left right : GaussianPolynomial}
    (bridge : OwnerBridge left right) (inputs : InteriorStep.Inputs bridge)
    (initial : InteriorStep.Cached bridge inputs 0 InteriorStep.zero_inside)
    (initialProgram : InteriorStep.Cached.Program initial)
    (terminal : InteriorStep.Cached bridge inputs 1 InteriorStep.one_inside)
    (terminalProgram : InteriorStep.Cached.Program terminal)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (requested : Rational) (targetStart sourceStart : Nat) (targets : List Subdivision.Endpoint)
    (path : AnchoredPointPath bridge inputs initial initialProgram terminal terminalProgram denominator apart anchor
      requested targetStart sourceStart targets) :
    {value : EndpointPoint bridge inputs denominator apart anchor ⟨1, InteriorStep.one_inside⟩ //
      value = AnchoredPoint.ofProgram terminal terminalProgram denominator apart anchor} :=
  path.endPoint

/-- The certified terminal point of the original rebase endpoint packet. -/
@[expose] public def RebaseTerminalPoint
    {source target : UnitVertex} {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {small : UnitMoveSmall source.unit target.unit degree degreeTwo}
    (first : UnitVertex.Prepared source degree degreeTwo)
    (last : UnitVertex.Prepared target degree degreeTwo)
    (edge : Preparation.Prepared source.unit target.unit degree degreeTwo small
      first.frame last.canonical last.frame)
    (roots : Preparation.Prepared.RootFamily edge last.roots)
    (phases : edge.Phases) (sourceIndex : first.frame.val.Index) (leftStart rightStart : Nat)
    (rebase : EdgeRebaseEndpoints first last edge roots phases sourceIndex leftStart rightStart)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed) : Type _ :=
  {value : EndpointPoint (phases.rebaseBridge sourceIndex) rebase.inputs denominator apart anchor
        ⟨1, InteriorStep.one_inside⟩ //
      value = AnchoredPoint.ofProgram rebase.terminal rebase.terminalProgram denominator apart anchor}

/-- Read the supplied rebase path's original certified terminal point. -/
@[expose] public def RebasePointPath.terminalPoint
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
    (targets : List Subdivision.Endpoint)
    (path : @RebasePointPath.{0} source target degree degreeTwo small first last edge roots phases sourceIndex
      leftStart rightStart rebase denominator apart anchor requested targetStart sourceStart targets) :
    RebaseTerminalPoint first last edge roots phases sourceIndex leftStart rightStart rebase denominator apart anchor :=
  AnchoredPointPath.terminalPoint (phases.rebaseBridge sourceIndex) rebase.inputs rebase.initial rebase.initialProgram
    rebase.terminal rebase.terminalProgram denominator apart anchor requested targetStart sourceStart targets path

/-- Read the retained rebase continuation's original certified terminal point. -/
@[expose] public def RebasePointContinuation.terminalPoint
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
    (rebaseLeft rebaseRight handoffTarget handoffSource : Nat) (tolerance : Rational) (positive : 0 < tolerance)
    (continuation : @RebasePointContinuation.{0} source target degree degreeTwo small first last edge roots phase
      label moveLeft moveRight movePacket denominator apart anchor moveTerminal targets requested targetStart
      sourceStart rebaseLeft rebaseRight handoffTarget handoffSource tolerance positive) :
    RebaseTerminalPoint first last edge roots phase (Fin.cast first.frame_degree.symm label)
      rebaseLeft rebaseRight continuation.1 denominator apart anchor :=
  RebasePointPath.terminalPoint first last edge roots phase (Fin.cast first.frame_degree.symm label)
    rebaseLeft rebaseRight continuation.1 denominator apart anchor requested targetStart sourceStart targets
    continuation.2.2.1

/-- The certified terminal point determined by the original robust endpoint packet. -/
@[expose] public def RobustTerminalPoint
    {source target : UnitVertex} {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {small : UnitMoveSmall source.unit target.unit degree degreeTwo}
    (first : UnitVertex.Prepared source degree degreeTwo)
    (last : UnitVertex.Prepared target degree degreeTwo)
    (edge : Path.Preparation.Prepared source.unit target.unit degree degreeTwo small
      first.frame last.canonical last.frame)
    (phases : edge.Phases) (sourceIndex : first.frame.val.Index) (leftStart rightStart : Nat)
    (robust : EdgeRobustEndpoints first last edge phases sourceIndex leftStart rightStart)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed) : Type _ :=
  {value : EndpointPoint (phases.robustBridge sourceIndex) robust.1 denominator apart anchor
      ⟨1, InteriorStep.one_inside⟩ //
    value = AnchoredPoint.ofProgram robust.2.2.1 robust.2.2.2.2.1 denominator apart anchor}

/-- Read the original anchored product of a certified robust terminal point. -/
@[expose] public def RobustTerminalPoint.product
    {source target : UnitVertex} {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {small : UnitMoveSmall source.unit target.unit degree degreeTwo}
    (first : UnitVertex.Prepared source degree degreeTwo)
    (last : UnitVertex.Prepared target degree degreeTwo)
    (edge : Path.Preparation.Prepared source.unit target.unit degree degreeTwo small
      first.frame last.canonical last.frame)
    (phases : edge.Phases) (sourceIndex : first.frame.val.Index) (leftStart rightStart : Nat)
    (robust : EdgeRobustEndpoints first last edge phases sourceIndex leftStart rightStart)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (point : RobustTerminalPoint first last edge phases sourceIndex leftStart rightStart robust denominator apart
      anchor) : CoherentNamed :=
  point.val.2.2.2.2.val

/-- Compare the saved robust terminal product to the same selected robust root's quotient and product.

The robust packet already relates its terminal program to the original
target root. Its certified terminal point and the supplied normalization
use the same denominator, apartness and anchor.
-/
public def RobustTerminalPoint.product_equivalent
    {source target : UnitVertex} {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {small : UnitMoveSmall source.unit target.unit degree degreeTwo}
    (first : UnitVertex.Prepared source degree degreeTwo)
    (last : UnitVertex.Prepared target degree degreeTwo)
    (edge : Path.Preparation.Prepared source.unit target.unit degree degreeTwo small
      first.frame last.canonical last.frame)
    (phases : edge.Phases) (sourceIndex : first.frame.val.Index) (leftStart rightStart : Nat)
    (robust : EdgeRobustEndpoints first last edge phases sourceIndex leftStart rightStart)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (point : RobustTerminalPoint first last edge phases sourceIndex leftStart rightStart robust denominator apart
      anchor)
    (normalized : {value : CoherentNamed // value = CoherentNamed.div
      (CoherentNamed.ofApproximation (last.robustRoots.get
        (EdgeRobustEndpoints.targetIndex first last edge phases sourceIndex)).output.val.toApproximation)
      denominator apart})
    (reference : {value : CoherentNamed // value = CoherentNamed.mul anchor normalized.val}) :
    Equivalence.NamedEquivalent (product first last edge phases sourceIndex leftStart rightStart robust
      denominator apart anchor point).name reference.val.name := by
  let selected := EdgeRobustEndpoints.targetIndex first last edge phases sourceIndex
  let numerator := CoherentNamed.ofApproximation (last.robustRoots.get selected).output.val.toApproximation
  have rootRead : point.val.2.1.root.value = robust.2.2.2.2.1.root.value := by
    have read := congrArg (fun value : EndpointPoint (phases.robustBridge sourceIndex) robust.1 denominator
      apart anchor ⟨1, InteriorStep.one_inside⟩ => value.2.1.root.value) point.property
    exact read.trans (AnchoredPoint.ofProgram_rootValue robust.2.2.1 robust.2.2.2.2.1 denominator apart anchor)
  let original := EdgeRobustEndpoints.terminalRootEquivalent first last edge phases sourceIndex
    leftStart rightStart robust
  let relation : Equivalence.NamedEquivalent point.val.2.1.root.value.name numerator.name :=
    original.transport (congrArg CoherentNamed.name rootRead).symm rfl
  exact AnchoredPoint.product_equivalent_of_readbacks point.val numerator normalized reference relation

/-- Read the supplied robust path's original certified terminal point. -/
@[expose] public def RobustPointPath.terminalPoint
    {source target : UnitVertex} {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {small : UnitMoveSmall source.unit target.unit degree degreeTwo}
    (first : UnitVertex.Prepared source degree degreeTwo)
    (last : UnitVertex.Prepared target degree degreeTwo)
    (edge : Path.Preparation.Prepared source.unit target.unit degree degreeTwo small
      first.frame last.canonical last.frame)
    (phases : edge.Phases) (sourceIndex : first.frame.val.Index) (leftStart rightStart : Nat)
    (robust : EdgeRobustEndpoints first last edge phases sourceIndex leftStart rightStart)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (requested : Rational) (targetStart sourceStart : Nat) (targets : List Subdivision.Endpoint)
    (path : @RobustPointPath.{0} source target degree degreeTwo small first last edge phases sourceIndex
      leftStart rightStart robust denominator apart anchor requested targetStart sourceStart targets) :
    RobustTerminalPoint first last edge phases sourceIndex leftStart rightStart robust denominator apart anchor :=
  AnchoredPointPath.terminalPoint (phases.robustBridge sourceIndex) robust.1 robust.2.1 robust.2.2.2.1
    robust.2.2.1 robust.2.2.2.2.1 denominator apart anchor requested targetStart sourceStart targets path

/-- Read the supplied robust continuation's original certified terminal point. -/
@[expose] public def RobustPointContinuation.terminalPoint
    {source target : UnitVertex} {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {small : UnitMoveSmall source.unit target.unit degree degreeTwo}
    (first : UnitVertex.Prepared source degree degreeTwo)
    (last : UnitVertex.Prepared target degree degreeTwo)
    (edge : Path.Preparation.Prepared source.unit target.unit degree degreeTwo small
      first.frame last.canonical last.frame)
    (roots : Path.Preparation.Prepared.RootFamily edge last.roots)
    (phase : edge.Phases) (sourceIndex : first.frame.val.Index) (rebaseLeft rebaseRight : Nat)
    (rebase : EdgeRebaseEndpoints first last edge roots phase sourceIndex rebaseLeft rebaseRight)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (rebaseTerminal : {value : AnchoredPoint (phase.rebaseBridge sourceIndex) rebase.inputs 1 InteriorStep.one_inside
        denominator apart anchor //
      value = AnchoredPoint.ofProgram rebase.terminal rebase.terminalProgram denominator apart anchor})
    (targets : List Subdivision.Endpoint) (requested : Rational) (targetStart sourceStart : Nat)
    (robustLeft robustRight handoffTarget handoffSource : Nat) (tolerance : Rational) (positive : 0 < tolerance)
    (continuation : @RobustPointContinuation.{0} source target degree degreeTwo small first last edge roots phase
      sourceIndex rebaseLeft rebaseRight rebase denominator apart anchor rebaseTerminal targets requested
      targetStart sourceStart robustLeft robustRight handoffTarget handoffSource tolerance positive) :
    RobustTerminalPoint first last edge phase sourceIndex robustLeft robustRight continuation.1 denominator apart
      anchor :=
  RobustPointPath.terminalPoint first last edge phase sourceIndex robustLeft robustRight continuation.1
    denominator apart anchor requested targetStart sourceStart targets continuation.2.2.1

end Purelib.Roots.Coherent.CoherentRoot.Chamber.Power.Interior
