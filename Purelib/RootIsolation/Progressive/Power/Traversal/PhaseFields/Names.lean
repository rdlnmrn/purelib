module

public import Purelib.RootIsolation.Progressive.Power.Traversal.PhaseFields
public import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Riemann.RootContinuation.PowerSubdivision.Rebase.IncomingName
import Purelib.Riemann.RootContinuation.PowerSubdivision.Robust.IncomingName

/-! # Carried names at the original stationary termini of a retained move -/

namespace Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain.EdgeEntries

open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)
open Purelib.RootIsolation.Progressive.Power.Unit.Move.Path
open Purelib.RootIsolation.Power.Unit.Move.Budget (UnitMoveSmall)
open Purelib.Riemann.RootContinuation.CoherentRoot.Chamber
open Purelib.Riemann.RootContinuation.CoherentRoot.Chamber.Power
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)

/-- Read the original product at the saved terminal point of the rebase field. -/
private def PointRebaseField.terminalProduct
    {source target : UnitVertex} {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {small : UnitMoveSmall source.unit target.unit degree degreeTwo}
    (request : PointRequest) (first : UnitVertex.Prepared source degree degreeTwo)
    (last : UnitVertex.Prepared target degree degreeTwo)
    (edge : Preparation.Prepared source.unit target.unit degree degreeTwo small
      first.frame last.canonical last.frame)
    (roots : Preparation.Prepared.Roots edge last.roots) (phase : edge.Phases)
    (label : Fin degree.value)
    (move : Interior.EdgeMoveEndpoints first last edge roots label request.moveLeft request.moveRight)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (moveTerminal : {value : Interior.AnchoredPoint move.actualBridge.val move.actualInputs 1 InteriorStep.one_inside
        denominator apart anchor //
      value = Interior.AnchoredPoint.ofProgram move.lastPoint move.lastProgram denominator apart anchor})
    {targets : List Subdivision.Endpoint}
    (rebase : @PointRebaseField source target degree degreeTwo small request first last edge roots phase label move
      denominator apart anchor moveTerminal targets) : CoherentNamed :=
  (@PointRebaseField.terminalPoint source target degree degreeTwo small request first last edge roots phase label
      move denominator apart anchor moveTerminal targets rebase).val.2.2.2.2.val

/-- Read the carried terminal name of the original rebase field through its incoming payment. -/
private def PointRebaseField.reverseTerminalName
    {source target : UnitVertex} {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {small : UnitMoveSmall source.unit target.unit degree degreeTwo}
    (request : PointRequest) (first : UnitVertex.Prepared source degree degreeTwo)
    (last : UnitVertex.Prepared target degree degreeTwo)
    (edge : Preparation.Prepared source.unit target.unit degree degreeTwo small
      first.frame last.canonical last.frame)
    (roots : Preparation.Prepared.Roots edge last.roots) (phase : edge.Phases)
    (label : Fin degree.value)
    (move : Interior.EdgeMoveEndpoints first last edge roots label request.moveLeft request.moveRight)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (moveTerminal : {value : Interior.AnchoredPoint move.actualBridge.val move.actualInputs 1 InteriorStep.one_inside
        denominator apart anchor //
      value = Interior.AnchoredPoint.ofProgram move.lastPoint move.lastProgram denominator apart anchor})
    {targets : List Subdivision.Endpoint}
    (rebase : @PointRebaseField source target degree degreeTwo small request first last edge roots phase label move
      denominator apart anchor moveTerminal targets)
    (aligned : (⟨edge, phase⟩ : (saved : Preparation.Prepared source.unit target.unit degree degreeTwo small
        first.frame last.canonical last.frame) × saved.Phases) =
      Preparation.prepareWithPhases source.unit target.unit degree degreeTwo small
        first.frame last.canonical last.frame first.sourceOwners last.sourceStates) :
    NamedEquivalent
      (@PointRebaseField.terminalProduct source target degree degreeTwo small request first last edge roots phase
        label move denominator apart anchor moveTerminal targets rebase).name
      moveTerminal.val.2.2.2.2.val.name := by
  exact @Interior.RebasePointContinuation.reversedTerminalName source target degree degreeTwo
    small first last edge roots phase label request.moveLeft request.moveRight move denominator apart anchor
    moveTerminal targets request.rebaseRequested request.rebaseTargetStart request.rebaseSourceStart request.rebaseLeft
    request.rebaseRight request.moveRebaseTarget request.moveRebaseSource request.moveRebaseTolerance
    request.moveRebasePositive rebase aligned

/-- Read the carried name from the original robust terminal to the original rebase terminal. -/
private def PointPhaseFields.reverseRobustName
    {source target : UnitVertex} {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {small : UnitMoveSmall source.unit target.unit degree degreeTwo}
    (request : PointRequest) (first : UnitVertex.Prepared source degree degreeTwo)
    (last : UnitVertex.Prepared target degree degreeTwo)
    (edge : Preparation.Prepared source.unit target.unit degree degreeTwo small
      first.frame last.canonical last.frame)
    (roots : Preparation.Prepared.Roots edge last.roots) (phase : edge.Phases)
    (label : Fin degree.value)
    (move : Interior.EdgeMoveEndpoints first last edge roots label request.moveLeft request.moveRight)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (moveTerminal : {value : Interior.AnchoredPoint move.actualBridge.val move.actualInputs 1 InteriorStep.one_inside
        denominator apart anchor //
      value = Interior.AnchoredPoint.ofProgram move.lastPoint move.lastProgram denominator apart anchor})
    {targets : List Subdivision.Endpoint}
    (fields : @PointPhaseFields source target degree degreeTwo small request first last edge roots phase label move
      denominator apart anchor moveTerminal targets)
    (aligned : (⟨edge, phase⟩ : (saved : Preparation.Prepared source.unit target.unit degree degreeTwo small
        first.frame last.canonical last.frame) × saved.Phases) =
      Preparation.prepareWithPhases source.unit target.unit degree degreeTwo small
        first.frame last.canonical last.frame first.sourceOwners last.sourceStates) :
    NamedEquivalent
      (@PointPhaseFields.terminalProduct source target degree degreeTwo small request first last edge roots phase
        label move denominator apart anchor moveTerminal targets fields).name
      (@PointRebaseField.terminalProduct source target degree degreeTwo small request first last edge roots phase label
      move denominator apart anchor moveTerminal targets fields.1).name := by
  let sourceIndex := Fin.cast first.frame_degree.symm label
  let rebase := fields.1
  let robust := fields.2
  let rebaseTerminal := @PointRebaseField.terminalPoint source target degree degreeTwo small request first last edge
    roots phase label move denominator apart anchor moveTerminal targets rebase
  exact @Interior.RobustPointContinuation.reversedTerminalName source target degree degreeTwo
    small first last edge roots phase sourceIndex request.rebaseLeft request.rebaseRight rebase.1 denominator apart
    anchor rebaseTerminal targets request.robustRequested request.robustTargetStart request.robustSourceStart
    request.robustLeft request.robustRight request.rebaseRobustTarget request.rebaseRobustSource
    request.rebaseRobustTolerance request.rebaseRobustPositive robust aligned

/-- Read the carried name from the original robust terminal through both stationary phases.

The original paired fields share their rebase terminal point. Each name
comparison uses its original endpoint programs and incoming payment.
-/
public def PointPhaseFields.reverseTerminalName
    {source target : UnitVertex} {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {small : UnitMoveSmall source.unit target.unit degree degreeTwo}
    (request : PointRequest) (first : UnitVertex.Prepared source degree degreeTwo)
    (last : UnitVertex.Prepared target degree degreeTwo)
    (edge : Preparation.Prepared source.unit target.unit degree degreeTwo small
      first.frame last.canonical last.frame)
    (roots : Preparation.Prepared.Roots edge last.roots) (phase : edge.Phases)
    (label : Fin degree.value)
    (move : Interior.EdgeMoveEndpoints first last edge roots label request.moveLeft request.moveRight)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (moveTerminal : {value : Interior.AnchoredPoint move.actualBridge.val move.actualInputs 1 InteriorStep.one_inside
        denominator apart anchor //
      value = Interior.AnchoredPoint.ofProgram move.lastPoint move.lastProgram denominator apart anchor})
    {targets : List Subdivision.Endpoint}
    (fields : @PointPhaseFields source target degree degreeTwo small request first last edge roots phase label move
      denominator apart anchor moveTerminal targets)
    (aligned : (⟨edge, phase⟩ : (saved : Preparation.Prepared source.unit target.unit degree degreeTwo small
        first.frame last.canonical last.frame) × saved.Phases) =
      Preparation.prepareWithPhases source.unit target.unit degree degreeTwo small
        first.frame last.canonical last.frame first.sourceOwners last.sourceStates) :
    NamedEquivalent
      (@PointPhaseFields.terminalProduct source target degree degreeTwo small request first last edge roots phase
        label move denominator apart anchor moveTerminal targets fields).name
      moveTerminal.val.2.2.2.2.val.name :=
  NamedEquivalent.trans
    (@PointPhaseFields.reverseRobustName source target degree degreeTwo small request first last edge roots phase
      label move denominator apart anchor moveTerminal targets fields aligned)
    (@PointRebaseField.reverseTerminalName source target degree degreeTwo small request first last edge roots phase
      label move denominator apart anchor moveTerminal targets fields.1 aligned)

end Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain.EdgeEntries
