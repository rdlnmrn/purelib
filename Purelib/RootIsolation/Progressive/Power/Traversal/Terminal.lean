module

public import Purelib.RootIsolation.Progressive.Power.Traversal.Head

/-!
# Certified robust termini of unit-chain phase pairs

The retained robust path supplies the terminal point of the actual phase pair.
-/

public section

namespace Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain.EdgeEntries

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Norm.Nonzero (nonzero_of_normSq_eq_one)
open Purelib.RootIsolation.Progressive.Chamber.Frame (ChamberFrame)
open Purelib.RootIsolation.Progressive.Power
open Purelib.RootIsolation.Progressive.Power.Unit.Move.Path
open Purelib.RootIsolation.Power.Unit.Move.Budget (UnitMoveSmall)
open Purelib.Riemann.Branches.ClearSheetContinuation
open Purelib.Riemann.RootContinuation.CoherentRoot.Chamber
open Purelib.Riemann.RootContinuation.CoherentRoot.Chamber.Power
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)

/-- Read the robust terminal while retaining the original rebase packet as a value. -/
@[expose] def PointRebaseField.robustTerminalPoint
    {source target : UnitVertex} {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {small : UnitMoveSmall source.unit target.unit degree degreeTwo}
    (request : PointRequest)
    (first : UnitVertex.Prepared source degree degreeTwo)
    (last : UnitVertex.Prepared target degree degreeTwo)
    (edge : Preparation.Prepared source.unit target.unit degree degreeTwo small
      first.frame last.canonical last.frame)
    (roots : Preparation.Prepared.Roots edge last.roots)
    (phase : edge.Phases) (label : Fin degree.value)
    (move : Interior.EdgeMoveEndpoints first last edge roots label request.moveLeft request.moveRight)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (moveTerminal : {value : Interior.AnchoredPoint move.actualBridge.val move.actualInputs 1 InteriorStep.one_inside
        denominator apart anchor //
      value = Interior.AnchoredPoint.ofProgram move.lastPoint move.lastProgram denominator apart anchor})
    (targets : List Subdivision.Endpoint)
    (rebase : @PointRebaseField source target degree degreeTwo small request first last edge roots phase label move
      denominator apart anchor moveTerminal targets)
    (robust : @PointRobustField source target degree degreeTwo small request first last edge roots phase
      (Fin.cast first.frame_degree.symm label) rebase.1 denominator apart anchor
      (@PointRebaseField.terminalPoint source target degree degreeTwo small request first last edge roots phase label
        move denominator apart anchor moveTerminal targets rebase) targets) :
    Interior.RobustTerminalPoint first last edge phase (Fin.cast first.frame_degree.symm label)
      request.robustLeft request.robustRight robust.1 denominator apart anchor :=
  @Interior.RobustPointContinuation.terminalPoint source target degree degreeTwo small first last edge roots phase
    (Fin.cast first.frame_degree.symm label) request.rebaseLeft request.rebaseRight rebase.1 denominator apart anchor
    (@PointRebaseField.terminalPoint source target degree degreeTwo small request first last edge roots phase label
      move denominator apart anchor moveTerminal targets rebase) targets request.robustRequested
    request.robustTargetStart request.robustSourceStart
    request.robustLeft request.robustRight request.rebaseRobustTarget request.rebaseRobustSource
    request.rebaseRobustTolerance request.rebaseRobustPositive robust

/-- Read the original certified robust terminal point of the supplied phase pair. -/
@[expose] def PointPhaseFields.terminalPoint
    {source target : UnitVertex} {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {small : UnitMoveSmall source.unit target.unit degree degreeTwo}
    (request : PointRequest)
    (first : UnitVertex.Prepared source degree degreeTwo)
    (last : UnitVertex.Prepared target degree degreeTwo)
    (edge : Preparation.Prepared source.unit target.unit degree degreeTwo small
      first.frame last.canonical last.frame)
    (roots : Preparation.Prepared.Roots edge last.roots)
    (phase : edge.Phases) (label : Fin degree.value)
    (move : Interior.EdgeMoveEndpoints first last edge roots label request.moveLeft request.moveRight)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (moveTerminal : {value : Interior.AnchoredPoint move.actualBridge.val move.actualInputs 1 InteriorStep.one_inside
        denominator apart anchor //
      value = Interior.AnchoredPoint.ofProgram move.lastPoint move.lastProgram denominator apart anchor})
    (targets : List Subdivision.Endpoint)
    (phaseFields : @PointPhaseFields source target degree degreeTwo small request first last edge roots phase
      label move denominator apart anchor moveTerminal targets) :
    Interior.RobustTerminalPoint first last edge phase (Fin.cast first.frame_degree.symm label)
      request.robustLeft request.robustRight phaseFields.2.1 denominator apart anchor :=
  @PointRebaseField.robustTerminalPoint source target degree degreeTwo small request first last edge roots phase
    label move denominator apart anchor moveTerminal targets phaseFields.1 phaseFields.2

end Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain.EdgeEntries
