module

public import Purelib.RootIsolation.Progressive.Power.Traversal.Step
import Purelib.Data.List.DependentProduct

/-!
# One step of a retained unit-chain point traversal

An actual head retains its move, rebase and robust continuation and the
paid crossing to its selected original tail.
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

/-- Prepare the two paid continuations using one supplied move's original programs and clock word. -/
private def preparePointPhasesAtMove
    {source target : UnitVertex} {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {small : UnitMoveSmall source.unit target.unit degree degreeTwo}
    (r : PointRequest) (first : UnitVertex.Prepared source degree degreeTwo)
    (last : UnitVertex.Prepared target degree degreeTwo)
    (edge : Preparation.Prepared source.unit target.unit degree degreeTwo small
      first.frame last.canonical last.frame)
    (roots : Preparation.Prepared.Roots edge last.roots)
    {saved : edge.Phases}
    (phase : {value : edge.Phases // value = saved ∧
      (⟨edge, value⟩ : (prepared : Preparation.Prepared source.unit target.unit degree degreeTwo small
        first.frame last.canonical last.frame) × prepared.Phases) =
        Preparation.prepareWithPhases source.unit target.unit degree degreeTwo small
          first.frame last.canonical last.frame first.sourceOwners last.sourceStates})
    (label : Fin degree.value)
    (move : Interior.EdgeMoveEndpoints first last edge roots label r.moveLeft r.moveRight)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (clocks : Interior.EdgeMoveClocks first last edge roots label r.moveLeft r.moveRight move
      denominator apart anchor r.moveRequested r.initial)
    (movePath : Interior.MovePointPath.{0} first last edge roots label r.moveLeft r.moveRight move
      denominator apart anchor r.moveRequested r.initial r.rootTargetStart r.rootSourceStart
      r.moveTargetStart r.moveSourceStart clocks) :
    @PointPhaseFields source target degree degreeTwo small r first last edge roots phase.val label move
      denominator apart anchor movePath.terminalPoint movePath.targets.val :=
  let rebase := Interior.prepareRebasePointContinuation first last edge roots phase.val
    phase.property.2 label r.moveLeft r.moveRight move
    denominator apart anchor movePath.terminalPoint r.rebaseRequested r.rebaseRequestedPositive
    r.rebaseTargetStart r.rebaseSourceStart clocks.2.1.stage movePath.targets
    r.rebaseLeft r.rebaseRight r.moveRebaseTarget r.moveRebaseSource r.moveRebaseTolerance r.moveRebasePositive
  let sourceIndex := Fin.cast first.frame_degree.symm label
  let terminalPoint := @PointRebaseField.terminalPoint source target degree degreeTwo small r first last edge roots
    phase.val label move denominator apart anchor movePath.terminalPoint movePath.targets.val rebase
  let robust := Interior.prepareRobustPointContinuation first last edge roots phase.val
    phase.property.2 sourceIndex r.rebaseLeft r.rebaseRight rebase.1
    denominator apart anchor terminalPoint r.robustRequested r.robustRequestedPositive
    r.robustTargetStart r.robustSourceStart clocks.2.1.stage movePath.targets
    r.robustLeft r.robustRight r.rebaseRobustTarget r.rebaseRobustSource
    r.rebaseRobustTolerance r.rebaseRobustPositive
  ⟨rebase, robust⟩

/-- Prepare both continuations of the actual retained move path and its clock word. -/
def preparePointTraversalPhaseFields
    {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} {source middle finish : UnitVertex}
    (small : UnitMoveSmall source.unit middle.unit degree degreeTwo)
    (remaining : UnitChain degree degreeTwo middle finish)
    (entries : SourcePreparations (.cons small remaining)) (terminal : UnitVertex.Prepared finish degree degreeTwo)
    (edges : EdgeEntries (.cons small remaining) entries terminal)
    (roots : RootEntries (.cons small remaining) entries terminal edges)
    (phases : Phases (.cons small remaining) entries terminal edges) (label : Fin degree.value)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (request : PointRequest) (positive : 0 < (UnitChain.cons small remaining).sourceVertices.length)
    (moveFields : PointMoveFields (.cons small remaining) positive entries terminal edges roots phases label
      denominator apart anchor request) :
    PointTraversalPhaseFields small remaining entries terminal edges roots phases label
      denominator apart anchor request positive moveFields :=
  preparePointPhasesAtMove request entries.1 (startPreparation remaining entries.2 terminal) edges.1 roots.1
    moveFields.1.2.2.1 label moveFields.1.2.2.2.val denominator apart anchor moveFields.2.1 moveFields.2.2

end Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain.EdgeEntries
