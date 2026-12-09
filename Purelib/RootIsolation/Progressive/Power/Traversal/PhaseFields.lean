module

public import Purelib.RootIsolation.Progressive.Power.Traversal.Terminal
import Purelib.Data.List.DependentProduct

/-!
# Rebase and robust fields of a unit-chain move

The original terminal point supplies the scalar product of the paid phase pair.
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

/-- The rebase and robust continuations of the actual retained move field. -/
@[expose] def PointTraversalPhaseFields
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
      denominator apart anchor request) : Type 1 :=
  let target := startPreparation remaining entries.2 terminal
  let move := moveFields.1
  let movePath := moveFields.2.2
  @PointPhaseFields source middle degree degreeTwo small request entries.1 target edges.1 roots.1
    move.2.2.1.val label move.2.2.2.val denominator apart anchor movePath.terminalPoint movePath.targets.val

/-- Read the product retained at the actual robust terminal point. -/
@[expose] def PointPhaseFields.terminalProduct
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
      label move denominator apart anchor moveTerminal targets) : CoherentNamed :=
  @Interior.RobustTerminalPoint.product source target degree degreeTwo small first last edge phase
    (Fin.cast first.frame_degree.symm label) request.robustLeft request.robustRight phaseFields.2.1
    denominator apart anchor
    (@PointPhaseFields.terminalPoint source target degree degreeTwo small request first last edge roots phase label
      move denominator apart anchor moveTerminal targets phaseFields)

end Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain.EdgeEntries
