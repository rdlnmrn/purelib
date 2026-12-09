module

public import Purelib.RootIsolation.Progressive.Power.Traversal.Cross


/-!
# Point traversals along the retained unit-chain phases

The chain's actual heads and original tail form an ordered path that retains
its move, rebase, and robust points together with their requested payments.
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

/-- Cross from the original robust terminal of a phase pair to the selected traversal tail. -/
def PointPhaseFields.payCrossing
    {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} {source target finish : UnitVertex}
    {small : UnitMoveSmall source.unit target.unit degree degreeTwo}
    (remaining : UnitChain degree degreeTwo target finish)
    (entries : SourcePreparations remaining) (terminal : UnitVertex.Prepared finish degree degreeTwo)
    (edges : EdgeEntries remaining entries terminal)
    (roots : RootEntries remaining entries terminal edges)
    (phases : Phases remaining entries terminal edges)
    (request : PointRequest)
    (first : UnitVertex.Prepared source degree degreeTwo)
    (edge : Preparation.Prepared source.unit target.unit degree degreeTwo small
      first.frame (startPreparation remaining entries terminal).canonical
        (startPreparation remaining entries terminal).frame)
    (root : Preparation.Prepared.Roots edge (startPreparation remaining entries terminal).roots)
    (phase : edge.Phases) (label : Fin degree.value)
    (move : Interior.EdgeMoveEndpoints first (startPreparation remaining entries terminal) edge root label
      request.moveLeft request.moveRight)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (moveTerminal : {value : Interior.AnchoredPoint move.actualBridge.val move.actualInputs 1 InteriorStep.one_inside
        denominator apart anchor //
      value = Interior.AnchoredPoint.ofProgram move.lastPoint move.lastProgram denominator apart anchor})
    (targets : List Subdivision.Endpoint)
    (phaseFields : PointPhaseFields request first (startPreparation remaining entries terminal) edge root phase
      label move denominator apart anchor moveTerminal targets) (requests : PointRequests remaining)
    (tail : PointTraversal remaining entries terminal edges roots phases
      (PointRebaseLabel first (startPreparation remaining entries terminal) edge phase
        (Fin.cast first.frame_degree.symm label))
      denominator apart anchor requests) :
    PointCross (PointPhaseFields.terminalProduct request first (startPreparation remaining entries terminal) edge root
      phase label move denominator apart anchor moveTerminal targets phaseFields) tail.1 request :=
  @preparePointCross degree degreeTwo source target finish small first remaining entries terminal edges roots phases
    edge phase (Fin.cast first.frame_degree.symm label) request phaseFields.2.1 denominator apart anchor
    (@PointPhaseFields.terminalPoint source target degree degreeTwo small request first
      (startPreparation remaining entries terminal) edge root phase label move denominator apart anchor
      moveTerminal targets phaseFields) requests tail

end Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain.EdgeEntries
