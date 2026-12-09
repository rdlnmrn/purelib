module

public import Purelib.RootIsolation.Progressive.Power.Traversal.Payload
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

/-- Retain a crossing when the supplied first point has the same optional product. -/
private def PointCross.retarget (source : CoherentNamed) (request : PointRequest)
    {first actual : Option CoherentNamed} (read : first = actual)
    (crossing : PointCross source actual request) : PointCross source first request :=
  Eq.mpr (congrArg (fun target => PointCross source target request) read) crossing

/-- Pay the crossing from a supplied robust point to the original initial point of one move. -/
private def preparePointCrossToHead
    {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} {source middle nextVertex finish : UnitVertex}
    {small : UnitMoveSmall source.unit middle.unit degree degreeTwo}
    (first : UnitVertex.Prepared source degree degreeTwo)
    (nextSmall : UnitMoveSmall middle.unit nextVertex.unit degree degreeTwo)
    (remaining : UnitChain degree degreeTwo nextVertex finish)
    (entries : SourcePreparations (.cons nextSmall remaining)) (terminal : UnitVertex.Prepared finish degree degreeTwo)
    (edges : EdgeEntries (.cons nextSmall remaining) entries terminal)
    (roots : RootEntries (.cons nextSmall remaining) entries terminal edges)
    (phases : Phases (.cons nextSmall remaining) entries terminal edges)
    (edge : Preparation.Prepared source.unit middle.unit degree degreeTwo small first.frame
      (startPreparation (.cons nextSmall remaining) entries terminal).canonical
      (startPreparation (.cons nextSmall remaining) entries terminal).frame)
    (phase : edge.Phases) (sourceIndex : first.frame.val.Index) (request : PointRequest)
    (robust : Interior.EdgeRobustEndpoints first (startPreparation (.cons nextSmall remaining) entries terminal)
      edge phase sourceIndex request.robustLeft request.robustRight)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (point : Interior.RobustTerminalPoint first (startPreparation (.cons nextSmall remaining) entries terminal)
      edge phase sourceIndex request.robustLeft request.robustRight robust denominator apart anchor)
    (positive : 0 < (UnitChain.cons nextSmall remaining).sourceVertices.length)
    (nextRequest : PointRequest)
    (moveFields : PointMoveFields (.cons nextSmall remaining) positive entries terminal edges roots phases
      (PointRebaseLabel first (startPreparation (.cons nextSmall remaining) entries terminal) edge phase sourceIndex)
      denominator apart anchor nextRequest) :
    PointCross (Interior.RobustTerminalPoint.product first (startPreparation (.cons nextSmall remaining) entries
      terminal) edge phase sourceIndex request.robustLeft request.robustRight robust denominator apart anchor point)
      (some (MovePointPathHead.initialProduct nextSmall remaining positive entries terminal edges roots phases
        (PointRebaseLabel first (startPreparation (.cons nextSmall remaining) entries terminal) edge phase sourceIndex)
        nextRequest.moveLeft nextRequest.moveRight moveFields.1 denominator apart anchor nextRequest.moveRequested
        nextRequest.initial moveFields.2.1 nextRequest.rootTargetStart nextRequest.rootSourceStart
        nextRequest.moveTargetStart nextRequest.moveSourceStart moveFields.2.2)) request :=
  payRobustToNextMove first nextSmall remaining entries terminal edges roots phases edge phase sourceIndex
    request.robustLeft request.robustRight robust positive nextRequest.moveLeft nextRequest.moveRight moveFields.1
    denominator apart anchor point moveFields.2.2.initialPoint request.crossTarget request.crossSource
    request.crossTolerance request.crossPositive

/-- Pay the crossing from the supplied robust point to the actual first point of a retained tail. -/
def preparePointCross
    {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} {source middle finish : UnitVertex}
    {small : UnitMoveSmall source.unit middle.unit degree degreeTwo}
    (first : UnitVertex.Prepared source degree degreeTwo)
    (remaining : UnitChain degree degreeTwo middle finish) :
    ∀ (entries : SourcePreparations remaining) (terminal : UnitVertex.Prepared finish degree degreeTwo)
      (edges : EdgeEntries remaining entries terminal) (roots : RootEntries remaining entries terminal edges)
      (phases : Phases remaining entries terminal edges)
      (edge : Preparation.Prepared source.unit middle.unit degree degreeTwo small first.frame
        (startPreparation remaining entries terminal).canonical (startPreparation remaining entries terminal).frame)
      (phase : edge.Phases) (sourceIndex : first.frame.val.Index) (request : PointRequest)
      (robust : Interior.EdgeRobustEndpoints first (startPreparation remaining entries terminal)
        edge phase sourceIndex request.robustLeft request.robustRight)
      (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
      (robustPoint : Interior.RobustTerminalPoint first (startPreparation remaining entries terminal)
        edge phase sourceIndex request.robustLeft request.robustRight robust denominator apart anchor)
      (requests : PointRequests remaining)
      (tail : PointTraversal remaining entries terminal edges roots phases
        (PointRebaseLabel first (startPreparation remaining entries terminal) edge phase sourceIndex)
        denominator apart anchor requests),
      PointCross (Interior.RobustTerminalPoint.product first (startPreparation remaining entries terminal) edge phase
        sourceIndex request.robustLeft request.robustRight robust denominator apart anchor robustPoint)
          tail.1 request := by
  cases remaining with
  | nil vertex =>
    intro entries terminal edges roots phases edge phase sourceIndex request robust denominator apart anchor point
      requests tail
    have firstRead : tail.1 = none := tail.2.property
    exact PointCross.retarget point.val.2.2.2.2.val request firstRead PUnit.unit.{2}
  | cons nextSmall nextRemaining =>
    intro entries terminal edges roots phases edge phase sourceIndex request robust denominator apart anchor point
      requests tail
    let nextPositive : 0 < (UnitChain.cons nextSmall nextRemaining).sourceVertices.length := Nat.zero_lt_succ _
    let nextRequest := requests.1
    have firstRead := tail.2.1.property
    let payment := preparePointCrossToHead first nextSmall nextRemaining entries terminal edges roots phases edge
      phase sourceIndex request robust denominator apart anchor point nextPositive nextRequest tail.2.1.val
    exact PointCross.retarget point.val.2.2.2.2.val request firstRead payment

end Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain.EdgeEntries
