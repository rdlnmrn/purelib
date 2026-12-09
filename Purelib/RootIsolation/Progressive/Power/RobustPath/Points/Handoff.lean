module

public import Purelib.RootIsolation.Progressive.Power.RobustPath
public import Purelib.Riemann.RootContinuation.PowerSubdivision.Points
import Purelib.Data.Gaussian.Norm.Nonzero
import Purelib.RootIsolation.Progressive.Chamber.Frame
import Purelib.Riemann.RootContinuation.CoherentRoot.Chamber.Interior

/-! # Paid crossings between retained robust and move points -/

namespace Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain.EdgeEntries

open Purelib
open Purelib.Data.Gaussian.Norm.Nonzero (nonzero_of_normSq_eq_one)
open Purelib.RootIsolation.Progressive.Chamber.Frame (ChamberFrame)
open Purelib.RootIsolation.Progressive.Power
open Purelib.Riemann.RootContinuation.CoherentRoot.Chamber
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)
open Purelib.RootIsolation.Power.Unit.Move.Budget (UnitMoveSmall)
open Purelib.Riemann.RootContinuation.CoherentRoot.Chamber.Power
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

/-- Pay the original robust terminal to the selected next move initial point.

Both endpoint points and the two phase packets are supplied original values.
The selected next move starts at the exact occurrence chosen by the robust
phase. Their root handoff is lifted through the common denominator and
anchor, retaining both product owners and the requested comparison.
-/
public def payRobustToNextMove
    {source middle nextVertex finish : UnitVertex} {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {small : UnitMoveSmall source.unit middle.unit degree degreeTwo}
    (first : UnitVertex.Prepared source degree degreeTwo)
    (nextSmall : UnitMoveSmall middle.unit nextVertex.unit degree degreeTwo)
    (remaining : UnitChain degree degreeTwo nextVertex finish)
    (entries : SourcePreparations (.cons nextSmall remaining)) (terminal : UnitVertex.Prepared finish degree degreeTwo)
    (edges : EdgeEntries (.cons nextSmall remaining) entries terminal)
    (roots : RootEntries (.cons nextSmall remaining) entries terminal edges)
    (phases : Phases (.cons nextSmall remaining) entries terminal edges)
    (edge : Unit.Move.Path.Preparation.Prepared source.unit middle.unit degree degreeTwo small
      first.frame (startPreparation (.cons nextSmall remaining) entries terminal).canonical
        (startPreparation (.cons nextSmall remaining) entries terminal).frame)
    (phase : edge.Phases) (sourceIndex : first.frame.val.Index)
    (robustLeft robustRight : Nat)
    (robust : Interior.EdgeRobustEndpoints first (startPreparation (.cons nextSmall remaining) entries terminal)
      edge phase sourceIndex robustLeft robustRight)
    (positive : 0 < (UnitChain.cons nextSmall remaining).sourceVertices.length) (nextLeft nextRight : Nat)
    (next : MoveEndpointsHead (.cons nextSmall remaining) entries terminal edges roots phases positive
      (Fin.cast ((congrArg ChamberFrame.degree
          (startPreparation (.cons nextSmall remaining) entries terminal).canonical.frame_eq).trans
        (Frame.Basic.chamberFrame_degree (nonzero_of_normSq_eq_one middle.unit) degree degreeTwo))
        (phase.rebaseIndex sourceIndex)) nextLeft nextRight)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (robustPoint : {value : Interior.AnchoredPoint (phase.robustBridge sourceIndex) robust.1 1
        InteriorStep.one_inside denominator apart anchor //
      value = Interior.AnchoredPoint.ofProgram robust.2.2.1 robust.2.2.2.2.1 denominator apart anchor})
    (nextPoint : {value : Interior.AnchoredPoint next.2.2.2.val.actualBridge.val next.2.2.2.val.actualInputs 0
        InteriorStep.zero_inside denominator apart anchor //
      value = Interior.AnchoredPoint.ofProgram next.2.2.2.val.firstPoint next.2.2.2.val.firstProgram
        denominator apart anchor})
    (targetStart sourceStart : Nat) (tolerance : Rational) (tolerancePositive : 0 < tolerance) :
    Interior.AnchoredProductPayment robustPoint.val.2.2.2.2.val nextPoint.val.2.2.2.2.val
      targetStart sourceStart tolerance tolerancePositive := by
  let nextChain := UnitChain.cons nextSmall remaining
  let nextPacket := next.2.2.2.val
  let rootHandoff := edgeRobustToNextMove first nextChain entries terminal edges roots phases edge phase sourceIndex
    robustLeft robustRight robust positive nextLeft nextRight next
  let rootPrograms := rootHandoff.transport rfl next.2.2.2.property.symm
  exact Interior.payAnchoredProgramHandoff denominator apart anchor
    robust.2.2.1 robust.2.2.2.2.1 robustPoint
    nextPacket.firstPoint nextPacket.firstProgram nextPoint rootPrograms
    targetStart sourceStart tolerance tolerancePositive

end Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain.EdgeEntries
