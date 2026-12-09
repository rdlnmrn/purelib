module

public import Purelib.RootIsolation.Progressive.Power.LiftEdges
import Purelib.Tactic.QuotientFreeOmega

/-! # The original moving edge behind the final three retained lift occurrences -/

namespace Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain

open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)
open Purelib.Geometry.Rational

/-- Each of the final three lifted occurrences uses the same original last moving edge. -/
public theorem liftParameterEdgePhase_final_move {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {start finish : UnitVertex} (chain : UnitChain degree degreeTwo start finish)
    (index : Fin (Polygon.Chain.edges start.value chain.liftParameterVertices).length)
    (lastBlock : (Polygon.Chain.edges start.value chain.liftParameterVertices).length ≤ index.val + 3) :
    (chain.liftParameterEdgePhase index).1.val + 1 =
      (Polygon.Chain.edges start.value chain.vertices).length := by
  let moves := Polygon.Chain.edges start.value chain.vertices
  let phase := chain.liftParameterEdgePhase index
  have codeRead : 3 * phase.1.val + phase.2.val = index.val :=
    chain.liftParameterEdgePhase_code index
  have within := phase.1.isLt
  change phase.1.val < moves.length at within
  have phaseWithin := phase.2.isLt
  have block : 3 * moves.length ≤ index.val + 3 :=
    chain.liftParameterEdges_length.symm.trans_le lastBlock
  change phase.1.val + 1 = moves.length
  omega0

end Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain
