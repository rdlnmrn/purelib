module

public import Purelib.RootIsolation.Progressive.Power.Traversal.TerminalProduct.Moving.Edge

/-! # Following the original traversal to its last moving product -/

namespace Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain.EdgeEntries

open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)
open Purelib.Geometry.Rational
open Purelib.RootIsolation.Power.Unit.Move.Budget (UnitMoveSmall)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

/-- Follow the actual selected tail when the final original edge is beyond the head. -/
public def PointTraversal.compareLastMovingCons
    {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} {source middle finish : UnitVertex}
    (small : UnitMoveSmall source.unit middle.unit degree degreeTwo)
    (remaining : UnitChain degree degreeTwo middle finish)
    (positiveTail : 0 < (Polygon.Chain.edges middle.value remaining.vertices).length)
    (compareTail : PointTraversal.LastMovingProductQuery remaining) :
    PointTraversal.LastMovingProductQuery (.cons small remaining) := by
  intro entries terminal edges roots phases label denominator apart anchor requests traversal ordinal
  refine Fin.cases ?_ (fun next => ?_) ordinal
  · intro final
    exact (Nat.ne_of_gt positiveTail (Nat.succ.inj final).symm).elim
  · intro final normalized reference
    let selected := traversal.2.2.2.1
    let tail := traversal.2.2.2.2.1
    have selectedMove :
        PointTraversal.readMoveAt (.cons small remaining) entries terminal edges roots phases label
          denominator apart anchor requests traversal next.succ
          PointTraversal.MoveReader.reversedInitialProduct =
        PointTraversal.readMoveAt remaining entries.2 terminal edges.2 roots.2 phases.2 selected.val
          denominator apart anchor requests.2 tail next PointTraversal.MoveReader.reversedInitialProduct := by
      conv =>
        lhs
        unfold PointTraversal.readMoveAt
        unfold PointTraversal.readMoveCons
      erw [Fin.cases_succ]
      rfl
    let comparison := compareTail entries.2 terminal edges.2 roots.2 phases.2 selected.val denominator apart anchor
      requests.2 tail next (Nat.succ.inj final) normalized reference
    exact comparison.transport (congrArg CoherentNamed.name selectedMove).symm rfl

end Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain.EdgeEntries
