module

public import Purelib.RootIsolation.Progressive.Power.Traversal.TerminalProduct.Moving.Edge
import Purelib.RootIsolation.Progressive.Power.Traversal.TerminalProduct.Moving.Tail
import Purelib.RootIsolation.Power.Unit.Chain.Basic.Terminal
import Purelib.RootIsolation.Progressive.Power.LiftEdges

/-! # The first reverse visit of the retained traversal's original final move -/

namespace Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain.EdgeEntries

open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)

/-- Compare the actual first reversed moving product of the original final edge to its retained normalization.

The bounded position selects the same cached move as the original directed
reader. Each recursive step uses its original selected label. The final
phase and the two stored stationary handoffs keep the supplied reference
at the original terminal root.
-/
public def PointTraversal.compareLastMovingProduct {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} :
    ∀ {start finish : UnitVertex} (chain : UnitChain degree degreeTwo start finish),
      PointTraversal.LastMovingProductQuery chain
  | _, _, .nil _ => fun _ _ _ _ _ _ _ _ _ _ _ index => Fin.elim0 index
  | _, _, .cons small remaining =>
    UnitChain.selectTerminal
      (fun chain => PointTraversal.LastMovingProductQuery chain)
      (@PointTraversal.compareLastMovingSingle degree degreeTwo)
      (fun move tail positive compared =>
        PointTraversal.compareLastMovingCons move tail
          (positive.trans_eq tail.originalParameterEdges_length.symm) compared)
      small remaining (fun entries terminal edges roots phases label denominator apart anchor requests traversal
          index final normalized reference =>
        PointTraversal.compareLastMovingProduct remaining entries terminal edges roots phases label
          denominator apart anchor requests traversal index final normalized reference)

end Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain.EdgeEntries
