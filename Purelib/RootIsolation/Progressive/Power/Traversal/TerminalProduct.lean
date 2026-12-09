module

public import Purelib.RootIsolation.Progressive.Power.Traversal.Payload
import Purelib.RootIsolation.Progressive.Power.Traversal.TerminalProduct.Single
import Purelib.RootIsolation.Power.Unit.Chain.Basic.Terminal
import Purelib.Data.List.DependentProduct
import Purelib.RootIsolation.Power.Unit.Move.Budget

/-!
# The last robust product of a retained traversal

The final forward phase retains an actual normalized terminal program.
Its comparison follows the saved labels to the original terminal root.
-/

namespace Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain.EdgeEntries

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)
open Purelib.Riemann.RootContinuation.CoherentRoot.Chamber.Power
open Purelib.RootIsolation.Progressive.Power
open Purelib.RootIsolation.Power.Unit.Move.Budget (UnitMoveSmall)

/-- Forward the same normalized reference to the nonempty selected tail. -/
private def PointTraversal.compareFinalProductCons
    {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} {source middle finish : UnitVertex}
    (small : UnitMoveSmall source.unit middle.unit degree degreeTwo)
    (remaining : UnitChain degree degreeTwo middle finish)
    (positiveTail : 0 < remaining.sourceVertices.length)
    (compareTail : PointTraversal.FinalProductQuery remaining) :
    PointTraversal.FinalProductQuery (.cons small remaining) := by
  intro entries terminal edges roots phases label denominator apart anchor requests traversal _ normalized reference
  let selected := traversal.2.2.2.1
  let tail := traversal.2.2.2.2.1
  exact compareTail entries.2 terminal edges.2 roots.2 phases.2 selected.val denominator apart anchor
    requests.2 tail positiveTail normalized reference

/-- Use the final move, or continue into the supplied retained tail. -/
private def PointTraversal.compareFinalProductStep
    {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} {source middle : UnitVertex}
    (small : UnitMoveSmall source.unit middle.unit degree degreeTwo) :
    ∀ {finish : UnitVertex} (remaining : UnitChain degree degreeTwo middle finish),
      PointTraversal.FinalProductQuery remaining → PointTraversal.FinalProductQuery (.cons small remaining) :=
  fun remaining compareTail =>
    UnitChain.selectTerminal (fun chain => PointTraversal.FinalProductQuery chain)
      (@PointTraversal.compareFinalProductSingle degree degreeTwo)
      (@PointTraversal.compareFinalProductCons degree degreeTwo)
      small remaining compareTail

/-- Follow the original chain and selected traversal tail until the final move. -/
private def PointTraversal.readFinalProduct {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} :
    ∀ {start finish : UnitVertex} (chain : UnitChain degree degreeTwo start finish),
      PointTraversal.FinalProductQuery chain
  | _, _, .nil _ => by
    intro _ _ _ _ _ _ _ _ _ _ _ positive _ _
    exact (Nat.not_lt_zero _ positive).elim
  | _, _, .cons small remaining =>
    PointTraversal.compareFinalProductStep small remaining (fun entries terminal edges roots phases label
      denominator apart anchor requests traversal positive normalized reference =>
        PointTraversal.readFinalProduct remaining entries terminal edges roots phases label denominator apart
          anchor requests traversal positive normalized reference)

/-- Read and compare the last robust phase's actual product of a nonempty traversal.

The original selected labels and recursive tails lead to the final robust
terminal point. The reference consumes the same anchor and supplied quotient
of the original final root at the traversal's own terminal label.
-/
public def PointTraversal.compareFinalProduct {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} :
    ∀ {start finish : UnitVertex} (chain : UnitChain degree degreeTwo start finish)
      (entries : SourcePreparations chain) (terminal : UnitVertex.Prepared finish degree degreeTwo)
      (edges : EdgeEntries chain entries terminal) (roots : RootEntries chain entries terminal edges)
      (phases : Phases chain entries terminal edges) (label : Fin degree.value)
      (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
      (requests : PointRequests chain)
      (traversal : PointTraversal chain entries terminal edges roots phases label denominator apart anchor requests),
      0 < chain.sourceVertices.length →
      (normalized : {value : CoherentNamed // value = CoherentNamed.div
        (CoherentNamed.ofApproximation (terminal.robustRoots.get
          (PointTraversal.finalLabel chain entries terminal edges roots phases label denominator apart anchor
            requests traversal)).output.val.toApproximation) denominator apart}) →
      (reference : {value : CoherentNamed // value = CoherentNamed.mul anchor normalized.val}) →
      (product : CoherentNamed) × Equivalence.NamedEquivalent product.name reference.val.name :=
  fun chain => PointTraversal.readFinalProduct chain

end Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain.EdgeEntries
