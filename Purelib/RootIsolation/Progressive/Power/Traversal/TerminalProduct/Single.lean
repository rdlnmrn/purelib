module

public import Purelib.RootIsolation.Progressive.Power.Traversal.Payload
import Purelib.RootIsolation.Progressive.Power.Traversal.TerminalProduct.Phase
import Purelib.Data.List.DependentProduct
import Purelib.RootIsolation.Power.Unit.Move.Budget

/-!
# The terminal robust comparison of the single retained final edge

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

/-- The comparison with the original terminal root for one supplied chain. -/
@[expose] public def PointTraversal.FinalProductQuery
    {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {start finish : UnitVertex} (chain : UnitChain degree degreeTwo start finish) : Type 2 :=
  ∀ (entries : SourcePreparations chain) (terminal : UnitVertex.Prepared finish degree degreeTwo)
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
    (product : CoherentNamed) × Equivalence.NamedEquivalent product.name reference.val.name

/-- The saved final-label quotient is the quotient at the one retained move's target. -/
public theorem PointTraversal.finalQuotientAtSingle
    {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} {source finish : UnitVertex}
    (small : UnitMoveSmall source.unit finish.unit degree degreeTwo)
    (entries : SourcePreparations (.cons small (.nil finish))) (terminal : UnitVertex.Prepared finish degree degreeTwo)
    (edges : EdgeEntries (.cons small (.nil finish)) entries terminal)
    (roots : RootEntries (.cons small (.nil finish)) entries terminal edges)
    (phases : Phases (.cons small (.nil finish)) entries terminal edges) (label : Fin degree.value)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (requests : PointRequests (.cons small (.nil finish)))
    (traversal : PointTraversal (.cons small (.nil finish)) entries terminal edges roots phases label
      denominator apart anchor requests)
    {normalized : CoherentNamed}
    (read : normalized = CoherentNamed.div
      (CoherentNamed.ofApproximation (terminal.robustRoots.get
        (PointTraversal.finalLabel (.cons small (.nil finish)) entries terminal edges roots phases label
          denominator apart anchor requests traversal)).output.val.toApproximation) denominator apart) :
    let phase := traversal.2.1.val.1.2.2.1.val
    let sourceIndex := Fin.cast entries.1.frame_degree.symm label
    let selectedIndex := Interior.EdgeRobustEndpoints.targetIndex entries.1 terminal edges.1 phase sourceIndex
    normalized = CoherentNamed.div
      (CoherentNamed.ofApproximation (terminal.robustRoots.get selectedIndex).output.val.toApproximation)
      denominator apart := by
  let selected := traversal.2.2.2.1
  let quotient (index : Fin degree.value) :=
    CoherentNamed.div (CoherentNamed.ofApproximation (terminal.robustRoots.get index).output.val.toApproximation)
      denominator apart
  have readAtLabel : normalized = quotient selected.val := read
  exact readAtLabel.trans (congrArg quotient selected.property)

/-- Compare the retained robust point of the last move with its selected original root. -/
public def PointTraversal.compareFinalProductSingle
    {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} {source finish : UnitVertex}
    (small : UnitMoveSmall source.unit finish.unit degree degreeTwo) :
    PointTraversal.FinalProductQuery (.cons small (.nil finish)) := by
  intro entries terminal edges roots phases label denominator apart anchor requests traversal _ normalized reference
  exact PointTraversal.compareSingleMovePhase small entries terminal edges roots phases label
    denominator apart anchor requests traversal.2.1.val traversal.2.2.1
    ⟨normalized.val, PointTraversal.finalQuotientAtSingle small entries terminal edges roots phases label
      denominator apart anchor requests traversal normalized.property⟩ reference

end Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain.EdgeEntries
