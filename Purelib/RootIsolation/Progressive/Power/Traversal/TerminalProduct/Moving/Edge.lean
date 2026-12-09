module

public import Purelib.RootIsolation.Progressive.Power.Traversal.Move
import Purelib.RootIsolation.Progressive.Power.Traversal.TerminalProduct.Phase.Names
import Purelib.RootIsolation.Progressive.Power.Traversal.TerminalProduct.Single
import Purelib.Data.List.DependentProduct

/-! # Reading the exact terminal product of a final moving edge -/

namespace Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain.EdgeEntries

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)
open Purelib.Geometry.Rational
open Purelib.RootIsolation.Power.Unit.Move.Budget (UnitMoveSmall)
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)

/-- Read the actual carried program at the first visit of the original reversed move. -/
@[expose] public def PointTraversal.MoveReader.reversedInitialProduct
    {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {denominator : CoherentNamed} {apart : Named.Apart denominator.name} {anchor : CoherentNamed}
    {directed : Canonical × Canonical} :
    PointTraversal.MoveReader (degreeTwo := degreeTwo) denominator apart anchor directed CoherentNamed :=
  fun _ _ _ _ _ _ _ _ _ _ _ path _ => path.terminalPoint.val.2.2.2.2.val

/-- Comparison with the original normalized terminal root at the last bounded moving occurrence. -/
@[expose] public def PointTraversal.LastMovingProductQuery
    {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {start finish : UnitVertex} (chain : UnitChain degree degreeTwo start finish) : Type 2 :=
  ∀ (entries : SourcePreparations chain) (terminal : UnitVertex.Prepared finish degree degreeTwo)
    (edges : EdgeEntries chain entries terminal) (roots : RootEntries chain entries terminal edges)
    (phases : Phases chain entries terminal edges) (label : Fin degree.value)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (requests : PointRequests chain)
    (traversal : PointTraversal chain entries terminal edges roots phases label denominator apart anchor requests),
    (ordinal : Fin (Polygon.Chain.edges start.value chain.vertices).length) →
    ordinal.val + 1 = (Polygon.Chain.edges start.value chain.vertices).length →
    (normalized : {value : CoherentNamed // value = CoherentNamed.div
      (CoherentNamed.ofApproximation (terminal.robustRoots.get
        (PointTraversal.finalLabel chain entries terminal edges roots phases label denominator apart anchor
          requests traversal)).output.val.toApproximation) denominator apart}) →
    (reference : {value : CoherentNamed // value = CoherentNamed.mul anchor normalized.val}) →
    NamedEquivalent
      (PointTraversal.readMoveAt chain entries terminal edges roots phases label denominator apart anchor
        requests traversal ordinal PointTraversal.MoveReader.reversedInitialProduct).name reference.val.name

/-- Compare the selected reverse visit when the retained chain consists of its one final move. -/
public def PointTraversal.compareLastMovingSingle
    {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} {source finish : UnitVertex}
    (small : UnitMoveSmall source.unit finish.unit degree degreeTwo) :
    PointTraversal.LastMovingProductQuery (.cons small (.nil finish)) := by
  intro entries terminal edges roots phases label denominator apart anchor requests traversal index _ normalized
    reference
  let fields := traversal.2.1.val
  let request := requests.1
  let head : Fin 1 := 0
  have atHead : index = head := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ index.isLt))
  let stored := PointMoveFields.terminalProduct small (.nil finish) entries terminal edges roots phases label
    denominator apart anchor request (Nat.zero_lt_succ _) fields
  have selectedMove :
      PointTraversal.readMoveAt (.cons small (.nil finish)) entries terminal edges roots phases label
        denominator apart anchor requests traversal index
        PointTraversal.MoveReader.reversedInitialProduct = stored := by
    rw [atHead]
    conv =>
      lhs
      unfold PointTraversal.readMoveAt
      unfold PointTraversal.readMoveCons
    erw [Fin.cases_zero]
    unfold PointTraversal.readMoveHead PointTraversal.MoveReader.reversedInitialProduct
    rfl
  let comparison := PointTraversal.compareSingleMovingPhase small entries terminal edges roots phases label
    denominator apart anchor requests fields traversal.2.2.1
    ⟨normalized.val, PointTraversal.finalQuotientAtSingle small entries terminal edges roots phases label
      denominator apart anchor requests traversal normalized.property⟩ reference
  exact comparison.transport (congrArg CoherentNamed.name selectedMove).symm rfl

end Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain.EdgeEntries
