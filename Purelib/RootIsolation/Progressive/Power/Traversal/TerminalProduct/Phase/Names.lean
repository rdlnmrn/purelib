module

import Purelib.RootIsolation.Progressive.Power.Traversal.TerminalProduct.Phase
import Purelib.Data.List.DependentProduct
import Purelib.RootIsolation.Power.Unit.Move.Budget

public import Purelib.RootIsolation.Progressive.Power.Traversal.PhaseReadback.Names

/-!
# Moving and robust terminal products of one retained final step

-/

namespace Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain.EdgeEntries

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)
open Purelib.Riemann.RootContinuation.CoherentRoot.Chamber
open Purelib.Riemann.RootContinuation.CoherentRoot.Chamber.Power
open Purelib.RootIsolation.Progressive.Power
open Purelib.RootIsolation.Progressive.Power.Unit.Move
open Purelib.RootIsolation.Progressive.Power.Unit.Move.Path
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.RootIsolation.Power.Unit.Move.Budget (UnitMoveSmall)

/-- Compare the actual moving name using the saved robust comparison and its exact product. -/
private def compareMovingName {robust moving reference : CoherentNamed}
    (compared : (product : CoherentNamed) × Equivalence.NamedEquivalent product.name reference.name)
    (retained : compared.1 = robust) (stationary : Equivalence.NamedEquivalent robust.name moving.name) :
    Equivalence.NamedEquivalent moving.name reference.name :=
  stationary.symm.trans (compared.2.transport (congrArg CoherentNamed.name retained) rfl)

/-- Compare the actual moving terminal with the normalized reference for the same final move.

The supplied phase fields carry the original moving name through the retained
stationary endpoints. The original robust comparison reads the resulting name
in the normalized selected terminal root.
-/
public def PointTraversal.compareSingleMovingPhase
    {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} {source finish : UnitVertex}
    (small : UnitMoveSmall source.unit finish.unit degree degreeTwo)
    (entries : SourcePreparations (.cons small (.nil finish))) (terminal : UnitVertex.Prepared finish degree degreeTwo)
    (edges : EdgeEntries (.cons small (.nil finish)) entries terminal)
    (roots : RootEntries (.cons small (.nil finish)) entries terminal edges)
    (phases : Phases (.cons small (.nil finish)) entries terminal edges) (label : Fin degree.value)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (requests : PointRequests (.cons small (.nil finish)))
    (moveFields : PointMoveFields (.cons small (.nil finish)) (Nat.zero_lt_succ _) entries terminal edges
      roots phases label denominator apart anchor requests.1)
    (fields : PointTraversalPhaseFields small (.nil finish) entries terminal edges roots phases label
      denominator apart anchor requests.1 (Nat.zero_lt_succ _) moveFields)
    (normalized :
      let phase := moveFields.1.2.2.1.val
      let sourceIndex := Fin.cast entries.1.frame_degree.symm label
      let selectedIndex := Interior.EdgeRobustEndpoints.targetIndex entries.1 terminal edges.1 phase sourceIndex
      {value : CoherentNamed // value = CoherentNamed.div
        (CoherentNamed.ofApproximation (terminal.robustRoots.get selectedIndex).output.val.toApproximation)
        denominator apart})
    (reference : {value : CoherentNamed // value = CoherentNamed.mul anchor normalized.val}) :
    Equivalence.NamedEquivalent
      (PointMoveFields.terminalProduct small (.nil finish) entries terminal edges roots phases label
        denominator apart anchor requests.1 (Nat.zero_lt_succ _) moveFields).name reference.val.name :=
  compareMovingName
    (PointTraversal.compareSingleMovePhase small entries terminal edges roots phases label denominator apart anchor
      requests moveFields fields normalized reference)
    (PointTraversal.compareSingleMovePhase_product small entries terminal edges roots phases label denominator
      apart anchor requests moveFields fields normalized reference)
    (PointTraversalPhaseFields.reverseTerminalName small (.nil finish) entries terminal edges roots phases label
      denominator apart anchor requests.1 (Nat.zero_lt_succ _) moveFields fields)

end Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain.EdgeEntries
