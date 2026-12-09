module

public import Purelib.RootIsolation.Progressive.Power.Traversal.Cross.Phase

import Purelib.Data.List.DependentProduct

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

/-- Pay the crossing between the certified robust terminal and the actual selected tail. -/
def PointTraversalPhaseFields.payCrossing
    {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} {source middle finish : UnitVertex}
    (small : UnitMoveSmall source.unit middle.unit degree degreeTwo)
    (remaining : UnitChain degree degreeTwo middle finish)
    (entries : SourcePreparations (.cons small remaining)) (terminal : UnitVertex.Prepared finish degree degreeTwo)
    (edges : EdgeEntries (.cons small remaining) entries terminal)
    (roots : RootEntries (.cons small remaining) entries terminal edges)
    (phases : Phases (.cons small remaining) entries terminal edges) (label : Fin degree.value)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (requests : PointRequests (.cons small remaining))
    (moveFields : PointMoveFields (.cons small remaining) (Nat.zero_lt_succ _) entries terminal edges roots phases label
      denominator apart anchor requests.1)
    (phaseFields : PointTraversalPhaseFields small remaining entries terminal edges roots phases label denominator apart
      anchor requests.1 (Nat.zero_lt_succ _) moveFields)
    (tail : PointTraversal remaining entries.2 terminal edges.2 roots.2 phases.2
      (PointTraversalSelectedLabel small remaining entries terminal edges roots phases label denominator apart anchor
        requests.1 (Nat.zero_lt_succ _) moveFields)
      denominator apart anchor requests.2) :
    PointCross (PointTraversalPhaseFields.terminalProduct small remaining entries terminal edges roots phases label
      denominator apart anchor requests.1 (Nat.zero_lt_succ _) moveFields phaseFields) tail.1 requests.1 :=
  let move := moveFields.1
  let movePath := moveFields.2.2
  @PointPhaseFields.payCrossing degree degreeTwo source middle finish small remaining entries.2 terminal
    edges.2 roots.2 phases.2 requests.1 entries.1 edges.1 roots.1 move.2.2.1.val label move.2.2.2.val
    denominator apart anchor movePath.terminalPoint movePath.targets.val phaseFields requests.2 tail

end Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain.EdgeEntries
