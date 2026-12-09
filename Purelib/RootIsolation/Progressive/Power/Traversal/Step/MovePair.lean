module

public import Purelib.RootIsolation.Progressive.Power.Traversal.Step
import Purelib.Data.List.DependentProduct

/-!
# Prepend a certified move to its traversal tail

The supplied paid tail remains indexed by the original move.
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

/-- Retain the original move with the same already prepared phase and continuation. -/
def PointTraversalStep.prependMove
    {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} {source middle finish : UnitVertex}
    (small : UnitMoveSmall source.unit middle.unit degree degreeTwo)
    (remaining : UnitChain degree degreeTwo middle finish)
    (entries : SourcePreparations (.cons small remaining)) (terminal : UnitVertex.Prepared finish degree degreeTwo)
    (edges : EdgeEntries (.cons small remaining) entries terminal)
    (roots : RootEntries (.cons small remaining) entries terminal edges)
    (phases : Phases (.cons small remaining) entries terminal edges) (label : Fin degree.value)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (requests : PointRequests (.cons small remaining))
    (tailPayload : Fin degree.value → Option CoherentNamed → Type 1)
    (first : Option CoherentNamed)
    (move : PointTraversalStep.Move small remaining entries terminal edges roots phases label denominator apart anchor
      requests first)
    (tail : (paid : PointTraversalPhaseFields small remaining entries terminal edges roots phases label denominator
      apart anchor requests.1 (Nat.zero_lt_succ _) move.val) ×
      PointTraversalStep.Continuation small remaining entries terminal edges roots phases label
        denominator apart anchor requests tailPayload first move paid) :
    PointTraversalStep small remaining entries terminal edges roots phases label denominator apart anchor requests
      tailPayload first :=
  ⟨move, tail⟩

end Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain.EdgeEntries
