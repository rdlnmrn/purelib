module

public import Purelib.RootIsolation.Progressive.Power.Traversal.Cross
import Purelib.RootIsolation.Progressive.Power.Traversal.Wrap
import Purelib.RootIsolation.Progressive.Power.Traversal.Step.MovePair
import Purelib.RootIsolation.Progressive.Power.Traversal.Step.TailPair
import Purelib.RootIsolation.Progressive.Power.Traversal.Phases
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

/-- Retain the actual tail and crossing at the label selected by the head. -/
private def PointTraversalTailFields.retain {degree : RootDegree}
    (request : PointRequest) (nextLabel : Fin degree.value) (terminalProduct : CoherentNamed)
    (tailPayload : Fin degree.value → Option CoherentNamed → Type 1)
    (tail : (first : Option CoherentNamed) × tailPayload nextLabel first)
    (crossing : PointCross terminalProduct tail.1 request) :
    PointTraversalTailFields request nextLabel terminalProduct tailPayload :=
  ⟨⟨nextLabel, rfl⟩, tail, crossing⟩

/-- Prepare one retained head and pay its crossing to the actual selected tail. -/
def preparePointTraversalCons
    {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} {source middle finish : UnitVertex}
    (small : UnitMoveSmall source.unit middle.unit degree degreeTwo)
    (remaining : UnitChain degree degreeTwo middle finish)
    (entries : SourcePreparations (.cons small remaining)) (terminal : UnitVertex.Prepared finish degree degreeTwo)
    (edges : EdgeEntries (.cons small remaining) entries terminal)
    (roots : RootEntries (.cons small remaining) entries terminal edges)
    (phases : Phases (.cons small remaining) entries terminal edges)
    (aligned : Phases.FromPreparation (.cons small remaining) entries terminal edges phases)
    (label : Fin degree.value) (denominator : CoherentNamed) (apart : Named.Apart denominator.name)
    (anchor : CoherentNamed) (requests : PointRequests (.cons small remaining))
    (word : {value : List UnitVertex // value = (UnitChain.cons small remaining).sourceVertices})
    (finishValue : {value : UnitVertex // value = finish})
    (prepareTail : (next : Fin degree.value) → PointTraversal remaining entries.2 terminal edges.2 roots.2
      phases.2 next denominator apart anchor requests.2)
    (prepareCross :
      ∀ (move : PointMoveFields (.cons small remaining) (Nat.zero_lt_succ _) entries terminal edges roots phases label
          denominator apart anchor requests.1)
        (phase : PointTraversalPhaseFields small remaining entries terminal edges roots phases label denominator apart
          anchor requests.1 (Nat.zero_lt_succ _) move)
        (tail : PointTraversal remaining entries.2 terminal edges.2 roots.2 phases.2
          (PointTraversalSelectedLabel small remaining entries terminal edges roots phases label denominator apart
            anchor requests.1 (Nat.zero_lt_succ _) move) denominator apart anchor requests.2),
        PointCross (PointTraversalPhaseFields.terminalProduct small remaining entries terminal edges roots phases label
          denominator apart anchor requests.1 (Nat.zero_lt_succ _) move phase) tail.1 requests.1) :
    PointTraversal (.cons small remaining) entries terminal edges roots phases label
      denominator apart anchor requests := by
  let chain := UnitChain.cons small remaining
  let positive : 0 < chain.sourceVertices.length := Nat.zero_lt_succ _
  let request := requests.1
  let moveFields := preparePointMoveFields chain positive entries terminal edges roots phases aligned
    label denominator apart anchor request word finishValue
  let head := PointTraversalStep.retainMove small remaining entries terminal edges roots phases label
    denominator apart anchor requests moveFields
  let phaseFields := preparePointTraversalPhaseFields small remaining entries terminal edges roots phases label
    denominator apart anchor request positive head.2.val
  let nextLabel := PointTraversalSelectedLabel small remaining entries terminal edges roots phases label
    denominator apart anchor request positive head.2.val
  let tail := prepareTail nextLabel
  let crossing := prepareCross head.2.val phaseFields tail
  let terminalProduct := PointTraversalPhaseFields.terminalProduct small remaining entries terminal edges roots phases
    label denominator apart anchor request positive head.2.val phaseFields
  let tailPayload := fun selected first => PointTraversalPayload remaining entries.2 terminal edges.2 roots.2
    phases.2 selected denominator apart anchor requests.2 first
  let continuation := PointTraversalTailFields.retain request nextLabel terminalProduct tailPayload tail crossing
  let paidTail := PointTraversalStep.packTail small remaining entries terminal edges roots phases label
    denominator apart anchor requests tailPayload head.1 head.2 phaseFields continuation
  exact PointTraversal.ofPayload chain entries terminal edges roots phases label denominator apart anchor requests
    head.1 (PointTraversalStep.prependMove small remaining entries terminal edges roots phases label denominator apart
      anchor requests tailPayload head.1 head.2 paidTail)

end Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain.EdgeEntries
