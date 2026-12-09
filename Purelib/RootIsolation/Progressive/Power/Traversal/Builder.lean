module

public import Purelib.RootIsolation.Progressive.Power.Traversal.Payload
import Purelib.RootIsolation.Progressive.Power.Traversal.Assembly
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

/-- Pay the original crossing from any retained head phase to its actual selected tail. -/
@[expose] def PointTraversalCrossBuilder (degree : RootDegree) (degreeTwo : 2 ≤ degree.value) : Type 2 :=
  ∀ {source middle finish : UnitVertex}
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
      denominator apart anchor requests.2),
    PointCross (PointTraversalPhaseFields.terminalProduct small remaining entries terminal edges roots phases label
      denominator apart anchor requests.1 (Nat.zero_lt_succ _) moveFields phaseFields) tail.1 requests.1

/-- Prepare the ordered point traversal using the original saved chain spines.

Every head and its successor are prepared once. The same actual target word
feeds both phase continuations, and a nonempty tail supplies its own first
move point for the adjacent paid handoff.
-/
def preparePointTraversalWithCross {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    (prepareCross : PointTraversalCrossBuilder degree degreeTwo) :
    ∀ {start finish : UnitVertex} (chain : UnitChain degree degreeTwo start finish)
      (entries : SourcePreparations chain) (terminal : UnitVertex.Prepared finish degree degreeTwo)
      (edges : EdgeEntries chain entries terminal) (roots : RootEntries chain entries terminal edges)
      (phases : Phases chain entries terminal edges)
      (_aligned : Phases.FromPreparation chain entries terminal edges phases)
      (label : Fin degree.value) (denominator : CoherentNamed) (apart : Named.Apart denominator.name)
      (anchor : CoherentNamed) (requests : PointRequests chain)
      (_word : {value : List UnitVertex // value = chain.sourceVertices})
      (_finishValue : {value : UnitVertex // value = finish}),
      PointTraversal chain entries terminal edges roots phases label denominator apart anchor requests
  | _, _, .nil _, _, _, _, _, _, _, _, _, _, _, _, _, _ => ⟨none, ⟨PUnit.unit.{2}, rfl⟩⟩
  | _, _, .cons (middle := middle) small remaining, entries, terminal, edges, roots, phases, aligned,
      label, denominator, apart, anchor, requests, word, finishValue => by
    exact preparePointTraversalCons small remaining entries terminal edges roots phases aligned label
      denominator apart anchor requests word finishValue (fun selected =>
        let tailWord : {value : List UnitVertex // value = remaining.sourceVertices} :=
          ⟨word.val.tail, congrArg List.tail word.property⟩
        let tailAligned := Phases.fromPreparation_tail small remaining entries terminal edges phases aligned
        preparePointTraversalWithCross prepareCross remaining entries.2 terminal edges.2 roots.2 phases.2
          tailAligned selected denominator apart anchor requests.2 tailWord finishValue)
      (prepareCross small remaining entries terminal edges roots phases label denominator apart anchor requests)

end Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain.EdgeEntries
