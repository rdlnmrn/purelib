module

public import Purelib.RootIsolation.Progressive.Power.Traversal.PhaseReadback
import Purelib.Data.List.DependentProduct

/-!
# One step of a retained unit-chain point traversal

An actual head retains its move, rebase and robust continuation and the
paid crossing to its selected original tail.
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

/-- The retained tail at the selected label and the crossing to its first product. -/
@[expose] def PointTraversalTailFields {degree : RootDegree}
    (request : PointRequest) (nextLabel : Fin degree.value) (terminalProduct : CoherentNamed)
    (tailPayload : Fin degree.value → Option CoherentNamed → Type 1) : Type 1 :=
  (selected : {value : Fin degree.value // value = nextLabel}) ×
    (tail : (first : Option CoherentNamed) × tailPayload selected.val first) ×
      PointCross terminalProduct tail.1 request

/-- The original move fields with their retained first product. -/
@[expose] def PointTraversalStep.Move
    {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} {source middle finish : UnitVertex}
    (small : UnitMoveSmall source.unit middle.unit degree degreeTwo)
    (remaining : UnitChain degree degreeTwo middle finish)
    (entries : SourcePreparations (.cons small remaining)) (terminal : UnitVertex.Prepared finish degree degreeTwo)
    (edges : EdgeEntries (.cons small remaining) entries terminal)
    (roots : RootEntries (.cons small remaining) entries terminal edges)
    (phases : Phases (.cons small remaining) entries terminal edges) (label : Fin degree.value)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (requests : PointRequests (.cons small remaining))
    (first : Option CoherentNamed) : Type 1 :=
  let chain := UnitChain.cons small remaining
  let positive : 0 < chain.sourceVertices.length := Nat.zero_lt_succ _
  let r := requests.1
  {value : @PointMoveFields degree degreeTwo source finish chain positive entries terminal
      edges roots phases label denominator apart anchor r //
    first = some (MovePointPathHead.initialProduct small remaining positive entries terminal edges roots phases
      label r.moveLeft r.moveRight value.1 denominator apart anchor r.moveRequested r.initial value.2.1
      r.rootTargetStart r.rootSourceStart r.moveTargetStart r.moveSourceStart value.2.2)}

/-- Pair the actual move fields with their original first product. -/
def PointTraversalStep.retainMove
    {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} {source middle finish : UnitVertex}
    (small : UnitMoveSmall source.unit middle.unit degree degreeTwo)
    (remaining : UnitChain degree degreeTwo middle finish)
    (entries : SourcePreparations (.cons small remaining)) (terminal : UnitVertex.Prepared finish degree degreeTwo)
    (edges : EdgeEntries (.cons small remaining) entries terminal)
    (roots : RootEntries (.cons small remaining) entries terminal edges)
    (phases : Phases (.cons small remaining) entries terminal edges) (label : Fin degree.value)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (requests : PointRequests (.cons small remaining))
    (fields : PointMoveFields (.cons small remaining) (Nat.zero_lt_succ _) entries terminal edges roots phases label
      denominator apart anchor requests.1) :
    (first : Option CoherentNamed) ×
      PointTraversalStep.Move small remaining entries terminal edges roots phases label denominator apart anchor
        requests first :=
  let r := requests.1
  let product := MovePointPathHead.initialProduct small remaining (Nat.zero_lt_succ _) entries terminal edges roots
    phases label r.moveLeft r.moveRight fields.1 denominator apart anchor r.moveRequested r.initial fields.2.1
    r.rootTargetStart r.rootSourceStart r.moveTargetStart r.moveSourceStart fields.2.2
  ⟨some product, ⟨fields, rfl⟩⟩

/-- The original selected tail and paid crossing of a move and phase pair. -/
@[expose] def PointTraversalStep.Continuation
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
    (phase : PointTraversalPhaseFields small remaining entries terminal edges roots phases label denominator apart
      anchor requests.1 (Nat.zero_lt_succ _) move.val) : Type 1 :=
  PointTraversalTailFields requests.1
    (PointTraversalSelectedLabel small remaining entries terminal edges roots phases label denominator apart anchor
      requests.1 (Nat.zero_lt_succ _) move.val)
    (PointTraversalPhaseFields.terminalProduct small remaining entries terminal edges roots phases label
      denominator apart anchor requests.1 (Nat.zero_lt_succ _) move.val phase) tailPayload

/-- The three dependent fields of a step, with the original move followed by its phase and continuation. -/
@[expose] def PointTraversalStep.Fields {Move : Type 1} (Phase : Move → Type 1)
    (Continuation : (move : Move) → Phase move → Type 1) : Type 1 :=
  (move : Move) × (phase : Phase move) × Continuation move phase

/-- The move and phase fields of one step followed by their actual retained tail.

The supplied tail family is indexed by the original selected label and its
first product. The final crossing uses the robust terminal of this very step.
-/
@[expose] def PointTraversalStep
    {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} {source middle finish : UnitVertex}
    (small : UnitMoveSmall source.unit middle.unit degree degreeTwo)
    (remaining : UnitChain degree degreeTwo middle finish)
    (entries : SourcePreparations (.cons small remaining)) (terminal : UnitVertex.Prepared finish degree degreeTwo)
    (edges : EdgeEntries (.cons small remaining) entries terminal)
    (roots : RootEntries (.cons small remaining) entries terminal edges)
    (phases : Phases (.cons small remaining) entries terminal edges) (label : Fin degree.value)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (requests : PointRequests (.cons small remaining))
    (tailPayload : Fin degree.value → Option CoherentNamed → Type 1) (first : Option CoherentNamed) : Type 1 :=
  PointTraversalStep.Fields
    (fun move : PointTraversalStep.Move small remaining entries terminal edges roots phases label denominator apart
        anchor requests first =>
      PointTraversalPhaseFields small remaining entries terminal edges roots phases label denominator apart anchor
        requests.1 (Nat.zero_lt_succ _) move.val)
    (PointTraversalStep.Continuation small remaining entries terminal edges roots phases label denominator apart anchor
      requests tailPayload first)

end Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain.EdgeEntries
