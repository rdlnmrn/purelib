module

public import Purelib.RootIsolation.Progressive.Power.Traversal.Step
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

/-- The retained phase points and payments with their optional first product.

Each cons retains its actual move, clocks, point paths, phase continuations,
selected target label and recursively retained tail. The first product is
identified with that same retained move point, and an empty chain has none.
-/
@[expose] def PointTraversalPayload {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} :
    {start finish : UnitVertex} → (chain : UnitChain degree degreeTwo start finish) →
      (entries : SourcePreparations chain) → (terminal : UnitVertex.Prepared finish degree degreeTwo) →
      (edges : EdgeEntries chain entries terminal) → (roots : RootEntries chain entries terminal edges) →
      (phases : Phases chain entries terminal edges) → (label : Fin degree.value) →
      (denominator : CoherentNamed) → (apart : Named.Apart denominator.name) → (anchor : CoherentNamed) →
      (requests : PointRequests chain) → Option CoherentNamed → Type 1
  | _, _, .nil _, _, _, _, _, _, _, _, _, _, _, first => {_witness : PUnit.{2} // first = none}
  | _, finish, .cons (source := source) (middle := middle) small remaining, entries, terminal, edges, roots, phases,
      label, denominator, apart, anchor, requests, first =>
    PointTraversalStep small remaining entries terminal edges roots phases label denominator apart anchor requests
      (fun selected tailFirst => @PointTraversalPayload degree degreeTwo middle finish remaining entries.2 terminal
        edges.2 roots.2 phases.2 selected denominator apart anchor requests.2 tailFirst) first

/-- A traversal retaining its actual optional first product and complete phase payload. -/
@[expose] def PointTraversal {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {start finish : UnitVertex} (chain : UnitChain degree degreeTwo start finish)
    (entries : SourcePreparations chain) (terminal : UnitVertex.Prepared finish degree degreeTwo)
    (edges : EdgeEntries chain entries terminal) (roots : RootEntries chain entries terminal edges)
    (phases : Phases chain entries terminal edges) (label : Fin degree.value)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (requests : PointRequests chain) :=
  (first : Option CoherentNamed) ×
    PointTraversalPayload chain entries terminal edges roots phases label denominator apart anchor requests first

/-- Read the terminal label reached by the actual retained point traversal.

Every recursive step uses the selected label and tail stored in the supplied
traversal. The empty chain retains its incoming label.
-/
@[expose] def PointTraversal.finalLabel {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} :
    ∀ {start finish : UnitVertex} (chain : UnitChain degree degreeTwo start finish)
      (entries : SourcePreparations chain) (terminal : UnitVertex.Prepared finish degree degreeTwo)
      (edges : EdgeEntries chain entries terminal) (roots : RootEntries chain entries terminal edges)
      (phases : Phases chain entries terminal edges) (label : Fin degree.value)
      (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
      (requests : PointRequests chain),
      PointTraversal chain entries terminal edges roots phases label denominator apart anchor requests →
        Fin degree.value
  | _, _, .nil _, _, _, _, _, _, label, _, _, _, _, _ => label
  | _, _, .cons _ remaining, entries, terminal, edges, roots, phases, _,
      denominator, apart, anchor, requests, traversal =>
      let selected := traversal.2.2.2.1
      let tail := traversal.2.2.2.2.1
      PointTraversal.finalLabel remaining entries.2 terminal edges.2 roots.2 phases.2 selected.val
        denominator apart anchor requests.2 tail

/-- The traversal's actual terminal label is the original retained path action.

The move phase's own saved producer identity relates each selected label to its
actual edge path. No extra phase-alignment certificate is required. Induction
keeps the same edge, phase and traversal tails; the empty path preserves its
original degree occurrence.
-/
theorem PointTraversal.finalLabel_eq_path {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} :
    ∀ {start finish : UnitVertex} (chain : UnitChain degree degreeTwo start finish)
      (entries : SourcePreparations chain) (terminal : UnitVertex.Prepared finish degree degreeTwo)
      (edges : EdgeEntries chain entries terminal) (roots : RootEntries chain entries terminal edges)
      (phases : Phases chain entries terminal edges)
      (label : Fin degree.value) (denominator : CoherentNamed) (apart : Named.Apart denominator.name)
      (anchor : CoherentNamed) (requests : PointRequests chain)
      (traversal : PointTraversal chain entries terminal edges roots phases label denominator apart anchor requests),
      PointTraversal.finalLabel chain entries terminal edges roots phases label denominator apart anchor requests
        traversal =
        terminal.degreeIndex ((path chain entries terminal edges).finalIndex
          (Fin.cast (startPreparation chain entries terminal).frame_degree.symm label))
  | _, _, .nil _, _, terminal, _, _, _, label, _, _, _, _, _ => by
      apply Fin.ext
      change label.val = (Fin.cast terminal.frame_degree (Fin.cast terminal.frame_degree.symm label)).val
      rewrite [Fin.val_cast, Fin.val_cast]
      rfl
  | _, _, .cons (middle := middle) small remaining, entries, terminal, edges, roots, phases,
      label, denominator, apart, anchor, requests, traversal => by
      let target := startPreparation remaining entries.2 terminal
      let sourceIndex := Fin.cast entries.1.frame_degree.symm label
      let move := traversal.2.1.val.1
      let selected := traversal.2.2.2.1
      let tail := traversal.2.2.2.2.1
      have chosen : selected.val = target.degreeIndex (edges.1.path.finalIndex sourceIndex) :=
        selected.property.trans (prepared_nextLabel_eq_head_targetIndex entries.1 target edges.1
          move.2.2.1.val move.2.2.1.property.2 label)
      have targetIndex : Fin.cast target.frame_degree.symm selected.val = edges.1.path.finalIndex sourceIndex := by
        apply Fin.ext
        have values := congrArg Fin.val chosen
        change selected.val.val = (Fin.cast target.frame_degree (edges.1.path.finalIndex sourceIndex)).val at values
        rewrite [Fin.val_cast] at values
        rewrite [Fin.val_cast]
        exact values
      have joined := edges.1.path.finalIndex_append (path remaining entries.2 terminal edges.2) sourceIndex
      have chosenAction : terminal.degreeIndex ((path remaining entries.2 terminal edges.2).finalIndex
          (Fin.cast target.frame_degree.symm selected.val)) =
          terminal.degreeIndex ((path (.cons small remaining) entries terminal edges).finalIndex sourceIndex) :=
        (congrArg (fun current => terminal.degreeIndex
          ((path remaining entries.2 terminal edges.2).finalIndex current)) targetIndex).trans
          (congrArg terminal.degreeIndex joined.symm)
      have recurse := PointTraversal.finalLabel_eq_path remaining entries.2 terminal edges.2 roots.2 phases.2
        selected.val denominator apart anchor requests.2 tail
      exact recurse.trans chosenAction


end Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain.EdgeEntries
