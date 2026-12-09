module

public import Purelib.RootIsolation.Progressive.Power.Traversal.Payload
public import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.RootIsolation.Power.Unit.Move.Budget

/-! # Saved move clock words at the original bounded point-traversal edges -/

namespace Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain.EdgeEntries

open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.RootIsolation.Power.Unit.Move.Budget (UnitMoveSmall)

/-- Read the target clock word of the retained move in one chain step. -/
private def PointMoveFields.targetClocks
    {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} {source middle finish : UnitVertex}
    (small : UnitMoveSmall source.unit middle.unit degree degreeTwo)
    (remaining : UnitChain degree degreeTwo middle finish)
    {entries : SourcePreparations (.cons small remaining)} {terminal : UnitVertex.Prepared finish degree degreeTwo}
    {edges : EdgeEntries (.cons small remaining) entries terminal}
    {roots : RootEntries (.cons small remaining) entries terminal edges}
    {phases : Phases (.cons small remaining) entries terminal edges} {label : Fin degree.value}
    {denominator : CoherentNamed} {apart : Named.Apart denominator.name} {anchor : CoherentNamed}
    {request : PointRequest}
    (move : PointMoveFields (.cons small remaining) (Nat.zero_lt_succ _) entries terminal edges roots phases
      label denominator apart anchor request) : List Subdivision.Endpoint :=
  move.2.2.1.val

/-- The clock lookup with the original chain as its recursion index. -/
private def PointTraversal.ClockQuery {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {start finish : UnitVertex} (chain : UnitChain degree degreeTwo start finish) : Type 2 :=
  ∀ (entries : SourcePreparations chain) (terminal : UnitVertex.Prepared finish degree degreeTwo)
    (edges : EdgeEntries chain entries terminal) (roots : RootEntries chain entries terminal edges)
    (phases : Phases chain entries terminal edges) (label : Fin degree.value)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (requests : PointRequests chain),
    PointTraversal chain entries terminal edges roots phases label denominator apart anchor requests →
      Fin chain.sourceVertices.length → List Subdivision.Endpoint

/-- Read the first move or delegate to the lookup of the actual selected tail. -/
private def PointTraversal.targetClocksCons
    {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} {source middle finish : UnitVertex}
    (small : UnitMoveSmall source.unit middle.unit degree degreeTwo)
    (remaining : UnitChain degree degreeTwo middle finish)
    (readTail : PointTraversal.ClockQuery remaining) :
    PointTraversal.ClockQuery (.cons small remaining) := by
  intro entries terminal edges roots phases label denominator apart anchor requests traversal index
  exact Fin.cases (motive := fun _ => List Subdivision.Endpoint)
    (PointMoveFields.targetClocks small remaining traversal.2.1.val)
    (fun next =>
      let selected := traversal.2.2.2.1
      let tail : PointTraversal remaining entries.2 terminal edges.2 roots.2 phases.2 selected.val
          denominator apart anchor requests.2 := traversal.2.2.2.2.1
      readTail entries.2 terminal edges.2 roots.2 phases.2 selected.val denominator apart anchor requests.2 tail next)
    index

/-- Read the retained move clocks by structural recursion on the original chain. -/
private def PointTraversal.readTargetClocks {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    : ∀ {start finish : UnitVertex} (chain : UnitChain degree degreeTwo start finish),
      PointTraversal.ClockQuery chain
  | _, _, .nil _ => fun _ _ _ _ _ _ _ _ _ _ _ index => Fin.elim0 index
  | _, _, .cons small remaining =>
    PointTraversal.targetClocksCons small remaining (fun entries terminal edges roots phases label
      denominator apart anchor requests traversal index =>
        PointTraversal.readTargetClocks remaining entries terminal edges roots phases label denominator apart
          anchor requests traversal index)

/-- Read the original target clocks of a retained move at its exact source ordinal.

Traversal follows the same selected labels and retained tails as the
point producer. The word is read from its actual move path, which also
supplies the target clocks to the rebase and robust phases.
-/
public def PointTraversal.targetClocks {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} :
    ∀ {start finish : UnitVertex} (chain : UnitChain degree degreeTwo start finish)
      (entries : SourcePreparations chain) (terminal : UnitVertex.Prepared finish degree degreeTwo)
      (edges : EdgeEntries chain entries terminal) (roots : RootEntries chain entries terminal edges)
      (phases : Phases chain entries terminal edges) (label : Fin degree.value)
      (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
      (requests : PointRequests chain),
      PointTraversal chain entries terminal edges roots phases label denominator apart anchor requests →
        Fin chain.sourceVertices.length → List Subdivision.Endpoint :=
  fun chain => PointTraversal.readTargetClocks chain

end Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain.EdgeEntries
