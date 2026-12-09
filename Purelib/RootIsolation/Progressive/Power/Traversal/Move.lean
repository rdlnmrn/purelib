module

public import Purelib.RootIsolation.Progressive.Power.Traversal.Payload
public import Purelib.Geometry.Rational.Polygon.Chain.Edges
public import Purelib.Riemann.RootContinuation.PowerTraversal
import Purelib.RootIsolation.Progressive.Power.Unit.Chain.Path.Points
public import Purelib.RootIsolation.Progressive.Power.Unit.Move.Budget
import Purelib.Data.Gaussian.Basic

/-! # The retained paid move at an original directed chain-edge occurrence -/

namespace Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain.EdgeEntries

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)
open Purelib.Geometry.Rational
open Purelib.RootIsolation.Progressive.Power.Unit.Move.Path
open Purelib.RootIsolation.Power.Unit.Move.Budget (UnitMoveSmall)
open Purelib.Riemann.RootContinuation.CoherentRoot.Chamber.Power
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

/-- Consume one original directed move and all of its saved paid point data.

The retained request supplies both stage starts and the exact tolerance.
The directed edge equality identifies the two actual unit values with the
selected edge of the same original finite chain.
-/
@[expose] public def PointTraversal.MoveReader
    {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (directed : Canonical × Canonical) (answer : Type u) : Type _ :=
  ∀ (source target : UnitVertex) (small : UnitMoveSmall source.unit target.unit degree degreeTwo)
    (sourceFrame : UnitVertex.Prepared source degree degreeTwo)
    (targetFrame : UnitVertex.Prepared target degree degreeTwo)
    (edge : Preparation.Prepared source.unit target.unit degree degreeTwo small
      sourceFrame.frame targetFrame.canonical targetFrame.frame)
    (roots : Preparation.Prepared.Roots edge targetFrame.roots)
    (label : Fin degree.value) (request : PointRequest)
    (packet : Interior.EdgeMoveEndpoints sourceFrame targetFrame edge roots label request.moveLeft request.moveRight)
    (clocks : Interior.EdgeMoveClocks sourceFrame targetFrame edge roots label request.moveLeft request.moveRight
      packet denominator apart anchor request.moveRequested request.initial)
    (_path : Interior.MovePointPath.{0} sourceFrame targetFrame edge roots label request.moveLeft request.moveRight
      packet denominator apart anchor request.moveRequested request.initial request.rootTargetStart
      request.rootSourceStart request.moveTargetStart request.moveSourceStart clocks),
    directed = (source.value, target.value) → answer

/-- The callable readback of one actual original directed move and its paid path. -/
@[expose] public def PointTraversal.MoveReadback {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {start finish : UnitVertex} (chain : UnitChain degree degreeTwo start finish) (answer : Type u) : Type _ :=
  ∀ (entries : SourcePreparations chain) (terminal : UnitVertex.Prepared finish degree degreeTwo)
    (edges : EdgeEntries chain entries terminal) (roots : RootEntries chain entries terminal edges)
    (phases : Phases chain entries terminal edges) (label : Fin degree.value)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (requests : PointRequests chain),
    PointTraversal chain entries terminal edges roots phases label denominator apart anchor requests →
      (index : Fin (Polygon.Chain.edges start.value chain.vertices).length) →
        PointTraversal.MoveReader (degreeTwo := degreeTwo) denominator apart anchor
          ((Polygon.Chain.edges start.value chain.vertices).get index) answer → answer

/-- Use the actual paid path from the selected original head. -/
@[expose] public def PointTraversal.readMoveHead
    {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} {source target finish : UnitVertex} {answer : Type u}
    (small : UnitMoveSmall source.unit target.unit degree degreeTwo)
    (remaining : UnitChain degree degreeTwo target finish)
    (entries : SourcePreparations (.cons small remaining)) (terminal : UnitVertex.Prepared finish degree degreeTwo)
    (edges : EdgeEntries (.cons small remaining) entries terminal)
    (roots : RootEntries (.cons small remaining) entries terminal edges)
    (phases : Phases (.cons small remaining) entries terminal edges) (label : Fin degree.value)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (requests : PointRequests (.cons small remaining))
    (fields : PointMoveFields (.cons small remaining) (Nat.zero_lt_succ _) entries terminal edges roots phases
      label denominator apart anchor requests.1)
    (reader : PointTraversal.MoveReader (degreeTwo := degreeTwo) denominator apart anchor
      (source.value, target.value) answer) : answer :=
  reader source target small entries.1 (startPreparation remaining entries.2 terminal) edges.1 roots.1
    label requests.1 fields.1.2.2.2.val fields.2.1 fields.2.2 rfl

/-- The bounded original edge position selects the saved head or same original tail. -/
@[expose] public def PointTraversal.readMoveCons
    {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} {source target finish : UnitVertex} {answer : Type u}
    (small : UnitMoveSmall source.unit target.unit degree degreeTwo)
    (remaining : UnitChain degree degreeTwo target finish)
    (readTail : PointTraversal.MoveReadback remaining answer) :
    PointTraversal.MoveReadback (.cons small remaining) answer := by
  intro entries terminal edges roots phases label denominator apart anchor requests traversal index
  refine Fin.cases ?_ (fun next => ?_) index
  · exact PointTraversal.readMoveHead small remaining entries terminal edges roots phases label
      denominator apart anchor requests traversal.2.1.val
  · let selected := traversal.2.2.2.1
    let tail := traversal.2.2.2.2.1
    exact readTail entries.2 terminal edges.2 roots.2 phases.2 selected.val
      denominator apart anchor requests.2 tail next

/-- Read the exact stored move at one bounded occurrence of the original directed chain.

Each structural step follows the same selected label, actual traversal tail
and original request tail. The selected head supplies its complete original
packet, clock payment and point path without another preparation.
-/
@[expose] public def PointTraversal.readMoveAt {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} {answer : Type u} :
    ∀ {start finish : UnitVertex} (chain : UnitChain degree degreeTwo start finish),
      PointTraversal.MoveReadback chain answer
  | _, _, .nil _ => fun _ _ _ _ _ _ _ _ _ _ _ index _ => Fin.elim0 index
  | _, _, .cons small remaining =>
    PointTraversal.readMoveCons small remaining
      (fun entries terminal edges roots phases label denominator apart anchor requests traversal index reader =>
        PointTraversal.readMoveAt remaining entries terminal edges roots phases label denominator apart anchor
          requests traversal index reader)

end Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain.EdgeEntries
