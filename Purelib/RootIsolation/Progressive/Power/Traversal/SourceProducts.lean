module

public import Purelib.RootIsolation.Progressive.Power.Traversal.Payload
public import Purelib.Approximation.Gaussian.Provenance.Power
import Purelib.RootIsolation.Progressive.Power.Unit.Chain.Path.Points
import Purelib.Riemann.RootContinuation.CoherentRoot.Polynomial
import Purelib.Approximation.Gaussian.Name.Coherent.Division.Power

/-! # Original source products of retained point traversals -/

namespace Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain.EdgeEntries

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Provenance.Power (PowerIdentity)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)
open Purelib.RootIsolation.Power.Unit.Move.Budget (UnitMoveSmall)

/-- The retained initial anchored product at an original source ordinal, with its exact power equation. -/
private def PointTraversal.InitialProductQuery {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {start finish : UnitVertex} (chain : UnitChain degree degreeTwo start finish) : Type 2 :=
  ∀ (entries : SourcePreparations chain) (terminal : UnitVertex.Prepared finish degree degreeTwo)
    (edges : EdgeEntries chain entries terminal) (roots : RootEntries chain entries terminal edges)
    (phases : Phases chain entries terminal edges) (label : Fin degree.value)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (requests : PointRequests chain),
    PointTraversal chain entries terminal edges roots phases label denominator apart anchor requests →
      (ordinal : Fin chain.sourceVertices.length) → (anchorValue : Canonical) →
      PowerIdentity denominator degree.value 1 → PowerIdentity anchor degree.value anchorValue →
      (product : CoherentNamed) ×
        PowerIdentity product degree.value (anchorValue * (chain.sourceVertices.get ordinal).value)

/-- The head uses the stored point's original root, quotient and product.

The selected robust source root supplies the actual source equation.
The saved initial-point root is compared to that source root using the
same head packet before the original denominator and anchor are applied.
-/
private def PointTraversal.initialProductHead
    {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} {start middle finish : UnitVertex}
    (small : UnitMoveSmall start.unit middle.unit degree degreeTwo)
    (remaining : UnitChain degree degreeTwo middle finish)
    (entries : SourcePreparations (.cons small remaining)) (terminal : UnitVertex.Prepared finish degree degreeTwo)
    (edges : EdgeEntries (.cons small remaining) entries terminal)
    (roots : RootEntries (.cons small remaining) entries terminal edges)
    (phases : Phases (.cons small remaining) entries terminal edges)
    (label : Fin degree.value) (denominator : CoherentNamed) (apart : Named.Apart denominator.name)
    (anchor : CoherentNamed) (requests : PointRequests (.cons small remaining))
    (fields : PointMoveFields (.cons small remaining) (Nat.zero_lt_succ _) entries terminal edges roots phases
      label denominator apart anchor requests.1)
    (anchorValue : Canonical) (denominatorUnit : PowerIdentity denominator degree.value 1)
    (anchorEquation : PowerIdentity anchor degree.value anchorValue) :
    (product : CoherentNamed) × PowerIdentity product degree.value (anchorValue * start.value) := by
  let request := requests.1
  let move := fields.1
  let retained := MovePointPathHead.initialValues (.cons small remaining) (Nat.zero_lt_succ _) entries terminal
    edges roots phases label request.moveLeft request.moveRight move denominator apart anchor request.moveRequested
    request.initial fields.2.1 request.rootTargetStart request.rootSourceStart request.moveTargetStart
    request.moveSourceStart fields.2.2
  let root := (entries.1.robustRoots.get label)
  let original := CoherentNamed.ofApproximation root.output.val.toApproximation
  have originalEquation : PowerIdentity original degree.value start.value :=
    PowerIdentity.transport root.program.power_identity
      (root.program.geometric_agreesWith root.output.val (fun stage =>
        congrArg (fun value : Geometric.GeometricApproximation => value.sample stage) root.output.property)).symm
  have comparison : Equivalence.NamedEquivalent retained.1.val.name original.name :=
    move.2.1.transport retained.1.property.symm rfl
  have rootEquation := PowerIdentity.transport originalEquation comparison
  have normalizedEquation : PowerIdentity retained.2.1.val degree.value start.value :=
    (CoherentNamed.divPower.power_by_unit retained.1.val denominator apart retained.2.1
      degree.value denominatorUnit).trans rootEquation
  exact ⟨retained.2.2.val, PowerIdentity.mul_of_value retained.2.2 anchorEquation normalizedEquation⟩

/-- Interpret the actual head or the selected original tail at the same source ordinal. -/
private def PointTraversal.initialProductCons
    {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} {start middle finish : UnitVertex}
    (small : UnitMoveSmall start.unit middle.unit degree degreeTwo)
    (remaining : UnitChain degree degreeTwo middle finish)
    (readTail : PointTraversal.InitialProductQuery remaining) :
    PointTraversal.InitialProductQuery (.cons small remaining) := by
  intro entries terminal edges roots phases label denominator apart anchor requests traversal ordinal
    anchorValue denominatorUnit anchorEquation
  refine Fin.cases ?_ (fun next => ?_) ordinal
  · exact PointTraversal.initialProductHead small remaining entries terminal edges roots phases label
      denominator apart anchor requests traversal.2.1.val anchorValue denominatorUnit anchorEquation
  · let selected := traversal.2.2.2.1
    let tail : PointTraversal remaining entries.2 terminal edges.2 roots.2 phases.2 selected.val
        denominator apart anchor requests.2 := traversal.2.2.2.2.1
    exact readTail entries.2 terminal edges.2 roots.2 phases.2 selected.val denominator apart anchor requests.2
      tail next anchorValue denominatorUnit anchorEquation

/-- Follow the same original spine and selected labels as the retained point traversal. -/
private def PointTraversal.readInitialProduct {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} :
    ∀ {start finish : UnitVertex} (chain : UnitChain degree degreeTwo start finish),
      PointTraversal.InitialProductQuery chain
  | _, _, .nil _ => fun _ _ _ _ _ _ _ _ _ _ _ ordinal => Fin.elim0 ordinal
  | _, _, .cons small remaining =>
    PointTraversal.initialProductCons small remaining (fun entries terminal edges roots phases label denominator
      apart anchor requests traversal ordinal anchorValue denominatorUnit anchorEquation =>
        PointTraversal.readInitialProduct remaining entries terminal edges roots phases label denominator apart
          anchor requests traversal ordinal anchorValue denominatorUnit anchorEquation)

/-- Read the actual stored initial product of an original bounded source occurrence.

The normalized product keeps the traversal's own denominator and anchor.
Its equation uses the original source unit vertex selected by that same
ordinal and the exact coefficient of the supplied anchor equation.
-/
public def PointTraversal.initialProductAt {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} :
    ∀ {start finish : UnitVertex} (chain : UnitChain degree degreeTwo start finish)
      (entries : SourcePreparations chain) (terminal : UnitVertex.Prepared finish degree degreeTwo)
      (edges : EdgeEntries chain entries terminal) (roots : RootEntries chain entries terminal edges)
      (phases : Phases chain entries terminal edges) (label : Fin degree.value)
      (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
      (requests : PointRequests chain),
      PointTraversal chain entries terminal edges roots phases label denominator apart anchor requests →
        (ordinal : Fin chain.sourceVertices.length) → (anchorValue : Canonical) →
        PowerIdentity denominator degree.value 1 → PowerIdentity anchor degree.value anchorValue →
        (product : CoherentNamed) ×
          PowerIdentity product degree.value (anchorValue * (chain.sourceVertices.get ordinal).value) :=
  fun chain => PointTraversal.readInitialProduct chain

/-- At the head ordinal of a `cons` chain, `initialProductAt` returns the retained head initial product. -/
public theorem PointTraversal.initialProductAt_cons_zero
    {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} {start middle finish : UnitVertex}
    (small : UnitMoveSmall start.unit middle.unit degree degreeTwo)
    (remaining : UnitChain degree degreeTwo middle finish)
    (entries : SourcePreparations (.cons small remaining)) (terminal : UnitVertex.Prepared finish degree degreeTwo)
    (edges : EdgeEntries (.cons small remaining) entries terminal)
    (roots : RootEntries (.cons small remaining) entries terminal edges)
    (phases : Phases (.cons small remaining) entries terminal edges)
    (label : Fin degree.value) (denominator : CoherentNamed) (apart : Named.Apart denominator.name)
    (anchor : CoherentNamed) (requests : PointRequests (.cons small remaining))
    (traversal : PointTraversal (.cons small remaining) entries terminal edges roots phases label
      denominator apart anchor requests)
    (ordinal : Fin (UnitChain.cons small remaining).sourceVertices.length)
    (hZero : ordinal.val = 0)
    (anchorValue : Canonical) (denominatorUnit : PowerIdentity denominator degree.value 1)
    (anchorEquation : PowerIdentity anchor degree.value anchorValue) :
    let fields := traversal.2.1.val
    let request := requests.1
    (PointTraversal.initialProductAt (.cons small remaining) entries terminal edges roots phases label
      denominator apart anchor requests traversal ordinal anchorValue denominatorUnit anchorEquation).1 =
    (MovePointPathHead.initialValues (.cons small remaining) (Nat.zero_lt_succ _) entries terminal
      edges roots phases label request.moveLeft request.moveRight fields.1 denominator apart anchor
      request.moveRequested request.initial fields.2.1 request.rootTargetStart request.rootSourceStart
      request.moveTargetStart request.moveSourceStart fields.2.2).2.2.val := by
  have index : ordinal = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hZero
  rw [index]
  rfl

/-- At a successor ordinal of a `cons` chain, `initialProductAt` follows the retained traversal tail. -/
public theorem PointTraversal.initialProductAt_cons_succ
    {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} {start middle finish : UnitVertex}
    (small : UnitMoveSmall start.unit middle.unit degree degreeTwo)
    (remaining : UnitChain degree degreeTwo middle finish)
    (entries : SourcePreparations (.cons small remaining)) (terminal : UnitVertex.Prepared finish degree degreeTwo)
    (edges : EdgeEntries (.cons small remaining) entries terminal)
    (roots : RootEntries (.cons small remaining) entries terminal edges)
    (phases : Phases (.cons small remaining) entries terminal edges)
    (label : Fin degree.value) (denominator : CoherentNamed) (apart : Named.Apart denominator.name)
    (anchor : CoherentNamed) (requests : PointRequests (.cons small remaining))
    (traversal : PointTraversal (.cons small remaining) entries terminal edges roots phases label
      denominator apart anchor requests)
    (tailOrdinal : Fin remaining.sourceVertices.length)
    (ordinal : Fin (UnitChain.cons small remaining).sourceVertices.length)
    (hSucc : ordinal.val = tailOrdinal.val + 1)
    (anchorValue : Canonical) (denominatorUnit : PowerIdentity denominator degree.value 1)
    (anchorEquation : PowerIdentity anchor degree.value anchorValue) :
    let selected := traversal.2.2.2.1
    let tail := traversal.2.2.2.2.1
    (PointTraversal.initialProductAt (.cons small remaining) entries terminal edges roots phases label
      denominator apart anchor requests traversal ordinal anchorValue denominatorUnit anchorEquation).1 =
    (PointTraversal.initialProductAt remaining entries.2 terminal edges.2 roots.2 phases.2 selected.val
      denominator apart anchor requests.2 tail tailOrdinal anchorValue denominatorUnit anchorEquation).1 := by
  dsimp only
  conv =>
    lhs
    unfold PointTraversal.initialProductAt
    unfold PointTraversal.readInitialProduct
    unfold PointTraversal.initialProductCons
  erw [show ordinal = tailOrdinal.succ from Fin.ext hSucc, Fin.cases_succ]
  rfl

end Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain.EdgeEntries
