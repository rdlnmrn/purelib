module

public import Purelib.RootIsolation.Progressive.Power.Traversal.Move
public import Purelib.RootIsolation.Progressive.Power.Traversal.SourceProducts
public import Purelib.RootIsolation.Progressive.Power.LiftEdges
public import Purelib.Riemann.RootContinuation.PowerTraversal.Readback.Endpoints.Product
import Purelib.RootIsolation.Progressive.Power.Unit.Chain.Path.Points

/-! # The original paid move and the corresponding carried initial product -/

namespace Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain.EdgeEntries

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Approximation.Gaussian.Provenance.Power (PowerIdentity)
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)
open Purelib.Geometry.Rational
open Purelib.RootIsolation.Progressive.Power.Unit.Move.Path
open Purelib.RootIsolation.Power.Unit.Move.Budget (UnitMoveSmall)
open Purelib.Riemann.RootContinuation.CoherentRoot.Chamber.Power
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

/-- Read the actual carried program at the last visit of the original reversed move. -/
@[expose] public def PointTraversal.MoveReader.reversedTerminalProduct
    {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {denominator : CoherentNamed} {apart : Named.Apart denominator.name} {anchor : CoherentNamed}
    {directed : Canonical × Canonical} :
    PointTraversal.MoveReader (degreeTwo := degreeTwo) denominator apart anchor directed CoherentNamed :=
  fun _ _ _ _ _ _ _ _ request _ _ path _ =>
    let word := path.clockWord (rootTargetStart := request.rootTargetStart)
      (rootSourceStart := request.rootSourceStart)
    (path.pointAt (rootTargetStart := request.rootTargetStart) (rootSourceStart := request.rootSourceStart)
      word.last.rev).2.2.2.2.val

/-- The move reader and the initial-product reader use the same selected original source name. -/
@[expose] public def PointTraversal.MoveInitialProductAgreement
    {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {start finish : UnitVertex} (chain : UnitChain degree degreeTwo start finish) : Prop :=
  ∀ (entries : SourcePreparations chain) (terminal : UnitVertex.Prepared finish degree degreeTwo)
    (edges : EdgeEntries chain entries terminal) (roots : RootEntries chain entries terminal edges)
    (phases : Phases chain entries terminal edges) (label : Fin degree.value)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (requests : PointRequests chain)
    (traversal : PointTraversal chain entries terminal edges roots phases label denominator apart anchor requests)
    (ordinal : Fin (Polygon.Chain.edges start.value chain.vertices).length)
    (anchorValue : Canonical) (denominatorUnit : PowerIdentity denominator degree.value 1)
    (anchorEquation : PowerIdentity anchor degree.value anchorValue),
    PointTraversal.readMoveAt chain entries terminal edges roots phases label denominator apart anchor requests
        traversal ordinal PointTraversal.MoveReader.reversedTerminalProduct =
      (PointTraversal.initialProductAt chain entries terminal edges roots phases label denominator apart anchor requests
        traversal (Fin.cast chain.originalParameterEdges_length ordinal) anchorValue denominatorUnit anchorEquation).1

/-- A cons keeps the original selected head and uses the same selected tail in both readers. -/
private theorem PointTraversal.moveInitialProductAgreement_cons
    {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} {start target finish : UnitVertex}
    (small : UnitMoveSmall start.unit target.unit degree degreeTwo)
    (remaining : UnitChain degree degreeTwo target finish)
    (tailAgreement : PointTraversal.MoveInitialProductAgreement remaining) :
    PointTraversal.MoveInitialProductAgreement (.cons small remaining) := by
  intro entries terminal edges roots phases label denominator apart anchor requests traversal ordinal
    anchorValue denominatorUnit anchorEquation
  refine Fin.cases ?_ (fun next => ?_) ordinal
  · let fields := traversal.2.1.val
    let request := requests.1
    let head : Fin ((Polygon.Chain.edges target.value remaining.vertices).length + 1) := 0
    let headSource : Fin (UnitChain.cons small remaining).sourceVertices.length :=
      Fin.cast (UnitChain.cons small remaining).originalParameterEdges_length head
    let headMove := PointTraversal.MoveReader.reversedTerminalProduct (degreeTwo := degreeTwo)
      (directed := (start.value, target.value)) start target small entries.1
      (startPreparation remaining entries.2 terminal) edges.1 roots.1 label request fields.1.2.2.2.val
      fields.2.1 fields.2.2 rfl
    have selectedMove :
        PointTraversal.readMoveAt (.cons small remaining) entries terminal edges roots phases label
          denominator apart anchor requests traversal head
          PointTraversal.MoveReader.reversedTerminalProduct = headMove := by
      conv =>
        lhs
        unfold PointTraversal.readMoveAt
        unfold PointTraversal.readMoveCons
      erw [Fin.cases_zero]
      unfold PointTraversal.readMoveHead
      rfl
    have selectedProduct :
        (PointTraversal.initialProductAt (.cons small remaining) entries terminal edges roots phases label
          denominator apart anchor requests traversal headSource anchorValue denominatorUnit anchorEquation).1 =
        (MovePointPathHead.initialValues (.cons small remaining) (Nat.zero_lt_succ _) entries terminal
          edges roots phases label request.moveLeft request.moveRight fields.1 denominator apart anchor
          request.moveRequested request.initial fields.2.1 request.rootTargetStart request.rootSourceStart
          request.moveTargetStart request.moveSourceStart fields.2.2).2.2.val :=
      PointTraversal.initialProductAt_cons_zero small remaining entries terminal edges roots phases label
        denominator apart anchor requests traversal headSource rfl anchorValue denominatorUnit anchorEquation
    have initial := MovePointPathHead.initialValues_product_cons small remaining (Nat.zero_lt_succ _)
      entries terminal edges roots phases label request.moveLeft request.moveRight fields.1 denominator apart anchor
      request.moveRequested request.initial fields.2.1 request.rootTargetStart request.rootSourceStart
      request.moveTargetStart request.moveSourceStart fields.2.2
    change _ = fields.2.2.initialPoint.val.2.2.2.2.val at initial
    have reverseRead : headMove = fields.2.2.initialPoint.val.2.2.2.2.val :=
      fields.2.2.reversedPointAt_last_product (rootTargetStart := request.rootTargetStart)
        (rootSourceStart := request.rootSourceStart)
    exact Eq.trans selectedMove (Eq.trans reverseRead (Eq.trans initial.symm selectedProduct.symm))
  · let selected := traversal.2.2.2.1
    let tail := traversal.2.2.2.2.1
    let tailSource := Fin.cast remaining.originalParameterEdges_length next
    let headSource := Fin.cast (UnitChain.cons small remaining).originalParameterEdges_length next.succ
    have selectedMove :
        PointTraversal.readMoveAt (.cons small remaining) entries terminal edges roots phases label
          denominator apart anchor requests traversal next.succ
          PointTraversal.MoveReader.reversedTerminalProduct =
        PointTraversal.readMoveAt remaining entries.2 terminal edges.2 roots.2 phases.2 selected.val
          denominator apart anchor requests.2 tail next
          PointTraversal.MoveReader.reversedTerminalProduct := by
      conv =>
        lhs
        unfold PointTraversal.readMoveAt
        unfold PointTraversal.readMoveCons
      erw [Fin.cases_succ]
      rfl
    have selectedProduct :
        (PointTraversal.initialProductAt (.cons small remaining) entries terminal edges roots phases label
          denominator apart anchor requests traversal headSource anchorValue denominatorUnit anchorEquation).1 =
        (PointTraversal.initialProductAt remaining entries.2 terminal edges.2 roots.2 phases.2 selected.val
          denominator apart anchor requests.2 tail tailSource anchorValue denominatorUnit anchorEquation).1 :=
      PointTraversal.initialProductAt_cons_succ small remaining entries terminal edges roots phases label
        denominator apart anchor requests traversal tailSource headSource rfl anchorValue denominatorUnit
        anchorEquation
    exact selectedMove.trans ((tailAgreement entries.2 terminal edges.2 roots.2 phases.2 selected.val
      denominator apart anchor requests.2 tail next anchorValue denominatorUnit anchorEquation).trans
        selectedProduct.symm)

/-- The original reversed move ends in the very product returned by the selected source reader.

The original directed-edge ordinal and source-vertex ordinal have the
same finite value. Recursion follows the supplied retained traversal
and does not make either endpoint program again.
-/
public theorem PointTraversal.moveInitialProductAgreement
    {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} :
    ∀ {start finish : UnitVertex} (chain : UnitChain degree degreeTwo start finish),
      PointTraversal.MoveInitialProductAgreement chain
  | _, _, .nil _ => fun _ _ _ _ _ _ _ _ _ _ _ ordinal _ _ _ => Fin.elim0 ordinal
  | _, _, .cons small remaining =>
    PointTraversal.moveInitialProductAgreement_cons small remaining
      (PointTraversal.moveInitialProductAgreement remaining)

end Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain.EdgeEntries
