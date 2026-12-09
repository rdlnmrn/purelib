module

public import Purelib.RootIsolation.Progressive.Power.Unit.Chain.Path.Points
public import Purelib.Riemann.RootContinuation.PowerSubdivision.Rebase

namespace Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain.EdgeEntries

open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)
open Purelib.RootIsolation.Power.Unit.Move.Budget (UnitMoveSmall)
open Purelib.Riemann.RootContinuation.CoherentRoot.Chamber.Power
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

/-- The same saved head's rebase path on its retained move path's exact target word. -/
@[expose] public def RebasePointPathHead {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} :
    {start finish : UnitVertex} → (chain : UnitChain degree degreeTwo start finish) →
      (entries : SourcePreparations chain) → (terminal : UnitVertex.Prepared finish degree degreeTwo) →
      (edges : EdgeEntries chain entries terminal) → (roots : RootEntries chain entries terminal edges) →
      (phases : Phases chain entries terminal edges) → (positive : 0 < chain.sourceVertices.length) →
      (label : Fin degree.value) → (moveLeft moveRight : Nat) →
      (move : MoveEndpointsHead chain entries terminal edges roots phases positive label moveLeft moveRight) →
      (rebaseLeft rebaseRight : Nat) →
      (rebase : RebaseEndpointsHead chain entries terminal edges roots phases positive label moveLeft moveRight
        move rebaseLeft rebaseRight) →
      (denominator : CoherentNamed) → (apart : Named.Apart denominator.name) → (anchor : CoherentNamed) →
      (requested : Rational) → (initial : Nat) →
      (clocks : MoveClocksHead chain entries terminal edges roots phases positive label moveLeft moveRight move
        denominator apart anchor requested initial) →
      (rootTargetStart rootSourceStart targetStart sourceStart : Nat) →
      (movePath : MovePointPathHead.{0} chain entries terminal edges roots phases positive label moveLeft moveRight move
        denominator apart anchor requested initial clocks rootTargetStart rootSourceStart targetStart sourceStart) →
      Type 1
  | _, _, .nil _, _, _, _, _, _, positive, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ =>
      (Nat.not_lt_zero _ positive).elim
  | _, _, .cons _ remaining, entries, terminal, edges, roots, _, _, label, _, _, move,
      rebaseLeft, rebaseRight, rebase, denominator, apart, anchor, requested, _, _, _, _, targetStart,
      sourceStart, movePath =>
    let target := startPreparation remaining entries.2 terminal
    let phase := move.2.2.1.val
    Interior.RebasePointPath.{0} entries.1 target edges.1 roots.1 phase
      (Fin.cast entries.1.frame_degree.symm label) rebaseLeft rebaseRight rebase.1
      denominator apart anchor requested targetStart sourceStart movePath.targets.val

/-- Complete callable type for the saved head's rebase path construction. -/
@[expose] public def PrepareRebasePointPathHead : Type 2 :=
  ∀ {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} {start finish : UnitVertex}
    (chain : UnitChain degree degreeTwo start finish) (positive : 0 < chain.sourceVertices.length)
    (entries : SourcePreparations chain) (terminal : UnitVertex.Prepared finish degree degreeTwo)
    (edges : EdgeEntries chain entries terminal) (roots : RootEntries chain entries terminal edges)
    (phases : Phases chain entries terminal edges) (label : Fin degree.value) (moveLeft moveRight : Nat)
    (move : MoveEndpointsHead chain entries terminal edges roots phases positive label moveLeft moveRight)
    (rebaseLeft rebaseRight : Nat)
    (rebase : RebaseEndpointsHead chain entries terminal edges roots phases positive label moveLeft moveRight
      move rebaseLeft rebaseRight)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (requested : Rational), 0 < requested → ∀ (initial : Nat)
    (clocks : MoveClocksHead chain entries terminal edges roots phases positive label moveLeft moveRight move
      denominator apart anchor requested initial)
    (rootTargetStart rootSourceStart targetStart sourceStart : Nat)
    (movePath : MovePointPathHead.{0} chain entries terminal edges roots phases positive label moveLeft moveRight move
      denominator apart anchor requested initial clocks rootTargetStart rootSourceStart targetStart sourceStart),
    RebasePointPathHead chain entries terminal edges roots phases positive label moveLeft moveRight move
      rebaseLeft rebaseRight rebase denominator apart anchor requested initial clocks
      rootTargetStart rootSourceStart targetStart sourceStart movePath

/-- Prepare rebase points from the original head packet and saved move target word.

The aligned phase, rebase endpoint packet, denominator and anchor are supplied
as values. The same original dyadic target word is reused from the actual
move path; all new point and neighbor-payment caches belong to this bridge.
-/
public def prepareRebasePointPathHead : PrepareRebasePointPathHead := by
  intro degree degreeTwo start finish chain positive entries terminal edges roots phases label
    moveLeft moveRight move rebaseLeft rebaseRight rebase denominator apart anchor requested requestedPositive
    initial clocks rootTargetStart rootSourceStart targetStart sourceStart movePath
  cases chain with
  | nil vertex => exact (Nat.not_lt_zero _ positive).elim
  | cons small remaining =>
      let target := startPreparation remaining entries.2 terminal
      let phase := move.2.2.1.val
      let aligned := move.2.2.1.property.2
      exact Interior.prepareRebasePointPath entries.1 target edges.1 roots.1 phase aligned
        (Fin.cast entries.1.frame_degree.symm label) rebaseLeft rebaseRight rebase.1
        denominator apart anchor requested requestedPositive targetStart sourceStart clocks.2.1.stage movePath.targets

/-- Complete callable type for preparing the rebase continuation of an actual chain head. -/
@[expose] public def PrepareRebasePointContinuationHead : Type _ :=
  ∀ {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} {source middle finish : UnitVertex}
    (small : UnitMoveSmall source.unit middle.unit degree degreeTwo)
    (remaining : UnitChain degree degreeTwo middle finish)
    (positive : 0 < (UnitChain.cons small remaining).sourceVertices.length)
    (entries : SourcePreparations (.cons small remaining))
    (terminal : UnitVertex.Prepared finish degree degreeTwo)
    (edges : EdgeEntries (.cons small remaining) entries terminal)
    (roots : RootEntries (.cons small remaining) entries terminal edges)
    (phases : Phases (.cons small remaining) entries terminal edges)
    (label : Fin degree.value) (moveLeft moveRight : Nat)
    (move : MoveEndpointsHead (.cons small remaining) entries terminal edges roots phases positive
      label moveLeft moveRight)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (requested : Rational), 0 < requested → ∀ (initial : Nat)
    (clocks : MoveClocksHead (.cons small remaining) entries terminal edges roots phases positive
      label moveLeft moveRight move denominator apart anchor requested initial)
    (rootTargetStart rootSourceStart targetStart sourceStart : Nat)
    (movePath : MovePointPathHead.{0} (.cons small remaining) entries terminal edges roots phases positive
      label moveLeft moveRight move denominator apart anchor requested initial clocks
      rootTargetStart rootSourceStart targetStart sourceStart)
    (rebaseLeft rebaseRight handoffTarget handoffSource : Nat) (tolerance : Rational)
    (positiveTolerance : 0 < tolerance),
    Interior.RebasePointContinuation entries.1 (startPreparation remaining entries.2 terminal)
      edges.1 roots.1 move.2.2.1.val label moveLeft moveRight move.2.2.2.val
      denominator apart anchor movePath.terminalPoint movePath.targets.val requested targetStart sourceStart
      rebaseLeft rebaseRight handoffTarget handoffSource tolerance positiveTolerance

/-- Prepare the rebase continuation of a supplied original chain-head move path.

The move packet, terminal point and dyadic target word are consumed from the
same retained head path. The returned continuation keeps its rebase packet,
ordered path, root relation and independently requested product payment.
-/
public def prepareRebasePointContinuationHead : PrepareRebasePointContinuationHead := by
  intro degree degreeTwo source middle finish small remaining positive entries terminal edges roots phases
    label moveLeft moveRight move denominator apart anchor requested requestedPositive initial clocks
    rootTargetStart rootSourceStart targetStart sourceStart movePath
    rebaseLeft rebaseRight handoffTarget handoffSource tolerance positiveTolerance
  let target := startPreparation remaining entries.2 terminal
  exact Interior.prepareRebasePointContinuation entries.1 target edges.1 roots.1
    move.2.2.1.val move.2.2.1.property.2 label moveLeft moveRight move.2.2.2.val
    denominator apart anchor movePath.terminalPoint requested requestedPositive targetStart sourceStart
    clocks.2.1.stage movePath.targets rebaseLeft rebaseRight handoffTarget handoffSource tolerance positiveTolerance

end Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain.EdgeEntries
