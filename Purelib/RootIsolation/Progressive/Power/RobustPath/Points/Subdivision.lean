module

public import Purelib.RootIsolation.Progressive.Power.Unit.Chain.Path.Points
public import Purelib.RootIsolation.Progressive.Power.RobustPath
public import Purelib.Riemann.RootContinuation.PowerSubdivision.Robust
import Purelib.Riemann.RootContinuation.CoherentRoot.Chamber.Interior

/-! # Ordered robust points on a retained chain head -/

namespace Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain.EdgeEntries

open Purelib
open Purelib.RootIsolation.Progressive.Power
open Purelib.Riemann.RootContinuation.CoherentRoot.Chamber
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)
open Purelib.RootIsolation.Power.Unit.Move.Budget (UnitMoveSmall)
open Purelib.Riemann.RootContinuation.CoherentRoot.Chamber.Power
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

/-- The same saved head's robust path on its retained move path's exact target word. -/
@[expose] public def RobustPointPathHead {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} :
    {start finish : UnitVertex} → (chain : UnitChain degree degreeTwo start finish) →
      (entries : SourcePreparations chain) → (terminal : UnitVertex.Prepared finish degree degreeTwo) →
      (edges : EdgeEntries chain entries terminal) → (roots : RootEntries chain entries terminal edges) →
      (phases : Phases chain entries terminal edges) → (positive : 0 < chain.sourceVertices.length) →
      (label : Fin degree.value) → (moveLeft moveRight : Nat) →
      (move : MoveEndpointsHead chain entries terminal edges roots phases positive label moveLeft moveRight) →
      (rebaseLeft rebaseRight : Nat) →
      (rebase : RebaseEndpointsHead chain entries terminal edges roots phases positive label moveLeft moveRight
        move rebaseLeft rebaseRight) →
      (robustLeft robustRight : Nat) →
      (robust : RobustEndpointsHead chain entries terminal edges roots phases positive label moveLeft moveRight
        move rebaseLeft rebaseRight rebase robustLeft robustRight) →
      (denominator : CoherentNamed) → (apart : Named.Apart denominator.name) → (anchor : CoherentNamed) →
      (requested : Rational) → (initial : Nat) →
      (clocks : MoveClocksHead chain entries terminal edges roots phases positive label moveLeft moveRight move
        denominator apart anchor requested initial) →
      (rootTargetStart rootSourceStart targetStart sourceStart : Nat) →
      (movePath : MovePointPathHead.{0} chain entries terminal edges roots phases positive label moveLeft moveRight move
        denominator apart anchor requested initial clocks rootTargetStart rootSourceStart targetStart sourceStart) →
      Type 1
  | _, _, .nil _, _, _, _, _, _, positive, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ =>
      (Nat.not_lt_zero _ positive).elim
  | _, _, .cons _ remaining, entries, terminal, edges, _, _, _, label, _, _, move,
      _, _, _, robustLeft, robustRight, robust, denominator, apart, anchor, requested, _, _, _, _, targetStart,
      sourceStart, movePath =>
    let target := startPreparation remaining entries.2 terminal
    let phase := move.2.2.1.val
    Interior.RobustPointPath.{0} entries.1 target edges.1 phase
      (Fin.cast entries.1.frame_degree.symm label) robustLeft robustRight robust.1
      denominator apart anchor requested targetStart sourceStart movePath.targets.val

/-- Complete callable type for the saved head's robust path construction. -/
@[expose] public def PrepareRobustPointPathHead : Type 2 :=
  ∀ {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} {start finish : UnitVertex}
    (chain : UnitChain degree degreeTwo start finish) (positive : 0 < chain.sourceVertices.length)
    (entries : SourcePreparations chain) (terminal : UnitVertex.Prepared finish degree degreeTwo)
    (edges : EdgeEntries chain entries terminal) (roots : RootEntries chain entries terminal edges)
    (phases : Phases chain entries terminal edges) (label : Fin degree.value) (moveLeft moveRight : Nat)
    (move : MoveEndpointsHead chain entries terminal edges roots phases positive label moveLeft moveRight)
    (rebaseLeft rebaseRight : Nat)
    (rebase : RebaseEndpointsHead chain entries terminal edges roots phases positive label moveLeft moveRight
      move rebaseLeft rebaseRight)
    (robustLeft robustRight : Nat)
    (robust : RobustEndpointsHead chain entries terminal edges roots phases positive label moveLeft moveRight
      move rebaseLeft rebaseRight rebase robustLeft robustRight)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (requested : Rational), 0 < requested → ∀ (initial : Nat)
    (clocks : MoveClocksHead chain entries terminal edges roots phases positive label moveLeft moveRight move
      denominator apart anchor requested initial)
    (rootTargetStart rootSourceStart targetStart sourceStart : Nat)
    (movePath : MovePointPathHead.{0} chain entries terminal edges roots phases positive label moveLeft moveRight move
      denominator apart anchor requested initial clocks rootTargetStart rootSourceStart targetStart sourceStart),
    RobustPointPathHead chain entries terminal edges roots phases positive label moveLeft moveRight move
      rebaseLeft rebaseRight rebase robustLeft robustRight robust denominator apart anchor requested initial clocks
      rootTargetStart rootSourceStart targetStart sourceStart movePath

/-- Prepare robust points from the original head packet and saved move target word.

The aligned phase, robust endpoint packet, denominator and anchor are supplied
as values. The same original dyadic target word is reused from the actual
move path; all new point and neighbor-payment caches belong to this bridge.
-/
public def prepareRobustPointPathHead : PrepareRobustPointPathHead := by
  intro degree degreeTwo start finish chain positive entries terminal edges roots phases label
    moveLeft moveRight move rebaseLeft rebaseRight rebase robustLeft robustRight robust denominator apart anchor
    requested requestedPositive
    initial clocks rootTargetStart rootSourceStart targetStart sourceStart movePath
  cases chain with
  | nil vertex => exact (Nat.not_lt_zero _ positive).elim
  | cons small remaining =>
      let target := startPreparation remaining entries.2 terminal
      let phase := move.2.2.1.val
      let aligned := move.2.2.1.property.2
      exact Interior.prepareRobustPointPath entries.1 target edges.1 phase aligned
        (Fin.cast entries.1.frame_degree.symm label) robustLeft robustRight robust.1
        denominator apart anchor requested requestedPositive targetStart sourceStart clocks.2.1.stage movePath.targets

end Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain.EdgeEntries
