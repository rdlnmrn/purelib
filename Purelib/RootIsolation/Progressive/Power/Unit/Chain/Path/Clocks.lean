module

public import Purelib.RootIsolation.Progressive.Power.Unit.Chain.Path.Endpoints
public import Purelib.Riemann.RootContinuation.PowerSubdivision.Endpoints

/-!
# Paid clocks on the retained head of a unit chain

The head endpoint packet supplies its original bridge and both supplied
endpoint vertices are exact reads from the retained chain word.
-/

namespace Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain

open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)

/-- A vertex is the exact target index of the retained chain's first edge. -/
@[expose] public def HeadTarget {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} :
    {start finish : UnitVertex} → UnitChain degree degreeTwo start finish → UnitVertex → Prop
  | _, _, .nil _, _ => False
  | _, _, .cons (middle := middle) _ _, vertex => vertex = middle

/-- The original suffix source word is the actual original word tail. -/
public theorem sourceSuffix_vertices {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} :
    ∀ {start finish : UnitVertex} (chain : UnitChain degree degreeTwo start finish)
      (position : Fin chain.sourceVertices.length),
      (chain.sourceSuffix position).sourceVertices = chain.sourceVertices.drop position.val
  | _, _, .nil _, position => Fin.elim0 position
  | _, _, .cons _ _, ⟨0, _⟩ => rfl
  | _, _, .cons _ remaining, ⟨position + 1, bound⟩ =>
      sourceSuffix_vertices remaining ⟨position, Nat.lt_of_succ_lt_succ bound⟩

end Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain

namespace Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain.EdgeEntries

open Purelib
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)
open Purelib.Riemann.RootContinuation.CoherentRoot.Chamber.Power
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

/-- The actual paid clock packet on a supplied saved head move and its exact bridge. -/
@[expose] public def MoveClocksHead {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} :
    {start finish : UnitVertex} → (chain : UnitChain degree degreeTwo start finish) →
      (entries : SourcePreparations chain) → (terminal : UnitVertex.Prepared finish degree degreeTwo) →
      (edges : EdgeEntries chain entries terminal) → (roots : RootEntries chain entries terminal edges) →
      (phases : Phases chain entries terminal edges) → (positive : 0 < chain.sourceVertices.length) →
      (label : Fin degree.value) → (moveLeft moveRight : Nat) →
      MoveEndpointsHead chain entries terminal edges roots phases positive label moveLeft moveRight →
      (denominator : CoherentNamed) → Named.Apart denominator.name → CoherentNamed →
      Rational → Nat → Type _
  | _, _, .nil _, _, _, _, _, _, positive, _, _, _, _, _, _, _, _, _ => (Nat.not_lt_zero _ positive).elim
  | _, _, .cons _ remaining, entries, terminal, edges, roots, _, _, label, moveLeft, moveRight, move,
      denominator, apart, anchor, requested, initial =>
    let last := startPreparation remaining entries.2 terminal
    Interior.EdgeMoveClocks entries.1 last edges.1 roots.1 label moveLeft moveRight move.2.2.2.val
      denominator apart anchor requested initial

/-- Complete callable signature for clocks on an original saved head. -/
@[expose] public def PrepareMoveClocksHead : Type _ :=
  ∀ {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} {start finish : UnitVertex}
    (chain : UnitChain degree degreeTwo start finish) (positive : 0 < chain.sourceVertices.length)
    (sourceValue : UnitVertex) (_sourceSame : sourceValue = start)
    (targetValue : UnitVertex) (_targetSame : chain.HeadTarget targetValue)
    (entries : SourcePreparations chain) (terminal : UnitVertex.Prepared finish degree degreeTwo)
    (edges : EdgeEntries chain entries terminal) (roots : RootEntries chain entries terminal edges)
    (phases : Phases chain entries terminal edges) (label : Fin degree.value)
    (moveLeft moveRight : Nat)
    (move : MoveEndpointsHead chain entries terminal edges roots phases positive label moveLeft moveRight)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (requested : Rational), 0 < requested → ∀ initial : Nat,
      MoveClocksHead chain entries terminal edges roots phases positive label moveLeft moveRight move
        denominator apart anchor requested initial

/-- Prepare the existing paid clock operation on the exact supplied head packet.

Source and target vertex values are supplied and proved equal to the head's
indices. The retained edge packet, its original bridge, denominator and
anchor are passed unchanged; no endpoint preparation is repeated.
-/
public def prepareMoveClocksHead : PrepareMoveClocksHead := by
  intro degree degreeTwo start finish chain positive sourceValue sourceSame targetValue targetSame
    entries terminal edges roots phases label moveLeft moveRight move denominator apart anchor requested
    requestedPositive initial
  cases chain with
  | nil vertex => exact (Nat.not_lt_zero _ positive).elim
  | cons small remaining =>
      let target := startPreparation remaining entries.2 terminal
      exact Interior.prepareEdgeMoveClocks sourceValue sourceSame targetValue targetSame
        entries.1 target edges.1 roots.1 label moveLeft moveRight move.2.2.2.val
        denominator apart anchor requested requestedPositive initial

/-- The original source and target vertices of one nonempty retained chain head. -/
@[expose] public def HeadVertices {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {start finish : UnitVertex} (chain : UnitChain degree degreeTwo start finish) :=
  {value : UnitVertex // value = start} × {target : UnitVertex // chain.HeadTarget target}

/-- Read head vertices from the supplied original source word and original finish.

The first source and any next source are read from the supplied word. For
its final edge the target is the supplied original finish. The whole word
identity supplies the exact vertex indices, including stationary edges.
-/
public def headVerticesFromWord {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {start finish : UnitVertex} (chain : UnitChain degree degreeTwo start finish)
    (positive : 0 < chain.sourceVertices.length)
    (word : {value : List UnitVertex // value = chain.sourceVertices})
    (finishValue : {value : UnitVertex // value = finish}) : HeadVertices chain := by
  have firstBound : 0 < word.val.length := by
    rewrite [word.property]
    exact positive
  let sourceValue := word.val.get ⟨0, firstBound⟩
  have sourceRead : sourceValue = start := by
    rcases word with ⟨values, same⟩
    cases same
    exact UnitChain.sourceVertices_first chain positive
  cases chain with
  | nil vertex => exact (Nat.not_lt_zero _ positive).elim
  | @cons _ middle endVertex small remaining =>
      cases remaining with
      | nil vertex => exact ⟨⟨sourceValue, sourceRead⟩, ⟨finishValue.val, finishValue.property⟩⟩
      | cons next rest =>
        have secondBound : 1 < word.val.length := by
          rewrite [word.property]
          exact Nat.succ_lt_succ (Nat.zero_lt_succ _)
        let target := word.val.get ⟨1, secondBound⟩
        have targetRead : target = middle := by
          rcases word with ⟨values, same⟩
          cases same
          rfl
        exact ⟨⟨sourceValue, sourceRead⟩, ⟨target, targetRead⟩⟩

end Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain.EdgeEntries
