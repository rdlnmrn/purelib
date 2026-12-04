module

public import Purelib.Geometry.Surfaces.Atlas.Refinement.CutTree.Topology
public import Purelib.Geometry.Rational.Box.Subdivision.Turning
import Purelib.Data.List.GetD
import Purelib.Data.List.Map
import Purelib.Data.List.Membership
import Purelib.Geometry.Rational.Box.Segment
import Purelib.Integration.Partition.Interval.Chain
import Purelib.Topology.Chain.PathBoundary

/-! # Metric turns at original side vertices of a finite coordinate-cut tree -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Family.Integrates.CutTree

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.Geometry.Rational.Box.Gaussian.Corners (sideStart sideFinish sideStart_inside sideFinish_inside)
open Purelib.Geometry.Rational.Plane.Turn (Lifted)
open Purelib.Integration.Program.Gaussian.Cached.Basic (CachedProgram)
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)

open Purelib.Integration.Partition (Interval)
open Purelib.Topology.Polygon.Stokes (OrientedEdge Triangulation)

variable {source : Canonical → Rational} {box : Box} {parent : CachedProgram}

/-- The two consecutive original entries of an endpoint path share the very same endpoint. -/
private theorem adjacentJoin {Vertex Item : Type} {start finish : Item → Vertex}
    {original terminal : Vertex} {first last : Item} (earlier later : List Item)
    (path : PathEndpoints start finish (earlier ++ first :: last :: later) original terminal) :
    finish first = start last := by
  induction earlier generalizing original with
  | nil => exact path.cons_tail.cons_start
  | cons head rest checked => exact checked path.cons_tail

/-- Two adjacent successors inside one original side contribute zero new signed turn.

The two bounded leaves come from the original directed exterior word.
Its exact endpoint path identifies their joint. Both original child
velocities use the Jacobian and metric at that point, and keep the
directed side code of their common parent.
-/
public theorem exteriorLeafJoin_turn_zero (tree : CutTree source box parent) (side : Fin 4)
    (leafProper : ∀ leaf ∈ tree.exteriorLeafSlots side, (tree.leafAt leaf.1).1.Proper)
    {first last : Fin tree.leafCount × Fin 4} (earlier later : List (Fin tree.leafCount × Fin 4))
    (adjacent : tree.exteriorLeafSlots side = earlier ++ first :: last :: later)
    {map : RationalMap} (expressions : RationalMap.Expressions map)
    (admitted : let joint := sideFinish (tree.exteriorLeafPiece first).1 first.2
      expressions.Admitted ⟨joint.re, joint.im⟩)
    (metric : Point Rational → Gram Rational)
    (positive : let joint := sideFinish (tree.exteriorLeafPiece first).1 first.2
      (metric (map.eval ⟨joint.re, joint.im⟩)).Positive) :
    let firstPiece := tree.exteriorLeafPiece first
    let lastPiece := tree.exteriorLeafPiece last
    let joint := sideFinish firstPiece.1 first.2
    let differential := RationalMap.Differential.ofPoint expressions ⟨joint.re, joint.im⟩ admitted
    let u := firstPiece.1.sideVector first.2
    let v := lastPiece.1.sideVector last.2
    let before := transform differential.jacobian ⟨u.re, u.im⟩
    let after := transform differential.jacobian ⟨v.re, v.im⟩
    let form := metric (map.eval ⟨joint.re, joint.im⟩)
    joint = sideStart lastPiece.1 last.2 ∧
      ∃ incoming : before ≠ ⟨0, 0⟩, ∃ outgoing : after ≠ ⟨0, 0⟩,
        Lifted.positiveTurn positive.2 (form.direction positive before after incoming outgoing) =
          Lifted.zero positive.2 := by
  intro firstPiece lastPiece joint differential u v before after form
  have path := tree.exteriorLeafSlots_path side
  rw [adjacent] at path
  refine ⟨adjacentJoin earlier later path, ?_⟩
  have firstMember : first ∈ tree.exteriorLeafSlots side := by
    rw [adjacent]
    exact Membership.mem_append.mpr (.inr (.head _))
  have lastMember : last ∈ tree.exteriorLeafSlots side := by
    rw [adjacent]
    exact Membership.mem_append.mpr (.inr (.tail _ (.head _)))
  have firstCode := tree.exteriorLeafSlots_code side first firstMember
  have lastCode := tree.exteriorLeafSlots_code side last lastMember
  have firstVector : u = firstPiece.1.sideVector side := congrArg (firstPiece.1.sideVector) firstCode
  have lastVector : v = lastPiece.1.sideVector side := congrArg (lastPiece.1.sideVector) lastCode
  change ∃ incoming : transform differential.jacobian ⟨u.re, u.im⟩ ≠ ⟨0, 0⟩,
    ∃ outgoing : transform differential.jacobian ⟨v.re, v.im⟩ ≠ ⟨0, 0⟩,
      Lifted.positiveTurn positive.2 (form.direction positive _ _ incoming outgoing) = Lifted.zero positive.2
  rw [firstVector, lastVector]
  exact firstPiece.1.sideTurn_zero_at lastPiece.1 side (leafProper _ firstMember) (leafProper _ lastMember)
    expressions joint admitted metric positive

/-- The original directed exterior of a proper box has at least one retained occurrence. -/
private theorem exteriorLeafSlots_ne_nil (tree : CutTree source box parent) (proper : box.Proper) (side : Fin 4) :
    tree.exteriorLeafSlots side ≠ [] := by
  intro empty
  have chain := tree.exteriorLeafIntervals_chain proper side
  rw [empty] at chain
  have positive := chain.nonempty (by decide +kernel : 0 ≠ (1 : Rational))
  change 0 < 0 at positive
  nomatch positive

/-- Select the literal first occurrence of the original directed exterior side. -/
public def exteriorFirstLeaf (tree : CutTree source box parent) (proper : box.Proper) (side : Fin 4) :
    {leaf : Fin tree.leafCount × Fin 4 // leaf ∈ tree.exteriorLeafSlots side} :=
  ⟨(tree.exteriorLeafSlots side).head (tree.exteriorLeafSlots_ne_nil proper side), List.head_mem _⟩

/-- Select the literal last occurrence of the original directed exterior side. -/
public def exteriorLastLeaf (tree : CutTree source box parent) (proper : box.Proper) (side : Fin 4) :
    {leaf : Fin tree.leafCount × Fin 4 // leaf ∈ tree.exteriorLeafSlots side} :=
  ⟨(tree.exteriorLeafSlots side).getLast (tree.exteriorLeafSlots_ne_nil proper side), List.getLast_mem _⟩

/-- The first occurrence of a nonempty directed path keeps its original starting endpoint. -/
private theorem path_head_start {Vertex Item : Type} {start finish : Item → Vertex}
    {slots : List Item} {initial final : Vertex} (path : PathEndpoints start finish slots initial final)
    (nonempty : slots ≠ []) : start (slots.head nonempty) = initial := by
  cases slots with
  | nil => exact (nonempty rfl).elim
  | cons head tail => exact path.cons_start.symm

/-- The last occurrence of a nonempty directed path keeps its original terminal endpoint. -/
private theorem path_last_finish {Vertex Item : Type} {start finish : Item → Vertex}
    {slots : List Item} {initial final : Vertex} (path : PathEndpoints start finish slots initial final)
    (nonempty : slots ≠ []) : finish (slots.getLast nonempty) = final := by
  induction path with
  | nil => exact (nonempty rfl).elim
  | @cons head tail final path ih =>
    cases tail with
    | nil => exact path.nil_eq
    | cons next remaining => exact ih (fun empty => nomatch empty)

/-- The actual first terminal side starts at the original starting point of its parent side. -/
public theorem exteriorFirstLeaf_start (tree : CutTree source box parent) (proper : box.Proper) (side : Fin 4) :
    let leaf := (tree.exteriorFirstLeaf proper side).val
    sideStart (tree.exteriorLeafPiece leaf).1 leaf.2 = sideStart box side :=
  path_head_start (tree.exteriorLeafSlots_path side) (tree.exteriorLeafSlots_ne_nil proper side)

/-- The actual last terminal side finishes at the original terminal point of its parent side. -/
public theorem exteriorLastLeaf_finish (tree : CutTree source box parent) (proper : box.Proper) (side : Fin 4) :
    let leaf := (tree.exteriorLastLeaf proper side).val
    sideFinish (tree.exteriorLeafPiece leaf).1 leaf.2 = sideFinish box side :=
  path_last_finish (tree.exteriorLeafSlots_path side) (tree.exteriorLeafSlots_ne_nil proper side)

/-- The exterior leaf turn at an original corner equals the original chart turn at that corner.

The incoming leaf is the literal last occurrence of the incoming side.
The outgoing leaf is the literal first occurrence of the outgoing side.
Both are evaluated at the same original chart point with that point's
Jacobian and physical metric. The two ray codes may differ.
-/
public theorem exteriorCorner_turn (tree : CutTree source box parent) (proper : box.Proper)
    (incoming outgoing : Fin 4) (corner : sideFinish box incoming = sideStart box outgoing)
    (incomingProper : ∀ leaf ∈ tree.exteriorLeafSlots incoming, (tree.leafAt leaf.1).1.Proper)
    (outgoingProper : ∀ leaf ∈ tree.exteriorLeafSlots outgoing, (tree.leafAt leaf.1).1.Proper)
    {map : RationalMap} (expressions : RationalMap.Expressions map)
    (admitted : let joint := sideFinish box incoming; expressions.Admitted ⟨joint.re, joint.im⟩)
    (metric : Point Rational → Gram Rational)
    (positive : let joint := sideFinish box incoming; (metric (map.eval ⟨joint.re, joint.im⟩)).Positive) :
    let before := tree.exteriorLastLeaf proper incoming
    let after := tree.exteriorFirstLeaf proper outgoing
    let first := tree.exteriorLeafPiece before.val
    let last := tree.exteriorLeafPiece after.val
    let joint := sideFinish box incoming
    sideFinish first.1 first.2 = joint ∧ sideStart last.1 last.2 = joint ∧
      first.1.sideTurnAt last.1 first.2 last.2 (incomingProper _ before.property) (outgoingProper _ after.property)
          expressions joint admitted metric positive =
        box.sideTurnAt box incoming outgoing proper proper expressions joint admitted metric positive := by
  intro before after first last joint
  refine ⟨tree.exteriorLastLeaf_finish proper incoming,
    (tree.exteriorFirstLeaf_start proper outgoing).trans corner.symm, ?_⟩
  have firstCode : first.2 = incoming := tree.exteriorLeafSlots_code incoming _ before.property
  have lastCode : last.2 = outgoing := tree.exteriorLeafSlots_code outgoing _ after.property
  rw [firstCode, lastCode]
  exact box.sideTurnAt_eq first.1 last.1 incoming outgoing proper (incomingProper _ before.property)
    (outgoingProper _ after.property) expressions joint admitted metric positive

/-- Metric lift readbacks for every original corner and every inserted join of a directed exterior.

Both readbacks use one chart admitted on the original box and the one
physical metric at the corresponding image point. Corner readings retain
the literal last and first refined side pieces. Inserted joins are indexed
by consecutive occurrences of the same original side.
-/
public structure ExteriorTurns (tree : CutTree source box parent) (proper : box.Proper)
    (leafProper : ∀ slot : Fin tree.leafCount, (tree.leafAt slot).1.Proper)
    {map : RationalMap} (expressions : RationalMap.Expressions map)
    (admitted : ∀ p : Canonical, box.Contains p → expressions.Admitted ⟨p.re, p.im⟩)
    (metric : Point Rational → Gram Rational)
    (positive : ∀ p : Canonical, box.Contains p → (metric (map.eval ⟨p.re, p.im⟩)).Positive) : Prop where
  /-- Each original corner retains both endpoints and its original signed lift. -/
  corner (incoming outgoing : Fin 4) (incident : sideFinish box incoming = sideStart box outgoing) :
    let joint := sideFinish box incoming
    let inside := sideFinish_inside box incoming
    type_of% (tree.exteriorCorner_turn proper incoming outgoing incident
      (fun leaf _ => leafProper leaf.1) (fun leaf _ => leafProper leaf.1)
      expressions (admitted joint inside) metric (positive joint inside))
  /-- Each pair of adjacent pieces on an original side joins with zero signed lift. -/
  inserted (side : Fin 4) {first last : Fin tree.leafCount × Fin 4}
      (earlier later : List (Fin tree.leafCount × Fin 4))
      (adjacent : tree.exteriorLeafSlots side = earlier ++ first :: last :: later) :
    let piece := tree.exteriorLeafPiece first
    let joint := sideFinish piece.1 piece.2
    let inside := (tree.leaf_refines first.1).contains (sideFinish_inside piece.1 piece.2)
    type_of% (tree.exteriorLeafJoin_turn_zero side (fun leaf _ => leafProper leaf.1)
      earlier later adjacent expressions (admitted joint inside) metric (positive joint inside))

/-- Consecutive leaves of the actual cut tree preserve its exterior metric turns.

The original corner readbacks and the zero turns at inserted joins follow
from the exact directed exterior word. All joint admissions are restrictions
of the same original chart and physical metric.
-/
public theorem exteriorTurns (tree : CutTree source box parent) (proper : box.Proper)
    (leafProper : ∀ slot : Fin tree.leafCount, (tree.leafAt slot).1.Proper)
    {map : RationalMap} (expressions : RationalMap.Expressions map)
    (admitted : ∀ p : Canonical, box.Contains p → expressions.Admitted ⟨p.re, p.im⟩)
    (metric : Point Rational → Gram Rational)
    (positive : ∀ p : Canonical, box.Contains p → (metric (map.eval ⟨p.re, p.im⟩)).Positive) :
    tree.ExteriorTurns proper leafProper expressions admitted metric positive := by
  constructor
  · intro incoming outgoing incident
    have inside := sideFinish_inside box incoming
    exact tree.exteriorCorner_turn proper incoming outgoing incident (fun leaf _ => leafProper leaf.1)
      (fun leaf _ => leafProper leaf.1) expressions (admitted _ inside) metric (positive _ inside)
  · intro side first last earlier later adjacent
    let piece := tree.exteriorLeafPiece first
    have inside := (tree.leaf_refines first.1).contains (sideFinish_inside piece.1 piece.2)
    exact tree.exteriorLeafJoin_turn_zero side (fun leaf _ => leafProper leaf.1)
      earlier later adjacent expressions (admitted _ inside) metric (positive _ inside)

namespace FourBanks

/-- The actual side occurrence inventory has one entry per retained native clock interval. -/
private theorem side_length {vertices faces : Nat} {owner : Triangulation vertices faces}
    (banks : FourBanks box owner) (side : Fin 4) : (banks.side side).length = (banks.clock side).intervals.length :=
  (Map.length_map _ _).symm.trans ((congrArg List.length (banks.timed side)).trans (Map.length_map _ _))

/-- An actual indexed side occurrence reads the endpoints of its own original clock interval. -/
private theorem timed_at {vertices faces : Nat} {owner : Triangulation vertices faces}
    (banks : FourBanks box owner) (side : Fin 4) (index : Nat)
    (onSide : index < (banks.side side).length) (inClock : index < (banks.clock side).intervals.length) :
    let edge := (banks.side side)[index]'onSide
    let part := (banks.clock side).intervals[index]'inClock
    (banks.coordinate edge.start, banks.coordinate edge.finish) =
      (box.sidePoint side part.start, box.sidePoint side part.finish) := by
  let endpoint (edge : OrientedEdge vertices) := (banks.coordinate edge.start, banks.coordinate edge.finish)
  let clockPoint (part : Interval) := (box.sidePoint side part.start, box.sidePoint side part.finish)
  let edges := banks.side side
  let intervals := (banks.clock side).intervals
  have wordBound : index < (edges.map endpoint).length :=
    Nat.lt_of_lt_of_eq onSide (Map.length_map endpoint edges).symm
  have clockBound : index < (intervals.map clockPoint).length :=
    Nat.lt_of_lt_of_eq inClock (Map.length_map clockPoint intervals).symm
  have same := at_cast (banks.timed side) ⟨index, wordBound⟩
  exact (Map.getElem_map endpoint edges index onSide wordBound).symm.trans
    (same.symm.trans (Map.getElem_map clockPoint intervals index inClock clockBound))

/-- Consecutive actual edges of a retained geometric side join with zero signed turn.

The exact topology clock reads both endpoint pairs. Its consecutive
positive intervals give the two actual native displacements in the
original direction, including subdivisions introduced by a terminal fan.
-/
public theorem sideJoin_turn_zero {vertices faces : Nat} {owner : Triangulation vertices faces}
    (banks : FourBanks box owner) (proper : box.Proper) (side : Fin 4) (index : Nat)
    (bound : index + 1 < (banks.side side).length)
    {map : RationalMap} (expressions : RationalMap.Expressions map)
    (admitted : ∀ p : Canonical, box.Contains p → expressions.Admitted ⟨p.re, p.im⟩)
    (metric : Point Rational → Gram Rational)
    (positive : ∀ p : Canonical, box.Contains p → (metric (map.eval ⟨p.re, p.im⟩)).Positive) :
    let first := (banks.side side)[index]'(Nat.lt_trans (Nat.lt_succ_self index) bound)
    let last := (banks.side side)[index + 1]'bound
    let joint := banks.coordinate first.finish
    let u := joint - banks.coordinate first.start
    let v := banks.coordinate last.finish - banks.coordinate last.start
    joint = banks.coordinate last.start ∧ ∃ inside : box.Contains joint,
      let differential := RationalMap.Differential.ofPoint expressions ⟨joint.re, joint.im⟩ (admitted joint inside)
      let before := transform differential.jacobian ⟨u.re, u.im⟩
      let after := transform differential.jacobian ⟨v.re, v.im⟩
      let form := metric (map.eval ⟨joint.re, joint.im⟩)
      let holds := positive joint inside
      ∃ incoming : before ≠ ⟨0, 0⟩, ∃ outgoing : after ≠ ⟨0, 0⟩,
        Lifted.positiveTurn holds.2 (form.direction holds before after incoming outgoing) = Lifted.zero holds.2 := by
  intro first last joint u v
  let clock := banks.clock side
  have finalBound : index + 1 < clock.intervals.length := (banks.side_length side) ▸ bound
  have initialBound := Nat.lt_trans (Nat.lt_succ_self index) finalBound
  let left := clock.intervals[index]'initialBound
  let right := clock.intervals[index + 1]'finalBound
  have leftRead : (banks.coordinate first.start, joint) =
      (box.sidePoint side left.start, box.sidePoint side left.finish) := banks.timed_at side index _ initialBound
  have rightRead : (banks.coordinate last.start, banks.coordinate last.finish) =
      (box.sidePoint side right.start, box.sidePoint side right.finish) :=
    banks.timed_at side (index + 1) bound finalBound
  have meets : left.finish = right.start := clock.chain.adjacent index finalBound
  have leftValid := clock.valid left (List.getElem_mem initialBound)
  have rightValid := clock.valid right (List.getElem_mem finalBound)
  have jointRead : joint = box.sidePoint side left.finish := congrArg Prod.snd leftRead
  have clockStart := congrArg (box.sidePoint side) meets
  have joined := jointRead.trans (clockStart.trans (congrArg Prod.fst rightRead).symm)
  have native : box.Contains (box.sidePoint side left.finish) :=
    Box.contains_line (sideStart_inside box side) (sideFinish_inside box side)
      ⟨leftValid.1.trans leftValid.2.1.le, leftValid.2.2⟩
  have within : box.Contains joint := jointRead.symm ▸ native
  have rightWidth : left.finish < right.finish := meets.symm ▸ rightValid.2.1
  refine ⟨joined, within, ?_⟩
  exact box.sideClock_turn_zero_at proper side leftValid.2.1 rightWidth
    (congrArg₂ (· - ·) jointRead (congrArg Prod.fst leftRead))
    (congrArg₂ (· - ·) (congrArg Prod.snd rightRead) ((congrArg Prod.fst rightRead).trans clockStart.symm))
    expressions (admitted joint within) metric (positive joint within)

end FourBanks

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Family.Integrates.CutTree
