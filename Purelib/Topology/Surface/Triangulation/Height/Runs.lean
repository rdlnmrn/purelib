module

public import Purelib.Topology.Surface.Triangulation.Height.Link
import Purelib.Data.List.CountWhere
import Purelib.Data.List.Filter
import Purelib.Data.List.Nodup
import Purelib.Data.List.Permutation
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.QuotientFreeOmega

/-! # Lower sign runs of an original checked cyclic link -/

namespace Purelib.Topology.Surface.Triangulation.VertexLink

open Purelib.Topology.Polygon
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.List

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {checked : Incidence gluing}
  {vertex : Fin vertexCount} {order : LinkOrder owner}

/-- The actual original corners that enter a proper run of lower link vertices.

The outgoing vertex lies strictly below the reference height and the incoming
vertex does not. A completely lower cycle contributes no run start. The
empty lower link likewise has no run start.
-/
@[expose] public def lowerRunStarts (order : LinkOrder owner) (height : Fin vertexCount → Rational)
    (vertex : Fin vertexCount) : List (Corner owner) :=
  (lowerVertices order height vertex).filter fun corner => !decide (height corner.previous.vertex < height vertex)

/-- The incoming sign of an actual corner is the outgoing sign of its cyclic predecessor.

The equality reads the original paired edge of the checked gluing. Closedness
ensures that there is an actual preceding corner of this same checked word.
-/
public theorem cyclicPredecessor (link : VertexLink checked vertex order) (closed : order.closed = true)
    (corner : Corner owner) (member : corner ∈ order.corners) :
    ∃ previous : Corner owner, previous ∈ order.corners ∧ checked.predecessor corner = some previous ∧
      previous.next.vertex = corner.previous.vertex := by
  have incident := link.member_vertex corner member
  cases step : checked.predecessor corner with
  | none =>
    have path := link.path_of_predecessor_none corner incident step
    rw [closed] at path
    cases path
  | some previous =>
    have same := checked.predecessor_vertex corner previous step
    have edge := checked.mate_edge corner.previous previous step
    exact ⟨previous, link.member_of_vertex previous (same.trans incident), rfl,
      congrArg Stokes.OrientedEdge.finish edge⟩

/-- The local height index is one minus the number of proper cyclic lower runs.

Lower vertices with a lower predecessor contribute a lower link edge. The
remaining lower vertices are exactly the run starts. All counts refer to the
same original cyclic link and count its original occurrences.
-/
public theorem heightIndex_eq_lowerRuns (link : VertexLink checked vertex order) (closed : order.closed = true)
    (height : Fin vertexCount → Rational) (strict : Function.Injective height) :
    owner.heightIndex height vertex = 1 - ((lowerRunStarts order height vertex).length : Int) := by
  have partition :=
    CountWhere.listCountWhere_add_complement (lowerVertices order height vertex)
      (fun corner => decide (height corner.previous.vertex < height vertex))
  change (lowerEdges order height vertex).length + (lowerRunStarts order height vertex).length =
    (lowerVertices order height vertex).length at partition
  rw [link.heightIndex_eq_lowerCounts closed height strict]
  omega0

/-- Rejection of every listed occurrence leaves the actual filtered list empty. -/
private theorem empty_filter {Entry : Type} (test : Entry → Bool) :
    ∀ (word : List Entry), (∀ entry ∈ word, test entry = false) → word.filter test = []
  | [], _ => rfl
  | first :: rest, rejected => by
    have head := rejected first (List.Mem.head rest)
    have skip : ¬ test first = true := fun selected => Bool.noConfusion (head.symm.trans selected)
    rw [Filter.filter_cons_of_neg skip]
    exact empty_filter test rest (fun entry member => rejected entry (List.Mem.tail first member))

/-- Under strict heights, a run starts exactly at an actual upper-to-lower link transition. -/
public theorem mem_lowerRunStarts_iff (link : VertexLink checked vertex order) (closed : order.closed = true)
    (height : Fin vertexCount → Rational) (strict : Function.Injective height) (corner : Corner owner) :
    corner ∈ lowerRunStarts order height vertex ↔
      corner ∈ order.corners ∧ height corner.next.vertex < height vertex ∧
        ∃ previous : Corner owner, previous ∈ order.corners ∧ checked.predecessor corner = some previous ∧
          height vertex < height previous.next.vertex := by
  constructor
  · intro started
    have start := Filter.mem_filter.mp started
    have lower := Filter.mem_filter.mp start.1
    obtain ⟨previous, preceding, step, same⟩ := link.cyclicPredecessor closed corner lower.1
    have noLower : ¬ height corner.previous.vertex < height vertex := by
      intro earlier
      have selected : (!decide (height corner.previous.vertex < height vertex)) = true := start.2
      rw [decide_eq_true earlier] at selected
      cases selected
    have different : height corner.previous.vertex ≠ height vertex := by
      intro equal
      apply Corner.edge_nonloop checked.distinctFaces corner.previous
      exact (strict equal).trans
        ((link.member_vertex corner lower.1).symm.trans (congrArg Corner.vertex corner.next_previous.symm))
    have upper : height vertex < height corner.previous.vertex :=
      Arithmetic.lt_of_not_ge_direct (fun back => different
        (Basic.le_antisymm _ _ back (Arithmetic.le_of_not_gt_direct noLower)))
    exact ⟨lower.1, of_decide_eq_true lower.2, previous, preceding, step, same.symm ▸ upper⟩
  · rintro ⟨member, lower, previous, _, step, upper⟩
    obtain ⟨actual, _, agreement, endpoints⟩ := link.cyclicPredecessor closed corner member
    have predecessor := Option.some.inj (agreement.symm.trans step)
    rw [predecessor] at endpoints
    have earlier : height vertex < height corner.previous.vertex := endpoints ▸ upper
    have exclude := decide_eq_false (fun less : height corner.previous.vertex < height vertex => earlier.2 less.le)
    apply Filter.mem_filter.mpr
    refine ⟨Filter.mem_filter.mpr ⟨member, decide_eq_true lower⟩, ?_⟩
    rw [exclude]
    rfl

/-- A strict minimum or maximum on the actual checked closed link has index one.

At a minimum no outgoing neighbor lies below the center. At a maximum the
incoming and outgoing neighbors of every original corner are both below it.
-/
public theorem heightIndex_eq_one_of_definite (link : VertexLink checked vertex order) (closed : order.closed = true)
    (height : Fin vertexCount → Rational) (strict : Function.Injective height)
    (definite : (∀ corner ∈ order.corners, height vertex < height corner.next.vertex) ∨
      (∀ corner ∈ order.corners, height corner.next.vertex < height vertex)) :
    owner.heightIndex height vertex = 1 := by
  have noStarts : lowerRunStarts order height vertex = [] := by
    rcases definite with above | below
    · have empty : lowerVertices order height vertex = [] := by
        unfold lowerVertices
        apply empty_filter
        intro corner member
        exact decide_eq_false (fun reverse => (above corner member).2 reverse.le)
      unfold lowerRunStarts
      rw [empty]
      rfl
    · unfold lowerRunStarts
      apply empty_filter
      intro corner member
      have original := (Filter.mem_filter.mp member).1
      obtain ⟨previous, located, _, same⟩ := link.cyclicPredecessor closed corner original
      have earlier : height corner.previous.vertex < height vertex := same ▸ below previous located
      change (!decide (height corner.previous.vertex < height vertex)) = false
      rw [decide_eq_true earlier]
      rfl
  rw [link.heightIndex_eq_lowerRuns closed height strict, noStarts]
  rfl

/-- A saddle sign pattern with precisely two lower runs has index negative one.

The two lower runs are checked by the original directed sign changes. No
smooth critical-point or curvature assumption is needed for this local count.
-/
public theorem heightIndex_eq_neg_one_of_saddle (link : VertexLink checked vertex order) (closed : order.closed = true)
    (height : Fin vertexCount → Rational) (strict : Function.Injective height)
    (saddle : (lowerRunStarts order height vertex).length = 2) :
    owner.heightIndex height vertex = -1 := by
  rw [link.heightIndex_eq_lowerRuns closed height strict, saddle]
  rfl

/-- The actual cyclic link enters the lower heights at just one original corner.

The original incoming neighbor at that corner is strictly above the center
and its outgoing neighbor is strictly below. Every other original occurrence
fails at least one of these strict sign inequalities. -/
@[expose] public def Regular (order : LinkOrder owner) (height : Fin vertexCount → Rational)
    (vertex : Fin vertexCount) : Prop :=
  ∃ entrance ∈ order.corners,
    height vertex < height entrance.previous.vertex ∧ height entrance.next.vertex < height vertex ∧
    ∀ corner ∈ order.corners, height vertex < height corner.previous.vertex →
      height corner.next.vertex < height vertex → corner = entrance

/-- Run-start membership reads the strict incoming and outgoing signs of the actual corner. -/
private theorem mem_lowerRunStarts_iff_signs (link : VertexLink checked vertex order)
    (closed : order.closed = true) (height : Fin vertexCount → Rational)
    (strict : Function.Injective height) (corner : Corner owner) :
    corner ∈ lowerRunStarts order height vertex ↔
      corner ∈ order.corners ∧ height vertex < height corner.previous.vertex ∧
        height corner.next.vertex < height vertex := by
  constructor
  · intro started
    obtain ⟨member, down, previous, _, step, up⟩ :=
      (link.mem_lowerRunStarts_iff closed height strict corner).mp started
    obtain ⟨actual, _, agrees, endpoints⟩ := link.cyclicPredecessor closed corner member
    rw [Option.some.inj (agrees.symm.trans step)] at endpoints
    exact ⟨member, endpoints ▸ up, down⟩
  · rintro ⟨member, up, down⟩
    obtain ⟨previous, located, step, endpoints⟩ := link.cyclicPredecessor closed corner member
    exact (link.mem_lowerRunStarts_iff closed height strict corner).mpr
      ⟨member, down, previous, located, step, endpoints.symm ▸ up⟩

/-- The local height index vanishes when the actual cyclic link has one descending transition. -/
public theorem heightIndex_eq_zero_of_regular (link : VertexLink checked vertex order)
    (closed : order.closed = true) (height : Fin vertexCount → Rational)
    (strict : Function.Injective height) (regular : Regular order height vertex) :
    owner.heightIndex height vertex = 0 := by
  obtain ⟨entrance, present, upper, lower, only⟩ := regular
  have sameMembers (corner : Corner owner) :
      corner ∈ lowerRunStarts order height vertex ↔ corner ∈ [entrance] := by
    constructor
    · intro member
      obtain ⟨listed, up, down⟩ := (link.mem_lowerRunStarts_iff_signs closed height strict corner).mp member
      exact Membership.mem_singleton.mpr (only corner listed up down)
    · intro member
      rw [Membership.mem_singleton.mp member]
      exact (link.mem_lowerRunStarts_iff_signs closed height strict entrance).mpr ⟨present, upper, lower⟩
  have distinct : (lowerRunStarts order height vertex).Nodup :=
    Nodup.filter _ (Nodup.filter _ link.unique)
  have one := Permutation.length_eq
    (Permutation.of_nodup_mem_iff distinct (Nodup.nodup_singleton entrance) sameMembers)
  rw [link.heightIndex_eq_lowerRuns closed height strict, one]
  rfl

/-- A singleton retained run-start list certifies the original strict regular-link condition. -/
public theorem regular_of_lowerRunStarts_singleton (link : VertexLink checked vertex order)
    (closed : order.closed = true) (height : Fin vertexCount → Rational) (strict : Function.Injective height)
    (entrance : Corner owner) (sole : lowerRunStarts order height vertex = [entrance]) :
    Regular order height vertex := by
  have member : entrance ∈ lowerRunStarts order height vertex := sole ▸ List.mem_cons_self
  obtain ⟨present, upper, lower⟩ :=
    (link.mem_lowerRunStarts_iff_signs closed height strict entrance).mp member
  refine ⟨entrance, present, upper, lower, ?_⟩
  intro corner inLink up down
  have started := (link.mem_lowerRunStarts_iff_signs closed height strict corner).mpr ⟨inLink, up, down⟩
  rw [sole] at started
  exact Membership.mem_singleton.mp started

end Purelib.Topology.Surface.Triangulation.VertexLink
