module
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.List.Append
import Purelib.Data.List.Map
import Purelib.Data.List.Membership
import Purelib.Data.List.Nodup
import Purelib.Data.List.Pairwise
import Purelib.Topology.Chain.PathBoundary.Cyclic
public import Purelib.Topology.Chain.PathBoundary

public import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Surface.Sewing.PolygonSewing
import Purelib.Data.List.Permutation
import Purelib.Tactic.QuotientFreeOmega

public section

/-!
# Exact support of disjoint simple boundary cycles

A simple closed word with at least three edges cannot contain a retraced
pair. The proof rotates to a displayed occurrence and uses only finite path
endpoints and source-vertex uniqueness. It also excludes reverse pairs
between cycles whose combined source list is duplicate-free.
-/

section

open Purelib.Data

open Purelib.Data.List

open Purelib.Topology.Chain

open Purelib.Topology.Polygon

open Purelib.Topology.Polygon.Stokes

open Purelib.Topology.Surface.Sewing.PolygonSewing

open Purelib.Topology.Polygon.Stokes (OrientedEdge)

open Purelib.Topology.Chain.PathBoundary (PathEndpoints)

namespace Purelib.Topology.Surface.Sewing.SimpleBoundaryCycles

variable {count : Nat}

/-- Membership in a flattened finite list is membership in one of its original sublists.

The witness identifies an actual component list and an occurrence in that
component; both directions retain their finite membership constructors. -/
theorem mem_flatten {Alpha : Type} {value : Alpha} {words : List (List Alpha)} :
    value ∈ words.flatten ↔ ∃ word ∈ words, value ∈ word := by
  induction words with
  | nil =>
      exact ⟨fun member => (List.not_mem_nil member).elim,
        fun ⟨_, member, _⟩ => (List.not_mem_nil member).elim⟩
  | cons head words ih =>
      change value ∈ head ++ words.flatten ↔ _
      constructor
      · intro member
        rcases Membership.mem_append.mp member with inHead | inTail
        · exact ⟨head, List.mem_cons_self, inHead⟩
        · rcases ih.mp inTail with ⟨word, wordMember, member⟩
          exact ⟨word, List.mem_cons_of_mem _ wordMember, member⟩
      · rintro ⟨word, wordMember, member⟩
        rcases Membership.mem_cons.mp wordMember with rfl | inTail
        · exact Membership.mem_append.mpr (.inl member)
        · exact Membership.mem_append.mpr (.inr (ih.mpr ⟨word, inTail, member⟩))

/-- In a word with distinct source vertices, equal edge starts identify the edge occurrences.

Source uniqueness excludes two different displayed occurrences with the
same source, including head-to-tail comparisons. -/
theorem edge_eq_of_start_eq : ∀ {word : List (Stokes.OrientedEdge count)},
    (word.map OrientedEdge.start).Nodup → ∀ {first last : Stokes.OrientedEdge count},
    first ∈ word → last ∈ word → first.start = last.start → first = last
  | [], _, _, _, member, _, _ => (List.not_mem_nil member).elim
  | head :: tail, simple, first, last, firstMember, lastMember, equal => by
      have pairwiseParts := List.pairwise_cons.mp simple
      have parts : head.start ∉ tail.map OrientedEdge.start ∧ (tail.map OrientedEdge.start).Nodup :=
        ⟨fun member => pairwiseParts.1 head.start member rfl, pairwiseParts.2⟩
      rcases Membership.mem_cons.mp firstMember with rfl | firstTail
      · rcases Membership.mem_cons.mp lastMember with rfl | lastTail
        · rfl
        · exact (parts.1 (equal ▸ Map.mem_map_of_mem lastTail)).elim
      · rcases Membership.mem_cons.mp lastMember with rfl | lastTail
        · exact (parts.1 (equal ▸ Map.mem_map_of_mem firstTail)).elim
        · exact Purelib.Topology.Surface.Sewing.SimpleBoundaryCycles.edge_eq_of_start_eq parts.2 firstTail lastTail
            equal

/-- Distinct source vertices imply distinct oriented edges.

Any equal edge occurrences have equal sources. The supplied pairwise
source inequalities therefore also exclude repeated edges. -/
theorem edges_nodup {word : List (Stokes.OrientedEdge count)} (simple : (word.map OrientedEdge.start).Nodup) :
  word.Nodup :=
  (Pairwise.pairwise_map.mp simple).imp (fun different same => different (congrArg OrientedEdge.start same))

/-- The start of a nonempty oriented path is the first edge's source.

The retained nonempty path constructor identifies its source with the
first edge, without changing the endpoint witnesses. -/
private theorem head_start {head : Stokes.OrientedEdge count} {tail : List (Stokes.OrientedEdge count)} {start finish :
  Fin count}
    (path : PathBoundary.PathEndpoints OrientedEdge.start OrientedEdge.finish (head :: tail) start finish) : start =
      head.start := by
  cases path
  rfl

/-- Removing a path's first edge leaves a path from its finish to the original endpoint.

The tail keeps the final endpoint and starts at the removed edge's finish.
The path constructor supplies this certificate directly. -/
private theorem tail_path {head : Stokes.OrientedEdge count} {tail : List (Stokes.OrientedEdge count)} {start finish :
  Fin count}
    (path : PathBoundary.PathEndpoints OrientedEdge.start OrientedEdge.finish (head :: tail) start finish) :
    PathBoundary.PathEndpoints OrientedEdge.start OrientedEdge.finish tail head.finish finish := by
  cases path with
  | cons tail => exact tail

/-- Rotating two consecutive blocks preserves distinct source vertices.

The two displayed blocks exchange position while retaining their own
source lists and the cross-block inequalities. -/
private theorem rotate_simple {before after : List (Stokes.OrientedEdge count)}
    (simple : ((before ++ after).map OrientedEdge.start).Nodup) :
    ((after ++ before).map OrientedEdge.start).Nodup := by
  rw [Map.map_append] at simple ⊢
  have parts := List.Permutation.nodup_append_parts simple
  exact Nodup.nodup_append parts.2.1 parts.1 (fun _ member _ other => Ne.symm (parts.2.2 _ other _ member))

/-- The first edge of a simple closed word of length at least three has no reverse occurrence.

A reverse occurrence would repeat a source in the retained closed path.
The length bound supplies the third occurrence needed to exclude this case. -/
private theorem head_no_reverse {head : Stokes.OrientedEdge count} {tail : List (Stokes.OrientedEdge count)} {anchor :
  Fin count}
    (closed : PathBoundary.PathEndpoints OrientedEdge.start OrientedEdge.finish (head :: tail) anchor anchor)
    (simple : ((head :: tail).map OrientedEdge.start).Nodup) (long : 3 ≤ (head :: tail).length) :
    head.reverse ∉ head :: tail := by
  cases closed with
  | cons rest =>
      cases tail with
      | nil => simp only [List.length_cons, List.length_nil] at long; omega
      | cons next remaining =>
          have nextStart := SimpleBoundaryCycles.head_start rest
          have nextMember : next ∈ head :: next :: remaining := List.mem_cons_of_mem _ List.mem_cons_self
          have headFresh : head.start ∉ (next :: remaining).map OrientedEdge.start :=
            fun member => (List.pairwise_cons.mp simple).1 head.start member rfl
          intro reverseMember
          have nextEq := SimpleBoundaryCycles.edge_eq_of_start_eq simple nextMember reverseMember nextStart.symm
          have nextFinish : next.finish = head.start := congrArg OrientedEdge.finish nextEq
          have final := SimpleBoundaryCycles.tail_path rest
          cases remaining with
          | nil => simp only [List.length_cons, List.length_nil] at long; omega
          | cons third remaining =>
              have thirdStart := SimpleBoundaryCycles.head_start final
              have repeated : head.start = third.start := nextFinish.symm.trans thirdStart
              apply headFresh
              rw [repeated]
              exact List.mem_cons_of_mem _ List.mem_cons_self

/-- A simple closed word of length at least three contains no edge together with its reverse.

Rotation exposes the selected occurrence while retaining path endpoints and source uniqueness. -/
theorem no_reverse {word : List (Stokes.OrientedEdge count)} {anchor : Fin count}
    (closed : PathBoundary.PathEndpoints OrientedEdge.start OrientedEdge.finish word anchor anchor)
    (simple : (word.map OrientedEdge.start).Nodup) (long : 3 ≤ word.length)
    {edge : Stokes.OrientedEdge count} (member : edge ∈ word) : edge.reverse ∉ word := by
  rcases Membership.split_of_mem member with ⟨before, after, rfl⟩
  obtain ⟨middle, initial, final⟩ :=
    PathEndpoints.split_append before (edge :: after) closed
  have rotated := PathBoundary.PathEndpoints.append final initial
  have rotatedSimple := SimpleBoundaryCycles.rotate_simple simple
  have rotatedLength : 3 ≤ (edge :: after ++ before).length := by
    simp only [Append.length_append, List.length_cons] at long ⊢
    omega
  have absent := SimpleBoundaryCycles.head_no_reverse rotated rotatedSimple rotatedLength
  intro reverseMember
  apply absent
  rcases Membership.mem_append.mp reverseMember with inBefore | inAfter
  · exact List.mem_cons_of_mem _ (Membership.mem_append.mpr (Or.inr inBefore))
  · exact Membership.mem_append.mpr (Or.inl inAfter)

/-- An edge's finish is a path source vertex or the final endpoint.

Following the retained path either finds the next displayed source or
reaches its certified final endpoint. -/
private theorem finish_mem_or_endpoint {word : List (Stokes.OrientedEdge count)} {start finish : Fin count}
    (path : PathBoundary.PathEndpoints OrientedEdge.start OrientedEdge.finish word start finish)
    {edge : Stokes.OrientedEdge count} (member : edge ∈ word) :
    edge.finish ∈ word.map OrientedEdge.start ∨ edge.finish = finish := by
  induction path with
  | nil => exact (List.not_mem_nil member).elim
  | @cons head remaining finish tail ih =>
      rcases Membership.mem_cons.mp member with rfl | inTail
      · cases remaining with
        | nil => cases tail; exact .inr rfl
        | cons next remaining =>
            exact .inl (List.mem_cons_of_mem _ (by rw [SimpleBoundaryCycles.head_start tail]; exact List.mem_cons_self))
      · exact (ih inTail).elim (fun member => .inl (List.mem_cons_of_mem _ member)) Or.inr

/-- Every edge finish in a closed path also occurs as a source vertex.

Closedness identifies the endpoint with the first displayed source.
Every edge finish consequently occurs in the retained source list. -/
theorem finish_mem {word : List (Stokes.OrientedEdge count)} {anchor : Fin count}
    (closed : PathBoundary.PathEndpoints OrientedEdge.start OrientedEdge.finish word anchor anchor)
    {edge : Stokes.OrientedEdge count} (member : edge ∈ word) : edge.finish ∈ word.map OrientedEdge.start := by
  rcases finish_mem_or_endpoint closed member with inWord | endpoint
  · exact inWord
  · cases closed with
    | nil => exact (List.not_mem_nil member).elim
    | cons => rw [endpoint]; exact List.mem_cons_self

/-- Global source uniqueness implies source uniqueness in each retained component word.

Membership selects one retained component. Its mapped sources inherit
their duplicate-freeness from the flattened source certificate. -/
theorem member_simple {words : List (List (Stokes.OrientedEdge count))}
    (simple : (words.flatten.map OrientedEdge.start).Nodup)
    {word : List (Stokes.OrientedEdge count)} (member : word ∈ words) : (word.map OrientedEdge.start).Nodup := by
  induction words with
  | nil => exact (List.not_mem_nil member).elim
  | cons head words ih =>
      rw [List.flatten_cons, Map.map_append] at simple
      have parts := List.Permutation.nodup_append_parts simple
      rcases Membership.mem_cons.mp member with rfl | inTail
      · exact parts.1
      · exact ih parts.2.1 inTail

/-- Closed cycles of length at least three with globally distinct sources contain no reverse pair.

A reverse occurrence would share a source with an occurrence in the
selected cycle. Global source uniqueness reduces this to the cycle's exclusion. -/
theorem flatten_no_reverse {words : List (List (Stokes.OrientedEdge count))}
    (closed : ∀ word ∈ words, ∃ anchor, PathBoundary.PathEndpoints OrientedEdge.start OrientedEdge.finish word anchor
      anchor)
    (simple : (words.flatten.map OrientedEdge.start).Nodup) (long : ∀ word ∈ words, 3 ≤ word.length)
    {edge : Stokes.OrientedEdge count} (member : edge ∈ words.flatten) : edge.reverse ∉ words.flatten := by
  rcases SimpleBoundaryCycles.mem_flatten.mp member with ⟨word, wordMember, edgeMember⟩
  obtain ⟨anchor, path⟩ := closed word wordMember
  rcases Map.mem_map.mp (finish_mem path edgeMember) with ⟨next, nextMember, nextStart⟩
  intro reverseMember
  have nextEq := SimpleBoundaryCycles.edge_eq_of_start_eq simple (SimpleBoundaryCycles.mem_flatten.mpr ⟨word,
    wordMember, nextMember⟩) reverseMember nextStart
  exact SimpleBoundaryCycles.no_reverse path (SimpleBoundaryCycles.member_simple simple wordMember) (long word
    wordMember) edgeMember (nextEq ▸ nextMember)

end Purelib.Topology.Surface.Sewing.SimpleBoundaryCycles

namespace Purelib.Topology.Surface.Sewing.SimpleBoundaryCycles.PolygonStokes

open Purelib.Topology.Polygon.Stokes (OrientedEdge)

open Purelib.Topology.Chain.PathBoundary (PathEndpoints)

set_option genInjectivity false in
/-- A finite cycle decomposition of precisely the uncancelled oriented boundary.

The source-uniqueness certificate proves simplicity within each cycle and
separates the source vertices of all retained occurrences. -/
structure BoundaryCycleDecomposition {count : Nat} (occurrences : List (Stokes.OrientedEdge count)) where
  /-- Finite list of original oriented boundary cycles. -/ cycles : List (List (Stokes.OrientedEdge count))
  /-- Each retained cycle is an oriented path returning to an explicit anchor. -/ closed : ∀ cycle ∈ cycles, ∃ anchor,
    PathBoundary.PathEndpoints OrientedEdge.start OrientedEdge.finish cycle anchor anchor
  /-- Each cycle contains at least three edges. -/ min_length : ∀ cycle ∈ cycles, 3 ≤ cycle.length
  /-- All displayed cycle occurrences have distinct source vertices. -/ sources_unique : (cycles.flatten.map
    OrientedEdge.start).Nodup
  /-- Displayed edges are exactly original occurrences whose reverse does not occur. -/ edge_iff : ∀ edge, edge ∈
    cycles.flatten ↔ edge ∈ occurrences ∧ edge.reverse ∉ occurrences

constructive_injectivity BoundaryCycleDecomposition

namespace BoundaryCycleDecomposition

variable {count : Nat} {occurrences : List (Stokes.OrientedEdge count)}

/-- The displayed boundary-cycle occurrences are duplicate-free. -/
theorem edges_unique (boundary : PolygonStokes.BoundaryCycleDecomposition occurrences) : boundary.cycles.flatten.Nodup
  :=
  SimpleBoundaryCycles.edges_nodup boundary.sources_unique

/-- The retained boundary-cycle list contains no oriented edge together with its reverse. -/
theorem no_reverse (boundary : PolygonStokes.BoundaryCycleDecomposition occurrences)
    {edge : Stokes.OrientedEdge count} (member : edge ∈ boundary.cycles.flatten) : edge.reverse ∉
      boundary.cycles.flatten :=
  SimpleBoundaryCycles.flatten_no_reverse boundary.closed boundary.sources_unique boundary.min_length member

/-- A retained nonempty cycle is an exact cyclic rotation of a cycle on the same physical boundary.

The shared first edge selects two original segments of the other cycle.
Unique boundary sources identify both closed traversals in order, so the
retained tail is exactly the selected suffix followed by the selected prefix.
-/
theorem cycle_rotation (boundary other : PolygonStokes.BoundaryCycleDecomposition occurrences)
    {head : Stokes.OrientedEdge count} {tail : List (Stokes.OrientedEdge count)}
    (member : head :: tail ∈ other.cycles) :
    ∃ cycle ∈ boundary.cycles, ∃ before after,
      cycle = before ++ head :: after ∧ tail = after ++ before := by
  have originalMembers : ∀ edge ∈ head :: tail, edge ∈ boundary.cycles.flatten := by
    intro edge edgeMember
    exact (boundary.edge_iff edge).mpr ((other.edge_iff edge).mp
      (SimpleBoundaryCycles.mem_flatten.mpr ⟨head :: tail, member, edgeMember⟩))
  obtain ⟨cycle, cycleMember, headMember⟩ :=
    SimpleBoundaryCycles.mem_flatten.mp (originalMembers head List.mem_cons_self)
  obtain ⟨before, after, equation⟩ := Membership.split_of_mem headMember
  obtain ⟨anchor, leftPath⟩ := other.closed (head :: tail) member
  obtain ⟨originalAnchor, originalPath⟩ := boundary.closed cycle cycleMember
  have originalSimple := SimpleBoundaryCycles.member_simple boundary.sources_unique cycleMember
  rewrite [equation] at originalPath originalSimple
  obtain ⟨middle, initial, final⟩ := originalPath.split_append
  have rotated := final.append initial
  have sameAnchor : anchor = middle := leftPath.cons_start.trans rotated.cons_start.symm
  have aligned := (leftPath.castStart sameAnchor).castFinish sameAnchor
  have rotatedMembers : ∀ edge ∈ (head :: after) ++ before, edge ∈ boundary.cycles.flatten := by
    intro edge edgeMember
    apply SimpleBoundaryCycles.mem_flatten.mpr
    refine ⟨cycle, cycleMember, ?_⟩
    rewrite [equation]
    rcases Membership.mem_append.mp edgeMember with inAfter | inBefore
    · exact Membership.mem_append.mpr (.inr inAfter)
    · exact Membership.mem_append.mpr (.inl inBefore)
  have equal := PathEndpoints.closed_eq_of_source_injective aligned rotated
    (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
    (SimpleBoundaryCycles.member_simple other.sources_unique member)
    (SimpleBoundaryCycles.rotate_simple originalSimple)
    (fun first inFirst last inLast same => SimpleBoundaryCycles.edge_eq_of_start_eq boundary.sources_unique
      (originalMembers first inFirst) (rotatedMembers last inLast) same)
  exact ⟨cycle, cycleMember, before, after, equation, (List.cons.inj equal).2⟩

/-- Two decompositions into two cycles agree by cyclic rotation, possibly exchanging their two words.

All four words belong to the same original occurrence bank. Exact segment
witnesses preserve their directed traversal order; global source uniqueness
prevents both new words from representing the same original component.
-/
theorem two_cycles_rotation (boundary other : PolygonStokes.BoundaryCycleDecomposition occurrences)
    (first last newFirst newLast : List (Stokes.OrientedEdge count))
    (original : boundary.cycles = [first, last]) (replacement : other.cycles = [newFirst, newLast]) :
    ∃ firstBefore firstAfter lastBefore lastAfter,
      first = firstBefore ++ firstAfter ∧ last = lastBefore ++ lastAfter ∧
      ((newFirst = firstAfter ++ firstBefore ∧ newLast = lastAfter ++ lastBefore) ∨
        (newFirst = lastAfter ++ lastBefore ∧ newLast = firstAfter ++ firstBefore)) := by
  have firstMember : newFirst ∈ other.cycles := by rewrite [replacement]; exact List.mem_cons_self
  have lastMember : newLast ∈ other.cycles := by
    rewrite [replacement]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  cases newFirst with
  | nil =>
      have impossible := other.min_length [] firstMember
      cases impossible
  | cons head tail =>
      cases newLast with
      | nil =>
          have impossible := other.min_length [] lastMember
          cases impossible
      | cons lastHead lastTail =>
          obtain ⟨firstCycle, firstCycleMember, firstBefore, firstAfter, firstEq, firstTailEq⟩ :=
            boundary.cycle_rotation other firstMember
          obtain ⟨lastCycle, lastCycleMember, lastBefore, lastAfter, lastEq, lastTailEq⟩ :=
            boundary.cycle_rotation other lastMember
          have firstOrder : List.Perm firstCycle (head :: tail) := by
            rewrite [firstEq, firstTailEq]
            have shifted := List.Permutation.append_swap firstBefore (head :: firstAfter) []
            rewrite [Append.append_nil, Append.append_nil] at shifted
            exact shifted
          have lastOrder : List.Perm lastCycle (lastHead :: lastTail) := by
            rewrite [lastEq, lastTailEq]
            have shifted := List.Permutation.append_swap lastBefore (lastHead :: lastAfter) []
            rewrite [Append.append_nil, Append.append_nil] at shifted
            exact shifted
          have unique := other.edges_unique
          rewrite [replacement] at unique
          change ((head :: tail) ++ ((lastHead :: lastTail) ++ [])).Nodup at unique
          rewrite [Append.append_nil] at unique
          have separate := (List.Permutation.nodup_append_parts unique).2.2
          rewrite [original] at firstCycleMember lastCycleMember
          rcases Membership.mem_cons.mp firstCycleMember with firstSame | firstRemaining
          · cases firstSame
            rcases Membership.mem_cons.mp lastCycleMember with lastSame | lastRemaining
            · cases lastSame
              have repeated := (List.Permutation.mem_iff
                ((List.Permutation.symm firstOrder).trans lastOrder) head).mp List.mem_cons_self
              exact (separate head List.mem_cons_self head repeated rfl).elim
            · rcases Membership.mem_cons.mp lastRemaining with lastSame | absent
              · cases lastSame
                exact ⟨firstBefore, head :: firstAfter, lastBefore, lastHead :: lastAfter, firstEq, lastEq,
                  .inl ⟨congrArg (List.cons head) firstTailEq, congrArg (List.cons lastHead) lastTailEq⟩⟩
              · exact (List.not_mem_nil absent).elim
          · rcases Membership.mem_cons.mp firstRemaining with firstSame | absent
            · cases firstSame
              rcases Membership.mem_cons.mp lastCycleMember with lastSame | lastRemaining
              · cases lastSame
                exact ⟨lastBefore, lastHead :: lastAfter, firstBefore, head :: firstAfter, lastEq, firstEq,
                  .inr ⟨congrArg (List.cons head) firstTailEq, congrArg (List.cons lastHead) lastTailEq⟩⟩
              · rcases Membership.mem_cons.mp lastRemaining with lastSame | absent
                · cases lastSame
                  have repeated := (List.Permutation.mem_iff
                    ((List.Permutation.symm firstOrder).trans lastOrder) head).mp List.mem_cons_self
                  exact (separate head List.mem_cons_self head repeated rfl).elim
                · exact (List.not_mem_nil absent).elim
            · exact (List.not_mem_nil absent).elim

end BoundaryCycleDecomposition
end Purelib.Topology.Surface.Sewing.SimpleBoundaryCycles.PolygonStokes

end
