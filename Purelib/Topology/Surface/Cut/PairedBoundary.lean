module

public import Purelib.Topology.Surface.Cut.BoundaryPairs
import Purelib.Topology.Surface.Word.ProjectedEdgePairs
import Purelib.Topology.Surface.Sewing.SewingSearch
import Purelib.Topology.Surface.Sewing.PolygonSewing
import Purelib.Topology.Surface.Sewing.SewingProjection
public import Purelib.Topology.Surface.Sewing.SimpleBoundaryCycles
import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Topology.Polygon.Stokes.EdgeReordering
import Purelib.Topology.Chain.PathBoundary
import Purelib.Data.List.Permutation
import Purelib.Data.List.Append
import Purelib.Data.List.Map
import Purelib.Data.List.Membership
import Purelib.Data.List.GetD

/-!
# Two actual boundary paths left by one retained cut pair

The original boundary splits select both cut edges without identifying
cut vertices. Their intervening words retain open cut paths and project
to closed surface paths. One cached first remainder supplies the second
selection, and exact occurrence reordering retains the physical boundary.
-/

namespace Purelib.Topology.Surface.Cut.PairedBoundary

open Purelib.Data.List
open Purelib.Topology.Polygon.Stokes
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Surface.Sewing.PolygonSewing.PolygonStokes (BoundarySplit)
open Purelib.Topology.Surface.Sewing.SimpleBoundaryCycles.PolygonStokes (BoundaryCycleDecomposition)
open Purelib.Topology.Surface.Word.ProjectedEdgePairs

/-- Original splits at both paired edges with a retained first remainder and exact boundary paths.

The second split belongs to that same cached remainder. Its prefix and
suffix are nonempty open cut paths, and their combined occurrences
reorder to the same residual boundary without identifying cut vertices.
-/
public abbrev Split {source target : Nat} {labels : Fin source → Fin target}
    {edges : List (OrientedEdge source)} (pairing : ProjectedEdgePairing labels edges)
    (pair : ProjectedEdgePair labels) :=
  (first : {split : BoundarySplit edges // split.edge = pair.first}) ×
    (remaining : {word : List (OrientedEdge source) // word = first.val.rest}) ×
    {second : BoundarySplit remaining.val // second.edge = pair.second ∧
      PathEndpoints OrientedEdge.start OrientedEdge.finish second.before pair.first.finish pair.second.start ∧
      PathEndpoints OrientedEdge.start OrientedEdge.finish second.after pair.second.finish pair.first.start ∧
      0 < second.before.length ∧ 0 < second.after.length ∧
      EdgeReordering pairing.boundary (second.before ++ second.after)}

namespace Split

variable {source target : Nat} {labels : Fin source → Fin target}
  {edges : List (OrientedEdge source)} {pairing : ProjectedEdgePairing labels edges}
  {pair : ProjectedEdgePair labels}

/-- The first original split selects the retained pair's first actual edge. -/
public theorem first_edge (split : Split pairing pair) : split.1.val.edge = pair.first :=
  split.1.property

/-- The retained intermediate word is exactly the original first split's cyclic remainder. -/
public theorem remaining_eq (split : Split pairing pair) : split.2.1.val = split.1.val.rest :=
  split.2.1.property

/-- The second original split selects the retained pair's second actual edge. -/
public theorem second_edge (split : Split pairing pair) : split.2.2.val.edge = pair.second :=
  split.2.2.property.1

/-- The retained prefix runs from the first edge's finish to the second edge's start. -/
public theorem before_path (split : Split pairing pair) :
    PathEndpoints OrientedEdge.start OrientedEdge.finish split.2.2.val.before
      pair.first.finish pair.second.start :=
  split.2.2.property.2.1

/-- The retained suffix runs from the second edge's finish to the first edge's start. -/
public theorem after_path (split : Split pairing pair) :
    PathEndpoints OrientedEdge.start OrientedEdge.finish split.2.2.val.after
      pair.second.finish pair.first.start :=
  split.2.2.property.2.2.1

/-- The actual retained prefix contains at least one original cut occurrence. -/
public theorem before_positive (split : Split pairing pair) : 0 < split.2.2.val.before.length :=
  split.2.2.property.2.2.2.1

/-- The actual retained suffix contains at least one original cut occurrence. -/
public theorem after_positive (split : Split pairing pair) : 0 < split.2.2.val.after.length :=
  split.2.2.property.2.2.2.2.1

/-- The two retained words reorder to the same residual cut boundary with every occurrence preserved. -/
public theorem ordering (split : Split pairing pair) :
    EdgeReordering pairing.boundary (split.2.2.val.before ++ split.2.2.val.after) :=
  split.2.2.property.2.2.2.2.2

/-- Projecting the retained prefix closes it at the first edge's original finish label.

The actual cut endpoints remain separate. Their opposite projected pair
labels transport the retained open path to a closed surface path.
-/
public theorem before_closed (split : Split pairing pair) :
    PathEndpoints OrientedEdge.start OrientedEdge.finish
      (split.2.2.val.before.map (VertexSewing.OrientedEdge.map labels))
      (labels pair.first.finish) (labels pair.first.finish) :=
  PathEndpoints.castFinish (congrArg OrientedEdge.start pair.opposite)
    (SewingProjection.pathEndpoints_map labels split.before_path)

/-- Projecting the retained suffix closes it at the first edge's original start label.

The actual cut endpoints remain separate. Their opposite projected pair
labels transport the retained open path to a closed surface path.
-/
public theorem after_closed (split : Split pairing pair) :
    PathEndpoints OrientedEdge.start OrientedEdge.finish
      (split.2.2.val.after.map (VertexSewing.OrientedEdge.map labels))
      (labels pair.first.start) (labels pair.first.start) :=
  PathEndpoints.castStart (congrArg OrientedEdge.finish pair.opposite)
    (SewingProjection.pathEndpoints_map labels split.after_path)

end Split

/-- An exact path between distinct vertices contains an original edge occurrence. -/
private theorem path_positive {count : Nat} {word : List (OrientedEdge count)} {first last : Fin count}
    (path : PathEndpoints OrientedEdge.start OrientedEdge.finish word first last) (apart : first ≠ last) :
    0 < word.length := by
  cases path with
  | nil => exact (apart rfl).elim
  | cons tail => exact Nat.zero_lt_succ _

/-- Split the same cut boundary at its sole pair and retain both nonempty original boundary paths.

The original search selects the first edge, then selects the second in
one cached cyclic remainder. Exact paths, four distinct cut endpoints
and incidence certify both nonempty words and their complete residual
reordering. Neither the original pairing nor its cut vertices are rebuilt.
-/
public def split {source target : Nat} (labels : Fin source → Fin target)
    (edges : List (OrientedEdge source)) (pairing : ProjectedEdgePairing labels edges)
    (pair : ProjectedEdgePair labels) (single : pairing.pairs = [pair]) {anchor : Fin source}
    (closed : PathEndpoints OrientedEdge.start OrientedEdge.finish edges anchor anchor)
    (distinct : [pair.first.start, pair.first.finish, pair.second.start, pair.second.finish].Nodup) :
    Split pairing pair := by
  have firstMember : pair.first ∈ edges := (pairing.incidence.mem_iff pair.first).mpr
    (Membership.mem_append.mpr (.inr (by rewrite [single]; exact List.mem_cons_self)))
  have secondMember : pair.second ∈ edges := (pairing.incidence.mem_iff pair.second).mpr
    (Membership.mem_append.mpr (.inr (by rewrite [single]; exact List.mem_cons_of_mem _ List.mem_cons_self)))
  let first := BoundarySplit.of_mem pair.first edges firstMember
  let remaining := first.val.rest
  have startsApart : pair.first.start ≠ pair.second.start :=
    (List.pairwise_cons.mp distinct).1 pair.second.start (List.mem_cons_of_mem _ List.mem_cons_self)
  have secondRemaining : pair.second ∈ remaining := by
    rcases Membership.mem_cons.mp ((first.val.ordering.mem_iff pair.second).mp secondMember) with same | member
    · exact (startsApart (congrArg OrientedEdge.start (same.trans first.property)).symm).elim
    · exact member
  let second := BoundarySplit.of_mem pair.second remaining secondRemaining
  have originalPath : PathEndpoints OrientedEdge.start OrientedEdge.finish remaining
      pair.first.finish pair.first.start := by
    have path := first.val.rest_path closed
    rewrite [first.property] at path
    exact path
  have paths :
      PathEndpoints OrientedEdge.start OrientedEdge.finish second.val.before pair.first.finish pair.second.start ∧
      PathEndpoints OrientedEdge.start OrientedEdge.finish second.val.after pair.second.finish pair.first.start := by
    rewrite [second.val.equation] at originalPath
    obtain ⟨middle, beforePath, following⟩ := PolygonSewing.PathEndpoints.split_append
      second.val.before (second.val.edge :: second.val.after) originalPath
    cases following with
    | cons afterPath =>
        rewrite [second.property] at beforePath afterPath
        exact ⟨beforePath, afterPath⟩
  have finishesApart : pair.first.finish ≠ pair.second.start :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp distinct).2).1 pair.second.start List.mem_cons_self
  have outerApart : pair.second.finish ≠ pair.first.start :=
    Ne.symm ((List.pairwise_cons.mp distinct).1 pair.second.finish
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have firstOrder : EdgeReordering edges (pair.first :: remaining) := by
    have ordered := first.val.ordering
    rewrite [first.property] at ordered
    exact ordered
  have secondOrder : EdgeReordering remaining (pair.second :: (second.val.after ++ second.val.before)) := by
    have ordered := second.val.ordering
    rewrite [second.property] at ordered
    exact ordered
  have arcsOrder := firstOrder.trans (EdgeReordering.cons pair.first secondOrder)
  have bankOrder := pairing.incidence
  rewrite [single] at bankOrder
  change EdgeReordering edges (pairing.boundary ++ [pair.first, pair.second]) at bankOrder
  have moved : EdgeReordering edges (pair.first :: pair.second :: pairing.boundary) :=
    bankOrder.trans (by
      have ordered := Permutation.append_swap pairing.boundary [pair.first, pair.second] []
      rewrite [Append.append_nil, Append.append_nil] at ordered
      exact EdgeReordering.ofPerm ordered)
  have tails := Permutation.cons_inv (Permutation.cons_inv (moved.symm.trans arcsOrder).toPerm)
  have ordered : EdgeReordering pairing.boundary (second.val.before ++ second.val.after) :=
    EdgeReordering.ofPerm (tails.trans (by
      have exchanged := Permutation.append_swap second.val.after second.val.before []
      rewrite [Append.append_nil, Append.append_nil] at exchanged
      exact exchanged))
  exact ⟨first, ⟨remaining, rfl⟩, second.val, second.property, paths.1, paths.2,
    path_positive paths.1 finishesApart, path_positive paths.2 outerApart, ordered⟩

/-- Two certified physical boundary cycles in the original retained cut-path order.

The original decomposition owner retains the complete occurrence bank. Its
cycle list is exactly the projections of the retained prefix and suffix,
with no new cut vertices or replacement incidence certificate.
-/
public abbrev Cycles {source target : Nat} {labels : Fin source → Fin target}
    {edges : List (OrientedEdge source)} {pairing : ProjectedEdgePairing labels edges}
    {pair : ProjectedEdgePair labels} (paths : Split pairing pair) (occurrences : List (OrientedEdge target)) :=
  {cycles : BoundaryCycleDecomposition occurrences // cycles.cycles =
    [paths.2.2.val.before.map (VertexSewing.OrientedEdge.map labels),
      paths.2.2.val.after.map (VertexSewing.OrientedEdge.map labels)]}

namespace Cycles

variable {source target : Nat} {labels : Fin source → Fin target}
  {edges : List (OrientedEdge source)} {pairing : ProjectedEdgePairing labels edges}
  {pair : ProjectedEdgePair labels} {paths : Split pairing pair} {occurrences : List (OrientedEdge target)}

/-- Read the projected prefix from the same retained physical cycle cache. -/
public def before (cycles : Cycles paths occurrences) : List (OrientedEdge target) :=
  cycles.val.cycles[0]'(by
    have length := congrArg List.length cycles.property
    change cycles.val.cycles.length = 2 at length
    exact length.symm ▸ (by decide : 0 < (2 : Nat)))

/-- Read the projected suffix from the same retained physical cycle cache. -/
public def after (cycles : Cycles paths occurrences) : List (OrientedEdge target) :=
  cycles.val.cycles[1]'(by
    have length := congrArg List.length cycles.property
    change cycles.val.cycles.length = 2 at length
    exact length.symm ▸ (by decide : 1 < (2 : Nat)))

/-- The first cached cycle projects precisely the original retained prefix. -/
public theorem before_eq (cycles : Cycles paths occurrences) :
    cycles.before = paths.2.2.val.before.map (VertexSewing.OrientedEdge.map labels) := by
  unfold before
  have length := congrArg List.length cycles.property
  change cycles.val.cycles.length = 2 at length
  have bound : 0 < cycles.val.cycles.length := length.symm ▸ (by decide : 0 < (2 : Nat))
  exact (at_cast cycles.property ⟨0, bound⟩).symm

/-- The second cached cycle projects precisely the original retained suffix. -/
public theorem after_eq (cycles : Cycles paths occurrences) :
    cycles.after = paths.2.2.val.after.map (VertexSewing.OrientedEdge.map labels) := by
  unfold after
  have length := congrArg List.length cycles.property
  change cycles.val.cycles.length = 2 at length
  have bound : 1 < cycles.val.cycles.length := length.symm ▸ (by decide : 1 < (2 : Nat))
  exact (at_cast cycles.property ⟨1, bound⟩).symm

/-- Both readings come from the same original ordered cycle list. -/
public theorem cycles_eq (cycles : Cycles paths occurrences) :
    cycles.val.cycles = [cycles.before, cycles.after] := by
  rewrite [cycles.before_eq, cycles.after_eq]
  exact cycles.property

end Cycles

/-- A nonempty closed word drawn from an oriented physical boundary has at least three edges. -/
private theorem closed_min_length {count : Nat} {occurrences : List (OrientedEdge count)}
    (physical : BoundaryCycleDecomposition occurrences) {word : List (OrientedEdge count)} {anchor : Fin count}
    (closed : PathEndpoints OrientedEdge.start OrientedEdge.finish word anchor anchor)
    (positive : 0 < word.length) (members : ∀ edge ∈ word, edge ∈ physical.cycles.flatten) :
    3 ≤ word.length := by
  cases word with
  | nil => exact (Nat.not_lt_zero _ positive).elim
  | cons first tail =>
      have firstMember := members first List.mem_cons_self
      have tailPath := PathEndpoints.cons_tail closed
      have firstStart := PathEndpoints.cons_start closed
      cases tail with
      | nil =>
          have same := (PathEndpoints.nil_eq tailPath).trans firstStart
          have reversed : first = first.reverse := SewingSearch.reverseEdge_eq ⟨same.symm, same⟩
          exact (physical.no_reverse firstMember (reversed ▸ firstMember)).elim
      | cons second rest =>
          cases rest with
          | nil =>
              have secondStart := PathEndpoints.cons_start tailPath
              have lastFinish := PathEndpoints.nil_eq (PathEndpoints.cons_tail tailPath)
              have reversed : second = first.reverse :=
                SewingSearch.reverseEdge_eq ⟨secondStart.symm, lastFinish.trans firstStart⟩
              have secondMember := members second (List.mem_cons_of_mem _ List.mem_cons_self)
              exact (physical.no_reverse firstMember (reversed ▸ secondMember)).elim
          | cons third remaining =>
              exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _)))

namespace Split

/-- Project both actual cut paths using the same cached surface boundary.

Two original positional selections share one retained surface remainder.
Their cached words inherit closure, simplicity and complete physical incidence
from the original decomposition and the exact residual-boundary reordering.
-/
public def project {source target : Nat} {labels : Fin source → Fin target}
    {edges : List (OrientedEdge source)} {pairing : ProjectedEdgePairing labels edges}
    {pair : ProjectedEdgePair labels} (paths : Split pairing pair)
    (surface : List (OrientedEdge target))
    (projection : surface = edges.map (VertexSewing.OrientedEdge.map labels))
    {occurrences : List (OrientedEdge target)} (physical : BoundaryCycleDecomposition occurrences)
    (matching : EdgeReordering (pairing.boundary.map (VertexSewing.OrientedEdge.map labels))
      physical.cycles.flatten) : Cycles paths occurrences := by
  let first := BoundarySplit.mapCached labels paths.1.val surface projection
  let remaining := first.val.rest
  have remainingEq : remaining = paths.2.1.val.map (VertexSewing.OrientedEdge.map labels) := by
    change first.val.after ++ first.val.before = _
    rewrite [first.property.2.2, first.property.1, paths.remaining_eq]
    exact (Map.map_append ..).symm
  let second := BoundarySplit.mapCached labels paths.2.2.val remaining remainingEq
  let before := second.val.before
  let after := second.val.after
  have beforeEq : before = paths.2.2.val.before.map (VertexSewing.OrientedEdge.map labels) := second.property.1
  have afterEq : after = paths.2.2.val.after.map (VertexSewing.OrientedEdge.map labels) := second.property.2.2
  have beforeClosed : PathEndpoints OrientedEdge.start OrientedEdge.finish before
      (labels pair.first.finish) (labels pair.first.finish) := beforeEq.symm ▸ paths.before_closed
  have afterClosed : PathEndpoints OrientedEdge.start OrientedEdge.finish after
      (labels pair.first.start) (labels pair.first.start) := afterEq.symm ▸ paths.after_closed
  have beforePositive : 0 < before.length := by
    have length := (congrArg List.length beforeEq).trans (Map.length_map _ _)
    exact length.symm ▸ paths.before_positive
  have afterPositive : 0 < after.length := by
    have length := (congrArg List.length afterEq).trans (Map.length_map _ _)
    exact length.symm ▸ paths.after_positive
  have projected := VertexSewing.EdgeReordering.map labels paths.ordering
  rewrite [Map.map_append, ← beforeEq, ← afterEq] at projected
  have ordered := matching.symm.trans projected
  have beforeMembers : ∀ edge ∈ before, edge ∈ physical.cycles.flatten := fun edge member =>
    (ordered.mem_iff edge).mpr (Membership.mem_append.mpr (.inl member))
  have afterMembers : ∀ edge ∈ after, edge ∈ physical.cycles.flatten := fun edge member =>
    (ordered.mem_iff edge).mpr (Membership.mem_append.mpr (.inr member))
  refine ⟨{ cycles := [before, after]
            closed := ?_
            min_length := ?_
            sources_unique := ?_
            edge_iff := ?_ }, ?_⟩
  · intro cycle member
    rcases Membership.mem_cons.mp member with same | member
    · exact same ▸ ⟨labels pair.first.finish, beforeClosed⟩
    · rcases Membership.mem_cons.mp member with same | absent
      · exact same ▸ ⟨labels pair.first.start, afterClosed⟩
      · exact (List.not_mem_nil absent).elim
  · intro cycle member
    rcases Membership.mem_cons.mp member with same | member
    · exact same ▸ closed_min_length physical beforeClosed beforePositive beforeMembers
    · rcases Membership.mem_cons.mp member with same | absent
      · exact same ▸ closed_min_length physical afterClosed afterPositive afterMembers
      · exact (List.not_mem_nil absent).elim
  · change ((before ++ (after ++ [])).map OrientedEdge.start).Nodup
    rewrite [Append.append_nil]
    exact SewingProjection.EdgeReordering.starts_nodup ordered physical.sources_unique
  · intro edge
    change edge ∈ before ++ (after ++ []) ↔ _
    rewrite [Append.append_nil]
    exact (ordered.mem_iff edge).symm.trans (physical.edge_iff edge)
  · exact congrArg₂ (fun left right => [left, right]) beforeEq afterEq

end Split

end Purelib.Topology.Surface.Cut.PairedBoundary
