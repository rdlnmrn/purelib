module

public import Purelib.Topology.Mesh.EdgeCancellation
import Purelib.Data.List.Append
import Purelib.Data.List.Map
import Purelib.Data.List.Membership
import Purelib.Data.List.Reverse
import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Polygon.Stokes.EdgeReordering

/-!
# Exact cancellation of declared opposite boundary words

A retained inner word and its reversed opposite already specify their
matching occurrences. Their cancellation keeps the original outer word
and the same inner representatives without searching for another pairing.
-/

public section

namespace Purelib.Topology.Mesh.EdgeCancellation

open Purelib.Data.List
open Purelib.Topology.Polygon.Stokes

variable {vertexCount : Nat}

/-- Absence of every opposite occurrence makes the same original edge word reduced.

Each head is compared directly with its original tail. No edge ordering or
retained membership witness is replaced by a new cancellation computation.
-/
theorem reduced_of_reverse_absent : ∀ edges : List (OrientedEdge vertexCount),
    (∀ edge ∈ edges, edge.reverse ∉ edges) →
      edges.Pairwise (fun first last => first ≠ last.reverse)
  | [], _ => .nil
  | head :: tail, absent => by
      apply List.pairwise_cons.mpr
      constructor
      · intro edge member same
        exact absent edge (List.mem_cons_of_mem head member)
          (same ▸ List.mem_cons_self)
      · exact reduced_of_reverse_absent tail (fun edge member opposite =>
          absent edge (List.mem_cons_of_mem head member) (List.mem_cons_of_mem head opposite))

/-- Transport an existing cancellation through an exact reordering of its original input occurrences.

The same retained output boundary and signed internal representatives are
used unchanged. Only the incidence and source-membership proofs compose
with the supplied occurrence reordering.
-/
def reorderInput {original reordered : List (OrientedEdge vertexCount)}
    (cancellation : EdgeCancellation reordered) (ordering : EdgeReordering original reordered) :
    EdgeCancellation original where
  boundary := cancellation.boundary
  internalEdges := cancellation.internalEdges
  incidence := ordering.trans cancellation.incidence
  boundary_subset edge member := (ordering.mem_iff edge).mpr (cancellation.boundary_subset edge member)
  noReversePair := cancellation.noReversePair

/-- Reordering the original input keeps the same retained cancellation boundary. -/
theorem reorderInput_boundary {original reordered : List (OrientedEdge vertexCount)}
    (cancellation : EdgeCancellation reordered) (ordering : EdgeReordering original reordered) :
    (reorderInput cancellation ordering).boundary = cancellation.boundary := by
  unfold reorderInput
  rfl

/-- Reordering the original input keeps the same retained signed internal representatives. -/
theorem reorderInput_internalEdges {original reordered : List (OrientedEdge vertexCount)}
    (cancellation : EdgeCancellation reordered) (ordering : EdgeReordering original reordered) :
    (reorderInput cancellation ordering).internalEdges = cancellation.internalEdges := by
  unfold reorderInput
  rfl

/-- A word followed by its reversed opposite reorders to its same consecutive signed pairs.

Structural recursion moves each last opposite occurrence beside its
original head. The untouched tail follows its own exact occurrence
certificate, preserving every original signed entry.
-/
theorem paired_reverse : ∀ edges : List (OrientedEdge vertexCount),
    EdgeReordering (edges ++ edges.reverse.map OrientedEdge.reverse) (pairedEdgeOccurrences edges)
  | [] => .nil
  | head :: tail => by
      rewrite [Reverse.reverse_cons, Map.map_append]
      change EdgeReordering
        (head :: (tail ++ (tail.reverse.map OrientedEdge.reverse ++ [head.reverse])))
        (head :: head.reverse :: pairedEdgeOccurrences tail)
      have moved : EdgeReordering
          (tail ++ (tail.reverse.map OrientedEdge.reverse ++ [head.reverse]))
          (head.reverse :: (tail ++ tail.reverse.map OrientedEdge.reverse)) := by
        simpa only [-eq_self, -iff_self, Append.append_nil, Append.append_assoc,
          List.cons_append, List.nil_append] using
          EdgeReordering.append_swap (tail ++ tail.reverse.map OrientedEdge.reverse) [head.reverse] []
      exact (EdgeReordering.cons head moved).trans
        (.cons head (.cons head.reverse (paired_reverse tail)))

/-- Cancel a declared opposite inner boundary while retaining the original reduced outer boundary.

The input word includes both original inner orientations in their complete
orders. Their exact pairing uses the supplied inner word as its retained
representatives. The outer word and its absence of opposite pairs remain
unchanged; this constructor performs no equality scan or cancellation search.
-/
def pairedBoundary (outer inner : List (OrientedEdge vertexCount))
    (reduced : outer.Pairwise (fun first last => first ≠ last.reverse)) :
    EdgeCancellation (outer ++ inner ++ inner.reverse.map OrientedEdge.reverse) where
  boundary := outer
  internalEdges := inner
  incidence := by
    simpa only [-eq_self, -iff_self, Append.append_assoc] using
      EdgeReordering.append_left outer (paired_reverse inner)
  boundary_subset edge member :=
    Membership.mem_append.mpr (Or.inl (Membership.mem_append.mpr (Or.inl member)))
  noReversePair := reduced

/-- Declared inner-boundary cancellation keeps the same original outer word. -/
theorem pairedBoundary_boundary (outer inner : List (OrientedEdge vertexCount))
    (reduced : outer.Pairwise (fun first last => first ≠ last.reverse)) :
    (pairedBoundary outer inner reduced).boundary = outer := by
  unfold pairedBoundary
  rfl

/-- Declared cancellation retains exactly the original inner word as its signed internal representatives. -/
theorem pairedBoundary_internalEdges (outer inner : List (OrientedEdge vertexCount))
    (reduced : outer.Pairwise (fun first last => first ≠ last.reverse)) :
    (pairedBoundary outer inner reduced).internalEdges = inner := by
  unfold pairedBoundary
  rfl

end Purelib.Topology.Mesh.EdgeCancellation
