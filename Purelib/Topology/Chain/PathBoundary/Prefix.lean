module

public import Purelib.Topology.Chain.PathBoundary

/-! Bounded occurrences cut an exact finite path immediately before or
after the same retained edge, preserving its original first vertex. -/

namespace Purelib.Topology.Chain.PathBoundary.PathEndpoints

universe u v

variable {Vertex : Type u} {EdgeLabel : Type v} {edgeStart edgeFinish : EdgeLabel → Vertex}

/-- The strict prefix at a bounded occurrence ends at that same edge's original source.

Structural recursion removes only preceding original edges. The retained
path supplies each intervening join and the original initial vertex.
-/
public theorem take_before {edges : List EdgeLabel} {first last : Vertex}
    (path : PathEndpoints edgeStart edgeFinish edges first last)
    (index : Nat) (bound : index < edges.length) :
    PathEndpoints edgeStart edgeFinish (edges.take index) first (edgeStart (edges[index]'bound)) := by
  induction path generalizing index with
  | nil point => exact (Nat.not_lt_zero index bound).elim
  | cons tail retained =>
      cases index with
      | zero => exact .nil _
      | succ index => exact .cons (retained index (Nat.lt_of_succ_lt_succ bound))

/-- The prefix through a bounded occurrence ends at that same edge's original finish.

The same retained edge is included after its strict prefix. The original
path supplies every literal join, including the first occurrence case.
-/
public theorem take_through {edges : List EdgeLabel} {first last : Vertex}
    (path : PathEndpoints edgeStart edgeFinish edges first last)
    (index : Nat) (bound : index < edges.length) :
    PathEndpoints edgeStart edgeFinish (edges.take (index + 1)) first (edgeFinish (edges[index]'bound)) := by
  induction path generalizing index with
  | nil point => exact (Nat.not_lt_zero index bound).elim
  | cons tail retained =>
      cases index with
      | zero => exact .cons (.nil _)
      | succ index => exact .cons (retained index (Nat.lt_of_succ_lt_succ bound))

end Purelib.Topology.Chain.PathBoundary.PathEndpoints
