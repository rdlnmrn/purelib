module

public import Purelib.Topology.Chain.PathBoundary
import Purelib.Data.List.Nodup
import Purelib.Data.List.Membership

/-! Exact path endpoints identify the original source and target vertex
words. Closing a path rotates those words and preserves source uniqueness.
-/

public section

namespace Purelib.Topology.Chain.PathBoundary.PathEndpoints

open Purelib.Data.List

variable {Vertex EdgeLabel : Type} {edgeStart edgeFinish : EdgeLabel → Vertex}

/-- The original path's initial vertex followed by its targets is its sources followed by the final vertex. -/
theorem vertex_word {edges : List EdgeLabel} {start finish : Vertex}
    (path : PathEndpoints edgeStart edgeFinish edges start finish) :
    start :: edges.map edgeFinish = edges.map edgeStart ++ [finish] := by
  induction path with
  | nil => rfl
  | @cons edge remaining finish tail ih => exact congrArg (List.cons (edgeStart edge)) ih

/-- A closed finite path with distinct original source vertices has distinct original target vertices.

The target word rotates the same source word by one occurrence. The
original head's absence from the unchanged source tail supplies the
cross-list inequality for that rotation.
-/
theorem targets_nodup {edges : List EdgeLabel} {anchor : Vertex}
    (closed : PathEndpoints edgeStart edgeFinish edges anchor anchor)
    (simple : (edges.map edgeStart).Nodup) : (edges.map edgeFinish).Nodup := by
  cases closed with
  | nil => exact .nil
  | @cons edge remaining anchor tail =>
      have words := tail.vertex_word
      have parts := List.pairwise_cons.mp simple
      apply (congrArg (fun vertices : List Vertex => vertices.Nodup) words).mpr
      apply Nodup.nodup_append parts.2 (Nodup.nodup_singleton _) ?_
      intro first firstMember last lastMember equal
      exact parts.1 first firstMember (equal.trans (Membership.mem_singleton.mp lastMember)).symm

/-- The same exact edge word and initial vertex determine the same final vertex.

Structural induction removes the same first edge from both endpoint
certificates. The empty word retains its supplied initial vertex.
-/
private theorem finish_eq {edges : List EdgeLabel} {start first last : Vertex}
    (left : PathEndpoints edgeStart edgeFinish edges start first)
    (right : PathEndpoints edgeStart edgeFinish edges start last) : first = last := by
  induction left generalizing last with
  | nil => exact right.nil_eq
  | cons _tail previous => exact previous right.cons_tail

/-- Every endpoint certificate of the same closed edge word has equal endpoints.

The empty word gives equality directly. For a nonempty word, its original
first edge fixes both initial vertices and its shared retained tail fixes
both final vertices. No closing certificate is supplied independently of
that same original word.
-/
theorem closed_endpoints {edges : List EdgeLabel} {anchor start finish : Vertex}
    (closed : PathEndpoints edgeStart edgeFinish edges anchor anchor)
    (path : PathEndpoints edgeStart edgeFinish edges start finish) : start = finish := by
  cases edges with
  | nil => exact path.nil_eq
  | cons _edge _remaining =>
      have sameStart : start = anchor := path.cons_start.trans closed.cons_start.symm
      have sameFinish : anchor = finish := closed.cons_tail.finish_eq path.cons_tail
      exact sameStart.trans sameFinish

end Purelib.Topology.Chain.PathBoundary.PathEndpoints
