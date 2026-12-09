module

public import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Mesh.EdgeCancellation
import Purelib.Data.List.Append
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Reverse
import Purelib.Data.List.Map

/-! Reversing an occurrence word preserves every original adjacent-swap
certificate. Reversing each edge as well gives its opposite boundary word. -/

namespace Purelib.Topology.Polygon.Stokes.EdgeReordering

open Purelib.Data.List
open Purelib.Topology.Mesh

variable {count : Nat} {first last : List (OrientedEdge count)}

/-- Reversing both original words preserves their complete occurrence reordering. -/
private theorem reverse_word (ordering : Stokes.EdgeReordering first last) :
    Stokes.EdgeReordering first.reverse last.reverse := by
  induction ordering with
  | nil => exact .nil
  | cons head tail previous =>
      rewrite [Reverse.reverse_cons, Reverse.reverse_cons]
      exact EdgeCancellation.EdgeReordering.append_right previous [head]
  | swap left right tail =>
      rewrite [Reverse.reverse_cons, Reverse.reverse_cons, Reverse.reverse_cons, Reverse.reverse_cons]
      simpa only [-eq_self, -iff_self, Append.append_assoc, List.cons_append, List.nil_append] using
        EdgeCancellation.EdgeReordering.append_left tail.reverse (Stokes.EdgeReordering.swap right left [])
  | trans left right firstProof lastProof => exact firstProof.trans lastProof

/-- Reversing every edge preserves the same original occurrence reordering. -/
private theorem reverse_edges (ordering : Stokes.EdgeReordering first last) :
    Stokes.EdgeReordering (first.map OrientedEdge.reverse) (last.map OrientedEdge.reverse) := by
  induction ordering with
  | nil => exact .nil
  | cons head tail previous => exact .cons head.reverse previous
  | swap left right tail => exact .swap left.reverse right.reverse _
  | trans left right firstProof lastProof => exact firstProof.trans lastProof

/-- Opposite boundary words retain the same complete original occurrence reordering.

Both the full word order and each signed edge are reversed. Every original
occurrence and its multiplicity survive, including repeated edge readings.
-/
public theorem opposite (ordering : Stokes.EdgeReordering first last) :
    Stokes.EdgeReordering (first.reverse.map OrientedEdge.reverse)
      (last.reverse.map OrientedEdge.reverse) :=
  reverse_edges (reverse_word ordering)

/-- Opposite words in original family order reorder to the opposite of the complete original flattened word.

Only complete word blocks cross each other. Each displayed opposite
block retains its internal order, and adjacent swaps preserve all edge
occurrences and multiplicities, including empty or repeated blocks.
-/
public theorem opposite_family {familyCount : Nat}
    (words : Fin familyCount → List (OrientedEdge count)) :
    Stokes.EdgeReordering
      (List.ofFn (fun family => (words family).reverse.map OrientedEdge.reverse)).flatten
      ((List.ofFn words).flatten.reverse.map OrientedEdge.reverse) := by
  induction familyCount with
  | zero => exact .nil
  | succ familyCount previous =>
      rewrite [OfFn.Basic.ofFn_succ, List.flatten_cons, OfFn.Basic.ofFn_succ, List.flatten_cons,
        Reverse.reverse_append, Map.map_append]
      let headWord := (words 0).reverse.map OrientedEdge.reverse
      let tailWord := (List.ofFn (fun index : Fin familyCount => words index.succ)).flatten.reverse.map
        OrientedEdge.reverse
      have retained := EdgeCancellation.EdgeReordering.append_left headWord
        (previous (fun index => words index.succ))
      have swapped : Stokes.EdgeReordering (headWord ++ tailWord) (tailWord ++ headWord) := by
        simpa only [-eq_self, -iff_self, Append.append_nil] using
          EdgeCancellation.EdgeReordering.append_swap headWord tailWord []
      exact retained.trans swapped

end Purelib.Topology.Polygon.Stokes.EdgeReordering
