module

public import Purelib.Geometry.Rational.Polygon.Chain.Edges
import Purelib.Geometry.Rational.Polygon.Chain
import Purelib.Data.Gaussian.Basic
import Purelib.Data.List.Reverse
import Purelib.Data.List.Map
import Purelib.Data.List.Append

/-! A reversed polygonal word keeps every original edge occurrence with
opposite direction and order. The executable operation reverses the original
prefix in linear time, and its structural laws retain stationary steps.
-/

public section

namespace Purelib.Geometry.Rational.Polygon.Chain

open Purelib.Data
open Purelib.Data.List
open Purelib.Data.Gaussian.Basic (Canonical)

/-- Reverse the original chain's target vertices, omitting its terminal and retaining its original start. -/
@[expose] def reverseVertices (first : Canonical) (vertices : List Canonical) : List Canonical :=
  (first :: vertices).dropLast.reverse

/-- Reversing an empty chain has no target vertices. -/
theorem reverseVertices_nil (first : Canonical) : reverseVertices first [] = [] := rfl

/-- Reversing a retained first edge places its original source after the reversed tail. -/
theorem reverseVertices_cons (first next : Canonical) (remaining : List Canonical) :
    reverseVertices first (next :: remaining) = reverseVertices next remaining ++ [first] :=
  Reverse.reverse_cons first (next :: remaining).dropLast

/-- The actual reversed chain ends at its original starting point. -/
theorem terminal_reverseVertices (first : Canonical) (vertices : List Canonical) :
    terminal (terminal first vertices) (reverseVertices first vertices) = first := by
  cases vertices with
  | nil => rfl
  | cons next remaining =>
      rewrite [reverseVertices_cons, terminal_append_singleton]
      rfl

/-- Reversing the same polygonal chain retains its original number of edges. -/
theorem length_reverseVertices (first : Canonical) (vertices : List Canonical) :
    (reverseVertices first vertices).length = vertices.length := by
  induction vertices generalizing first with
  | nil => rfl
  | cons next remaining ih =>
      rewrite [reverseVertices_cons, Append.length_append, ih next]
      rfl

/-- Reversal retains the complete original edge word with every occurrence swapped and its order reversed.

The terminal starts the reversed word, and the original start is its final
target. Repeated vertices and stationary edges keep their multiplicities.
-/
theorem edges_reverseVertices (first : Canonical) (vertices : List Canonical) :
    edges (terminal first vertices) (reverseVertices first vertices) =
      (edges first vertices).reverse.map Prod.swap := by
  induction vertices generalizing first with
  | nil => rfl
  | cons next remaining ih =>
      have tail := ih next
      rewrite [reverseVertices_cons, terminal, edges_append, tail, terminal_reverseVertices]
      change (edges next remaining).reverse.map Prod.swap ++ [(next, first)] =
        ((first, next) :: edges next remaining).reverse.map Prod.swap
      rewrite [Reverse.reverse_cons, Map.map_append]
      rfl

end Purelib.Geometry.Rational.Polygon.Chain
