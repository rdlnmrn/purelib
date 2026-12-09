module

public import Purelib.Geometry.Rational.Polygon.Chain
public import Purelib.Topology.Chain.PathBoundary

/-! Original polygonal vertices determine their actual ordered directed
edges. Concatenation retains the shared terminal point and every original
edge occurrence, including stationary steps and repeated vertices.
-/

public section

namespace Purelib.Geometry.Rational.Polygon.Chain

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)

/-- Read the ordered directed edges of the same polygonal chain from its original start and target vertices. -/
@[expose] def edges : Canonical → List Canonical → List (Canonical × Canonical)
  | _, [] => []
  | first, next :: remaining => (first, next) :: edges next remaining

/-- The directed edge spine has exactly one original occurrence per retained target vertex. -/
theorem edges_length (first : Canonical) (vertices : List Canonical) :
    (edges first vertices).length = vertices.length := by
  induction vertices generalizing first with
  | nil => rfl
  | cons next remaining ih => exact congrArg Nat.succ (ih next)

/-- The same directed edge spine follows an exact path from the original start to its actual terminal vertex. -/
theorem edges_endpoints (first : Canonical) (vertices : List Canonical) :
    PathEndpoints Prod.fst Prod.snd (edges first vertices) first (terminal first vertices) := by
  induction vertices generalizing first with
  | nil => exact .nil _
  | cons next remaining ih => exact .cons (ih next)

/-- The target word of an exact original edge path recovers that same complete edge spine. -/
theorem edges_of_path {word : List (Canonical × Canonical)} {first last : Canonical}
    (path : PathEndpoints Prod.fst Prod.snd word first last) : edges first (word.map Prod.snd) = word := by
  induction path with
  | nil => rfl
  | cons tail previous => exact congrArg (List.cons _) previous

/-- Reading the target word of an exact original edge path retains its same final vertex. -/
theorem terminal_of_path {word : List (Canonical × Canonical)} {first last : Canonical}
    (path : PathEndpoints Prod.fst Prod.snd word first last) : terminal first (word.map Prod.snd) = last := by
  induction path with
  | nil => rfl
  | cons tail previous => exact previous

/-- Concatenating polygonal chains retains both original edge words at their same actual shared endpoint. -/
theorem edges_append (first : Canonical) (vertices remaining : List Canonical) :
    edges first (vertices ++ remaining) = edges first vertices ++ edges (terminal first vertices) remaining := by
  induction vertices generalizing first with
  | nil => rfl
  | cons next rest ih => exact congrArg (List.cons (first, next)) (ih next)

/-- Mapping every retained vertex preserves the same terminal reading.

The map follows the original target spine without deleting repeated or
stationary entries. No injectivity or geometric assumption is needed.
-/
theorem terminal_map (read : Canonical → Canonical) :
    ∀ (first : Canonical) (vertices : List Canonical),
      terminal (read first) (vertices.map read) = read (terminal first vertices)
  | _, [] => rfl
  | _, next :: remaining => terminal_map read next remaining

/-- Mapping a chain maps both endpoints of every original directed edge occurrence.

The structural recursion retains the complete original occurrence order,
including adjacent equal vertices and repeated directed edges.
-/
theorem edges_map (read : Canonical → Canonical) :
    ∀ (first : Canonical) (vertices : List Canonical),
      edges (read first) (vertices.map read) =
        (edges first vertices).map (fun edge => (read edge.1, read edge.2))
  | _, [] => rfl
  | first, next :: remaining =>
      congrArg (List.cons (read first, read next)) (edges_map read next remaining)

end Purelib.Geometry.Rational.Polygon.Chain
