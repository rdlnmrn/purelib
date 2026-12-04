module

public import Purelib.Geometry.Triangles.BoxRefinement.RecoveryProtected
import Purelib.Tactic.QuotientFreeOmega

/-! # Survival of non-crossing edges in recovery

The exchange balance retains all occurrences, including repetitions and both
orientations. A protected edge can be inserted again but cannot be removed.
-/

public section

namespace Purelib.Geometry.Triangles.BoxRefinement

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

private theorem multiplicity_zero_of_absent (edge : Canonical × Canonical)
    (edges : List (Canonical × Canonical)) (absent : edge ∉ edges) :
    edgeMultiplicity edge edges = 0 := by
  induction edges with
  | nil => rfl
  | cons head tail ih =>
    have different : head ≠ edge := by
      intro same
      cases same
      exact absent List.mem_cons_self
    have rest : edge ∉ tail := fun member => absent (List.mem_cons_of_mem _ member)
    change (if head = edge then 1 else 0) + edgeMultiplicity edge tail = 0
    rw [ite_eq_right different, ih rest]

private theorem multiplicity_positive_of_mem (edge : Canonical × Canonical)
    (edges : List (Canonical × Canonical)) (member : edge ∈ edges) :
    0 < edgeMultiplicity edge edges := by
  induction edges with
  | nil => exact False.elim (List.not_mem_nil member)
  | cons head tail ih =>
    change (if head = edge then 1 else 0) + edgeMultiplicity edge tail > 0
    rcases Membership.mem_cons.mp member with same | rest
    · cases same
      rw [ite_eq_left rfl]
      exact Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0) (Nat.le_add_right 1 _)
    · have positive := ih rest
      omega0

private theorem mem_of_multiplicity_positive (edge : Canonical × Canonical)
    (edges : List (Canonical × Canonical)) (positive : 0 < edgeMultiplicity edge edges) :
    edge ∈ edges := by
  induction edges with
  | nil =>
    change 0 < 0 at positive
    exact False.elim (Nat.lt_irrefl 0 positive)
  | cons head tail ih =>
    by_cases same : head = edge
    · cases same
      exact List.mem_cons_self
    · have rest : 0 < edgeMultiplicity edge tail := by
        change 0 < (if head = edge then 1 else 0) + edgeMultiplicity edge tail at positive
        rw [ite_eq_right same, Nat.zero_add] at positive
        exact positive
      exact List.mem_cons_of_mem _ (ih rest)

/-- The terminal multiplicities equal the original counts plus the actual inserted counts.

Both directions use the original and terminal faces and the independent
insertion list of this run; no restriction on insertions is required.
-/
theorem RecoveryIteration.protected_multiplicity_balance {original : CoordinateTriangle}
    {first last : Canonical} {faces : List CoordinateTriangle}
    {previous : Refinement original faces}
    (run : RecoveryIteration original first last faces previous) (a b : Canonical)
    (clear : ¬ StrictEdgeCrossing first last a b) :
    edgeMultiplicity (a, b) (faceEdges faces) + edgeMultiplicity (a, b) run.insertedEdges =
      edgeMultiplicity (a, b) (faceEdges run.terminal.faces) ∧
    edgeMultiplicity (b, a) (faceEdges faces) + edgeMultiplicity (b, a) run.insertedEdges =
      edgeMultiplicity (b, a) (faceEdges run.terminal.faces) := by
  have absent := run.protected_not_removed a b clear
  constructor
  · have balance := run.multiplicity_balance (a, b)
    rw [multiplicity_zero_of_absent _ _ absent.1, Nat.add_zero] at balance
    exact balance
  · have balance := run.multiplicity_balance (b, a)
    rw [multiplicity_zero_of_absent _ _ absent.2, Nat.add_zero] at balance
    exact balance

/-- A non-crossing directed edge has no fewer terminal occurrences than original occurrences.

The balance retains the independent inserted count, which may be nonzero. The
terminal faces and both lists are read from this actual retained iteration,
including its zero and exhausted outcomes.
-/
theorem RecoveryIteration.protected_multiplicity_le {original : CoordinateTriangle}
    {first last : Canonical} {faces : List CoordinateTriangle}
    {previous : Refinement original faces}
    (run : RecoveryIteration original first last faces previous) (a b : Canonical)
    (clear : ¬ StrictEdgeCrossing first last a b) :
    edgeMultiplicity (a, b) (faceEdges faces) ≤
      edgeMultiplicity (a, b) (faceEdges run.terminal.faces) ∧
    edgeMultiplicity (b, a) (faceEdges faces) ≤
      edgeMultiplicity (b, a) (faceEdges run.terminal.faces) := by
  have balances := run.protected_multiplicity_balance a b clear
  constructor
  · exact balances.1 ▸ Nat.le_add_right _ _
  · exact balances.2 ▸ Nat.le_add_right _ _

/-- Every original occurrence of a non-crossing directed edge remains represented at the terminal.

The two implications cover both orientations and do not require the edge to be
absent from the inserted list or its endpoints to be distinct.
-/
theorem RecoveryIteration.protected_mem {original : CoordinateTriangle}
    {first last : Canonical} {faces : List CoordinateTriangle}
    {previous : Refinement original faces}
    (run : RecoveryIteration original first last faces previous) (a b : Canonical)
    (clear : ¬ StrictEdgeCrossing first last a b) :
    ((a, b) ∈ faceEdges faces → (a, b) ∈ faceEdges run.terminal.faces) ∧
    ((b, a) ∈ faceEdges faces → (b, a) ∈ faceEdges run.terminal.faces) := by
  have counts := run.protected_multiplicity_le a b clear
  constructor <;> intro member
  · exact mem_of_multiplicity_positive _ _
      (Nat.lt_of_lt_of_le (multiplicity_positive_of_mem _ _ member) counts.1)
  · exact mem_of_multiplicity_positive _ _
      (Nat.lt_of_lt_of_le (multiplicity_positive_of_mem _ _ member) counts.2)

end Purelib.Geometry.Triangles.BoxRefinement
