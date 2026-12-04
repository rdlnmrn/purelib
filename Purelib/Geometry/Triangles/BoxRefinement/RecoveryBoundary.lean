module

public import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIteration
-- The balance follows the exact terminal readback defined by RecoveryIteration.
import Purelib.Tactic.QuotientFreeOmega

/-! # Edge multiplicities along retained recovery iterations

The ordered exchange lists follow the actual selected flips, including the final
recovered flip. They do not rerun candidate selection or infer edge positions.
-/

public section

namespace Purelib.Geometry.Triangles.BoxRefinement

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- The face list retained by a terminal result, including inconclusive results. -/
@[expose] def RecoveryIteration.Terminal.faces {original : CoordinateTriangle} {first last : Canonical}
    (terminal : RecoveryIteration.Terminal original first last) : List CoordinateTriangle :=
  match terminal with
  | .zero faces _ _ | .exhausted faces _ _ _ _ | .recovered faces _ _ _ => faces

/-- The ordered directed replacement diagonals of the flips retained by a run. -/
@[expose] def RecoveryIteration.insertedEdges {original : CoordinateTriangle} {first last : Canonical}
    {faces : List CoordinateTriangle} {previous : Refinement original faces}
    (run : RecoveryIteration original first last faces previous) : List (Canonical × Canonical) :=
  match run with
  | .zero _ _ | .exhausted _ _ _ _ => []
  | .recovered _ selection _ _ _ =>
    [(selection.selected.candidate.pair.left.opposite, selection.selected.candidate.pair.right.opposite),
     (selection.selected.candidate.pair.right.opposite, selection.selected.candidate.pair.left.opposite)]
  | .clear _ selection _ _ _ next =>
    (selection.selected.candidate.pair.left.opposite, selection.selected.candidate.pair.right.opposite) ::
    (selection.selected.candidate.pair.right.opposite, selection.selected.candidate.pair.left.opposite) ::
    next.insertedEdges

/-- The ordered directed original diagonals removed by the flips retained by a run. -/
@[expose] def RecoveryIteration.removedEdges {original : CoordinateTriangle} {first last : Canonical}
    {faces : List CoordinateTriangle} {previous : Refinement original faces}
    (run : RecoveryIteration original first last faces previous) : List (Canonical × Canonical) :=
  match run with
  | .zero _ _ | .exhausted _ _ _ _ => []
  | .recovered _ selection _ _ _ =>
    [(selection.selected.candidate.last, selection.selected.candidate.first),
     (selection.selected.candidate.first, selection.selected.candidate.last)]
  | .clear _ selection _ _ _ next =>
    (selection.selected.candidate.last, selection.selected.candidate.first) ::
    (selection.selected.candidate.first, selection.selected.candidate.last) :: next.removedEdges

private theorem weight_append (weight : Canonical → Canonical → Nat)
    (left right : List (Canonical × Canonical)) :
    edgeWeight weight (left ++ right) = edgeWeight weight left + edgeWeight weight right := by
  induction left with
  | nil => exact (Nat.zero_add _).symm
  | cons head tail ih =>
    change weight head.1 head.2 + edgeWeight weight (tail ++ right) =
      (weight head.1 head.2 + edgeWeight weight tail) + edgeWeight weight right
    rw [ih, Nat.add_assoc]

private theorem weight_perm (weight : Canonical → Canonical → Nat)
    {left right : List (Canonical × Canonical)} (ordering : List.Perm left right) :
    edgeWeight weight left = edgeWeight weight right := by
  induction ordering with
  | nil => rfl
  | cons head tail ih => exact congrArg (weight head.1 head.2 + ·) ih
  | swap first second tail =>
    change weight second.1 second.2 + (weight first.1 first.2 + edgeWeight weight tail) =
      weight first.1 first.2 + (weight second.1 second.2 + edgeWeight weight tail)
    rw [← Nat.add_assoc, ← Nat.add_assoc, Nat.add_comm (weight second.1 second.2)]
  | trans first second ihFirst ihSecond => exact ihFirst.trans ihSecond

/-- Every directed weight balances the original and terminal occurrences against both exchanged diagonals.

The two lists follow the selected clear steps and include a recovered final
flip. The terminal and its refinement are those of the original iteration;
zero and exhaustion contribute no additional flip.
-/
theorem RecoveryIteration.edgeWeight_balance {original : CoordinateTriangle} {first last : Canonical}
    {faces : List CoordinateTriangle} {previous : Refinement original faces}
    (run : RecoveryIteration original first last faces previous) (weight : Canonical → Canonical → Nat) :
    edgeWeight weight (faceEdges faces) + edgeWeight weight run.insertedEdges =
      edgeWeight weight (faceEdges run.terminal.faces) + edgeWeight weight run.removedEdges := by
  induction run with
  | zero previous count => rfl
  | exhausted previous attempts originals unready => rfl
  | recovered previous selection oldReady same decision =>
    have h := weight_perm weight selection.selected.candidate.pair.flip_edges
    simpa only [weight_append, RecoveryIteration.insertedEdges, RecoveryIteration.removedEdges,
      RecoveryIteration.terminal, RecoveryIteration.Terminal.faces] using h
  | clear previous selection oldReady reject decision next ih =>
    have h := weight_perm weight selection.selected.candidate.pair.flip_edges
    rw [weight_append, weight_append] at h
    change edgeWeight weight (faceEdges _) +
      (weight _ _ + (weight _ _ + edgeWeight weight next.insertedEdges)) =
      edgeWeight weight (faceEdges next.terminal.faces) +
      (weight _ _ + (weight _ _ + edgeWeight weight next.removedEdges))
    change edgeWeight weight (faceEdges _) + (weight _ _ + (weight _ _ + 0)) =
      edgeWeight weight (faceEdges _) + (weight _ _ + (weight _ _ + 0)) at h
    omega0

/-- Count occurrences of one directed coordinate edge in the supplied ordered list. -/
@[expose] def edgeMultiplicity (edge : Canonical × Canonical)
    (edges : List (Canonical × Canonical)) : Nat :=
  edgeWeight (fun a b => if (a, b) = edge then 1 else 0) edges

/-- The actual directed edge multiplicity obeys the complete exchange balance. -/
theorem RecoveryIteration.multiplicity_balance {original : CoordinateTriangle} {first last : Canonical}
    {faces : List CoordinateTriangle} {previous : Refinement original faces}
    (run : RecoveryIteration original first last faces previous) (edge : Canonical × Canonical) :
    edgeMultiplicity edge (faceEdges faces) + edgeMultiplicity edge run.insertedEdges =
      edgeMultiplicity edge (faceEdges run.terminal.faces) + edgeMultiplicity edge run.removedEdges :=
  run.edgeWeight_balance _

private theorem multiplicity_absent (edge : Canonical × Canonical)
    (edges : List (Canonical × Canonical)) (absent : edge ∉ edges) :
    edgeMultiplicity edge edges = 0 := by
  induction edges with
  | nil => rfl
  | cons head tail ih =>
    have different : head ≠ edge := by
      intro same
      apply absent
      cases same
      exact List.mem_cons_self
    have rest : edge ∉ tail := by
      intro member
      exact absent (List.mem_cons_of_mem _ member)
    change (if head = edge then 1 else 0) + edgeMultiplicity edge tail = 0
    rw [ite_eq_right different, ih rest]

/-- A directed edge keeps its exact count when neither exchanged diagonal contains it.

Both orientations of every inserted and removed diagonal are present in the
respective lists, so the two exclusions are evidence about the actual flips.
-/
theorem RecoveryIteration.multiplicity_preserved {original : CoordinateTriangle} {first last : Canonical}
    {faces : List CoordinateTriangle} {previous : Refinement original faces}
    (run : RecoveryIteration original first last faces previous) (edge : Canonical × Canonical)
    (notInserted : edge ∉ run.insertedEdges) (notRemoved : edge ∉ run.removedEdges) :
    edgeMultiplicity edge (faceEdges faces) = edgeMultiplicity edge (faceEdges run.terminal.faces) := by
  have h := run.multiplicity_balance edge
  rw [multiplicity_absent edge _ notInserted, multiplicity_absent edge _ notRemoved,
    Nat.add_zero, Nat.add_zero] at h
  exact h

end Purelib.Geometry.Triangles.BoxRefinement
