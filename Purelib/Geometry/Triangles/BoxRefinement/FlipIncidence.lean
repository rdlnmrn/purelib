module

public import Purelib.Geometry.Triangles.BoxRefinement
import Purelib.Data.List.Permutation

/-! # Directed edge occurrences of a local flip -/

public section

namespace Purelib.Geometry.Triangles.BoxRefinement

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- The three directed edge occurrences in the given face order. -/
@[expose] def directedEdges (face : CoordinateTriangle) : List (Canonical × Canonical) :=
  [(face.first, face.second), (face.second, face.third), (face.third, face.first)]

/-- Flatten the directed edges of every original face occurrence in order. -/
@[expose] def faceEdges : List CoordinateTriangle → List (Canonical × Canonical)
  | [] => []
  | face :: rest => directedEdges face ++ faceEdges rest

private theorem faceEdges_append (left right : List CoordinateTriangle) :
    faceEdges (left ++ right) = faceEdges left ++ faceEdges right := by
  induction left with
  | nil => rfl
  | cons head tail ih =>
    change directedEdges head ++ faceEdges (tail ++ right) =
      (directedEdges head ++ faceEdges tail) ++ faceEdges right
    rw [ih, List.append_assoc]

private theorem cyclic_edges {face : CoordinateTriangle} {a b c : Canonical}
    (cycle : CyclicFace face a b c) :
    List.Perm (directedEdges face) [(a, b), (b, c), (c, a)] := by
  rcases cycle with same | same | same
  · cases same
    exact Permutation.refl _
  · cases same
    exact Permutation.move_head (a, b) [(b, c), (c, a)] [] |>.symm
  · cases same
    exact Permutation.move_head (c, a) [(a, b), (b, c)] []

private theorem gather {α : Type} (x y z u v w p q : α) (middle suffix : List α) :
    List.Perm ([x, y, z] ++ middle ++ [u, v, w] ++ suffix ++ [p, q])
      (middle ++ suffix ++ [x, y, z, u, v, w, p, q]) := by
  have first := Permutation.append_swap [x, y, z] middle ([u, v, w] ++ suffix ++ [p, q])
  have second := Permutation.append_left middle
    (Permutation.append_swap [x, y, z, u, v, w] suffix [p, q])
  simp only [List.append_assoc, List.cons_append, List.nil_append] at first second ⊢
  exact first.trans second

private theorem flip_eight {α : Type} (a b c d e f g h : α) :
    List.Perm [a, b, c, d, e, f, g, h] [b, g, f, c, e, h, a, d] := by
  apply List.Perm.trans (.swap b a _)
  apply List.Perm.cons b
  apply List.Perm.trans (Permutation.symm (Permutation.move_head g [a, c, d, e, f] [h]))
  apply List.Perm.cons g
  apply List.Perm.trans (Permutation.symm (Permutation.move_head f [a, c, d, e] [h]))
  apply List.Perm.cons f
  apply List.Perm.trans (.swap c a _)
  apply List.Perm.cons c
  apply List.Perm.trans (Permutation.symm (Permutation.move_head e [a, d] [h]))
  apply List.Perm.cons e
  apply List.Perm.trans (Permutation.symm (Permutation.move_head h [a, d] []))
  exact List.Perm.cons h (Permutation.refl _)

/-- The exact face list produced by replaying the retained pair's flip. -/
@[expose] def EdgePair.flippedFaces {first last : Canonical} {faces : List CoordinateTriangle}
    (pair : EdgePair first last faces) : List CoordinateTriangle :=
  pair.left.before ++ ⟨first, pair.left.opposite, pair.right.opposite⟩ ::
    (pair.right.before ++ ⟨pair.left.opposite, last, pair.right.opposite⟩ :: pair.right.after)

/-- Flipping preserves every directed edge occurrence after exchanging the diagonals.

The input and output include their literal prefix, intervening faces and suffix.
Both orientations of each diagonal occur, even when coordinates coincide.
-/
theorem EdgePair.flip_edges {first last : Canonical} {faces : List CoordinateTriangle}
    (pair : EdgePair first last faces) :
    List.Perm (faceEdges faces ++ [(pair.left.opposite, pair.right.opposite),
        (pair.right.opposite, pair.left.opposite)])
      (faceEdges pair.flippedFaces ++ [(last, first), (first, last)]) := by
  have split : faces = pair.left.before ++ pair.left.face ::
      (pair.right.before ++ pair.right.face :: pair.right.after) :=
    pair.left.split_eq.trans (congrArg (fun tail => pair.left.before ++ pair.left.face :: tail)
      pair.right.split_eq)
  have edgesSplit := congrArg faceEdges split
  rw [edgesSplit]
  simp only [faceEdges_append, faceEdges, EdgePair.flippedFaces, List.append_assoc]
  have localOrder : List.Perm
      (directedEdges pair.left.face ++ faceEdges pair.right.before ++
        directedEdges pair.right.face ++ faceEdges pair.right.after ++
          [(pair.left.opposite, pair.right.opposite), (pair.right.opposite, pair.left.opposite)])
      ([(first, pair.left.opposite), (pair.left.opposite, pair.right.opposite),
          (pair.right.opposite, first)] ++ faceEdges pair.right.before ++
        [(pair.left.opposite, last), (last, pair.right.opposite), (pair.right.opposite, pair.left.opposite)] ++
        faceEdges pair.right.after ++ [(last, first), (first, last)]) := by
    have left := cyclic_edges pair.left.cycle
    have right := cyclic_edges pair.right.cycle
    have rearrange := flip_eight (last, first) (first, pair.left.opposite)
      (pair.left.opposite, last) (first, last) (last, pair.right.opposite)
      (pair.right.opposite, first) (pair.left.opposite, pair.right.opposite)
      (pair.right.opposite, pair.left.opposite)
    let extra := [(pair.left.opposite, pair.right.opposite), (pair.right.opposite, pair.left.opposite)]
    have changed := Permutation.append_right
      (faceEdges pair.right.before ++ directedEdges pair.right.face ++ faceEdges pair.right.after ++ extra) left
    have changedRight := Permutation.append_left (faceEdges pair.right.before)
      (Permutation.append_right (faceEdges pair.right.after ++ extra) right)
    have changed' : List.Perm
        (directedEdges pair.left.face ++ faceEdges pair.right.before ++ directedEdges pair.right.face ++
          faceEdges pair.right.after ++ extra)
        ([(last, first), (first, pair.left.opposite), (pair.left.opposite, last)] ++
          faceEdges pair.right.before ++ directedEdges pair.right.face ++ faceEdges pair.right.after ++ extra) := by
      simpa only [List.append_assoc] using changed
    have changedRight' : List.Perm
        ([(last, first), (first, pair.left.opposite), (pair.left.opposite, last)] ++
          faceEdges pair.right.before ++ directedEdges pair.right.face ++ faceEdges pair.right.after ++ extra)
        ([(last, first), (first, pair.left.opposite), (pair.left.opposite, last)] ++
          faceEdges pair.right.before ++ [(first, last), (last, pair.right.opposite),
            (pair.right.opposite, first)] ++ faceEdges pair.right.after ++ extra) := by
      simpa only [List.append_assoc] using Permutation.append_left
        [(last, first), (first, pair.left.opposite), (pair.left.opposite, last)] changedRight
    have gathered := gather (last, first) (first, pair.left.opposite) (pair.left.opposite, last)
      (first, last) (last, pair.right.opposite) (pair.right.opposite, first)
      (pair.left.opposite, pair.right.opposite) (pair.right.opposite, pair.left.opposite)
      (faceEdges pair.right.before) (faceEdges pair.right.after)
    have regrouped := Permutation.append_left (faceEdges pair.right.before ++ faceEdges pair.right.after) rearrange
    have finalGather := gather (first, pair.left.opposite) (pair.left.opposite, pair.right.opposite)
      (pair.right.opposite, first) (pair.left.opposite, last) (last, pair.right.opposite)
      (pair.right.opposite, pair.left.opposite) (last, first) (first, last)
      (faceEdges pair.right.before) (faceEdges pair.right.after)
    exact changed'.trans (changedRight'.trans (gathered.trans (regrouped.trans (Permutation.symm finalGather))))

  simpa only [List.append_assoc, directedEdges] using Permutation.append_left (faceEdges pair.left.before) localOrder

/-- Sum a supplied natural weight over the directed edge occurrences in order. -/
@[expose] def edgeWeight (weight : Canonical → Canonical → Nat) : List (Canonical × Canonical) → Nat
  | [] => 0
  | edge :: rest => weight edge.1 edge.2 + edgeWeight weight rest

private theorem edgeWeight_append (weight : Canonical → Canonical → Nat)
    (left right : List (Canonical × Canonical)) :
    edgeWeight weight (left ++ right) = edgeWeight weight left + edgeWeight weight right := by
  induction left with
  | nil => exact (Nat.zero_add _).symm
  | cons head tail ih =>
    change weight head.1 head.2 + edgeWeight weight (tail ++ right) =
      (weight head.1 head.2 + edgeWeight weight tail) + edgeWeight weight right
    rw [ih, Nat.add_assoc]

private theorem edgeWeight_perm (weight : Canonical → Canonical → Nat)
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

/-- A symmetric edge weight balances the removed and replacement diagonals.

The sums count the actual directed occurrences, including duplicates. The
caller supplies symmetry; no crossing classifier or decrease is assumed.
-/
theorem EdgePair.flip_edgeWeight {first last : Canonical} {faces : List CoordinateTriangle}
    (pair : EdgePair first last faces) (weight : Canonical → Canonical → Nat)
    (symmetric : ∀ a b, weight a b = weight b a) :
    edgeWeight weight (faceEdges faces) +
        (weight pair.left.opposite pair.right.opposite + weight pair.left.opposite pair.right.opposite) =
      edgeWeight weight (faceEdges pair.flippedFaces) + (weight first last + weight first last) := by
  have same := edgeWeight_perm weight pair.flip_edges
  simpa only [edgeWeight_append, edgeWeight, Nat.add_zero, symmetric pair.right.opposite pair.left.opposite,
    symmetric last first] using same

/-- Replay a ready progress check together with its exact directed-edge permutation.

The refinement is the actual retained `ProgressCheck.refine` result on the
original input, and the certificate counts all face occurrences in its output.
-/
def RecoveryCandidate.ProgressCheck.refineWithEdges
    {faces : List CoordinateTriangle} {targetFirst targetLast : Canonical}
    {candidate : RecoveryCandidate faces targetFirst targetLast} {prepared : candidate.ProgressPreparation}
    (checked : candidate.ProgressCheck prepared) (ready : checked.Ready)
    {original : CoordinateTriangle} (previous : Refinement original faces) :
    Refinement original candidate.pair.flippedFaces ×
      PLift (List.Perm (faceEdges faces ++ [(candidate.pair.left.opposite, candidate.pair.right.opposite),
          (candidate.pair.right.opposite, candidate.pair.left.opposite)])
        (faceEdges candidate.pair.flippedFaces ++ [(candidate.last, candidate.first),
          (candidate.first, candidate.last)])) :=
  ⟨checked.refine ready previous, ⟨candidate.pair.flip_edges⟩⟩

/-- The refinement in the paired result is the original ready progress replay. -/
theorem RecoveryCandidate.ProgressCheck.refineWithEdges_refinement
    {faces : List CoordinateTriangle} {targetFirst targetLast : Canonical}
    {candidate : RecoveryCandidate faces targetFirst targetLast} {prepared : candidate.ProgressPreparation}
    (checked : candidate.ProgressCheck prepared) (ready : checked.Ready)
    {original : CoordinateTriangle} (previous : Refinement original faces) :
    (checked.refineWithEdges ready previous).1 = checked.refine ready previous := (rfl)

end Purelib.Geometry.Triangles.BoxRefinement
