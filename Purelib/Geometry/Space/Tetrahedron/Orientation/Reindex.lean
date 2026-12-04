module

public import Purelib.Data.Fin.Bijection.Basic
public import Purelib.Geometry.Space.Tetrahedron.Orientation
import Purelib.Data.Fin.Bijection.Factorization
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Determinants under tetrahedron relabeling

An original finite bijection expresses the change of order by its checked
transposition history. A swap negates the orientation when the two
indices differ. The squared determinant therefore survives the actual
reindexing used to group the vertex signs.
-/

namespace Purelib.Geometry.Space.Tetrahedron

open Purelib.Data.Fin (Bijection)
open Purelib.Data.Fin.Bijection.Factorization (action swaps indices action_swaps_indices)
open Purelib.Data.Fin.Bijection.Transposition (swapIndices)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

/-- A transposition of tetrahedral vertices preserves or negates the original determinant. -/
private theorem orientationDeterminant_swap (vertices : Fin 4 → Vector3 Rational) (left right : Fin 4) :
    orientationDeterminant (fun index => vertices (swapIndices left right index)) =
      if left = right then orientationDeterminant vertices else -orientationDeterminant vertices := by
  have casesFour : ∀ index : Fin 4, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 := by decide +kernel
  let a := vertices 0
  let b := vertices 1
  let c := vertices 2
  let d := vertices 3
  rcases casesFour left with rfl | rfl | rfl | rfl
  all_goals rcases casesFour right with rfl | rfl | rfl | rfl
  all_goals
    first
    | rfl
    | first
      | change referenceDeterminant b a c d = -referenceDeterminant a b c d
      | change referenceDeterminant c b a d = -referenceDeterminant a b c d
      | change referenceDeterminant d b c a = -referenceDeterminant a b c d
      | change referenceDeterminant a c b d = -referenceDeterminant a b c d
      | change referenceDeterminant a d c b = -referenceDeterminant a b c d
      | change referenceDeterminant a b d c = -referenceDeterminant a b c d
      unfold referenceDeterminant Vector3.determinant Vector3.displacement
      ring1

/-- A finite transposition history leaves the squared tetrahedral determinant unchanged. -/
private theorem orientationDeterminant_sq_action (vertices : Fin 4 → Vector3 Rational)
    (history : List (Fin 4 × Fin 4)) :
    orientationDeterminant (fun index => vertices (action history index)) ^ 2 =
      orientationDeterminant vertices ^ 2 := by
  induction history generalizing vertices with
  | nil => rfl
  | cons pair rest previous =>
    let exchanged := fun index => vertices (swapIndices pair.1 pair.2 index)
    change orientationDeterminant (fun index => exchanged (action rest index)) ^ 2 = _
    rewrite [previous exchanged, orientationDeterminant_swap]
    split
    · rfl
    · ring1

/-- The tetrahedral determinant preserves its squared value under any retained finite vertex reindexing. -/
public theorem orientationDeterminant_sq_reindex (vertices : Fin 4 → Vector3 Rational) (order : Bijection 4 4) :
    orientationDeterminant (fun index => vertices (order.forward index)) ^ 2 =
      orientationDeterminant vertices ^ 2 := by
  let history := swaps (indices 4) order.reverse
  have reindex (index : Fin 4) : action history index = order.forward index := by
    have other := (order.reverse_forward (order.forward index)).trans (order.backward_forward index)
    exact (action_swaps_indices order.reverse index).trans
      (order.reverse.forward_injective ((order.reverse.forward_backward index).trans other.symm))
  have preserved := orientationDeterminant_sq_action vertices history
  unfold orientationDeterminant at preserved ⊢
  dsimp only at preserved ⊢
  rewrite [reindex 0, reindex 1, reindex 2, reindex 3] at preserved
  exact preserved

/-- Reordering the same original tetrahedron preserves nondegeneracy. -/
public theorem orientationDeterminant_reindex_ne_zero (vertices : Fin 4 → Vector3 Rational)
    (order : Bijection 4 4) (nonzero : orientationDeterminant vertices ≠ 0) :
    orientationDeterminant (fun index => vertices (order.forward index)) ≠ 0 := by
  intro zero
  have squared := orientationDeterminant_sq_reindex vertices order
  rewrite [zero] at squared
  have zeroSquare : orientationDeterminant vertices ^ 2 = 0 :=
    squared.symm.trans (by decide +kernel : (0 : Rational) ^ 2 = 0)
  exact nonzero ((Arithmetic.sq_eq_zero_direct (orientationDeterminant vertices)).mp zeroSquare)

end Purelib.Geometry.Space.Tetrahedron
