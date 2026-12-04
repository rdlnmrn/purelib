module

public import Purelib.Data.Fin.Bijection.Transposition
public import Purelib.Data.Fin

/-!
# Extending finite bijections by fixed indices

The original finite bijection acts on the left summand and fixes the retained
right summand. Pointwise laws preserve the original maps and their composition.
-/

public section

namespace Purelib.Data.Fin.Bijection

open Purelib.Data.Fin
open Purelib.Data.Fin.Bijection.Transposition (transposition swapIndices)

/-- Extend a finite bijection by fixing every index in a right summand.

Both original maps act on the left summand. The original inverse laws and
the finite-sum split certify inverse maps on the complete index type. -/
@[expose] def extendRight {count : Nat} (extra : Nat) (original : Bijection count count) :
    Bijection (count + extra) (count + extra) where
  forward := addCases (fun index => Fin.castAdd extra (original.forward index)) (Fin.natAdd count)
  backward := addCases (fun index => Fin.castAdd extra (original.backward index)) (Fin.natAdd count)
  backward_forward := by
    intro index
    rcases addCases_split index with ⟨left, rfl⟩ | ⟨right, rfl⟩
    · rw [addCases_left, addCases_left, original.backward_forward]
    · rw [addCases_right, addCases_right]
  forward_backward := by
    intro index
    rcases addCases_split index with ⟨left, rfl⟩ | ⟨right, rfl⟩
    · rw [addCases_left, addCases_left, original.forward_backward]
    · rw [addCases_right, addCases_right]

/-- The extended forward map applies the original map on the left summand. -/
theorem extendRight_forward_left {count : Nat} (extra : Nat) (original : Bijection count count)
    (index : Fin count) :
    (extendRight extra original).forward (Fin.castAdd extra index) = Fin.castAdd extra (original.forward index) := by
  unfold extendRight
  exact addCases_left (fun value : Fin count => Fin.castAdd extra (original.forward value))
    (Fin.natAdd count) index

/-- The extended forward map fixes every index of the right summand. -/
theorem extendRight_forward_right {count : Nat} (extra : Nat) (original : Bijection count count)
    (index : Fin extra) : (extendRight extra original).forward (Fin.natAdd count index) = Fin.natAdd count index := by
  unfold extendRight
  exact addCases_right (fun value : Fin count => Fin.castAdd extra (original.forward value))
    (Fin.natAdd count) index

/-- The extended backward map applies the original inverse on the left summand. -/
theorem extendRight_backward_left {count : Nat} (extra : Nat) (original : Bijection count count)
    (index : Fin count) :
    (extendRight extra original).backward (Fin.castAdd extra index) = Fin.castAdd extra (original.backward index) := by
  unfold extendRight
  exact addCases_left (fun value : Fin count => Fin.castAdd extra (original.backward value))
    (Fin.natAdd count) index

/-- The extended backward map fixes every index of the right summand. -/
theorem extendRight_backward_right {count : Nat} (extra : Nat) (original : Bijection count count)
    (index : Fin extra) : (extendRight extra original).backward (Fin.natAdd count index) = Fin.natAdd count index := by
  unfold extendRight
  exact addCases_right (fun value : Fin count => Fin.castAdd extra (original.backward value))
    (Fin.natAdd count) index

/-- Extending an identity gives the identity pointwise. -/
theorem extendRight_identity (count extra : Nat) :
    Bijection.Same (Bijection.identity (count + extra)) (extendRight extra (Bijection.identity count)) := by
  intro index
  rcases addCases_split index with ⟨left, rfl⟩ | ⟨right, rfl⟩
  · exact (extendRight_forward_left extra (Bijection.identity count) left).symm
  · exact (extendRight_forward_right extra (Bijection.identity count) right).symm

/-- Extending a composition agrees pointwise with composing the extensions. -/
theorem extendRight_comp {count : Nat} (extra : Nat) (left right : Bijection count count) :
    Bijection.Same (Bijection.comp (extendRight extra right) (extendRight extra left))
      (extendRight extra (Bijection.comp right left)) := by
  intro index
  rcases addCases_split index with ⟨value, rfl⟩ | ⟨value, rfl⟩
  · rw [Bijection.comp_forward, extendRight_forward_left, extendRight_forward_left, extendRight_forward_left,
      Bijection.comp_forward]
  · rw [Bijection.comp_forward, extendRight_forward_right, extendRight_forward_right, extendRight_forward_right]

/-- Extending an inverse agrees pointwise with reversing the extension. -/
theorem extendRight_reverse {count : Nat} (extra : Nat) (original : Bijection count count) :
    Bijection.Same (extendRight extra original).reverse (extendRight extra original.reverse) := by
  intro index
  rcases addCases_split index with ⟨value, rfl⟩ | ⟨value, rfl⟩
  · change (extendRight extra original).backward _ = _
    rw [extendRight_backward_left, extendRight_forward_left]
    rfl
  · change (extendRight extra original).backward _ = _
    rw [extendRight_backward_right, extendRight_forward_right]

/-- Extending pointwise equal bijections preserves their agreement. -/
theorem extendRight_same {count : Nat} (extra : Nat) {left right : Bijection count count}
    (same : Bijection.Same left right) : Bijection.Same (extendRight extra left) (extendRight extra right) := by
  intro index
  rcases addCases_split index with ⟨value, rfl⟩ | ⟨value, rfl⟩
  · rw [extendRight_forward_left, extendRight_forward_left, same]
  · rw [extendRight_forward_right, extendRight_forward_right]

/-- Extending a transposition preserves its two actual left-summand indices. -/
theorem extendRight_transposition {count : Nat} (extra : Nat) (left right : Fin count) :
    Bijection.Same (transposition (Fin.castAdd extra left) (Fin.castAdd extra right))
      (extendRight extra (transposition left right)) := by
  intro index
  rcases addCases_split index with ⟨value, rfl⟩ | ⟨value, rfl⟩
  · rw [extendRight_forward_left]
    by_cases atLeft : value = left
    · subst value
      rw [Transposition.transposition_forward, Transposition.transposition_forward,
        Transposition.swapIndices_left, Transposition.swapIndices_left]
    · by_cases atRight : value = right
      · subst value
        rw [Transposition.transposition_forward, Transposition.transposition_forward,
          Transposition.swapIndices_right, Transposition.swapIndices_right]
      · have leftDistinct : Fin.castAdd extra value ≠ Fin.castAdd extra left := by
          intro equal
          apply atLeft
          apply Fin.ext
          exact congrArg (fun index : Fin (count + extra) => index.val) equal
        have rightDistinct : Fin.castAdd extra value ≠ Fin.castAdd extra right := by
          intro equal
          apply atRight
          apply Fin.ext
          exact congrArg (fun index : Fin (count + extra) => index.val) equal
        rw [Transposition.transposition_forward, Transposition.transposition_forward,
          Transposition.swapIndices_of_ne leftDistinct rightDistinct, Transposition.swapIndices_of_ne atLeft atRight]
  · rw [extendRight_forward_right, Transposition.transposition_forward]
    apply Transposition.swapIndices_of_ne
    · intro equal
      have impossible : count + value.val = left.val := congrArg Fin.val equal
      have bound := left.isLt
      have lower := Nat.le_add_right count value.val
      exact (Nat.not_lt_of_ge lower) (impossible ▸ bound)
    · intro equal
      have impossible : count + value.val = right.val := congrArg Fin.val equal
      have bound := right.isLt
      have lower := Nat.le_add_right count value.val
      exact (Nat.not_lt_of_ge lower) (impossible ▸ bound)

end Purelib.Data.Fin.Bijection
