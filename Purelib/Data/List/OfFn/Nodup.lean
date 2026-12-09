module
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Flatten
import Mathlib.Tactic.TypeStar

/-!
# Distinct entries of an injective finite function table

The original List.ofFn table retains every original bounded index in order.
Injectivity distinguishes its head from each successor entry and identifies
indices recursively in that same successor tail.
-/

open Purelib.Data.List

namespace Purelib.Data.List.OfFn.Nodup

/-- An injective finite indexed family materializes to a duplicate-free list.

Each original table occurrence carries its actual bounded Fin index.
Injectivity rules out a repeated head and identifies successor indices
without proposition equality or changing the retained enumeration. -/
public theorem nodup_ofFn_of_injective {Alpha : Type*} {size : Nat}
    {function : Fin size → Alpha} (injective : Function.Injective function) :
    (List.ofFn function).Nodup := by
  induction size with
  | zero =>
      rw [List.ofFn_zero]
      exact List.Pairwise.nil
  | succ size inductionHypothesis =>
      rw [OfFn.Basic.ofFn_succ]
      apply List.Pairwise.cons
      · intro value member equal
        rcases OfFn.Basic.mem_ofFn.mp member with ⟨index, valueEqual⟩
        have impossible : (0 : Fin (size + 1)) = index.succ :=
          injective (equal.trans valueEqual.symm)
        exact Nat.noConfusion (congrArg Fin.val impossible)
      · apply inductionHypothesis
        intro left right equal
        have equalSuccessors : left.succ = right.succ := injective equal
        apply Fin.ext
        exact Nat.succ.inj (congrArg Fin.val equalSuccessors)

universe u

/-- Flattening original bounded blocks preserves distinct occurrences when their entries and blocks are distinct.

The complete original finite index family remains in order. Structural
recursion separates its zero-index block from the same successor tail.
-/
public theorem nodup_flatten_ofFn {Alpha : Type u} {size : Nat} (blocks : Fin size → List Alpha)
    (unique : ∀ index, (blocks index).Nodup)
    (disjoint : ∀ first last, first ≠ last → ∀ left ∈ blocks first, ∀ right ∈ blocks last, left ≠ right) :
    (List.ofFn blocks).flatten.Nodup := by
  have memOr : ∀ {xs ys : List Alpha} {x : Alpha}, x ∈ xs ++ ys → x ∈ xs ∨ x ∈ ys := by
    intro xs ys x hxy
    induction xs with
    | nil => exact Or.inr hxy
    | cons z zs ih =>
      cases hxy with
      | head => exact Or.inl (List.Mem.head _)
      | tail _ ht => exact (ih ht).elim (fun h1 => Or.inl (List.Mem.tail _ h1)) Or.inr
  have nodupAppend : ∀ {l₁ l₂ : List Alpha}, l₁.Nodup → l₂.Nodup →
      (∀ a ∈ l₁, ∀ b ∈ l₂, a ≠ b) → (l₁ ++ l₂).Nodup := by
    intro l₁
    induction l₁ with
    | nil => intro _ _ h₂ _; exact h₂
    | cons a l ih =>
      intro l₂ h₁ h₂ h
      cases h₁ with
      | cons ha hl =>
        exact List.Pairwise.cons
          (fun b hb => (memOr hb).elim (ha b) (h a (List.Mem.head l) b))
          (ih hl h₂ (fun x hx y hy => h x (List.Mem.tail a hx) y hy))
  induction size with
  | zero => exact List.Pairwise.nil
  | succ size ih =>
      rewrite [OfFn.Basic.ofFn_succ, List.flatten_cons]
      apply nodupAppend (unique 0)
      · apply ih (fun index => blocks index.succ) (fun index => unique index.succ)
        intro first last different left leftMember right rightMember
        exact disjoint first.succ last.succ (fun equal => different (Fin.ext
          (Nat.succ.inj (congrArg Fin.val equal)))) left leftMember right rightMember
      · intro left leftMember right rightMember
        have flattened := Flatten.flatten_eq_flatMap (List.ofFn fun index : Fin size => blocks index.succ)
        rcases Flatten.mem_flatMap.mp (flattened ▸ rightMember) with ⟨block, blockMember, member⟩
        rcases OfFn.Basic.mem_ofFn.mp blockMember with ⟨index, same⟩
        cases same
        exact disjoint 0 index.succ (fun equal => Nat.noConfusion (congrArg Fin.val equal))
          left leftMember right member

end Purelib.Data.List.OfFn.Nodup
