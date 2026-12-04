module

public import Purelib.Data.Fin.Bijection.Transposition
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Nodup

/-! Construct finite transposition histories for retained bijections. -/

namespace Purelib.Data.Fin.Bijection.Factorization

open Purelib.Data.Fin (Bijection)
open Purelib.Data.Fin.Bijection.Transposition (swapIndices swapIndices_left swapIndices_of_ne)

public section

/-- Correct one coordinate of a bijection by swapping it with its retained preimage. -/
@[expose] def fixAt {n : Nat} (f : Bijection n n) (i : Fin n) : Bijection n n :=
  Bijection.comp f (Transposition.transposition i (f.backward i))

/-- Correcting a coordinate fixes that coordinate. -/
theorem fixAt_self {n : Nat} (f : Bijection n n) (i : Fin n) :
    (fixAt f i).forward i = i := by
  change f.forward (swapIndices i (f.backward i) i) = i
  rw [swapIndices_left, f.forward_backward]

/-- Correcting a different coordinate preserves an already fixed coordinate. -/
theorem fixAt_fixed {n : Nat} (f : Bijection n n) (i x : Fin n)
    (different : x ≠ i) (fixed : f.forward x = x) :
    (fixAt f i).forward x = x := by
  have other : x ≠ f.backward i := by
    intro equal
    have image := congrArg f.forward equal
    rw [fixed, f.forward_backward] at image
    exact different image
  change f.forward (swapIndices i (f.backward i) x) = x
  rw [swapIndices_of_ne different other, fixed]

/-- Correct the supplied coordinates in their displayed order. -/
@[expose] def normalize {n : Nat} : List (Fin n) → Bijection n n → Bijection n n
  | [], f => f
  | i :: rest, f => normalize rest (fixAt f i)

/-- A correction history preserves fixed coordinates outside its displayed list. -/
theorem normalize_fixed {n : Nat} : ∀ (indices : List (Fin n)) (f : Bijection n n)
    (x : Fin n), x ∉ indices → f.forward x = x → (normalize indices f).forward x = x
  | [], f, x, _, fixed => fixed
  | i :: rest, f, x, absent, fixed => by
      have different : x ≠ i := by
        intro same
        apply absent
        subst x
        exact List.Mem.head _
      have absentRest : x ∉ rest := by
        intro member
        exact absent (List.Mem.tail _ member)
      exact normalize_fixed rest (fixAt f i) x absentRest (fixAt_fixed f i x different fixed)

/-- A correction history fixes every index in a duplicate-free displayed list. -/
theorem normalize_member {n : Nat} : ∀ (indices : List (Fin n)) (f : Bijection n n)
    (x : Fin n), indices.Nodup → x ∈ indices → (normalize indices f).forward x = x
  | [], _, _, _, member => by cases member
  | i :: rest, f, x, distinct, member => by
      cases distinct with
      | cons headDistinct tailDistinct =>
        cases member with
        | head =>
          have absent : i ∉ rest := by
            intro present
            exact (headDistinct i present) rfl
          exact normalize_fixed rest (fixAt f i) i absent (fixAt_self f i)
        | tail _ later =>
          exact normalize_member rest (fixAt f i) x tailDistinct later

/-- Record the actual swaps used to correct the displayed coordinates. -/
@[expose] def swaps {n : Nat} : List (Fin n) → Bijection n n → List (Fin n × Fin n)
  | [], _ => []
  | i :: rest, f => (i, f.backward i) :: swaps rest (fixAt f i)

/-- Read the composite of the displayed transpositions in matrix column order. -/
@[expose] def action {n : Nat} : List (Fin n × Fin n) → Fin n → Fin n
  | [], x => x
  | (a, b) :: rest, x => swapIndices a b (action rest x)

/-- The correction history reads the normalized map using its original bijection. -/
theorem normalize_swaps {n : Nat} : ∀ (indices : List (Fin n))
    (f : Bijection n n) (x : Fin n),
    (normalize indices f).forward x = f.forward (action (swaps indices f) x)
  | [], _, _ => rfl
  | i :: rest, f, x => by
      rw [normalize, normalize_swaps rest (fixAt f i) x]
      rfl

/-- All original indices in their canonical finite order. -/
@[expose] def indices (n : Nat) : List (Fin n) := List.ofFn fun i => i

/-- Correcting every original index produces the identity map pointwise. -/
theorem normalize_indices {n : Nat} (f : Bijection n n) (x : Fin n) :
    (normalize (indices n) f).forward x = x := by
  apply normalize_member (indices n) f x
  · exact Purelib.Data.List.OfFn.Nodup.nodup_ofFn_of_injective (fun _ _ equal => equal)
  · exact Purelib.Data.List.OfFn.Basic.mem_ofFn.mpr ⟨x, rfl⟩

/-- The constructed transposition history reads the inverse of the original bijection. -/
theorem action_swaps_indices {n : Nat} (f : Bijection n n) (x : Fin n) :
    action (swaps (indices n) f) x = f.backward x := by
  have equal := normalize_indices f x
  rw [normalize_swaps] at equal
  have lifted := congrArg f.backward equal
  rw [f.backward_forward] at lifted
  exact lifted

end
end Purelib.Data.Fin.Bijection.Factorization
