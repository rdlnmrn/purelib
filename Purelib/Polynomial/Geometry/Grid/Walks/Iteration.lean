module

public import Purelib.Polynomial.Geometry.Grid.Walks

/-! Nonempty decomposition and finite repetition preserve the original
endpoint-indexed grid walk and every retained oriented edge occurrence.
-/

public section

namespace Purelib.Polynomial.Geometry.Grid.Walks.Walk

open Purelib.Data
open Purelib.Geometry.Rational

variable {polynomial : ClearPath.GaussianPolynomial} {ambient : Box}
  {grid : ClearGrid polynomial ambient} {start finish : Gaussian.Basic.Canonical}

/-- The original first edge and unchanged tail of a nonempty retained grid walk. -/
@[expose] def Parts (walk : Walk grid start finish) : Type :=
  (middle : Gaussian.Basic.Canonical) × (edge : Edge grid start middle) ×
    {tail : Walk grid middle finish // .cons edge tail = walk}

namespace Parts

section Readings

variable {walk : Walk grid start finish}

/-- Read the original first edge's finishing coordinate. -/
@[expose] def middle (parts : Parts walk) : Gaussian.Basic.Canonical := parts.1

/-- Read the same retained original first edge. -/
@[expose] def edge (parts : Parts walk) : Edge grid start parts.middle := parts.2.1

/-- Read the unchanged original tail without reconstructing its edge word. -/
@[expose] def tail (parts : Parts walk) : Walk grid parts.middle finish := parts.2.2.val

/-- The retained first edge and tail are exactly the original full walk. -/
theorem walk_eq (parts : Parts walk) : .cons parts.edge parts.tail = walk := parts.2.2.property

end Readings

/-- Decompose a positive-length original walk once, retaining its first edge and original tail. -/
def ofWalk (source : Walk grid start finish) (positive : 0 < source.edgeCount) : Parts source := by
  cases source with
  | nil point => exact (Nat.not_lt_zero _ positive).elim
  | cons edge tail => exact ⟨_, edge, tail, rfl⟩

end Parts

/-- Repeat one original closed grid walk a finite number of times in its original traversal order. -/
@[expose] def «repeat» (loop : Walk grid start start) : Nat → Walk grid start start
  | 0 => .nil start
  | copies + 1 => loop.append («repeat» loop copies)

/-- Zero repetitions retain the empty walk at the original base coordinate. -/
theorem repeat_zero (loop : Walk grid start start) : loop.repeat 0 = .nil start := rfl

/-- A successor repetition prepends one unchanged copy of the original full loop. -/
theorem repeat_succ (loop : Walk grid start start) (copies : Nat) :
    loop.repeat (copies + 1) = loop.append (loop.repeat copies) := rfl

/-- Concatenation adds the exact numbers of retained oriented edge occurrences. -/
theorem edgeCount_append : {start middle finish : Gaussian.Basic.Canonical} →
    (first : Walk grid start middle) → (second : Walk grid middle finish) →
    (first.append second).edgeCount = first.edgeCount + second.edgeCount
  | _, _, _, .nil _, second => (Nat.zero_add second.edgeCount).symm
  | _, _, _, .cons edge tail, second => by
      change (tail.append second).edgeCount + 1 = (tail.edgeCount + 1) + second.edgeCount
      exact (congrArg (fun count => count + 1) (edgeCount_append tail second)).trans
        (Nat.add_right_comm tail.edgeCount second.edgeCount 1)

/-- Repetition multiplies the original loop's exact edge count by its displayed copy count. -/
theorem edgeCount_repeat (loop : Walk grid start start) (copies : Nat) :
    (loop.repeat copies).edgeCount = copies * loop.edgeCount := by
  induction copies with
  | zero => exact (Nat.zero_mul loop.edgeCount).symm
  | succ copies ih =>
      rewrite [repeat_succ, edgeCount_append, ih, Nat.succ_mul]
      exact Nat.add_comm _ _

end Purelib.Polynomial.Geometry.Grid.Walks.Walk
