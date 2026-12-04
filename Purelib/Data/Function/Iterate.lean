module

/-!
# Finite iteration of a self-map

Applies an arbitrary self-map a finite number of times by structural recursion,
retaining the exact intermediate value at every step.
-/

public section

namespace Purelib.Data.Function

universe u

/-- Apply a self-map a specified natural number of times.

Zero iterations return the input. Each successor step applies the map once and
recurses on the remaining count. -/
@[expose] def iterateMap {alpha : Type u} (transformation : alpha → alpha) :
    Nat → alpha → alpha
  | 0, item => item
  | count + 1, item => iterateMap transformation count (transformation item)

/-- Zero iterations of a self-map return the input. -/
@[simp] theorem iterateMap_zero {alpha : Type u}
    (transformation : alpha → alpha) (item : alpha) :
    iterateMap transformation 0 item = item := rfl

/-- A successor iteration applies the map once before the remaining iterations. -/
@[simp] theorem iterateMap_succ {alpha : Type u}
    (transformation : alpha → alpha) (count : Nat) (item : alpha) :
    iterateMap transformation (count + 1) item =
      iterateMap transformation count (transformation item) := rfl

/-- Splitting an iteration count retains the exact saved intermediate value as the suffix input.

The equality follows by structural recursion on the first count. It concerns
finite execution of the same self-map and preserves the literal intermediate
object; no extensional function equality or replacement iteration is used.
-/
theorem iterateMap_add {alpha : Type} (transformation : alpha → alpha)
    (first last : Nat) (item : alpha) :
    iterateMap transformation (first + last) item =
      iterateMap transformation last (iterateMap transformation first item) := by
  induction first generalizing item with
  | zero =>
      rewrite [Nat.zero_add]
      rfl
  | succ first induction =>
      rewrite [Nat.succ_add]
      dsimp only [iterateMap]
      exact induction (transformation item)

end Purelib.Data.Function

end
