module

public import Purelib.Data.Function.Iterate
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Retained finite function orbits

Each successor stores the actual next value once, its equation over the
previous value and the tail beginning at that same stored next value.
Bounded reads traverse the retained spine rather than reapplying the map.
-/

public section
namespace Purelib.Data.Function

universe u

set_option genInjectivity false in
/-- A finite function orbit retaining every original value and successor equation. -/
inductive Orbit {α : Type u} (map : α → α) : α → Nat → Type u where
  /-- Retain the original starting value when no steps remain. -/
  | zero (start : α) : Orbit map start 0
  /-- Retain one computed successor and the tail starting at that exact value. -/
  | step {start : α} {count : Nat} (next : α) (next_eq : next = map start)
      (tail : Orbit map next count) : Orbit map start (count + 1)

constructive_injectivity Orbit

namespace Orbit

/-- Compute an orbit, passing each once-computed value to the actual retained tail. -/
def build {α : Type u} (map : α → α) : (count : Nat) → (start : α) → Orbit map start count
  | 0, start => .zero start
  | count + 1, start =>
      let next := map start
      .step next rfl (build map count next)

/-- Read one original bounded orbit position from the retained spine. -/
@[expose] def read {α : Type u} {map : α → α} {start : α} {count : Nat}
    (orbit : Orbit map start count) (index : Fin (count + 1)) : α :=
  match orbit with
  | .zero initial => initial
  | .step _ _ tail => Fin.cases start (fun later => read tail later) index

/-- The initial bounded read is the original start. -/
theorem read_zero {α : Type u} {map : α → α} {start : α} {count : Nat}
    (orbit : Orbit map start count) : read orbit ⟨0, Nat.zero_lt_succ count⟩ = start := by
  cases orbit with
  | zero => rfl
  | step => rfl

/-- A successor read follows the actual retained tail. -/
theorem read_step {α : Type u} {map : α → α} {start : α} {count : Nat}
    (next : α) (next_eq : next = map start) (tail : Orbit map next count)
    (index : Fin (count + 1)) :
    read (.step next next_eq tail) index.succ = read tail index := rfl

/-- Every bounded cached read agrees with the corresponding finite iteration.

The equality certifies the original spine. Reading itself does not rerun the
function, and the proof follows only the retained successor equations.
-/
theorem read_eq_iterate {α : Type u} {map : α → α} {start : α} {count : Nat}
    (orbit : Orbit map start count) (index : Fin (count + 1)) :
    read orbit index = iterateMap map index.val start := by
  induction orbit with
  | zero initial =>
      have indexZero : index.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ index.isLt)
      rewrite [indexZero]
      rfl
  | @step initial count next next_eq tail ih =>
      refine Fin.cases ?_ (fun later => ?_) index
      · rfl
      · change read tail later = iterateMap map later.val (map initial)
        rewrite [← next_eq]
        exact ih later

end Orbit
end Purelib.Data.Function

namespace Purelib.Data.Function.Orbit

universe u

/-- Extend the existing orbit by one step, computing only the final successor. -/
@[expose] def extend {α : Type u} {map : α → α} {start : α} {count : Nat} :
    Orbit map start count → Orbit map start (count + 1)
  | .zero initial =>
      let next := map initial
      .step next rfl (.zero next)
  | .step next next_eq tail => .step next next_eq (extend tail)

/-- Extending a successor node retains that exact node and extends its original tail. -/
theorem extend_step {α : Type u} {map : α → α} {start : α} {count : Nat}
    (next : α) (next_eq : next = map start) (tail : Orbit map next count) :
    extend (.step next next_eq tail) = .step next next_eq (extend tail) := (rfl)

/-- Extending an orbit preserves every earlier bounded read.

The index is embedded into the extended bound without changing its natural
coordinate. The proof follows the retained spine and its same original tail.
-/
theorem read_extend {α : Type u} {map : α → α} {start : α} {count : Nat}
    (orbit : Orbit map start count) (index : Fin (count + 1)) :
    read (extend orbit) index.castSucc = read orbit index := by
  induction orbit with
  | zero initial =>
      have zero : index = ⟨0, Nat.zero_lt_succ 0⟩ :=
        Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ index.isLt))
      cases zero
      rfl
  | @step initial count next next_eq tail ih =>
      refine Fin.cases ?_ (fun later => ?_) index
      · rfl
      · change read (extend tail) later.castSucc = read tail later
        exact ih later

end Purelib.Data.Function.Orbit

end
