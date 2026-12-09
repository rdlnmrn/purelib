module

public import Purelib.Polynomial.Geometry.Grid.Punctures
public import Purelib.Data.List.Membership
meta import Purelib.Elab.ConstructiveInjectivity

/-! Lookup retains the original bounded regular or hole occurrence in the
same indexed partition. Equality decisions apply only to retained members
of the actual input spine, so no replacement cell owner is introduced.
-/

public section

namespace Purelib.Polynomial.Geometry.Grid.Punctures.Split

open Purelib.Polynomial
open Purelib.Data.List

variable {Cell Regular Hole : Type}
  {regularCell : Regular → Cell} {holeCell : Hole → Cell}

set_option genInjectivity false in
/-- The exact regular or hole position of an original cell in its retained indexed partition.

Each constructor retains the bounded position in the original readback list
and equality of that same payload's complete cell with the requested cell.
-/
inductive Location {cells : List (Cell)}
    (split : Split regularCell holeCell cells) (cell : Cell) where
  /-- The original bounded ordinary-face occurrence and exact cell readback. -/
  | regular (position : Fin split.regulars.length)
      (equal : regularCell (split.regulars[position.val]'position.isLt) = cell)
  /-- The original bounded branch-hole occurrence and exact cell readback. -/
  | hole (position : Fin split.holes.length)
      (equal : holeCell (split.holes[position.val]'position.isLt) = cell)

constructive_injectivity Location

/-- Locate an actual input cell in its original partition, using equality decisions on those same retained members.

The structural scan preserves the first matching occurrence and the exact
original regular or hole bound. A recursive step restricts the supplied
decision procedure to the unchanged tail rather than reconstructing cells.
-/
@[expose] def locate (cell : Cell) :
    {cells : List (Cell)} → (split : Split regularCell holeCell cells) →
      cell ∈ cells → (∀ other, other ∈ cells → Decidable (other = cell)) → Location split cell
  | _, .nil, member, _ => (List.not_mem_nil member).elim
  | _, .regular face tail, member, compare =>
      match compare (regularCell face) List.mem_cons_self with
      | .isTrue equal => .regular ⟨0, Nat.succ_pos _⟩ equal
      | .isFalse different =>
          match locate cell tail (Membership.tail_member member different)
            (fun other included => compare other (List.mem_cons_of_mem _ included)) with
          | .regular position equal => .regular position.succ equal
          | .hole position equal => .hole position equal
  | _, .hole face tail, member, compare =>
      match compare (holeCell face) List.mem_cons_self with
      | .isTrue equal => .hole ⟨0, Nat.succ_pos _⟩ equal
      | .isFalse different =>
          match locate cell tail (Membership.tail_member member different)
            (fun other included => compare other (List.mem_cons_of_mem _ included)) with
          | .regular position equal => .regular position equal
          | .hole position equal => .hole position.succ equal

end Purelib.Polynomial.Geometry.Grid.Punctures.Split
