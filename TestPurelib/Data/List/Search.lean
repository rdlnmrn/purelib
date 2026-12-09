module

import Purelib.Data.List.Search

/-! Bounded structural search preserves the original position of the first
accepted occurrence, including when the same accepted value occurs again.
-/

namespace TestPurelib.Data.List.Search

open Purelib.Data.List.Search

/-- The displayed retained list has an accepted occurrence after a rejected head. -/
private theorem present : ∃ value ∈ ([4, 7, 7, 9] : List Nat), value = 7 :=
  ⟨7, List.Mem.tail _ (List.Mem.head _), rfl⟩

/-- The original first accepted occurrence keeps its bounded position despite the following duplicate. -/
private theorem first_position : (selectIndex (· = 7) [4, 7, 7, 9] present).val.val = 1 := rfl

/-- The same selected original bounded lookup supplies its displayed acceptance certificate. -/
private theorem accepted :
    ([4, 7, 7, 9] : List Nat)[(selectIndex (· = 7) [4, 7, 7, 9] present).val.val]'
      (selectIndex (· = 7) [4, 7, 7, 9] present).val.isLt = 7 :=
  (selectIndex (· = 7) [4, 7, 7, 9] present).property

end TestPurelib.Data.List.Search
