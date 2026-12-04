module

import Purelib.Data.Fin.Bijection.Decomposition
import Purelib.Data.List.Membership
import Purelib.Tactic.QuotientFreeOmega

/-!
# Actual stored finite-bijection component regressions

The same seven-index permutation has a three-cycle, a two-cycle and two fixed
points. Stored first-return entries, cached-prefix continuation, complete
partitioning and restriction to a closed original subcollection are checked.
The empty permutation and identity have their explicit component conventions.
-/

namespace TestPurelib.Data.Fin.Components

open Purelib.Data.Fin (Bijection)
open Purelib.Data.Fin.Bijection (Orbit Component Decomposition)

/-- The original seven-index forward table retains two nontrivial cycles and two fixed points. -/
private def forward (index : Fin 7) : Fin 7 :=
  if index.val = 0 then 2 else if index.val = 1 then 4 else if index.val = 2 then 5
  else if index.val = 3 then 3 else if index.val = 4 then 1 else if index.val = 5 then 0 else 6

/-- The original backward table preserves those same seven bounded index identities. -/
private def backward (index : Fin 7) : Fin 7 :=
  if index.val = 0 then 5 else if index.val = 1 then 4 else if index.val = 2 then 0
  else if index.val = 3 then 3 else if index.val = 4 then 1 else if index.val = 5 then 2 else 6

/-- Both original table functions have their exact all-input finite inverse laws. -/
private def permutation : Bijection 7 7 :=
  ⟨forward, backward, by decide, by decide⟩

/-- First-return construction retains the actual original three-cycle in forward order. -/
private theorem first_orbit : (Orbit.ofPermutation permutation 0).length = 3 ∧
    (Orbit.ofPermutation permutation 0).nodes = [0, 2, 5] := by
  constructor <;> decide

/-- Starting at a different original member keeps its actual rotated component order. -/
private theorem rotated_orbit : (Orbit.ofPermutation permutation 2).nodes = [2, 5, 0] := by decide

/-- A fixed original index has exactly one stored entry and a first return after one step. -/
private theorem fixed_orbit : (Orbit.ofPermutation permutation 3).length = 1 ∧
    (Orbit.ofPermutation permutation 3).nodes = [3] := by
  constructor <;> decide

/-- The actual two-cycle has its original start and opposite entry, without repeating the closing index. -/
private theorem paired_orbit : (Orbit.ofPermutation permutation 1).nodes = [1, 4] := by decide

/-- The retained two-entry prefix is a valid original nonreturning prefix for continuation. -/
private theorem before_two : Orbit.NoReturnBefore permutation 0 2 := by
  intro time positive before
  have same : time = 1 := by omega0
  cases same
  decide

/-- Continue the same cached current entry and retained reverse prefix to its actual original first return. -/
private def resumed : Orbit permutation 0 :=
  Orbit.ofPrefix permutation 0 6 2 5 [2, 0] (by decide) rfl rfl rfl before_two

/-- Cached-prefix continuation retains the same actual complete original orbit. -/
private theorem resumed_nodes : resumed.nodes = [0, 2, 5] := by decide

/-- Complete decomposition stores every original component once in original carrier order. -/
private theorem complete_components :
    (Decomposition.ofPermutation permutation).components.map Component.nodes =
      [[0, 2, 5], [1, 4], [3], [6]] := by decide

/-- Every original index is covered by the actual retained complete component lists. -/
private theorem original_coverage (index : Fin 7) :
    index ∈ (Decomposition.ofPermutation permutation).components.flatMap Component.nodes :=
  Decomposition.exhaustive permutation index

/-- Restricting to one original closed subcollection retains that same original two-cycle. -/
private def restricted : Decomposition permutation [1, 4] :=
  Decomposition.ofClosedList permutation 2 [1, 4] (by decide) (by decide) (by
    intro entry member
    have either : entry = 1 ∨ entry = 4 :=
      (Purelib.Data.List.Membership.mem_cons.mp member).elim Or.inl
        (fun last => Or.inr (Purelib.Data.List.Membership.mem_singleton.mp last))
    rcases either with rfl | rfl
    · exact List.Mem.tail _ (List.Mem.head [])
    · exact List.Mem.head [_])

/-- The retained restricted decomposition does not enumerate unrelated original components. -/
private theorem restricted_components : restricted.components.map Component.nodes = [[1, 4]] := by decide

/-- The empty original permutation has an explicit empty stored decomposition. -/
private theorem empty_components :
    (Decomposition.ofPermutation (Bijection.identity 0)).components = [] := rfl

/-- An original identity permutation keeps each original index as a separate singleton component. -/
private theorem identity_components :
    (Decomposition.ofPermutation (Bijection.identity 4)).components.map Component.nodes = [[0], [1], [2], [3]] :=
  by decide

end TestPurelib.Data.Fin.Components
