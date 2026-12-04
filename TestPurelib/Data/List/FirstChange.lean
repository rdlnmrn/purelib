module

import Purelib.Data.List.Sort.Insertion

/-! Fixed first-change scans over duplicate sorted occurrences. -/

namespace TestPurelib.Data.List.FirstChange

open Purelib.Data.List
open Purelib.Data.List.Sort.Insertion

/-- The comparison retains the exact Boolean key decision. -/
private abbrev Evidence (first second : Nat × Bool) :=
  { value : Bool // value = decide (first.1 ≤ second.1) }

/-- Compare the original natural keys. -/
private def compare (first second : Nat × Bool) : Evidence first second :=
  ⟨decide (first.1 ≤ second.1), rfl⟩

/-- Read the retained branch choice. -/
private def choose (_first _second : Nat × Bool) (evidence : Evidence _first _second) : Bool := evidence.val

/-- The selected true branch certifies the original key order. -/
private theorem beforeLaw (first second : Nat × Bool) (evidence : Evidence first second)
    (selected : choose first second evidence = true) : first.1 ≤ second.1 :=
  of_decide_eq_true (evidence.property.symm.trans selected)

/-- The selected false branch certifies the reverse key order. -/
private theorem afterLaw (first second : Nat × Bool) (evidence : Evidence first second)
    (selected : choose first second evidence = false) : second.1 ≤ first.1 :=
  Nat.le_of_lt (Nat.lt_of_not_ge (of_decide_eq_false (evidence.property.symm.trans selected)))

/-- Natural-key order is transitive for the original payloads. -/
private theorem transitive {first second third : Nat × Bool} :
    first.1 ≤ second.1 → second.1 ≤ third.1 → first.1 ≤ third.1 := Nat.le_trans

/-- The two equal first entries remain distinct original occurrences. -/
private def entries : List (Nat × Bool) := [(0, false), (0, false), (1, true), (2, false)]

/-- Check the selected first pair and its actual cached comparison for one labelling. -/
private def checkOrientation (label : Nat × Bool → Bool) (falseEntry trueEntry : Nat × Bool)
    (falseMember : falseEntry ∈ entries) (trueMember : trueEntry ∈ entries)
    (falseLabel : label falseEntry = false) (trueLabel : label trueEntry = true) : IO Unit := do
  let weak := fun (first second : Nat × Bool) => first.1 ≤ second.1
  let sorted := sort compare choose weak beforeLaw afterLaw transitive entries
  let selected := Adjacent.firstChange label sorted.values falseEntry trueEntry
    ((Sorted.mem_iff compare choose weak sorted falseEntry).mp falseMember)
    ((Sorted.mem_iff compare choose weak sorted trueEntry).mp trueMember) falseLabel trueLabel
  unless decide (selected.before = [(0, false)]) && decide (selected.left = (0, false)) &&
      decide (selected.right = (1, true)) && decide (selected.after = [(2, false)]) do
    throw (IO.userError "first-change scan lost an occurrence or selected the wrong pair")
  let edge := Edges.firstChange compare choose sorted.edges selected
  let actual := Edge.comparison compare choose edge
  unless (decide (actual.first = selected.left) && decide (actual.second = selected.right)) ||
      (decide (actual.first = selected.right) && decide (actual.second = selected.left)) do
    throw (IO.userError "first-change edge did not retain its actual cached operands")
  pure ()

/-- Check both orientations, retaining duplicate occurrences and comparison edges. -/
public def check : IO Unit := do
  have first : (0, false) ∈ entries := List.Mem.head _
  have third : (1, true) ∈ entries := List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
  checkOrientation (fun entry => entry.2) (0, false) (1, true) first third rfl rfl
  checkOrientation (fun entry => !entry.2) (1, true) (0, false) third first rfl rfl

end TestPurelib.Data.List.FirstChange
