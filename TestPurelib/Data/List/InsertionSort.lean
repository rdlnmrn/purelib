module

import Purelib.Data.List.Sort.Insertion

/-! Fixed duplicate-key sorting retains original payloads and comparator decisions. -/

namespace TestPurelib.Data.List.InsertionSort

open Purelib.Data.List.Sort.Insertion

/-- Constructor equality retains both original prefix fields. -/
private theorem prefixInjEq (first second : List Nat) (left right : Nat) :
    Prefix.nonempty first left = Prefix.nonempty second right ↔
      first = second ∧ left = right :=
  Prefix.nonempty.injEq first left second right

/-- Constructor equality yields equal original prefix fields. -/
private theorem prefixInj (first second : List Nat) (left right : Nat)
    (equal : Prefix.nonempty first left = Prefix.nonempty second right) :
    first = second ∧ left = right :=
  Prefix.nonempty.inj equal

/-- A decision retains the exact comparison of the two original keys. -/
private abbrev Evidence (first second : Nat × Nat) :=
  { value : Bool // value = decide (first.1 ≤ second.1) }

/-- Compare the natural keys of two original keyed payloads. -/
private def compare (first second : Nat × Nat) : Evidence first second :=
  ⟨decide (first.1 ≤ second.1), rfl⟩

/-- Read the branch from the original comparison result. -/
private def choose (_first _second : Nat × Nat) (evidence : Evidence _first _second) : Bool := evidence.val

/-- A selected true comparison orders the original keys. -/
private theorem beforeLaw (first second : Nat × Nat) (evidence : Evidence first second)
    (selected : choose first second evidence = true) : first.1 ≤ second.1 := by
  have actual : decide (first.1 ≤ second.1) = true := evidence.property.symm.trans selected
  exact of_decide_eq_true actual

/-- A selected false comparison orders the original keys in reverse. -/
private theorem afterLaw (first second : Nat × Nat) (evidence : Evidence first second)
    (selected : choose first second evidence = false) : second.1 ≤ first.1 := by
  have actual : decide (first.1 ≤ second.1) = false := evidence.property.symm.trans selected
  exact Nat.le_of_lt (Nat.lt_of_not_ge (of_decide_eq_false actual))

/-- Weak natural-key ordering is transitive on the same original payloads. -/
private theorem transitive {first second third : Nat × Nat} :
    first.1 ≤ second.1 → second.1 ≤ third.1 → first.1 ≤ third.1 := Nat.le_trans

/-- Read the actual cached comparison and orientation for every neighboring output pair. -/
private def edgeReadings {comparisons : List (Compared compare choose)} :
    {values : List (Nat × Nat)} → Edges compare choose comparisons values →
      List (((Nat × Nat) × Bool) × Bool)
  | _, .nil => []
  | _, .singleton _ => []
  | _, .cons edge rest =>
    let actual := Edge.comparison compare choose edge
    (((actual.first.2, actual.second.2), actual.before), edge.reverse) :: edgeReadings rest

/-- Sort duplicate keys and check the original payloads and ordered comparison trace. -/
public def check : IO Unit := do
  let entries : List (Nat × Nat) := [(2, 10), (1, 11), (2, 12), (1, 13)]
  let sorted := sort compare choose (fun first second => first.1 ≤ second.1) beforeLaw afterLaw transitive entries
  unless sorted.values = [(1, 11), (1, 13), (2, 10), (2, 12)] do
    throw (IO.userError "insertion sorting changed the original duplicate-key payloads")
  let decisions : List ((Nat × Nat) × Bool) :=
    sorted.comparisons.map fun compared => ((compared.first.2, compared.second.2), compared.before)
  unless decisions = [((12, 13), false), ((11, 13), true), ((10, 11), false),
      ((10, 13), false), ((10, 12), true)] do
    throw (IO.userError "insertion sorting changed its retained comparison decisions")
  unless edgeReadings sorted.edges = [(((11, 13), true), false), (((10, 13), false), true),
      (((10, 12), true), false)] do
    throw (IO.userError "the sorted adjacent edges did not reuse their original comparison occurrences")
  let _ := sorted.permutation
  let _ := sorted.ordered
  pure ()

end TestPurelib.Data.List.InsertionSort
