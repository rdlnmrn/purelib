module

import Purelib.Dynamics.Interval.Itinerary
import Purelib.Tactic.QuotientFreeOmega

/-!
# Finite itinerary regressions

Two explicit finite maps exercise the shared-boundary proof at periods two and
three. Longer odd and composite words exercise the indexed transition API.
-/

namespace TestPurelib.Dynamics.Interval.Itinerary

open Purelib.Data.Function
open Purelib.Dynamics.Interval.Itinerary

/-- The first region contains the base and the shared boundary. -/
private abbrev regionA (point : Nat) : Prop := point ≤ 1

/-- The second region contains the shared boundary and the later visits. -/
private abbrev regionB (point : Nat) : Prop := 1 ≤ point

/-- The two regions intersect only at the shared boundary. -/
private theorem overlap (point : Nat) (inA : regionA point) (inB : regionB point) :
    point = 1 := Nat.le_antisymm inA inB

/-- A two-cycle `0 → 2 → 0`, with boundary path `1 → 3 → 0`. -/
private def stepTwo : Nat → Nat
  | 0 => 2
  | 1 => 3
  | _ => 0

/-- A three-cycle `0 → 2 → 3 → 0`, with boundary path `1 → 4 → 0`. -/
private def stepThree : Nat → Nat
  | 0 => 2
  | 1 => 4
  | 2 => 3
  | _ => 0

/-- Every earlier positive iterate of the two-cycle visits the second region. -/
private theorem visitsTwo (index : Nat) (positive : 1 ≤ index) (earlier : index < 2) :
    regionB (iterateMap stepTwo index 0) := by
  have indexEq : index = 1 := by omega0
  subst index
  decide +kernel

/-- Every earlier positive iterate of the three-cycle visits the second region. -/
private theorem visitsThree (index : Nat) (positive : 1 ≤ index) (earlier : index < 3) :
    regionB (iterateMap stepThree index 0) := by
  by_cases indexOne : index = 1
  · subst index
    decide +kernel
  · have indexTwo : index = 2 := by omega0
    subst index
    decide +kernel

example : ¬ ((0 : Nat) = 1) :=
  boundary_excluded stepTwo Eq regionB 1 0 2
    (fun equality => equality.symm)
    (fun equality => congrArg stepTwo equality)
    (fun equality membership => equality ▸ membership)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) visitsTwo

example : ¬ regionB 0 :=
  start_outside_b stepTwo Eq regionA regionB 1 0 2
    (fun equality => equality.symm)
    (fun equality => congrArg stepTwo equality)
    (fun equality membership => equality ▸ membership)
    overlap (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) visitsTwo

example : ¬ (iterateMap stepTwo 1 0 = 0) :=
  no_early_return stepTwo Eq regionA regionB 1 0 2
    (fun equality => equality.symm)
    (fun equality => congrArg stepTwo equality)
    (fun equality membership => equality ▸ membership)
    overlap (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) visitsTwo
    1 (by decide +kernel) (by decide +kernel)

example : ¬ ((0 : Nat) = 1) :=
  boundary_excluded stepThree Eq regionB 1 0 3
    (fun equality => equality.symm)
    (fun equality => congrArg stepThree equality)
    (fun equality membership => equality ▸ membership)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) visitsThree

example (index : Nat) (positive : 1 ≤ index) (earlier : index < 3) :
    ¬ (iterateMap stepThree index 0 = 0) :=
  no_early_return stepThree Eq regionA regionB 1 0 3
    (fun equality => equality.symm)
    (fun equality => congrArg stepThree equality)
    (fun equality membership => equality ▸ membership)
    overlap (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) visitsThree index positive earlier

example : word 6 ⟨0, by decide⟩ = .a := word_first 6

example : word 6 ⟨5, by decide⟩ = .b := word_later ⟨5, by decide⟩ (by decide)

example (position : Fin 7) (nextBound : position.val + 1 < 7) :
    Transition (word 6 position) (word 6 ⟨position.val + 1, nextBound⟩) :=
  word_next position nextBound

example : Transition (word 6 ⟨6, by decide⟩) (word 6 ⟨0, by decide⟩) :=
  word_closes 6 (by decide)

example : word 11 ⟨0, by decide⟩ = .a := word_first 11

example : word 11 ⟨11, by decide⟩ = .b := word_later ⟨11, by decide⟩ (by decide)

example (position : Fin 12) (nextBound : position.val + 1 < 12) :
    Transition (word 11 position) (word 11 ⟨position.val + 1, nextBound⟩) :=
  word_next position nextBound

example : Transition (word 11 ⟨11, by decide⟩) (word 11 ⟨0, by decide⟩) :=
  word_closes 11 (by decide)

example : Transition .b .b := singleton_closes

end TestPurelib.Dynamics.Interval.Itinerary
