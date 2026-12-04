module

import Purelib.Data.Fin.Bijection.Derived
import Purelib.Data.Fin.Bijection.Derived.RatioKernel
import Purelib.Data.Fin.Bijection.Generated.Decomposition
import Purelib.Data.Fin.Bijection.Generated.Star
import Purelib.Data.Fin.Bijection.Transposition

/-! Noncommuting swaps exercise the direction of the retained commutator. -/

namespace TestPurelib.Data.Fin.Bijection

open Purelib.Data.Fin.Bijection
open Purelib.Data.Fin.Bijection.Action.Generated
open Purelib.Data.Fin.Bijection.Transposition (transposition)

/-- Overlapping swaps have a commutator that moves the first index forward. -/
example : (commutator (transposition (0 : Fin 3) 1) (transposition 1 2)).forward 0 = 1 := by
  decide +kernel

/-- Exchanging the original swaps reverses the commutator's movement. -/
example : (commutator (transposition (1 : Fin 3) 2) (transposition 0 1)).forward 0 = 2 := by
  decide +kernel

/-- The retained star word exchanges two outer indices and fixes the remaining labels. -/
example :
    ((starWord (0 : Fin 5) 1 4).bijection (star 0)).forward 1 = 4 ∧
      ((starWord (0 : Fin 5) 1 4).bijection (star 0)).forward 4 = 1 ∧
      ((starWord (0 : Fin 5) 1 4).bijection (star 0)).forward 0 = 0 ∧
      ((starWord (0 : Fin 5) 1 4).bijection (star 0)).forward 2 = 2 := by
  decide +kernel

/-- Equal endpoints and an endpoint at the base retain their shorter words. -/
example : starWord (0 : Fin 5) 2 2 = [] ∧ starWord (0 : Fin 5) 0 3 = [(3, true)] := by
  decide +kernel

/-- The finite decomposition executes an independent two-swap permutation on every original label. -/
example :
    let original := comp (transposition (0 : Fin 5) 2) (transposition 1 4)
    let recovered := (decompositionWord (0 : Fin 5) original).bijection (star 0)
    recovered.forward 0 = 2 ∧ recovered.forward 1 = 4 ∧ recovered.forward 2 = 0 ∧
      recovered.forward 3 = 3 ∧ recovered.forward 4 = 1 := by
  decide +kernel

/-- The original two-swap permutation is a member of the generated star action. -/
example : (Action.generated (star (0 : Fin 5))).contains
    (comp (transposition (0 : Fin 5) 2) (transposition 1 4)) :=
  star_contains 0 _

/-- The four consecutive swaps on the original five labels. -/
private def adjacentFive (index : Fin 4) : Purelib.Data.Fin.Bijection 5 5 :=
  transposition index.castSucc index.succ

/-- The actual consecutive-swap action contains the outermost star swap. -/
example : (Action.generated adjacentFive).contains (transposition 0 4) :=
  contains_of_adjacent 4 (Action.generated adjacentFive) (fun index => .generator index) _

/-- A trivial depth-zero action cannot partially lift the four adjacent swaps on five labels. -/
example : ¬ (∀ edge : Fin 4, ∃ value, (Action.generated (fun _ : Fin 0 => identity 1)).contains value ∧
    Action.OptionRelated (fun _ : Fin 1 => some (2 : Fin 5)) value (transposition edge.castSucc edge.succ)) := by
  intro lifts
  have trivial : Action.Trivial (derivedAt (Action.generated (fun _ : Fin 0 => identity 1)) 0) := by
    intro value _ index
    exact Fin.ext ((Nat.lt_one_iff.mp (value.forward index).isLt).trans (Nat.lt_one_iff.mp index.isLt).symm)
  exact Action.no_adjacent_option_lifts_of_bound
    (Action.generated (fun _ : Fin 0 => identity 1)) 0 trivial (Nat.le_refl 5)
    (fun _ : Fin 1 => some (2 : Fin 5)) 0 2 rfl lifts

end TestPurelib.Data.Fin.Bijection
