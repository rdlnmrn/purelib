module

public import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.Group.Negation
import Purelib.Tactic.Ring

/-!
# Integer finite sums

The original bounded fold retains the four displayed integer entries and
the exact multiplicity of an arbitrary constant integer family.
-/

public section

namespace Purelib.Algebra.FiniteSum.Fin

open Purelib.Algebra
open scoped Purelib.Data.Nat
attribute [local instance high] Group.Negation.subNegZeroMonoid

/-- A four-entry integer sum retains its original zero, one, two and three slots in order. -/
theorem sumFin_four_int (values : Fin 4 → Int) :
    sumFin values = values 0 + values 1 + values 2 + values 3 := by
  rewrite [sumFin_succ, sumFin_succ, sumFin_succ, sumFin_succ, sumFin_empty]
  change values 0 + (values 1 + (values 2 + (values 3 + 0))) =
    values 0 + values 1 + values 2 + values 3
  ring1

/-- The original integer fold of a constant family is that constant times its finite count. -/
theorem sumFin_const_int (count : Nat) (value : Int) :
    sumFin (fun _ : Fin count => value) = value * (count : Int) := by
  induction count with
  | zero =>
      change (0 : Int) = value * 0
      ring1
  | succ count previous =>
      rewrite [sumFin_succ, previous]
      change value + value * (count : Int) = value * ((count : Int) + 1)
      ring1

end Purelib.Algebra.FiniteSum.Fin

end
