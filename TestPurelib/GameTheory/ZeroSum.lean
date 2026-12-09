module

import Purelib.GameTheory.ZeroSum
meta import Purelib.GameTheory.ZeroSum

/-! Exact minimax values and both optimal strategies in four finite matrix games. -/

namespace TestPurelib.GameTheory.ZeroSum

open Purelib.GameTheory
open Purelib.Data.Rat.Fraction (Rational)

private def saddleGame (i j : Fin 2) : Rational :=
  match i.val, j.val with
  | 0, 0 => 1 | 0, _ => 2 | _, 0 => 0 | _, _ => -1

private def pennies (i j : Fin 2) : Rational := if i = j then 1 else -1

private def cyclicGame (i j : Fin 3) : Rational := if i = j then 0 else if i.val = (j.val + 1) % 3 then 1 else -1

private def asymmetric (i j : Fin 2) : Rational :=
  match i.val, j.val with
  | 0, 0 => 4 | 0, _ => 0 | _, 0 => -1 | _, _ => 2

private def fair : SimplexVector 2 := ⟨fun _ => 1 / 2, by decide +kernel, by decide +kernel⟩
private def thirds : SimplexVector 3 := ⟨fun _ => 1 / 3, by decide +kernel, by decide +kernel⟩

private def weightedRow : SimplexVector 2 :=
  ⟨fun i => if i.val = 0 then 3 / 7 else 4 / 7, by decide +kernel, by decide +kernel⟩

private def weightedColumn : SimplexVector 2 :=
  ⟨fun i => if i.val = 0 then 2 / 7 else 5 / 7, by decide +kernel, by decide +kernel⟩

private def saddleAnswer : MinimaxSolution saddleGame := ⟨.pure 0, .pure 0, 1, by decide +kernel, by decide +kernel⟩
private def penniesAnswer : MinimaxSolution pennies := ⟨fair, fair, 0, by decide +kernel, by decide +kernel⟩
private def cyclicAnswer : MinimaxSolution cyclicGame := ⟨thirds, thirds, 0, by decide +kernel, by decide +kernel⟩
private def asymmetricAnswer : MinimaxSolution asymmetric :=
  ⟨weightedRow, weightedColumn, 8 / 7, by decide +kernel, by decide +kernel⟩

private def agrees {m n : Nat} (A : Fin m → Fin n → Rational) (hm : 0 < m) (hn : 0 < n)
    (expected : MinimaxSolution A) : Bool :=
  let actual := von_neumann_minimax A hm hn
  decide (actual.value = expected.value) &&
    (List.ofFn actual.row.weight == List.ofFn expected.row.weight) &&
    (List.ofFn actual.column.weight == List.ofFn expected.column.weight)

#guard agrees saddleGame (by decide) (by decide) saddleAnswer
#guard agrees pennies (by decide) (by decide) penniesAnswer
#guard agrees cyclicGame (by decide) (by decide) cyclicAnswer
#guard agrees asymmetric (by decide) (by decide) asymmetricAnswer

example : NashEquilibrium pennies (fun i j => -pennies i j) fair fair :=
  (minimax_iff_nash pennies fair fair).mp ⟨0, penniesAnswer.upper, penniesAnswer.lower⟩

example : asymmetricAnswer.transpose.value = -(8 / 7 : Rational) :=
  asymmetricAnswer.transpose_value

example : (asymmetricAnswer.affine (by decide +kernel : (0 : Rational) ≤ 7) 1).value = 9 :=
  (asymmetricAnswer.affine_value (by decide +kernel : (0 : Rational) ≤ 7) 1).trans (by decide +kernel)

example {B : Fin 2 → Fin 2 → Rational} (h : ∀ i j, pennies i j ≤ B i j) (solB : MinimaxSolution B) :
    0 ≤ solB.value :=
  penniesAnswer.value_mono h solB

end TestPurelib.GameTheory.ZeroSum
