module

import Purelib.GameTheory.Basic
meta import Purelib.GameTheory.Bimatrix.LemkeHowson

/-! Exact Lemke–Howson equilibria in coordination, dominance, mixed and degenerate games. -/

namespace TestPurelib.GameTheory.LemkeHowson

open Purelib.GameTheory
open Purelib.GameTheory.Bimatrix
open Purelib.Data.Rat.Fraction (Rational)

private def thirds : SimplexVector 3 := ⟨fun _ => 1 / 3, by decide +kernel, by decide +kernel⟩

private def dilemma (i j : Fin 2) : Rational :=
  match i.val, j.val with
  | 0, 0 => 3 | 0, _ => 0 | _, 0 => 5 | _, _ => 1

private def battle (i j : Fin 2) : Rational := if i = j then (if i.val = 0 then 2 else 1) else 0

private def partner (i j : Fin 2) : Rational := if i = j then (if i.val = 0 then 1 else 2) else 0

private def stag (i j : Fin 2) : Rational := if i.val = 0 then (if j.val = 0 then 4 else 0) else 3

private def cycleGame (i j : Fin 3) : Rational := if i = j then 0 else if i.val = (j.val + 1) % 3 then 1 else -1

private def duplicated (i : Fin 3) (_ : Fin 2) : Rational := if i.val = 2 then 2 else 0

private def degenerateColumn (i : Fin 3) (j : Fin 2) : Rational := if i.val = 2 ∧ j.val = 1 then 1 else 0

private def dilemmaAnswer : NashSolution dilemma (fun i j => dilemma j i) :=
  ⟨.pure 1, .pure 1, ⟨by decide +kernel, by decide +kernel⟩⟩

private def battleFirst : NashSolution battle partner :=
  ⟨.pure 0, .pure 0, ⟨by decide +kernel, by decide +kernel⟩⟩

private def battleSecond : NashSolution battle partner :=
  ⟨.pure 1, .pure 1, ⟨by decide +kernel, by decide +kernel⟩⟩

private def stagAnswer : NashSolution stag (fun i j => stag j i) :=
  ⟨.pure 0, .pure 0, ⟨by decide +kernel, by decide +kernel⟩⟩

private def cyclicAnswer : NashSolution cycleGame (fun i j => -cycleGame i j) :=
  ⟨thirds, thirds, ⟨by decide +kernel, by decide +kernel⟩⟩

private def degenerateAnswer : NashSolution duplicated degenerateColumn :=
  ⟨.pure 2, .pure 1, ⟨by decide +kernel, by decide +kernel⟩⟩

private def agrees {m n : Nat} {A B : Fin m → Fin n → Rational} (actual expected : NashSolution A B) : Bool :=
  (List.ofFn actual.row.weight == List.ofFn expected.row.weight) &&
    (List.ofFn actual.column.weight == List.ofFn expected.column.weight)

#guard agrees (lemkeHowson (by decide) (by decide) _ _) dilemmaAnswer
#guard agrees (lemkeHowson_at 0 (by decide) (by decide) _ _) battleFirst
#guard agrees (lemkeHowson_at 1 (by decide) (by decide) _ _) battleSecond
#guard agrees (lemkeHowson (by decide) (by decide) _ _) stagAnswer
#guard agrees (lemkeHowson (by decide) (by decide) _ _) cyclicAnswer
#guard agrees (lemkeHowson (by decide) (by decide) _ _) degenerateAnswer

example : rowPayoff cycleGame thirds 0 = bilinearPayoff cycleGame thirds thirds :=
  nashEquilibrium_row_support cyclicAnswer.equilibrium 0 (by decide +kernel)

example : NashEquilibrium (fun i j => 2 * battle i j + 3) (fun i j => 5 * partner i j - 1) (.pure 0) (.pure 0) :=
  (nashEquilibrium_affine battle partner (.pure 0) (.pure 0)
    (by decide +kernel) (by decide +kernel) (fun _ => 3) (fun _ => -1)).mpr battleFirst.equilibrium

example : NashEquilibrium (fun j i => partner i j) (fun j i => battle i j) (.pure 0) (.pure 0) :=
  (nashEquilibrium_swap battle partner (.pure 0) (.pure 0)).mp battleFirst.equilibrium

end TestPurelib.GameTheory.LemkeHowson
