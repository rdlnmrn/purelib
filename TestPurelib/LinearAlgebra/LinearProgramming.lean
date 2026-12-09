module

import Purelib.LinearAlgebra.LinearProgramming.Lexicographic
meta import Purelib.LinearAlgebra.LinearProgramming.Lexicographic
import Purelib.LinearAlgebra.LinearProgramming.Duality
meta import Purelib.LinearAlgebra.LinearProgramming.Duality
import Purelib.LinearAlgebra.LinearProgramming.Stiemke
meta import Purelib.LinearAlgebra.LinearProgramming.Stiemke
import Purelib.LinearAlgebra.LinearProgramming.Simplex
meta import Purelib.LinearAlgebra.LinearProgramming.Simplex
import Purelib.LinearAlgebra.LinearProgramming.RowBasis
meta import Purelib.LinearAlgebra.LinearProgramming.RowBasis

/-! Exact simplex regressions, including the degenerate cycling example of Beale. -/

namespace TestPurelib.LinearAlgebra.LinearProgramming

open Purelib.LinearAlgebra.LinearProgramming
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Fin (addCases addCases_right)

private def beale : Program 3 7 :=
  { matrix := fun i => addCases (rightSize := 3) (leftSize := 4) (fun j =>
      match i.val, j.val with
      | 0, 0 => 1 | 0, 1 => -11 | 0, 2 => -5 | 0, _ => 18
      | 1, 0 => 1 | 1, 1 => -3 | 1, 2 => -1 | 1, _ => 2
      | _, 0 => 1 | _, _ => 0) (fun k => if i = k then 1 else 0)
    rhs := fun i => if i.val = 2 then 1 else 0
    cost := fun j => match j.val with
      | 0 => -10 | 1 => 57 | 2 => 9 | 3 => 24 | _ => 0 }

private def bealeStart : Dictionary beale 3 :=
  (RowBasis.identity beale (Fin.natAdd 4)
    (fun i k => by unfold beale; dsimp only; rw [addCases_right])
    (fun i => by
      change 0 ≤ if i.val = 2 then (1 : Rational) else 0
      split <;> decide +kernel)).dictionary

private def bealeOptimal : Bool :=
  match solveBland bealeStart with
  | .optimal x y _ =>
    decide (dot beale.cost x.point = -1) && decide (dot y.point beale.rhs = -1) &&
      decide (x.point 0 = 1) && decide (x.point 2 = 1)
  | .unbounded .. => false

#guard bealeOptimal

private def redundant : Program 3 2 :=
  { matrix := fun i j => if i.val = j.val then -1 else 0
    rhs := fun i => if i.val = 0 then -2 else 0
    cost := fun j => if j.val = 0 then 3 else 1 }

private def redundantOptimal : Bool :=
  match solveLP redundant with
  | .optimal x y _ =>
    decide (x.point 0 = 2) && decide (x.point 1 = 0) && decide (dot y.point redundant.rhs = 6)
  | _ => false

private def impossible : Program 1 1 :=
  { matrix := fun _ _ => 1, rhs := fun _ => -1, cost := fun _ => 0 }

private def separated : Bool :=
  match solveLP impossible with
  | .infeasible f => decide (0 ≤ f.multiplier 0) && decide (dot f.multiplier impossible.rhs < 0)
  | _ => false

private def freeRay : Program 1 1 :=
  { matrix := fun _ _ => 0, rhs := fun _ => 0, cost := fun _ => -1 }

private def unbounded : Bool :=
  match solveLP freeRay with
  | .unbounded x ray => decide (x.point 0 = 0) && decide (ray.vector 0 = 1)
  | _ => false

#guard redundantOptimal
#guard separated
#guard unbounded

private def farkasNegative : Bool :=
  match farkas_decide impossible.matrix impossible.rhs with
  | .inr f => decide (dot f.multiplier impossible.rhs < 0)
  | .inl _ => false

private def stiemkePositive : Bool :=
  let M := fun (_ : Fin 1) (j : Fin 2) => if j.val = 0 then (1 : Rational) else -1
  match stiemke_decide M with
  | .inl q => decide (0 < q.point 0) && decide (q.point 0 = q.point 1)
  | .inr _ => false

private def stiemkeSeparated : Bool :=
  let M := fun (_ : Fin 1) (j : Fin 2) => if j.val = 0 then (0 : Rational) else 1
  match stiemke_decide M with
  | .inr s => decide (s.index.val = 1) && decide (0 < s.multiplier 0)
  | .inl _ => false

#guard farkasNegative
#guard stiemkePositive
#guard stiemkeSeparated

private def tiedLexRatios : Bool :=
  let rhs := fun _ : Fin 2 => (0 : Rational)
  let col := fun _ : Fin 2 => (1 : Rational)
  let picked := LexRHS.leavingRow (LexRHS.initial rhs) col (LexRHS.initialInverse rhs)
    ⟨0, by decide +kernel⟩
  decide (picked.index = 1)

#guard tiedLexRatios

example (p : Program 1 1) (x : p.PrimalSolution) (y : p.DualSolution) :
    ((∀ other, p.Feasible other → dot p.cost x.point ≤ dot p.cost other) ∧
      (∀ other, p.DualFeasible other → dot other p.rhs ≤ dot y.point p.rhs)) ↔
      dot p.cost x.point = dot y.point p.rhs :=
  lp_strong_duality_iff x y

example : Nonempty impossible.PrimalSolution ↔ IsEmpty impossible.FarkasCertificate :=
  farkas_iff impossible

example (M : Fin 1 → Fin 2 → Rational) : Nonempty (PositiveKernel M) ↔ IsEmpty (RowSeparation M) :=
  stiemke_iff M

example (opt : redundant.OptimalPair) (j : Fin 2) :
    opt.primal.point j * (redundant.cost j - dot opt.dual.point (fun i => redundant.matrix i j)) = 0 :=
  opt.complementary_slackness j

end TestPurelib.LinearAlgebra.LinearProgramming
