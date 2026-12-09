module

public import Purelib.LinearAlgebra.LinearProgramming.RowBasis
import Purelib.LinearAlgebra.LinearProgramming.BlockPairing
import Purelib.LinearAlgebra.LinearProgramming.Direction
import Purelib.LinearAlgebra.LinearProgramming.Simplex
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! The sign-normalized Phase-I auxiliary program, its Bland optimum, and Farkas separation. -/

public section

namespace Purelib.LinearAlgebra.LinearProgramming.Program

open Purelib.Data.Rat.Fraction
open Purelib.Algebra.FiniteSum.Fin

variable {m n : Nat} (p : Program m n)

/-- Flip precisely the equations with negative original right-hand side. -/
@[expose] def rowSign (i : Fin m) : Rational := if p.rhs i < 0 then -1 else 1

private theorem rowSign_cancel (i : Fin m) (v : Rational) : p.rowSign i * (p.rowSign i * v) = v := by
  unfold rowSign
  by_cases h : p.rhs i < 0
  · rw [ite_eq_left h]; ring1
  · rw [ite_eq_right h]; ring1

private theorem signed_row (i : Fin m) (x : Fin n → Rational) :
    dot (fun j => p.rowSign i * p.matrix i j) x = p.rowSign i * dot (p.matrix i) x :=
  (sumFin_congr fun _ => Purelib.Data.Rat.Fraction.mul_assoc _ _ _).trans (sumFin_mul_left _ _)

/-- The Phase-I objective is the sum of the nonnegative artificial variables. -/
@[expose] def auxiliary : Program m (n + m) :=
  { matrix := fun i => Data.Fin.addCases (fun j => p.rowSign i * p.matrix i j)
      (fun k => if i = k then 1 else 0)
    rhs := fun i => p.rowSign i * p.rhs i
    cost := Data.Fin.addCases (fun _ => 0) (fun _ => 1) }

/-- The artificial columns form a unit basis and the signed right-hand sides are nonnegative. -/
def auxiliaryStart : Dictionary p.auxiliary m :=
  (RowBasis.identity p.auxiliary (Fin.natAdd n) (fun i k =>
    Data.Fin.addCases_right (fun j => p.rowSign i * p.matrix i j) (fun t => if i = t then 1 else 0) k)
    (fun i => by
      change 0 ≤ (if p.rhs i < 0 then (-1 : Rational) else 1) * p.rhs i
      by_cases negative : p.rhs i < 0
      · rw [ite_eq_left negative, show (-1 : Rational) * p.rhs i = -(p.rhs i) by ring1]
        have pos := Order.Arithmetic.neg_lt_neg_direct negative
        rw [show -(0 : Rational) = 0 by decide +kernel] at pos
        exact pos.le
      · rw [ite_eq_right negative, Purelib.Data.Rat.Fraction.one_mul]
        exact le_of_not_gt negative)).dictionary

private theorem auxiliary_cost (x : Fin (n + m) → Rational) :
    dot p.auxiliary.cost x = sumFin (fun i => x (Fin.natAdd n i)) := by
  change dot (Data.Fin.addCases _ _) x = _
  rw [dot_blocks_left, dot_comm (fun _ => 0), dot_zero_of_right _ (fun _ => rfl), zero_add]
  exact sumFin_congr fun _ => Purelib.Data.Rat.Fraction.one_mul _

/-- Every nonnegative augmented vector has nonnegative auxiliary cost. -/
theorem auxiliary_cost_nonneg {x : Fin (n + m) → Rational} (nonnegative : ∀ j, 0 ≤ x j) :
    0 ≤ dot p.auxiliary.cost x := by
  rw [p.auxiliary_cost]
  exact Purelib.Algebra.FiniteSum.Rational.Order.weight_sum_nonnegative _ (fun i => nonnegative _)

/-- At auxiliary cost zero each individual nonnegative artificial coordinate vanishes. -/
theorem artificial_zero {x : Fin (n + m) → Rational} (nonnegative : ∀ j, 0 ≤ x j)
    (zero : dot p.auxiliary.cost x = 0) (i : Fin m) : x (Fin.natAdd n i) = 0 := by
  apply le_antisymm _ (nonnegative _)
  exact (Purelib.Algebra.FiniteSum.Rational.Order.weight_le_sum _ (fun k => nonnegative (Fin.natAdd n k)) i).trans_eq
    ((p.auxiliary_cost x).symm.trans zero)

/-- A vector satisfies the original equations precisely when extending it by zero artificial values
satisfies the auxiliary equations. -/
theorem auxiliary_equations (x : Fin n → Rational) :
    (∀ i, dot (p.matrix i) x = p.rhs i) ↔
    ∀ i, dot (p.auxiliary.matrix i) (Data.Fin.addCases x (fun _ => 0)) = p.auxiliary.rhs i := by
  have evaluated (i : Fin m) : dot (p.auxiliary.matrix i) (Data.Fin.addCases x (fun _ => 0)) =
      p.rowSign i * dot (p.matrix i) x := by
    change dot (Data.Fin.addCases _ _) (Data.Fin.addCases _ _) = _
    rw [dot_blocks_left]
    have leftPart : dot (fun j => p.rowSign i * p.matrix i j)
        (fun j => Data.Fin.addCases x (fun _ => 0) (Fin.castAdd m j)) =
        p.rowSign i * dot (p.matrix i) x :=
      (sumFin_congr fun j => congrArg (_ * ·) (Data.Fin.addCases_left x (fun _ => 0) j)).trans (p.signed_row i x)
    have rightPart : dot (fun k : Fin m => if i = k then (1 : Rational) else 0)
        (fun k => Data.Fin.addCases x (fun _ => 0) (Fin.natAdd n k)) = 0 :=
      dot_zero_of_right _ (fun k => Data.Fin.addCases_right x (fun _ => 0) k)
    rw [leftPart, rightPart, add_zero]
  constructor
  · intro h i
    exact (evaluated i).trans (congrArg (fun v => p.rowSign i * v) (h i))
  · intro h i
    have signed := (evaluated i).symm.trans (h i)
    exact (p.rowSign_cancel i _).symm.trans
      ((congrArg (fun v => p.rowSign i * v) signed).trans (p.rowSign_cancel i _))

/-- Solve the auxiliary program, retaining the final dictionary with its optimal reduced costs.
A recession direction of negative cost would have a negative sum of nonnegative artificial coordinates. -/
def auxiliaryOptimum : {D : Dictionary p.auxiliary m // ∀ j, 0 ≤ D.tableau.reducedCost j} :=
  let run := p.auxiliaryStart.runBland
  let D := run.last
  match h : D.tableau.blandChoice with
  | .optimal costs => ⟨D, costs⟩
  | .unbounded e negative column => False.elim <|
      negative.not_ge ((D.represents.direction_cost D.canonical e) ▸
        p.auxiliary_cost_nonneg (D.tableau.direction_nonnegative e column))
  | .pivot e l rule => False.elim <| by
      have eq := (D.step_of_pivot rule h).symm.trans run.stopped
      contradiction

/-- Remove row sign flips and reverse the auxiliary dual bound to obtain a separating multiplier. -/
def farkasOfPositive (D : Dictionary p.auxiliary m) (costs : ∀ j, 0 ≤ D.tableau.reducedCost j)
    (positive : 0 < D.tableau.objective) : p.FarkasCertificate :=
  let u := D.tableau.dualMultiplier
  let y := fun i => -(u i * p.rowSign i)
  have flip (v : Fin m → Rational) : dot y v = - dot u (fun i => p.rowSign i * v i) := by
    calc
      _ = sumFin (fun i => -(u i * (p.rowSign i * v i))) := sumFin_congr fun i =>
        show -(u i * p.rowSign i) * v i = _ by ring1
      _ = _ := sumFin_neg _
  { multiplier := y
    onColumns := fun j => by
      have bound := D.represents.dualFeasible costs (Fin.castAdd m j)
      have col : dot u (fun i => p.auxiliary.matrix i (Fin.castAdd m j)) =
          dot u (fun i => p.rowSign i * p.matrix i j) := sumFin_congr fun i =>
        congrArg (fun v => u i * v) (Data.Fin.addCases_left (fun t => p.rowSign i * p.matrix i t)
          (fun k => if i = k then 1 else 0) j)
      have cost : p.auxiliary.cost (Fin.castAdd m j) = 0 := Data.Fin.addCases_left (fun _ => 0) (fun _ => 1) j
      change dot u _ ≤ _ at bound
      rw [col, cost] at bound
      have pos := Order.Arithmetic.neg_le_neg_direct bound
      rw [show -(0 : Rational) = 0 by decide +kernel] at pos
      exact (flip _).symm ▸ pos
    onRhs := by
      have pos := Order.Arithmetic.neg_lt_neg_direct positive
      rw [D.represents.objective, show -(0 : Rational) = 0 by decide +kernel] at pos
      exact (flip _).symm ▸ pos }

/-- A zero auxiliary objective gives zero in every basic artificial row. -/
theorem zero_artificial_rhs (D : Dictionary p.auxiliary m) (zero : D.tableau.objective = 0)
    (i : Fin m) {k : Fin m} (art : D.tableau.basis i = Fin.natAdd n k) : D.tableau.rhs i = 0 := by
  have feasible := D.tableau.basicSolution_feasible D.represents D.canonical D.feasible
  have cost := (D.tableau.basicSolution_value D.represents D.canonical).trans zero
  calc
    _ = D.tableau.basicSolution (D.tableau.basis i) := (D.canonical.scatter_basic _ i).symm
    _ = _ := (congrArg D.tableau.basicSolution art).trans (p.artificial_zero feasible.1 cost k)

end Purelib.LinearAlgebra.LinearProgramming.Program

end
