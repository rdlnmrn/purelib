module

public import Purelib.LinearAlgebra.LinearProgramming.Tableau
import Purelib.LinearAlgebra.LinearProgramming.Direction
import Purelib.Data.Fin.Minimum
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! Bland's pivot rule, certified Phase-II simplex steps, and linear-program outcome certificates. -/

public section

namespace Purelib.LinearAlgebra.LinearProgramming

open Purelib.Data.Rat.Fraction
open Purelib.Data.Fin
open Purelib.Algebra.FiniteSum.Fin

variable {m n r : Nat}

namespace Tableau

variable (T : Tableau m n r)

/-- The amount by which the entering coordinate rises before a row becomes tight.
The pivot rule compares this value only for strictly positive entering coefficients. -/
@[expose] def ratio (e : Fin n) (i : Fin m) : Rational := T.rhs i / T.matrix i e

/-- A Bland pivot minimizes the entering label, then the leaving ratio, then the leaving basic label. -/
structure BlandPivot (e : Fin n) (l : Fin m) : Prop where
  /-- The entering variable strictly improves the objective. -/
  negative : T.reducedCost e < 0
  /-- Every improving variable has at least this label. -/
  first : ∀ j, T.reducedCost j < 0 → e.val ≤ j.val
  /-- The leaving row has a positive coefficient. -/
  positive : 0 < T.matrix l e
  /-- The leaving ratio is least among rows with positive coefficients. -/
  minimum : ∀ i, 0 < T.matrix i e → T.ratio e l ≤ T.ratio e i
  /-- Tied eligible rows are ordered by their basic variable's label. -/
  tie : ∀ i, 0 < T.matrix i e → T.ratio e l = T.ratio e i → (T.basis l).val ≤ (T.basis i).val

private def before (e : Fin n) (i j : Fin m) : Prop :=
  T.ratio e i < T.ratio e j ∨ (T.ratio e i = T.ratio e j ∧ (T.basis i).val ≤ (T.basis j).val)

private instance (e : Fin n) : DecidableRel (T.before e) :=
  fun _ _ => inferInstanceAs (Decidable (_ < _ ∨ (_ = _ ∧ _ ≤ _)))

private theorem before_total (e : Fin n) (i j : Fin m) : T.before e i j ∨ T.before e j i := by
  rcases lt_trichotomy (T.ratio e i) (T.ratio e j) with lt | eq | gt
  · exact .inl (.inl lt)
  · rcases Nat.le_total (T.basis i).val (T.basis j).val with le | ge
    · exact .inl (.inr ⟨eq, le⟩)
    · exact .inr (.inr ⟨eq.symm, ge⟩)
  · exact .inr (.inl gt)

private theorem before_trans (e : Fin n) (i j k : Fin m) (h : T.before e i j) (g : T.before e j k) :
    T.before e i k := by
  rcases h with lt | ⟨eq, le⟩
  · rcases g with lt' | ⟨eq', _⟩
    · exact .inl (lt_trans lt lt')
    · exact .inl (eq' ▸ lt)
  · rcases g with lt' | ⟨eq', le'⟩
    · exact .inl (eq.symm ▸ lt')
    · exact .inr ⟨eq.trans eq', Nat.le_trans le le'⟩

set_option genInjectivity false in
/-- Inspecting a dictionary yields an optimality test, an unbounded direction test, or a Bland pivot. -/
inductive BlandChoice where
  /-- All reduced costs are nonnegative. -/
  | optimal (costs : ∀ j, 0 ≤ T.reducedCost j)
  /-- An improving column has no positive coefficient that could limit its increase. -/
  | unbounded (e : Fin n) (negative : T.reducedCost e < 0) (column : ∀ i, T.matrix i e ≤ 0)
  /-- Both an entering and a leaving variable were selected. -/
  | pivot (e : Fin n) (l : Fin m) (rule : T.BlandPivot e l)

/-- Compute the next Bland step by inspecting the finite columns and then the eligible rows. -/
def blandChoice : T.BlandChoice :=
  match Minimum.first (fun j => T.reducedCost j < 0) with
  | .absent excluded => .optimal (fun j => le_of_not_gt (excluded j))
  | .found e negative first =>
    match Minimum.choose (fun i => 0 < T.matrix i e) (T.before e) (T.before_total e) (T.before_trans e) with
    | .absent excluded => .unbounded e negative (fun i => le_of_not_gt (excluded i))
    | .found l positive least => .pivot e l {
        negative, first, positive
        minimum := fun i hi => (least i hi).elim (fun lt => lt.le) (fun pair => pair.1.le)
        tie := fun i hi eq => (least i hi).elim (fun lt => (lt.ne eq).elim) (fun pair => pair.2) }

end Tableau

namespace Program

variable (p : Program r n)

set_option genInjectivity false in
/-- A nonnegative point satisfying every original equation. -/
structure PrimalSolution where
  /-- The exact vector of decision variables. -/
  point : Fin n → Rational
  /-- The original primal conditions hold for the displayed vector. -/
  feasible : p.Feasible point

set_option genInjectivity false in
/-- A row multiplier satisfying the original dual bounds. -/
structure DualSolution where
  /-- The multipliers in original row order. -/
  point : Fin r → Rational
  /-- The dual inequalities hold at the displayed vector. -/
  feasible : p.DualFeasible point

set_option genInjectivity false in
/-- A nonnegative homogeneous direction that strictly decreases the original cost. -/
structure RecessionRay where
  /-- The original variable coordinates per unit advance. -/
  vector : Fin n → Rational
  /-- Increasing along the ray preserves nonnegativity. -/
  nonnegative : ∀ j, 0 ≤ vector j
  /-- Increasing along the ray preserves the original equations. -/
  kernel : ∀ i, dot (p.matrix i) vector = 0
  /-- Each unit advance strictly lowers the objective. -/
  improves : dot p.cost vector < 0

set_option genInjectivity false in
/-- A feasible linear program terminates with attaining primal and dual vectors or an improving ray. -/
inductive PhaseTwoResult where
  /-- The displayed primal and dual solutions attain the same value. -/
  | optimal (primal : p.PrimalSolution) (dual : p.DualSolution) (value : dot p.cost primal.point = dot dual.point p.rhs)
  /-- Travel from the displayed feasible point along the displayed improving ray. -/
  | unbounded (base : p.PrimalSolution) (ray : p.RecessionRay)

set_option genInjectivity false in
/-- A separating combination of the original rows, nonnegative on columns and negative on the right-hand side. -/
structure FarkasCertificate where
  /-- The separating multiplier in the original row order. -/
  multiplier : Fin r → Rational
  /-- The coefficient of every original variable is nonnegative. -/
  onColumns : ∀ j, 0 ≤ dot multiplier (fun i => p.matrix i j)
  /-- The required value on the right-hand side is strictly negative. -/
  onRhs : dot multiplier p.rhs < 0

/-- A separating row multiplier rules out every feasible primal point. -/
theorem FarkasCertificate.excludes {p : Program r n} (f : p.FarkasCertificate)
    {x : Fin n → Rational} (feasible : p.Feasible x) : False := by
  have nonnegative : 0 ≤ dot (fun j => dot f.multiplier (fun i => p.matrix i j)) x :=
    Purelib.Algebra.FiniteSum.Rational.Order.weight_sum_nonnegative _
      (fun j => Order.Arithmetic.mul_nonneg_direct (f.onColumns j) (feasible.1 j))
  exact f.onRhs.not_ge (nonnegative.trans_eq (p.pair_equations feasible.2 f.multiplier))

set_option genInjectivity false in
/-- The three possible certified outcomes of an arbitrary standard-form minimization problem. -/
inductive LPResult where
  /-- Feasible primal and dual points attain the same value. -/
  | optimal (primal : p.PrimalSolution) (dual : p.DualSolution) (value : dot p.cost primal.point = dot dual.point p.rhs)
  /-- A row multiplier separates the right-hand side from all nonnegative combinations of columns. -/
  | infeasible (certificate : p.FarkasCertificate)
  /-- From the displayed feasible point the recession direction lowers cost by a strict amount. -/
  | unbounded (base : p.PrimalSolution) (ray : p.RecessionRay)

/-- Return either feasible Phase-II outcome under the general linear-program result type. -/
def PhaseTwoResult.toLPResult {p : Program r n} : p.PhaseTwoResult → p.LPResult
  | .optimal x y value => .optimal x y value
  | .unbounded x d => .unbounded x d

end Program

set_option genInjectivity false in
/-- A feasible canonical dictionary representing the same original program throughout Phase II. -/
structure Dictionary (p : Program r n) (m : Nat) where
  /-- The current simplex tableau. -/
  tableau : Tableau m n r
  /-- Row and cost readback to the original equations. -/
  represents : tableau.Represents p
  /-- The basic columns and costs have canonical form. -/
  canonical : tableau.Canonical
  /-- All basic coordinates are nonnegative. -/
  feasible : tableau.Feasible

namespace Dictionary

variable {p : Program r n} (D : Dictionary p m)

/-- Exchange the two columns selected by Bland's rule, retaining all feasibility and readback proofs. -/
@[expose] def advance {e : Fin n} {l : Fin m} (rule : D.tableau.BlandPivot e l) : Dictionary p m :=
  { tableau := D.tableau.pivot l e rule.positive.ne'
    represents := D.represents.pivot l e rule.positive.ne'
    canonical := D.canonical.pivot l e rule.positive.ne'
    feasible := D.feasible.pivot e l rule.positive rule.minimum }

/-- One exact Phase-II step reads a certified terminal answer or returns the next feasible dictionary. -/
def step : Sum p.PhaseTwoResult (Dictionary p m) :=
  let T := D.tableau
  let base : p.PrimalSolution := ⟨T.basicSolution, T.basicSolution_feasible D.represents D.canonical D.feasible⟩
  match T.blandChoice with
  | .optimal costs => .inl (.optimal base ⟨T.dualMultiplier, D.represents.dualFeasible costs⟩
      ((T.basicSolution_value D.represents D.canonical).trans D.represents.objective))
  | .unbounded e negative column => .inl (.unbounded base
      ⟨T.direction e, T.direction_nonnegative e column, D.represents.direction_kernel D.canonical e,
        (D.represents.direction_cost D.canonical e).symm ▸ negative⟩)
  | .pivot _ _ rule => .inr (D.advance rule)

/-- When the pivot tests select two columns, the next step returns that exchange. -/
theorem step_of_pivot {e : Fin n} {l : Fin m} (rule : D.tableau.BlandPivot e l)
    (h : D.tableau.blandChoice = .pivot e l rule) : D.step = .inr (D.advance rule) := by
  unfold step
  dsimp only
  rw [h]

/-- A continuing step exchanges exactly the columns from a certified Bland pivot. -/
theorem advance_of_step {next : Dictionary p m} (h : D.step = .inr next) :
    ∃ e l, ∃ rule : D.tableau.BlandPivot e l, next = D.advance rule := by
  unfold step at h
  dsimp only at h
  split at h
  · contradiction
  · contradiction
  · cases h
    exact ⟨_, _, by assumption, rfl⟩

end Dictionary

end Purelib.LinearAlgebra.LinearProgramming

end
