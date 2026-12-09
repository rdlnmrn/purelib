module

public import Purelib.LinearAlgebra.LinearProgramming.PhaseOne
import Purelib.Algebra.Group.Basic
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! Strong duality, complementary slackness, and the exact Farkas alternative. -/

public section

namespace Purelib.LinearAlgebra.LinearProgramming

open Purelib.Data.Rat.Fraction
open Purelib.Algebra.FiniteSum.Fin

variable {m n : Nat}

namespace Program

/-- A feasible dual multiplier excludes every strictly improving recession ray. -/
theorem DualSolution.excludesRay {p : Program m n} (y : p.DualSolution) (ray : p.RecessionRay) : False := by
  have lower := dot_le y.feasible ray.nonnegative
  have zero : dot (fun j => dot y.point (fun i => p.matrix i j)) ray.vector = 0 :=
    (dot_transpose p.matrix y.point ray.vector).trans (dot_zero_of_right y.point ray.kernel)
  exact ray.improves.not_ge (zero.symm.trans_le lower)

set_option genInjectivity false in
/-- A primal and dual optimizer for the same program with a common attained objective. -/
structure OptimalPair (p : Program m n) where
  /-- The attaining primal point. -/
  primal : p.PrimalSolution
  /-- The attaining dual multiplier. -/
  dual : p.DualSolution
  /-- Both feasible points attain the same objective. -/
  matched : dot p.cost primal.point = dot dual.point p.rhs

namespace OptimalPair

variable {p : Program m n} (opt : p.OptimalPair)

/-- The primal point in an optimal pair minimizes cost over all feasible primal points. -/
theorem primal_optimal {other : Fin n → Rational} (ho : p.Feasible other) :
    dot p.cost opt.primal.point ≤ dot p.cost other :=
  p.optimal_of_equal opt.dual.feasible opt.matched ho

/-- The dual multiplier in an optimal pair maximizes the dual objective over all dual-feasible multipliers. -/
theorem dual_optimal {other : Fin m → Rational} (ho : p.DualFeasible other) :
    dot other p.rhs ≤ dot opt.dual.point p.rhs :=
  p.dual_optimal_of_equal opt.primal.feasible opt.matched ho

/-- Any two optimal pairs of the same linear program attain the same optimal value. -/
theorem value_eq (other : p.OptimalPair) : dot p.cost opt.primal.point = dot p.cost other.primal.point :=
  le_antisymm (opt.primal_optimal other.primal.feasible) (other.primal_optimal opt.primal.feasible)

end OptimalPair

/-- Compute a matching pair of optimizers given only that both sides are feasible.

Feasibility rules out the two failure certificates. The simplex solver supplies both optimizers. -/
def solveFeasible (p : Program m n) (primal : Nonempty p.PrimalSolution) (dual : Nonempty p.DualSolution) :
    p.OptimalPair :=
  match solveLP p with
  | .optimal x y matched => ⟨x, y, matched⟩
  | .infeasible f => (primal.elim fun x => f.excludes x.feasible).elim
  | .unbounded _ ray => (dual.elim fun y => y.excludesRay ray).elim

end Program

/-- A feasible primal and dual pair attain the same value exactly when complementary slackness holds. -/
theorem complementary_slackness_iff {p : Program m n} (x : p.PrimalSolution) (y : p.DualSolution) :
    dot p.cost x.point = dot y.point p.rhs ↔
      ∀ j, x.point j * (p.cost j - dot y.point (fun i => p.matrix i j)) = 0 := by
  let slack := fun j => p.cost j - dot y.point (fun i => p.matrix i j)
  have gap := p.objectiveGap x.feasible.2 y.point
  constructor
  · intro matched j
    have zero : dot slack x.point = 0 := gap.symm.trans (matched ▸ sub_self _)
    have nn (k : Fin n) : 0 ≤ slack k * x.point k :=
      Order.Arithmetic.mul_nonneg_direct (Order.Arithmetic.sub_nonneg_direct (y.feasible k)) (x.feasible.1 k)
    exact (Purelib.Data.Rat.Fraction.mul_comm _ _).trans (le_antisymm
      ((Purelib.Algebra.FiniteSum.Rational.Order.weight_le_sum _ nn j).trans_eq zero) (nn j))
  · intro tight
    exact Algebra.Group.eq_of_sub_eq_zero (gap.trans ((sumFin_congr fun j =>
      (Purelib.Data.Rat.Fraction.mul_comm _ _).trans (tight j)).trans sumFin_zero))

/-- Every optimal pair satisfies coordinatewise complementary slackness. -/
theorem Program.OptimalPair.complementary_slackness {p : Program m n} (opt : p.OptimalPair) (j : Fin n) :
    opt.primal.point j * (p.cost j - dot opt.dual.point (fun i => p.matrix i j)) = 0 :=
  (complementary_slackness_iff opt.primal opt.dual).mp opt.matched j

/-- Strong duality characterizes joint primal and dual optimality by zero duality gap.

The reverse direction follows from weak duality; the forward direction uses two-phase simplex on the
feasible program to equate both optima to the solver's common value. -/
theorem lp_strong_duality_iff {p : Program m n} (x : p.PrimalSolution) (y : p.DualSolution) :
    ((∀ other, p.Feasible other → dot p.cost x.point ≤ dot p.cost other) ∧
      (∀ other, p.DualFeasible other → dot other p.rhs ≤ dot y.point p.rhs)) ↔
      dot p.cost x.point = dot y.point p.rhs := by
  constructor
  · rintro ⟨hx, hy⟩
    let opt := p.solveFeasible ⟨x⟩ ⟨y⟩
    have primalEq : dot p.cost x.point = dot p.cost opt.primal.point :=
      le_antisymm (hx _ opt.primal.feasible) (opt.primal_optimal x.feasible)
    have dualEq : dot opt.dual.point p.rhs = dot y.point p.rhs :=
      le_antisymm (hy _ opt.dual.feasible) (opt.dual_optimal y.feasible)
    exact primalEq.trans (opt.matched.trans dualEq)
  · intro matched
    exact ⟨fun _ ho => p.optimal_of_equal y.feasible matched ho,
      fun _ ho => p.dual_optimal_of_equal x.feasible matched ho⟩

/-- Decide whether the right-hand side is a nonnegative combination of the columns,
returning its coefficients or a separating row multiplier. -/
def farkas_decide (A : Fin m → Fin n → Rational) (b : Fin m → Rational) :
    Sum (Program.mk A b (fun _ => 0)).PrimalSolution (Program.mk A b (fun _ => 0)).FarkasCertificate :=
  match solveLP (Program.mk A b (fun _ => 0)) with
  | .optimal x _ _ => .inl x
  | .unbounded base _ => .inl base
  | .infeasible certificate => .inr certificate

/-- The feasible and separating alternatives of Farkas' lemma are mutually exclusive. -/
theorem farkas_exclusive {p : Program m n} (x : p.PrimalSolution) (f : p.FarkasCertificate) : False :=
  f.excludes x.feasible

/-- Primal feasibility holds precisely when no Farkas separating multiplier exists. -/
theorem farkas_iff (p : Program m n) : Nonempty p.PrimalSolution ↔ IsEmpty p.FarkasCertificate := by
  constructor
  · rintro ⟨x⟩
    exact ⟨fun f => farkas_exclusive x f⟩
  · intro none
    cases h : farkas_decide p.matrix p.rhs with
    | inl x => exact ⟨⟨x.point, x.feasible⟩⟩
    | inr f => exact (none.false ⟨f.multiplier, f.onColumns, f.onRhs⟩).elim

/-- A Farkas separating multiplier exists precisely when the primal system has no feasible point. -/
theorem farkasCertificate_iff (p : Program m n) : Nonempty p.FarkasCertificate ↔ IsEmpty p.PrimalSolution := by
  constructor
  · rintro ⟨f⟩
    exact ⟨fun x => farkas_exclusive x f⟩
  · intro none
    cases h : farkas_decide p.matrix p.rhs with
    | inl x => exact (none.false ⟨x.point, x.feasible⟩).elim
    | inr f => exact ⟨⟨f.multiplier, f.onColumns, f.onRhs⟩⟩

end Purelib.LinearAlgebra.LinearProgramming

end
