module

public import Purelib.LinearAlgebra.LinearProgramming.Duality
import Purelib.Data.Fin.Check
import Purelib.LinearAlgebra.LinearProgramming.StandardForm
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! The strict positive-kernel alternative for a rational matrix, by coordinatewise Farkas tests. -/

public section

namespace Purelib.LinearAlgebra.LinearProgramming

open Purelib.Data.Rat.Fraction
open Purelib.Algebra.FiniteSum.Fin

variable {m n : Nat} (M : Fin m → Fin n → Rational)

set_option genInjectivity false in
/-- A strictly positive rational vector annihilated by each displayed row. -/
structure PositiveKernel where
  /-- The rational kernel coordinates. -/
  point : Fin n → Rational
  /-- Each original coordinate is strictly positive. -/
  positive : ∀ j, 0 < point j
  /-- The vector solves the original homogeneous equations. -/
  kernel : ∀ i, dot (M i) point = 0

set_option genInjectivity false in
/-- A nonnegative vector in the row space with a displayed strictly positive coordinate. -/
structure RowSeparation where
  /-- Multipliers producing the nonnegative row-space vector. -/
  multiplier : Fin m → Rational
  /-- A coordinate with strictly positive value. -/
  index : Fin n
  /-- All coordinates of the row combination are nonnegative. -/
  nonnegative : ∀ j, 0 ≤ dot multiplier (fun i => M i j)
  /-- The displayed coordinate proves that the row combination is nonzero. -/
  positive : 0 < dot multiplier (fun i => M i index)

namespace Stiemke

set_option genInjectivity false in
private structure Coordinate (k : Fin n) where
  point : Fin n → Rational
  nonnegative : ∀ j, 0 ≤ point j
  kernel : ∀ i, dot (M i) point = 0
  lower : 1 ≤ point k

private def extend {s : Nat} (head : Rational) (tail : Fin s → Rational) : Fin (s + 1) → Rational :=
  Fin.cases head tail

private theorem split_dot {s : Nat} (head : Rational) (tail : Fin s → Rational) (x : Fin (s + 1) → Rational) :
    dot (extend head tail) x = head * x 0 + dot tail (fun j => x j.succ) :=
  sumFin_succ _

private theorem split_dot_right {s : Nat} (x : Fin (s + 1) → Rational) (head : Rational) (tail : Fin s → Rational) :
    dot x (extend head tail) = x 0 * head + dot (fun i => x i.succ) tail :=
  sumFin_succ _

private def system (k : Fin n) : Program (m + 1) (n + 1) :=
  { matrix := Fin.cases (extend (-1) (fun j => if j = k then 1 else 0))
      (fun i => extend 0 (M i))
    rhs := extend 1 (fun _ => 0)
    cost := fun _ => 0 }

private def readPrimal (k : Fin n) (x : (system M k).PrimalSolution) : Coordinate M k :=
  let q := fun j : Fin n => x.point j.succ
  have first : (-1) * x.point 0 + q k = 1 := by
    have eq := x.feasible.2 0
    change dot (extend (-1) (fun j => if j = k then 1 else 0)) x.point = 1 at eq
    rw [split_dot, dot_unit_left] at eq
    exact eq
  { point := q, nonnegative := fun j => x.feasible.1 j.succ
    kernel := fun i => by
      have row := x.feasible.2 i.succ
      change dot (extend 0 (M i)) x.point = 0 at row
      rw [split_dot, Purelib.Data.Rat.Fraction.Field.zero_mul_direct, zero_add] at row
      exact row
    lower := by
      have balance : q k = 1 + x.point 0 := by
        calc
          _ = ((-1) * x.point 0 + q k) + x.point 0 := by ring1
          _ = _ := congrArg (fun a => a + x.point 0) first
      have bound := Order.Arithmetic.add_le_add_direct (le_refl (1 : Rational)) (x.feasible.1 0)
      rw [add_zero] at bound
      exact bound.trans_eq balance.symm }

private def readSeparation (k : Fin n) (f : (system M k).FarkasCertificate) : RowSeparation M :=
  let θ := fun i : Fin m => f.multiplier i.succ
  let slackMultiplier := f.multiplier 0
  have zero : dot θ (fun _ => 0) = 0 :=
    dot_zero_of_right θ (fun _ => rfl)
  have negative : slackMultiplier < 0 := by
    have rhs := f.onRhs
    change dot f.multiplier (extend 1 (fun _ => 0)) < 0 at rhs
    rw [split_dot_right, mul_one, show dot (fun i => f.multiplier i.succ) (fun _ => 0) = 0 from zero,
      add_zero] at rhs
    exact rhs
  have bound (j : Fin n) : 0 ≤ slackMultiplier * (if j = k then 1 else 0) + dot θ (fun i => M i j) := by
    have h := f.onColumns j.succ
    have eq : dot f.multiplier (fun i => (system M k).matrix i j.succ) =
        slackMultiplier * (if j = k then 1 else 0) + dot θ (fun i => M i j) := sumFin_succ _
    exact h.trans_eq eq
  have positive : 0 < dot θ (fun i => M i k) := by
    have h := bound k
    rw [ite_eq_left rfl, mul_one] at h
    have strict := Order.Arithmetic.add_lt_add_right_direct negative (dot θ (fun i => M i k))
    rw [zero_add] at strict
    exact h.trans_lt strict
  { multiplier := θ, index := k, positive
    nonnegative := fun j => by
      by_cases same : j = k
      · subst j; exact positive.le
      · have h := bound j
        rw [ite_eq_right same, Purelib.Data.Rat.Fraction.Field.mul_zero_direct, zero_add] at h
        exact h }

private def test (k : Fin n) : Sum (Coordinate M k) (RowSeparation M) :=
  let S := system M k
  match farkas_decide S.matrix S.rhs with
  | .inl x => .inl (readPrimal M k x)
  | .inr f => .inr (readSeparation M k f)

/-- Sum one homogeneous vector for each marked coordinate to make every coordinate strictly positive. -/
private def combine (w : (k : Fin n) → Coordinate M k) : PositiveKernel M :=
  { point := fun j => sumFin (fun k => (w k).point j)
    positive := fun j => lt_of_lt_of_le (by decide +kernel : (0 : Rational) < 1)
      ((w j).lower.trans (Purelib.Algebra.FiniteSum.Rational.Order.weight_le_sum _ (fun k => (w k).nonnegative j) j))
    kernel := fun i => by
      calc
        _ = sumFin (fun j => sumFin (fun k => M i j * (w k).point j)) :=
          sumFin_congr fun j => (sumFin_mul_left _ _).symm
        _ = sumFin (fun k => dot (M i) (w k).point) := sumFin_swap _
        _ = 0 := (sumFin_congr fun k => (w k).kernel i).trans sumFin_zero }

end Stiemke

/-- Decide Stiemke's alternative by requiring each coordinate in turn to reach one with a nonnegative slack. -/
def stiemke_decide : Sum (PositiveKernel M) (RowSeparation M) :=
  match Data.Fin.collect _ (Stiemke.test M) with
  | .inl witnesses => .inl (Stiemke.combine M witnesses)
  | .inr separator => .inr separator

/-- A positive kernel vector and a nonzero nonnegative row-space vector cannot coexist. -/
theorem stiemke_exclusive (q : PositiveKernel M) (s : RowSeparation M) : False := by
  let col := fun j => dot s.multiplier (fun i => M i j)
  have zero : dot col q.point = 0 := (dot_transpose M s.multiplier q.point).trans
    (dot_zero_of_right s.multiplier q.kernel)
  have bound := Purelib.Algebra.FiniteSum.Rational.Order.weight_le_sum (fun j => col j * q.point j)
    (fun j => Order.Arithmetic.mul_nonneg_direct (s.nonnegative j) (q.positive j).le) s.index
  have pos := Order.Arithmetic.mul_pos_direct s.positive (q.positive s.index)
  exact pos.not_ge (bound.trans_eq zero)

/-- A strictly positive kernel vector exists precisely when no nonnegative nonzero row combination exists. -/
theorem stiemke_iff : Nonempty (PositiveKernel M) ↔ IsEmpty (RowSeparation M) := by
  constructor
  · rintro ⟨q⟩
    exact ⟨fun s => stiemke_exclusive M q s⟩
  · intro none
    cases stiemke_decide M with
    | inl q => exact ⟨q⟩
    | inr s => exact (none.false s).elim

/-- A nonnegative nonzero row combination exists precisely when no strictly positive kernel vector exists. -/
theorem rowSeparation_iff : Nonempty (RowSeparation M) ↔ IsEmpty (PositiveKernel M) := by
  constructor
  · rintro ⟨s⟩
    exact ⟨fun q => stiemke_exclusive M q s⟩
  · intro none
    cases stiemke_decide M with
    | inl q => exact (none.false q).elim
    | inr s => exact ⟨s⟩

end Purelib.LinearAlgebra.LinearProgramming
