module

public import Purelib.LinearAlgebra.LinearProgramming.StandardForm
public import Purelib.Data.Rat.Fraction.Order.Field
public import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Algebra.FiniteSum.Rational.Order

/-! Finite rational probability vectors, their normalization and weighted means. -/

public section

namespace Purelib.GameTheory

open Purelib.Data.Rat
open Fraction
open Purelib.Algebra.FiniteSum.Fin
open Purelib.LinearAlgebra.LinearProgramming

variable {n : Nat}

set_option genInjectivity false in
/-- A finite rational strategy distributes unit mass over the displayed pure actions. -/
structure SimplexVector (n : Nat) where
  /-- The probability of each pure action. -/
  weight : Fin n → Rational
  /-- Every weight is nonnegative. -/
  nonneg : ∀ i, 0 ≤ weight i
  /-- The displayed weights sum to one. -/
  sum_one : sumFin weight = 1

namespace SimplexVector

/-- A unit-mass vector has at least one coordinate. -/
theorem size_pos (p : SimplexVector n) : 0 < n := by
  cases n with
  | zero => exact ((by decide +kernel : (0 : Rational) ≠ 1) p.sum_one).elim
  | succ k => exact Nat.zero_lt_succ k

/-- Put all probability on one displayed action. -/
@[expose] def pure (a : Fin n) : SimplexVector n :=
  { weight := fun i => if i = a then 1 else 0
    nonneg := fun i => by split <;> decide +kernel
    sum_one := sumFin_ite_eq a (fun _ => (1 : Rational)) }

/-- Divide nonnegative weights by their positive total, retaining the normalization proof. -/
@[expose] def normalize (v : Fin n → Rational) (nonnegative : ∀ i, 0 ≤ v i) (positive : 0 < sumFin v) :
    SimplexVector n :=
  let total := sumFin v
  { weight := fun i => v i * total⁻¹
    nonneg := fun i => Order.Arithmetic.mul_nonneg_direct (nonnegative i) (Order.Field.inv_pos_direct positive).le
    sum_one := (sumFin_mul_right v total⁻¹).trans (Fraction.Field.mul_inv_cancel total positive.ne') }

/-- The payoff of a family of pure actions against the strategy's weights. -/
@[expose] def mean (p : SimplexVector n) (v : Fin n → Rational) : Rational := dot v p.weight

/-- A pure strategy reads the payoff at its chosen action. -/
theorem mean_pure (a : Fin n) (v : Fin n → Rational) : (pure a).mean v = v a :=
  dot_unit_right v a

/-- The mean of a pointwise sum is the sum of the means. -/
theorem mean_add (p : SimplexVector n) (u v : Fin n → Rational) :
    p.mean (fun i => u i + v i) = p.mean u + p.mean v :=
  (sumFin_congr fun i => _root_.add_mul (u i) (v i) (p.weight i)).trans (sumFin_add _ _)

/-- Coordinatewise equal values have the same probability-weighted mean. -/
theorem mean_congr (p : SimplexVector n) {u v : Fin n → Rational} (eq : ∀ i, u i = v i) :
    p.mean u = p.mean v := sumFin_congr fun i => congrArg (· * p.weight i) (eq i)

/-- A positive value of positive weight forces a strictly positive mean for a nonnegative family. -/
theorem mean_pos_of (p : SimplexVector n) {v : Fin n → Rational} (nn : ∀ i, 0 ≤ v i) (i : Fin n)
    (pos : 0 < v i) (possible : 0 < p.weight i) : 0 < p.mean v :=
  (Order.Arithmetic.mul_pos_direct pos possible).trans_le (Algebra.FiniteSum.Rational.Order.weight_le_sum
    (fun j => v j * p.weight j) (fun j => Order.Arithmetic.mul_nonneg_direct (nn j) (p.nonneg j)) i)

/-- Scaling every coordinate scales the weighted mean. -/
theorem mean_scale (p : SimplexVector n) (c : Rational) (v : Fin n → Rational) :
    p.mean (fun i => c * v i) = c * p.mean v :=
  (sumFin_congr fun i => Fraction.mul_assoc c (v i) (p.weight i)).trans (sumFin_mul_left _ _)

/-- Negating every value negates its probability-weighted mean. -/
theorem mean_neg (p : SimplexVector n) (v : Fin n → Rational) :
    p.mean (fun i => -v i) = -p.mean v :=
  (sumFin_congr fun i => _root_.neg_mul (v i) (p.weight i)).trans (sumFin_neg _)

/-- A constant payoff equals its mean. -/
theorem mean_const (p : SimplexVector n) (c : Rational) : p.mean (fun _ => c) = c := by
  change sumFin (fun i => c * p.weight i) = c
  rw [sumFin_mul_left, p.sum_one, mul_one]

/-- A uniform upper bound on pure payoffs bounds their mean. -/
theorem mean_le (p : SimplexVector n) {v : Fin n → Rational} {c : Rational} (h : ∀ i, v i ≤ c) : p.mean v ≤ c :=
  (dot_le h p.nonneg).trans_eq (p.mean_const c)

/-- A uniform lower bound on pure payoffs bounds their mean from below. -/
theorem le_mean (p : SimplexVector n) {v : Fin n → Rational} {c : Rational} (h : ∀ i, c ≤ v i) : c ≤ p.mean v :=
  (p.mean_const c).symm.trans_le (dot_le h p.nonneg)

/-- A constant change to all pure payoffs shifts their mean by that constant. -/
theorem mean_shift (p : SimplexVector n) (v : Fin n → Rational) (c : Rational) :
    p.mean (fun i => v i + c) = p.mean v + c :=
  (p.mean_add v (fun _ => c)).trans (congrArg (p.mean v + ·) (p.mean_const c))

/-- Normalization divides every expected payoff by the same total weight. -/
theorem mean_normalize (v : Fin n → Rational) (nn : ∀ i, 0 ≤ v i) (pos : 0 < sumFin v)
    (a : Fin n → Rational) : (normalize v nn pos).mean a = dot a v * (sumFin v)⁻¹ :=
  (sumFin_congr fun i => (Fraction.mul_assoc (a i) (v i) _).symm).trans (sumFin_mul_right _ _)

end SimplexVector

end Purelib.GameTheory
