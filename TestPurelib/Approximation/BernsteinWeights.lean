module

import Purelib.Approximation.Rational.Bernstein.Weights
import Purelib.Polynomial.Ascending.Rational.Bernstein.Basis

/-! # Ordinary-import Bernstein weight checks -/

namespace TestPurelib.Approximation.BernsteinWeights

open Purelib.Approximation.Rational.Bernstein
open Purelib.Polynomial.Ascending.Rational.Bernstein
open Purelib.Data.Rat

/-- The degree-zero weight is one at any input. -/
example (t : Fraction.Rational) : Basis.weight 0 t 0 = 1 := by
  change t ^ 0 * (1 - t) ^ 0 * ((Nat.choose 0 0 : Nat) : Fraction.Rational) = 1
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul]

/-- The ordered weights sum to one at either unit endpoint. -/
example (n : Nat) :
    Purelib.Algebra.FiniteSum.Fin.sumFin (Basis.weight n 0) = 1 ∧
      Purelib.Algebra.FiniteSum.Fin.sumFin (Basis.weight n 1) = 1 :=
  ⟨Basis.sum_weight n 0, Basis.sum_weight n 1⟩

/-- Both endpoints retain their respective original endpoint indices in every degree. -/
example (n : Nat) : Basis.weight n 0 0 = 1 ∧ Basis.weight n 1 (Fin.last n) = 1 :=
  ⟨Basis.weight_zero_first n, Basis.weight_one_last n⟩

/-- Interior indices carry zero weight at either unit endpoint in this finite grid. -/
example : Basis.weight 4 0 1 = 0 ∧ Basis.weight 4 1 3 = 0 := by
  constructor <;> decide +kernel

/-- The original grid's exact second moment holds at every rational parameter. -/
example (n : Nat) (positive : 0 < n) (t : Fraction.Rational) :
    Purelib.Algebra.FiniteSum.Fin.sumFin (fun k : Fin (n + 1) => Basis.weight n t k *
      (Purelib.Approximation.Rational.Grid.Unit.node n k - t) *
      (Purelib.Approximation.Rational.Grid.Unit.node n k - t)) = t * (1 - t) / n :=
  Weights.variance_eq n positive t

/-- A computed finite degree pays every positive rational tolerance on the whole unit interval. -/
example (tolerance : Fraction.Rational) (positive : 0 < tolerance)
    (t : Fraction.Rational) (inside : 0 ≤ t ∧ t ≤ 1) :
    Purelib.Algebra.FiniteSum.Fin.sumFin (fun k : Fin (Weights.degree tolerance + 1) =>
      Basis.weight (Weights.degree tolerance) t k *
        (Purelib.Approximation.Rational.Grid.Unit.node (Weights.degree tolerance) k - t) *
        (Purelib.Approximation.Rational.Grid.Unit.node (Weights.degree tolerance) k - t)) ≤ tolerance :=
  Weights.variance_le_tolerance tolerance positive t inside

end TestPurelib.Approximation.BernsteinWeights
