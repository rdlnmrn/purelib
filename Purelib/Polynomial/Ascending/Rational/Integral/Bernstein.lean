module

public import Purelib.Polynomial.Ascending.Rational.Bernstein
public import Purelib.Polynomial.Ascending.Rational.Integral
import Purelib.Algebra.FiniteSum.Prefix
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Grid.Uniform
import Purelib.Data.Rat.Rounding.Floor
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-! # Exact polynomial integration by elevated Bernstein coefficients -/

namespace Purelib.Polynomial.Ascending.Rational.Integral

open Purelib.Algebra.FiniteSum
open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Polynomial.Ascending.Rational.Basic (CoefficientPolynomial)

/-- Reading the integrated list at one sums each original coefficient divided by its shifted degree. -/
private theorem integrated_at_one (coefficients : List Rational) (offset : Nat) :
    Evaluation.scalarEvalCoefficients 1 (Antiderivative.integrateCoefficients offset coefficients) =
      sumFin (fun i : Fin coefficients.length =>
        Basic.coefficientCoefficients coefficients i.val / (offset + i.val : Nat)) := by
  induction coefficients generalizing offset with
  | nil => rfl
  | cons head tail previous =>
      rw [sumFin_succ]
      change head / offset + 1 * Evaluation.scalarEvalCoefficients 1
        (Antiderivative.integrateCoefficients (offset + 1) tail) =
          head / offset + sumFin (fun i : Fin tail.length =>
            Basic.coefficientCoefficients tail i.val / (offset + (i.val + 1) : Nat))
      rw [one_mul, previous]
      apply congrArg (fun tailValue => head / offset + tailValue)
      apply sumFin_congr
      intro i
      rw [show offset + 1 + i.val = offset + (i.val + 1) by omega0]

/-- The unit-interval integral is the sum of the exact monomial moments of the original coefficients. -/
private theorem unit_eq_moments (polynomial : CoefficientPolynomial) :
    (definiteIntegral polynomial ⟨0, 0⟩ ⟨1, 0⟩).re =
      sumFin (fun i : Fin polynomial.coefficients.length =>
        Basic.coefficient polynomial i.val / (1 + i.val : Nat)) := by
  rw [definiteIntegral_real]
  change (0 + 1 * Evaluation.scalarEvalCoefficients 1
    (Antiderivative.integrateCoefficients 1 polynomial.coefficients)) -
    (0 + 0 * Evaluation.scalarEvalCoefficients 0
      (Antiderivative.integrateCoefficients 1 polynomial.coefficients)) = _
  rw [integrated_at_one]
  change _ = sumFin (fun i : Fin polynomial.coefficients.length =>
    Basic.coefficientCoefficients polynomial.coefficients i.val / (1 + i.val : Nat))
  ring1

public section

/-- The exact integral on `[0,1]` is the mean of the coefficients at any sufficient Bernstein degree. -/
theorem definiteIntegral_unit_eq_bernsteinAverage (polynomial : CoefficientPolynomial) (degree : Nat)
    (enough : ∀ k : Fin polynomial.coefficients.length, degree < k.val →
      Basic.coefficient polynomial k.val = 0) :
    (definiteIntegral polynomial ⟨0, 0⟩ ⟨1, 0⟩).re =
      sumFin (fun i : Fin (degree + 1) => Bernstein.coefficient polynomial degree i.val) / (degree + 1 : Nat) := by
  rw [unit_eq_moments]
  symm
  change sumFin (fun i : Fin (degree + 1) =>
    sumFin (fun j : Fin polynomial.coefficients.length =>
      Basic.coefficient polynomial j.val * Bernstein.monomialCoefficient degree i.val j.val)) *
    ((degree + 1 : Nat) : Rational)⁻¹ = _
  rw [sumFin_swap, ← sumFin_mul_right]
  apply sumFin_congr
  intro j
  rw [sumFin_mul_left]
  by_cases within : j.val ≤ degree
  · calc
      _ = Basic.coefficient polynomial j.val *
        (sumFin (fun i : Fin (degree + 1) => Bernstein.monomialCoefficient degree i.val j.val) /
          (degree + 1 : Nat)) := by
        rw [Fraction.Field.div_eq_mul_inv_direct, mul_assoc]
      _ = _ := by
        rw [Bernstein.average_monomialCoefficient degree j.val within, Nat.add_comm 1 j.val]
        rw [Fraction.Field.div_eq_mul_inv_direct (1 : Rational), one_mul]
        rfl
  · rw [enough j (Nat.lt_of_not_ge within), Fraction.Field.zero_mul_direct,
      Fraction.Field.zero_mul_direct, Fraction.Field.zero_div_direct]

/-- A pointwise upper bound on `[0,1]` bounds the exact integral there by finite degree elevation. -/
theorem definiteIntegral_unit_le (polynomial : CoefficientPolynomial) (upper : Rational)
    (bounded : ∀ x : Rational, 0 ≤ x → x ≤ 1 → Evaluation.scalarEval x polynomial ≤ upper) :
    (definiteIntegral polynomial ⟨0, 0⟩ ⟨1, 0⟩).re ≤ upper := by
  apply Arithmetic.le_of_not_gt_direct
  intro contrary
  let value := (definiteIntegral polynomial ⟨0, 0⟩ ⟨1, 0⟩).re
  let gap := value - upper
  have gapPos : 0 < gap := Arithmetic.sub_pos_direct contrary
  let cost := Bernstein.elevationCost polynomial
  have costNonnegative : 0 ≤ cost :=
    Purelib.Algebra.FiniteSum.Rational.Order.weight_sum_nonnegative _
      (fun _ => Arithmetic.mul_nonneg_direct (Arithmetic.abs_nonneg_direct _) (Arithmetic.sq_nonneg_direct _))
  have costLt : cost < cost + 1 :=
    (show cost = (0 : Rational) + cost by ring1).trans_lt
      ((Arithmetic.add_lt_add_right_direct (by decide : (0 : Rational) < 1) cost).trans_eq (by ring1))
  let ceiling := Rounding.Floor.ceilNat ((cost + 1) / gap)
  let slack := ceiling + 1
  let degree := polynomial.coefficients.length + slack
  have slackPos : 0 < slack := Nat.zero_lt_succ _
  have slackPositive := Fraction.Cast.Order.natCast_pos_direct slackPos
  have requested := Rounding.Floor.le_natCast_ceilNat_of_nonneg
    (Field.div_nonneg_direct (costNonnegative.trans costLt.le) gapPos.le)
  have ceilingLe : ((ceiling : Nat) : Rational) ≤ (slack : Rational) :=
    Fraction.Cast.Order.natCast_le_direct (Nat.le_succ _)
  have costPaid := (Field.div_le_iff_pos gapPos).mp (requested.trans ceilingLe)
  have errorLt : cost / slack < gap := (Field.div_lt_iff_pos slackPositive).mpr
    ((costLt.trans_le costPaid).trans_eq (by ring1))
  have degreePos : 0 < degree := by dsimp only [degree]; omega0
  let elevatedBound := upper + cost / slack
  have perCoefficient (index : Fin (degree + 1)) :
      Bernstein.coefficient polynomial degree index.val ≤ elevatedBound := by
    have grid := Grid.Uniform.point_bounds degreePos (Nat.le_of_lt_succ index.isLt)
    have elevated := Bernstein.coefficient_le_grid_add polynomial degree slack slackPos (Nat.le_succ _) index
    exact elevated.trans (Arithmetic.add_le_add_direct (bounded _ grid.1 grid.2) (Basic.le_refl _))
  have sumBound := Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget.sumFin_le perCoefficient
  have count : sumFin (fun _ : Fin (degree + 1) => elevatedBound) =
      elevatedBound * ((degree + 1 : Nat) : Rational) := by
    calc
      _ = sumFin (fun _ : Fin (degree + 1) => elevatedBound * (1 : Rational)) :=
        sumFin_congr (fun _ => (Fraction.Field.mul_one_direct _).symm)
      _ = _ := by
        rw [sumFin_mul_left, Prefix.sumFin_eq_prefixSum (degree + 1) (fun _ => (1 : Rational)),
          Prefix.prefixSum_one]
  rw [count] at sumBound
  have averageBound := (Field.div_le_iff_pos
    (Fraction.Cast.Order.natCast_pos_direct (Nat.zero_lt_succ degree))).mpr sumBound
  have exactBound : value ≤ elevatedBound :=
    (definiteIntegral_unit_eq_bernsteinAverage polynomial degree
      (fun k outside => False.elim (by have := k.isLt; dsimp only [degree] at outside; omega0))).trans_le averageBound
  have strictBound : elevatedBound < value :=
    (Arithmetic.add_lt_add_left_direct errorLt upper).trans_eq (by
      change upper + (value - upper) = value
      ring1)
  exact (not_lt_of_ge exactBound) strictBound

end

end Purelib.Polynomial.Ascending.Rational.Integral
