module

public import Purelib.Topology.Chern.Analytic.PrincipalLogarithm.Argument
public import Purelib.Topology.Chern.RayCocycle
import Purelib.Algebra.Squares.Equality
import Purelib.Data.Gaussian.Field
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! Exact quarter-turn rotation of finite polygon and Cayley arguments. -/

public section
namespace Purelib.Topology.Chern.Analytic.PrincipalLogarithm

open Purelib.Data.Gaussian
open Basic (Canonical)
open Constants (imaginaryUnit)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open RayCocycle

private theorem rotated_coordinates (z : Canonical) :
    (imaginaryUnit * z).re = -z.im ∧ (imaginaryUnit * z).im = z.re := by
  constructor
  · change 0 * z.re - 1 * z.im = -z.im
    ring1
  · change 0 * z.im + 1 * z.re = z.re
    ring1

private theorem above {y : Rational} (south : y < 0) : 0 < -y :=
  (by decide : (0 : Rational) = -0).trans_lt (Arithmetic.neg_lt_neg_direct south)

private theorem below {y : Rational} (north : 0 < y) : -y < 0 :=
  (Arithmetic.neg_lt_neg_direct north).trans_eq (by decide : -(0 : Rational) = 0)

private def turns (x y : Rational) : Int := if x < 0 then if y < 0 then 0 else 1 else 0

private theorem quarter_sheet (z : Canonical) : rayCocycle imaginaryUnit z = turns z.re z.im := by
  have rotated := rotated_coordinates z
  rw [rayCocycle, show rayRegion imaginaryUnit = .upper by decide, turns]
  by_cases west : z.re < 0
  · have target : rayRegion (imaginaryUnit * z) = .lower := by
      rw [rayRegion, rotated.2, ite_eq_right (not_lt_of_gt west), ite_eq_left west]
    rw [ite_eq_left west, target, rayRegion]
    by_cases south : z.im < 0
    · rw [ite_eq_right (not_lt_of_gt south), ite_eq_left south, ite_eq_left south]
    · rw [ite_eq_right south, ite_eq_right south, ite_eq_left west]
      by_cases north : 0 < z.im
      · rw [ite_eq_left north]
      · rw [ite_eq_right north]
  · rw [ite_eq_right west]
    by_cases east : 0 < z.re
    · have target : rayRegion (imaginaryUnit * z) = .upper := by rw [rayRegion, rotated.2, ite_eq_left east]
      rw [target]
      cases rayRegion z <;> rfl
    · have zero := le_antisymm (le_of_not_gt east) (le_of_not_gt west)
      by_cases north : 0 < z.im
      · have target : rayRegion (imaginaryUnit * z) = .upper := by
          rw [rayRegion, rotated.1, rotated.2, zero, ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _),
            ite_eq_left (below north)]
        rw [target]
        cases rayRegion z <;> rfl
      · have orig : rayRegion z = if z.im < 0 then .lower else .posReal := by
          rw [rayRegion, ite_eq_right north, ite_eq_right west]
        rw [orig]
        by_cases south : z.im < 0
        · rw [ite_eq_left south]
        · rw [ite_eq_right south]

private def horizontalPhase (x y p : Rational) : Rational :=
  if 0 < x then 0 else if y < 0 then -p else p

private def verticalPhase (y p : Rational) : Rational := if 0 < y then p / 2 else -(p / 2)

private def cartesian (x y : Rational) (n : Nat) : Rational :=
  if y ^ 2 ≤ x ^ 2 then slopeAngle (y / x) n + horizontalPhase x y (polygonPi n)
  else slopeAngle (-(x / y)) n + verticalPhase y (polygonPi n)

private theorem argument_cartesian {z : Canonical} (nz : z ≠ 0) (n : Nat) : argument z n = cartesian z.re z.im n := by
  rw [argument_at nz, coordinates_axis, coordinates_slope, cartesian]
  by_cases hor : z.im ^ 2 ≤ z.re ^ 2
  · rw [ite_eq_left hor, ite_eq_left hor, ite_eq_left hor, horizontalPhase]
    by_cases east : 0 < z.re
    · rw [ite_eq_left east, ite_eq_left east]; rfl
    · rw [ite_eq_right east, ite_eq_right east]
      split <;> rfl
  · rw [ite_eq_right hor, ite_eq_right hor, ite_eq_right hor, verticalPhase]
    split <;> rfl

private theorem phases_horizontal (x y p : Rational) (nz : x ≠ 0) :
    verticalPhase x p = p / 2 + horizontalPhase x y p - 2 * p * ((turns x y : Int) : Rational) := by
  rw [verticalPhase, horizontalPhase, turns]
  rcases lt_or_gt_of_ne nz with west | east
  · simp only [ite_eq_left west, ite_eq_right (not_lt_of_gt west)]
    by_cases south : y < 0
    · rw [ite_eq_left south, ite_eq_left south, show ((0 : Int) : Rational) = 0 by decide]
      calc
        -(p / 2) = p / 2 + -(p / 2 + p / 2) := by ring1
        _ = _ := by rw [Fraction.Field.two_halves]; ring1
    · rw [ite_eq_right south, ite_eq_right south, show ((1 : Int) : Rational) = 1 by decide]
      have twice := Fraction.Field.two_halves p
      calc
        -(p / 2) = p / 2 - (p / 2 + p / 2) := by ring1
        _ = _ := by rw [twice]; ring1
  · simp only [ite_eq_left east, ite_eq_right (not_lt_of_gt east), show ((0 : Int) : Rational) = 0 by decide]
    ring1

private theorem phases_vertical (x y p : Rational) (nz : y ≠ 0) :
    horizontalPhase (-y) x p = p / 2 + verticalPhase y p - 2 * p * ((turns x y : Int) : Rational) := by
  rw [verticalPhase, horizontalPhase, turns]
  rcases lt_or_gt_of_ne nz with south | north
  · rw [ite_eq_left (above south), ite_eq_right (not_lt_of_gt south), ite_eq_left south]
    split <;> change 0 = p / 2 + -(p / 2) - 2 * p * 0 <;> ring1
  · rw [ite_eq_right (not_lt_of_gt (below north)), ite_eq_left north, ite_eq_right (not_lt_of_gt north),
      Fraction.Field.two_halves]
    by_cases west : x < 0
    · rw [ite_eq_left west, ite_eq_left west, show ((1 : Int) : Rational) = 1 by decide]; ring1
    · rw [ite_eq_right west, ite_eq_right west, show ((0 : Int) : Rational) = 0 by decide]; ring1

private theorem eighth_phases (p : Rational) :
    let q := p / 4
    let h := p / 2
    (q + 0 = -q + h) ∧ (q + -p = -q + -h) ∧ (-q + 0 = q + -h) ∧ (-q + p = q + h) := by
  dsimp only
  have half : p / 4 + p / 4 = p / 2 := by
    rw [show p / 4 = (p / 2) / 2 by
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      rw [show (4 : Rational)⁻¹ = (2 : Rational)⁻¹ * (2 : Rational)⁻¹ by decide]
      ring1]
    exact Fraction.Field.two_halves _
  have full := Fraction.Field.two_halves p
  generalize eqQ : p / 4 = q at half ⊢
  generalize eqH : p / 2 = h at half full ⊢
  rw [← full, ← half]
  exact ⟨by ring1, by ring1, by ring1, by ring1⟩

private theorem div_neg (x y : Rational) : x / -y = -(x / y) := by
  simp only [Fraction.Field.div_eq_mul_inv_direct, Fraction.inv_neg]
  ring1

private theorem neg_div (x y : Rational) : -x / y = -(x / y) := by
  simp only [Fraction.Field.div_eq_mul_inv_direct]; ring1

private theorem diagonal_axes (x y : Rational) (nz : x ≠ 0) (tie : y ^ 2 = x ^ 2) (n : Nat) :
    slopeAngle (y / x) n + horizontalPhase x y (polygonPi n) =
      slopeAngle (-(x / y)) n + verticalPhase y (polygonPi n) := by
  have self : x / x = 1 := Fraction.Field.mul_inv_cancel x nz
  have pos : slopeAngle 1 n = polygonPi n / 4 := by rw [slopeAngle, ite_eq_left rfl]
  have neg : slopeAngle (-1) n = -(polygonPi n / 4) := (slopeAngle_neg 1 n).trans (congrArg Neg.neg pos)
  have fractions := eighth_phases (polygonPi n)
  rcases Purelib.Algebra.Squares.Equality.eq_or_eq_neg_of_sq_eq_sq tie with same | opposite
  · rw [same, self, pos, neg, horizontalPhase, verticalPhase]
    rcases lt_or_gt_of_ne nz with west | east
    · rw [ite_eq_right (not_lt_of_gt west), ite_eq_left west, ite_eq_right (not_lt_of_gt west)]
      exact fractions.2.1
    · rw [ite_eq_left east, ite_eq_left east]
      exact fractions.1
  · rw [opposite, neg_div, div_neg, self, neg_neg, pos, neg, horizontalPhase, verticalPhase]
    rcases lt_or_gt_of_ne nz with west | east
    · rw [ite_eq_right (not_lt_of_gt west), ite_eq_right (not_lt_of_gt (above west)), ite_eq_left (above west)]
      exact fractions.2.2.2
    · rw [ite_eq_left east, ite_eq_right (not_lt_of_gt (below east))]
      exact fractions.2.2.1

private theorem vertical_at (x y : Rational) (nz : y ≠ 0) (dominant : x ^ 2 ≤ y ^ 2) (n : Nat) :
    cartesian x y n = slopeAngle (-(x / y)) n + verticalPhase y (polygonPi n) := by
  rw [cartesian]
  by_cases hor : y ^ 2 ≤ x ^ 2
  · rw [ite_eq_left hor]
    have tie := le_antisymm hor dominant
    have nx : x ≠ 0 := fun h => nz ((Arithmetic.sq_eq_zero_direct y).mp
      (tie.trans ((congrArg (· ^ 2) h).trans (by decide))))
    exact diagonal_axes x y nx tie n
  · rw [ite_eq_right hor]

/-- A positive quarter-turn rotates every finite argument exactly, including axis and diagonal ties.

The ray cocycle accounts for crossing the negative real cut. -/
theorem argument_mul_i {z : Canonical} (nz : z ≠ 0) (n : Nat) :
    argument (imaginaryUnit * z) n =
      argument imaginaryUnit n + argument z n - 2 * polygonPi n * ((rayCocycle imaginaryUnit z : Int) : Rational) := by
  have rotated := rotated_coordinates z
  rw [argument_i, argument_cartesian (Canonical.mul_ne_zero (by decide) nz), argument_cartesian nz,
    rotated.1, rotated.2, quarter_sheet]
  have sq : (-z.im) ^ 2 = z.im ^ 2 := by ring1
  by_cases hor : z.im ^ 2 ≤ z.re ^ 2
  · have nx : z.re ≠ 0 := by
      intro zero
      apply nz
      apply Basic.ext zero
      apply (Arithmetic.sq_eq_zero_direct z.im).mp
      exact le_antisymm (hor.trans_eq ((congrArg (· ^ 2) zero).trans (by decide))) (Arithmetic.sq_nonneg_direct _)
    rw [vertical_at _ _ nx (sq.trans_le hor), neg_div, neg_neg, cartesian, ite_eq_left hor,
      phases_horizontal _ _ _ nx]
    ring1
  · have vert := (lt_of_not_ge hor).le
    have ny : z.im ≠ 0 := by
      intro zero
      apply nz
      apply Basic.ext _ zero
      apply (Arithmetic.sq_eq_zero_direct z.re).mp
      exact le_antisymm (vert.trans_eq ((congrArg (· ^ 2) zero).trans (by decide))) (Arithmetic.sq_nonneg_direct _)
    rw [vertical_at _ _ ny vert, cartesian, sq, ite_eq_left vert, div_neg, phases_vertical _ _ _ ny]
    ring1

end Purelib.Topology.Chern.Analytic.PrincipalLogarithm
