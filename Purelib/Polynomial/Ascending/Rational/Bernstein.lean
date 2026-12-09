module

public import Purelib.Polynomial.Ascending.Rational.Bernstein.Basis
public import Purelib.Polynomial.Ascending.Rational.Evaluation
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Nat.Choose
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Grid.Uniform
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-! # Exact conversion from monomials to elevated rational Bernstein coefficients -/

namespace Purelib.Polynomial.Ascending.Rational.Bernstein

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Polynomial.Ascending.Rational.Basic (CoefficientPolynomial)

public section

/-- The degree-`degree` Bernstein coefficient of `X^power` at the indicated index. -/
@[expose] def monomialCoefficient (degree index power : Nat) : Rational :=
  (index.choose power : Rational) / (degree.choose power : Rational)

/-- The degree-`degree` Bernstein coefficient of the original ascending polynomial. -/
@[expose] def coefficient (polynomial : CoefficientPolynomial) (degree index : Nat) : Rational :=
  sumFin (fun k : Fin polynomial.coefficients.length =>
    Basic.coefficient polynomial k.val * monomialCoefficient degree index k.val)

end

/-- The cast of a binomial coefficient in its original row is positive. -/
private theorem choosePositive {power degree : Nat} (within : power ≤ degree) :
    0 < (degree.choose power : Rational) :=
  Fraction.Cast.Order.natCast_pos_direct ((Purelib.Data.Nat.Choose.Pascal.eq_choose _ _).symm ▸
    Purelib.Data.Nat.Choose.Pascal.positive _ _ within)

/-- The cast of Pascal's column identity `(row + 1).choose (power + 1) * (power + 1) = (row + 1) * row.choose power`. -/
private theorem choose_succ_mul_cast (row power : Nat) :
    ((row + 1).choose (power + 1) : Rational) * (power + 1 : Nat) =
      (row + 1 : Nat) * (row.choose power : Rational) := by
  have law := congrArg (fun x : Nat => (x : Rational)) (Purelib.Data.Nat.Choose.add_one_mul_choose_eq row power)
  rw [Fraction.Cast.natCast_mul_direct, Fraction.Cast.natCast_mul_direct] at law
  exact law.symm

/-- Advancing the monomial power and basis index factors out the new grid coordinate. -/
private theorem monomialCoefficient_succ (degree index power : Nat)
    (within : power ≤ degree) :
    monomialCoefficient (degree + 1) (index + 1) (power + 1) =
      ((index + 1 : Nat) : Rational) / (degree + 1 : Nat) * monomialCoefficient degree index power := by
  dsimp only [monomialCoefficient]
  rw [Fraction.Field.div_mul_div_direct]
  apply Fraction.Field.div_eq_div_of_cross_mul (ne_of_gt (choosePositive (Nat.succ_le_succ within)))
    (Fraction.Field.mul_ne_zero_direct (ne_of_gt (Fraction.Cast.Order.natCast_pos_direct (Nat.zero_lt_succ degree)))
      (ne_of_gt (choosePositive within)))
  apply Fraction.Field.mul_right_cancel_of_ne
    (c := ((power + 1 : Nat) : Rational)) (ne_of_gt (Fraction.Cast.Order.natCast_pos_direct (Nat.zero_lt_succ power)))
  calc
    _ = (((index + 1).choose (power + 1) : Rational) * (power + 1 : Nat)) *
        ((degree + 1 : Nat) * (degree.choose power : Rational)) := by ring1
    _ = (((index + 1 : Nat) : Rational) * (index.choose power : Rational)) *
        (((degree + 1).choose (power + 1) : Rational) * (power + 1 : Nat)) := by
      rw [choose_succ_mul_cast index power, choose_succ_mul_cast degree power]
    _ = _ := by ring1

/-- The zero index in every positive monomial degree carries coefficient zero. -/
private theorem monomialCoefficient_zero (degree power : Nat) :
    monomialCoefficient degree 0 (power + 1) = 0 := by
  unfold monomialCoefficient
  rw [Nat.choose_zero_succ]
  exact Fraction.Field.zero_div_direct _

/-- A constant monomial carries coefficient one at every index. -/
private theorem monomialCoefficient_powerZero (degree index : Nat) :
    monomialCoefficient degree index 0 = 1 := by
  unfold monomialCoefficient
  rw [Nat.choose_zero_right, Nat.choose_zero_right, Nat.cast_one]
  exact (Fraction.Field.mul_one_direct _).symm.trans
    (Fraction.Field.div_mul_cancel_of_ne 1 1 Fraction.Field.zero_ne_one.symm)

/-- A finite Pascal telescope sums each column of the successive binomial rows. -/
private theorem sum_choose (degree power : Nat) :
    sumFin (fun i : Fin (degree + 1) => (i.val.choose power : Rational)) =
      ((degree + 1).choose (power + 1) : Rational) := by
  let row := fun i : Fin (degree + 2) => (i.val.choose (power + 1) : Rational)
  calc
    _ = sumFin (fun i : Fin (degree + 1) => row i.succ - row i.castSucc) := by
      apply sumFin_congr
      intro i
      change (i.val.choose power : Rational) =
        ((i.val + 1).choose (power + 1) : Rational) - (i.val.choose (power + 1) : Rational)
      rw [Nat.choose_succ_succ', Fraction.Cast.natCast_add_direct]
      ring1
    _ = _ := by
      rw [sumFin_successive_differences]
      change ((degree + 1).choose (power + 1) : Rational) - (Nat.choose 0 (power + 1) : Rational) = _
      rw [Nat.choose_zero_succ]
      ring1

public section

/-- The average of the elevated coefficients of a monomial is its exact unit moment. -/
theorem average_monomialCoefficient (degree power : Nat) (within : power ≤ degree) :
    (sumFin (fun i : Fin (degree + 1) => monomialCoefficient degree i.val power)) /
      (degree + 1 : Nat) = 1 / (power + 1 : Nat) := by
  have degreePos := Fraction.Cast.Order.natCast_pos_direct (Nat.zero_lt_succ degree)
  have powerPos := Fraction.Cast.Order.natCast_pos_direct (Nat.zero_lt_succ power)
  have summed :
      sumFin (fun i : Fin (degree + 1) => monomialCoefficient degree i.val power) =
        ((degree + 1).choose (power + 1) : Rational) / (degree.choose power : Rational) := by
    change sumFin (fun i : Fin (degree + 1) => (i.val.choose power : Rational) *
      (degree.choose power : Rational)⁻¹) = _
    rw [sumFin_mul_right, sum_choose]
    rfl
  rw [summed]
  have divisor : (degree.choose power : Rational) ≠ 0 := ne_of_gt (choosePositive within)
  have combined : (((degree + 1).choose (power + 1) : Rational) /
      (degree.choose power : Rational)) / (degree + 1 : Nat) =
      ((degree + 1).choose (power + 1) : Rational) /
        ((degree.choose power : Rational) * (degree + 1 : Nat)) := by
    have inverse : (1 : Rational) / (degree + 1 : Nat) =
        ((degree + 1 : Nat) : Rational)⁻¹ := by
      change 1 * ((degree + 1 : Nat) : Rational)⁻¹ = _
      exact one_mul _
    change _ * ((degree + 1 : Nat) : Rational)⁻¹ = _
    rw [← inverse, Fraction.Field.div_mul_div_direct, Fraction.Field.mul_one_direct]
  rw [combined]
  apply Fraction.Field.div_eq_div_of_cross_mul
    (Fraction.Field.mul_ne_zero_direct divisor (ne_of_gt degreePos)) (ne_of_gt powerPos)
  exact (choose_succ_mul_cast degree power).trans (by ring1)

end

/-- The difference of two monomial readings on the unit interval is at most the displacement times the exponent. -/
private theorem powerDifference_le {x y : Rational} (nonnegative : 0 ≤ y)
    (ordered : y ≤ x) (upper : x ≤ 1) (power : Nat) :
    x ^ power - y ^ power ≤ (power : Rational) * (x - y) := by
  induction power with
  | zero =>
      change x ^ 0 - y ^ 0 ≤ (0 : Rational) * (x - y)
      rw [pow_zero, pow_zero, Fraction.Field.zero_mul_direct, sub_self]
  | succ power previous =>
      have displacement := Arithmetic.sub_nonneg_direct ordered
      have lower := Arithmetic.sub_nonneg_direct (Arithmetic.pow_le_pow_direct nonnegative ordered power)
      have powerUpper : y ^ power ≤ 1 :=
        (Arithmetic.pow_le_pow_direct nonnegative (ordered.trans upper) power).trans_eq (one_pow power)
      have first := Arithmetic.mul_le_mul_direct upper previous lower (by decide)
      have second := Arithmetic.mul_le_mul_of_nonneg_left_direct powerUpper displacement
      have combined := Arithmetic.add_le_add_direct first second
      rw [pow_succ, pow_succ, Fraction.Cast.natCast_add_direct]
      exact (show x ^ power * x - y ^ power * y =
        x * (x ^ power - y ^ power) + (x - y) * y ^ power by ring1).trans_le
        (combined.trans_eq (by ring1))

public section

/-- At degree at least power plus slack, the monomial coefficient is within `power²/slack` of its grid reading. -/
theorem monomialCoefficient_elevation (degree index power slack : Nat)
    (slackPos : 0 < slack) (enough : power + slack ≤ degree) (indexWithin : index ≤ degree) :
    0 ≤ ((index : Rational) / degree) ^ power - monomialCoefficient degree index power ∧
      ((index : Rational) / degree) ^ power - monomialCoefficient degree index power ≤
        (power : Rational) ^ 2 / slack := by
  induction power generalizing degree index with
  | zero =>
      rw [monomialCoefficient_powerZero, pow_zero, sub_self]
      change (0 : Rational) ≤ 0 ∧ (0 : Rational) ≤ 0 / slack
      rw [Fraction.Field.zero_div_direct]
      exact ⟨Basic.le_refl 0, Basic.le_refl 0⟩
  | succ power previous =>
      cases degree with
      | zero => omega0
      | succ degree =>
        cases index with
        | zero =>
          rw [monomialCoefficient_zero]
          change (0 : Rational) ≤ (0 / (degree + 1 : Nat)) ^ (power + 1) - 0 ∧
            (0 / (degree + 1 : Nat) : Rational) ^ (power + 1) - 0 ≤ ((power + 1 : Nat) : Rational) ^ 2 / slack
          rw [Fraction.Field.zero_div_direct, zero_pow (Nat.succ_ne_zero power), sub_self]
          have positive := Fraction.Cast.Order.natCast_pos_direct slackPos
          exact ⟨Basic.le_refl 0,
            Field.div_nonneg_direct (Arithmetic.sq_nonneg_direct _) positive.le⟩
        | succ index =>
          have degreeEnough : power + slack ≤ degree := by omega0
          have within : index ≤ degree := Nat.le_of_succ_le_succ indexWithin
          have degreePositive : 0 < degree := by omega0
          have degreePos := Fraction.Cast.Order.natCast_pos_direct degreePositive
          have nextPos : 0 < ((degree + 1 : Nat) : Rational) :=
            Fraction.Cast.Order.natCast_pos_direct (Nat.zero_lt_succ degree)
          have slackPositive : 0 < (slack : Rational) := Fraction.Cast.Order.natCast_pos_direct slackPos
          let x : Rational := (index + 1 : Nat) / (degree + 1 : Nat)
          let y : Rational := (index : Rational) / degree
          have yTimes : y * (degree : Rational) = (index : Rational) :=
            Fraction.Field.div_mul_cancel_of_ne _ _ (ne_of_gt degreePos)
          have xTimes : x * ((degree + 1 : Nat) : Rational) = (index + 1 : Nat) :=
            Fraction.Field.div_mul_cancel_of_ne _ _ (ne_of_gt nextPos)
          have yGrid := Grid.Uniform.point_bounds degreePositive within
          have yNonnegative : 0 ≤ y := yGrid.1
          have yUpper : y ≤ 1 := yGrid.2
          have xUpper : x ≤ 1 := (Grid.Uniform.point_bounds (Nat.zero_lt_succ degree) indexWithin).2
          have shift : (x - y) * ((degree + 1 : Nat) : Rational) = 1 - y := by
            calc
              _ = x * ((degree + 1 : Nat) : Rational) - y * ((degree + 1 : Nat) : Rational) := by ring1
              _ = 1 - y := by
                rw [xTimes, Fraction.Cast.natCast_add_direct, Fraction.Cast.natCast_add_direct]
                calc
                  _ = ((index : Rational) + 1) - (y * (degree : Rational) + y) := by ring1
                  _ = _ := by rw [yTimes]; ring1
          have ordered : y ≤ x := by
            apply Arithmetic.le_of_sub_nonneg_direct
            apply Arithmetic.le_of_mul_le_mul_right_direct (c := ((degree + 1 : Nat) : Rational)) ?_ nextPos
            rw [Fraction.Field.zero_mul_direct, shift]
            exact Arithmetic.sub_nonneg_direct yUpper
          have displacement : x - y ≤ 1 / slack := by
            apply ((Field.le_div_iff_pos nextPos).mpr ?_).trans
              (Field.div_le_div_of_nonneg_left_direct (by decide) slackPositive
                (Fraction.Cast.Order.natCast_le_direct (show slack ≤ degree + 1 by omega0)))
            rw [shift]
            exact (Arithmetic.sub_le_sub_left_direct (shift := 1) yNonnegative).trans_eq (by ring1)
          have induction := previous degree index degreeEnough within
          have positivePowerDifference :=
            Arithmetic.sub_nonneg_direct (Arithmetic.pow_le_pow_direct yNonnegative ordered power)
          have sumNonnegative := Arithmetic.add_le_add_direct positivePowerDifference induction.1
          have split :
              x ^ (power + 1) - monomialCoefficient (degree + 1) (index + 1) (power + 1) =
                x * ((x ^ power - y ^ power) + (y ^ power - monomialCoefficient degree index power)) := by
            rw [monomialCoefficient_succ degree index power (by omega0), pow_succ]
            change x ^ power * x - x * monomialCoefficient degree index power = _
            ring1
          change 0 ≤ x ^ (power + 1) - monomialCoefficient (degree + 1) (index + 1) (power + 1) ∧ _
          rw [split]
          have sumPos := (Fraction.Field.zero_add (0 : Rational)).symm.trans_le sumNonnegative
          refine ⟨Arithmetic.mul_nonneg_direct (yNonnegative.trans ordered) sumPos, ?_⟩
          have powerNonnegative := Fraction.Cast.Order.natCast_le_direct (Nat.zero_le power)
          have first := (powerDifference_le yNonnegative ordered xUpper power).trans
            (Arithmetic.mul_le_mul_of_nonneg_left_direct displacement powerNonnegative)
          have combined := Arithmetic.add_le_add_direct first induction.2
          have scaled := Arithmetic.mul_le_mul_of_nonneg_right_direct xUpper sumPos
          calc
            _ ≤ 1 * ((x ^ power - y ^ power) + (y ^ power - monomialCoefficient degree index power)) := scaled
            _ = _ := one_mul _
            _ ≤ _ := combined
            _ ≤ _ := by
              apply (show (power : Rational) * (1 / slack) + (power : Rational) ^ 2 / slack =
                ((power : Rational) + (power : Rational) ^ 2) / slack by
                  simp only [Fraction.Field.div_eq_mul_inv_direct]
                  ring1).trans_le
              apply Field.divide_mono ?_ slackPositive
              rw [Fraction.Cast.natCast_add_direct]
              have added := Arithmetic.add_le_add_direct (Basic.le_refl ((power : Rational) + (power : Rational) ^ 2))
                (Arithmetic.add_le_add_direct powerNonnegative (by decide : (0 : Rational) ≤ 1))
              exact (show (power : Rational) + (power : Rational) ^ 2 =
                ((power : Rational) + (power : Rational) ^ 2) + (0 + 0) by ring1).trans_le
                (added.trans_eq (by ring1))

end

/-- The monomial Bernstein expansion reduces by one weighted index shift. -/
private theorem weighted_monomial (degree power : Nat) (enough : power ≤ degree) (x : Rational) :
    sumFin (fun i : Fin (degree + 1) => Basis.weight degree x i * monomialCoefficient degree i.val power) =
      x ^ power := by
  induction power generalizing degree with
  | zero =>
      rw [pow_zero]
      exact (sumFin_congr (fun i => by rw [monomialCoefficient_powerZero, Fraction.Field.mul_one_direct])).trans
        (Basis.sum_weight degree x)
  | succ power previous =>
      cases degree with
      | zero => omega0
      | succ degree =>
        have enoughPrev := Nat.le_of_succ_le_succ enough
        let d : Rational := (degree + 1 : Nat)
        have positive : 0 < d := Fraction.Cast.Order.natCast_pos_direct (Nat.zero_lt_succ _)
        let tail : Nat → Rational := fun index => monomialCoefficient degree (index - 1) power
        have shifted := Basis.sum_weight_index_shift degree x tail
        have right :
            sumFin (fun i : Fin (degree + 1) => Basis.weight degree x i * tail (i.val + 1)) = x ^ power :=
          (sumFin_congr (fun _ => rfl)).trans (previous degree enoughPrev)
        rw [right] at shifted
        apply Fraction.Field.mul_right_cancel_of_ne (c := d) (ne_of_gt positive)
        rw [← sumFin_mul_right]
        calc
          _ = sumFin (fun i : Fin (degree + 2) =>
              Basis.weight (degree + 1) x i * (i.val : Rational) * tail i.val) := by
            apply sumFin_congr
            intro i
            refine Fin.cases ?_ (fun j => ?_) i
            · change Basis.weight (degree + 1) x 0 * monomialCoefficient (degree + 1) 0 (power + 1) * d =
                Basis.weight (degree + 1) x 0 * (0 : Rational) * tail 0
              rw [monomialCoefficient_zero]
              ring1
            · change Basis.weight (degree + 1) x j.succ *
                monomialCoefficient (degree + 1) (j.val + 1) (power + 1) * d =
                Basis.weight (degree + 1) x j.succ * ((j.val + 1 : Nat) : Rational) *
                  monomialCoefficient degree j.val power
              rw [monomialCoefficient_succ _ _ _ enoughPrev]
              have cancelled : (((j.val + 1 : Nat) : Rational) / d) * d = (j.val + 1 : Nat) :=
                Fraction.Field.div_mul_cancel_of_ne _ _ (ne_of_gt positive)
              calc
                _ = Basis.weight (degree + 1) x j.succ *
                    ((((j.val + 1 : Nat) : Rational) / d) * d) *
                    monomialCoefficient degree j.val power := by ring1
                _ = _ := by rw [cancelled]
          _ = d * x * x ^ power := shifted
          _ = _ := by rw [pow_succ]; ring1

/-- Scalar Horner evaluation equals the sum of the same monomials in ascending order. -/
private theorem scalarEval_shifted (x : Rational) (coefficients : List Rational) (offset : Nat) :
    x ^ offset * Evaluation.scalarEvalCoefficients x coefficients =
      sumFin (fun k : Fin coefficients.length =>
        Basic.coefficientCoefficients coefficients k.val * x ^ (offset + k.val)) := by
  induction coefficients generalizing offset with
  | nil =>
      change x ^ offset * 0 = 0
      exact Fraction.Field.mul_zero_direct _
  | cons head tail previous =>
      rw [sumFin_succ]
      change x ^ offset * (head + x * Evaluation.scalarEvalCoefficients x tail) =
        head * x ^ offset + sumFin (fun k : Fin tail.length =>
          Basic.coefficientCoefficients tail k.val * x ^ (offset + (k.val + 1)))
      have tails : sumFin (fun k : Fin tail.length =>
          Basic.coefficientCoefficients tail k.val * x ^ (offset + (k.val + 1))) =
          x ^ (offset + 1) * Evaluation.scalarEvalCoefficients x tail := by
        refine (sumFin_congr (fun k => ?_)).trans (previous (offset + 1)).symm
        rw [show offset + (k.val + 1) = offset + 1 + k.val by omega0]
      rw [tails, pow_succ]
      ring1

/-- Scalar evaluation reads the original finite sum of monomials. -/
private theorem scalarEval_eq_sum (polynomial : CoefficientPolynomial) (x : Rational) :
    Evaluation.scalarEval x polynomial = sumFin (fun k : Fin polynomial.coefficients.length =>
      Basic.coefficient polynomial k.val * x ^ k.val) := by
  have identity := scalarEval_shifted x polynomial.coefficients 0
  rw [pow_zero, one_mul] at identity
  refine identity.trans (sumFin_congr (fun k => ?_))
  rw [Nat.zero_add]
  rfl

public section

/-- Summing the Bernstein coefficients against their degree's basis recovers exact polynomial evaluation. -/
theorem scalarEval_eq_weighted (polynomial : CoefficientPolynomial) (degree : Nat)
    (enough : ∀ k : Fin polynomial.coefficients.length, degree < k.val →
      Basic.coefficient polynomial k.val = 0) (x : Rational) :
    Evaluation.scalarEval x polynomial =
      sumFin (fun i : Fin (degree + 1) => Basis.weight degree x i * coefficient polynomial degree i.val) := by
  rw [scalarEval_eq_sum]
  symm
  calc
    _ = sumFin (fun i : Fin (degree + 1) => sumFin (fun k : Fin polynomial.coefficients.length =>
      Basic.coefficient polynomial k.val * (Basis.weight degree x i * monomialCoefficient degree i.val k.val))) := by
      apply sumFin_congr
      intro i
      unfold coefficient
      rw [← sumFin_mul_left]
      exact sumFin_congr (fun _ => by ring1)
    _ = _ := by
      rw [sumFin_swap]
      apply sumFin_congr
      intro k
      rw [sumFin_mul_left]
      by_cases within : k.val ≤ degree
      · rw [weighted_monomial degree k.val within]
      · rw [enough k (Nat.lt_of_not_ge within)]
        exact (Fraction.Field.zero_mul_direct _).trans (Fraction.Field.zero_mul_direct _).symm

/-- A finite coefficient budget for the elevated Bernstein representation's difference from the grid readings. -/
@[expose] def elevationCost (polynomial : CoefficientPolynomial) : Rational :=
  sumFin (fun k : Fin polynomial.coefficients.length =>
    Fraction.abs (Basic.coefficient polynomial k.val) * (k.val : Rational) ^ 2)

/-- Each elevated coefficient differs from its grid reading by at most the
coefficient budget divided by the slack, in both directions. -/
theorem abs_coefficient_sub_grid_le (polynomial : CoefficientPolynomial) (degree slack : Nat)
    (slackPos : 0 < slack) (enough : polynomial.coefficients.length + slack ≤ degree + 1)
    (index : Fin (degree + 1)) :
    Fraction.abs (coefficient polynomial degree index.val -
        Evaluation.scalarEval ((index.val : Rational) / degree) polynomial) ≤
      elevationCost polynomial / slack := by
  let x : Rational := (index.val : Rational) / degree
  have pointwise (k : Fin polynomial.coefficients.length) :
      let a := Basic.coefficient polynomial k.val
      let c := monomialCoefficient degree index.val k.val
      let budget := Fraction.abs a * (k.val : Rational) ^ 2 * (slack : Rational)⁻¹
      a * c - a * x ^ k.val ≤ budget ∧ -(a * c - a * x ^ k.val) ≤ budget := by
    intro a c budget
    have gap := monomialCoefficient_elevation degree index.val k.val slack slackPos
      (by have := k.isLt; omega0) (Nat.le_of_lt_succ index.isLt)
    have scale := Arithmetic.mul_le_mul_of_nonneg_left_direct gap.2 (Arithmetic.abs_nonneg_direct a)
    have rhsEq : Fraction.abs a * ((k.val : Rational) ^ 2 / slack) = budget := by
      dsimp only [budget]
      rw [Fraction.Field.div_eq_mul_inv_direct]
      ring1
    constructor
    · have negBound : -a ≤ Fraction.abs a := Basic.le_max_right _ _
      calc
        a * c - a * x ^ k.val = -a * (x ^ k.val - c) := by ring1
        _ ≤ Fraction.abs a * (x ^ k.val - c) := Arithmetic.mul_le_mul_of_nonneg_right_direct negBound gap.1
        _ ≤ Fraction.abs a * ((k.val : Rational) ^ 2 / slack) := scale
        _ = budget := rhsEq
    · have posBound : a ≤ Fraction.abs a := Basic.le_max_left _ _
      calc
        -(a * c - a * x ^ k.val) = a * (x ^ k.val - c) := by ring1
        _ ≤ Fraction.abs a * (x ^ k.val - c) := Arithmetic.mul_le_mul_of_nonneg_right_direct posBound gap.1
        _ ≤ Fraction.abs a * ((k.val : Rational) ^ 2 / slack) := scale
        _ = budget := rhsEq
  have upper := Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget.sumFin_le (fun k => (pointwise k).1)
  have lower := Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget.sumFin_le (fun k => (pointwise k).2)
  rw [sumFin_sub, sumFin_mul_right] at upper
  have negSum :
      sumFin (fun k : Fin polynomial.coefficients.length =>
        -(Basic.coefficient polynomial k.val * monomialCoefficient degree index.val k.val -
          Basic.coefficient polynomial k.val * x ^ k.val)) =
      -(sumFin (fun k : Fin polynomial.coefficients.length =>
        Basic.coefficient polynomial k.val * monomialCoefficient degree index.val k.val) -
        sumFin (fun k : Fin polynomial.coefficients.length =>
          Basic.coefficient polynomial k.val * x ^ k.val)) := by
    rw [← sumFin_sub, sumFin_neg]
  rw [negSum, sumFin_mul_right] at lower
  rw [scalarEval_eq_sum polynomial x]
  exact Basic.max_le upper lower

/-- Each elevated coefficient is at most its grid reading plus the coefficient budget divided by the slack. -/
theorem coefficient_le_grid_add (polynomial : CoefficientPolynomial) (degree slack : Nat)
    (slackPos : 0 < slack) (enough : polynomial.coefficients.length + slack ≤ degree + 1)
    (index : Fin (degree + 1)) :
    coefficient polynomial degree index.val ≤
      Evaluation.scalarEval ((index.val : Rational) / degree) polynomial + elevationCost polynomial / slack := by
  have bound := (Basic.le_max_left _ _).trans
    (abs_coefficient_sub_grid_le polynomial degree slack slackPos enough index)
  have added := Arithmetic.add_le_add_right_direct bound
    (Evaluation.scalarEval ((index.val : Rational) / degree) polynomial)
  exact (show coefficient polynomial degree index.val =
      (coefficient polynomial degree index.val -
        Evaluation.scalarEval ((index.val : Rational) / degree) polynomial) +
        Evaluation.scalarEval ((index.val : Rational) / degree) polynomial by ring1).trans_le
    (added.trans_eq (by ring1))

/-- Each elevated coefficient is at least its grid reading minus the coefficient budget divided by the slack. -/
theorem grid_sub_le_coefficient (polynomial : CoefficientPolynomial) (degree slack : Nat)
    (slackPos : 0 < slack) (enough : polynomial.coefficients.length + slack ≤ degree + 1)
    (index : Fin (degree + 1)) :
    Evaluation.scalarEval ((index.val : Rational) / degree) polynomial - elevationCost polynomial / slack ≤
      coefficient polynomial degree index.val := by
  have bound := (Basic.le_max_right _ _).trans
    (abs_coefficient_sub_grid_le polynomial degree slack slackPos enough index)
  have added := Arithmetic.add_le_add_right_direct bound
    (coefficient polynomial degree index.val - elevationCost polynomial / slack)
  exact (show Evaluation.scalarEval ((index.val : Rational) / degree) polynomial -
        elevationCost polynomial / slack =
      -(coefficient polynomial degree index.val -
        Evaluation.scalarEval ((index.val : Rational) / degree) polynomial) +
        (coefficient polynomial degree index.val - elevationCost polynomial / slack) by ring1).trans_le
    (added.trans_eq (by ring1))

end

end Purelib.Polynomial.Ascending.Rational.Bernstein
