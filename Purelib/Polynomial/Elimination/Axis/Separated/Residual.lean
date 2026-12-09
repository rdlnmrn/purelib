module

public import Purelib.Polynomial.Elimination.Axis.Separated.Eliminant
public import Purelib.Geometry.Rational.Box.Basic
public import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Polynomial.Elimination.Separated.Bezout
import Purelib.Polynomial.Dense.Gaussian.Degree
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Polynomial.Dense.Bivariate.Gaussian.Reflection.Basic
import Purelib.Polynomial.Dense.Bivariate.Gaussian.Lift
import Purelib.Polynomial.Dense.Gaussian.Components.Selection
import Purelib.Geometry.Rational.Affine.Axis
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Gaussian.Norm.Coordinates
import Purelib.Tactic.Ring

/-! Quantitative control of both separated coordinate eliminants by the original Gaussian residual. -/

public section

namespace Purelib.Polynomial.Elimination.Axis.Separated

open Purelib.Data
open Rat.Fraction (Rational)
open Rat.Fraction.Order.Arithmetic
open Gaussian.Basic (Canonical)
open Gaussian.Norm.Basic (normSq)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial
open Dense.Gaussian.Bounds.Box

private theorem cofactorBound (parameters points : Box) (n : Nat)
    (entries : Fin n → Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial) :
    ∃ M : Rational, 0 ≤ M ∧ ∀ t z : Canonical, parameters.Contains t → points.Contains z →
      normSq ((Dense.Gaussian.Ascending.polynomialFromLow n (fun i => (entries i).eval t)).eval z) ≤ M := by
  induction n with
  | zero => exact ⟨0, le_rfl, fun _ _ _ _ => by rw [Dense.Gaussian.Ascending.polynomialFromLow,
        Dense.Basic.DensePolynomial.eval_zero, Gaussian.Norm.Basic.normSq_zero]⟩
  | succ n ih =>
    obtain ⟨M, mp, tail⟩ := ih (fun i => entries i.succ)
    let A := denseEvalNormMajorant (entries 0) parameters
    have ap := denseEvalNormMajorant_pos (entries 0) parameters
    have two : (0 : Rational) ≤ 2 := by decide
    refine ⟨2 * (A + M * points.normSqBound), mul_nonneg_direct two
      ((show (0 : Rational) = 0 + 0 by decide).trans_le
        (add_le_add_direct ap.le (mul_nonneg_direct mp points.normSqBound_nonneg))), ?_⟩
    intro t z ht hz
    rw [Dense.Gaussian.Ascending.polynomialFromLow, Dense.Basic.DensePolynomial.eval_add,
      Dense.Basic.DensePolynomial.eval_constant, Dense.Basic.DensePolynomial.eval_shift, pow_one]
    apply (Gaussian.Norm.Bounds.normSq_add_le_two _ _).trans
    apply mul_le_mul_of_nonneg_left_direct _ two
    rw [Gaussian.Norm.Basic.normSq_mul]
    exact add_le_add_direct (normSq_eval_le_denseEvalNormMajorant _ ht)
      (mul_le_mul_direct (tail t z ht hz) (points.normSq_le_normSqBound hz) (Gaussian.Norm.Basic.normSq_nonneg _) mp)

/-- On a fixed box a small Gaussian residual forces a small real-coordinate eliminant value.
The multiplier uniformly bounds the two unnormalized Sylvester cofactors, even at an eliminant zero. -/
theorem verticalResidualBound (p : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial)
    (pos : 0 < p.natDegree)
    (box : Box) : ∃ M : Rational, 0 < M ∧ ∀ z : Canonical, box.Contains z →
      ((Elimination.Separated.Scalar.scalarEliminant p).eval z.re) ^ 2 ≤ M * normSq (p.eval z) := by
  have nz := Dense.Gaussian.Degree.Linear.isZero_false_of_natDegree_pos pos
  let parameters : Box := ⟨box.xLower, box.xUpper, 0, 0, box.x_valid, le_rfl⟩
  let column := Elimination.Separated.Bezout.firstColumnIndex p pos
  let data := Elimination.Separated.Bezout.separatedData p
  obtain ⟨L, lp, left⟩ := cofactorBound parameters box p.natDegree
    (fun i => data.inverse (Fin.castAdd p.natDegree i) column)
  obtain ⟨R, rp, right⟩ := cofactorBound parameters box p.natDegree
    (fun i => data.inverse (Fin.natAdd p.natDegree i) column)
  let M := 2 * (L + R)
  refine ⟨max 1 M, (by decide : (0 : Rational) < 1).trans_le (Rat.Fraction.Order.Basic.le_max_left _ _), ?_⟩
  intro z hz
  let t := Gaussian.Cast.Path.ofCoordinate z.re
  have ht : parameters.Contains t := ⟨hz.1, hz.2.1, le_rfl, le_rfl⟩
  have reflection : Canonical.conj (2 * t - z) = z := Purelib.Geometry.Rational.Affine.Axis.verticalReflection z.re z.im
  have identity := Elimination.Separated.Bezout.separated_bezout_identity p nz pos z t
  rw [Dense.Bivariate.Gaussian.Reflection.Basic.eval_reflected, Dense.Bivariate.Gaussian.Lift.eval_lifted,
    reflection] at identity
  have bound := Gaussian.Norm.Bounds.normSq_add_le_two
    ((Elimination.Separated.Bezout.leftCofactor p pos t).eval z * (p.eval z).conj)
    ((Elimination.Separated.Bezout.rightCofactor p pos t).eval z * p.eval z)
  rw [identity, Gaussian.Norm.Basic.normSq_mul, Gaussian.Norm.Basic.normSq_mul,
    show normSq (p.eval z).conj = normSq (p.eval z) from Gaussian.Norm.Basic.normSq_conj _] at bound
  have nonnegative := Gaussian.Norm.Basic.normSq_nonneg (p.eval z)
  have upper := mul_le_mul_of_nonneg_left_direct
    (add_le_add_direct (mul_le_mul_of_nonneg_right_direct (left t z ht hz) nonnegative)
      (mul_le_mul_of_nonneg_right_direct (right t z ht hz) nonnegative))
    (by decide : (0 : Rational) ≤ 2)
  have scalarBound := bound.trans upper
  have regroup : 2 * (L * normSq (p.eval z) + R * normSq (p.eval z)) = M * normSq (p.eval z) := by dsimp [M]; ring1
  have coordinate : ((Elimination.Separated.Scalar.scalarEliminant p).eval z.re) ^ 2 ≤ normSq (data.scalar.eval t) := by
    rw [Elimination.Separated.Scalar.scalarEliminant_eq, Dense.Gaussian.Components.Selection.eval_selectedCoordinate]
    split
    · change _ ≤ (data.scalar.eval t).re ^ 2 + (data.scalar.eval t).im ^ 2
      exact (zero_add _).symm.trans_le (add_le_add_direct (sq_nonneg_direct _) le_rfl)
    · exact Gaussian.Norm.Coordinates.re_sq_le_normSq _
  exact ((coordinate.trans scalarBound).trans_eq regroup).trans
    (mul_le_mul_of_nonneg_right_direct (Rat.Fraction.Order.Basic.le_max_right _ _) nonnegative)

/-- The quarter-turn carries the same residual bound to the imaginary-coordinate eliminant. -/
theorem horizontalResidualBound (p : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial)
    (pos : 0 < p.natDegree)
    (box : Box) : ∃ M : Rational, 0 < M ∧ ∀ z : Canonical, box.Contains z →
      ((Eliminant.horizontalEliminant p).eval z.im) ^ 2 ≤ M * normSq (p.eval z) := by
  have nz := Dense.Gaussian.Degree.Linear.isZero_false_of_natDegree_pos pos
  let rotated : Box := ⟨box.yLower, box.yUpper, -box.xUpper, -box.xLower, box.y_valid, neg_le_neg_direct box.x_valid⟩
  open Dense.Gaussian.Substitution.QuarterTurn in
    obtain ⟨M, mp, bound⟩ := verticalResidualBound (quarterTurn p)
      ((quarterTurn_natDegree p nz).symm ▸ pos) rotated
  refine ⟨M, mp, fun z hz => ?_⟩
  let w := Gaussian.Components.Basic.point z.im (-z.re)
  have hw : rotated.Contains w := ⟨hz.2.2.1, hz.2.2.2, neg_le_neg_direct hz.2.1, neg_le_neg_direct hz.1⟩
  have upper := bound w hw
  rw [Dense.Gaussian.Substitution.QuarterTurn.eval_quarterTurn,
    Purelib.Geometry.Rational.Affine.Axis.quarterTurn_horizontalPoint] at upper
  exact upper

end Purelib.Polynomial.Elimination.Axis.Separated

end
