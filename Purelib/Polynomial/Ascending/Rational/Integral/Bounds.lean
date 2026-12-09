module

public import Purelib.Polynomial.Ascending.Rational.Integral
import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Scale
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Polynomial.Ascending.Rational.Integral.Order
public import Purelib.Polynomial.Ascending.Rational.GaussianEvaluation
public import Purelib.Polynomial.Ascending.Rational.Evaluation
public import Purelib.Polynomial.Ascending.Rational.Dense
public import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Polynomial.Dense.Rational.Roots.FiniteBound
import Purelib.Tactic.Ring

/-! # Whole-interval magnitude bounds for rational polynomial integrals -/

namespace Purelib.Polynomial.Ascending.Rational.Integral

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Bounds.Abs
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Polynomial.Ascending.Rational.Basic (CoefficientPolynomial)

public section

/-- The original integral's magnitude is at most the interval length times a uniform scalar bound. -/
private theorem abs_definiteIntegral_le_ordered (polynomial : CoefficientPolynomial) (start finish bound : Rational)
    (ordered : start ≤ finish)
    (uniform : ∀ x : Rational, start ≤ x → x ≤ finish →
      Rat.Fraction.abs (Evaluation.scalarEval x polynomial) ≤ bound) :
    Rat.Fraction.abs (definiteIntegral polynomial ⟨start, 0⟩ ⟨finish, 0⟩).re ≤ (finish - start) * bound := by
  have estimates := definiteIntegral_bounds polynomial start finish (-bound) bound ordered (by
    intro x lower upper
    have point := uniform x lower upper
    exact ⟨(Arithmetic.neg_le_neg_direct ((Basic.le_max_right _ _).trans point)).trans_eq
      (by ring1), (Basic.le_max_left _ _).trans point⟩)
  apply Basic.max_le estimates.2
  exact (Arithmetic.neg_le_neg_direct estimates.1).trans_eq (by ring1)

/-- A uniform bound between either ordering of the endpoints controls the absolute integral. -/
theorem abs_definiteIntegral_le (polynomial : CoefficientPolynomial) (start finish bound : Rational)
    (uniform : ∀ x : Rational, min start finish ≤ x → x ≤ max start finish →
      Rat.Fraction.abs (Evaluation.scalarEval x polynomial) ≤ bound) :
    Rat.Fraction.abs (definiteIntegral polynomial ⟨start, 0⟩ ⟨finish, 0⟩).re ≤
      Rat.Fraction.abs (finish - start) * bound := by
  rcases Basic.le_total start finish with ordered | reversed
  · rw [Basic.min_eq_left ordered, Basic.max_eq_right ordered] at uniform
    rw [abs_of_nonnegative (Arithmetic.sub_nonneg_direct ordered)]
    exact abs_definiteIntegral_le_ordered polynomial start finish bound ordered uniform
  · rw [Basic.min_eq_right reversed, Basic.max_eq_left reversed] at uniform
    rw [definiteIntegral_reverse polynomial ⟨finish, 0⟩ ⟨start, 0⟩, Gaussian.Basic.neg_re,
      abs_neg_direct, Rat.Bounds.Abs.abs_sub_comm_direct finish start,
      abs_of_nonnegative (Arithmetic.sub_nonneg_direct reversed)]
    exact abs_definiteIntegral_le_ordered polynomial finish start bound reversed uniform

/-- A uniform square bound gives the sharp squared integral bound without extracting a square root. -/
theorem definiteIntegral_sq_le (polynomial : CoefficientPolynomial) (start finish bound : Rational)
    (ordered : start ≤ finish)
    (uniform : ∀ x : Rational, start ≤ x → x ≤ finish → Evaluation.scalarEval x polynomial ^ 2 ≤ bound) :
    (definiteIntegral polynomial ⟨start, 0⟩ ⟨finish, 0⟩).re ^ 2 ≤ (finish - start) ^ 2 * bound := by
  let width := finish - start
  let value := (definiteIntegral polynomial ⟨start, 0⟩ ⟨finish, 0⟩).re
  by_cases same : start = finish
  · subst finish
    have zero : (definiteIntegral polynomial ⟨start, 0⟩ ⟨start, 0⟩).re = 0 := by
      change (GaussianEvaluation.eval _ _).re - (GaussianEvaluation.eval _ _).re = 0
      ring1
    rw [zero]
    exact (show (0 : Rational) ^ 2 = (start - start) ^ 2 * bound by ring1).trans_le (Basic.le_refl _)
  · have widthPositive : 0 < width := Arithmetic.sub_pos_direct
      ⟨ordered, fun reverse => same (Basic.le_antisymm _ _ ordered reverse)⟩
    have nonnegative := (Arithmetic.sq_nonneg_direct _).trans (uniform start (Basic.le_refl _) ordered)
    let average := Rat.Fraction.abs value / width
    have averageWidth : average * width = Rat.Fraction.abs value :=
      Rat.Fraction.Field.div_mul_cancel_of_ne _ _ (ne_of_gt widthPositive)
    have averageNonnegative : 0 ≤ average :=
      Field.div_nonneg_direct (Arithmetic.abs_nonneg_direct value) widthPositive.le
    apply Arithmetic.le_of_not_gt_direct
    intro contrary
    have large : bound < average ^ 2 := by
      apply Arithmetic.lt_of_mul_lt_mul_right_direct (c := width ^ 2) ?_
        (Arithmetic.pow_pos_direct widthPositive 2)
      calc
        bound * width ^ 2 = width ^ 2 * bound := by ring1
        _ < value ^ 2 := contrary
        _ = (average * width) ^ 2 := by rw [averageWidth, abs_sq_direct]
        _ = average ^ 2 * width ^ 2 := by ring1
    have averagePos : 0 < average := ⟨averageNonnegative, fun reverse => by
      have zero := Basic.le_antisymm _ _ reverse averageNonnegative
      rw [zero, show (0 : Rational) ^ 2 = 0 by decide] at large
      exact (not_lt_of_ge nonnegative) large⟩
    have denominatorPos : 0 < 2 * average := Arithmetic.mul_pos_direct (by decide) averagePos
    let radius := (bound + average ^ 2) / (2 * average)
    have radiusLt : radius < average := (Field.div_lt_iff_pos denominatorPos).mpr
      (by
        have translated := Arithmetic.add_lt_add_left_direct large (average ^ 2)
        exact (show bound + average ^ 2 = average ^ 2 + bound by ring1).trans_lt
          (translated.trans_eq (by ring1)))
    have absolute := abs_definiteIntegral_le_ordered polynomial start finish radius ordered (by
      intro x lower upper
      let sample := Rat.Fraction.abs (Evaluation.scalarEval x polynomial)
      apply (Field.le_div_iff_pos denominatorPos).mpr
      have square := Arithmetic.sq_nonneg_direct (sample - average)
      have tangent := Arithmetic.add_le_add_direct (Basic.le_refl (sample * (2 * average))) square
      calc
        sample * (2 * average) ≤ sample * (2 * average) + (sample - average) ^ 2 :=
          (show sample * (2 * average) = sample * (2 * average) + 0 by ring1).trans_le tangent
        _ = sample ^ 2 + average ^ 2 := by ring1
        _ ≤ bound + average ^ 2 :=
          Arithmetic.add_le_add_direct ((abs_sq_direct _).trans_le (uniform x lower upper)) (Basic.le_refl _))
    have averageLe : average ≤ radius := Arithmetic.le_of_mul_le_mul_right_direct
      (by rw [averageWidth]; exact absolute.trans_eq (by ring1)) widthPositive
    exact (not_lt_of_ge averageLe) radiusLt

/-- A bound on every original interval reading controls its exact integral with the squared interval length. -/
theorem normSq_definiteIntegral_le (polynomial : CoefficientPolynomial) (start finish : Rational)
    (ordered : start ≤ finish) (bound : Rational)
    (uniform : ∀ coordinate : Rational, start ≤ coordinate → coordinate ≤ finish →
      Canonical.normSq (GaussianEvaluation.eval polynomial ⟨coordinate, 0⟩) ≤ bound) :
    Canonical.normSq (definiteIntegral polynomial ⟨start, 0⟩ ⟨finish, 0⟩) ≤
      2 * ((finish - start) ^ 2 * bound) := by
  have uniformSq (x : Rational) (lower : start ≤ x) (upper : x ≤ finish) :
      Evaluation.scalarEval x polynomial ^ 2 ≤ bound := by
    have atPoint := uniform x lower upper
    change Canonical.normSq (GaussianEvaluation.eval polynomial
      (Gaussian.RationalEmbedding.ComplexLog.scalar x)) ≤ bound at atPoint
    rw [GaussianEvaluation.eval_scalar] at atPoint
    exact (show Evaluation.scalarEval x polynomial ^ 2 =
      Evaluation.scalarEval x polynomial * Evaluation.scalarEval x polynomial + 0 * 0 by ring1).trans_le atPoint
  let value := definiteIntegral polynomial ⟨start, 0⟩ ⟨finish, 0⟩
  have squared := definiteIntegral_sq_le polynomial start finish bound ordered uniformSq
  have nonnegative := (Arithmetic.sq_nonneg_direct value.re).trans squared
  change value.re * value.re + value.im * value.im ≤ _
  rw [show value.im = 0 from definiteIntegral_im polynomial start finish]
  calc
    value.re * value.re + 0 * 0 = value.re ^ 2 := by ring1
    _ ≤ (finish - start) ^ 2 * bound := squared
    _ ≤ 2 * ((finish - start) ^ 2 * bound) := by
      exact (show (finish - start) ^ 2 * bound = (finish - start) ^ 2 * bound + 0 by ring1).trans_le
        ((Arithmetic.add_le_add_direct (Basic.le_refl _) nonnegative).trans_eq (by ring1))

/-- A uniform square bound on two coefficient readings controls the difference of their original integrals. -/
theorem difference_definiteIntegral_sq_le (first last : CoefficientPolynomial) (start finish : Rational)
    (ordered : start ≤ finish) (bound : Rational)
    (uniform : ∀ coordinate : Rational, start ≤ coordinate → coordinate ≤ finish →
      (Evaluation.scalarEval coordinate first - Evaluation.scalarEval coordinate last) ^ 2 ≤ bound) :
    ((definiteIntegral first ⟨start, 0⟩ ⟨finish, 0⟩).re -
      (definiteIntegral last ⟨start, 0⟩ ⟨finish, 0⟩).re) ^ 2 ≤
      2 * bound * (finish - start) ^ 2 := by
  let difference := Ascending.Rational.Basic.add first (Ascending.Rational.Basic.scale (-1) last)
  have squared := definiteIntegral_sq_le difference start finish bound ordered (by
    intro point lower upper
    dsimp only [difference]
    rw [Evaluation.scalarEval_add, Evaluation.scalarEval_scale]
    exact (show (Evaluation.scalarEval point first + -1 * Evaluation.scalarEval point last) ^ 2 =
      (Evaluation.scalarEval point first - Evaluation.scalarEval point last) ^ 2 by ring1).trans_le
      (uniform point lower upper))
  have integralEq : (definiteIntegral difference ⟨start, 0⟩ ⟨finish, 0⟩).re =
      (definiteIntegral first ⟨start, 0⟩ ⟨finish, 0⟩).re -
        (definiteIntegral last ⟨start, 0⟩ ⟨finish, 0⟩).re := by
    dsimp only [difference]
    rw [definiteIntegral_add, definiteIntegral_scale, Gaussian.Basic.add_re, Gaussian.Scale.scale_re]
    ring1
  rw [integralEq] at squared
  have nonnegative := (Arithmetic.sq_nonneg_direct _).trans squared
  exact squared.trans ((show (finish - start) ^ 2 * bound =
    (finish - start) ^ 2 * bound + 0 by ring1).trans_le
    ((Arithmetic.add_le_add_direct (Basic.le_refl _) nonnegative).trans_eq (by ring1)))

/-- Equal scalar readings on the interval give equal original endpoint integrals. -/
theorem definiteIntegral_eq_of_scalarEval (first last : CoefficientPolynomial) (start finish : Rational)
    (ordered : start ≤ finish)
    (same : ∀ time, start ≤ time → time ≤ finish →
      Evaluation.scalarEval time first = Evaluation.scalarEval time last) :
    definiteIntegral first ⟨start, 0⟩ ⟨finish, 0⟩ =
      definiteIntegral last ⟨start, 0⟩ ⟨finish, 0⟩ := by
  have estimate := difference_definiteIntegral_sq_le first last start finish ordered 0 (by
    intro time lower upper
    rw [same time lower upper]
    exact (show (Evaluation.scalarEval time last - Evaluation.scalarEval time last) ^ 2 =
      (0 : Rational) by ring1).trans_le (Basic.le_refl 0))
  have zero := (Arithmetic.sq_eq_zero_direct _).mp
    (Basic.le_antisymm _ _ (estimate.trans_eq (by ring1)) (Arithmetic.sq_nonneg_direct _))
  apply Gaussian.Basic.ext
  · calc
      _ = ((definiteIntegral first ⟨start, 0⟩ ⟨finish, 0⟩).re -
            (definiteIntegral last ⟨start, 0⟩ ⟨finish, 0⟩).re) +
            (definiteIntegral last ⟨start, 0⟩ ⟨finish, 0⟩).re := by ring1
      _ = _ := by rw [zero]; ring1
  · exact (definiteIntegral_im first start finish).trans (definiteIntegral_im last start finish).symm

/-- A sufficiently large list of distinct common samples identifies all endpoint integrals.

The sample count is the normalized coefficient count of the difference.
The samples can be taken at any rational points.
-/
theorem definiteIntegral_eq_of_samples (first last : CoefficientPolynomial) (samples : List Rational)
    (distinct : samples.Nodup)
    (enough : (Dense.toDense first - Dense.toDense last).degreeCount ≤ samples.length)
    (same : ∀ time ∈ samples, Evaluation.scalarEval time first = Evaluation.scalarEval time last)
    (start finish : Rational) :
    definiteIntegral first ⟨start, 0⟩ ⟨finish, 0⟩ =
      definiteIntegral last ⟨start, 0⟩ ⟨finish, 0⟩ := by
  let difference := Dense.toDense first - Dense.toDense last
  have zeros : ∀ x ∈ samples, difference.eval x = 0 := by
    intro x member
    dsimp only [difference]
    rw [Purelib.Polynomial.Dense.Basic.DensePolynomial.eval_sub, Dense.eval, Dense.eval, same x member]
    ring1
  have zero := Purelib.Polynomial.Dense.Rational.Roots.FiniteBound.isZero_of_nodup_zeros
    difference samples distinct enough zeros
  have everywhere (x : Rational) : Evaluation.scalarEval x first = Evaluation.scalarEval x last := by
    have actual := Purelib.Polynomial.Dense.Basic.DensePolynomial.eval_eq_zero_of_isZero zero x
    dsimp only [difference] at actual
    rw [Purelib.Polynomial.Dense.Basic.DensePolynomial.eval_sub, Dense.eval, Dense.eval] at actual
    calc
      _ = (Evaluation.scalarEval x first - Evaluation.scalarEval x last) + Evaluation.scalarEval x last := by ring1
      _ = Evaluation.scalarEval x last := by rw [actual, zero_add]
  rcases Basic.le_total start finish with ordered | reversed
  · exact definiteIntegral_eq_of_scalarEval first last start finish ordered (fun t _ _ => everywhere t)
  · rw [definiteIntegral_reverse first ⟨finish, 0⟩ ⟨start, 0⟩,
      definiteIntegral_reverse last ⟨finish, 0⟩ ⟨start, 0⟩,
      definiteIntegral_eq_of_scalarEval first last finish start reversed (fun t _ _ => everywhere t)]

end

end Purelib.Polynomial.Ascending.Rational.Integral
