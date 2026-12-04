module

public import Purelib.Polynomial.Ascending.Rational.Integral
import Purelib.Polynomial.Ascending.Rational.Antiderivative
import Purelib.Polynomial.Ascending.Rational.Evaluation
import Purelib.Polynomial.Ascending.Rational.GaussianEvaluation
import Purelib.Polynomial.Ascending.Gaussian.RationalEmbedding.Basic
import Purelib.Polynomial.Ascending.Gaussian.RationalEmbedding.Derivative
import Purelib.Polynomial.Ascending.Gaussian.RationalEmbedding.Evaluation
import Purelib.Polynomial.Ascending.Gaussian.Dense.Evaluation
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box.Taylor
import Purelib.Polynomial.Dense.Gaussian.GCD
import Purelib.Data.Rat.Geometric.Depth
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Scale
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric
/-!
# Order bounds for original finite polynomial integrals

The same original antiderivative supplies the finite Taylor estimate.
Repeated midpoint subdivision removes its quadratic remainder at a finite
depth determined by any putative positive gap. Whole-interval coefficient
bounds therefore bound the original endpoint integral, including intervals
of zero length. No completed integral or limiting partition is introduced.
-/

namespace Purelib.Polynomial.Ascending.Rational.Integral

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Polynomial
open Purelib.Polynomial.Ascending.Rational.Basic (CoefficientPolynomial)
open Purelib.Geometry.Rational (Box)

/-- Finite midpoint subdivision reduces the same one-sided quadratic remainder. -/
private theorem increment_at_depth (value : Rational → Rational) (first last bound remainder : Rational)
    (nonnegative : 0 ≤ remainder)
    (localBound : ∀ x y : Rational, first ≤ x → x ≤ y → y ≤ last →
      value y - value x ≤ bound * (y - x) + remainder * (y - x) ^ 2)
    (depth : Nat) {x y : Rational} (lower : first ≤ x) (ordered : x ≤ y) (upper : y ≤ last) :
    value y - value x ≤ bound * (y - x) + remainder * (2 / 3 : Rational) ^ depth * (y - x) ^ 2 := by
  induction depth generalizing x y with
  | zero =>
      rewrite [pow_zero, Rat.Fraction.Field.mul_one_direct]
      exact localBound x y lower ordered upper
  | succ depth ih =>
      let middle := (x + y) / 2
      have twice : middle * 2 = x + y := Rat.Fraction.Field.div_mul_cancel_of_ne _ _ (by decide)
      have left : x ≤ middle := by
        apply Arithmetic.le_of_mul_le_mul_right_direct (c := 2) ?_ (by decide)
        rewrite [twice]
        exact (show x * 2 = x + x by ring1).trans_le
          (Arithmetic.add_le_add_direct (Basic.le_refl x) ordered)
      have right : middle ≤ y := by
        apply Arithmetic.le_of_mul_le_mul_right_direct (c := 2) ?_ (by decide)
        rewrite [twice]
        exact (Arithmetic.add_le_add_direct ordered (Basic.le_refl y)).trans_eq (by ring1)
      have half : (middle - x) * 2 = y - x := by
        calc
          _ = middle * 2 - x * 2 := by ring1
          _ = _ := by rewrite [twice]; ring1
      have equal : y - middle = middle - x := by
        apply Rat.Fraction.Field.mul_right_cancel_of_ne (c := 2) (by decide)
        calc
          _ = y * 2 - middle * 2 := by ring1
          _ = y - x := by rewrite [twice]; ring1
          _ = _ := half.symm
      have squares : (middle - x) ^ 2 + (y - middle) ^ 2 ≤ (2 / 3 : Rational) * (y - x) ^ 2 := by
        have quarter : 4 * (middle - x) ^ 2 = (y - x) ^ 2 := by
          calc
            _ = ((middle - x) * 2) ^ 2 := by ring1
            _ = _ := by rewrite [half]; rfl
        rewrite [equal, ← quarter]
        have scaled := Arithmetic.mul_le_mul_of_nonneg_right_direct
          (by decide : (2 : Rational) ≤ (2 / 3 : Rational) * 4) (Arithmetic.sq_nonneg_direct (middle - x))
        exact (show (middle - x) ^ 2 + (middle - x) ^ 2 = 2 * (middle - x) ^ 2 by ring1).trans_le
          (scaled.trans_eq (by ring1))
      have firstBound := ih lower left (right.trans upper)
      have lastBound := ih (lower.trans left) right upper
      have sum := Arithmetic.add_le_add_direct firstBound lastBound
      have paid := Arithmetic.mul_le_mul_of_nonneg_left_direct squares
        (Arithmetic.mul_nonneg_direct nonnegative (Arithmetic.pow_nonneg_direct
          (by decide : (0 : Rational) ≤ 2 / 3) depth))
      calc
        _ = (value middle - value x) + (value y - value middle) := by ring1
        _ ≤ _ := sum
        _ = bound * (y - x) + (remainder * (2 / 3 : Rational) ^ depth) *
            ((middle - x) ^ 2 + (y - middle) ^ 2) := by ring1
        _ ≤ bound * (y - x) + (remainder * (2 / 3 : Rational) ^ depth) *
            ((2 / 3 : Rational) * (y - x) ^ 2) :=
          Arithmetic.add_le_add_direct (Basic.le_refl _) paid
        _ = _ := by rewrite [pow_succ]; ring1

/-- A finite gap-dependent subdivision removes the original one-sided quadratic remainder. -/
private theorem increment_le (value : Rational → Rational) (first last bound remainder : Rational)
    (ordered : first ≤ last) (nonnegative : 0 ≤ remainder)
    (localBound : ∀ x y : Rational, first ≤ x → x ≤ y → y ≤ last →
      value y - value x ≤ bound * (y - x) + remainder * (y - x) ^ 2) :
    value last - value first ≤ bound * (last - first) := by
  apply Arithmetic.le_of_not_gt_direct
  intro contrary
  let gap := value last - value first - bound * (last - first)
  have positive : 0 < gap := Arithmetic.sub_pos_direct contrary
  let depth := Depth.geometricDepth (remainder * (last - first) ^ 2) (gap / 2)
  have small := Depth.geometricDepth_sufficient
    (Arithmetic.mul_nonneg_direct nonnegative (Arithmetic.sq_nonneg_direct (last - first)))
    (Field.div_pos_direct positive (by decide : (0 : Rational) < 2))
  change (2 / 3 : Rational) ^ depth * (remainder * (last - first) ^ 2) ≤ gap / 2 at small
  have half : gap / 2 < gap := (Field.div_lt_iff_pos (by decide : (0 : Rational) < 2)).mpr
    ((show gap = gap * 1 by ring1).trans_lt
      (Arithmetic.mul_lt_mul_of_pos_left_direct positive (by decide : (1 : Rational) < 2)))
  have impossible : value last - value first < value last - value first := by
    calc
      _ ≤ bound * (last - first) + remainder * (2 / 3 : Rational) ^ depth * (last - first) ^ 2 :=
        increment_at_depth value first last bound remainder nonnegative localBound depth
          (Basic.le_refl _) ordered (Basic.le_refl _)
      _ = bound * (last - first) + (2 / 3 : Rational) ^ depth * (remainder * (last - first) ^ 2) := by ring1
      _ ≤ bound * (last - first) + gap / 2 := Arithmetic.add_le_add_direct (Basic.le_refl _) small
      _ < bound * (last - first) + gap := Arithmetic.add_lt_add_left_direct half _
      _ = _ := by dsimp only [gap]; ring1
  exact impossible.2 (Basic.le_refl _)

/-- The original embedded antiderivative gives a one-sided real Taylor bound on the same interval. -/
private theorem primitive_increment (polynomial : CoefficientPolynomial) (first last : Rational)
    (ordered : first ≤ last) :
    ∃ remainder : Rational, 0 ≤ remainder ∧ ∀ x y : Rational, first ≤ x → x ≤ y → y ≤ last →
      Evaluation.scalarEval y (Antiderivative.antiderivative 0 polynomial) -
          Evaluation.scalarEval x (Antiderivative.antiderivative 0 polynomial) ≤
        Evaluation.scalarEval x polynomial * (y - x) + remainder * (y - x) ^ 2 := by
  let original := Antiderivative.antiderivative 0 polynomial
  let dense := Ascending.Gaussian.Dense.Evaluation.toDense
    (Ascending.Gaussian.RationalEmbedding.Basic.ofRational original)
  let box : Box := ⟨first, last, 0, 0, ordered, Basic.le_refl 0⟩
  let bound := Dense.Gaussian.Bounds.Box.Taylor.denseTaylorRemainderBound dense box
  have positive : 0 < bound := Dense.Gaussian.Bounds.Box.Taylor.denseTaylorRemainderBound_pos dense box
  have enlarged : bound ≤ (bound + 1) ^ 2 := by
    apply Arithmetic.le_of_sub_nonneg_direct
    have nonnegative := Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct bound) positive.le
    have shifted := Arithmetic.add_le_add_direct nonnegative (by decide : (0 : Rational) ≤ 1)
    exact shifted.trans_eq (by ring1)
  have remainderNonnegative : 0 ≤ bound + 1 :=
    (show (0 : Rational) = 0 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct positive.le (by decide : (0 : Rational) ≤ 1))
  refine ⟨bound + 1, remainderNonnegative, ?_⟩
  intro x y lower middle upper
  have firstInside : box.Contains (⟨x, 0⟩ : Gaussian.Basic.Canonical) :=
    ⟨lower, middle.trans upper, Basic.le_refl 0, Basic.le_refl 0⟩
  have lastInside : box.Contains (⟨y, 0⟩ : Gaussian.Basic.Canonical) :=
    ⟨lower.trans middle, upper, Basic.le_refl 0, Basic.le_refl 0⟩
  have estimate := Dense.Gaussian.Bounds.Box.Taylor.normSq_dense_taylor_remainder_le_denseTaylorRemainderBound
    dense lastInside firstInside
  have firstValue := Ascending.Gaussian.RationalEmbedding.Evaluation.toDense_eval_scalar original x
  have lastValue := Ascending.Gaussian.RationalEmbedding.Evaluation.toDense_eval_scalar original y
  have derivative := Ascending.Gaussian.RationalEmbedding.Derivative.toDense_derivative_scalar original x
  dsimp only [original] at derivative
  rewrite [Antiderivative.derivative_antiderivative] at derivative
  change dense.eval ⟨x, 0⟩ = (⟨Evaluation.scalarEval x original, 0⟩ : Gaussian.Basic.Canonical) at firstValue
  change dense.eval ⟨y, 0⟩ = (⟨Evaluation.scalarEval y original, 0⟩ : Gaussian.Basic.Canonical) at lastValue
  change (Dense.Gaussian.GCD.derivative dense).eval ⟨x, 0⟩ =
    (⟨Evaluation.scalarEval x polynomial, 0⟩ : Gaussian.Basic.Canonical) at derivative
  rewrite [lastValue, firstValue, derivative] at estimate
  have scalarNorm (a b c : Rational) :
      Gaussian.Norm.Basic.normSq ((⟨a, 0⟩ : Gaussian.Basic.Canonical) - ⟨b, 0⟩ -
        (⟨c, 0⟩ : Gaussian.Basic.Canonical) * ((⟨y, 0⟩ : Gaussian.Basic.Canonical) - ⟨x, 0⟩)) =
        (a - b - c * (y - x)) ^ 2 := by
    dsimp only [Gaussian.Norm.Basic.normSq, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im,
      Gaussian.Basic.mul_re, Gaussian.Basic.mul_im]
    ring1
  have displacementNorm : Gaussian.Norm.Basic.normSq
      ((⟨y, 0⟩ : Gaussian.Basic.Canonical) - ⟨x, 0⟩) = (y - x) ^ 2 := by
    dsimp only [Gaussian.Norm.Basic.normSq, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im]
    ring1
  rewrite [scalarNorm, displacementNorm] at estimate
  have squares := estimate.trans (Arithmetic.mul_le_mul_of_nonneg_right_direct enlarged
    (Arithmetic.sq_nonneg_direct ((y - x) ^ 2)))
  have squared : (bound + 1) ^ 2 * ((y - x) ^ 2) ^ 2 = ((bound + 1) * (y - x) ^ 2) ^ 2 := by ring1
  rewrite [squared] at squares
  have displacement := Arithmetic.le_of_sq_le_sq_direct
    (Arithmetic.mul_nonneg_direct remainderNonnegative
      (Arithmetic.sq_nonneg_direct (y - x))) squares
  calc
    _ = (Evaluation.scalarEval y original - Evaluation.scalarEval x original -
        Evaluation.scalarEval x polynomial * (y - x)) + Evaluation.scalarEval x polynomial * (y - x) := by ring1
    _ ≤ (bound + 1) * (y - x) ^ 2 + Evaluation.scalarEval x polynomial * (y - x) :=
      Arithmetic.add_le_add_direct displacement (Basic.le_refl _)
    _ = _ := by ring1

/-- The original antiderivative's real endpoint values give this same original integral coordinate. -/
private theorem integral_coordinate (polynomial : CoefficientPolynomial) (first last : Rational) :
    definiteIntegral polynomial ⟨first, 0⟩ ⟨last, 0⟩ =
      (⟨Evaluation.scalarEval last (Antiderivative.antiderivative 0 polynomial) -
        Evaluation.scalarEval first (Antiderivative.antiderivative 0 polynomial), 0⟩ : Gaussian.Basic.Canonical) := by
  have start := GaussianEvaluation.eval_scalar first (Antiderivative.antiderivative 0 polynomial)
  have finish := GaussianEvaluation.eval_scalar last (Antiderivative.antiderivative 0 polynomial)
  change GaussianEvaluation.eval _ ⟨first, 0⟩ = (⟨_, 0⟩ : Gaussian.Basic.Canonical) at start
  change GaussianEvaluation.eval _ ⟨last, 0⟩ = (⟨_, 0⟩ : Gaussian.Basic.Canonical) at finish
  dsimp only [definiteIntegral]
  rewrite [start, finish]
  apply Gaussian.Basic.ext
  · rfl
  · change (0 : Rational) - 0 = 0
    ring1

public section

/-- The original rational polynomial's endpoint integral on the real axis has zero imaginary coordinate. -/
theorem definiteIntegral_im (polynomial : CoefficientPolynomial) (first last : Rational) :
    (definiteIntegral polynomial ⟨first, 0⟩ ⟨last, 0⟩).im = 0 :=
  congrArg Gaussian.Basic.im (integral_coordinate polynomial first last)

/-- A whole-interval upper coefficient bound bounds the real coordinate of the same original endpoint integral.

The endpoints may coincide and the upper bound may have either sign.
The original coefficient table and its antiderivative are unchanged.
-/
theorem definiteIntegral_le (polynomial : CoefficientPolynomial) (first last upper : Rational)
    (ordered : first ≤ last)
    (bounded : ∀ time : Rational, first ≤ time → time ≤ last → Evaluation.scalarEval time polynomial ≤ upper) :
    (definiteIntegral polynomial ⟨first, 0⟩ ⟨last, 0⟩).re ≤ (last - first) * upper := by
  obtain ⟨remainder, nonnegative, localBound⟩ := primitive_increment polynomial first last ordered
  have estimate := increment_le (fun time => Evaluation.scalarEval time (Antiderivative.antiderivative 0 polynomial))
    first last upper remainder ordered nonnegative (by
      intro x y lower middle finish
      have coefficient := Arithmetic.mul_le_mul_of_nonneg_right_direct
        (bounded x lower (middle.trans finish)) (Arithmetic.sub_nonneg_direct middle)
      exact (localBound x y lower middle finish).trans
        (Arithmetic.add_le_add_direct coefficient (Basic.le_refl _)))
  rewrite [integral_coordinate]
  exact estimate.trans_eq (by ring1)

/-- A whole-interval lower coefficient bound bounds the real coordinate of the same original endpoint integral.

The proof transports the upper bound on the original negatively scaled
coefficient table through exact integral linearity. No new endpoint sample
or primitive is supplied as a premise.
-/
theorem le_definiteIntegral (polynomial : CoefficientPolynomial) (first last lower : Rational)
    (ordered : first ≤ last)
    (bounded : ∀ time : Rational, first ≤ time → time ≤ last → lower ≤ Evaluation.scalarEval time polynomial) :
    (last - first) * lower ≤ (definiteIntegral polynomial ⟨first, 0⟩ ⟨last, 0⟩).re := by
  have negated := definiteIntegral_le (Basic.scale (-1) polynomial) first last (-lower) ordered (by
    intro time start stop
    rewrite [Evaluation.scalarEval_scale]
    exact (show -1 * Evaluation.scalarEval time polynomial = -Evaluation.scalarEval time polynomial by ring1).trans_le
      (Arithmetic.neg_le_neg_direct (bounded time start stop)))
  rewrite [definiteIntegral_scale, Gaussian.Scale.scale_re] at negated
  have reversed := Arithmetic.neg_le_neg_direct negated
  exact (show (last - first) * lower = -((last - first) * -lower) by ring1).trans_le
    (reversed.trans_eq (by ring1))

/-- Genuine whole-interval coefficient bounds enclose the same original finite polynomial endpoint integral. -/
theorem definiteIntegral_bounds (polynomial : CoefficientPolynomial) (first last lower upper : Rational)
    (ordered : first ≤ last)
    (bounded : ∀ time : Rational, first ≤ time → time ≤ last →
      lower ≤ Evaluation.scalarEval time polynomial ∧ Evaluation.scalarEval time polynomial ≤ upper) :
    (last - first) * lower ≤ (definiteIntegral polynomial ⟨first, 0⟩ ⟨last, 0⟩).re ∧
      (definiteIntegral polynomial ⟨first, 0⟩ ⟨last, 0⟩).re ≤ (last - first) * upper :=
  ⟨le_definiteIntegral polynomial first last lower ordered (fun time start stop => (bounded time start stop).1),
    definiteIntegral_le polynomial first last upper ordered (fun time start stop => (bounded time start stop).2)⟩

/-- A nonnegative original polynomial coefficient throughout an ordered interval gives a nonnegative actual integral. -/
theorem definiteIntegral_nonneg (polynomial : CoefficientPolynomial) (first last : Rational)
    (ordered : first ≤ last)
    (nonnegative : ∀ time : Rational, first ≤ time → time ≤ last → 0 ≤ Evaluation.scalarEval time polynomial) :
    0 ≤ (definiteIntegral polynomial ⟨first, 0⟩ ⟨last, 0⟩).re :=
  (show (0 : Rational) = (last - first) * 0 by ring1).trans_le
    (le_definiteIntegral polynomial first last 0 ordered nonnegative)

end

end Purelib.Polynomial.Ascending.Rational.Integral
