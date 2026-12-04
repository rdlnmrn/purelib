module

import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Rat.Fraction.Order.Arithmetic

public import Purelib.Polynomial.Ascending.Rational.Integral
public import Purelib.Polynomial.Ascending.Rational.GaussianEvaluation
import Purelib.Integration.Polynomial.Gaussian.Cell.Bounds
import Purelib.Integration.Polynomial.Gaussian.Segment.Rational
import Purelib.Integration.Polynomial.Gaussian.Segment.Basic
import Purelib.Polynomial.Ascending.Gaussian.Evaluation
import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Tactic.Ring

/-!
# Whole-interval norm bounds for original coefficient integrals

The original polynomial is adopted by the original interval source segment.
Its actual local table reads the original coefficient at every affine point.
The existing cell primitive estimate therefore bounds the same exact sample
with its original interval length squared.
-/

public section

namespace Purelib.Polynomial.Ascending.Rational.Integral

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Polynomial
open Purelib.Polynomial.Ascending.Rational.Basic (CoefficientPolynomial)
open Purelib.Integration.Polynomial.Gaussian.Segment.Basic (PolynomialSegment)
open Purelib.Geometry.Rational (Box)

/-- A bound on every original interval coefficient controls the actual coefficient integral with its squared length. -/
theorem normSq_definiteIntegral_le (polynomial : CoefficientPolynomial) (start finish : Rational)
    (ordered : start ≤ finish) (bound : Rational)
    (uniform : ∀ coordinate : Rational, start ≤ coordinate → coordinate ≤ finish →
      Canonical.normSq (GaussianEvaluation.eval polynomial ⟨coordinate, 0⟩) ≤ bound) :
    Canonical.normSq (definiteIntegral polynomial ⟨start, 0⟩ ⟨finish, 0⟩) ≤
      2 * ((finish - start) ^ 2 * bound) := by
  let original := PolynomialSegment.ofRationalInterval polynomial ⟨start, 0⟩ ⟨finish, 0⟩
  have estimate := original.model.integralSample_normSq_le_of_coefficient bound (by
    intro parameter lower upper
    change Canonical.normSq (Ascending.Gaussian.Evaluation.eval
      (PolynomialSegment.ofRationalInterval polynomial ⟨start, 0⟩ ⟨finish, 0⟩).polynomial ⟨parameter, 0⟩) ≤ bound
    rewrite [PolynomialSegment.ofRationalInterval_eval_real]
    have inside := Box.coordinate_between ⟨Purelib.Data.Rat.Fraction.Order.Basic.le_refl start, ordered⟩
      ⟨ordered, Purelib.Data.Rat.Fraction.Order.Basic.le_refl finish⟩ ⟨lower, upper⟩
    exact uniform _ inside.1 inside.2)
  change Canonical.normSq (PolynomialSegment.ofRationalInterval polynomial ⟨start, 0⟩ ⟨finish, 0⟩).integralSample ≤
    2 * (Canonical.normSq ((⟨finish, 0⟩ : Canonical) - ⟨start, 0⟩) * bound) at estimate
  have displacement : Canonical.normSq ((⟨finish, 0⟩ : Canonical) - ⟨start, 0⟩) = (finish - start) ^ 2 := by
    change (finish - start) * (finish - start) + (0 - 0 : Rational) * (0 - 0) = _
    ring1
  rewrite [PolynomialSegment.ofRationalInterval_sample, displacement] at estimate
  exact estimate

/-- A true coefficient discrepancy bounds the difference of the same two original finite polynomial integrals.

Both polynomial owners and their actual ordered interval endpoints remain
unchanged. The existing whole-interval polynomial FTC bound is applied to
their actual coefficient difference; no integral discrepancy is assumed.
-/
theorem difference_definiteIntegral_sq_le (first last : CoefficientPolynomial) (start finish : Rational)
    (ordered : start ≤ finish) (bound : Rational)
    (uniform : ∀ coordinate : Rational, start ≤ coordinate → coordinate ≤ finish →
      (Evaluation.scalarEval coordinate first -
        Evaluation.scalarEval coordinate last) ^ 2 ≤ bound) :
    ((definiteIntegral first ⟨start, 0⟩ ⟨finish, 0⟩).re -
      (definiteIntegral last ⟨start, 0⟩ ⟨finish, 0⟩).re) ^ 2 ≤
      2 * bound * (finish - start) ^ 2 := by
  let difference := Basic.add first (Basic.scale (-1) last)
  have estimate := normSq_definiteIntegral_le difference start finish ordered bound (by
    intro coordinate lower upper
    change Canonical.normSq (GaussianEvaluation.eval
      (Basic.add first (Basic.scale (-1) last))
      (Gaussian.RationalEmbedding.ComplexLog.scalar coordinate)) ≤ bound
    rewrite [GaussianEvaluation.eval_add, GaussianEvaluation.eval_scale,
      GaussianEvaluation.eval_scalar, GaussianEvaluation.eval_scalar]
    have same : Canonical.normSq
        (Gaussian.RationalEmbedding.PolynomialEmbedding.coordinate
          (Evaluation.scalarEval coordinate first) +
        Gaussian.Scale.scale (-1) (Gaussian.RationalEmbedding.PolynomialEmbedding.coordinate
          (Evaluation.scalarEval coordinate last))) =
      (Evaluation.scalarEval coordinate first -
        Evaluation.scalarEval coordinate last) ^ 2 := by
      dsimp only [Canonical.normSq, Gaussian.RationalEmbedding.PolynomialEmbedding.coordinate,
        Gaussian.Basic.add_re, Gaussian.Basic.add_im, Gaussian.Scale.scale_re, Gaussian.Scale.scale_im]
      ring1
    exact same.trans_le (uniform coordinate lower upper))
  have realIntegral (polynomial : CoefficientPolynomial) :
      (definiteIntegral polynomial ⟨start, 0⟩ ⟨finish, 0⟩).im = 0 := by
    dsimp only [definiteIntegral]
    change (GaussianEvaluation.eval _ (Gaussian.RationalEmbedding.ComplexLog.scalar finish) -
      GaussianEvaluation.eval _ (Gaussian.RationalEmbedding.ComplexLog.scalar start)).im = _
    rewrite [GaussianEvaluation.eval_scalar, GaussianEvaluation.eval_scalar]
    change (0 : Rational) - 0 = 0
    ring1
  change Canonical.normSq (definiteIntegral
    (Basic.add first (Basic.scale (-1) last))
    ⟨start, 0⟩ ⟨finish, 0⟩) ≤ _ at estimate
  rewrite [definiteIntegral_add, definiteIntegral_scale, Canonical.normSq,
    Gaussian.Basic.add_re, Gaussian.Basic.add_im, Gaussian.Scale.scale_re, Gaussian.Scale.scale_im,
    realIntegral first, realIntegral last] at estimate
  exact (show ((definiteIntegral first ⟨start, 0⟩ ⟨finish, 0⟩).re -
        (definiteIntegral last ⟨start, 0⟩ ⟨finish, 0⟩).re) ^ 2 =
      ((definiteIntegral first ⟨start, 0⟩ ⟨finish, 0⟩).re +
        (-1) * (definiteIntegral last ⟨start, 0⟩ ⟨finish, 0⟩).re) *
      ((definiteIntegral first ⟨start, 0⟩ ⟨finish, 0⟩).re +
        (-1) * (definiteIntegral last ⟨start, 0⟩ ⟨finish, 0⟩).re) +
        (0 + (-1) * 0) * (0 + (-1) * 0) by ring1).trans_le (estimate.trans_eq (by ring1))

/-- Equal scalar coefficient readings on the actual ordered interval have equal original polynomial integrals.

The two original polynomials and their endpoints remain distinct operands.
The existing finite coefficient discrepancy bound is applied at error zero;
real-axis evaluation supplies the exact imaginary readback independently.
-/
theorem definiteIntegral_eq_of_scalarEval (first last : CoefficientPolynomial) (start finish : Rational)
    (ordered : start ≤ finish)
    (same : ∀ time, start ≤ time → time ≤ finish →
      Evaluation.scalarEval time first = Evaluation.scalarEval time last) :
    definiteIntegral first ⟨start, 0⟩ ⟨finish, 0⟩ =
      definiteIntegral last ⟨start, 0⟩ ⟨finish, 0⟩ := by
  have estimate := difference_definiteIntegral_sq_le first last start finish ordered 0 (by
    intro time lower upper
    rewrite [same time lower upper]
    exact (show (Evaluation.scalarEval time last - Evaluation.scalarEval time last) ^ 2 =
      (0 : Rational) by ring1).trans_le (Purelib.Data.Rat.Fraction.Order.Basic.le_refl 0))
  have zero := (Arithmetic.sq_eq_zero_direct
    ((definiteIntegral first ⟨start, 0⟩ ⟨finish, 0⟩).re -
      (definiteIntegral last ⟨start, 0⟩ ⟨finish, 0⟩).re)).mp
      (le_antisymm (estimate.trans_eq (by ring1)) (Arithmetic.sq_nonneg_direct _))
  have realIntegral (polynomial : CoefficientPolynomial) :
      (definiteIntegral polynomial ⟨start, 0⟩ ⟨finish, 0⟩).im = 0 := by
    dsimp only [definiteIntegral]
    change (GaussianEvaluation.eval _ (Gaussian.RationalEmbedding.ComplexLog.scalar finish) -
      GaussianEvaluation.eval _ (Gaussian.RationalEmbedding.ComplexLog.scalar start)).im = _
    rewrite [GaussianEvaluation.eval_scalar, GaussianEvaluation.eval_scalar]
    change (0 : Rational) - 0 = 0
    ring1
  apply Gaussian.Basic.ext
  · calc
      _ = ((definiteIntegral first ⟨start, 0⟩ ⟨finish, 0⟩).re -
          (definiteIntegral last ⟨start, 0⟩ ⟨finish, 0⟩).re) +
            (definiteIntegral last ⟨start, 0⟩ ⟨finish, 0⟩).re := by ring1
      _ = _ := by rewrite [zero]; ring1
  · exact (realIntegral first).trans (realIntegral last).symm

end Purelib.Polynomial.Ascending.Rational.Integral
