module

public import Purelib.Polynomial.Dense.Gaussian.Constants

public import Purelib.Polynomial.Winding.Polygon.Comparison
import Purelib.Polynomial.Dense.Rational.CauchyIndex.Comparison.Dominance
import Purelib.Polynomial.Dense.Gaussian.Path.Components
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Polynomial.Clearance.Pair.Basic
import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Fraction

/-! Pointwise quantitative dominance constructs the existing finite
segment homotopy certificate. A positive reference lower bound and a
small squared residual supply that dominance without a separate source
clearance witness.
-/

public section

namespace Purelib.Polynomial.Winding.Polygon.Comparison.SegmentHomotopyFormula

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)

/-- Construct the finite synchronized segment comparison from a positive squared-norm dominance margin.

The margin separates the source value from its difference with the target
throughout the unit interval. It supplies the original source clearance
and both endpoint nonvanishing proofs internally.
-/
theorem of_normDominance (p q : CoefficientPolynomial)
    (sourceStart sourceFinish targetStart targetFinish : Gaussian.Basic.Canonical)
    (bound : Fraction.Rational) (positive : 0 < bound)
    (dominance : ∀ time : Fraction.Rational, 0 ≤ time ∧ time ≤ 1 →
      bound ≤ Gaussian.Norm.Basic.normSq (p.eval (Affine.line sourceStart (sourceFinish - sourceStart) time)) -
        Gaussian.Norm.Basic.normSq (p.eval (Affine.line sourceStart (sourceFinish - sourceStart) time) -
          q.eval (Affine.line targetStart (targetFinish - targetStart) time))) :
    SegmentHomotopyFormula p q sourceStart sourceFinish targetStart targetFinish := by
  let A := Path.Components.pathReal p sourceStart (sourceFinish - sourceStart)
  let B := Path.Components.pathImag p sourceStart (sourceFinish - sourceStart)
  let U := Path.Components.pathReal q targetStart (targetFinish - targetStart)
  let V := Path.Components.pathImag q targetStart (targetFinish - targetStart)
  let C := U - A
  let D := V - B
  have sourceLower (time : Fraction.Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
      bound ≤ Gaussian.Norm.Basic.normSq (p.eval (Affine.line sourceStart (sourceFinish - sourceStart) time)) :=
    (dominance time inside).trans
      ((Order.Arithmetic.sub_le_sub_direct (Fraction.Order.Basic.le_refl _)
        (Gaussian.Norm.Basic.normSq_nonneg _)).trans_eq (by ring1))
  let clearance : Clearance.Pair.Basic.Certificate A B ⟨0, 1, by decide⟩ :=
    { bound := bound
      positive := positive
      lower := by
        intro time inside
        have lower := sourceLower time inside
        simpa only [-eq_self, -iff_self, A, B, Path.Components.eval_pathReal,
          Path.Components.eval_pathImag, Gaussian.Norm.Basic.normSq] using lower }
  refine ⟨?_, ?_, ?_⟩
  · intro zero
    have nonzero := positive.trans_le (sourceLower 0 ⟨Fraction.Order.Basic.le_refl _, by decide⟩)
    rewrite [Affine.Segment.line_segment_zero, zero, Gaussian.Norm.Basic.normSq_zero] at nonzero
    exact (by decide : ¬ (0 : Fraction.Rational) < 0) nonzero
  · intro zero
    have nonzero := positive.trans_le (sourceLower 1 ⟨by decide, Fraction.Order.Basic.le_refl _⟩)
    rewrite [Affine.Segment.line_segment_one, zero, Gaussian.Norm.Basic.normSq_zero] at nonzero
    exact (by decide : ¬ (0 : Fraction.Rational) < 0) nonzero
  · apply Dense.Rational.CauchyIndex.Comparison.Dominance.lineData_of_normDominance
      (A := A) (B := B) (C := C) (D := D) (U := U) (V := V) (by decide) clearance bound positive
    · intro time inside
      have sourceEq : A.eval time ^ 2 + B.eval time ^ 2 =
          Gaussian.Norm.Basic.normSq (p.eval (Affine.line sourceStart (sourceFinish - sourceStart) time)) := by
        simp only [-eq_self, -iff_self, A, B, Path.Components.eval_pathReal,
          Path.Components.eval_pathImag, Gaussian.Norm.Basic.normSq]
        rfl
      have errorEq : C.eval time ^ 2 + D.eval time ^ 2 =
          Gaussian.Norm.Basic.normSq (p.eval (Affine.line sourceStart (sourceFinish - sourceStart) time) -
            q.eval (Affine.line targetStart (targetFinish - targetStart) time)) := by
        have reversed : C.eval time ^ 2 + D.eval time ^ 2 =
            Gaussian.Norm.Basic.normSq (q.eval (Affine.line targetStart (targetFinish - targetStart) time) -
              p.eval (Affine.line sourceStart (sourceFinish - sourceStart) time)) := by
          simp only [-eq_self, -iff_self, C, D, U, V, A, B, Dense.Basic.DensePolynomial.eval_sub,
            Path.Components.eval_pathReal, Path.Components.eval_pathImag,
            Gaussian.Norm.Basic.normSq, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im]
          rfl
        exact reversed.trans (Gaussian.Norm.Bounds.normSq_sub_symm _ _)
      exact (dominance time inside).trans_eq
        (congrArg₂ (fun first second : Fraction.Rational => first - second) sourceEq.symm errorEq.symm)
    · intro time
      simp only [-eq_self, -iff_self, C, Dense.Basic.DensePolynomial.eval_sub]
      ring1
    · intro time
      simp only [-eq_self, -iff_self, D, Dense.Basic.DensePolynomial.eval_sub]
      ring1

/-- A common nonzero Gaussian factor transports a displayed norm-dominance margin.

Both original segments and their polynomial owners remain unchanged. The
new polynomial images have margin `normSq factor * bound`, obtained from
the supplied pointwise margin by multiplicativity of squared norm.
-/
theorem of_normDominance_mul_left (p q : CoefficientPolynomial)
    (sourceStart sourceFinish targetStart targetFinish : Gaussian.Basic.Canonical)
    (bound : Fraction.Rational) (positive : 0 < bound)
    (dominance : ∀ time : Fraction.Rational, 0 ≤ time ∧ time ≤ 1 →
      bound ≤ Gaussian.Norm.Basic.normSq
          (p.eval (Affine.line sourceStart (sourceFinish - sourceStart) time)) -
        Gaussian.Norm.Basic.normSq
          (p.eval (Affine.line sourceStart (sourceFinish - sourceStart) time) -
            q.eval (Affine.line targetStart (targetFinish - targetStart) time)))
    (factor : Gaussian.Basic.Canonical) (nonzero : factor ≠ 0) :
    SegmentHomotopyFormula (Constants.gaussianConstant factor * p)
      (Constants.gaussianConstant factor * q) sourceStart sourceFinish targetStart targetFinish := by
  refine of_normDominance _ _ sourceStart sourceFinish targetStart targetFinish
    (Gaussian.Norm.Basic.normSq factor * bound)
    (Order.Arithmetic.mul_pos_direct
      (Gaussian.Norm.Basic.normSq_pos nonzero) positive) ?_
  intro time inside
  have scaled := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
    (dominance time inside) (Gaussian.Norm.Basic.normSq_nonneg factor)
  have reading (source target : Gaussian.Basic.Canonical) :
      Gaussian.Norm.Basic.normSq (factor * source) -
          Gaussian.Norm.Basic.normSq (factor * source - factor * target) =
        Gaussian.Norm.Basic.normSq factor *
          (Gaussian.Norm.Basic.normSq source - Gaussian.Norm.Basic.normSq (source - target)) := by
    have difference : factor * source - factor * target = factor * (source - target) := by ring1
    rw [difference, Gaussian.Norm.Basic.normSq_mul, Gaussian.Norm.Basic.normSq_mul]
    ring1
  have paid := scaled.trans_eq (reading
    (p.eval (Affine.line sourceStart (sourceFinish - sourceStart) time))
    (q.eval (Affine.line targetStart (targetFinish - targetStart) time))).symm
  simpa only [-eq_self, -iff_self, Dense.Basic.DensePolynomial.eval_mul,
    Constants.gaussianConstant_eval] using paid

/-- A positive reference quadrance and a small squared residual construct the same finite segment homotopy.

The target quadrance is at least four times the supplied positive bound,
and the squared source-target difference is at most one quarter of that
bound. The squared triangle estimate gives the required source dominance.
-/
theorem of_referenceBounds (p q : CoefficientPolynomial)
    (sourceStart sourceFinish targetStart targetFinish : Gaussian.Basic.Canonical)
    (bound : Fraction.Rational) (positive : 0 < bound)
    (reference : ∀ time : Fraction.Rational, 0 ≤ time ∧ time ≤ 1 →
      4 * bound ≤ Gaussian.Norm.Basic.normSq (q.eval (Affine.line targetStart (targetFinish - targetStart) time)))
    (error : ∀ time : Fraction.Rational, 0 ≤ time ∧ time ≤ 1 →
      Gaussian.Norm.Basic.normSq (p.eval (Affine.line sourceStart (sourceFinish - sourceStart) time) -
        q.eval (Affine.line targetStart (targetFinish - targetStart) time)) ≤ bound / 4) :
    SegmentHomotopyFormula p q sourceStart sourceFinish targetStart targetFinish := by
  apply of_normDominance p q sourceStart sourceFinish targetStart targetFinish bound positive
  intro time inside
  let source := p.eval (Affine.line sourceStart (sourceFinish - sourceStart) time)
  let target := q.eval (Affine.line targetStart (targetFinish - targetStart) time)
  let distance := Gaussian.Norm.Basic.normSq (source - target)
  let norm := Gaussian.Norm.Basic.normSq source
  have errorPaid : 4 * distance ≤ bound :=
    (Fraction.Field.mul_comm _ _).trans_le
      ((Fraction.Order.Field.le_div_iff_pos (by decide : (0 : Fraction.Rational) < 4)).mp (error time inside))
  have identity : target = source - (source - target) := by ring1
  have referenceUpper : Gaussian.Norm.Basic.normSq target ≤ 2 * (norm + distance) :=
    (congrArg Gaussian.Norm.Basic.normSq identity).trans_le (Gaussian.Norm.Bounds.normSq_sub_le_two _ _)
  have raw : 4 * bound ≤ 2 * (norm - distance) + bound :=
    (reference time inside).trans (referenceUpper.trans
      ((show 2 * (norm + distance) = 2 * (norm - distance) + 4 * distance by ring1).trans_le
        (Order.Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl _) errorPaid)))
  have triple : 3 * bound ≤ 2 * (norm - distance) :=
    Order.Arithmetic.le_of_add_le_add_right_direct
      ((show 3 * bound + bound = 4 * bound by ring1).trans_le raw)
  have double : 2 * bound ≤ 3 * bound :=
    (show 2 * bound = 2 * bound + 0 by ring1).trans_le
      ((Order.Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl _) positive.le).trans_eq (by ring1))
  exact Order.Arithmetic.le_of_mul_le_mul_right_direct
    ((Fraction.Field.mul_comm bound 2).trans_le
      ((double.trans triple).trans_eq (Fraction.Field.mul_comm 2 (norm - distance)))) (by decide)

end Purelib.Polynomial.Winding.Polygon.Comparison.SegmentHomotopyFormula
