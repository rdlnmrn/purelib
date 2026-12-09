module

import Purelib.Data.Gaussian.Basic
public import Purelib.Geometry.Rational.Box.Bounds
public import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Geometry.Rational.Box.Segment
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Derivative
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Gaussian.Basic
public import Purelib.Polynomial.Dense.Gaussian.Bounds.Taylor
-- Reduce the original private coefficient-fold specification in the retained jet proofs.
import Purelib.Polynomial.Dense.Gaussian.Bounds.Taylor

public import Purelib.Polynomial.Dense.Gaussian.GCD
import Purelib.Tactic.Ring
import Mathlib.Algebra.Ring.Defs
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic

/-!
# Taylor bounds over rational boxes

The finite Horner jet uses the same retained box norm ceiling for value,
slope and quadratic remainder. Its computed remainder coefficient is raised to at least one.
-/

namespace Purelib.Polynomial.Dense.Gaussian.Bounds.Box.Taylor

open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction
open Purelib.Polynomial
open Purelib
open Purelib.Algebra.Polynomial.DensePolynomial
open Purelib.Geometry.Rational
open Purelib.Data.Gaussian.Cast.Path (ofCoordinate)

/-- Compute value, slope and quadratic-remainder bounds over a displayed rational box.

The coefficient fold starts from the zero jet and advances using the box
norm ceiling. Its three retained components bound value, slope and remainder. -/
@[expose] public def denseHornerTaylorNormBounds (p : Basic.CanonicalCoefficients.CoefficientPolynomial) (B :
  Geometry.Rational.Box) :
    Taylor.HornerTaylorNormBounds :=
  p.coeffs.foldl (Taylor.HornerTaylorNormBounds.step B.normSqBound) ⟨0, 0, 0⟩

/-- The squared Taylor-remainder coefficient returned by the box Horner fold.

The remainder projection belongs to the same coefficient-fold jet as its
value and slope bounds. It is the coefficient for squared displacement. -/
@[expose] public def denseEvalTaylorRemainderBound
    (p : Basic.CanonicalCoefficients.CoefficientPolynomial) (B : Geometry.Rational.Box) : Rational :=
  (denseHornerTaylorNormBounds p B).remainder

/-- All three box Horner bounds are nonnegative.

The zero initial jet and the nonnegative box norm ceiling give nonnegative
value, slope and remainder components throughout the coefficient fold. -/
public theorem denseHornerTaylorNormBounds_nonneg
    (p : Basic.CanonicalCoefficients.CoefficientPolynomial) (B : Geometry.Rational.Box) :
    0 ≤ (denseHornerTaylorNormBounds p B).value ∧
      0 ≤ (denseHornerTaylorNormBounds p B).slope ∧
      0 ≤ denseEvalTaylorRemainderBound p B := by
  have specification := Purelib.Polynomial.Dense.Gaussian.Bounds.Taylor.evalTaylorNormBoundsCoeffs_spec p.coeffs
    (radiusSq := B.normSqBound) (x := 0) (y := 0)
    B.normSqBound_nonneg
    (by rw [Gaussian.Norm.Basic.normSq_zero]; exact B.normSqBound_nonneg)
    (by rw [Gaussian.Norm.Basic.normSq_zero]; exact B.normSqBound_nonneg)
    0 0 0 ⟨0, 0, 0⟩ (by decide) (by decide) (by decide)
    (by rw [Gaussian.Norm.Basic.normSq_zero]) (by rw [Gaussian.Norm.Basic.normSq_zero])
    (by
      change (0 : Rational) ≤ 0 * Gaussian.Norm.Basic.normSq ((0 : Gaussian.Basic.Canonical) - 0)
      have product : (0 : Rational) * Gaussian.Norm.Basic.normSq ((0 : Gaussian.Basic.Canonical) - 0)
        = 0 := by
        ring1
      rw [product])
    (by
      change (0 : Rational) ≤ 0 * Gaussian.Norm.Basic.normSq ((0 : Gaussian.Basic.Canonical) - 0) ^ 2
      have product :
          (0 : Rational) * Gaussian.Norm.Basic.normSq ((0 : Gaussian.Basic.Canonical) - 0) ^ 2 = 0 :=
            by
        ring1
      rw [product])
  exact ⟨specification.1, specification.2.1, specification.2.2.1⟩

/-- Raise the computed squared Taylor-remainder coefficient to at least one.

The maximum retains the computed remainder coefficient and the positive
initial floor one, with the original executable rational comparison. -/
@[expose] public def denseTaylorRemainderBound
    (p : Basic.CanonicalCoefficients.CoefficientPolynomial) (B : Geometry.Rational.Box) : Rational :=
  max 1 (denseEvalTaylorRemainderBound p B)

/-- The enlarged box Taylor-remainder coefficient is positive.

The retained maximum bounds the positive floor one. Thus positivity does
not require the polynomial to have a nonzero remainder coefficient. -/
public theorem denseTaylorRemainderBound_pos
    (p : Basic.CanonicalCoefficients.CoefficientPolynomial) (B : Geometry.Rational.Box) :
    0 < denseTaylorRemainderBound p B :=
  (by decide : (0 : Rational) < 1).trans_le (Order.Basic.le_max_left _ _)

/-- Bound the squared first-order Taylor error between two points in the same box.

The coefficient-computed bound multiplies the square of the displacement quadrance. -/
public theorem normSq_dense_taylor_remainder_le
    (p : Basic.CanonicalCoefficients.CoefficientPolynomial) {B : Geometry.Rational.Box} {z w :
      Gaussian.Basic.Canonical}
    (zInside : B.Contains z) (wInside : B.Contains w) :
    Gaussian.Norm.Basic.normSq (p.eval z - p.eval w -
        (GCD.derivative p).eval w * (z - w)) ≤
      denseEvalTaylorRemainderBound p B * Gaussian.Norm.Basic.normSq (z - w) ^ 2 := by
  have specification := Purelib.Polynomial.Dense.Gaussian.Bounds.Taylor.evalTaylorNormBoundsCoeffs_spec p.coeffs
    (radiusSq := B.normSqBound) (x := z) (y := w)
    B.normSqBound_nonneg (B.normSq_le_normSqBound zInside)
    (B.normSq_le_normSqBound wInside)
    0 0 0 ⟨0, 0, 0⟩ (by decide) (by decide) (by decide)
    (by rw [Gaussian.Norm.Basic.normSq_zero]) (by rw [Gaussian.Norm.Basic.normSq_zero])
    (by
      change (0 : Rational) ≤ 0 * Gaussian.Norm.Basic.normSq (z - w)
      have product : (0 : Rational) * Gaussian.Norm.Basic.normSq (z - w) = 0 := by ring1
      rw [product])
    (by
      have zeroError :
          (0 : Gaussian.Basic.Canonical) - 0 - 0 * (z - w) = 0 := by
        apply Gaussian.Basic.ext <;>
          simp only [Gaussian.Basic.sub_re, Gaussian.Basic.sub_im, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im,
            Gaussian.Basic.zero_re, Gaussian.Basic.zero_im] <;>
          ring1
      rw [zeroError, Gaussian.Norm.Basic.normSq_zero]
      change (0 : Rational) ≤ 0 * Gaussian.Norm.Basic.normSq (z - w) ^ 2
      have product : (0 : Rational) * Gaussian.Norm.Basic.normSq (z - w) ^ 2 = 0 := by ring1
      rw [product])
  have derivativeEvaluation :
      (p.coeffs.foldl (Derivative.evalDerivativeStep w)
        (0, 0)).2 = (GCD.derivative p).eval w := by
    exact (Derivative.eval_derivative p w).symm
  rw [derivativeEvaluation] at specification
  simpa only [Basic.DensePolynomial.eval, Basic.DensePolynomial.evalCoeffs, denseEvalTaylorRemainderBound,
    denseHornerTaylorNormBounds] using specification.2.2.2.2.2.2

/-- The positive enlarged Taylor coefficient bounds the squared first-order error throughout the box.

Both displayed points are contained in the same box. The enlarged coefficient
bounds the computed coefficient, and the displacement fourth power is nonnegative. -/
public theorem normSq_dense_taylor_remainder_le_denseTaylorRemainderBound
    (p : Basic.CanonicalCoefficients.CoefficientPolynomial) {B : Geometry.Rational.Box} {z w :
      Gaussian.Basic.Canonical}
    (zInside : B.Contains z) (wInside : B.Contains w) :
    Gaussian.Norm.Basic.normSq (p.eval z - p.eval w -
        (GCD.derivative p).eval w * (z - w)) ≤
      denseTaylorRemainderBound p B * Gaussian.Norm.Basic.normSq (z - w) ^ 2 := by
  exact (normSq_dense_taylor_remainder_le p zInside wInside).trans
    (Order.Arithmetic.mul_le_mul_of_nonneg_right_direct
      (Order.Basic.le_max_right _ _)
      (Order.Arithmetic.pow_nonneg_direct
        (Gaussian.Norm.Basic.normSq_nonneg (z - w)) 2))

/-- The same finite Taylor coefficient bounds derivative variation throughout the original box.

Adding the two directed first-order remainders gives the derivative
difference times the original displacement. Squared-norm addition and
positive scalar cancellation give the bound, including equal input points.
-/
public theorem normSq_derivative_sub_le_four_mul_taylor
    (p : Basic.CanonicalCoefficients.CoefficientPolynomial) {B : Geometry.Rational.Box}
    {first second : Gaussian.Basic.Canonical} (firstInside : B.Contains first) (secondInside : B.Contains second) :
    Gaussian.Norm.Basic.normSq ((GCD.derivative p).eval first - (GCD.derivative p).eval second) ≤
      4 * denseTaylorRemainderBound p B * Gaussian.Norm.Basic.normSq (first - second) := by
  by_cases same : first = second
  · rewrite [same, Gaussian.Basic.sub_self, Gaussian.Basic.sub_self, Gaussian.Norm.Basic.normSq_zero,
      Fraction.Field.mul_zero_direct]
    exact Order.Basic.le_refl 0
  · have distancePositive : 0 < Gaussian.Norm.Basic.normSq (first - second) :=
      Gaussian.Norm.Basic.normSq_pos (fun zero => same (Gaussian.Basic.gaussian_eq_of_sub_eq_zero zero))
    let distance := Gaussian.Norm.Basic.normSq (first - second)
    let coefficient := denseTaylorRemainderBound p B
    let forward := p.eval first - p.eval second - (GCD.derivative p).eval second * (first - second)
    let backward := p.eval second - p.eval first - (GCD.derivative p).eval first * (second - first)
    have forwardBound : Gaussian.Norm.Basic.normSq forward ≤ coefficient * distance ^ 2 :=
      normSq_dense_taylor_remainder_le_denseTaylorRemainderBound p firstInside secondInside
    have backwardBound : Gaussian.Norm.Basic.normSq backward ≤ coefficient * distance ^ 2 := by
      have bound := normSq_dense_taylor_remainder_le_denseTaylorRemainderBound p secondInside firstInside
      rewrite [Gaussian.Norm.Bounds.normSq_sub_symm second first] at bound
      exact bound
    have identity : ((GCD.derivative p).eval first - (GCD.derivative p).eval second) * (first - second) =
        forward + backward := by
      unfold forward backward
      ring1
    apply Order.Arithmetic.le_of_mul_le_mul_right_direct (c := distance) _ distancePositive
    calc
      Gaussian.Norm.Basic.normSq ((GCD.derivative p).eval first - (GCD.derivative p).eval second) * distance =
          Gaussian.Norm.Basic.normSq
            (((GCD.derivative p).eval first - (GCD.derivative p).eval second) * (first - second)) :=
        (Gaussian.Norm.Basic.normSq_mul _ _).symm
      _ = Gaussian.Norm.Basic.normSq (forward + backward) := congrArg Gaussian.Norm.Basic.normSq identity
      _ ≤ 2 * (Gaussian.Norm.Basic.normSq forward + Gaussian.Norm.Basic.normSq backward) :=
        Gaussian.Norm.Bounds.normSq_add_le_two _ _
      _ ≤ 2 * (coefficient * distance ^ 2 + coefficient * distance ^ 2) :=
        Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
          (Order.Arithmetic.add_le_add_direct forwardBound backwardBound) (by decide)
      _ = (4 * coefficient * distance) * distance := by ring1

/-- The finite Taylor coefficient controls polynomial deviation from interpolation of the endpoint values.

Both endpoints lie in the same rational box and the parameter lies in
the unit interval. Subtracting the scaled endpoint remainder from the
intermediate remainder cancels the common derivative term exactly.
-/
public theorem normSq_segment_interpolation_error_le
    (p : Basic.CanonicalCoefficients.CoefficientPolynomial) {B : Geometry.Rational.Box}
    {first second : Gaussian.Basic.Canonical} (firstInside : B.Contains first) (secondInside : B.Contains second)
    {time : Rational} (timeInside : 0 ≤ time ∧ time ≤ 1) :
    Gaussian.Norm.Basic.normSq
      (p.eval (Affine.line first (second - first) time) -
        Affine.line (p.eval first) (p.eval second - p.eval first) time) ≤
      4 * denseTaylorRemainderBound p B * Gaussian.Norm.Basic.normSq (second - first) ^ 2 := by
  let point := Affine.line first (second - first) time
  let coefficient := denseTaylorRemainderBound p B
  let distance := Gaussian.Norm.Basic.normSq (second - first)
  let current := p.eval point - p.eval first - (GCD.derivative p).eval first * (point - first)
  let endpoint := p.eval second - p.eval first - (GCD.derivative p).eval first * (second - first)
  have pointInside : B.Contains point := Box.contains_line firstInside secondInside timeInside
  have distanceBound : Gaussian.Norm.Basic.normSq (point - first) ≤ distance :=
    (Gaussian.Norm.Bounds.normSq_sub_symm point first).trans_le
      ((Affine.Segment.normSq_source_sub_line_le first second timeInside).trans_eq
        (Gaussian.Norm.Bounds.normSq_sub_symm first second))
  have currentBound : Gaussian.Norm.Basic.normSq current ≤ coefficient * distance ^ 2 :=
    (normSq_dense_taylor_remainder_le_denseTaylorRemainderBound p pointInside firstInside).trans
      (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Order.Arithmetic.pow_le_pow_direct (Gaussian.Norm.Basic.normSq_nonneg _) distanceBound 2)
        (denseTaylorRemainderBound_pos p B).le)
  have endpointBound : Gaussian.Norm.Basic.normSq endpoint ≤ coefficient * distance ^ 2 :=
    normSq_dense_taylor_remainder_le_denseTaylorRemainderBound p secondInside firstInside
  have scalarBound : Gaussian.Norm.Basic.normSq (ofCoordinate time) ≤ 1 := by
    have norm : Gaussian.Norm.Basic.normSq (ofCoordinate time) = time ^ 2 := by
      simp only [Gaussian.Norm.Basic.normSq, Gaussian.Cast.ofCoordinate_re, Gaussian.Cast.ofCoordinate_im]
      ring1
    exact norm.trans_le ((Order.Arithmetic.pow_le_pow_direct timeInside.1 timeInside.2 2).trans_eq (by decide))
  have scaledBound : Gaussian.Norm.Basic.normSq
      (ofCoordinate time * endpoint) ≤ coefficient * distance ^ 2 := by
    rewrite [Gaussian.Norm.Basic.normSq_mul]
    exact ((Order.Arithmetic.mul_le_mul_of_nonneg_right_direct scalarBound
      (Gaussian.Norm.Basic.normSq_nonneg endpoint)).trans_eq (Fraction.Field.one_mul _)).trans endpointBound
  have identity : p.eval point - Affine.line (p.eval first) (p.eval second - p.eval first) time =
      current - ofCoordinate time * endpoint := by
    unfold current endpoint point Affine.line
    ring1
  exact (congrArg Gaussian.Norm.Basic.normSq identity).trans_le
    ((Gaussian.Norm.Bounds.normSq_sub_le_two _ _).trans
      ((Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Order.Arithmetic.add_le_add_direct currentBound scaledBound) (by decide)).trans_eq
          (show 2 * (coefficient * distance ^ 2 + coefficient * distance ^ 2) =
            4 * coefficient * distance ^ 2 by ring1)))

/-- Two polynomial graphs have a fourth-order segment residual bound from their endpoint residuals.

Each polynomial uses its own retained box and Taylor coefficient. The two
polynomial interpolation defects and the affine endpoint residual cancel
the common linear terms, leaving only squared displacement quadrances and
the supplied common endpoint residual bound.
-/
public theorem normSq_graph_segment_residual_le
    (source target : Basic.CanonicalCoefficients.CoefficientPolynomial)
    {sourceBox targetBox : Geometry.Rational.Box}
    {firstSource lastSource firstTarget lastTarget : Gaussian.Basic.Canonical}
    (firstSourceInside : sourceBox.Contains firstSource) (lastSourceInside : sourceBox.Contains lastSource)
    (firstTargetInside : targetBox.Contains firstTarget) (lastTargetInside : targetBox.Contains lastTarget)
    {residual time : Rational}
    (firstResidual : Gaussian.Norm.Basic.normSq (source.eval firstSource - target.eval firstTarget) ≤ residual)
    (lastResidual : Gaussian.Norm.Basic.normSq (source.eval lastSource - target.eval lastTarget) ≤ residual)
    (inside : 0 ≤ time ∧ time ≤ 1) :
    Gaussian.Norm.Basic.normSq
      (source.eval (Affine.line firstSource (lastSource - firstSource) time) -
        target.eval (Affine.line firstTarget (lastTarget - firstTarget) time)) ≤
      16 * (denseTaylorRemainderBound source sourceBox *
          Gaussian.Norm.Basic.normSq (lastSource - firstSource) ^ 2 +
        denseTaylorRemainderBound target targetBox *
          Gaussian.Norm.Basic.normSq (lastTarget - firstTarget) ^ 2 + residual) := by
  let sourceValue := source.eval (Affine.line firstSource (lastSource - firstSource) time)
  let targetValue := target.eval (Affine.line firstTarget (lastTarget - firstTarget) time)
  let sourceLine := Affine.line (source.eval firstSource) (source.eval lastSource - source.eval firstSource) time
  let targetLine := Affine.line (target.eval firstTarget) (target.eval lastTarget - target.eval firstTarget) time
  have sourceError := normSq_segment_interpolation_error_le source firstSourceInside lastSourceInside inside
  have targetError := normSq_segment_interpolation_error_le target firstTargetInside lastTargetInside inside
  have lineDifference (first last otherFirst otherLast : Gaussian.Basic.Canonical) :
      Affine.line first (last - first) time - Affine.line otherFirst (otherLast - otherFirst) time =
        Affine.line (first - otherFirst) ((last - otherLast) - (first - otherFirst)) time := by
    apply Gaussian.Basic.ext <;>
      simp only [-eq_self, -iff_self, Affine.line, Gaussian.Basic.add_re, Gaussian.Basic.add_im,
        Gaussian.Basic.sub_re, Gaussian.Basic.sub_im, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im,
        Gaussian.Cast.ofCoordinate_re, Gaussian.Cast.ofCoordinate_im] <;> ring1
  have residualError : Gaussian.Norm.Basic.normSq (sourceLine - targetLine) ≤ 4 * residual :=
    (congrArg Gaussian.Norm.Basic.normSq (lineDifference _ _ _ _)).trans_le
      ((Affine.Segment.normSq_line_le_of_endpoint_bounds _ _ firstResidual lastResidual inside).trans
        ((Fraction.Field.one_mul _).symm.trans_le
          (Order.Arithmetic.mul_le_mul_of_nonneg_right_direct (show (1 : Rational) ≤ 4 by decide)
            ((Gaussian.Norm.Basic.normSq_nonneg _).trans firstResidual))))
  have backward := (Gaussian.Norm.Bounds.normSq_sub_symm targetLine targetValue).trans_le targetError
  have inner := (Gaussian.Norm.Bounds.normSq_sub_le_via sourceLine targetLine targetValue).trans
    (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Order.Arithmetic.add_le_add_direct residualError backward) (show (0 : Rational) ≤ 2 by decide))
  have estimate := (Gaussian.Norm.Bounds.normSq_sub_le_via sourceValue sourceLine targetValue).trans
    (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Order.Arithmetic.add_le_add_direct sourceError inner) (show (0 : Rational) ≤ 2 by decide))
  let sourceTerm := denseTaylorRemainderBound source sourceBox *
    Gaussian.Norm.Basic.normSq (lastSource - firstSource) ^ 2
  let targetTerm := denseTaylorRemainderBound target targetBox *
    Gaussian.Norm.Basic.normSq (lastTarget - firstTarget) ^ 2
  have sourceBudget : 8 * sourceTerm ≤ 16 * sourceTerm :=
    Order.Arithmetic.mul_le_mul_of_nonneg_right_direct
      (Fraction.Cast.Order.natCast_le_direct (m := 8) (n := 16) (by decide))
      (Order.Arithmetic.mul_nonneg_direct (denseTaylorRemainderBound_pos source sourceBox).le
        (Order.Arithmetic.sq_nonneg_direct _))
  exact estimate.trans ((show _ = 8 * sourceTerm + (16 * targetTerm + 16 * residual) by ring1).trans_le
    ((Order.Arithmetic.add_le_add_direct sourceBudget
      (Order.Basic.le_refl (16 * targetTerm + 16 * residual))).trans_eq (by ring1)))

end Purelib.Polynomial.Dense.Gaussian.Bounds.Box.Taylor
