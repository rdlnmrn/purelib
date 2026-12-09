module

public import Purelib.Polynomial.Dense.Gaussian.Antiderivative
public import Purelib.Algebra.FiniteSum.Fin
import Purelib.Polynomial.Dense.Gaussian.Primitive.Segment.Comparison
import Purelib.Polynomial.Ascending.Gaussian.Arithmetic
import Purelib.Polynomial.Ascending.Gaussian.Evaluation
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Box.Segment
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.Ring

/-! # Evaluation linearity of finite dense Gaussian antiderivatives -/

namespace Purelib.Polynomial.Dense.Gaussian.Antiderivative

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_succ)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_zero normSq_eq_zero normSq_one)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational
open Purelib.Polynomial.Ascending.Gaussian.Arithmetic (add scale)
open Purelib.Polynomial.Ascending.Gaussian.Evaluation
  (eval eval_at_zero eval_add eval_scale eval_eq_of_coefficientwise)
open Purelib.Polynomial.Ascending.Gaussian.Antiderivative
  (antiderivative antiderivative_add antiderivative_scale coefficient_antiderivative_zero)
open Purelib.Polynomial.Ascending.Gaussian.Dense.Evaluation (toDense fromDense toDense_eval fromDense_eval)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Segment.Comparison.DensePrimitive (difference_increment_le)

/-- The finite dense antiderivative evaluates to zero at the origin. -/
public theorem denseAntiderivative_eval_zero (polynomial : CoefficientPolynomial) :
    (denseAntiderivative polynomial).eval 0 = 0 := by
  unfold denseAntiderivative
  rw [toDense_eval, eval_at_zero, coefficient_antiderivative_zero]

/-- Two dense polynomials with identical evaluations on Gaussian rationals have identical dense antiderivatives. -/
public theorem denseAntiderivative_eval_eq_of_eval_eq {left right : CoefficientPolynomial}
    (same : ∀ point : Canonical, left.eval point = right.eval point) (point : Canonical) :
    (denseAntiderivative left).eval point = (denseAntiderivative right).eval point := by
  let xMin := min 0 point.re
  let xMax := max 0 point.re
  let yMin := min 0 point.im
  let yMax := max 0 point.im
  have hx : xMin ≤ xMax := (Basic.min_le_left 0 point.re).trans (Basic.le_max_left 0 point.re)
  have hy : yMin ≤ yMax := (Basic.min_le_left 0 point.im).trans (Basic.le_max_left 0 point.im)
  let box : Box := ⟨xMin, xMax, yMin, yMax, hx, hy⟩
  have zeroIn : box.Contains 0 :=
    ⟨Basic.min_le_left 0 point.re, Basic.le_max_left 0 point.re,
      Basic.min_le_left 0 point.im, Basic.le_max_left 0 point.im⟩
  have pointIn : box.Contains point :=
    ⟨Basic.min_le_right 0 point.re, Basic.le_max_right 0 point.re,
      Basic.min_le_right 0 point.im, Basic.le_max_right 0 point.im⟩
  let interval : Purelib.Data.Rat.Interval.Bounds := ⟨0, 1, by decide⟩
  have lineIn (t : Rational) (ht : interval.Contains t) : box.Contains (Affine.line 0 (point - 0) t) :=
    Box.contains_line zeroIn pointIn ht
  let lp := DensePrimitive.ofPolynomial left box
  let rp := DensePrimitive.ofPolynomial right box
  have cmp := difference_increment_le lp rp 1 0 (point - 0) normSq_one interval lineIn lineIn 0
    (fun t _ => by
      rw [same (Affine.line 0 (point - 0) t), Purelib.Data.Gaussian.Basic.one_mul,
        Purelib.Data.Gaussian.Basic.sub_self, normSq_zero])
    (first := 1) (last := 0) (by decide) (by decide)
  rw [Affine.line_one, Affine.line_zero, Purelib.Data.Gaussian.Basic.one_mul] at cmp
  have lhsZero : normSq ((lp.value.eval point - lp.value.eval 0) - (rp.value.eval point - rp.value.eval 0)) = 0 := by
    have nonneg := Purelib.Data.Gaussian.Norm.Basic.normSq_nonneg
      ((lp.value.eval point - lp.value.eval 0) - (rp.value.eval point - rp.value.eval 0))
    have rhsZero : 2 * (0 : Rational) * normSq (point - 0) * (1 - 0) ^ 2 = 0 := by ring1
    exact Basic.le_antisymm _ _ (cmp.trans_eq rhsZero) nonneg
  have diffZero := normSq_eq_zero.mp lhsZero
  have lz : lp.value.eval 0 = 0 := denseAntiderivative_eval_zero left
  have rz : rp.value.eval 0 = 0 := denseAntiderivative_eval_zero right
  rw [lz, rz] at diffZero
  change lp.value.eval point = rp.value.eval point
  calc
    lp.value.eval point = ((lp.value.eval point - 0) - (rp.value.eval point - 0)) + rp.value.eval point := by ring1
    _ = 0 + rp.value.eval point := congrArg (· + rp.value.eval point) diffZero
    _ = rp.value.eval point := by ring1

/-- Ascending linear combination of a finite family of dense polynomials. -/
private def linearCombinationAscending :
    {count : Nat} → (Fin count → Canonical) → (Fin count → CoefficientPolynomial) →
      Purelib.Polynomial.Ascending.Gaussian.CoefficientPolynomial
  | 0, _, _ => Purelib.Polynomial.Ascending.Gaussian.Basic.zero
  | _ + 1, coeffs, polys =>
      add (scale (coeffs 0) (fromDense (polys 0)))
        (linearCombinationAscending (fun i => coeffs i.succ) (fun i => polys i.succ))

/-- Evaluating the ascending linear combination gives the finite linear sum of evaluations. -/
private theorem eval_linearCombinationAscending {count : Nat} (coeffs : Fin count → Canonical)
    (polys : Fin count → CoefficientPolynomial) (point : Canonical) :
    eval (linearCombinationAscending coeffs polys) point =
      sumFin (fun i => coeffs i * (polys i).eval point) := by
  induction count with
  | zero => rfl
  | succ count ih =>
    change eval (add (scale (coeffs 0) (fromDense (polys 0)))
      (linearCombinationAscending (fun i => coeffs i.succ) (fun i => polys i.succ))) point = _
    rw [eval_add, eval_scale, fromDense_eval, ih, sumFin_succ]

/-- The antiderivative of an ascending linear combination evaluates as the linear combination of antiderivatives. -/
private theorem eval_antiderivative_linearCombinationAscending {count : Nat} (coeffs : Fin count → Canonical)
    (polys : Fin count → CoefficientPolynomial) (point : Canonical) :
    eval (antiderivative (linearCombinationAscending coeffs polys)) point =
      sumFin (fun i => coeffs i * (denseAntiderivative (polys i)).eval point) := by
  induction count with
  | zero =>
    change eval (antiderivative ⟨[]⟩) point = 0
    change 0 + point * 0 = 0
    ring1
  | succ count ih =>
    change eval (antiderivative (add (scale (coeffs 0) (fromDense (polys 0)))
      (linearCombinationAscending (fun i => coeffs i.succ) (fun i => polys i.succ)))) point = _
    rw [eval_eq_of_coefficientwise (antiderivative_add _ _),
      eval_add, eval_eq_of_coefficientwise (antiderivative_scale _ _),
      eval_scale, ih, sumFin_succ]
    have headEq : eval (antiderivative (fromDense (polys 0))) point =
        (denseAntiderivative (polys 0)).eval point := by
      unfold denseAntiderivative fromDense
      exact (toDense_eval _ point).symm
    rw [headEq]

/-- Dense antiderivative evaluation is linear over any finite Gaussian linear combination of densities. -/
public theorem denseAntiderivative_eval_linear {count : Nat} (coeffs : Fin count → Canonical)
    (total : CoefficientPolynomial) (basis : Fin count → CoefficientPolynomial)
    (linear : ∀ point : Canonical, total.eval point = sumFin (fun i => coeffs i * (basis i).eval point))
    (point : Canonical) :
    (denseAntiderivative total).eval point =
      sumFin (fun i => coeffs i * (denseAntiderivative (basis i)).eval point) := by
  let combined := toDense (linearCombinationAscending coeffs basis)
  have sameEval (z : Canonical) : total.eval z = combined.eval z :=
    (linear z).trans ((eval_linearCombinationAscending coeffs basis z).symm.trans (toDense_eval _ z).symm)
  have eqAnti := denseAntiderivative_eval_eq_of_eval_eq sameEval point
  have combinedAnti : (denseAntiderivative combined).eval point =
      eval (antiderivative (linearCombinationAscending coeffs basis)) point := by
    unfold denseAntiderivative combined
    rw [toDense_eval]
    exact congrArg (fun p => eval (antiderivative p) point)
      (Purelib.Polynomial.Ascending.Gaussian.Dense.Evaluation.fromDense_toDense _)
  exact eqAnti.trans (combinedAnti.trans (eval_antiderivative_linearCombinationAscending coeffs basis point))

end Purelib.Polynomial.Dense.Gaussian.Antiderivative
