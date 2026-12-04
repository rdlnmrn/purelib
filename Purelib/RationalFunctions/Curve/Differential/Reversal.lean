module

public import Purelib.RationalFunctions.Curve.Differential
import Purelib.RationalFunctions.Curve.Scale
import Purelib.Data.Gaussian.Cast
import Purelib.Tactic.Ring

/-! # First and second jets of original reversed rational curves -/

namespace Purelib.RationalFunctions.Curve.RationalCurve.Differential

open Purelib.Data.Gaussian
open Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Basic (DensePolynomial)

/-- The exact decreasing unit-clock map as a finite polynomial. -/
private def reflection : DensePolynomial Canonical := ⟨[-1, 1]⟩

/-- The displayed polynomial evaluates to the opposite unit clock. -/
private theorem reflection_eval (time : Rational) :
    reflection.eval (Cast.Path.ofCoordinate time) = Cast.Path.ofCoordinate (1 - time) := by
  change ((0 : Canonical) * ⟨time, 0⟩ + -1) * ⟨time, 0⟩ + 1 = ⟨1 - time, 0⟩
  apply Basic.ext <;> simp only [Basic.mul_re, Basic.mul_im, Basic.add_re, Basic.add_im, Basic.neg_re,
    Basic.neg_im, Basic.zero_re, Basic.zero_im, Basic.one_re, Basic.one_im] <;> ring1

/-- The displayed polynomial has true signed speed minus one. -/
private theorem reflection_speed (time : Rational) :
    (Gaussian.Derivative.derivative reflection).eval (Cast.Path.ofCoordinate time) = (⟨-1, 0⟩ : Canonical) := by
  have derivative : Gaussian.Derivative.derivative reflection = (⟨[-1]⟩ : DensePolynomial Canonical) := by
    decide +kernel
  rw [derivative]
  change (0 : Canonical) * ⟨time, 0⟩ + -1 = ⟨-1, 0⟩
  rw [Basic.zero_mul, Basic.zero_add]
  rfl

/-- Multiplication by the retained real slope minus one negates the original Gaussian coordinate. -/
private theorem mul_negUnit (value : Canonical) : value * (⟨-1, 0⟩ : Canonical) = -value := by
  apply Basic.ext <;> simp only [Basic.mul_re, Basic.mul_im, Basic.neg_re, Basic.neg_im] <;> ring1

/-- Left multiplication by the same real slope negates the original Gaussian coordinate. -/
private theorem negUnit_mul (value : Canonical) : (⟨-1, 0⟩ : Canonical) * value = -value := by
  rw [Basic.mul_comm, mul_negUnit]

/-- Two original rational curves on opposite unit clocks have opposite actual tangents.

The two denominator certificates and point agreement supply the finite
polynomial identity needed to differentiate their actual quotient forms.
-/
public theorem tangent_of_interval_reversal {source target : RationalCurve}
    (sourceDifferential : Differential source) (targetDifferential : Differential target)
    (samples : ∀ time : Rational, 0 ≤ time → time ≤ 1 →
      source.denominatorAt (1 - time) ≠ 0 ∧ target.denominatorAt time ≠ 0 ∧
        target.point time = source.point (1 - time))
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    targetDifferential.tangent time = -sourceDifferential.tangent (1 - time) :=
  (tangent_of_interval_reparameterization sourceDifferential targetDifferential reflection (fun value => 1 - value)
    0 1 (by decide +kernel) (fun value _ _ => reflection_eval value) samples time lower upper (-1)
    (reflection_speed time)).trans (mul_negUnit _)

/-- Two original rational curves on opposite unit clocks have the same actual acceleration.

The velocity curves first use the exact sign from the original reversed
positions. Differentiating those finite representations gives the second
sign change, using both supplied original acceleration caches.
-/
public theorem second_of_interval_reversal {source target : RationalCurve}
    (sourceDifferential : Differential source) (targetDifferential : Differential target)
    (sourceAcceleration : Differential sourceDifferential.tangentCurve)
    (targetAcceleration : Differential targetDifferential.tangentCurve)
    (samples : ∀ time : Rational, 0 ≤ time → time ≤ 1 →
      source.denominatorAt (1 - time) ≠ 0 ∧ target.denominatorAt time ≠ 0 ∧
        target.point time = source.point (1 - time))
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    targetAcceleration.tangent time = sourceAcceleration.tangent (1 - time) := by
  let sourceVelocity := sourceDifferential.tangentCurve
  let opposite := sourceVelocity.scale ⟨-1, 0⟩
  let oppositeDifferential := sourceAcceleration.scale (⟨-1, 0⟩ : Canonical) opposite rfl
  have velocity (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      opposite.denominatorAt (1 - time) ≠ 0 ∧ targetDifferential.tangentCurve.denominatorAt time ≠ 0 ∧
        targetDifferential.tangentCurve.point time = opposite.point (1 - time) := by
    have domains := samples time lower upper
    refine ⟨sourceVelocity.scale_defined _ _ (sourceDifferential.tangentCurve_defined _ domains.1),
      targetDifferential.tangentCurve_defined _ domains.2.1, ?_⟩
    rw [targetDifferential.tangentCurve_point, tangent_of_interval_reversal sourceDifferential targetDifferential
      samples time lower upper, RationalCurve.scale_point, negUnit_mul, sourceDifferential.tangentCurve_point]
  rw [tangent_of_interval_reversal oppositeDifferential targetAcceleration velocity time lower upper]
  have scaled := sourceAcceleration.tangent_scale (⟨-1, 0⟩ : Canonical) oppositeDifferential (1 - time)
  rw [negUnit_mul] at scaled
  rw [scaled]
  apply Basic.ext <;> simp only [Basic.neg_re, Basic.neg_im] <;> ring1

end Purelib.RationalFunctions.Curve.RationalCurve.Differential
