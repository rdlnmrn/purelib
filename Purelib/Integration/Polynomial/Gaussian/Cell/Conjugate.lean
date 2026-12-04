module

public import Purelib.Integration.Polynomial.Gaussian.Cell.Bounds
import Purelib.Integration.Polynomial.Gaussian.Cell.Scale
import Purelib.Data.Gaussian.Constants
import Purelib.Integration.Polynomial.Gaussian.Cell.Primitive.Pullback
import Purelib.Polynomial.Ascending.Gaussian.Conjugate
import Purelib.Polynomial.Ascending.Gaussian.Dense.Evaluation
import Purelib.Polynomial.Ascending.Gaussian.Integral
import Purelib.Polynomial.Ascending.Gaussian.Evaluation
import Purelib.Tactic.Ring

/-!
# Conjugate projections of original cell integrals

Only proof-local polynomial tables are formed. The original cells retain
their displacement, polynomial, allowance and integral sample; finite
coefficient integration identifies the conjugated readings exactly.
-/

public section

namespace Purelib.Integration.Polynomial.Gaussian.Cell.Basic.CellModel

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Ascending.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Basic
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.Geometry.Rational (Box)

/-- A whole-cell comparison with the actual conjugate trace bounds the same two retained integral samples.

The source displacement is incorporated before conjugating its polynomial.
The proof-local exact unit cell reads the original source sample and its
conjugate, without constructing an integration program or observation.
-/
theorem integralSample_trace_normSq_le (source target : CellModel) (bound : Rational)
    (uniform : ∀ time : Rational, 0 ≤ time → time ≤ 1 → Norm.Basic.normSq
      (target.displacement * Evaluation.eval target.polynomial ⟨time, 0⟩ -
        (source.displacement * Evaluation.eval source.polynomial ⟨time, 0⟩ +
          Canonical.conj (source.displacement * Evaluation.eval source.polynomial ⟨time, 0⟩))) ≤ bound) :
    Norm.Basic.normSq (target.integralSample -
      (source.integralSample + Canonical.conj source.integralSample)) ≤ 2 * bound := by
  let displaced := Arithmetic.scale source.displacement source.polynomial
  let traced := CellModel.exact 0 1 (Arithmetic.add displaced (Conjugate.polynomial displaced))
  have displacement : traced.displacement = 1 := Gaussian.Basic.sub_zero 1
  have coefficient (time : Rational) :
      traced.displacement * Evaluation.eval traced.polynomial ⟨time, 0⟩ =
        source.displacement * Evaluation.eval source.polynomial ⟨time, 0⟩ +
          Canonical.conj (source.displacement * Evaluation.eval source.polynomial ⟨time, 0⟩) := by
    rewrite [displacement, Gaussian.Basic.one_mul]
    change Evaluation.eval (Arithmetic.add displaced (Conjugate.polynomial displaced)) ⟨time, 0⟩ = _
    rewrite [Evaluation.eval_add, Conjugate.eval]
    have parameter : Canonical.conj (⟨time, 0⟩ : Canonical) = ⟨time, 0⟩ := rfl
    rewrite [parameter, Evaluation.eval_scale]
    rfl
  have sample : traced.integralSample = source.integralSample + Canonical.conj source.integralSample := by
    dsimp only [CellModel.integralSample]
    rewrite [displacement, Gaussian.Basic.one_mul]
    change Integral.definiteIntegral (Arithmetic.add displaced (Conjugate.polynomial displaced)) 0 1 = _
    rewrite [Integral.definiteIntegral_add, Conjugate.integral]
    change Integral.definiteIntegral displaced 0 1 +
      Canonical.conj (Integral.definiteIntegral displaced 0 1) = _
    rewrite [Integral.definiteIntegral_scale]
    rfl
  have estimate := target.integralSample_signed_normSq_le traced 1 (by decide) bound (by
    intro time lower upper
    rewrite [Gaussian.Basic.one_mul, coefficient]
    exact uniform time lower upper)
  rewrite [Gaussian.Basic.one_mul, sample] at estimate
  exact estimate

/-- A genuine whole-cell imaginary projection bounds the same original source and target integral samples.

The original source is rotated only inside the finite polynomial proof.
Its actual displacement, table, observations and sample remain retained;
no integration program or output is constructed.
-/
theorem integralSample_imaginary_normSq_le (source target : CellModel) (bound : Rational)
    (uniform : ∀ time : Rational, 0 ≤ time → time ≤ 1 → Norm.Basic.normSq
      (target.displacement * Evaluation.eval target.polynomial ⟨time, 0⟩ -
        (⟨(source.displacement * Evaluation.eval source.polynomial ⟨time, 0⟩).im, 0⟩ : Canonical)) ≤ bound) :
    Norm.Basic.normSq (target.integralSample - (⟨source.integralSample.im, 0⟩ : Canonical)) ≤ 2 * bound := by
  let rotated := source.scale Constants.inverseTwoI
  have projection (value : Canonical) :
      Constants.inverseTwoI * value + Canonical.conj (Constants.inverseTwoI * value) =
        (⟨value.im, 0⟩ : Canonical) := by
    have identity : Constants.inverseTwoI * value + Canonical.conj (Constants.inverseTwoI * value) =
        Constants.inverseTwoI * (value - Canonical.conj value) := by
      apply Canonical.ext <;>
        simp only [Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Basic.add_re,
          Gaussian.Basic.add_im, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im, Canonical.conj] <;>
        dsimp only [Constants.inverseTwoI] <;> ring1
    exact identity.trans (Constants.inverseTwoI_conjugate_difference value)
  have coefficient (time : Rational) :
      rotated.displacement * Evaluation.eval rotated.polynomial ⟨time, 0⟩ =
        Constants.inverseTwoI * (source.displacement * Evaluation.eval source.polynomial ⟨time, 0⟩) := by
    change source.displacement * Evaluation.eval (Arithmetic.scale Constants.inverseTwoI source.polynomial)
      ⟨time, 0⟩ = _
    rewrite [Evaluation.eval_scale]
    ring1
  have estimate := rotated.integralSample_trace_normSq_le target bound (by
    intro time lower upper
    rewrite [coefficient, projection]
    exact uniform time lower upper)
  rewrite [scale_integralSample, projection] at estimate
  exact estimate

/-- The same supplied cell trace compares with a retained polynomial primitive along the actual coordinate.

Only the displaced coefficient table is conjugated inside this proof. The
source cell's integral sample remains the original value; genuine whole-cell
residual and coordinate C1 bounds pay both endpoint primitive readings.
-/
theorem integralSample_trace_pullback_le (source : CellModel)
    {coefficient : CanonicalCoefficients.CoefficientPolynomial}
    {box : Box}
    (primitive : DensePrimitive coefficient box)
    (coordinate tangent : Rational → Canonical)
    (inside : ∀ time, Primitive.unitInterval.Contains time → box.Contains (coordinate time))
    (displacementBound remainderBound bound : Rational) (remainderNonnegative : 0 ≤ remainderBound)
    (displacement : ∀ {x y}, Primitive.unitInterval.Contains x → Primitive.unitInterval.Contains y →
      Norm.Basic.normSq (coordinate x - coordinate y) ≤ displacementBound * (x - y) ^ 2)
    (remainder : ∀ {x y}, Primitive.unitInterval.Contains x → Primitive.unitInterval.Contains y →
      Norm.Basic.normSq (coordinate x - coordinate y - tangent y * (⟨x - y, 0⟩ : Canonical)) ≤
        remainderBound * (x - y) ^ 4)
    (uniform : ∀ time, Primitive.unitInterval.Contains time → Norm.Basic.normSq
      (coefficient.eval (coordinate time) * tangent time -
        (source.displacement * Evaluation.eval source.polynomial ⟨time, 0⟩ +
          Canonical.conj (source.displacement * Evaluation.eval source.polynomial ⟨time, 0⟩))) ≤ bound) :
    Norm.Basic.normSq (primitive.value.eval (coordinate 1) - primitive.value.eval (coordinate 0) -
      (source.integralSample + Canonical.conj source.integralSample)) ≤ 2 * bound := by
  let displaced := Arithmetic.scale source.displacement source.polynomial
  let traced := CellModel.exact 0 1 (Arithmetic.add displaced (Conjugate.polynomial displaced))
  have displacementReading : traced.displacement = 1 := Gaussian.Basic.sub_zero 1
  have coefficientReading (time : Rational) :
      traced.displacement * Evaluation.eval traced.polynomial ⟨time, 0⟩ =
        source.displacement * Evaluation.eval source.polynomial ⟨time, 0⟩ +
          Canonical.conj (source.displacement * Evaluation.eval source.polynomial ⟨time, 0⟩) := by
    rewrite [displacementReading, Gaussian.Basic.one_mul]
    change Evaluation.eval (Arithmetic.add displaced (Conjugate.polynomial displaced)) ⟨time, 0⟩ = _
    rewrite [Evaluation.eval_add, Conjugate.eval]
    have parameter : Canonical.conj (⟨time, 0⟩ : Canonical) = ⟨time, 0⟩ := rfl
    rewrite [parameter, Evaluation.eval_scale]
    rfl
  have sampleBound := source.integralSample_trace_normSq_le traced 0 (by
    intro time _ _
    rewrite [coefficientReading, Gaussian.Basic.sub_self, Norm.Basic.normSq_zero]
    exact Rat.Fraction.Order.Basic.le_refl 0)
  rewrite [Rat.Fraction.Field.mul_zero_direct] at sampleBound
  have sample := Gaussian.Basic.gaussian_eq_of_sub_eq_zero (Norm.Basic.normSq_eq_zero.mp
    (Rat.Fraction.Order.Basic.le_antisymm _ _ sampleBound (Norm.Basic.normSq_nonneg _)))
  have estimate := Primitive.pullback_integral_error_le traced primitive coordinate tangent inside
    displacementBound remainderBound bound remainderNonnegative displacement remainder (by
      intro time contained
      rewrite [Primitive.displacedPolynomial, Dense.Evaluation.toDense_eval, Evaluation.eval_scale,
        coefficientReading]
      exact uniform time contained)
  rewrite [sample] at estimate
  exact estimate

/-- The same source cell's imaginary sample compares with a retained primitive through its genuine coordinate.

The existing finite trace pullback is applied to a proof-local scalar
rotation. Exact coefficient and integral readbacks recover the original
source displacement, polynomial and sample; no program, observation or
replacement source cell is constructed at runtime.
-/
theorem integralSample_imaginary_pullback_le (source : CellModel)
    {coefficient : CanonicalCoefficients.CoefficientPolynomial}
    {box : Box}
    (primitive : DensePrimitive coefficient box)
    (coordinate tangent : Rational → Canonical)
    (inside : ∀ time, Primitive.unitInterval.Contains time → box.Contains (coordinate time))
    (displacementBound remainderBound bound : Rational) (remainderNonnegative : 0 ≤ remainderBound)
    (displacement : ∀ {x y}, Primitive.unitInterval.Contains x → Primitive.unitInterval.Contains y →
      Norm.Basic.normSq (coordinate x - coordinate y) ≤ displacementBound * (x - y) ^ 2)
    (remainder : ∀ {x y}, Primitive.unitInterval.Contains x → Primitive.unitInterval.Contains y →
      Norm.Basic.normSq (coordinate x - coordinate y - tangent y * (⟨x - y, 0⟩ : Canonical)) ≤
        remainderBound * (x - y) ^ 4)
    (uniform : ∀ time, Primitive.unitInterval.Contains time → Norm.Basic.normSq
      (coefficient.eval (coordinate time) * tangent time -
        (⟨(source.displacement * Evaluation.eval source.polynomial ⟨time, 0⟩).im, 0⟩ : Canonical)) ≤ bound) :
    Norm.Basic.normSq (primitive.value.eval (coordinate 1) - primitive.value.eval (coordinate 0) -
      (⟨source.integralSample.im, 0⟩ : Canonical)) ≤ 2 * bound := by
  let rotated := source.scale Constants.inverseTwoI
  have projection (value : Canonical) :
      Constants.inverseTwoI * value + Canonical.conj (Constants.inverseTwoI * value) =
        (⟨value.im, 0⟩ : Canonical) := by
    have identity : Constants.inverseTwoI * value + Canonical.conj (Constants.inverseTwoI * value) =
        Constants.inverseTwoI * (value - Canonical.conj value) := by
      apply Canonical.ext <;>
        simp only [Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Basic.add_re,
          Gaussian.Basic.add_im, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im, Canonical.conj] <;>
        dsimp only [Constants.inverseTwoI] <;> ring1
    exact identity.trans (Constants.inverseTwoI_conjugate_difference value)
  have coefficientReading (time : Rational) :
      rotated.displacement * Evaluation.eval rotated.polynomial ⟨time, 0⟩ =
        Constants.inverseTwoI * (source.displacement * Evaluation.eval source.polynomial ⟨time, 0⟩) := by
    change source.displacement * Evaluation.eval (Arithmetic.scale Constants.inverseTwoI source.polynomial)
      ⟨time, 0⟩ = _
    rewrite [Evaluation.eval_scale]
    ring1
  have estimate := rotated.integralSample_trace_pullback_le primitive coordinate tangent inside
    displacementBound remainderBound bound remainderNonnegative displacement remainder (by
      intro time contained
      rewrite [coefficientReading, projection]
      exact uniform time contained)
  rewrite [scale_integralSample, projection] at estimate
  exact estimate

end Purelib.Integration.Polynomial.Gaussian.Cell.Basic.CellModel
