module

import Purelib.RationalFunctions.Ascending.Rational.Substitution
import Purelib.RationalFunctions.Ascending.Rational.Primitive.Product
import Purelib.Data.Rat.Fraction.Field

/-!
# Original supplied rational primitive regressions

The reciprocal candidate and its negative reciprocal-square integrand retain
distinct padded coefficient tables. Recognition computes the original quotient
rule and compares the exact original cross products. Its endpoint law keeps the
sign, while a wrong candidate retains a concrete coefficient mismatch.
-/

namespace TestPurelib.RationalFunctions.Primitives

open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.RationalFunctions.Ascending.Rational.Basic.RationalPolynomial
open Purelib.Polynomial.Ascending.Rational
open Purelib.Polynomial.Ascending.Rational.Basic (CoefficientPolynomial)
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)

/-- The supplied original reciprocal has a padded constant numerator and actual linear denominator. -/
private def candidate : RationalPolynomial := ⟨⟨[1, 0]⟩, ⟨[0, 1, 0]⟩⟩

/-- The original negative reciprocal square retains its distinct padded numerator and denominator tables. -/
private def integrand : RationalPolynomial := ⟨⟨[-1, 0, 0]⟩, ⟨[0, 0, 1, 0]⟩⟩

/-- Retain the actual candidate recognition computation once. -/
private def recognition := Primitive.prepare integrand candidate

/-- Exact original cross-product checking recognizes the supplied reciprocal primitive. -/
theorem original_recognition : recognition.Accepted := by decide

/-- Adopt the same retained original recognition certificate. -/
private def certified := recognition.certificate original_recognition

/-- The original candidate differential equals the actual integrand at every point of their common domain. -/
theorem original_differential (point : Canonical) (integrandDefined : integrand.Defined point)
    (candidateDefined : candidate.Defined point) : candidate.derivativeEval point = integrand.eval point :=
  certified.sound point integrandDefined candidateDefined

/-- The exact same original reciprocal endpoint increment from one to two is negative one half. -/
theorem original_endpoint_value : candidate.increment 1 2 = (⟨-1 / 2, 0⟩ : Canonical) := by
  apply Gaussian.Basic.ext <;> decide

/-- Reversing the same original endpoints retains the positive one-half increment. -/
theorem original_reversed_value : candidate.increment 2 1 = (⟨1 / 2, 0⟩ : Canonical) := by
  rewrite [increment_reverse, original_endpoint_value]
  apply Gaussian.Basic.ext <;> decide

/-- The original rational secant diagonal reads this same integrand on its actual denominator domain. -/
theorem original_diagonal (point : Canonical) (integrandDefined : integrand.Defined point)
    (candidateDefined : candidate.Defined point) : candidate.kernel point point = integrand.eval point :=
  certified.kernel_diagonal point integrandDefined candidateDefined

/-- The actual original reciprocal denominator excludes zero despite total field evaluation being available there. -/
theorem original_zero_excluded : ¬ candidate.Defined 0 := fun nonzero => nonzero (by decide)

/-- A supplied constant is the actual wrong candidate, with no assumed derivative relation. -/
private def wrong : RationalPolynomial := ⟨⟨[1]⟩, ⟨[1]⟩⟩

/-- Wrong-candidate recognition retains the actual first original cross-product coefficient mismatch. -/
theorem original_mismatch :
    match Primitive.prepare integrand wrong with
    | .recognized _ => False
    | .unresolved _ readings index _ => index.val = 0 ∧ readings.values index = (0, -1) := by
  change (0 : Nat) = 0 ∧ ((0, -1) : Rat.Fraction.Rational × Rat.Fraction.Rational) = (0, -1)
  decide

/-- A distinct original padded constant table. -/
private def padded : CoefficientPolynomial := ⟨[1, 0, 0]⟩

/-- The executable checker proves agreement of the same original zero-padded coefficient readings. -/
theorem original_padded_recognition : (Coefficientwise.prepare padded ⟨[1]⟩).Accepted := by decide

/-- Finite checking retains a concrete original nonzero coefficient at the actual differing bounded degree. -/
theorem original_coefficient_mismatch :
    match Coefficientwise.prepare (⟨[1, 0, 2]⟩ : CoefficientPolynomial) ⟨[1]⟩ with
    | .equal _ _ => False
    | .different readings index _ => index.val = 2 ∧ readings.values index = (2, 0) := by
  change (2 : Nat) = 2 ∧ ((2, 0) : Rat.Fraction.Rational × Rat.Fraction.Rational) = (2, 0)
  decide

/-- The original rational change-of-variables candidate has its actual unpadded reciprocal tables. -/
private def reciprocal : RationalPolynomial := ⟨⟨[1]⟩, ⟨[0, 1]⟩⟩

/-- The original change-of-variables integrand has its actual unpadded reciprocal-square tables. -/
private def forcing : RationalPolynomial := ⟨⟨[-1]⟩, ⟨[0, 0, 1]⟩⟩

/-- Retain the original reciprocal change of variables and its actual two transformed expression caches once. -/
private def transformed : Substitution.Preparation forcing reciprocal reciprocal :=
  Substitution.prepare forcing reciprocal reciprocal

/-- Exact checking recognizes the actual reciprocal substitution of the same original reciprocal primitive. -/
theorem original_substitution_recognition : transformed.2.Accepted := by decide +kernel

/-- Adopt the exact transformed primitive certificate checked against those same retained transformed expressions. -/
private def transformedCertificate : Primitive.Certificate transformed.1.pulled transformed.1.substituted := by
  with_reducible
    exact @Primitive.Preparation.certificate transformed.1.pulled transformed.1.substituted
      transformed.2 original_substitution_recognition

/-- The actual retained differential pullback is the same original reciprocal-map tangent times mapped integrand. -/
theorem original_rational_pullback (point : Canonical) (mapDefined : reciprocal.Defined point)
    (mappedDefined : forcing.Defined (reciprocal.eval point)) :
    transformed.1.pulled.eval point = reciprocal.derivativeEval point * forcing.eval (reciprocal.eval point) :=
  transformed.1.pullback_eval point mapDefined mappedDefined

/-- Checked substitution differentiates the retained transformed candidate along that same actual rational map. -/
theorem original_transformed_differential (point : Canonical) (mapDefined : reciprocal.Defined point)
    (forcingDefined : forcing.Defined (reciprocal.eval point))
    (reciprocalDefined : reciprocal.Defined (reciprocal.eval point)) :
    transformed.1.substituted.derivativeEval point =
      reciprocal.derivativeEval point * forcing.eval (reciprocal.eval point) :=
  transformed.1.sound transformedCertificate point mapDefined forcingDefined reciprocalDefined

/-- The original reciprocal has its actual real-axis value throughout the interval.

The lower endpoint bound excludes zero from its displayed linear denominator. -/
theorem original_reciprocal_interval_value (time : Rat.Fraction.Rational)
    (lower : 1 ≤ time) (_upper : time ≤ 2) :
    reciprocal.eval ⟨time, 0⟩ = (⟨1 / time, 0⟩ : Canonical) := by
  have timeNonzero : time ≠ 0 := by
    intro zero
    have impossible : (1 : Rat.Fraction.Rational) ≤ 0 := zero ▸ lower
    exact (by decide : ¬ (1 : Rat.Fraction.Rational) ≤ 0) impossible
  have denominator : Evaluation.scalarEval time reciprocal.denominator = time := by
    change 0 + time * (1 + time * 0) = time
    simp only [Rat.Fraction.Field.mul_zero_direct, add_zero,
      Rat.Fraction.Field.mul_one_direct, Rat.Fraction.Field.zero_add, -eq_self, -iff_self]
    rfl
  have numerator : Evaluation.scalarEval time reciprocal.numerator = 1 := by
    change 1 + time * 0 = 1
    simp only [Rat.Fraction.Field.mul_zero_direct, add_zero, -eq_self, -iff_self]
    rfl
  have denominatorNonzero : Evaluation.scalarEval time reciprocal.denominator ≠ 0 := by
    rewrite [denominator]
    exact timeNonzero
  rw [reciprocal.eval_scalar time denominatorNonzero, numerator, denominator]

/-- The actual substitution and both mapped expressions are defined across the interval.

The mapped denominators are evaluated at the original reciprocal's value, using its nonzero reciprocal coordinate. -/
theorem original_substitution_interval_domains (time : Rat.Fraction.Rational)
    (lower : 1 ≤ time) (upper : time ≤ 2) :
    reciprocal.Defined ⟨time, 0⟩ ∧ forcing.Defined (reciprocal.eval ⟨time, 0⟩) ∧
      reciprocal.Defined (reciprocal.eval ⟨time, 0⟩) := by
  have timeNonzero : time ≠ 0 := by
    intro zero
    have impossible : (1 : Rat.Fraction.Rational) ≤ 0 := zero ▸ lower
    exact (by decide : ¬ (1 : Rat.Fraction.Rational) ≤ 0) impossible
  have mappedNonzero : 1 / time ≠ 0 := by
    change (1 : Rat.Fraction.Rational) * time⁻¹ ≠ 0
    exact Rat.Fraction.Field.mul_ne_zero_direct (by decide) (Rat.Fraction.Field.inv_ne_zero_direct timeNonzero)
  have linearDomain (x : Rat.Fraction.Rational) (nonzero : x ≠ 0) : reciprocal.Defined ⟨x, 0⟩ := by
    apply reciprocal.defined_scalar
    change 0 + x * (1 + x * 0) ≠ 0
    simpa only [Rat.Fraction.Field.mul_zero_direct, add_zero,
      Rat.Fraction.Field.mul_one_direct, Rat.Fraction.Field.zero_add, -eq_self, -iff_self] using nonzero
  have squareDomain (x : Rat.Fraction.Rational) (nonzero : x ≠ 0) : forcing.Defined ⟨x, 0⟩ := by
    apply forcing.defined_scalar
    change 0 + x * (0 + x * (1 + x * 0)) ≠ 0
    simpa only [Rat.Fraction.Field.mul_zero_direct, add_zero,
      Rat.Fraction.Field.mul_one_direct, Rat.Fraction.Field.zero_add, -eq_self, -iff_self] using
      Rat.Fraction.Field.mul_ne_zero_direct nonzero nonzero
  refine ⟨linearDomain time timeNonzero, ?_, ?_⟩
  all_goals rw [original_reciprocal_interval_value time lower upper]
  · exact squareDomain (1 / time) mappedNonzero
  · exact linearDomain (1 / time) mappedNonzero

/-- The retained transformed certificate gives its differential on the entire original interval. -/
theorem original_transformed_interval_differential (time : Rat.Fraction.Rational)
    (lower : 1 ≤ time) (upper : time ≤ 2) :
    transformed.1.substituted.derivativeEval ⟨time, 0⟩ =
      reciprocal.derivativeEval ⟨time, 0⟩ * forcing.eval (reciprocal.eval ⟨time, 0⟩) := by
  obtain ⟨mapDefined, forcingDefined, reciprocalDefined⟩ :=
    original_substitution_interval_domains time lower upper
  exact transformed.1.sound transformedCertificate ⟨time, 0⟩ mapDefined forcingDefined reciprocalDefined

/-- The same retained substituted primitive keeps the original mapped endpoint order from one to one half. -/
theorem original_mapped_increment : transformed.1.substituted.increment 1 2 =
    reciprocal.increment (reciprocal.eval 1) (reciprocal.eval 2) :=
  transformed.1.increment_compose 1 2 (by decide) (by decide) (by decide) (by decide)

/-- The exact retained reciprocal substitution has positive unit endpoint increment. -/
theorem original_transformed_value : transformed.1.substituted.increment 1 2 = (1 : Canonical) := by
  rewrite [original_mapped_increment]
  apply Gaussian.Basic.ext <;> decide

/-- Reversing the actual retained substituted primitive endpoints negates the same exact increment. -/
theorem original_transformed_reverse : transformed.1.substituted.increment 2 1 = (-1 : Canonical) := by
  rewrite [increment_reverse, original_transformed_value]
  rfl

/-- The actual wrong transformed candidate remains an unresolved supplied-candidate attempt. -/
theorem original_unresolved_substitution : ¬ (Substitution.prepare forcing wrong reciprocal).Accepted := by
  decide +kernel

/-- The rejected substitution retains its original pullback and a concrete coefficient mismatch.

The mismatch is from the candidate differentiated after the same reciprocal
map, and excludes only that supplied candidate.
-/
theorem original_unresolved_substitution_witness :
    let result := Substitution.prepare forcing wrong reciprocal
    result.1.pulled = pullback forcing reciprocal ∧ result.1.substituted = compose wrong reciprocal ∧
      match result.2 with
      | .recognized _ => False
      | .unresolved computation readings index _ =>
          computation.differentiated = result.1.substituted.derivative ∧
            (readings.values index).1 ≠ (readings.values index).2 := by
  refine ⟨rfl, rfl, ?_⟩
  generalize outcome : (Substitution.prepare forcing wrong reciprocal).2 = result
  cases result with
  | recognized certificate =>
      apply original_unresolved_substitution
      change (Substitution.prepare forcing wrong reciprocal).2.Accepted
      rw [outcome]
      exact True.intro
  | unresolved computation readings index mismatch =>
      exact ⟨computation.differentiated_eq, mismatch⟩

/-- Retain the actual original polynomial-square factor with its original unit denominator. -/
private def square := RationalPolynomial.ofPolynomial (⟨[0, 0, 1]⟩ : CoefficientPolynomial)

/-- Compute that original polynomial factor's quotient-rule derivative once. -/
private def squareDifferentiated := square.derivative

/-- Adopt the exact same derivative cache into the original primitive certificate without recognition or
recomputation. -/
private def squareCertified := Primitive.Certificate.ofDerivative square squareDifferentiated rfl

/-- Compute and retain the actual original reciprocal-times-square product once. -/
private def product := RationalPolynomial.mul candidate square

/-- Retain that same original product's actual quotient-rule derivative once. -/
private def productDifferentiated := product.derivative

/-- Adopt the original product and derivative caches into the same existing primitive certificate constructor. -/
private def productCertified := Primitive.Certificate.ofDerivative product productDifferentiated rfl

/-- Actual-derivative admission reuses the original square derivative and the same product cross table on both sides. -/
theorem original_product_caches : squareCertified.computation.differentiated = squareDifferentiated ∧
    productCertified.computation.differentiated = productDifferentiated ∧
    productCertified.computation.left = productCertified.computation.right :=
  ⟨Primitive.Certificate.ofDerivative_differentiated square squareDifferentiated rfl,
    Primitive.Certificate.ofDerivative_differentiated product productDifferentiated rfl,
    Primitive.Certificate.ofDerivative_tables product productDifferentiated rfl⟩

/-- Checked reciprocal and polynomial primitives derive the actual original product differential on the full domain. -/
theorem original_partial_integration_differential (point : Canonical) (forcingDefined : integrand.Defined point)
    (candidateDefined : candidate.Defined point) (squareDerivativeDefined : squareDifferentiated.Defined point)
    (squareDefined : square.Defined point) :
    productCertified.computation.differentiated.eval point =
      integrand.eval point * square.eval point + candidate.eval point * squareDifferentiated.eval point :=
  certified.product_differentiated_eval squareCertified productCertified rfl point forcingDefined candidateDefined
    squareDerivativeDefined
    squareDefined

/-- The same checked original product integrand reads that differential formula on its retained original domain. -/
theorem original_partial_integration_integrand (point : Canonical) (forcingDefined : integrand.Defined point)
    (candidateDefined : candidate.Defined point) (squareDerivativeDefined : squareDifferentiated.Defined point)
    (squareDefined : square.Defined point) : productDifferentiated.eval point =
    integrand.eval point * square.eval point + candidate.eval point * squareDifferentiated.eval point := by
  have productDefined : product.Defined point := mul_defined candidate square point candidateDefined squareDefined
  exact certified.product_integrand_eval squareCertified productCertified rfl point
    (product.derivative_defined point productDefined) forcingDefined candidateDefined
    squareDerivativeDefined squareDefined

/-- The original product primitive retains its reciprocal factor's zero exclusion despite its coordinate-valued
quotient.
-/
theorem original_product_zero_excluded : ¬ product.Defined 0 :=
  fun nonzero => nonzero (by decide)

/-- The exact partial-integration endpoint term uses those same original reciprocal and square factors at one and
two. -/
theorem original_partial_integration_endpoints : product.increment 1 2 =
    candidate.eval 2 * square.eval 2 - candidate.eval 1 * square.eval 1 :=
  increment_mul candidate square 1 2 (by decide) (by decide) (by decide) (by decide)

/-- The same actual original product primitive has exact positive unit endpoint increment. -/
theorem original_partial_integration_value : product.increment 1 2 = 1 := by
  rewrite [original_partial_integration_endpoints]
  apply Gaussian.Basic.ext <;> decide

/-- Reversing the same original product endpoints gives the exact opposite partial-integration term. -/
theorem original_partial_integration_reverse : product.increment 2 1 = -1 := by
  rewrite [increment_reverse, original_partial_integration_value]
  rfl

end TestPurelib.RationalFunctions.Primitives
