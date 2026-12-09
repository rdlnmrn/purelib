module

public import Purelib.Polynomial.Dense.Gaussian.Conjugation
public import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Polynomial.Dense.Rational.Map.Gaussian
import Purelib.Polynomial.Dense.Gaussian.Extensionality
import Purelib.Polynomial.Dense.Multiplication.Basic
import Purelib.Polynomial.Dense.Map.Ring
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# Rational coefficients from a conjugate product

The product of a finite Gaussian polynomial with its coefficientwise
conjugate is fixed by conjugation. Reading the real coordinate of each
original coefficient produces a rational table whose exact Gaussian embedding
is the original product, without choosing roots or completed values.
-/

public section

namespace Purelib.Polynomial.Dense.Gaussian.Conjugation

open Purelib.Data
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)

/-- Conjugating every entry twice returns the same finite ordered coefficient list. -/
private theorem conjugate_list_twice : ∀ values : List Canonical,
    (values.map Basic.conj).map Basic.conj = values
  | [] => rfl
  | head :: tail => by
      change Basic.conj (Basic.conj head) :: (tail.map Basic.conj).map Basic.conj = head :: tail
      rewrite [Basic.conj_conj, conjugate_list_twice tail]
      rfl

/-- Conjugating the original ordered Gaussian coefficient table twice returns it exactly. -/
theorem conjugate_twice (polynomial : CoefficientPolynomial) :
    conjugate (conjugate polynomial) = polynomial := by
  apply DensePolynomial.ext
  change (polynomial.coeffs.map Basic.conj).map Basic.conj = polynomial.coeffs
  exact conjugate_list_twice polynomial.coeffs

/-- The original Gaussian polynomial multiplied by its coefficientwise conjugate. -/
@[expose] def normPolynomial (polynomial : CoefficientPolynomial) : CoefficientPolynomial :=
  polynomial * conjugate polynomial

/-- The conjugate product's complete normalized coefficient table is fixed by conjugation. -/
theorem normPolynomial_conjugate (polynomial : CoefficientPolynomial) :
    conjugate (normPolynomial polynomial) = normPolynomial polynomial := by
  have mapped : conjugate (polynomial * conjugate polynomial) =
      conjugate polynomial * conjugate (conjugate polynomial) :=
    Dense.Map.map_mul embedding.toFun embedding.map_zero embedding.injective embedding.map_add embedding.map_mul
      polynomial (conjugate polynomial)
  have commuted : conjugate polynomial * polynomial = polynomial * conjugate polynomial := by
    apply Dense.Gaussian.Extensionality.gaussian_normalized_eq_of_eval_eq
      (DensePolynomial.normalize_mul _ _) (DensePolynomial.normalize_mul _ _)
    intro point
    rewrite [DensePolynomial.eval_mul, DensePolynomial.eval_mul]
    exact Basic.mul_comm _ _
  change conjugate (polynomial * conjugate polynomial) = polynomial * conjugate polynomial
  rewrite [mapped, conjugate_twice]
  exact commuted

/-- A conjugation-fixed Gaussian coefficient is exactly the embedding of its real coordinate. -/
private theorem real_of_fixed (coefficient : Canonical) (fixed : Basic.conj coefficient = coefficient) :
    Cast.CoordinateTaylor.ofCoordinate coefficient.re = coefficient := by
  have imaginary := congrArg Canonical.im fixed
  change -coefficient.im = coefficient.im at imaginary
  have zero : coefficient.im = 0 := by
    apply Data.Rat.Fraction.Field.mul_right_cancel_of_ne (by decide : (2 : Rational) ≠ 0)
    calc
      coefficient.im * 2 = coefficient.im - -coefficient.im := by ring1
      _ = coefficient.im - coefficient.im := by rewrite [imaginary]; rfl
      _ = 0 * 2 := by ring1
  apply Basic.ext
  · rfl
  · change 0 = coefficient.im
    exact zero.symm

/-- Re-embedding the real readings of a conjugation-fixed coefficient list returns that list. -/
private theorem fixed_list_real : ∀ values : List Canonical, values.map Basic.conj = values →
    (values.map Canonical.re).map Cast.CoordinateTaylor.ofCoordinate = values
  | [], _ => rfl
  | head :: tail, fixed => by
      change Basic.conj head :: tail.map Basic.conj = head :: tail at fixed
      have headFixed : Basic.conj head = head := (List.cons.inj fixed).1
      have tailFixed : tail.map Basic.conj = tail := (List.cons.inj fixed).2
      change Cast.CoordinateTaylor.ofCoordinate head.re ::
        (tail.map Canonical.re).map Cast.CoordinateTaylor.ofCoordinate = head :: tail
      rewrite [real_of_fixed head headFixed, fixed_list_real tail tailFixed]
      rfl

/-- Read the real coordinate of each original Gaussian coefficient, preserving its ordered table. -/
@[expose] def rationalPart (polynomial : CoefficientPolynomial) : Dense.Rational.Basic.CoordinatePolynomial :=
  ⟨polynomial.coeffs.map Canonical.re⟩

/-- A conjugation-fixed table is exactly the Gaussian embedding of its rational coefficient readings. -/
theorem gaussianPolynomial_rationalPart (polynomial : CoefficientPolynomial)
    (fixed : conjugate polynomial = polynomial) :
    Dense.Rational.Map.Gaussian.gaussianPolynomial (rationalPart polynomial) = polynomial := by
  have fixedList := congrArg (fun actual : CoefficientPolynomial => actual.coeffs) fixed
  change polynomial.coeffs.map Basic.conj = polynomial.coeffs at fixedList
  apply DensePolynomial.ext
  change (polynomial.coeffs.map Canonical.re).map Cast.CoordinateTaylor.ofCoordinate = polynomial.coeffs
  exact fixed_list_real polynomial.coeffs fixedList

/-- The exact rational coefficient table of the original Gaussian conjugate product. -/
@[expose] def rationalNormPolynomial (polynomial : CoefficientPolynomial) :
    Dense.Rational.Basic.CoordinatePolynomial := rationalPart (normPolynomial polynomial)

/-- The rational table embeds back to the complete original Gaussian conjugate product. -/
theorem gaussianPolynomial_rationalNormPolynomial (polynomial : CoefficientPolynomial) :
    Dense.Rational.Map.Gaussian.gaussianPolynomial (rationalNormPolynomial polynomial) =
      normPolynomial polynomial :=
  gaussianPolynomial_rationalPart (normPolynomial polynomial) (normPolynomial_conjugate polynomial)

/-- On the rational real axis the norm polynomial evaluates to the original Gaussian squared norm. -/
theorem eval_rationalNormPolynomial (p : CoefficientPolynomial) (t : Rational) :
    (rationalNormPolynomial p).eval t = Norm.Basic.normSq (p.eval ⟨t, 0⟩) := by
  have evaluated := Dense.Rational.Map.Gaussian.eval_gaussianPolynomial (rationalNormPolynomial p) t
  rw [gaussianPolynomial_rationalNormPolynomial, normPolynomial, DensePolynomial.eval_mul] at evaluated
  have fixed : Basic.conj (⟨t, 0⟩ : Canonical) = ⟨t, 0⟩ := Canonical.ext rfl neg_zero
  have mapped := eval p (⟨t, 0⟩ : Canonical)
  rw [fixed] at mapped
  change p.eval ⟨t, 0⟩ * (conjugate p).eval ⟨t, 0⟩ = (⟨(rationalNormPolynomial p).eval t, 0⟩ : Canonical)
    at evaluated
  rw [mapped] at evaluated
  change p.eval ⟨t, 0⟩ * (p.eval ⟨t, 0⟩).conj = _ at evaluated
  rw [Canonical.mul_conj] at evaluated
  exact (congrArg Canonical.re evaluated).symm.trans (Norm.Basic.normSq_eq_canonical _).symm

/-- Return the exact rational table directly when conjugation-fixed, or its conjugate product otherwise. -/
@[expose] def realOrNormPolynomial (polynomial : CoefficientPolynomial) :
    Dense.Rational.Basic.CoordinatePolynomial :=
  if conjugate polynomial = polynomial then rationalPart polynomial else rationalNormPolynomial polynomial

/-- A conjugation-fixed table re-embeds verbatim through `realOrNormPolynomial`. -/
theorem gaussianPolynomial_realOrNormPolynomial_of_fixed (polynomial : CoefficientPolynomial)
    (fixed : conjugate polynomial = polynomial) :
    Dense.Rational.Map.Gaussian.gaussianPolynomial (realOrNormPolynomial polynomial) = polynomial := by
  unfold realOrNormPolynomial
  rw [ite_eq_left fixed]
  exact gaussianPolynomial_rationalPart polynomial fixed

/-- A nonreal table re-embeds to its conjugate product through `realOrNormPolynomial`. -/
theorem gaussianPolynomial_realOrNormPolynomial_of_not_fixed (polynomial : CoefficientPolynomial)
    (notFixed : conjugate polynomial ≠ polynomial) :
    Dense.Rational.Map.Gaussian.gaussianPolynomial (realOrNormPolynomial polynomial) =
      normPolynomial polynomial := by
  unfold realOrNormPolynomial
  rw [ite_eq_right notFixed]
  exact gaussianPolynomial_rationalNormPolynomial polynomial

end Purelib.Polynomial.Dense.Gaussian.Conjugation

end
