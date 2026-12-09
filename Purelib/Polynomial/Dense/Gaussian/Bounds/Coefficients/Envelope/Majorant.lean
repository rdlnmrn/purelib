module

public import Purelib.Polynomial.Dense.Gaussian.Bounds.Coefficients.Envelope
public import Purelib.Polynomial.Dense.Gaussian.Bounds.Box.Taylor.Uniform
public import Purelib.Polynomial.Dense.Gaussian.Bounds.Taylor.Uniform
public import Purelib.Polynomial.Dense.Gaussian.GCD
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.List.Append
import Purelib.Data.List.Fold
import Purelib.Data.List.Membership
import Purelib.Data.List.Replicate
import Purelib.Data.Nat.Subtraction
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Derivative
import Purelib.Tactic.Ring

/-! # Uniform value majorants and derivative envelopes for dense polynomials -/

namespace Purelib.Polynomial.Dense.Gaussian.Bounds.Coefficients.Envelope

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.List.NormBounds (CoefficientsNormLe)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_zero)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Taylor (HornerTaylorNormBounds)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Taylor.Uniform
  (uniformTaylorBounds denseHornerNormTaylor_fields)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box (denseEvalNormMajorant)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box.Taylor (denseHornerTaylorNormBounds)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box.Taylor.Uniform (denseHornerTaylor_le_uniform)
open Purelib.Polynomial.Dense.Gaussian.GCD (derivative)

/-- Leading zero entries leave the original all-zero Taylor jet unchanged. -/
private theorem fold_zero_prefix (radius : Rational) (length : Nat) :
    (List.replicate length (0 : Canonical)).foldl (HornerTaylorNormBounds.step radius) ⟨0, 0, 0⟩ =
      ⟨0, 0, 0⟩ := by
  induction length with
  | zero => rfl
  | succ length prior =>
      have empty : HornerTaylorNormBounds.step radius ⟨0, 0, 0⟩ 0 = ⟨0, 0, 0⟩ := by
        unfold HornerTaylorNormBounds.step
        congr 1 <;> (try rw [normSq_zero]) <;> ring1
      rw [List.replicate_succ, List.foldl_cons, empty]
      exact prior

/-- The exact Horner value scan is bounded at the envelope's fixed slot count. -/
private theorem Fits.value_le {envelope : Envelope} {polynomial : CoefficientPolynomial}
    (paid : envelope.Fits polynomial) (box : Box) :
    (denseHornerTaylorNormBounds polynomial box).value ≤
      (uniformTaylorBounds envelope.count envelope.quadrance box.normSqBound).value := by
  let padding := envelope.count - polynomial.coeffs.length
  let padded := List.replicate padding (0 : Canonical) ++ polynomial.coeffs
  have length : padded.length = envelope.count := by
    change (List.replicate padding (0 : Canonical) ++ polynomial.coeffs).length = _
    rw [Purelib.Data.List.Append.length_append, Purelib.Data.List.Replicate.length_replicate, Nat.add_comm]
    exact Nat.Subtraction.add_sub_of_le paid.1
  let paddedPolynomial : CoefficientPolynomial := ⟨padded⟩
  have scan := (denseHornerTaylor_le_uniform paddedPolynomial box
    (padLeft_le padding paid.2.1 paid.2.2) paid.2.1).1
  have original :
      padded.foldl (HornerTaylorNormBounds.step box.normSqBound) ⟨0, 0, 0⟩ =
        denseHornerTaylorNormBounds polynomial box := by
    change (List.replicate padding (0 : Canonical) ++ polynomial.coeffs).foldl
      (HornerTaylorNormBounds.step box.normSqBound) ⟨0, 0, 0⟩ = _
    rw [Purelib.Data.List.Fold.foldl_append, fold_zero_prefix]
    rfl
  change (padded.foldl (HornerTaylorNormBounds.step box.normSqBound) ⟨0, 0, 0⟩).value ≤
    (uniformTaylorBounds padded.length envelope.quadrance box.normSqBound).value at scan
  rw [original, length] at scan
  exact scan

/-- The positive uniform value majorant from the fixed coefficient count and quadrance. -/
@[expose] public def valueMajorant (envelope : Envelope) (box : Box) : Rational :=
  max 1 (uniformTaylorBounds envelope.count envelope.quadrance box.normSqBound).value

/-- The uniform value majorant includes the positive floor one. -/
public theorem valueMajorant_positive (envelope : Envelope) (box : Box) :
    0 < envelope.valueMajorant box :=
  (by decide : (0 : Rational) < 1).trans_le (Basic.le_max_left _ _)

/-- The literal polynomial's box value majorant is paid by its envelope. -/
public theorem Fits.valueMajorant_le {envelope : Envelope} {polynomial : CoefficientPolynomial}
    (paid : envelope.Fits polynomial) (box : Box) :
    denseEvalNormMajorant polynomial box ≤ envelope.valueMajorant box := by
  have sameValue :
      (Dense.Gaussian.Bounds.Box.denseHornerNormBounds polynomial box).value =
        (denseHornerTaylorNormBounds polynomial box).value :=
    (denseHornerNormTaylor_fields polynomial.coeffs box.normSqBound ⟨0, 0⟩ ⟨0, 0, 0⟩ rfl rfl).1
  unfold denseEvalNormMajorant Dense.Gaussian.Bounds.Box.denseEvalNormBound valueMajorant
  rw [sameValue]
  exact Basic.max_le (Basic.le_max_left _ _) ((paid.value_le box).trans (Basic.le_max_right _ _))

/-- Shifting a dense polynomial by one degree increments its count ceiling and preserves its quadrance ceiling. -/
private def shiftOne (envelope : Envelope) : Envelope :=
  ⟨envelope.count + 1, envelope.quadrance⟩

/-- Dropping leading elements preserves any coefficient quadrance ceiling. -/
private theorem dropWhile_norm_le {pred : Canonical → Bool} {quadrance : Rational} :
    ∀ {coefficients : List Canonical},
      CoefficientsNormLe coefficients quadrance →
      CoefficientsNormLe (coefficients.dropWhile pred) quadrance
  | [], _ => True.intro
  | head :: tail, paid => by
      simp only [List.dropWhile]
      cases pred head with
      | true => exact dropWhile_norm_le paid.2
      | false => exact paid

/-- Dropping leading elements does not increase list length. -/
private theorem dropWhile_length_le {pred : Canonical → Bool} :
    ∀ (coefficients : List Canonical), (coefficients.dropWhile pred).length ≤ coefficients.length
  | [] => Nat.le_refl 0
  | head :: tail => by
      simp only [List.dropWhile]
      cases pred head with
      | true => exact (dropWhile_length_le tail).trans (Nat.le_succ _)
      | false => exact Nat.le_refl _

/-- Shifting a dense polynomial by one degree obeys its incremented count ceiling. -/
private theorem Fits.shiftOne {envelope : Envelope} {polynomial : CoefficientPolynomial}
    (paid : envelope.Fits polynomial) :
    envelope.shiftOne.Fits (DensePolynomial.shift 1 polynomial) := by
  unfold DensePolynomial.shift
  by_cases zero : polynomial.isZero = true
  · rw [ite_eq_left zero]
    exact ⟨Nat.zero_le _, paid.2.1, True.intro⟩
  · rw [ite_eq_right zero]
    have normalNorm : CoefficientsNormLe polynomial.normalize.coeffs envelope.quadrance :=
      dropWhile_norm_le paid.2.2
    have normalLen : polynomial.normalize.coeffs.length ≤ envelope.count :=
      (dropWhile_length_le polynomial.coeffs).trans paid.1
    have appendedLen :
        (polynomial.normalize.coeffs ++ List.replicate 1 (0 : Canonical)).length ≤ envelope.count + 1 := by
      rw [Purelib.Data.List.Append.length_append, Purelib.Data.List.Replicate.length_replicate]
      exact Nat.add_le_add_right normalLen 1
    have appendedNorm :
        CoefficientsNormLe (polynomial.normalize.coeffs ++ List.replicate 1 (0 : Canonical)) envelope.quadrance := by
      apply Coefficients.of_members
      intro entry member
      cases Purelib.Data.List.Membership.mem_append.mp member with
      | inl inNorm => exact Coefficients.norm_le_of_mem normalNorm inNorm
      | inr inZero =>
          cases inZero with
          | head =>
              rw [normSq_zero]
              exact paid.2.1
          | tail _ impossible => nomatch impossible
    exact ⟨appendedLen, paid.2.1, appendedNorm⟩

/-- A constant polynomial fits the single-coefficient envelope of its quadrance bound. -/
private theorem fits_constant (value : Canonical) {quadrance : Rational}
    (nonnegative : 0 ≤ quadrance) (bounded : normSq value ≤ quadrance) :
    (⟨1, quadrance⟩ : Envelope).Fits (DensePolynomial.constant value) :=
  ⟨Nat.le_refl 1, nonnegative, ⟨bounded, True.intro⟩⟩

/-- Advance the value and derivative envelope pair by one descending coefficient. -/
private def derivativeStep (quadrance : Rational) (state : Envelope × Envelope) : Envelope × Envelope :=
  (state.1.shiftOne.add ⟨1, quadrance⟩, state.2.shiftOne.add state.1)

/-- Iterate the value and derivative envelope update for a fixed step count. -/
private def derivativeState (quadrance : Rational) : Nat → Envelope × Envelope → Envelope × Envelope
  | 0, state => state
  | steps + 1, state => derivativeState quadrance steps (derivativeStep quadrance state)

/-- The envelope fold bounds both components of the finite automatic differentiation fold. -/
private theorem fits_derivativeFold (quadrance : Rational) (nonnegative : 0 ≤ quadrance) :
    ∀ (coefficients : List Canonical) (state : CoefficientPolynomial × CoefficientPolynomial)
      (bounds : Envelope × Envelope),
      CoefficientsNormLe coefficients quadrance →
      bounds.1.Fits state.1 → bounds.2.Fits state.2 →
      let final := coefficients.foldl Dense.Derivative.derivativeStep state
      let finalBounds := derivativeState quadrance coefficients.length bounds
      finalBounds.1.Fits final.1 ∧ finalBounds.2.Fits final.2
  | [], _, _, _, first, second => ⟨first, second⟩
  | head :: tail, state, bounds, bounded, first, second => by
      have stepFirst : (derivativeStep quadrance bounds).1.Fits
          (Dense.Derivative.derivativeStep state head).1 :=
        first.shiftOne.add (fits_constant head nonnegative bounded.1)
      have stepSecond : (derivativeStep quadrance bounds).2.Fits
          (Dense.Derivative.derivativeStep state head).2 :=
        second.shiftOne.add first
      exact fits_derivativeFold quadrance nonnegative tail
        (Dense.Derivative.derivativeStep state head) (derivativeStep quadrance bounds)
        bounded.2 stepFirst stepSecond

/-- Enlarging the step count by leading zeros preserves the derivative envelope pair. -/
private theorem derivative_fold_zero_prefix (length : Nat) :
    (List.replicate length (0 : Canonical)).foldl Dense.Derivative.derivativeStep
      ((0 : CoefficientPolynomial), (0 : CoefficientPolynomial)) = (0, 0) := by
  induction length with
  | zero => rfl
  | succ length prior =>
      have zeroStep : Dense.Derivative.derivativeStep
          ((0 : CoefficientPolynomial), (0 : CoefficientPolynomial)) (0 : Canonical) = (0, 0) := by
        decide
      rw [List.replicate_succ, List.foldl_cons, zeroStep]
      exact prior

/-- A finite envelope for the exact dense derivative of any polynomial fitting the input envelope. -/
public def derivativeEnvelope (envelope : Envelope) : Envelope :=
  (derivativeState envelope.quadrance envelope.count (⟨0, 0⟩, ⟨0, 0⟩)).2

/-- The exact dense derivative satisfies its computed finite coefficient envelope. -/
public theorem Fits.derivative {envelope : Envelope} {polynomial : CoefficientPolynomial}
    (paid : envelope.Fits polynomial) : envelope.derivativeEnvelope.Fits (derivative polynomial) := by
  let padding := envelope.count - polynomial.coeffs.length
  let padded := List.replicate padding (0 : Canonical) ++ polynomial.coeffs
  have length : padded.length = envelope.count := by
    change (List.replicate padding (0 : Canonical) ++ polynomial.coeffs).length = _
    rw [Purelib.Data.List.Append.length_append, Purelib.Data.List.Replicate.length_replicate, Nat.add_comm]
    exact Nat.Subtraction.add_sub_of_le paid.1
  have zeroFits : (⟨0, 0⟩ : Envelope).Fits (0 : CoefficientPolynomial) :=
    ⟨Nat.le_refl 0, (by decide : (0 : Rational) ≤ 0), True.intro⟩
  have folded := (fits_derivativeFold envelope.quadrance paid.2.1 padded (0, 0) (⟨0, 0⟩, ⟨0, 0⟩)
    (padLeft_le padding paid.2.1 paid.2.2) zeroFits zeroFits).2
  have sameFold :
      padded.foldl Dense.Derivative.derivativeStep ((0 : CoefficientPolynomial), (0 : CoefficientPolynomial)) =
        polynomial.coeffs.foldl Dense.Derivative.derivativeStep (0, 0) := by
    change (List.replicate padding (0 : Canonical) ++ polynomial.coeffs).foldl
      Dense.Derivative.derivativeStep (0, 0) = _
    rw [Purelib.Data.List.Fold.foldl_append, derivative_fold_zero_prefix]
  change (derivativeState envelope.quadrance padded.length (⟨0, 0⟩, ⟨0, 0⟩)).2.Fits
    (padded.foldl Dense.Derivative.derivativeStep (0, 0)).2 at folded
  rw [length, sameFold] at folded
  exact folded

end Purelib.Polynomial.Dense.Gaussian.Bounds.Coefficients.Envelope
