module

public import Purelib.Polynomial.Dense.Gaussian.Bounds.Coefficients.Envelope
public import Purelib.Polynomial.Dense.Gaussian.Bounds.Box.Taylor.Uniform
public import Purelib.Polynomial.Dense.Gaussian.Bounds.Taylor.Uniform
public import Purelib.Polynomial.Dense.Gaussian.Antiderivative
import Purelib.Data.Gaussian.Cast
import Purelib.Data.Gaussian.Field
import Purelib.Data.List.Append
import Purelib.Data.List.Fold
import Purelib.Data.List.Replicate
import Purelib.Data.List.Reverse
import Purelib.Data.Nat.Subtraction
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # The exact dense antiderivative under a coefficient ceiling -/

namespace Purelib.Polynomial.Dense.Gaussian.Bounds.Coefficients.Envelope

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.List.NormBounds (CoefficientsNormLe)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_zero normSq_nonneg)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Antiderivative (denseAntiderivative)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Taylor (HornerTaylorNormBounds)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Taylor.Uniform (uniformTaylorBounds)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box.Taylor
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box (denseLipschitzBound)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box.Taylor.Uniform
  (denseHornerTaylor_le_uniform denseHornerNormTaylor_slope)
open Purelib.Polynomial.Ascending.Gaussian.Antiderivative (antiderivativeCoefficients)

/-- Dividing a Gaussian coefficient by its original positive degree does not increase quadrance. -/
private theorem divideByDegree_le (coefficient : Canonical) (degree : Nat) :
    normSq (coefficient / ((degree + 1 : Nat) : Canonical)) ≤ normSq coefficient := by
  let divisor := ((degree + 1 : Nat) : Canonical)
  have realLower : (1 : Rational) ≤ ((degree + 1 : Nat) : Rational) :=
    Rat.Fraction.Cast.Order.natCast_le_direct (Nat.succ_le_succ (Nat.zero_le _))
  have lower : 1 ≤ normSq divisor := by
    rw [show normSq divisor = ((degree + 1 : Nat) : Rational) ^ 2 from Gaussian.Cast.natCast_normSq _]
    exact (show (1 : Rational) = 1 ^ 2 by decide).trans_le
      (Arithmetic.pow_le_pow_direct (by decide) realLower 2)
  have nonzero : divisor ≠ 0 := by
    intro zero
    have impossible := lower.trans_eq ((congrArg normSq zero).trans normSq_zero)
    exact (by decide : ¬ (1 : Rational) ≤ 0) impossible
  have quotient : normSq (coefficient / divisor) = normSq coefficient / normSq divisor := by
    simpa only [Gaussian.Norm.Basic.normSq_eq_canonical, Rat.Fraction.Field.div_eq_mul_inv_direct] using
      Gaussian.Field.normSq_div coefficient divisor nonzero
  exact quotient.trans_le ((Field.div_le_div_of_nonneg_left_direct (normSq_nonneg coefficient)
    (by decide : (0 : Rational) < 1) lower).trans_eq (by
      exact (Rat.Fraction.Field.mul_one_direct _).symm.trans
        (Rat.Fraction.Field.div_mul_cancel_of_ne _ _ (by decide))))

/-- The exact successive degree divisions preserve length and the common coefficient ceiling. -/
private theorem divided_le (bound : Rational) :
    ∀ (degree : Nat) (coefficients : List Canonical),
      CoefficientsNormLe coefficients bound →
      CoefficientsNormLe (antiderivativeCoefficients degree coefficients) bound ∧
      (antiderivativeCoefficients degree coefficients).length = coefficients.length
  | _, [], _ => ⟨True.intro, rfl⟩
  | degree, coefficient :: remaining, paid =>
      let tail := divided_le bound (degree + 1) remaining paid.2
      ⟨⟨(divideByDegree_le coefficient degree).trans paid.1, tail.1⟩, congrArg Nat.succ tail.2⟩

/-- Reversing the coefficient list preserves its coefficient ceiling. -/
private theorem reverse_le {coefficients : List Canonical} {quadrance : Rational}
    (paid : CoefficientsNormLe coefficients quadrance) : CoefficientsNormLe coefficients.reverse quadrance :=
  of_members fun _ member => norm_le_of_mem paid ((Purelib.Data.List.Reverse.mem_reverse _).mp member)

/-- Integrating the original coefficient list adds one entry and preserves its common coefficient quadrance ceiling. -/
@[expose] public def antiderivative (envelope : Envelope) : Envelope :=
  ⟨envelope.count + 1, envelope.quadrance⟩

/-- The original zero-constant dense antiderivative satisfies its numerical envelope. -/
public theorem Fits.antiderivative {envelope : Envelope} {polynomial : CoefficientPolynomial}
    (paid : envelope.Fits polynomial) : envelope.antiderivative.Fits (denseAntiderivative polynomial) := by
  let input := polynomial.coeffs.reverse
  let result := divided_le envelope.quadrance 0 input (reverse_le paid.2.2)
  have integrated : CoefficientsNormLe (0 :: antiderivativeCoefficients 0 input) envelope.quadrance :=
    ⟨normSq_zero.trans_le paid.2.1, result.1⟩
  refine ⟨?_, paid.2.1, reverse_le integrated⟩
  change (List.reverse (0 :: antiderivativeCoefficients 0 input)).length ≤ envelope.count + 1
  rw [Purelib.Data.List.Reverse.length_reverse, List.length_cons, result.2]
  have length : input.length = polynomial.coeffs.length := Purelib.Data.List.Reverse.length_reverse _
  rw [length]
  exact Nat.succ_le_succ paid.1

/-- The positive uniform Taylor ceiling using the fixed coefficient count and coefficient quadrance. -/
@[expose] public def remainderBound (envelope : Envelope) (box : Box) : Rational :=
  max 1 (uniformTaylorBounds envelope.count envelope.quadrance box.normSqBound).remainder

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

/-- The exact scans are bounded at the envelope's fixed slot count.

Leading zeros fill the original coefficient scan without changing its
zero initial value, slope or remainder.
-/
private theorem Fits.taylorBounds_le {envelope : Envelope} {polynomial : CoefficientPolynomial}
    (paid : envelope.Fits polynomial) (box : Box) :
    let actual := denseHornerTaylorNormBounds polynomial box
    let uniform := uniformTaylorBounds envelope.count envelope.quadrance box.normSqBound
    actual.value ≤ uniform.value ∧ actual.slope ≤ uniform.slope ∧ actual.remainder ≤ uniform.remainder := by
  dsimp only
  let padding := envelope.count - polynomial.coeffs.length
  let padded := List.replicate padding (0 : Canonical) ++ polynomial.coeffs
  have length : padded.length = envelope.count := by
    change (List.replicate padding (0 : Canonical) ++ polynomial.coeffs).length = _
    rw [Purelib.Data.List.Append.length_append, Purelib.Data.List.Replicate.length_replicate, Nat.add_comm]
    exact Nat.Subtraction.add_sub_of_le paid.1
  let paddedPolynomial : CoefficientPolynomial := ⟨padded⟩
  have scan := denseHornerTaylor_le_uniform paddedPolynomial box
    (padLeft_le padding paid.2.1 paid.2.2) paid.2.1
  have original :
      padded.foldl (HornerTaylorNormBounds.step box.normSqBound) ⟨0, 0, 0⟩ =
        denseHornerTaylorNormBounds polynomial box := by
    change (List.replicate padding (0 : Canonical) ++ polynomial.coeffs).foldl
      (HornerTaylorNormBounds.step box.normSqBound) ⟨0, 0, 0⟩ = _
    rw [Purelib.Data.List.Fold.foldl_append, fold_zero_prefix]
    rfl
  change
    (padded.foldl (HornerTaylorNormBounds.step box.normSqBound) ⟨0, 0, 0⟩).value ≤
        (uniformTaylorBounds padded.length envelope.quadrance box.normSqBound).value ∧
      (padded.foldl (HornerTaylorNormBounds.step box.normSqBound) ⟨0, 0, 0⟩).slope ≤
        (uniformTaylorBounds padded.length envelope.quadrance box.normSqBound).slope ∧
      (padded.foldl (HornerTaylorNormBounds.step box.normSqBound) ⟨0, 0, 0⟩).remainder ≤
        (uniformTaylorBounds padded.length envelope.quadrance box.normSqBound).remainder at scan
  rw [original, length] at scan
  exact scan

/-- The exact Horner remainder is bounded by the envelope at any fixed box. -/
public theorem Fits.remainderBound_le {envelope : Envelope} {polynomial : CoefficientPolynomial}
    (paid : envelope.Fits polynomial) (box : Box) :
    denseTaylorRemainderBound polynomial box ≤ envelope.remainderBound box :=
  Basic.max_le (Basic.le_max_left _ _)
    ((paid.taylorBounds_le box).2.2.trans (Basic.le_max_right _ _))

/-- The positive uniform Lipschitz multiplier from the fixed coefficient count and quadrance. -/
@[expose] public def lipschitzBound (envelope : Envelope) (box : Box) : Rational :=
  max 1 (uniformTaylorBounds envelope.count envelope.quadrance box.normSqBound).slope

/-- The literal polynomial's original Horner Lipschitz multiplier is paid by its envelope. -/
public theorem Fits.lipschitzBound_le {envelope : Envelope} {polynomial : CoefficientPolynomial}
    (paid : envelope.Fits polynomial) (box : Box) :
    denseLipschitzBound polynomial box ≤ envelope.lipschitzBound box := by
  unfold denseLipschitzBound Polynomial.Dense.Gaussian.Bounds.Box.denseEvalNormLipschitzBound
  rw [denseHornerNormTaylor_slope]
  exact Basic.max_le (Basic.le_max_left _ _)
    ((paid.taylorBounds_le box).2.1.trans (Basic.le_max_right _ _))

/-- The uniform Lipschitz multiplier includes the positive floor one. -/
public theorem lipschitzBound_positive (envelope : Envelope) (box : Box) :
    0 < envelope.lipschitzBound box :=
  (show (0 : Rational) < 1 by decide).trans_le (Basic.le_max_left _ _)

end Purelib.Polynomial.Dense.Gaussian.Bounds.Coefficients.Envelope
