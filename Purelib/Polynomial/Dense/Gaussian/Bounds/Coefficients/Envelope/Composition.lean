module

public import Purelib.Polynomial.Dense.Gaussian.Bounds.Coefficients.Envelope
public import Purelib.Polynomial.Dense.Gaussian.Substitution.Composition
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Polynomial.Dense.Multiplication
import Purelib.Data.List.Append
import Purelib.Data.List.Fold
import Purelib.Data.List.Replicate
import Purelib.Data.Nat.Subtraction

/-! # Fixed coefficient envelopes for the original polynomial composition -/

namespace Purelib.Polynomial.Dense.Gaussian.Bounds.Coefficients.Envelope

open Purelib.Data
open Gaussian.Basic (Canonical)
open Gaussian.List.NormBounds (CoefficientsNormLe)
open Gaussian.Norm.Basic (normSq)
open Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Substitution.Composition (compose)

/-- One envelope update for the original polynomial Horner substitution. -/
private def composeStep (inner : Envelope) (accumulator : Envelope) (coefficient : Rational) : Envelope :=
  (accumulator.mul inner).add ⟨1, coefficient⟩

/-- The common envelope of the exact finite coefficient substitution. -/
public def composition (outer inner : Envelope) : Envelope :=
  (List.replicate outer.count outer.quadrance).foldl (composeStep inner) ⟨0, 0⟩

/-- Each original multiplication and constant insertion satisfies the aligned envelope update. -/
private theorem composeFold_fits {inner : Envelope} {substitution : CoefficientPolynomial}
    (inside : inner.Fits substitution) {quadrance : Rational} (nonnegative : 0 ≤ quadrance) :
    ∀ (coefficients : List Canonical), CoefficientsNormLe coefficients quadrance →
      ∀ {actual : CoefficientPolynomial} {envelope : Envelope}, envelope.Fits actual →
      ((List.replicate coefficients.length quadrance).foldl (composeStep inner) envelope).Fits
        (coefficients.foldl
          (fun acc coefficient => acc * substitution + DensePolynomial.constant coefficient) actual)
  | [], _, _, _, fit => fit
  | coefficient :: tail, bounded, _, _, fit => by
    rw [List.length_cons, List.replicate_succ, List.foldl_cons, List.foldl_cons]
    exact composeFold_fits inside nonnegative tail bounded.2
      ((fit.mul inside).add ⟨Nat.le_refl 1, nonnegative, bounded.1, True.intro⟩)

/-- A leading zero prefix leaves the original zero accumulator at zero. -/
private theorem composeZeroPrefix (substitution : CoefficientPolynomial) (count : Nat) :
    (List.replicate count (0 : Canonical)).foldl
      (fun acc coefficient => acc * substitution + DensePolynomial.constant coefficient) 0 = 0 := by
  induction count with
  | zero => rfl
  | succ count prior =>
    rw [List.replicate_succ, List.foldl_cons]
    have empty : (0 : CoefficientPolynomial) * substitution = 0 := rfl
    rw [empty, DensePolynomial.zero_add_normalize, DensePolynomial.normalize_constant_zero]
    exact prior

/-- The literal composed polynomial fits the bound computed before reading its outer coefficients.

Only leading zero entries extend the original scan to the fixed slot
count. Padding leaves the original polynomial and all original
substitution coefficients intact.
-/
public theorem Fits.compose {outer inner : Envelope} {polynomial substitution : CoefficientPolynomial}
    (first : outer.Fits polynomial) (last : inner.Fits substitution) :
    (outer.composition inner).Fits (compose polynomial substitution) := by
  let padding := outer.count - polynomial.coeffs.length
  let padded := List.replicate padding (0 : Canonical) ++ polynomial.coeffs
  have count : padded.length = outer.count := by
    change (List.replicate padding (0 : Canonical) ++ polynomial.coeffs).length = _
    rw [List.Append.length_append, List.Replicate.length_replicate, Nat.add_comm]
    exact Nat.Subtraction.add_sub_of_le first.1
  have empty : (⟨0, 0⟩ : Envelope).Fits (0 : CoefficientPolynomial) :=
    ⟨Nat.le_refl 0, (by decide : (0 : Rational) ≤ 0), True.intro⟩
  have paid := composeFold_fits last first.2.1 padded (padLeft_le padding first.2.1 first.2.2) empty
  rw [count] at paid
  change (outer.composition inner).Fits ((List.replicate padding (0 : Canonical) ++ polynomial.coeffs).foldl
    (fun acc coefficient => acc * substitution + DensePolynomial.constant coefficient) 0) at paid
  rw [List.Fold.foldl_append, composeZeroPrefix] at paid
  exact paid

/-- The envelope for the original one-degree shift appends one zero coefficient slot. -/
@[expose] public def shiftOne (envelope : Envelope) : Envelope :=
  ⟨envelope.count + 1, envelope.quadrance⟩

/-- Shifting the original polynomial by one degree preserves its coefficient quadrance. -/
public theorem Fits.shiftOne {envelope : Envelope} {polynomial : CoefficientPolynomial}
    (fit : envelope.Fits polynomial) :
    envelope.shiftOne.Fits (DensePolynomial.shift 1 polynomial) :=
  ⟨(DensePolynomial.coeffs_length_shift_le polynomial).trans
    (Nat.succ_le_succ ((DensePolynomial.degreeCount_le_coeffs_length polynomial).trans fit.1)),
    fit.2.1, Coefficients.shift_le 1 fit.2.1 fit.2.2⟩

end Purelib.Polynomial.Dense.Gaussian.Bounds.Coefficients.Envelope
