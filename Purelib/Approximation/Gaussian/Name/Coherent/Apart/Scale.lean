module

public import Purelib.Approximation.Gaussian.Name.Coherent.Apart
public import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
import Purelib.Data.Gaussian.Norm.Basic

/-!
# Division preparation of exactly scaled original coherent names

A nonzero exact Gaussian multiplier and the original value's whole-ball
floor bound every possible product reading. Whole-ball preparation retains
that actual product process and its original input states.
-/

public section

namespace Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Equivalence

/-- A nonzero exact scaling gives the original product process an explicit positive candidate quadrance floor. -/
@[expose] def scalePossibleApart (value : CoherentNamed) (apart : Name.Basic.Named.Apart value.name)
    (scalar : Gaussian.Basic.Canonical) (nonzero : scalar ≠ 0) :
    Process.Apart.Possible.PossibleApart (mul (Coherence.exact scalar) value).name.process where
  lowerSq := Gaussian.Norm.Basic.normSq scalar * apart.certificate.lowerSq
  positive := Fraction.Order.Arithmetic.mul_pos_direct (Gaussian.Norm.Basic.normSq_pos nonzero)
    apart.certificate.positive
  lower := by
    intro state candidate possible
    rcases possible with ⟨first, second, firstPossible, secondPossible, rfl⟩
    change first = scalar at firstPossible
    rw [firstPossible, Gaussian.Norm.Basic.normSq_mul]
    exact Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
      (apart.certificate.lower state.2 (value.name.process.possible_inside secondPossible))
      (Gaussian.Norm.Basic.normSq_nonneg scalar)

/-- Prepare the actual exact-scaled original value for division using its same retained operand states. -/
@[expose] def scalePrepared (value : CoherentNamed) (apart : Name.Basic.Named.Apart value.name)
    (scalar : Gaussian.Basic.Canonical) (nonzero : scalar ≠ 0) : CoherentNamed :=
  (mul (Coherence.exact scalar) value).apartify (value.scalePossibleApart apart scalar nonzero)

/-- Whole-ball apartness belongs to the exact prepared scaled-value process. -/
@[expose] def scalePreparedApart (value : CoherentNamed) (apart : Name.Basic.Named.Apart value.name)
    (scalar : Gaussian.Basic.Canonical) (nonzero : scalar ≠ 0) :
    Name.Basic.Named.Apart (value.scalePrepared apart scalar nonzero).name :=
  { certificate := Process.Apart.Preparation.apartifyApart (value.scalePossibleApart apart scalar nonzero) }

/-- The actual prepared scaling agrees operationally with the original scaled name and its original input states. -/
@[expose] def scalePreparedEquivalent (value : CoherentNamed) (apart : Name.Basic.Named.Apart value.name)
    (scalar : Gaussian.Basic.Canonical) (nonzero : scalar ≠ 0) :
    NamedEquivalent (mul (Coherence.exact scalar) value).name (value.scalePrepared apart scalar nonzero).name :=
  (mul (Coherence.exact scalar) value).apartifyEquivalent (value.scalePossibleApart apart scalar nonzero)

end Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
