module

public import Purelib.Approximation.Gaussian.Name.Coherent.Power
public import Purelib.Approximation.Gaussian.Name.Coherent.Exact.Arithmetic

/-!
# Operational powers of exact Gaussian coordinates

Finite named powers of an exact coordinate compare to the exact displayed
Gaussian power. Both the zero-based and positive-power conventions retain
their original multiplication programs and exact-coordinate owner.
-/

public section

namespace Purelib.Approximation.Gaussian.Name.Coherent.Power

open Purelib
open Purelib.Data
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Approximation.Gaussian.Name.Coherent

/-- The original named natural power of an exact coordinate agrees with its exact displayed power. -/
@[expose] def namedPower_exact_equivalent (point : Gaussian.Basic.Canonical) :
    (exponent : Nat) → NamedEquivalent (namedPower (CoherentNamed.Coherence.exact point) exponent).name
      (CoherentNamed.Coherence.exact (point ^ exponent)).name
  | 0 => NamedEquivalent.refl _
  | exponent + 1 =>
      (Name.Coherent.Arithmetic.Product.Congruence.coherentMul_respects
        (namedPower (CoherentNamed.Coherence.exact point) exponent)
        (CoherentNamed.Coherence.exact (point ^ exponent))
        (CoherentNamed.Coherence.exact point) (CoherentNamed.Coherence.exact point)
        (namedPower_exact_equivalent point exponent) (NamedEquivalent.refl _)).trans
          (Name.Coherent.Exact.Arithmetic.exact_mul (point ^ exponent) point)

/-- The original positive named power of an exact coordinate agrees with its exact positive displayed power. -/
@[expose] def positivePower_exact_equivalent (point : Gaussian.Basic.Canonical) (count : Nat) :
    NamedEquivalent (positivePower (CoherentNamed.Coherence.exact point) count).name
      (CoherentNamed.Coherence.exact (point ^ (count + 1))).name :=
  (positivePower_equivalent_namedPower (CoherentNamed.Coherence.exact point) count).trans
    (namedPower_exact_equivalent point (count + 1))

end Purelib.Approximation.Gaussian.Name.Coherent.Power
