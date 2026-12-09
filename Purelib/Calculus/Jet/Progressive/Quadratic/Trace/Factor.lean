module

public import Purelib.Calculus.Jet.Progressive.Quadratic.Trace.Basic
public import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-!
# Enlarging retained quadratic remainder factors

An upper bound on an existing factor gives the same exact certificate with
that enlarged factor. Pointwise enlargement of a progressive trace retains
every original sample, movement modulus and channel quadrance bound.
-/

public section

namespace Purelib.Calculus.Jet

open Purelib.Data
open Purelib.Data.Rat

namespace Quadratic.Basic.Certificate

/-- Enlarge a quadratic factor while retaining every original displayed value and exact expansion.

The supplied scalar comparison transports the original remainder bound.
Its nonnegative squared-increment multiplier also preserves the bound at
zero increment, without selecting or changing any original reading.
-/
@[expose] def withFactor {increment : Gaussian.Basic.Canonical} (certificate : Certificate increment)
    (factor : Fraction.Rational) (bound : certificate.factor ≤ factor) : Certificate increment :=
  { certificate with
    factor := factor
    factor_nonneg := certificate.factor_nonneg.trans bound
    remainder_le := certificate.remainder_le.trans
      (Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_right_direct bound
        (Fraction.Order.Arithmetic.pow_nonneg_direct (Gaussian.Basic.Canonical.normSq_nonneg increment) 2)) }

/-- Factor enlargement retains the original exact output value. -/
theorem withFactor_output {increment : Gaussian.Basic.Canonical} (certificate : Certificate increment)
    (factor : Fraction.Rational) (bound : certificate.factor ≤ factor) :
    (certificate.withFactor factor bound).output = certificate.output := rfl

end Quadratic.Basic.Certificate

namespace Progressive.Quadratic.Trace

/-- Enlarge every progressive quadratic factor to one retained uniform bound.

All five original channel samples and their common movement and quadrance
bounds are retained. The supplied pointwise comparison changes only the
quadratic-factor field and its remainder-bound certificate.
-/
@[expose] def withFactor {increment : Nat → Gaussian.Basic.Canonical} (trace : Trace increment)
    (factor : Fraction.Rational) (bound : ∀ index, (trace.certificate index).factor ≤ factor) : Trace increment :=
  { trace with certificate := fun index => (trace.certificate index).withFactor factor (bound index) }

/-- Every enlarged progressive certificate consumes the same supplied uniform factor. -/
theorem withFactor_factor {increment : Nat → Gaussian.Basic.Canonical} (trace : Trace increment)
    (factor : Fraction.Rational) (bound : ∀ index, (trace.certificate index).factor ≤ factor) (index : Nat) :
    ((trace.withFactor factor bound).certificate index).factor = factor := rfl

end Progressive.Quadratic.Trace

end Purelib.Calculus.Jet
