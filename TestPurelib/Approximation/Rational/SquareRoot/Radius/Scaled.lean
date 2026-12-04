module
public import Purelib.Approximation.Rational.SquareRoot.Radius.Scaled
import Purelib.Data.Rat.Fraction.Cast
import Mathlib.Data.Nat.Cast.Defs

public section

namespace TestPurelib.Approximation.Rational.SquareRoot.Radius.Scaled

open Purelib.Approximation.Rational.SquareRoot.Radius.Scaled (radius)
open Purelib.Data.Rat

/-- Three exact scaled-radius computations for large, unit and small targets.

Kernel evaluation checks the displayed dyadic outputs at 4096, 1/4096 and 1, including the strict undershoot at the
smaller scales. -/
theorem scale_regressions :
    radius 4096 = 32 ∧
      radius (1 / 4096) = 1 / 128 ∧
      radius 1 = 1 / 2 := by
  constructor
  · rewrite [← Nat.cast_ofNat (R := Purelib.Data.Rat.Fraction.Rational) (n := 4096),
      Purelib.Data.Rat.Fraction.Cast.natCast_eq_fromInt 4096]
    decide +kernel
  constructor
  · rewrite [← Nat.cast_ofNat (R := Purelib.Data.Rat.Fraction.Rational) (n := 4096),
      Purelib.Data.Rat.Fraction.Cast.natCast_eq_fromInt 4096]
    decide +kernel
  · decide +kernel

end TestPurelib.Approximation.Rational.SquareRoot.Radius.Scaled

end
