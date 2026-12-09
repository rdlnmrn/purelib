module
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.GaussianInt.Basic
public import Purelib.Data.GaussianInt.Division.Nearest
import Purelib.Data.GaussianInt.Fraction.Basic

import Purelib.Data.GaussianInt.Norm.Basic
import Purelib.Tactic.Ring
import Mathlib.Tactic.NormNum.Result

open Purelib.Data

open Purelib.Data.GaussianInt

open Purelib.Data.GaussianInt.Division

public section

/-!
# Constructive extended Euclidean certificates over the Gaussian integers

Nearest-Gaussian-integer division gives a Euclidean recursion whose measure is
the displayed natural quadrance.  This file packages that recursion with all
of the data needed downstream: a Bezout identity and explicit quotients
showing that the returned gcd divides both inputs.  The construction is a
finite program and introduces neither choice nor a completed carrier.
-/

namespace Purelib.Data.GaussianInt.GCD

set_option genInjectivity false in
/-- Retained Bezout coefficient, exact quotient and factor law for one original Gaussian input. -/
structure FactorSide (divisor input : GaussianInt) where
  /-- The retained Bezout coefficient of the original input. -/ coefficient : GaussianInt
  /-- The exact retained quotient of the original input by the computed divisor. -/ quotient : GaussianInt
  /-- The computed divisor times its retained quotient equals the original input. -/ factor :
    input = divisor * quotient

set_option genInjectivity false in
/-- Retain extended Gaussian Euclidean data for two original integral inputs.

The record stores their common divisor, explicit Bezout coefficients and both exact
quotients. All three retained identities refer to the same computed divisor and
original inputs. -/
structure Certificate (left right : GaussianInt) where
  /-- The computed Gaussian common divisor of the original two inputs. -/ gcd : GaussianInt
  /-- The retained Bezout coefficient, exact quotient and factor law for the left input. -/
  leftSide : FactorSide gcd left
  /-- The retained Bezout coefficient, exact quotient and factor law for the right input. -/
  rightSide : FactorSide gcd right
  /-- The retained linear combination of the original inputs equals the computed divisor. -/ bezout :
    gcd = leftSide.coefficient * left + rightSide.coefficient * right

constructive_injectivity Certificate

namespace Certificate

/-- The retained Bezout coefficient of the original left input. -/
abbrev leftCoefficient {left right : GaussianInt} (certificate : Certificate left right) : GaussianInt :=
  certificate.leftSide.coefficient

/-- The retained Bezout coefficient of the original right input. -/
abbrev rightCoefficient {left right : GaussianInt} (certificate : Certificate left right) : GaussianInt :=
  certificate.rightSide.coefficient

/-- The exact retained quotient of the original left input by the computed divisor. -/
abbrev leftQuotient {left right : GaussianInt} (certificate : Certificate left right) : GaussianInt :=
  certificate.leftSide.quotient

/-- The exact retained quotient of the original right input by the computed divisor. -/
abbrev rightQuotient {left right : GaussianInt} (certificate : Certificate left right) : GaussianInt :=
  certificate.rightSide.quotient

/-- The computed divisor times its retained left quotient equals the original left input. -/
theorem left_factor {left right : GaussianInt} (certificate : Certificate left right) :
    left = certificate.gcd * certificate.leftQuotient :=
  certificate.leftSide.factor

/-- The computed divisor times its retained right quotient equals the original right input. -/
theorem right_factor {left right : GaussianInt} (certificate : Certificate left right) :
    right = certificate.gcd * certificate.rightQuotient :=
  certificate.rightSide.factor

end Certificate

/-- Transport the remainder's Bézout identity through the exact division equation. -/
theorem step_bezout {left right remainder : GaussianInt}
    (quotient : GaussianInt) (recursive : Certificate right remainder)
    (division : quotient * right + remainder = left) :
    recursive.gcd = recursive.rightCoefficient * left +
      (recursive.leftCoefficient - recursive.rightCoefficient * quotient) * right := by
  calc
    recursive.gcd = recursive.leftCoefficient * right + recursive.rightCoefficient * remainder :=
      recursive.bezout
    _ = recursive.rightCoefficient * (quotient * right + remainder) +
        (recursive.leftCoefficient - recursive.rightCoefficient * quotient) * right := by
      apply GaussianInt.ext <;>
        simp only [GaussianInt.add_re, GaussianInt.add_im, GaussianInt.sub_re,
          GaussianInt.sub_im, GaussianInt.mul_re, GaussianInt.mul_im] <;>
        ring1
    _ = _ := congrArg
      (fun value => recursive.rightCoefficient * value +
        (recursive.leftCoefficient - recursive.rightCoefficient * quotient) * right) division

/-- Transport the two remainder-stage factor identities to the original left input. -/
theorem step_left_factor {left right remainder : GaussianInt}
    (quotient : GaussianInt) (recursive : Certificate right remainder)
    (division : quotient * right + remainder = left) :
    left = recursive.gcd * (quotient * recursive.leftQuotient + recursive.rightQuotient) := by
  calc
    left = quotient * right + remainder := division.symm
    _ = quotient * (recursive.gcd * recursive.leftQuotient) + remainder :=
      congrArg (fun value => quotient * value + remainder) recursive.left_factor
    _ = quotient * (recursive.gcd * recursive.leftQuotient) +
        recursive.gcd * recursive.rightQuotient :=
      congrArg (fun value => quotient * (recursive.gcd * recursive.leftQuotient) + value)
        recursive.right_factor
    _ = _ := by
      apply GaussianInt.ext <;>
        simp only [GaussianInt.add_re, GaussianInt.add_im, GaussianInt.mul_re, GaussianInt.mul_im] <;>
        ring1

open Purelib.Data.GaussianInt.GCD in
/-- Compute an extended Gaussian Euclidean certificate by deterministic nearest-integer
division.

Each nonzero right input produces an exact quotient and a strictly smaller remainder
quadrance. The terminating recursion retains Bezout coefficients and both factor
quotients for the original pair. -/
@[expose] def extendedGCD (left right : GaussianInt) : Certificate left right :=
  if rightZero : right = 0 then
    terminal left right rightZero
  else
    let fraction : Fraction := ⟨left, right, rightZero⟩
    let quotient := Division.Nearest.digit fraction
    let remainderValue := Division.Nearest.remainder fraction
    let recursive := extendedGCD right remainderValue
    step quotient recursive (Division.Nearest.digit_mul_denominator_add_remainder fraction)
termination_by GaussianInt.normNat right
decreasing_by exact Division.Nearest.remainder_norm_lt_denominator fraction
where
  /-- The division certificate when the right input is zero. -/
  terminal (left right : GaussianInt) (rightZero : right = 0) : Certificate left right :=
    { gcd := left
      leftSide :=
        { coefficient := 1
          quotient := 1
          factor := by ring1 }
      rightSide :=
        { coefficient := 0
          quotient := 0
          factor := by rw [rightZero]; ring1 }
      bezout := by change left = 1 * left + 0 * right; rw [rightZero]; ring1 }

  /-- Extend the remainder-stage certificate along the displayed division equation. -/
  step {left right remainder : GaussianInt} (quotient : GaussianInt)
      (recursive : Certificate right remainder)
      (division : quotient * right + remainder = left) : Certificate left right :=
    { gcd := recursive.gcd
      leftSide :=
        { coefficient := recursive.rightCoefficient
          quotient := quotient * recursive.leftQuotient + recursive.rightQuotient
          factor := step_left_factor quotient recursive division }
      rightSide :=
        { coefficient := recursive.leftCoefficient - recursive.rightCoefficient * quotient
          quotient := recursive.leftQuotient
          factor := recursive.left_factor }
      bezout := step_bezout quotient recursive division }
end Purelib.Data.GaussianInt.GCD

end
