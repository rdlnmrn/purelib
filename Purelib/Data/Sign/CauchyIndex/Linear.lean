module

public import Purelib.Data.Sign.Sum
import Purelib.Data.Sign.Basic

/-!
# Finite sign variations of positively oriented affine pairs

The original endpoint signs and signed slope determine their two- or
three-entry variations. Finite constructor cases include coordinate zeros
and identify the nonnegative imaginary-coordinate jump.
-/

public section

namespace Purelib.Data.Sign

/-- Positive orientation and slope order turn the three-sign variation difference into the imaginary jump.

A positive first cross product or negative second cross product supplies
the finite orientation condition. The sign of the nonzero real slope
orders the endpoint real signs. All endpoint signs may be zero.
-/
theorem linear_variation_difference (firstReal firstImag lastReal lastImag slope : Sign) :
    (mul firstReal lastImag = positive ∨ mul firstImag lastReal = negative) →
    ((slope = positive ∧ firstReal.value ≤ lastReal.value) ∨
      (slope = negative ∧ lastReal.value ≤ firstReal.value)) →
    ((jump firstImag firstReal + jump firstReal slope : Nat) : Int) -
        ((jump lastImag lastReal + jump lastReal slope : Nat) : Int) = (jump firstImag lastImag : Int) := by
  cases firstReal <;> cases firstImag <;> cases lastReal <;> cases lastImag <;> cases slope <;> decide

/-- A constant nonzero real sign and compatible imaginary order give the same endpoint jump.

A positive real sign orders the imaginary signs forward, and a negative
one orders them backward. Their original two-entry variation difference
is the natural sign distance, including either zero imaginary endpoint.
-/
theorem constant_variation_difference (real firstImag lastImag : Sign) :
    ((real = positive ∧ firstImag.value ≤ lastImag.value) ∨
      (real = negative ∧ lastImag.value ≤ firstImag.value)) →
    (jump firstImag real : Int) - (jump lastImag real : Int) = (jump firstImag lastImag : Int) := by
  cases real <;> cases firstImag <;> cases lastImag <;> decide

/-- A three-sign cycle containing opposite signs has total jump four.

One opposite pair contributes two, and the two remaining jumps contribute
two together for every possible third sign. Coordinate zeros are retained
as the original middle sign rather than removed from the cycle.
-/
theorem triangle_jumps (first second third : Sign) :
    (mul first second = negative ∨ mul second third = negative ∨ mul third first = negative) →
    jump first second + jump second third + jump third first = 4 := by
  cases first <;> cases second <;> cases third <;> decide

/-- A compatible sum sign makes the signed jumps of a mixed triangle cancel.

The sum sign lies between the two summand signs. Their natural distances
therefore add along that middle sign, including either zero summand or a
zero sum. This is the one-negative-side triangle variation.
-/
theorem mixed_triangle_jumps (first second third : Sign) :
    SumCompatible first second third →
      -(jump first second : Int) + (jump second third : Int) + (jump third first : Int) = 0 := by
  cases first <;> cases second <;> cases third <;> decide

/-- Nonzero endpoint sign pairs with equal cross products have equal internal variation.

The two original coordinates may include a zero. Neither endpoint pair is
entirely zero, and the cross-product equality identifies their common
radial direction up to simultaneous negation, which preserves sign jump.
-/
theorem radial_variation_eq (firstReal firstImag lastReal lastImag : Sign) :
    (firstReal ≠ zero ∨ firstImag ≠ zero) →
    (lastReal ≠ zero ∨ lastImag ≠ zero) →
    mul firstReal lastImag = mul firstImag lastReal →
    jump firstImag firstReal = jump lastImag lastReal := by
  cases firstReal <;> cases firstImag <;> cases lastReal <;> cases lastImag <;> decide

/-- A zero-compatible endpoint pair gives the remaining two triangle jumps total two.

The endpoints have opposite signs or both signs vanish. At least one of
the three signs is nonzero, so the two jumps through the third sign have
total two, including the coordinate-axis boundary case.
-/
theorem boundary_triangle_jumps (first second third : Sign) :
    SumCompatible first second zero →
    (first ≠ zero ∨ second ≠ zero ∨ third ≠ zero) →
    jump second third + jump third first = 2 := by
  cases first <;> cases second <;> cases third <;> decide

/-- Positive orientation gives a vertex triangle variation of zero or two.

Each radial endpoint contributes its original two-sign variation when
its real coordinate is nonzero, and zero otherwise. The intervening
positive edge contributes the imaginary-coordinate jump.
-/
theorem vertex_triangle_jumps (firstReal firstImag lastReal lastImag : Sign) :
    (mul firstReal lastImag = positive ∨ mul firstImag lastReal = negative) →
    let first : Int := if firstReal = zero then 0 else -(jump firstImag firstReal : Int)
    let last : Int := if lastReal = zero then 0 else (jump lastImag lastReal : Int)
    first + (jump firstImag lastImag : Int) + last = 0 ∨
      first + (jump firstImag lastImag : Int) + last = 2 := by
  cases firstReal <;> cases firstImag <;> cases lastReal <;> cases lastImag <;> decide

end Purelib.Data.Sign
