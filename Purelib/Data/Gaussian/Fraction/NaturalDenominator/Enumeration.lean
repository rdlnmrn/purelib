module
public import Purelib.Data.Gaussian.Fraction.NaturalDenominator
import Purelib.Data.GaussianInt.Basic
public import Purelib.Data.Int.Interval
import Purelib.Data.List.Flatten
import Purelib.Data.List.Map
import Purelib.Data.List.Range.Basic
import Purelib.Data.Nat.Subtraction

section
@[expose] public section

/-!
# Exact finite best-residual search

For fixed numerator and denominator bounds there are only finitely many
displayed common-denominator Gaussian fractions.  This module enumerates that
finite rectangle and selects a sample of least polynomial residual by direct
comparison.
-/

namespace Purelib.Data.Gaussian.Fraction.NaturalDenominator.Enumeration

open Purelib.Data.Gaussian.Basic.Canonical.Fraction (NaturalDenominator)
open Purelib.Data.Int
open Purelib.Data.List
open Purelib.Data.Nat

/-- Enumerate Gaussian fractions with bounded signed numerator coordinates and positive denominators up to the supplied
bound.

For each positive denominator up to the supplied bound, traverse the signed numerator list independently for real and
imaginary coordinates. Keep the original nested list order and explicit positivity witness; the result is not
deduplicated. -/
def candidates (numeratorBound denominatorBound :
  Nat) : List NaturalDenominator :=
  (List.range denominatorBound).flatMap fun denominatorIndex =>
    (Interval.signedComponents
      numeratorBound).flatMap fun real =>
      (Interval.signedComponents
        numeratorBound).map fun imaginary =>
        NaturalDenominator.grid real imaginary
          (denominatorIndex + 1) (Nat.zero_lt_succ denominatorIndex)

/-- A retained Gaussian fraction belongs to the candidate list when both numerator coordinates and its denominator meet
the supplied bounds. -/
theorem mem_candidates {fraction : NaturalDenominator}
    {numeratorBound denominatorBound : Nat}
    (realBound : fraction.numerator.re.natAbs ≤ numeratorBound)
    (imaginaryBound : fraction.numerator.im.natAbs ≤ numeratorBound)
    (denominatorBounded : fraction.denominator ≤ denominatorBound) :
    fraction ∈ candidates numeratorBound denominatorBound := by
  let denominatorIndex := fraction.denominator - 1
  have denominatorIdentity : denominatorIndex + 1 = fraction.denominator := by
    dsimp only [denominatorIndex]
    exact Subtraction.sub_add_cancel
      (Nat.succ_le_iff.mpr fraction.denominatorPositive)
  have indexBound : denominatorIndex < denominatorBound := by
    calc
      denominatorIndex < denominatorIndex + 1 := Nat.lt_succ_self _
      _ = fraction.denominator := denominatorIdentity
      _ ≤ denominatorBound := denominatorBounded
  rw [candidates]
  apply Flatten.mem_flatMap.mpr
  refine ⟨denominatorIndex, Range.Basic.mem_range.mpr indexBound, ?_⟩
  apply Flatten.mem_flatMap.mpr
  refine ⟨fraction.numerator.re,
    Interval.mem_signedComponents realBound, ?_⟩
  apply Map.mem_map.mpr
  refine ⟨fraction.numerator.im,
    Interval.mem_signedComponents imaginaryBound,
    ?_⟩
  cases fraction with
  | mk numerator denominator positive =>
    cases numerator with
    | mk real imaginary =>
      dsimp only [NaturalDenominator.grid]
      have assemble (left right : Nat) (leftPositive : 0 < left)
          (rightPositive : 0 < right) (same : left = right) :
          ({ numerator := ⟨real, imaginary⟩, denominator := left,
             denominatorPositive := leftPositive } : NaturalDenominator) =
            { numerator := ⟨real, imaginary⟩, denominator := right,
              denominatorPositive := rightPositive } := by
        cases same
        rfl
      exact assemble (denominatorIndex + 1) denominator
        (Nat.zero_lt_succ denominatorIndex) positive denominatorIdentity

/-- Every Gaussian fraction in the enumerated candidate list satisfies the supplied numerator and denominator bounds. -/
theorem bounds_of_mem_candidates {fraction : NaturalDenominator}
    {numeratorBound denominatorBound : Nat}
    (member : fraction ∈ candidates numeratorBound denominatorBound) :
    fraction.numerator.re.natAbs ≤ numeratorBound ∧
      fraction.numerator.im.natAbs ≤ numeratorBound ∧
      fraction.denominator ≤ denominatorBound := by
  unfold candidates at member
  rcases Flatten.mem_flatMap.mp member with ⟨denominatorIndex, denomInRange, inReFlat⟩
  rcases Flatten.mem_flatMap.mp inReFlat with ⟨real, realInSigned, inImMap⟩
  rcases Map.mem_map.mp inImMap with ⟨imaginary, imagInSigned, rfl⟩
  exact ⟨Interval.natAbs_le_of_mem_signedComponents realInSigned,
    Interval.natAbs_le_of_mem_signedComponents imagInSigned,
    Nat.succ_le_of_lt (Range.Basic.mem_range.mp denomInRange)⟩
end Purelib.Data.Gaussian.Fraction.NaturalDenominator.Enumeration

end
