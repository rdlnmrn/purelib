module

public import Purelib.Data.Sign.CauchyIndex.Phase
import Purelib.Data.Sign.CauchyIndex.Event
import Purelib.Data.Sign.Stability

/-!
# Finite phases at the positive-real cut

The included positive real ray has phase zero. The negative imaginary
half-plane has phase three, so the cut differs explicitly from the signed
quarter-phase convention of the original Cauchy index.
-/

public section

namespace Purelib.Data.Sign.Pair.Cut

/-- The negative imaginary half-plane has indicator one; its axis endpoints have indicator zero. -/
@[expose] def lowerIndicator (imaginary : Sign) : Int :=
  if imaginary = .negative then 1 else 0

/-- Read the four finite quarter phases from the included positive-real cut. -/
@[expose] def quarterPhase (real imaginary : Sign) : Int :=
  match imaginary with
  | .positive => 1
  | .negative => 3
  | .zero => if real = .negative then 2 else 0

/-- A right-half-plane cell crosses the cut by the change of its negative-imaginary indicator. -/
@[expose] def crossing (real imaginary leftImaginary rightImaginary : Sign) : Int :=
  if real = .positive ∧ imaginary = .zero then
    lowerIndicator leftImaginary - lowerIndicator rightImaginary
  else 0

/-- A cut increment vanishes when both retained endpoint signs agree. -/
theorem crossing_self (real imaginary endpoint : Sign) : crossing real imaginary endpoint endpoint = 0 := by
  cases real <;> cases imaginary <;> cases endpoint <;> decide

/-- Consecutive cut increments with the same retained center signs telescope through their shared endpoint. -/
theorem crossing_add (real imaginary first middle last : Sign) :
    crossing real imaginary first middle + crossing real imaginary middle last =
      crossing real imaginary first last := by
  cases real <;> cases imaginary <;> cases first <;> cases middle <;> cases last <;> decide

/-- The positive-cut phase includes the exact lower-half-plane correction to the signed index phase. -/
theorem quarterPhase_eq (real imaginary : Sign) :
    quarterPhase real imaginary =
      CauchyIndex.Phase.signQuarterPhase real imaginary + 4 * lowerIndicator imaginary := by
  cases real <;> cases imaginary <;> decide

/-- A nonzero imaginary center represents a cell disjoint from the positive-real cut. -/
theorem crossing_of_imaginary_ne_zero (real imaginary leftImaginary rightImaginary : Sign)
    (nonzero : imaginary ≠ .zero) : crossing real imaginary leftImaginary rightImaginary = 0 := by
  unfold crossing
  rewrite [ite_eq_right (fun both => nonzero both.2)]
  rfl

/-- The original finite Cauchy event equals the positive-cut endpoint correction plus four cut crossings.

The same nonzero stable center certifies both endpoint sign pairs. The
crossing count reads their geometric half-plane signs independently of the
integer index, including endpoints on either real half-axis.
-/
theorem eventIndex2_eq
    (real imaginary leftReal leftImaginary rightReal rightImaginary : Sign)
    (nonzero : real ≠ .zero ∨ imaginary ≠ .zero)
    (leftRealStable : Stable real leftReal)
    (leftImaginaryStable : Stable imaginary leftImaginary)
    (rightRealStable : Stable real rightReal)
    (rightImaginaryStable : Stable imaginary rightImaginary) :
    eventIndex2 real imaginary leftReal leftImaginary rightReal rightImaginary =
      quarterPhase rightReal rightImaginary - quarterPhase leftReal leftImaginary +
        4 * crossing real imaginary leftImaginary rightImaginary := by
  revert nonzero leftRealStable leftImaginaryStable rightRealStable rightImaginaryStable
  cases real <;> cases imaginary <;> cases leftReal <;> cases leftImaginary <;>
    cases rightReal <;> cases rightImaginary <;> decide

end Purelib.Data.Sign.Pair.Cut
