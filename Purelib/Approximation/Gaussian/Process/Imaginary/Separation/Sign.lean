module

public import Purelib.Approximation.Gaussian.Process.Imaginary.Separation.Basic
public import Purelib.Approximation.Gaussian.Acquisition.Signed.Gap.Requested
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-!
# Signed inspection from imaginary separation

A squared imaginary separation supplies a two-sided rational gap on the
same based channel. The existing finite requested inspection then decides
which side of that gap contains its retained observations.
-/

public section

namespace Purelib.Approximation.Gaussian.Process.Imaginary.Separation

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Data.Rat

/-- The retained squared separation gives the same rational gap at the based initial state.

The sign is not supplied: each possible original candidate satisfies one of
the two inequalities, with the original positive separation magnitude.
-/
theorem basedGap {channel : CoherentNamed} (separation : Separation channel) :
    Acquisition.Signed.Gap separation.based (Acquisition.State.initial separation.based) separation.gap := by
  intro value possible
  have squared := separation.possible_squared_lower
    (Acquisition.State.initial separation.based).retained.source possible
  have bounded : separation.gap ≤ Fraction.abs value.im := by
    apply Fraction.Order.Arithmetic.nonnegative_le_of_sq_le_sq
      (Fraction.Order.Arithmetic.abs_nonneg_direct value.im)
    rewrite [Bounds.Abs.abs_sq_direct]
    exact squared
  rcases le_total value.im 0 with nonpositive | nonnegative
  · left
    rewrite [Bounds.Abs.abs_of_nonpositive nonpositive] at bounded
    have reversed := Fraction.Order.Arithmetic.neg_le_neg_direct bounded
    simpa only [neg_neg] using reversed
  · right
    rewrite [Bounds.Abs.abs_of_nonnegative nonnegative] at bounded
    exact bounded

/-- Decide the sign of the same separation at an automatically requested finite refinement.

The report and outcome retain the based original channel, its selected source
state, the original rational magnitude and the actual requested observation.
-/
def decideSign {channel : CoherentNamed} (separation : Separation channel) :
    Sigma fun report : Acquisition.Signed.Requested.Report separation.based
      (Acquisition.State.initial separation.based) separation.gap separation.positive =>
      Acquisition.Signed.Gap.Decision.Outcome separation.based report.retained separation.gap :=
  Acquisition.Signed.Gap.Requested.requested separation.based (Acquisition.State.initial separation.based)
    separation.gap separation.positive separation.basedGap

end Purelib.Approximation.Gaussian.Process.Imaginary.Separation

end
