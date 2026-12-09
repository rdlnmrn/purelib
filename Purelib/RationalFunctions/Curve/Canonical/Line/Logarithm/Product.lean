module

public import Purelib.Approximation.Gaussian.Logarithm.Real.Progressive.Positive.Coherent
public import Purelib.Approximation.Gaussian.Name.Coherent.Law.Basic
public import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
import Purelib.RationalFunctions.Curve.Canonical.Line.Logarithm.Calibration
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! Finite-prefix multiplication law for the native positive logarithm on exact positive rationals. -/

public section
namespace Purelib.Approximation.Gaussian.Logarithm.Positive

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Logarithm.Real.Progressive.Positive.Coherent (exact)
open Purelib.Approximation.Gaussian.Logarithm.Real.Progressive.Dyadic.LineCalibration
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.Law.Basic (BitLaw)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.RationalFunctions.Curve.Canonical.Line.Logarithm (IntervalSource)

private def integral_agrees (q : Rational) (positive : 0 < q)
    (observed : IntervalSource.Observed 1 q (by decide) positive) :
    Equivalence.NamedEquivalent (IntervalSource.Observed.output observed).name (exact q positive).name :=
  IntervalSource.Observed.positive_output_equivalent
    (unit := DyadicIntervals.UnitCalibration.source) DyadicIntervals.UnitCalibration.calibration
    DyadicTelescope.namedLogTwo rfl DyadicIntervals.UnitCalibration.row rfl q positive observed

/-- The logarithm of a product of positive rationals agrees on finite prefixes with the sum of their logarithms.

The three automatic logarithm controllers retain their own dyadic chart. Their comparison uses the
calibrated integral of the logarithmic derivative and the exact scaled-interval product law. -/
def exact_mul (u v : Rational) (hu : 0 < u) (hv : 0 < v) :
    BitLaw (exact (u * v) (Arithmetic.mul_pos_direct hu hv)) ((exact u hu).add (exact v hv)) := by
  let uv := u * v
  have huv := Arithmetic.mul_pos_direct hu hv
  let left := IntervalSource.Observed.prepare 1 u (by decide) hu
  let right := IntervalSource.Observed.prepare 1 v (by decide) hv
  let whole := IntervalSource.Observed.prepare 1 uv (by decide) huv
  let product := IntervalSource.Observed.mul_output_equivalent u v hu hv left right whole
  exact BitLaw.ofEquivalent ((integral_agrees uv huv whole).symm.trans (product.trans
    (Name.Coherent.Arithmetic.Sum.Congruence.coherentAdd_respects _ _ _ _
      (integral_agrees u hu left) (integral_agrees v hv right))))

end Purelib.Approximation.Gaussian.Logarithm.Positive
