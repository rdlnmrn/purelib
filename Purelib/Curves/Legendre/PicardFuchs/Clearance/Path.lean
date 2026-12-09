module

public import Purelib.Curves.Legendre.PicardFuchs.Clearance
public import Purelib.Curves.Legendre.Paths
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction

/-! Parameter clearance read from exact Legendre frames and segments. -/

public section

namespace Purelib.Curves.Legendre.PicardFuchs.Clearance.ParameterClearance

open Purelib.Curves.Legendre
open Purelib.Data.Gaussian
open Purelib.Data.Rat

/-- Compute parameter clearance from the original labelled root frame.

The separated owners already exclude the two singular parameter values, so
no additional numerical bound or nonvanishing witness is an input. -/
@[expose] def ofFrame {parameter : Basic.Canonical}
    (frame : Paths.Frame parameter) : ParameterClearance parameter :=
  ofParameter parameter frame.parameter_ne_zero frame.parameter_sub_one_ne_zero

/-- Every unit-interval point of a safe original axis carries its two retained parameter clearances.

The same whole-axis zero and one bounds apply at every displayed point.
No root frame, projected crossing or additional clearance search is used.
-/
@[expose] def ofAxisSegmentPoint {start finish : Basic.Canonical}
    {segment : Paths.AxisSegment start finish} (safe : Paths.AxisSegment.Safe segment)
    (fraction : Fraction.Rational) (nonnegative : 0 ≤ fraction) (atMostOne : fraction ≤ 1) :
    ParameterClearance (segment.pointAt fraction) where
  zeroBound := safe.avoidsZero.bound
  zeroPositive := safe.avoidsZero.positive
  zeroLower := by
    simpa only [Basic.sub_zero] using safe.avoidsZero.normSq_lower fraction nonnegative atMostOne
  oneBound := safe.avoidsOne.bound
  onePositive := safe.avoidsOne.positive
  oneLower := safe.avoidsOne.normSq_lower fraction nonnegative atMostOne

/-- Every unit-interval point of a certified Legendre segment carries parameter denominator clearance. -/
@[expose] def ofSegmentPoint {start finish :
  Basic.Canonical}
    {left : Paths.Frame start} {right : Paths.Frame finish}
    (segment : Paths.Segment left right) (fraction : Fraction.Rational)
    (nonnegative : 0 ≤ fraction) (atMostOne : fraction ≤ 1) :
    ParameterClearance (segment.geometry.pointAt fraction) :=
  ofAxisSegmentPoint segment.safe fraction nonnegative atMostOne

end Purelib.Curves.Legendre.PicardFuchs.Clearance.ParameterClearance

end
