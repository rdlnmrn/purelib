module

public import Purelib.Curves.Superelliptic.Charts.Linear.Domain.FanSegment.Restriction
public import Purelib.Curves.Superelliptic.Charts.Linear.Domain.Side.Contact
import Purelib.Curves.Superelliptic.Charts.Linear.Domain.ApexPath
import Purelib.Data.Gaussian.Basic
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Box.Square.Reciprocal
import Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions
import Purelib.Polynomial.Dense.Gaussian.Basic

/-!
# Original shared reciprocal junctions of adjacent retained cells

The shared endpoint identifies the exact original physical point of both
native programs. At a genuine nonzero sector change their independent
limiting readings identify one actual signed chart contact.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts.FanSegment.Prepared.Cell

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Box.Square
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open ReciprocalSector (ClockPath)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} [Curve.Bounds curve] {degree : curve.polynomial.natDegree = 1}
  {saved : LinearCharts curve degree} {first last : Canonical} {prepared : Prepared saved first last}

/-- On the neighboring original cell, the same endpoint uses its own retained native clock program. -/
def nextLocation (saved : LinearCharts curve degree) (before after : Cell prepared)
    (following : before.val.upper = after.val.lower)
    (nextPath : ClockPath saved (side first last after.val) after.firstPoint after.lastPoint) :
    saved.FanLocation before.lastPoint :=
  ApexPath.Prepared.transport (congrArg (Affine.line first (last - first)) following.symm)
    (after.startLocation saved nextPath)

/-- The endpoint transport preserves the next cell's actual side and its original starting clocks. -/
theorem nextLocation_read (saved : LinearCharts curve degree) (before after : Cell prepared)
    (following : before.val.upper = after.val.lower)
    (nextPath : ClockPath saved (side first last after.val) after.firstPoint after.lastPoint) :
    (nextLocation saved before after following nextPath).1 = side first last after.val ∧
      (nextLocation saved before after following nextPath).2.val = nextPath.1 ⟨0, by decide, by decide⟩ := by
  let pointEq : after.firstPoint = before.lastPoint := congrArg (Affine.line first (last - first)) following.symm
  let selected := after.startLocation saved nextPath
  exact ⟨(ApexPath.Prepared.transport_side pointEq selected).trans (after.endpoint_sides saved nextPath).1,
    (ApexPath.Prepared.transport_clocks pointEq selected).trans (after.endpoint_clocks saved nextPath).1⟩

/-- At a nonzero same-sector join, the original neighboring clock programs agree exactly at their common endpoint. -/
theorem sameSide_joint_clocks (saved : LinearCharts curve degree) (before after : Cell prepared)
    (following : before.val.upper = after.val.lower)
    (oldPath : ClockPath saved (side first last before.val) before.firstPoint before.lastPoint)
    (nextPath : ClockPath saved (side first last after.val) after.firstPoint after.lastPoint)
    (nonzero : before.lastPoint ≠ 0) (same : side first last before.val = side first last after.val) :
    oldPath.1 ⟨1, by decide, by decide⟩ = nextPath.1 ⟨0, by decide, by decide⟩ := by
  let left := before.finishLocation saved oldPath
  let right := nextLocation saved before after following nextPath
  have beforeSide := (before.endpoint_sides saved oldPath).2
  have afterSide := (nextLocation_read saved before after following nextPath).1
  have sameSide : left.1 = right.1 := beforeSide.trans (same.trans afterSide.symm)
  have clocks := FanLocation.sameSide_clocks saved left right nonzero sameSide
  exact (before.endpoint_clocks saved oldPath).2.symm.trans
    (clocks.trans (nextLocation_read saved before after following nextPath).2)

/-- An original signed junction keeps both adjacent interval programs and their shared physical point. -/
abbrev Junction (saved : LinearCharts curve degree) (before after : Cell prepared)
    (following : before.val.upper = after.val.lower)
    (oldPath : ClockPath saved (side first last before.val) before.firstPoint before.lastPoint)
    (nextPath : ClockPath saved (side first last after.val) after.firstPoint after.lastPoint) :=
  FanLocation.SignedContact (before.finishLocation saved oldPath) (nextLocation saved before after following nextPath)

/-- Read the actual signed junction when the same original nonzero endpoint changes sectors.

A genuine apex and a continuous same-side endpoint have separate exact
outcomes. A successful junction retains both directed native clocks.
-/
def prepareJunction (saved : LinearCharts curve degree) (before after : Cell prepared)
    (following : before.val.upper = after.val.lower)
    (oldPath : ClockPath saved (side first last before.val) before.firstPoint before.lastPoint)
    (nextPath : ClockPath saved (side first last after.val) after.firstPoint after.lastPoint) :
    PSum (Junction saved before after following oldPath nextPath)
      (before.lastPoint = 0 ∨ side first last before.val = side first last after.val) := by
  by_cases zero : before.lastPoint = 0
  · exact .inr (.inl zero)
  · by_cases same : side first last before.val = side first last after.val
    · exact .inr (.inr same)
    · let left := before.finishLocation saved oldPath
      let right := nextLocation saved before after following nextPath
      have readLeft : left.1 = side first last before.val := (before.endpoint_sides saved oldPath).2
      have readRight : right.1 = side first last after.val :=
        (nextLocation_read saved before after following nextPath).1
      have different : left.1 ≠ right.1 := fun equal => same (readLeft.symm.trans (equal.trans readRight))
      exact .inl (FanLocation.contact saved left right zero different)

end Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts.FanSegment.Prepared.Cell
