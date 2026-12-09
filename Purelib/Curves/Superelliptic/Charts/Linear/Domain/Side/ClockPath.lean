module

public import Purelib.Curves.Superelliptic.Charts.Linear.Domain.Side.ClockBounds
import Purelib.Curves.Superelliptic.Charts.Linear.Domain.Ray
import Purelib.Curves.Superelliptic.Charts.Linear.Sphere.Contacts
import Purelib.Curves.Superelliptic.Charts.Linear.FaceCone
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Tactic.Ring

/-!
# Whole native clocks of an actual affine reciprocal sector

A nonzero affine sector uses the original quotient clocks. An endpoint
at the apex keeps its limiting inner clock from the remaining original
ray, and a stationary apex uses one constant native coordinate pair.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts.ReciprocalSector

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Box.Square
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} [Curve.Bounds curve] {degree : curve.polynomial.natDegree = 1}

/-- A single native clock program and its bound retain every actual affine reciprocal point on that face. -/
abbrev ClockPath (saved : LinearCharts curve degree) (side : Fin 4) (first last : Canonical) :=
  (clocks : UnitParameter → UnitParameter × UnitParameter) ×
    {_bound : ChartPath.ClockBounds clocks // ∀ time : UnitParameter,
      saved.fanPoint side (clocks time).1 (clocks time).2 = Affine.line first (last - first) time.val}

/-- The original unit ray clock, optionally read with the retained reversed traversal time. -/
private def rayTime (reversed : Bool) (time : UnitParameter) : UnitParameter :=
  if reversed then reverseTime time else time

/-- Ray reversal preserves the scalar time distance used by the native bound. -/
private theorem rayTime_abs_sub (reversed : Bool) (first last : UnitParameter) :
    Fraction.abs ((rayTime reversed first).val - (rayTime reversed last).val) =
      Fraction.abs (first.val - last.val) := by
  cases reversed with
  | false => rfl
  | true =>
    change Fraction.abs ((1 - first.val) - (1 - last.val)) = _
    have opposite : (1 - first.val) - (1 - last.val) = -(first.val - last.val) := by ring1
    exact (congrArg Fraction.abs opposite).trans (Bounds.Abs.abs_neg_direct _)

/-- The same selected endpoint clocks give a bounded whole ray with its limiting inner clock at the apex. -/
def rayClockPath (saved : LinearCharts curve degree) {point : Canonical}
    (location : saved.FanLocation point) (reversed : Bool) :
    ClockPath saved location.1 (if reversed then point else 0) (if reversed then 0 else point) := by
  let outer := location.2.val.1
  let inner := location.2.val.2
  let clocks := fun time => (FaceCone.radialClock (rayTime reversed time) outer, inner)
  have bound : ChartPath.ClockBounds clocks := ⟨outer.val, outer.property.1, fun first last => by
    have factored : (clocks first).1.val - (clocks last).1.val =
        outer.val * ((rayTime reversed first).val - (rayTime reversed last).val) := by
      change (rayTime reversed first).val * outer.val - (rayTime reversed last).val * outer.val = _
      ring1
    have firstRead := (congrArg Fraction.abs factored).trans (Bounds.Abs.abs_mul_direct _ _)
    have radial : Fraction.abs ((clocks first).1.val - (clocks last).1.val) =
        outer.val * Fraction.abs (first.val - last.val) := by
      exact firstRead.trans (congrArg₂ (· * ·)
        (Bounds.Abs.abs_of_nonnegative outer.property.1) (rayTime_abs_sub reversed first last))
    have angular : Fraction.abs ((clocks first).2.val - (clocks last).2.val) = 0 := by
      change Fraction.abs (inner.val - inner.val) = 0
      exact (congrArg Fraction.abs (show inner.val - inner.val = 0 by ring1)).trans (by decide)
    exact ⟨radial.le, angular.trans_le (mul_nonneg_direct outer.property.1 (abs_nonneg_direct _))⟩⟩
  refine ⟨clocks, ⟨bound, fun time => ?_⟩⟩
  let reading := location.radial (rayTime reversed time)
  have read := reading.2.property
  have actualSide : reading.1 = location.1 := location.radial_side _
  have actualClocks : reading.2.val = clocks time := location.radial_clocks _
  have atRay : saved.fanPoint location.1 (clocks time).1 (clocks time).2 =
      Affine.line 0 (point - 0) (rayTime reversed time).val :=
    (congrArg₂ (fun side pair => saved.fanPoint side pair.1 pair.2) actualSide actualClocks).symm.trans read
  refine atRay.trans ?_
  cases reversed with
  | false => rfl
  | true => exact (Affine.line_reverse 0 point time.val).symm

/-- The bounded program has exactly the clocks of the supplied original radial reading. -/
private theorem rayClockPath_clocks (saved : LinearCharts curve degree) {point : Canonical}
    (location : saved.FanLocation point) (reversed : Bool) (time : UnitParameter) :
    (rayClockPath saved location reversed).1 time =
      (location.radial (if reversed then reverseTime time else time)).2.val :=
  (location.radial_clocks (if reversed then reverseTime time else time)).symm

/-- Full radius retains the original supplied endpoint pair in either traversal direction. -/
theorem rayClockPath_endpoint (saved : LinearCharts curve degree) {point : Canonical}
    (location : saved.FanLocation point) (reversed : Bool) :
    (rayClockPath saved location reversed).1
      (if reversed then ⟨0, by decide, by decide⟩ else ⟨1, by decide, by decide⟩) = location.2.val := by
  cases reversed
  · exact (rayClockPath_clocks saved location false _).trans (location.radial_one)
  · have reverseZero : reverseTime (⟨0, by decide, by decide⟩ : UnitParameter) = ⟨1, by decide, by decide⟩ :=
      Subtype.ext (by decide)
    refine (rayClockPath_clocks saved location true _).trans ?_
    change (location.radial (reverseTime ⟨0, by decide, by decide⟩)).2.val = _
    rewrite [reverseZero]
    exact location.radial_one

/-- Select the original whole native clock path, including a limit-preserving read at an actual apex endpoint.

The original side holds throughout the supplied physical restriction.
Only a genuine zero endpoint changes the clock program. It uses the
same checked ray query and its retained inner clock up to reciprocal zero.
-/
def lineClockPath (saved : LinearCharts curve degree) (first last : Canonical) (side : Fin 4)
    (firstInside : (Box.symmetric (reciprocalDomainRadius saved.radius)
      (reciprocalDomainRadius_positive saved.radius_positive).le).Contains first)
    (lastInside : (Box.symmetric (reciprocalDomainRadius saved.radius)
      (reciprocalDomainRadius_positive saved.radius_positive).le).Contains last)
    (sector : ∀ time : UnitParameter, ReciprocalSector side (Affine.line first (last - first) time.val)) :
    ClockPath saved side first last := by
  by_cases atApex : first = 0
  · by_cases staysApex : last = 0
    · let zero : UnitParameter := ⟨0, by decide, by decide⟩
      let clocks := fun _ : UnitParameter => (zero, zero)
      have bound : ChartPath.ClockBounds clocks := ⟨0, by decide, fun firstTime lastTime => by
        have product : (0 : Fraction.Rational) * Fraction.abs (firstTime.val - lastTime.val) = 0 :=
          Fraction.Field.zero_mul_direct _
        exact ⟨(by decide : Fraction.abs (0 - 0) = 0).trans_le product.symm.le,
          (by decide : Fraction.abs (0 - 0) = 0).trans_le product.symm.le⟩⟩
      refine ⟨clocks, ⟨bound, fun time => ?_⟩⟩
      have constant : Affine.line first (last - first) time.val = 0 := by
        rewrite [atApex, staysApex]
        exact Affine.Segment.line_self 0 time.val
      exact (saved.fan_apex side zero).trans constant.symm
    · have lastSector : ReciprocalSector side last := by
        have read := sector ⟨1, by decide, by decide⟩
        change ReciprocalSector side (Affine.line first (last - first) 1) at read
        exact Affine.line_one first last ▸ read
      let endpoint := saved.locateSmallReciprocalPointOnSide side last lastInside lastSector
      exact (congrArg₂ (fun position start => ClockPath saved position start last)
        endpoint.property atApex.symm).mp (rayClockPath saved endpoint.val false)
  · by_cases atFinishApex : last = 0
    · have firstSector : ReciprocalSector side first := by
        have read := sector ⟨0, by decide, by decide⟩
        change ReciprocalSector side (Affine.line first (last - first) 0) at read
        exact Affine.line_zero first _ ▸ read
      let endpoint := saved.locateSmallReciprocalPointOnSide side first firstInside firstSector
      exact (congrArg₂ (fun position finish => ClockPath saved position first finish)
        endpoint.property atFinishApex.symm).mp (rayClockPath saved endpoint.val true)
    · exact ⟨lineClocks saved first last side firstInside lastInside sector,
        ⟨lineClockBounds saved first last side firstInside lastInside sector atApex atFinishApex,
          lineClocks_point saved first last side firstInside lastInside sector⟩⟩

end Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts.ReciprocalSector
