module

public import Purelib.Curves.Superelliptic.Charts.Linear.Domain
public import Purelib.Curves.Superelliptic.Charts.Linear.FaceCone
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Scale
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Affine.ReciprocalRadial
import Purelib.Polynomial.Dense.Gaussian.Basic

/-!
# Whole radial paths in the original reciprocal fan

A selected native face for a physical reciprocal endpoint supplies the
same original face for the full line from reciprocal zero. Scaling its
retained outer clock keeps the source side clock fixed and includes the
original apex.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts.FanLocation

open Purelib.Data.Gaussian
open Basic (Canonical)
open Purelib.Geometry.Rational
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} [Curve.Bounds curve] {degree : curve.polynomial.natDegree = 1}
  {saved : LinearCharts curve degree} {point : Canonical}

/-- The full actual affine reciprocal ray belongs to the same selected original fan face.

The endpoint selector is used as a value. At any local time the same
stored source-side input is inverted, with only the bounded radial clock
scaled. The retained point law compares to the supplied affine ray at
all times, including physical infinity at reciprocal zero.
-/
def radial (location : saved.FanLocation point) (time : UnitParameter) :
    saved.FanLocation (Affine.line 0 (point - 0) time.val) := by
  let old := location.2.val
  let outer := FaceCone.radialClock time old.1
  have scaled : saved.fanPoint location.1 outer old.2 = Scale.scale time.val point :=
    (Scale.scale_scale time.val old.1.val _).symm.trans
      (congrArg (Scale.scale time.val) location.2.property)
  have lineRead : Scale.scale time.val point = Affine.line 0 (point - 0) time.val := by
    have sourceRead : Affine.ReciprocalRadial.source 0 point time.val = Scale.scale time.val point := by
      unfold Affine.ReciprocalRadial.source
      rewrite [Basic.sub_zero, Basic.zero_add]
      rfl
    exact sourceRead.symm.trans (Affine.ReciprocalRadial.source_eq_line 0 point time.val)
  exact ⟨location.1, ⟨(outer, old.2), scaled.trans lineRead⟩⟩

/-- No further face selection occurs along the ray from the original apex. -/
theorem radial_side (location : saved.FanLocation point) (time : UnitParameter) :
    (location.radial time).1 = location.1 := (rfl)

/-- The original inner clock and the scaled outer clock are retained throughout the ray. -/
theorem radial_clocks (location : saved.FanLocation point) (time : UnitParameter) :
    (location.radial time).2.val = (FaceCone.radialClock time location.2.val.1, location.2.val.2) := (rfl)

/-- At the ray's end the two original endpoint clocks are restored. -/
theorem radial_one (location : saved.FanLocation point) :
    (location.radial ⟨1, by decide, by decide⟩).2.val = location.2.val :=
  (location.radial_clocks _).trans (Prod.ext (FaceCone.radialClock_one location.2.val.1) rfl)

/-- A prepared query at every ray time reads the original actual affine reciprocal input. -/
theorem radial_prepare_point (location : saved.FanLocation point) (time : UnitParameter) :
    (location.radial time).prepare.point = Affine.line 0 (point - 0) time.val :=
  (location.radial time).prepare_point

end Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts.FanLocation
