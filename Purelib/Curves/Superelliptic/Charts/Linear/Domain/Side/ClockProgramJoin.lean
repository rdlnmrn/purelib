module

public import Purelib.Curves.Superelliptic.Charts.Linear.Domain.Side.ApexRestaging
import Purelib.Curves.Superelliptic.Charts.Linear.Domain.Side.Contact
import Purelib.Data.Gaussian.Basic
import Purelib.Polynomial.Dense.Gaussian.Basic

/-!
# Joining two original clock programs on a single fan face

The actual common reciprocal point determines whether the two original
clocks already coincide or a stationary apex slide joins their limits.
Both original source pieces are preserved in order.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts.ReciprocalSector.ClockProgram

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational.Box.Square
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} [Curve.Bounds curve] {degree : curve.polynomial.natDegree = 1}

/-- Concatenate two original sources and retain the zero pause if their common point is the apex. -/
def joinedSource (common : Canonical) (first last : UnitParameter → Canonical) : UnitParameter → Canonical :=
  if common = 0 then concatenateSource (concatenateSource first (fun _ => 0)) last
  else concatenateSource first last

/-- Joining preserves the exact first original input even when a stationary pause is inserted. -/
theorem joinedSource_zero (common : Canonical) (first last : UnitParameter → Canonical) :
    joinedSource common first last ⟨0, by decide, by decide⟩ = first ⟨0, by decide, by decide⟩ := by
  unfold joinedSource
  by_cases apex : common = 0
  · rewrite [ite_eq_left apex]
    exact (concatenateSource_zero _ _).trans (concatenateSource_zero _ _)
  · rewrite [ite_eq_right apex]
    exact concatenateSource_zero _ _

/-- Joining preserves the exact last original input even when a stationary pause is inserted. -/
theorem joinedSource_one (common : Canonical) (first last : UnitParameter → Canonical) :
    joinedSource common first last ⟨1, by decide, by decide⟩ = last ⟨1, by decide, by decide⟩ := by
  unfold joinedSource
  by_cases apex : common = 0
  · rewrite [ite_eq_left apex]
    exact concatenateSource_one _ _
  · rewrite [ite_eq_right apex]
    exact concatenateSource_one _ _

/-- Join two actual same-face programs at their identical original reciprocal endpoint.

The shared coordinate is a supplied value from the original path. At a
nonzero join its two retained native clock pairs coincide. At reciprocal
zero the required change in inner time is stationary at the same apex.
-/
def join (saved : LinearCharts curve degree) (side : Fin 4) (common : Canonical)
    {firstSource lastSource : UnitParameter → Canonical}
    (first : ClockProgram saved side firstSource) (last : ClockProgram saved side lastSource)
    (firstPoint : firstSource ⟨1, by decide, by decide⟩ = common)
    (lastPoint : lastSource ⟨0, by decide, by decide⟩ = common) :
    {result : ClockProgram saved side (joinedSource common firstSource lastSource) //
      result.1 ⟨0, by decide, by decide⟩ = first.1 ⟨0, by decide, by decide⟩ ∧
        result.1 ⟨1, by decide, by decide⟩ = last.1 ⟨1, by decide, by decide⟩} := by
  let zero : UnitParameter := ⟨0, by decide, by decide⟩
  let one : UnitParameter := ⟨1, by decide, by decide⟩
  let ending := first.1 one
  let starting := last.1 zero
  unfold joinedSource
  by_cases apex : common = 0
  · rewrite [ite_eq_left apex]
    let restaged := arriveAtApex saved side first (firstPoint.trans apex) starting.2
    have radial := radial_clock_of_apex saved side starting.1 starting.2
      ((last.2.property zero).trans (lastPoint.trans apex))
    have origin : starting = (zero, starting.2) := Prod.ext radial rfl
    have same : restaged.val.1 one = last.1 zero := restaged.property.2.trans origin.symm
    exact ⟨restaged.val.concatenate last same,
      (restaged.val.concatenate_zero last same).trans restaged.property.1, restaged.val.concatenate_one last same⟩
  · rewrite [ite_eq_right apex]
    let left : saved.FanLocation common := ⟨side, ⟨ending, (first.2.property one).trans firstPoint⟩⟩
    let right : saved.FanLocation common := ⟨side, ⟨starting, (last.2.property zero).trans lastPoint⟩⟩
    have same : first.1 one = last.1 zero := FanLocation.sameSide_clocks saved left right apex rfl
    exact ⟨first.concatenate last same, first.concatenate_zero last same, first.concatenate_one last same⟩

end Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts.ReciprocalSector.ClockProgram
