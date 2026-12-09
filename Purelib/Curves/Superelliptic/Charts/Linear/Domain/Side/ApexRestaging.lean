module

public import Purelib.Curves.Superelliptic.Charts.Linear.Domain.Side.ClockPath
public import Purelib.Curves.Superelliptic.Charts.Linear.FaceCone.ChartPath.ClockConcatenation
import Purelib.Curves.Superelliptic.Charts.Linear.FaceCone.ChartPath.Affine
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Scale
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Rational.Affine.ReciprocalRadial
import Purelib.Geometry.Rational.Box.Square.Reciprocal
import Purelib.Polynomial.Dense.Gaussian.Basic

/-!
# Stationary restaging of an original fan path at the reciprocal apex

The actual limit clock of the original affine restriction is the joining
clock. A second, stationary restriction changes the inner clock while
retaining zero radial time, so it can start or finish at an original
signed radial contact without changing the reciprocal point.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts.ReciprocalSector

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_pos normSq_zero)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Box.Square
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} [Curve.Bounds curve] {degree : curve.polynomial.natDegree = 1}

/-- The true reciprocal point is zero only at a zero radial clock of its original fan face. -/
theorem radial_clock_of_apex (saved : LinearCharts curve degree) (side : Fin 4) (outer inner : UnitParameter)
    (atApex : saved.fanPoint side outer inner = 0) : outer = ⟨0, by decide, by decide⟩ := by
  let boundary := Affine.ReciprocalRadial.source (corner saved.radius (Box.Square.edge side).finish)
    (corner saved.radius (Box.Square.edge side).start) inner.val
  have bounded : 0 < normSq boundary :=
    (pow_pos_direct saved.radius_positive 2).trans_le
      (fanSource_norm_bounds saved.radius saved.radius_positive side inner.val inner.property).1
  have boundaryNonzero : boundary ≠ 0 := fun vanishes =>
    bounded.2 ((congrArg normSq vanishes).trans normSq_zero).le
  have inversePositive : 0 < normSq boundary⁻¹ := normSq_pos (Canonical.inv_ne_zero boundaryNonzero)
  apply Subtype.ext
  by_cases zero : outer.val = 0
  · exact zero
  · have radialPositive : 0 < outer.val :=
      ⟨outer.property.1, fun h => zero (Fraction.Order.Basic.le_antisymm _ _ h outer.property.1)⟩
    have squared := congrArg normSq atApex
    change normSq (Gaussian.Scale.scale outer.val boundary⁻¹) = normSq 0 at squared
    rewrite [Gaussian.Scale.normSq_scale, normSq_zero] at squared
    exact ((mul_pos_direct (pow_pos_direct radialPositive 2) inversePositive).ne' squared).elim

/-- An original fan program with its native slope and its exact supplied reciprocal reading. -/
abbrev ClockProgram (saved : LinearCharts curve degree) (side : Fin 4) (source : UnitParameter → Canonical) :=
  (clocks : UnitParameter → UnitParameter × UnitParameter) ×
    {_bound : ChartPath.ClockBounds clocks //
      ∀ time, saved.fanPoint side (clocks time).1 (clocks time).2 = source time}

namespace ClockProgram

variable {saved : LinearCharts curve degree} {side : Fin 4}
  {firstSource lastSource : UnitParameter → Canonical}

/-- Both original source pieces are read at their corresponding concatenated unit time. -/
def concatenateSource (first last : UnitParameter → Canonical) (time : UnitParameter) : Canonical :=
  (ChartPath.concatenateTime time).elim first last

/-- Read the exact first original input of a physical concatenation. -/
theorem concatenateSource_zero (first last : UnitParameter → Canonical) :
    concatenateSource first last ⟨0, by decide, by decide⟩ = first ⟨0, by decide, by decide⟩ := by
  unfold concatenateSource
  rewrite [ChartPath.concatenateTime_zero]
  rfl

/-- Read the exact last original input of a physical concatenation. -/
theorem concatenateSource_one (first last : UnitParameter → Canonical) :
    concatenateSource first last ⟨1, by decide, by decide⟩ = last ⟨1, by decide, by decide⟩ := by
  unfold concatenateSource
  rewrite [ChartPath.concatenateTime_one]
  rfl

/-- Concatenate the actual two native programs and preserve both original source readings. -/
def concatenate (first : ClockProgram saved side firstSource) (last : ClockProgram saved side lastSource)
    (common : first.1 ⟨1, by decide, by decide⟩ = last.1 ⟨0, by decide, by decide⟩) :
    ClockProgram saved side (concatenateSource firstSource lastSource) := by
  refine ⟨ChartPath.concatenateClocks first.1 last.1, ⟨first.2.val.concatenate last.2.val common, fun time => ?_⟩⟩
  unfold concatenateSource
  rewrite [ChartPath.concatenateClocks_read]
  cases ChartPath.concatenateTime time with
  | inl native => exact first.2.property native
  | inr native => exact last.2.property native

/-- The same original starting clock survives concatenation. -/
theorem concatenate_zero (first : ClockProgram saved side firstSource) (last : ClockProgram saved side lastSource)
    (common : first.1 ⟨1, by decide, by decide⟩ = last.1 ⟨0, by decide, by decide⟩) :
    (first.concatenate last common).1 ⟨0, by decide, by decide⟩ = first.1 ⟨0, by decide, by decide⟩ :=
  ChartPath.concatenateClocks_zero _ _

/-- The same original finishing clock survives concatenation. -/
theorem concatenate_one (first : ClockProgram saved side firstSource) (last : ClockProgram saved side lastSource)
    (common : first.1 ⟨1, by decide, by decide⟩ = last.1 ⟨0, by decide, by decide⟩) :
    (first.concatenate last common).1 ⟨1, by decide, by decide⟩ = last.1 ⟨1, by decide, by decide⟩ :=
  ChartPath.concatenateClocks_one _ _

end ClockProgram

/-- The actual fan clocks can change their inner coordinate while staying at reciprocal zero. -/
def slideApex (saved : LinearCharts curve degree) (side : Fin 4) (first last : UnitParameter) :
    ClockProgram saved side (fun _ => 0) := by
  let zero : UnitParameter := ⟨0, by decide, by decide⟩
  let clocks := fun time => (zero, ContactSlide.interpolate first last time)
  refine ⟨clocks, ⟨⟨1, by decide, fun earlier later => ?_⟩, fun time => saved.fan_apex side (clocks time).2⟩⟩
  have nonnegative : 0 ≤ 1 * Fraction.abs (earlier.val - later.val) :=
    (Fraction.Field.one_mul _).symm ▸ abs_nonneg_direct _
  exact ⟨(by decide : Fraction.abs (0 - 0) = 0).trans_le nonnegative,
    (ContactSlide.interpolate_abs_sub_le first last earlier later).trans_eq (Fraction.Field.one_mul _).symm⟩

/-- The stationary restriction starts at the actual supplied inner clock. -/
theorem slideApex_zero (saved : LinearCharts curve degree) (side : Fin 4) (first last : UnitParameter) :
    (slideApex saved side first last).1 ⟨0, by decide, by decide⟩ = (⟨0, by decide, by decide⟩, first) :=
  Prod.ext rfl (ContactSlide.interpolate_zero first last)

/-- The stationary restriction finishes at the actual supplied inner clock. -/
theorem slideApex_one (saved : LinearCharts curve degree) (side : Fin 4) (first last : UnitParameter) :
    (slideApex saved side first last).1 ⟨1, by decide, by decide⟩ = (⟨0, by decide, by decide⟩, last) :=
  Prod.ext rfl (ContactSlide.interpolate_one first last)

/-- A path arriving at the apex can reach an actual chosen inner clock with a stationary final restriction. -/
def arriveAtApex (saved : LinearCharts curve degree) (side : Fin 4) {source : UnitParameter → Canonical}
    (path : ClockProgram saved side source) (atApex : source ⟨1, by decide, by decide⟩ = 0) (inner : UnitParameter) :
    {result : ClockProgram saved side (ClockProgram.concatenateSource source fun _ => 0) //
      result.1 ⟨0, by decide, by decide⟩ = path.1 ⟨0, by decide, by decide⟩ ∧
        result.1 ⟨1, by decide, by decide⟩ = (⟨0, by decide, by decide⟩, inner)} := by
  let finish : UnitParameter := ⟨1, by decide, by decide⟩
  let limit := path.1 finish
  let stationary := slideApex saved side limit.2 inner
  have radial := radial_clock_of_apex saved side limit.1 limit.2 ((path.2.property finish).trans atApex)
  have endpoint : limit = (⟨0, by decide, by decide⟩, limit.2) := Prod.ext radial rfl
  have equal : path.1 finish = stationary.1 ⟨0, by decide, by decide⟩ :=
    endpoint.trans (slideApex_zero saved side limit.2 inner).symm
  exact ⟨path.concatenate stationary equal, path.concatenate_zero stationary equal,
    (path.concatenate_one stationary equal).trans (slideApex_one saved side limit.2 inner)⟩

/-- A path departing from the apex can start with an actual chosen inner clock and preserve its limit. -/
def departFromApex (saved : LinearCharts curve degree) (side : Fin 4) {source : UnitParameter → Canonical}
    (path : ClockProgram saved side source) (atApex : source ⟨0, by decide, by decide⟩ = 0) (inner : UnitParameter) :
    {result : ClockProgram saved side (ClockProgram.concatenateSource (fun _ => 0) source) //
      result.1 ⟨0, by decide, by decide⟩ = (⟨0, by decide, by decide⟩, inner) ∧
        result.1 ⟨1, by decide, by decide⟩ = path.1 ⟨1, by decide, by decide⟩} := by
  let start : UnitParameter := ⟨0, by decide, by decide⟩
  let limit := path.1 start
  let stationary := slideApex saved side inner limit.2
  have radial := radial_clock_of_apex saved side limit.1 limit.2 ((path.2.property start).trans atApex)
  have endpoint : limit = (⟨0, by decide, by decide⟩, limit.2) := Prod.ext radial rfl
  have equal : stationary.1 ⟨1, by decide, by decide⟩ = path.1 start :=
    (slideApex_one saved side inner limit.2).trans endpoint.symm
  exact ⟨stationary.concatenate path equal,
    (stationary.concatenate_zero path equal).trans (slideApex_zero saved side inner limit.2),
    stationary.concatenate_one path equal⟩

end Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts.ReciprocalSector
