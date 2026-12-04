module

public import Purelib.Geometry.Rational.Plane.Turn.Differential.Chord
public import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
public import Purelib.RationalFunctions.Curve.Turning
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Segment.Directions
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Segment.HalfPlane
import Purelib.Integration.Partition.Interval.Reading
-- The original tagged reading adopts the existing actual chord kernel.
import Purelib.Tactic.Ring

/-! # The exact rational curve underlying an observed affine ray chord -/

namespace Purelib.Geometry.Rational.Plane.Turn.Differential

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)
open Purelib.Integration.Partition renaming Interval → Cell
open Path.Winding (Comparison)

variable (first last : Pair Rational 1)

/-- The original affine chord curve retains both exact input rays as its actual endpoints. -/
@[expose] public def chordCurve : RationalCurve := Line.segment ⟨first.re, first.im⟩ ⟨last.re, last.im⟩

/-- The same original unit curve has an everywhere defined unit denominator. -/
public theorem chordCurve_defined (time : Rational) : (chordCurve first last).denominatorAt time ≠ 0 :=
  Line.segment_defined _ _ time

variable (saved : Prepared (chordCurve first last) 0 1)

/-- A supplied exact unit preparation reads the same genuine affine chord and its original constant jet. -/
public theorem chordCurve_coefficient (time : Rational) :
    saved.turningCoefficient 1 time =
      (⟨eta (chordPoint first last time) (chordIncrement first last), 0⟩ : Canonical) := by
  have position : saved.position 1 time = chordPoint first last time := by
    dsimp only [Prepared.position, chordCurve]
    rw [Line.segment_point]
    rfl
  have tangent : saved.tangent 1 time = chordIncrement first last := by
    dsimp only [Prepared.tangent]
    have actual := Line.segment_tangent ⟨first.re, first.im⟩ ⟨last.re, last.im⟩ saved.differential time
    exact congrArg (fun tag : Canonical => (⟨tag.re, tag.im⟩ : Pair Rational 1)) actual
  dsimp only [Prepared.turningCoefficient]
  rw [show (0 : Rational) + (1 - 0) * time = time by ring1, position, tangent]
  apply Purelib.Data.Gaussian.Basic.ext
  · change (1 - 0) * eta (chordPoint first last time) (chordIncrement first last) = _
    ring1
  · rfl

/-- The chord quadrature reads the actual same signed unit-curve coefficient on its original tags. -/
public theorem chordReading_eq_curve (clock : Quadrature) :
    chordReading first last clock = Cell.taggedReading clock.cells fun time =>
      (saved.turningCoefficient 1 time).re := by
  unfold chordReading
  apply Cell.taggedReading_congr
  intro cell _
  rw [chordCurve_coefficient first last saved cell.start]

/-- The denominator-cleared original prepared curve reads the same polynomial affine ray path. -/
public theorem chordCurve_edge_value (time : Rational) :
    Path.value saved.edge 1 time = Path.value (Comparison.raySegment first last) 1 time := by
  rw [Comparison.raySegment_value]
  have real := Line.segment_edge_real ⟨first.re, first.im⟩ ⟨last.re, last.im⟩ saved time
  have imaginary := Line.segment_edge_imaginary ⟨first.re, first.im⟩ ⟨last.re, last.im⟩ saved time
  exact congrArg₂ (fun x y : Rational => (⟨x, y⟩ : Pair Rational 1)) real imaginary

end Purelib.Geometry.Rational.Plane.Turn.Differential
