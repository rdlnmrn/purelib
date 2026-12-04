module

public import Purelib.Examples.Geometry.GraphStrip.UpperEnvelope.Observation
public import Purelib.Geometry.Rational.Plane.Turn.Differential
public import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Projection
import Purelib.Tactic.Ring

/-! # Original Euclidean exterior turning of the upper-envelope region -/

namespace Purelib.Examples.Geometry.GraphStrip.UpperEnvelope.Euclidean

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Rational.Plane
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)

/-- A positively traversed slope on the original leftward rays has the Euclidean reciprocal norm. -/
@[expose] public def slopeKernel (slope : Rational) : Rational := (1 + slope ^ 2)⁻¹

/-- Along an actual leftward ray, the signed angular coefficient reads its original slope rate. -/
public theorem slope_turning (slope rate : Rational) :
    Turn.Differential.eta (⟨-1, -slope⟩ : Pair Rational 1) ⟨0, -rate⟩ =
      rate * slopeKernel slope := by
  dsimp only [Turn.Differential.eta, Pair.norm, slopeKernel]
  rw [Fraction.Field.div_eq_mul_inv_direct,
    show (-1 : Rational) * -rate - -slope * 0 = rate by ring1,
    show (-1 : Rational) * -1 + 1 * -slope * -slope = 1 + slope ^ 2 by ring1]

/-- The original parabolic arc runs from its right endpoint towards the actual bracket marker. -/
@[expose] public def parabolaClock (marker time : Rational) : Rational := 1 - (1 - marker) * time

/-- The Euclidean geodesic coefficient of the original directed parabolic arc from its actual tangent. -/
public def smoothCoefficient (marker time : Rational) : Rational :=
  Turn.Differential.eta (⟨-1, -(2 * parabolaClock marker time)⟩ : Pair Rational 1) ⟨0, 2 * (1 - marker)⟩

/-- The retained signed parabolic coefficient reads the actual normalized direction and its tangent. -/
public theorem smoothCoefficient_eta (marker time : Rational) :
    smoothCoefficient marker time =
      Turn.Differential.eta (⟨-1, -(2 * parabolaClock marker time)⟩ : Pair Rational 1) ⟨0, 2 * (1 - marker)⟩ := by
  unfold smoothCoefficient
  rfl

/-- Read the actual clockwise slope change of the original smooth parabolic direction. -/
public theorem smoothCoefficient_eq (marker time : Rational) :
    smoothCoefficient marker time = -(2 * (1 - marker)) * slopeKernel (2 * parabolaClock marker time) := by
  unfold smoothCoefficient
  rw [show (⟨0, 2 * (1 - marker)⟩ : Pair Rational 1) = ⟨0, -(-(2 * (1 - marker)))⟩ by
    apply Pair.ext
    · rfl
    · change 2 * (1 - marker) = -(-(2 * (1 - marker)))
      ring1]
  exact slope_turning _ _

/-- The first positively directed slope piece of the actual upper-right corner goes from zero to the marker slope. -/
@[expose] public def firstSlope (marker time : Rational) : Rational := 2 * marker * time

/-- The second positively directed slope piece continues from the same marker slope to two. -/
@[expose] public def lastSlope (marker time : Rational) : Rational := 2 * marker + 2 * (1 - marker) * time

/-- The upper-right corner's positive portion from the left axis to the marker ray. -/
@[expose] public def firstRate (marker time : Rational) : Rational :=
  2 * marker * slopeKernel (firstSlope marker time)

/-- The upper-right corner's positive portion from the marker ray to the original parabolic tangent. -/
@[expose] public def lastRate (marker time : Rational) : Rational :=
  2 * (1 - marker) * slopeKernel (lastSlope marker time)

/-- The actual original crossing is the reversed first positive slope path of the upper-right corner. -/
public theorem crossing_reverse (marker time : Rational) :
    cornerCoefficient marker time = -firstRate marker (1 - time) := by
  rw [cornerCoefficient_eq]
  dsimp only [firstRate, firstSlope, slopeKernel]
  rw [Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- The actual original smooth parabolic direction is the reversed last positive slope path. -/
public theorem smooth_reverse (marker time : Rational) :
    smoothCoefficient marker time = -lastRate marker (1 - time) := by
  rw [smoothCoefficient_eq]
  have clock : 2 * parabolaClock marker time = lastSlope marker (1 - time) := by
    dsimp only [parabolaClock, lastSlope]
    ring1
  rw [clock]
  dsimp only [lastRate]
  ring1

/-- The original Euclidean segment of rays keeps its prepared position and tangent. -/
private theorem segment_rate (first last : Canonical) (prepared : Prepared (Line.segment first last) 0 1)
    (time : Rational) :
    (prepared.turningCoefficient 1 time).re =
      (first.re * last.im - first.im * last.re) /
        ((first.re + time * (last.re - first.re)) ^ 2 + (first.im + time * (last.im - first.im)) ^ 2) := by
  let x := first.re + time * (last.re - first.re)
  let y := first.im + time * (last.im - first.im)
  rw [prepared.turningCoefficient_unit]
  have p := Line.segment_point first last time
  have v := Line.segment_tangent first last prepared.differential time
  have position : prepared.position 1 time = (⟨x, y⟩ : Pair Rational 1) :=
    Pair.ext (congrArg Canonical.re p) (congrArg Canonical.im p)
  have tangent : prepared.tangent 1 time = (⟨last.re - first.re, last.im - first.im⟩ : Pair Rational 1) :=
    Pair.ext ((congrArg Canonical.re v).trans (Canonical.sub_re _ _))
      ((congrArg Canonical.im v).trans (Canonical.sub_im _ _))
  change Turn.Differential.eta (prepared.position 1 time) (prepared.tangent 1 time) = _
  rw [position, tangent]
  dsimp only [Turn.Differential.eta, Pair.norm]
  exact congrArg₂ (fun numerator denominator : Rational => numerator / denominator)
    (by dsimp only [x, y]; ring1) (by dsimp only [x, y]; ring1)

/-- Each original axis corner uses the original directed neighboring unit rays. -/
public def axisCorner (index : Quadrant) : Prepared (diamondSide index) 0 1 :=
  Prepared.ofCurve (diamondSide index) 0 1

/-- Every positively oriented original axis corner reads the same retained Euclidean quarter kernel. -/
public theorem axisCorner_rate (index : Quadrant) (time : Rational) :
    ((axisCorner index).turningCoefficient 1 time).re = Diamond.QuarterPeriod.kernel 1 time := by
  let first := Quadrant.axis index
  let last := Quadrant.axis (Quadrant.next index)
  have original := segment_rate (⟨first.x, first.y⟩ : Canonical) ⟨last.x, last.y⟩ (axisCorner index) time
  refine original.trans ?_
  have firstNorm : first.x ^ 2 + first.y ^ 2 = 1 := (by
    calc
      _ = first.x * first.x + first.y * first.y := by ring1
      _ = _ := Quadrant.axis_radius index)
  have lastNorm : last.x ^ 2 + last.y ^ 2 = 1 := (by
    calc
      _ = last.x * last.x + last.y * last.y := by ring1
      _ = _ := Quadrant.axis_radius (Quadrant.next index))
  have orthogonal : first.x * last.x + first.y * last.y = 0 := by
    have cases : ∀ index : Quadrant, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 := by decide +kernel
    rcases cases index with rfl | rfl | rfl | rfl <;> decide +kernel
  have numerator : first.x * last.y - first.y * last.x = 1 := Quadrant.axis_determinant index
  change (first.x * last.y - first.y * last.x) /
    ((first.x + time * (last.x - first.x)) ^ 2 + (first.y + time * (last.y - first.y)) ^ 2) = _
  rw [numerator]
  have denominator :
      (first.x + time * (last.x - first.x)) ^ 2 + (first.y + time * (last.y - first.y)) ^ 2 =
        Diamond.QuarterPeriod.norm 1 time := by
    calc
      _ = (1 - time) ^ 2 * (first.x ^ 2 + first.y ^ 2) + time ^ 2 * (last.x ^ 2 + last.y ^ 2) +
        2 * (1 - time) * time * (first.x * last.x + first.y * last.y) := by ring1
      _ = _ := by
        rw [firstNorm, lastNorm, orthogonal]
        dsimp only [Diamond.QuarterPeriod.norm]
        ring1
  rw [denominator, Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.one_mul]
  rfl

/-- The original upper-right corner turns from the original upward wall ray into the original departing parabola. -/
public def rightCorner : Prepared (Line.segment (⟨0, 1⟩ : Canonical) (incoming 1)) 0 1 :=
  Prepared.ofCurve _ 0 1

/-- The exact raw rate of this actual full upper-right affine corner connector. -/
public theorem rightCorner_rate (time : Rational) :
    (rightCorner.turningCoefficient 1 time).re = 1 / (time ^ 2 + (1 - 3 * time) ^ 2) := by
  rw [segment_rate _ _ rightCorner]
  apply congrArg₂ (fun numerator denominator : Rational => numerator / denominator)
  · decide +kernel
  · dsimp only [incoming]
    ring1

/-- The first monotone clock traverses the original upper-right chord up to its exact left-axis intersection. -/
@[expose] public def rightQuarterClock (time : Rational) : Rational := time / (1 + 2 * time)

/-- The positive slope clock traverses the rest of the original upper-right chord. -/
@[expose] public def rightSlopeClock (slope : Rational) : Rational := 1 / (3 - slope)

/-- The original right-corner rate along a positive rational clock is its displayed rescaled reciprocal norm. -/
private theorem right_rate_scaled (v scale x y : Rational) (first : v * scale = x)
    (last : (1 - 3 * v) * scale = y) :
    (rightCorner.turningCoefficient 1 v).re * (scale ^ 2)⁻¹ = (x ^ 2 + y ^ 2)⁻¹ := by
  have norm : (v ^ 2 + (1 - 3 * v) ^ 2) * scale ^ 2 = x ^ 2 + y ^ 2 := by
    calc
      _ = (v * scale) ^ 2 + ((1 - 3 * v) * scale) ^ 2 := by ring1
      _ = _ := by rw [first, last]
  rw [rightCorner_rate, Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.one_mul,
    ← Fraction.Field.inv_mul_direct, norm]

/-- The genuine first portion of the original right corner has the Euclidean quarter rate under its own clock. -/
public theorem rightQuarter_rate {time : Rational} (inside : extent.Contains time) :
    (rightCorner.turningCoefficient 1 (rightQuarterClock time)).re * ((1 + 2 * time) ^ 2)⁻¹ =
      Diamond.QuarterPeriod.kernel 1 time := by
  let scale := 1 + 2 * time
  let value := rightQuarterClock time
  have positive : 0 < scale := Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide +kernel)
    (Arithmetic.mul_nonneg_direct (by decide +kernel) inside.1)
  have first : value * scale = time := Fraction.Field.div_mul_cancel_of_ne _ _ positive.ne'
  have last : (1 - 3 * value) * scale = 1 - time := by
    calc
      _ = scale - 3 * (value * scale) := by ring1
      _ = 1 - time := by rw [first]; dsimp only [scale]; ring1
  have rate := right_rate_scaled value scale time (1 - time) first last
  change _ = (Diamond.QuarterPeriod.norm 1 time)⁻¹
  refine rate.trans (congrArg (fun value : Rational => value⁻¹) ?_)
  dsimp only [Diamond.QuarterPeriod.norm]
  ring1

/-- The remaining positive portion of the original right corner has the signed rate of its genuine slope clock. -/
public theorem rightSlope_rate {slope : Rational} (upper : slope ≤ 2) :
    (rightCorner.turningCoefficient 1 (rightSlopeClock slope)).re * ((3 - slope) ^ 2)⁻¹ =
      slopeKernel slope := by
  let scale := 3 - slope
  let value := rightSlopeClock slope
  have positive : 0 < scale := Arithmetic.sub_pos_direct (upper.trans_lt (by decide +kernel))
  have first : value * scale = 1 := Fraction.Field.div_mul_cancel_of_ne _ _ positive.ne'
  have last : (1 - 3 * value) * scale = -slope := by
    calc
      _ = scale - 3 * (value * scale) := by ring1
      _ = -slope := by rw [first]; dsimp only [scale]; ring1
  have rate := right_rate_scaled value scale 1 (-slope) first last
  refine rate.trans (congrArg (fun value : Rational => value⁻¹) ?_)
  ring1

/-- The two increasing clocks share exactly the original left-axis cut of the same right corner. -/
public theorem rightClocks_endpoints :
    rightQuarterClock 0 = 0 ∧ rightQuarterClock 1 = 1 / 3 ∧
      rightSlopeClock 0 = 1 / 3 ∧ rightSlopeClock 2 = 1 := by
  unfold rightQuarterClock rightSlopeClock
  decide +kernel

end Purelib.Examples.Geometry.GraphStrip.UpperEnvelope.Euclidean
