module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # The native tangent floor of the actual graph-strip sides -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Side

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Geometry.Rational
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)

variable {strip : GraphStrip} {side : Index}

/-- A native side's original tangent has a uniform positive squared floor.

A horizontal side uses the horizontal width. A vertical side uses its
original endpoint fibre height, which is constant over the side clock.
-/
public def tangentSquaredFloor (strip : GraphStrip) (side : Index) : Rational :=
  if side = 0 ∨ side = 2 then (strip.horizontal.upper - strip.horizontal.lower) ^ 2
  else (strip.upperAt (parameter strip side 0).x - strip.lowerAt (parameter strip side 0).x) ^ 2

/-- The original strip's width and endpoint fibre heights make every native tangent floor positive. -/
public theorem tangentSquaredFloor_pos (regular : strip.Regular)
    (proper : strip.horizontal.lower < strip.horizontal.upper) (side : Index) :
    0 < tangentSquaredFloor strip side := by
  unfold tangentSquaredFloor
  split
  · exact Arithmetic.pow_pos_direct (Arithmetic.sub_pos_direct proper) 2
  · exact Arithmetic.pow_pos_direct (height_pos regular side 0 (Basic.le_refl _) (by decide +kernel)) 2

/-- A vertical native clock retains its original abscissa. -/
private theorem verticalX (strip : GraphStrip) (side : Index)
    (vertical : (Corners.sideFinish strip.box side).re = (Corners.sideStart strip.box side).re)
    (time : Rational) :
    (parameter strip side time).x = (parameter strip side 0).x := by
  have read (tag : Rational) := congrArg Canonical.re (parameter_eq strip side tag)
  have first (tag : Rational) :
      (parameter strip side tag).x = (Corners.sideStart strip.box side).re := by
    have point := read tag
    change (parameter strip side tag).x = _ at point
    rw [point]
    dsimp only [Affine.line, Purelib.Data.Gaussian.Basic.add_re, Purelib.Data.Gaussian.Basic.mul_re,
      Purelib.Data.Gaussian.Basic.sub_re]
    rw [Purelib.Data.Gaussian.Cast.ofCoordinate_re, Purelib.Data.Gaussian.Cast.ofCoordinate_im, vertical]
    ring1
  exact (first time).trans (first 0).symm

/-- The floor pays the squared norm of the same original native tangent at each clock tag. -/
public theorem tangentSquaredFloor_le (native : Side strip side)
    (regular : strip.Regular) (expressions : RationalMap.Expressions strip.forward)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    let direction := native.differential.tangent time
    tangentSquaredFloor strip side ≤ direction.re ^ 2 + direction.im ^ 2 := by
  let direction := native.differential.tangent time
  change tangentSquaredFloor strip side ≤ direction.re ^ 2 + direction.im ^ 2
  have reading := native.tangent_components regular expressions time lower upper
  have indices : ∀ index : Index, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 := by decide +kernel
  have rightAdd (first last : Rational) : first ^ 2 ≤ first ^ 2 + last ^ 2 :=
    (show first ^ 2 = first ^ 2 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl _) (Arithmetic.sq_nonneg_direct _))
  rcases indices side with rfl | rfl | rfl | rfl
  · rw [tangentSquaredFloor, ite_eq_left (Or.inl rfl), ← reading]
    exact rightAdd _ _
  · change (strip.upperAt (parameter strip 1 0).x - strip.lowerAt (parameter strip 1 0).x) ^ 2 ≤ _
    have fixed := verticalX strip 1 rfl time
    change direction.re = 0 ∧
      direction.im = strip.upperAt (parameter strip 1 time).x - strip.lowerAt (parameter strip 1 time).x at reading
    rw [fixed] at reading
    rw [← reading.2, reading.1]
    exact (show direction.im ^ 2 = 0 ^ 2 + direction.im ^ 2 by ring1).le
  · rw [tangentSquaredFloor, ite_eq_left (Or.inr rfl)]
    have width : (strip.horizontal.upper - strip.horizontal.lower) ^ 2 = direction.re ^ 2 := by
      change direction.re = strip.horizontal.lower - strip.horizontal.upper at reading
      rw [reading]
      ring1
    rw [width]
    exact rightAdd _ _
  · have fixed := verticalX strip 3 rfl time
    change direction.re = 0 ∧
      direction.im = -(strip.upperAt (parameter strip 3 time).x - strip.lowerAt (parameter strip 3 time).x) at reading
    rw [fixed] at reading
    let height := strip.upperAt (parameter strip 3 0).x - strip.lowerAt (parameter strip 3 0).x
    change height ^ 2 ≤ direction.re ^ 2 + direction.im ^ 2
    rw [reading.1, reading.2]
    change height ^ 2 ≤ 0 ^ 2 + (-height) ^ 2
    exact (show height ^ 2 = 0 ^ 2 + (-height) ^ 2 by ring1).le

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Side
