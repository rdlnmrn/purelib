module

public import Purelib.Geometry.Space.Box.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Coordinate clearance inside a rational box -/

namespace Purelib.Geometry.Space.Box

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order

/-- The available rational half-width on a single axis about the original point. -/
@[expose] public def axisClearance (outer : Box) (point : Fin 3 → Rational) (axis : Fin 3) : Rational :=
  min (point axis - (outer.axis axis).lower) ((outer.axis axis).upper - point axis)

/-- The minimum of a value over the three original axes. -/
private def axisMinimum (value : Fin 3 → Rational) : Rational :=
  min (value 0) (min (value 1) (value 2))

/-- The minimum lies below any original axis reading. -/
private theorem axisMinimum_le (value : Fin 3 → Rational) (axis : Fin 3) :
    axisMinimum value ≤ value axis := by
  have axes : ∀ axis : Fin 3, axis = 0 ∨ axis = 1 ∨ axis = 2 := by decide +kernel
  rcases axes axis with rfl | rfl | rfl
  · exact Basic.min_le_left _ _
  · exact (Basic.min_le_right _ _).trans (Basic.min_le_left _ _)
  · exact (Basic.min_le_right _ _).trans (Basic.min_le_right _ _)

/-- A common lower bound on all three axes also bounds the minimum. -/
private theorem le_axisMinimum {value : Fin 3 → Rational} {bound : Rational}
    (paid : ∀ axis, bound ≤ value axis) : bound ≤ axisMinimum value :=
  Basic.le_min (paid 0) (Basic.le_min (paid 1) (paid 2))

/-- The common available half-width around the original point. -/
public def clearance (outer : Box) (point : Fin 3 → Rational) : Rational :=
  axisMinimum (axisClearance outer point)

/-- The common half-width fits the original box on each coordinate. -/
public theorem clearance_le_axisClearance (outer : Box) (point : Fin 3 → Rational) (axis : Fin 3) :
    clearance outer point ≤ axisClearance outer point axis :=
  axisMinimum_le (axisClearance outer point) axis

/-- Every strictly interior point supplies positive room for all three axes. -/
public theorem clearance_pos {outer : Box} {point : Fin 3 → Rational} (inside : outer.StrictContains point) :
    0 < clearance outer point := by
  have axisPositive (axis : Fin 3) : 0 < axisClearance outer point axis :=
    Basic.lt_min (Arithmetic.sub_pos_direct (inside axis).1) (Arithmetic.sub_pos_direct (inside axis).2)
  exact Basic.lt_min (axisPositive 0) (Basic.lt_min (axisPositive 1) (axisPositive 2))

/-- A bound on the room along all original axes pays the common clearance. -/
public theorem le_clearance {box : Box} {point : Fin 3 → Rational} {gap : Rational}
    (paid : ∀ axis, gap ≤ box.axisClearance point axis) : gap ≤ box.clearance point :=
  le_axisMinimum paid

/-- The smallest exact gap between an inner box endpoint and the corresponding outer endpoint. -/
public def refinementClearance (inner outer : Box) : Rational :=
  axisMinimum fun axis => min ((inner.axis axis).lower - (outer.axis axis).lower)
    ((outer.axis axis).upper - (inner.axis axis).upper)

/-- Box containment makes the exact common endpoint gap nonnegative. -/
public theorem refinementClearance_nonneg {inner outer : Box} (inside : inner.Refines outer) :
    0 ≤ inner.refinementClearance outer :=
  le_axisMinimum fun axis => Basic.le_min
    (Arithmetic.sub_nonneg_direct (inside axis).1) (Arithmetic.sub_nonneg_direct (inside axis).2)

/-- The endpoint gap is the exact largest uniform clearance for all points in the inner box.

The lower and upper coordinate endpoints each belong to the inner box.
Any purported common point clearance must pay both at each original axis.
-/
public theorem le_refinementClearance_iff {inner outer : Box} {gap : Rational} :
    gap ≤ inner.refinementClearance outer ↔
      ∀ point, inner.Contains point → gap ≤ outer.clearance point := by
  constructor
  · intro paid point inside
    apply le_clearance
    intro axis
    have endpoint := paid.trans (axisMinimum_le (fun coordinate =>
      min ((inner.axis coordinate).lower - (outer.axis coordinate).lower)
        ((outer.axis coordinate).upper - (inner.axis coordinate).upper)) axis)
    exact Basic.le_min
      ((endpoint.trans (Basic.min_le_left _ _)).trans
        (Arithmetic.sub_le_sub_right_direct (inside axis).1 _))
      ((endpoint.trans (Basic.min_le_right _ _)).trans
        (Arithmetic.sub_le_sub_left_direct (inside axis).2 _))
  · intro uniform
    apply le_axisMinimum
    intro axis
    let lower := fun coordinate => (inner.axis coordinate).lower
    let upper := fun coordinate => (inner.axis coordinate).upper
    have lowerInside : inner.Contains lower := fun coordinate => ⟨le_rfl, (inner.axis coordinate).valid⟩
    have upperInside : inner.Contains upper := fun coordinate => ⟨(inner.axis coordinate).valid, le_rfl⟩
    exact Basic.le_min
      (((uniform lower lowerInside).trans (outer.clearance_le_axisClearance lower axis)).trans
        (Basic.min_le_left _ _))
      (((uniform upper upperInside).trans (outer.clearance_le_axisClearance upper axis)).trans
        (Basic.min_le_right _ _))

/-- Read the smallest of the three actual outer half-widths. -/
public def smallestHalfWidth (box : Box) : Rational :=
  axisMinimum (fun axis => (box.axis axis).width / 2)

/-- The common half-width is bounded by the corresponding original interval. -/
public theorem smallestHalfWidth_le (box : Box) (axis : Fin 3) :
    box.smallestHalfWidth ≤ (box.axis axis).width / 2 :=
  axisMinimum_le _ axis

/-- Every coordinate displacement within the available common clearance stays in the box. -/
public theorem contains_of_coordinate_gap {box : Box} {center other : Fin 3 → Rational} {gap : Rational}
    (paid : gap ≤ box.clearance center) (close : ∀ axis, Fraction.abs (other axis - center axis) ≤ gap) :
    box.Contains other := by
  intro axis
  have room := paid.trans (box.clearance_le_axisClearance center axis)
  have after := (Basic.le_max_left (other axis - center axis) (-(other axis - center axis))).trans (close axis)
  have before := (Basic.le_max_right (other axis - center axis) (-(other axis - center axis))).trans (close axis)
  have least : -gap ≤ other axis - center axis := by
    have flipped := Arithmetic.neg_le_neg_direct before
    rw [neg_neg] at flipped
    exact flipped
  have lower : (box.axis axis).lower ≤ center axis - gap := by
    have lowGap : gap ≤ center axis - (box.axis axis).lower := room.trans (Basic.min_le_left _ _)
    calc
      _ = center axis - (center axis - (box.axis axis).lower) := by ring1
      _ ≤ center axis - gap := Arithmetic.sub_le_sub_left_direct lowGap (center axis)
  have upper : center axis + gap ≤ (box.axis axis).upper := by
    have highGap : gap ≤ (box.axis axis).upper - center axis := room.trans (Basic.min_le_right _ _)
    calc
      _ ≤ center axis + ((box.axis axis).upper - center axis) := Arithmetic.add_le_add_direct le_rfl highGap
      _ = _ := by ring1
  constructor
  · calc
      _ ≤ center axis - gap := lower
      _ = center axis + -gap := by ring1
      _ ≤ center axis + (other axis - center axis) := Arithmetic.add_le_add_direct le_rfl least
      _ = _ := by ring1
  · calc
      _ = center axis + (other axis - center axis) := by ring1
      _ ≤ center axis + gap := Arithmetic.add_le_add_direct le_rfl after
      _ ≤ _ := upper

end Purelib.Geometry.Space.Box
