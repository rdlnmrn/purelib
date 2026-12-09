module
public import Purelib.Geometry.Rational.Box.Refinement

import Purelib.Data.Gaussian.Basic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Basic
public import Mathlib.Order.Basic

public section

/-!
# Intersections of finitely cleared boxes

A supplied common subbox certifies nonemptiness.  The four intersection sides
are selected from the original sides, so their boundary clearance is at least
the smaller original clearance; no new boundary scan is needed.
-/

namespace Purelib.Geometry.Rational.Box.Intersection

open Purelib
open Purelib.Geometry
open Purelib.Data.Rat

section Boxes.Box

/-- Form the coordinate intersection from its two ordered endpoint pairs. -/
@[expose] def ofBounds (first second : Rational.Box)
    (x : max first.xLower second.xLower ≤ min first.xUpper second.xUpper)
    (y : max first.yLower second.yLower ≤ min first.yUpper second.yUpper) : Rational.Box :=
  ⟨max first.xLower second.xLower, min first.xUpper second.xUpper,
    max first.yLower second.yLower, min first.yUpper second.yUpper, x, y⟩

private theorem ofBounds_refines {a b : Rational.Box}
    (x : max a.xLower b.xLower ≤ min a.xUpper b.xUpper)
    (y : max a.yLower b.yLower ≤ min a.yUpper b.yUpper) :
    (ofBounds a b x y).Refines a ∧ (ofBounds a b x y).Refines b :=
  ⟨⟨Fraction.Order.Basic.le_max_left _ _, Fraction.Order.Basic.min_le_left _ _,
    Fraction.Order.Basic.le_max_left _ _, Fraction.Order.Basic.min_le_left _ _⟩,
    ⟨Fraction.Order.Basic.le_max_right _ _, Fraction.Order.Basic.min_le_right _ _,
      Fraction.Order.Basic.le_max_right _ _, Fraction.Order.Basic.min_le_right _ _⟩⟩

/-- Strict overlap in both coordinates, decidable by comparing four rational bounds. -/
@[expose] def Overlap (first second : Rational.Box) : Prop :=
  max first.xLower second.xLower < min first.xUpper second.xUpper ∧
    max first.yLower second.yLower < min first.yUpper second.yUpper

instance (first second : Rational.Box) : Decidable (Overlap first second) := by unfold Overlap; infer_instance

/-- A proper coordinate intersection from strict overlap alone. -/
@[expose] def overlapBox {first second : Rational.Box} (h : Overlap first second) : Rational.Box :=
  ofBounds first second h.1.le h.2.le

/-- The proper coordinate intersection refines each of its input rectangles. -/
theorem overlapBox_refines {a b : Rational.Box} (h : Overlap a b) :
    (overlapBox h).Refines a ∧ (overlapBox h).Refines b :=
  ofBounds_refines h.1.le h.2.le

/-- Every point in both open interiors certifies strict overlap of the two boxes. -/
theorem overlap_of_inside {a b : Rational.Box} {z : Data.Gaussian.Basic.Canonical}
    (left : a.StrictContains z) (right : b.StrictContains z) : Overlap a b :=
  ⟨(Fraction.Order.Basic.max_lt left.1 right.1).trans (Fraction.Order.Basic.lt_min left.2.1 right.2.1),
    (Fraction.Order.Basic.max_lt left.2.2.1 right.2.2.1).trans (Fraction.Order.Basic.lt_min left.2.2.2 right.2.2.2)⟩

/-- A common strict interior point lies in the open coordinate intersection. -/
theorem inside_overlapBox {a b : Rational.Box} (h : Overlap a b) {z : Data.Gaussian.Basic.Canonical}
    (left : a.StrictContains z) (right : b.StrictContains z) : (overlapBox h).StrictContains z :=
  ⟨Fraction.Order.Basic.max_lt left.1 right.1, Fraction.Order.Basic.lt_min left.2.1 right.2.1,
    Fraction.Order.Basic.max_lt left.2.2.1 right.2.2.1, Fraction.Order.Basic.lt_min left.2.2.2 right.2.2.2⟩

/-- Intersect box coordinates using a retained common subbox.

Each lower endpoint is the maximum of the two original lower endpoints; each
upper endpoint is their minimum. The supplied refinement witnesses and original
common-box ordering certify the selected endpoint order. -/
@[expose] def intersection (first second common : Rational.Box)
    (inFirst : common.Refines first) (inSecond : common.Refines second) : Rational.Box :=
  ofBounds first second ((Fraction.Order.Basic.max_le inFirst.1 inSecond.1).trans
    (common.x_valid.trans (Fraction.Order.Basic.le_min inFirst.2.1 inSecond.2.1)))
    ((Fraction.Order.Basic.max_le inFirst.2.2.1 inSecond.2.2.1).trans
      (common.y_valid.trans (Fraction.Order.Basic.le_min inFirst.2.2.2 inSecond.2.2.2)))

variable {first second common : Purelib.Geometry.Rational.Box} {inFirst : common.Refines first}
  {inSecond : common.Refines second}

/-- The certified coordinate intersection refines its first input box. -/
theorem intersection_refines_first : (intersection first second common inFirst inSecond).Refines first :=
  let box := intersection first second common inFirst inSecond
  (ofBounds_refines (a := first) (b := second) box.x_valid box.y_valid).1

/-- The certified coordinate intersection refines its second input box. -/
theorem intersection_refines_second : (intersection first second common inFirst inSecond).Refines second :=
  let box := intersection first second common inFirst inSecond
  (ofBounds_refines (a := first) (b := second) box.x_valid box.y_valid).2

/-- A box strictly inside both inputs is strictly inside their certified intersection.

Each selected lower endpoint retains one original strict lower bound. Both
original strict upper bounds bound the selected minimum, preserving the exact
common box and its two refinement witnesses. -/
theorem strictInterior_intersection (strictFirst : common.StrictInterior first)
    (strictSecond : common.StrictInterior second) :
    common.StrictInterior (intersection first second common inFirst inSecond) :=
  ⟨Fraction.Order.Basic.max_lt strictFirst.left strictSecond.left,
    Fraction.Order.Basic.lt_min strictFirst.right strictSecond.right,
    Fraction.Order.Basic.max_lt strictFirst.bottom strictSecond.bottom,
    Fraction.Order.Basic.lt_min strictFirst.top strictSecond.top⟩

/-- A common strictly interior box certifies positive intersection width and height.

The common box retains its weak endpoint ordering. Its strict lower and upper
intersection bounds compose through that ordering to prove both strict side
comparisons. -/
theorem intersection_proper (strictFirst : common.StrictInterior first)
    (strictSecond : common.StrictInterior second) :
    (intersection first second common inFirst inSecond).Proper := by
  have strict := strictInterior_intersection (inFirst := inFirst) (inSecond := inSecond) strictFirst strictSecond
  exact ⟨(strict.left.trans_le common.x_valid).trans strict.right,
    (strict.bottom.trans_le common.y_valid).trans strict.top⟩
end Boxes.Box

end Purelib.Geometry.Rational.Box.Intersection

end
