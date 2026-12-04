module

public import Purelib.Data.Rat.Interval.Basic
import Purelib.Data.Rat.Interval.Arithmetic
public import Purelib.Data.Rat.Fraction.Order.Basic
public import Purelib.Data.Rat.Interval.Width
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Closed rational boxes in three coordinates -/

namespace Purelib.Geometry.Space

open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Bounds.Abs (abs_of_nonnegative abs_of_nonpositive)
open Purelib.Data.Rat.Interval (Bounds)
open Purelib.Data.Rat.Interval.Arithmetic (constant hull hull_contains_left hull_contains_right)

set_option genInjectivity false in
/-- A closed spatial box retains its three original rational coordinate intervals.

An interval can have zero width, so the same owner also represents a face of
a spatial box with its fixed coordinate retained.
-/
public structure Box where
  /-- The closed interval of the specified coordinate. -/
  axis : Fin 3 → Bounds

namespace Box

/-- A point is contained when each coordinate belongs to the original interval. -/
@[expose] public def Contains (box : Box) (point : Fin 3 → Rational) : Prop :=
  ∀ direction, (box.axis direction).Contains (point direction)

/-- A point is strictly interior when every coordinate is strictly between its endpoints. -/
@[expose] public def StrictContains (box : Box) (point : Fin 3 → Rational) : Prop :=
  ∀ direction, (box.axis direction).lower < point direction ∧ point direction < (box.axis direction).upper

/-- A box is proper when every coordinate interval has positive width. -/
@[expose] public def Proper (box : Box) : Prop :=
  ∀ direction, (box.axis direction).lower < (box.axis direction).upper

/-- Each interval of the inner box refines the corresponding original interval. -/
@[expose] public def Refines (inner outer : Box) : Prop :=
  ∀ direction, (inner.axis direction).Refines (outer.axis direction)

/-- Compose coordinatewise refinement through the retained intermediate box. -/
public theorem Refines.trans {inner middle outer : Box}
    (first : inner.Refines middle) (last : middle.Refines outer) : inner.Refines outer :=
  fun direction =>
    ⟨(last direction).1.trans (first direction).1, (first direction).2.trans (last direction).2⟩

/-- Transport an inner point to the original enclosing box. -/
public theorem Refines.contains {inner outer : Box} (refinement : inner.Refines outer)
    {point : Fin 3 → Rational} (inside : inner.Contains point) : outer.Contains point :=
  fun direction =>
    ⟨(refinement direction).1.trans (inside direction).1, (inside direction).2.trans (refinement direction).2⟩

/-- A strictly interior point also belongs to the closed box. -/
public theorem StrictContains.contains {box : Box} {point : Fin 3 → Rational}
    (inside : box.StrictContains point) : box.Contains point :=
  fun direction => ⟨(inside direction).1.le, (inside direction).2.le⟩

/-- The coordinate hull of two supplied points. -/
public def between (first last : Fin 3 → Rational) : Box :=
  ⟨fun coordinate => hull (constant (first coordinate)) (constant (last coordinate))⟩

/-- The coordinate hull contains its first original point. -/
public theorem between_contains_first (first last : Fin 3 → Rational) : (between first last).Contains first :=
  fun _ => hull_contains_left _ _ ⟨le_rfl, le_rfl⟩

/-- The coordinate hull contains its last original point. -/
public theorem between_contains_last (first last : Fin 3 → Rational) : (between first last).Contains last :=
  fun _ => hull_contains_right _ _ ⟨le_rfl, le_rfl⟩

/-- The coordinate hull lies in every original box containing both points. -/
public theorem between_refines {box : Box} {first last : Fin 3 → Rational}
    (firstInside : box.Contains first) (lastInside : box.Contains last) : (between first last).Refines box := by
  intro coordinate
  exact ⟨Basic.le_min (firstInside coordinate).1 (lastInside coordinate).1,
    Basic.max_le (firstInside coordinate).2 (lastInside coordinate).2⟩

/-- The hull's coordinate width is the absolute difference between the two original coordinates. -/
public theorem between_width (first last : Fin 3 → Rational) (coordinate : Fin 3) :
    ((between first last).axis coordinate).width = Fraction.abs (last coordinate - first coordinate) := by
  change max (first coordinate) (last coordinate) - min (first coordinate) (last coordinate) =
    Fraction.abs (last coordinate - first coordinate)
  rcases Basic.le_total (first coordinate) (last coordinate) with ordered | ordered
  · rw [Basic.max_eq_right ordered, Basic.min_eq_left ordered,
      abs_of_nonnegative (Arithmetic.sub_nonneg_direct ordered)]
  · have nonpositive := (Arithmetic.sub_le_sub_right_direct ordered (first coordinate)).trans_eq (sub_self _)
    rw [Basic.max_eq_left ordered, Basic.min_eq_right ordered, abs_of_nonpositive nonpositive]
    ring1

/-- Replace one original coordinate interval and retain the other intervals. -/
public def withAxis (box : Box) (direction : Fin 3) (interval : Bounds) : Box :=
  ⟨fun coordinate => if coordinate = direction then interval else box.axis coordinate⟩

/-- At the selected axis the replacement reads back the new interval. -/
public theorem withAxis_same (box : Box) (direction : Fin 3) (interval : Bounds) :
    (box.withAxis direction interval).axis direction = interval := ite_eq_left rfl

/-- An unselected axis reads back its original interval. -/
public theorem withAxis_other (box : Box) (direction coordinate : Fin 3) (interval : Bounds)
    (different : coordinate ≠ direction) :
    (box.withAxis direction interval).axis coordinate = box.axis coordinate := ite_eq_right different

/-- Choose the upper endpoint when `upper` is true and the lower endpoint otherwise. -/
public def endpoint (box : Box) (direction : Fin 3) (upper : Bool) : Rational :=
  if upper then (box.axis direction).upper else (box.axis direction).lower

/-- The lower clock is the original normal interval's lower endpoint. -/
public theorem endpoint_lower (box : Box) (direction : Fin 3) :
    box.endpoint direction false = (box.axis direction).lower := (rfl)

/-- The upper clock is the original normal interval's upper endpoint. -/
public theorem endpoint_upper (box : Box) (direction : Fin 3) :
    box.endpoint direction true = (box.axis direction).upper := (rfl)

/-- The chosen endpoint belongs to its original closed interval. -/
public theorem endpoint_contains (box : Box) (direction : Fin 3) (upper : Bool) :
    (box.axis direction).Contains (box.endpoint direction upper) := by
  cases upper
  · exact ⟨le_rfl, (box.axis direction).valid⟩
  · exact ⟨(box.axis direction).valid, le_rfl⟩

/-- Retain one original face by fixing its selected coordinate to the chosen endpoint. -/
public def face (box : Box) (direction : Fin 3) (upper : Bool) : Box :=
  box.withAxis direction (constant (box.endpoint direction upper))

/-- An original face consists of contained points with its selected coordinate fixed. -/
public theorem face_contains_iff (box : Box) (direction : Fin 3) (upper : Bool)
    (point : Fin 3 → Rational) :
    (box.face direction upper).Contains point ↔
      box.Contains point ∧ point direction = box.endpoint direction upper := by
  constructor
  · intro inside
    have selected := inside direction
    rw [face, withAxis_same] at selected
    have coordinate_eq : point direction = box.endpoint direction upper :=
      le_antisymm selected.2 selected.1
    refine ⟨?_, coordinate_eq⟩
    intro coordinate
    if same : coordinate = direction then
      subst coordinate
      rw [coordinate_eq]
      exact box.endpoint_contains direction upper
    else
      have other := inside coordinate
      rwa [face, withAxis_other _ _ _ _ same] at other
  · intro ⟨inside, coordinate_eq⟩ coordinate
    if same : coordinate = direction then
      subst coordinate
      rw [face, withAxis_same, coordinate_eq]
      exact ⟨le_rfl, le_rfl⟩
    else
      rw [face, withAxis_other _ _ _ _ same]
      exact inside coordinate

end Box

end Purelib.Geometry.Space
