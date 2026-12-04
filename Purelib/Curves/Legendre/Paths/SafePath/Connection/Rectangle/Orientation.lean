module

public import Purelib.Curves.Legendre.Paths.SafePath.Connection.Rectangle
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Scale
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Coordinate directions on the original cleared rectangle -/

public section

namespace Purelib.Curves.Legendre.Paths.SafePath.Connection.Rectangle

open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Scale (scale)
open Purelib.Data.Rat.Fraction
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Geometry.Rational

set_option genInjectivity false in
/-- The two traversal signs for a monotone route on the original rectangle. -/
structure Orientation where
  /-- Traverse the real coordinate from its upper endpoint when true. -/
  reverseReal : Bool
  /-- Traverse the imaginary coordinate from its upper endpoint when true. -/
  reverseImaginary : Bool

namespace Orientation

/-- The original increasing traversal. -/
@[expose] def increasing : Orientation := ⟨false, false⟩

/-- Traverse from the original lower-right corner toward its upper-left corner. -/
@[expose] def lowerRightToUpperLeft : Orientation := ⟨true, false⟩

/-- Traverse from the original upper-left corner toward its lower-right corner. -/
@[expose] def upperLeftToLowerRight : Orientation := ⟨false, true⟩

/-- The actual first endpoint of an oriented rational interval. -/
@[expose] def first (reversed : Bool) (lower upper : Rational) : Rational :=
  if reversed then upper else lower

/-- The actual last endpoint of the same oriented rational interval. -/
@[expose] def last (reversed : Bool) (lower upper : Rational) : Rational :=
  if reversed then lower else upper

/-- Read a signed coordinate on the same original interval. -/
@[expose] def onCoordinate (reversed : Bool) (lower upper value : Rational) : Rational :=
  if reversed then lower + upper - value else value

/-- Read the corresponding component of a displacement without translating it. -/
@[expose] def onDisplacement (reversed : Bool) (value : Rational) : Rational :=
  if reversed then -value else value

/-- The oriented coordinate of the original lower endpoint is the actual first endpoint. -/
theorem onCoordinate_lower (reversed : Bool) (lower upper : Rational) :
    onCoordinate reversed lower upper lower = first reversed lower upper := by
  cases reversed
  · rfl
  · change lower + upper - lower = upper
    ring1

/-- The oriented coordinate of the original upper endpoint is the actual last endpoint. -/
theorem onCoordinate_upper (reversed : Bool) (lower upper : Rational) :
    onCoordinate reversed lower upper upper = last reversed lower upper := by
  cases reversed
  · rfl
  · change lower + upper - upper = lower
    ring1

/-- An oriented coordinate preserves rational affine interpolation. -/
theorem onCoordinate_interpolate (reversed : Bool) (lower upper source target time : Rational) :
    onCoordinate reversed lower upper (source + (target - source) * time) =
      onCoordinate reversed lower upper source +
        (onCoordinate reversed lower upper target - onCoordinate reversed lower upper source) * time := by
  cases reversed
  · rfl
  · change lower + upper - (source + (target - source) * time) =
      lower + upper - source + (lower + upper - target - (lower + upper - source)) * time
    ring1

/-- The original interval contains all its oriented coordinates. -/
private theorem onCoordinate_inside (reversed : Bool) {lower upper value : Rational}
    (below : lower ≤ value) (above : value ≤ upper) :
    lower ≤ onCoordinate reversed lower upper value ∧ onCoordinate reversed lower upper value ≤ upper := by
  cases reversed
  · exact ⟨below, above⟩
  · exact ⟨(show lower = lower + upper - upper by ring1).trans_le (sub_le_sub_left_direct above _),
      (sub_le_sub_left_direct below _).trans_eq (show lower + upper - lower = upper by ring1)⟩

/-- An oriented coordinate carries a scaled displacement with the corresponding sign. -/
private theorem onCoordinate_add (reversed : Bool) (lower upper value time displacement : Rational) :
    onCoordinate reversed lower upper (value + time * displacement) =
      onCoordinate reversed lower upper value + time * onDisplacement reversed displacement := by
  cases reversed
  · rfl
  · change lower + upper - (value + time * displacement) = lower + upper - value + time * -displacement
    ring1

/-- Coordinates of an actual original box point in the displayed traversal direction. -/
@[expose] def onPoint (orientation : Orientation) (box : Box) (point : Gaussian) : Gaussian :=
  gaussian (onCoordinate orientation.reverseReal box.xLower box.xUpper point.re)
    (onCoordinate orientation.reverseImaginary box.yLower box.yUpper point.im)

/-- The direction of an actual original displacement with its two retained signs. -/
@[expose] def onVector (orientation : Orientation) (direction : Gaussian) : Gaussian :=
  gaussian (onDisplacement orientation.reverseReal direction.re)
    (onDisplacement orientation.reverseImaginary direction.im)

/-- A signed displacement is the actual difference of the newly oriented endpoints. -/
theorem onVector_sub (orientation : Orientation) (box : Box) (target source : Gaussian) :
    orientation.onVector (target - source) = orientation.onPoint box target - orientation.onPoint box source := by
  have coordinateDifference (reversed : Bool) (lower upper target source : Rational) :
      onDisplacement reversed (target - source) =
        onCoordinate reversed lower upper target - onCoordinate reversed lower upper source := by
    cases reversed
    · rfl
    · change -(target - source) = lower + upper - target - (lower + upper - source)
      ring1
  apply Basic.ext
  · rw [Basic.sub_re]
    exact coordinateDifference orientation.reverseReal _ _ _ _
  · rw [Basic.sub_im]
    exact coordinateDifference orientation.reverseImaginary _ _ _ _

/-- The orientation preserves the quadrance of each actual grid direction. -/
theorem onVector_normSq (orientation : Orientation) (direction : Gaussian) :
    Norm.Basic.normSq (orientation.onVector direction) = Norm.Basic.normSq direction := by
  have coordinateSq (reversed : Bool) (value : Rational) : onDisplacement reversed value ^ 2 = value ^ 2 := by
    cases reversed
    · rfl
    · change (-value) ^ 2 = value ^ 2
      ring1
  change onDisplacement orientation.reverseReal direction.re ^ 2 +
    onDisplacement orientation.reverseImaginary direction.im ^ 2 = direction.re ^ 2 + direction.im ^ 2
  rw [coordinateSq, coordinateSq]

/-- The actual oriented grid at the same retained route and visit indices. -/
@[expose] def point {columns rows : Nat} (orientation : Orientation) (box : Box)
    (progress : Fin (rows * columns + 1)) (visit : Fin (columns + rows + 1)) : Gaussian :=
  orientation.onPoint box (Rectangle.point box progress visit)

/-- The actual original ordinal at an oriented coordinate index. -/
@[expose] def coordinateIndex (reversed : Bool) {count : Nat} (index : Fin (count + 1)) : Fin (count + 1) :=
  if reversed then ⟨count - index.val, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩ else index

/-- The signed coordinate is precisely the original affine grid at the retained oriented ordinal. -/
private theorem coordinateIndex_eq (reversed : Bool) (lower upper : Rational) {count : Nat}
    (positive : 0 < count) (index : Fin (count + 1)) :
    onCoordinate reversed lower upper (coordinate lower upper count index.val) =
      coordinate lower upper count (coordinateIndex reversed index).val := by
  cases reversed
  · rfl
  · change lower + upper - coordinate lower upper count index.val = coordinate lower upper count (count - index.val)
    have sum : (((count - index.val) : Nat) : Rational) + (index.val : Rational) = (count : Rational) :=
      (Cast.natCast_add_direct (count - index.val) index.val).symm.trans
        (congrArg (fun n : Nat => (n : Rational)) (Nat.sub_add_cancel (Nat.le_of_lt_succ index.isLt)))
    have cast : (((count - index.val) : Nat) : Rational) = (count : Rational) - (index.val : Rational) := by
      calc
        _ = ((count - index.val : Nat) : Rational) + (index.val : Rational) - (index.val : Rational) := by ring1
        _ = _ := congrArg (· - (index.val : Rational)) sum
    have unit : (count : Rational) * width count = 1 :=
      Purelib.Data.Rat.Fraction.Field.mul_inv_cancel (count : Rational)
        (ne_of_gt (Cast.Order.natCast_pos_direct positive))
    unfold coordinate
    rw [cast]
    calc
      _ = lower + ((count : Rational) * width count - (index.val : Rational) * width count) * (upper - lower) := by
        rw [unit]
        ring1
      _ = _ := by ring1

/-- Read the very same original grid vertex with its signed column and row ordinals. -/
theorem point_eq_vertex {columns rows : Nat} (orientation : Orientation) (box : Box)
    (columnsPositive : 0 < columns) (rowsPositive : 0 < rows)
    (progress : Fin (rows * columns + 1)) (visit : Fin (columns + rows + 1)) :
    let location := route progress visit
    orientation.point box progress visit =
      vertex box (coordinateIndex orientation.reverseReal location.1)
        (coordinateIndex orientation.reverseImaginary location.2) := by
  intro location
  unfold point
  rw [Rectangle.point_eq_vertex]
  exact Basic.ext (coordinateIndex_eq orientation.reverseReal _ _ columnsPositive location.1)
    (coordinateIndex_eq orientation.reverseImaginary _ _ rowsPositive location.2)

/-- A signed point stays in the same box whenever the original point belongs to it. -/
theorem onPoint_inside (orientation : Orientation) (box : Box) {point : Gaussian} (inside : box.Contains point) :
    box.Contains (orientation.onPoint box point) :=
  let real := onCoordinate_inside orientation.reverseReal inside.1 inside.2.1
  let imaginary := onCoordinate_inside orientation.reverseImaginary inside.2.2.1 inside.2.2.2
  ⟨real.1, real.2, imaginary.1, imaginary.2⟩

/-- Each signed visit stays in the same original rectangle. -/
theorem point_inside {columns rows : Nat} (orientation : Orientation) (box : Box)
    (columnsPositive : 0 < columns) (rowsPositive : 0 < rows)
    (progress : Fin (rows * columns + 1)) (visit : Fin (columns + rows + 1)) :
    box.Contains (orientation.point box progress visit) :=
  (orientation.point_eq_vertex box columnsPositive rowsPositive progress visit).symm ▸
    vertex_inside box columnsPositive rowsPositive _ _

/-- At an unchanged original visit, the signed routes see the very same actual point. -/
theorem point_same {columns rows : Nat} (orientation : Orientation) (box : Box) (slot : Fin (rows * columns))
    (visit : Fin (columns + rows + 1)) (outside : visit.val ≠ swapStart slot + 1) :
    orientation.point box slot.castSucc visit = orientation.point box slot.succ visit :=
  congrArg (orientation.onPoint box) (Rectangle.point_same box slot visit outside)

/-- The original step keeps its width and gives its original direction the retained coordinate signs. -/
@[expose] def stepData {columns rows : Nat} (orientation : Orientation) (box : Box)
    (progress : Fin (rows * columns + 1)) (step : Fin (columns + rows)) : Rational × Gaussian :=
  let original := Rectangle.stepData box progress step
  (original.1, orientation.onVector original.2)

/-- Off the two exchanged steps the signed directions are identical at the same original index. -/
theorem stepData_same {columns rows : Nat} (orientation : Orientation) (box : Box) (slot : Fin (rows * columns))
    (step : Fin (columns + rows)) (firstStep : step.val ≠ swapStart slot) (lastStep : step.val ≠ swapStart slot + 1) :
    orientation.stepData box slot.castSucc step = orientation.stepData box slot.succ step :=
  congrArg (fun data : Rational × Gaussian => (data.1, orientation.onVector data.2))
    (Rectangle.stepData_same box slot step firstStep lastStep)

/-- Both signed orders use the original swapped pair and the corresponding widths. -/
theorem swap_stepData {columns rows : Nat} (orientation : Orientation) (box : Box) (slot : Fin (rows * columns)) :
    let first := swapFirstStep slot
    let last := swapSecondStep slot
    let across := (width columns, orientation.onVector (horizontalDirection box))
    let along := (width rows, orientation.onVector (verticalDirection box))
    orientation.stepData box slot.castSucc first = across ∧ orientation.stepData box slot.castSucc last = along ∧
      orientation.stepData box slot.succ first = along ∧ orientation.stepData box slot.succ last = across := by
  let signed := fun data : Rational × Gaussian => (data.1, orientation.onVector data.2)
  have original := Rectangle.swap_stepData box slot
  exact ⟨congrArg signed original.1, congrArg signed original.2.1,
    congrArg signed original.2.2.1, congrArg signed original.2.2.2⟩

/-- Every signed step reaches the actual next point of the original ordered grid route. -/
theorem point_succ {columns rows : Nat} (orientation : Orientation) (box : Box)
    (progress : Fin (rows * columns + 1)) (step : Fin (columns + rows)) :
    orientation.point box progress step.succ = orientation.point box progress step.castSucc +
      scale (orientation.stepData box progress step).1 (orientation.stepData box progress step).2 := by
  let source := Rectangle.point box progress step.castSucc
  let data := Rectangle.stepData box progress step
  unfold point
  rw [Rectangle.point_succ]
  apply Basic.ext
  · rw [Basic.add_re, Scale.scale_re]
    change onCoordinate orientation.reverseReal box.xLower box.xUpper (source + scale data.1 data.2).re =
      onCoordinate orientation.reverseReal box.xLower box.xUpper source.re +
        data.1 * onDisplacement orientation.reverseReal data.2.re
    rw [Basic.add_re, Scale.scale_re]
    exact onCoordinate_add orientation.reverseReal _ _ _ _ _
  · rw [Basic.add_im, Scale.scale_im]
    change onCoordinate orientation.reverseImaginary box.yLower box.yUpper (source + scale data.1 data.2).im =
      onCoordinate orientation.reverseImaginary box.yLower box.yUpper source.im +
        data.1 * onDisplacement orientation.reverseImaginary data.2.im
    rw [Basic.add_im, Scale.scale_im]
    exact onCoordinate_add orientation.reverseImaginary _ _ _ _ _

end Orientation

end Purelib.Curves.Legendre.Paths.SafePath.Connection.Rectangle

end
