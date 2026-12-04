module

public import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
public import Purelib.Integration.Partition.Interval.Dyadic
public import Purelib.Integration.Partition.Interval.Reading
import Purelib.Geometry.Rational.Box.Dimensions
import Purelib.Tactic.Ring

/-! # Exact agreement of rectangle and iterated interval readings -/

namespace Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions

open Purelib.Data.Rat
open Fraction (Rational)
open Interval.Bisection (leftHalf rightHalf)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Content (boxContent)
open Purelib.Integration.Partition renaming Interval → Tag

/-- The original horizontal endpoint interval of a rectangle. -/
@[expose] public def horizontalSpan (box : Box) : Interval.Bounds :=
  ⟨box.xLower, box.xUpper, box.x_valid⟩

/-- The original vertical endpoint interval of a rectangle. -/
@[expose] public def verticalSpan (box : Box) : Interval.Bounds :=
  ⟨box.yLower, box.yUpper, box.y_valid⟩

private theorem tagged_append (left right : List Tag) (value : Rational → Rational) :
    Tag.taggedReading (left ++ right) value = Tag.taggedReading left value + Tag.taggedReading right value := by
  induction left with
  | nil =>
    change Tag.taggedReading right value = 0 + Tag.taggedReading right value
    exact (Fraction.Field.zero_add _).symm
  | cons tag tail previous =>
    change tag.signedLength * value tag.start + Tag.taggedReading (tail ++ right) value =
      (tag.signedLength * value tag.start + Tag.taggedReading tail value) + Tag.taggedReading right value
    rw [previous]
    ring1

private def productReading (horizontal vertical : List Tag) (read : Rational → Rational → Rational) : Rational :=
  Tag.taggedReading horizontal (fun x => Tag.taggedReading vertical (read x))

private theorem product_append_left (left right vertical : List Tag) (read : Rational → Rational → Rational) :
    productReading (left ++ right) vertical read =
      productReading left vertical read + productReading right vertical read :=
  tagged_append left right _

private theorem product_append_right (horizontal bottom top : List Tag) (read : Rational → Rational → Rational) :
    productReading horizontal (bottom ++ top) read =
      productReading horizontal bottom read + productReading horizontal top read := by
  unfold productReading
  calc
    _ = Tag.taggedReading horizontal (fun x => 1 * Tag.taggedReading bottom (read x) +
          Tag.taggedReading top (read x)) := Tag.taggedReading_congr horizontal (fun tag _ => by
        rw [Fraction.Field.one_mul]
        exact tagged_append bottom top (read tag.start))
    _ = _ := by rw [Tag.taggedReading_linear, Fraction.Field.one_mul]

private theorem bounds_eq {first last : Interval.Bounds}
    (lower : first.lower = last.lower) (upper : first.upper = last.upper) : first = last := by
  cases first
  cases last
  cases lower
  cases upper
  rfl

private theorem horizontal_child (box : Box) (xHigh yHigh : Bool) :
    horizontalSpan (child box xHigh yHigh) =
      (match xHigh with
       | false => leftHalf (horizontalSpan box)
       | true => rightHalf (horizontalSpan box)) := by
  cases xHigh
  · exact bounds_eq rfl (midpoint_eq_average _ _)
  · exact bounds_eq (midpoint_eq_average _ _) rfl

private theorem vertical_child (box : Box) (xHigh yHigh : Bool) :
    verticalSpan (child box xHigh yHigh) =
      (match yHigh with
       | false => leftHalf (verticalSpan box)
       | true => rightHalf (verticalSpan box)) := by
  cases yHigh
  · exact bounds_eq rfl (midpoint_eq_average _ _)
  · exact bounds_eq (midpoint_eq_average _ _) rfl

/-- The lower tags of the original quadtree give the iterated interval reading on the same endpoints.

Both sides have the same geometric cell weights. The proof groups the same
four child folds by their horizontal and vertical halves using only finite
additivity of the retained tagged sums.
-/
public theorem sumCells_lowerTag_eq_product (depth : Nat) (box : Box) (read : Rational → Rational → Rational) :
    sumCells (fun cell => boxContent cell * read cell.xLower cell.yLower) (cells depth box) =
      Tag.taggedReading (Tag.dyadic (horizontalSpan box) depth)
        (fun x => Tag.taggedReading (Tag.dyadic (verticalSpan box) depth) (read x)) := by
  change _ = productReading (Tag.dyadic (horizontalSpan box) depth) (Tag.dyadic (verticalSpan box) depth) read
  induction depth generalizing box with
  | zero =>
    change (box.widthX * box.widthY) * read box.xLower box.yLower + 0 =
      box.widthX * (box.widthY * read box.xLower box.yLower + 0) + 0
    ring1
  | succ depth previous =>
    rw [cells, sumCells_append, sumCells_append, sumCells_append]
    rw [previous, previous, previous, previous]
    rw [horizontal_child, horizontal_child, horizontal_child, horizontal_child,
      vertical_child, vertical_child, vertical_child, vertical_child]
    rw [Tag.dyadic_split, Tag.dyadic_split, product_append_left, product_append_right, product_append_right]
    ring1

end Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
