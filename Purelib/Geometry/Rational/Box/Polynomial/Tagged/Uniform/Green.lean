module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Uniform.Partition
public import Purelib.Integration.Partition.Interval.Reading
import Purelib.Data.List.Rat.Linear
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

/-! # Finite Green estimates on the original rectangular tags -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List.Rat.Linear
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs
open Purelib.Integration.Partition renaming Interval → AxisCell

/-- The counterclockwise boundary samples use the same coordinate tags as the interior product.

The bottom and right values carry positive signs. The top and left values
carry negative signs at the corresponding forward-coordinate tags.
-/
@[expose] public def productBoundaryReading (box : Box) (horizontal vertical : List AxisCell)
    (first second : Canonical → Rational) : Rational :=
  AxisCell.taggedReading vertical (fun y => second ⟨box.xUpper, y⟩ - second ⟨box.xLower, y⟩) -
    AxisCell.taggedReading horizontal (fun x => first ⟨x, box.yUpper⟩ - first ⟨x, box.yLower⟩)

/-- Subtract sums at the same original tags with their original weights. -/
private theorem taggedReading_sub (cells : List AxisCell) (first last : Rational → Rational) :
    AxisCell.taggedReading cells (fun t => first t - last t) =
      AxisCell.taggedReading cells first - AxisCell.taggedReading cells last := by
  calc
    _ = AxisCell.taggedReading cells (fun t => (-1 : Rational) * last t + first t) :=
      AxisCell.taggedReading_congr cells (fun cell _ => by ring1)
    _ = _ := by rw [AxisCell.taggedReading_linear]; ring1

/-- Transpose the two weighted axis folds without changing any original tag or its product weight. -/
private theorem productReading_rows (horizontal vertical : List AxisCell) (read : Canonical → Rational) :
    productReading horizontal vertical read =
      AxisCell.taggedReading vertical (fun y => AxisCell.taggedReading horizontal (fun x => read ⟨x, y⟩)) := by
  let entry (x y : AxisCell) := read ⟨x.start, y.start⟩ * (x.signedLength * y.signedLength)
  change (horizontal.map fun x => (vertical.map (entry x)).sum).sum = _
  rw [← sum_swap entry horizontal vertical, AxisCell.taggedReading]
  apply sum_congr
  intro y _
  let value (x : AxisCell) := x.signedLength * read ⟨x.start, y.start⟩
  calc
    _ = (horizontal.map (fun x => value x * y.signedLength)).sum := by
      apply sum_congr
      intro x _
      change read ⟨x.start, y.start⟩ * (x.signedLength * y.signedLength) = _
      unfold value
      ring1
    _ = (horizontal.map value).sum * y.signedLength := sum_mul_right value _ _
    _ = _ := Fraction.Field.mul_comm _ _

/-- Subtract the two original product-grid observations. -/
private theorem productReading_sub (horizontal vertical : List AxisCell) (first last : Canonical → Rational) :
    productReading horizontal vertical (fun p => first p - last p) =
      productReading horizontal vertical first - productReading horizontal vertical last := by
  rw [productReading_rows, productReading_rows, productReading_rows]
  calc
    _ = AxisCell.taggedReading vertical (fun y => AxisCell.taggedReading horizontal (fun x => first ⟨x, y⟩) -
        AxisCell.taggedReading horizontal (fun x => last ⟨x, y⟩)) :=
      AxisCell.taggedReading_congr vertical (fun y _ =>
        taggedReading_sub horizontal (fun x => first ⟨x, y.start⟩) (fun x => last ⟨x, y.start⟩))
    _ = _ := taggedReading_sub vertical _ _

/-- Pay a rectangular curl reading by the original signed boundary values.

Horizontal remainders concern the second coefficient and its first
partial. Vertical remainders concern the first coefficient and its second
partial. All transverse coordinates are the original lower tags. Their
signed endpoint increments telescope along the displayed interval chains.
-/
public theorem productReading_curl_sub_boundary_le (box : Box) {horizontal vertical : List AxisCell}
    (across : AxisCell.Chain box.xLower box.xUpper horizontal)
    (upright : AxisCell.Chain box.yLower box.yUpper vertical)
    (xOrdered : ∀ cell ∈ horizontal, cell.start ≤ cell.finish)
    (yOrdered : ∀ cell ∈ vertical, cell.start ≤ cell.finish)
    (first second firstPartial secondPartial : Canonical → Rational)
    (xError yError : Rational)
    (xBound : ∀ x ∈ horizontal, ∀ y ∈ vertical,
      Fraction.abs (second ⟨x.finish, y.start⟩ - second ⟨x.start, y.start⟩ -
        x.signedLength * secondPartial ⟨x.start, y.start⟩) ≤ x.signedLength * xError)
    (yBound : ∀ x ∈ horizontal, ∀ y ∈ vertical,
      Fraction.abs (first ⟨x.start, y.finish⟩ - first ⟨x.start, y.start⟩ -
        y.signedLength * firstPartial ⟨x.start, y.start⟩) ≤ y.signedLength * yError) :
    Fraction.abs (productReading horizontal vertical (fun point => secondPartial point - firstPartial point) -
      productBoundaryReading box horizontal vertical first second) ≤
        (box.xUpper - box.xLower) * (box.yUpper - box.yLower) * (xError + yError) := by
  let xReading (y : Rational) := AxisCell.taggedReading horizontal (fun x => secondPartial ⟨x, y⟩)
  let xFinish (y : Rational) := second ⟨box.xUpper, y⟩ - second ⟨box.xLower, y⟩
  let yReading (x : Rational) := AxisCell.taggedReading vertical (fun y => firstPartial ⟨x, y⟩)
  let yFinish (x : Rational) := first ⟨x, box.yUpper⟩ - first ⟨x, box.yLower⟩
  have xp := upright.weightedReading_sub_le yOrdered (fun y => xFinish y.start) (fun y => xReading y.start)
    (fun y member => across.taggedReading_sub_endpoint_le (fun x => second ⟨x, y.start⟩)
      (fun x => secondPartial ⟨x, y.start⟩) (fun x found => xBound x found y member))
  have yp := across.weightedReading_sub_le xOrdered (fun x => yFinish x.start) (fun x => yReading x.start)
    (fun x member => upright.taggedReading_sub_endpoint_le (fun y => first ⟨x.start, y⟩)
      (fun y => firstPartial ⟨x.start, y⟩) (fun y found => yBound x member y found))
  change Fraction.abs (AxisCell.taggedReading vertical xFinish - AxisCell.taggedReading vertical xReading) ≤ _ at xp
  change Fraction.abs (AxisCell.taggedReading horizontal yFinish -
    AxisCell.taggedReading horizontal yReading) ≤ _ at yp
  rw [productReading_sub, productReading_rows horizontal vertical secondPartial,
    productReading_eq_columns horizontal vertical firstPartial, productBoundaryReading]
  change Fraction.abs ((AxisCell.taggedReading vertical xReading - AxisCell.taggedReading horizontal yReading) -
    (AxisCell.taggedReading vertical xFinish - AxisCell.taggedReading horizontal yFinish)) ≤ _
  let firstError := AxisCell.taggedReading vertical xFinish - AxisCell.taggedReading vertical xReading
  let secondError := AxisCell.taggedReading horizontal yFinish - AxisCell.taggedReading horizontal yReading
  rw [show _ - _ = -firstError + secondError from by dsimp only [firstError, secondError]; ring1]
  exact (abs_add_le_direct _ _).trans
    ((Arithmetic.add_le_add_direct ((abs_neg_direct firstError).trans_le xp) yp).trans_eq (by ring1))

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
