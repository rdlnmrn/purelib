module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Uniform.Partition
public import Purelib.Integration.Partition.Interval.Reading
import Purelib.Data.List.Rat.Linear
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Compare product readings under another horizontal partition -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.List.Rat.Linear
open Purelib.Integration.Partition renaming Interval → Cell

/-- The original vertical rows read the exact same finite product of tag values and rectangle content. -/
public theorem productReading_eq_rows (horizontal vertical : List Cell) (source : Canonical → Rational) :
    productReading horizontal vertical source =
      Cell.taggedReading vertical (fun y => Cell.taggedReading horizontal (fun x => source ⟨x, y⟩)) := by
  let term (x y : Cell) := source ⟨x.start, y.start⟩ * (x.signedLength * y.signedLength)
  change (horizontal.map (fun x => (vertical.map (term x)).sum)).sum = _
  rw [← sum_swap term horizontal vertical]
  apply sum_congr
  intro y _
  change (horizontal.map (fun x => term x y)).sum =
    y.signedLength * (horizontal.map (fun x => x.signedLength * source ⟨x.start, y.start⟩)).sum
  rw [Fraction.Field.mul_comm y.signedLength, ← sum_mul_right]
  apply sum_congr
  intro x _
  change source ⟨x.start, y.start⟩ * (x.signedLength * y.signedLength) =
    x.signedLength * source ⟨x.start, y.start⟩ * y.signedLength
  ring1

/-- Two forward horizontal partitions of one rectangle compare their actual product readings.

Each row keeps its original vertical tag and weight. The overlap proof
pairs only positively intersecting horizontal cells; their original tag
distance is paid by the two horizontal width bounds and the same slope.
-/
public theorem productReading_sub_horizontal_le {across : Cell} {bottom top : Rational}
    {first last vertical : List Cell}
    (firstChain : Cell.Chain across.start across.finish first)
    (lastChain : Cell.Chain across.start across.finish last) (verticalChain : Cell.Chain bottom top vertical)
    (ordered : across.start ≤ across.finish)
    (firstInside : ∀ cell ∈ first, across.start ≤ cell.start ∧ cell.start ≤ cell.finish ∧ cell.finish ≤ across.finish)
    (lastInside : ∀ cell ∈ last, across.start ≤ cell.start ∧ cell.start ≤ cell.finish ∧ cell.finish ≤ across.finish)
    (verticalOrdered : ∀ cell ∈ vertical, cell.start ≤ cell.finish)
    {firstWidth lastWidth slope : Rational} (slopeNonnegative : 0 ≤ slope)
    (firstSmall : ∀ cell ∈ first, cell.signedLength ≤ firstWidth)
    (lastSmall : ∀ cell ∈ last, cell.signedLength ≤ lastWidth)
    (source : Canonical → Rational)
    (variation : ∀ row ∈ vertical, ∀ x y : Rational, across.start ≤ x → x ≤ across.finish →
      across.start ≤ y → y ≤ across.finish →
      Fraction.abs (source ⟨x, row.start⟩ - source ⟨y, row.start⟩) ≤ slope * Fraction.abs (x - y)) :
    Fraction.abs (productReading first vertical source - productReading last vertical source) ≤
      (top - bottom) * (across.signedLength * (slope * (firstWidth + lastWidth))) := by
  let read (cells : List Cell) (row : Cell) :=
    Cell.taggedReading cells (fun x => source ⟨x, row.start⟩)
  have rows (row : Cell) (present : row ∈ vertical) :
      Fraction.abs (read first row - read last row) ≤ across.signedLength * (slope * (firstWidth + lastWidth)) := by
    apply firstChain.taggedReading_sub_le lastChain ordered firstInside lastInside
    intro x firstMember y lastMember positive
    have left := firstInside x firstMember
    have right := lastInside y lastMember
    have distance := (Cell.abs_sub_start_le left.2.1 right.2.1 positive).trans
      (Arithmetic.add_le_add_direct (firstSmall x firstMember) (lastSmall y lastMember))
    exact (variation row present x.start y.start left.1 (left.2.1.trans left.2.2) right.1
      (right.2.1.trans right.2.2)).trans (Arithmetic.mul_le_mul_of_nonneg_left_direct distance slopeNonnegative)
  rw [productReading_eq_rows, productReading_eq_rows]
  exact verticalChain.weightedReading_sub_le verticalOrdered (read first) (read last) rows

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
