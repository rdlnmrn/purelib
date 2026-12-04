module

public import Purelib.Geometry.Rational.Box.Content
public import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
import Purelib.Data.List.Pairwise
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Exact rectangular source cells under a common negative coordinate scale -/

namespace Purelib.Geometry.Rational.Box.CoordinateMap.NegativeScale

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Geometry.Rational.Box.Content (boxContent)
open Purelib.Geometry.Rectangle.Partition

/-- Reverse real and imaginary coordinates using the same positive scale. -/
@[expose] public def point (factor : Rational) (point : Canonical) : Canonical :=
  ⟨factor * -point.re, factor * -point.im⟩

/-- Negative scaling reverses the original scalar comparison. -/
public theorem reverses {factor a b : Rational} (positive : 0 < factor) (ordered : a ≤ b) :
    factor * -b ≤ factor * -a :=
  Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.neg_le_neg_direct ordered) positive.le

private theorem reflects {factor a b : Rational} (positive : 0 < factor)
    (ordered : factor * -b ≤ factor * -a) : a ≤ b := by
  have scaled : -b * factor ≤ -a * factor :=
    (Fraction.Field.mul_comm _ _).trans_le (ordered.trans_eq (Fraction.Field.mul_comm _ _))
  have negative := Arithmetic.le_of_mul_le_mul_right_direct (c := factor) scaled positive
  exact (show a = -(-a) by ring1).trans_le
    ((Arithmetic.neg_le_neg_direct negative).trans_eq (by ring1))

/-- Retain the actual image rectangle under negative scaling of both coordinates. -/
@[expose] public def box (source : Rational.Box) (factor : Rational) (positive : 0 < factor) : Rational.Box :=
  ⟨factor * -source.xUpper, factor * -source.xLower, factor * -source.yUpper, factor * -source.yLower,
    reverses positive source.x_valid, reverses positive source.y_valid⟩

/-- The actual transformed point belongs to its mapped rectangle exactly when the original point belongs. -/
public theorem contains_iff (source : Rational.Box) (factor : Rational) (positive : 0 < factor) (original : Canonical) :
    (box source factor positive).Contains (point factor original) ↔ source.Contains original := by
  constructor
  · intro inside
    exact ⟨reflects positive inside.2.1, reflects positive inside.1,
      reflects positive inside.2.2.2, reflects positive inside.2.2.1⟩
  · intro inside
    exact ⟨reverses positive inside.2.1, reverses positive inside.1,
      reverses positive inside.2.2.2, reverses positive inside.2.2.1⟩

/-- Two negative scalings with reciprocal factors return the same original point. -/
public theorem point_inv (factor : Rational) (positive : 0 < factor) (original : Canonical) :
    point factor (point factor⁻¹ original) = original := by
  have scalar (value : Rational) : factor * -(factor⁻¹ * -value) = value := by
    calc
      _ = (factor * factor⁻¹) * value := by ring1
      _ = _ := by rw [Fraction.Field.mul_inv_cancel factor positive.ne', Fraction.Field.one_mul]
  exact Canonical.ext (scalar original.re) (scalar original.im)

/-- Actual relative box containment is preserved after reversing both coordinate orders. -/
public theorem refines {inner outer : Rational.Box} (contained : inner.Refines outer)
    (factor : Rational) (positive : 0 < factor) :
    (box inner factor positive).Refines (box outer factor positive) :=
  ⟨reverses positive contained.2.1, reverses positive contained.1,
    reverses positive contained.2.2.2, reverses positive contained.2.2.1⟩

/-- The transformed cell interiors retain the original exact separation. -/
public theorem interiorSeparated {first last : Rational.Box} (separated : first.InteriorSeparated last)
    (factor : Rational) (positive : 0 < factor) :
    (box first factor positive).InteriorSeparated (box last factor positive) := by
  rcases separated with h | h | h | h
  · exact .inr (.inl (reverses positive h))
  · exact .inl (reverses positive h)
  · exact .inr (.inr (.inr (reverses positive h)))
  · exact .inr (.inr (.inl (reverses positive h)))

/-- Both original side lengths scale by the same positive factor. -/
public theorem content_eq (source : Rational.Box) (factor : Rational) (positive : 0 < factor) :
    boxContent (box source factor positive) = factor ^ 2 * boxContent source := by
  dsimp only [boxContent, Rational.Box.widthX, Rational.Box.widthY, box]
  ring1

/-- Locate the exact original target cell of an arbitrary contained point of the mapped source. -/
public def locate (target : Rational.Box) (depth : Nat) (factor : Rational) (positive : 0 < factor)
    (source : Canonical) (inside : (box target factor positive).Contains source) :
    {cell : Rational.Box //
      cell ∈ PreparedBoxPartitions.cells depth target ∧ (box cell factor positive).Contains source} := by
  let targetPoint := point factor⁻¹ source
  have original : target.Contains targetPoint :=
    (contains_iff target factor positive targetPoint).mp ((point_inv factor positive source).symm ▸ inside)
  let cell := PreparedBoxPartitions.locate depth target targetPoint
  have found := PreparedBoxPartitions.locate_contains depth original
  exact ⟨cell, PreparedBoxPartitions.locate_mem depth target targetPoint,
    (point_inv factor positive source) ▸ (contains_iff cell factor positive targetPoint).mpr found⟩

/-- The actual mapped cells cover the source and preserve their original pairwise interior separation. -/
public theorem cells_interiorSeparated (target : Rational.Box) (depth : Nat) (factor : Rational)
    (positive : 0 < factor) :
    ((PreparedBoxPartitions.cells depth target).map (fun cell => box cell factor positive)).Pairwise
      Rational.Box.InteriorSeparated :=
  Purelib.Data.List.Pairwise.pairwise_map.mpr
    ((PreparedBoxPartitions.cells_interiorSeparated depth target).imp (fun separated =>
      interiorSeparated separated factor positive))

end Purelib.Geometry.Rational.Box.CoordinateMap.NegativeScale
