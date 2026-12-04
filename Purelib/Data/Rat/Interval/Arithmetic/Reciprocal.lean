module

public import Purelib.Data.Rat.Interval.Basic
public import Purelib.Data.Rat.Fraction.Order.Field

/-! # Inversion of positive rational bounds -/

namespace Purelib.Data.Rat.Interval.Arithmetic

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Field (inv_le_inv_of_pos_direct)

/-- Enclose reciprocals of a positive interval by the original endpoint reciprocals in reverse order. -/
@[expose] public def reciprocal (range : Bounds) (positive : 0 < range.lower) : Bounds :=
  ⟨range.upper⁻¹, range.lower⁻¹, inv_le_inv_of_pos_direct positive range.valid⟩

/-- The reciprocal of any original contained value lies in the computed reciprocal interval. -/
public theorem reciprocal_contains (range : Bounds) (positive : 0 < range.lower)
    {value : Rational} (inside : range.Contains value) :
    (reciprocal range positive).Contains value⁻¹ :=
  ⟨inv_le_inv_of_pos_direct (positive.trans_le inside.1) inside.2,
    inv_le_inv_of_pos_direct positive inside.1⟩

end Purelib.Data.Rat.Interval.Arithmetic
