module

public import Purelib.LinearAlgebra.Gaussian.Norm
import Purelib.Algebra.FiniteSum.Fin.Rational
import Purelib.Data.Gaussian.Norm.Components.Maximum
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Vector.Basic
import Purelib.Tactic.Ring

/-! # Rational rescaling of finite Gaussian vectors

The largest absolute real or imaginary coordinate gives an exact positive
scale on a nonzero vector. Dividing by that scale bounds every rescaled
quadrance and retains an original coordinate of quadrance at least one.
-/

namespace Purelib.LinearAlgebra.Gaussian.Norm

open Purelib.Algebra.FiniteSum.Fin.Rational (maximum le_maximum)
open Purelib.Data renaming Vector → Vec
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Gaussian.Scale
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.Vector (map)
open Purelib.Data.Vector.Basic (map_apply)

/-- A positive finite maximum is one of the original indexed entries. -/
private theorem maximum_attained {size : Nat} (entries : Fin size → Rational)
    (positive : 0 < maximum entries) : ∃ index, maximum entries = entries index := by
  induction size with
  | zero => exact (positive.ne' rfl).elim
  | succ size induction =>
    let tail := fun index : Fin size => entries index.succ
    have visible : maximum entries = max (entries 0) (maximum tail) := rfl
    by_cases ordered : entries 0 ≤ maximum tail
    · have same := visible.trans (Fraction.Order.Basic.max_eq_right ordered)
      rcases induction tail (same ▸ positive) with ⟨index, attained⟩
      exact ⟨index.succ, same.trans attained⟩
    · have reverse := (Fraction.Order.Basic.le_total (entries 0) (maximum tail)).resolve_left ordered
      exact ⟨0, visible.trans (Fraction.Order.Basic.max_eq_left reverse)⟩

/-- The greatest absolute real or imaginary component of the finite vector.

The empty and zero vectors have scale zero. A nonzero vector can be
rescaled by the inverse without introducing a square root.
-/
public def coordinateScale {size : Nat} (values : Vec Canonical size) : Rational :=
  maximum fun index => Components.maximum (values index)

/-- The scale of a finite vector with a nonzero coordinate is strictly positive. -/
public theorem coordinateScale_positive {size : Nat} (values : Vec Canonical size)
    (nonzero : ∃ index, values index ≠ 0) : 0 < coordinateScale values := by
  rcases nonzero with ⟨index, nonzero⟩
  exact (Components.maximum_positive nonzero).trans_le
    (le_maximum (fun position => Components.maximum (values position)) index)

/-- Exact inverse rescaling bounds every coordinate quadrance by two and the total from below by one.

The upper bound uses both original components of each coordinate. The
lower bound uses the actual component that attained the finite maximum.
-/
public theorem coordinateScale_rescaled_bounds {size : Nat} (values : Vec Canonical size)
    (positive : 0 < coordinateScale values) :
    let rescaled := map (scale (coordinateScale values)⁻¹) values
    (∀ index, normSq (rescaled index) ≤ 2) ∧ 1 ≤ vector rescaled := by
  let bound := coordinateScale values
  let rescaled := map (scale bound⁻¹) values
  have invNonnegative := sq_nonneg_direct bound⁻¹
  have cancel : bound⁻¹ ^ 2 * bound ^ 2 = 1 := by
    calc
      _ = (bound⁻¹ * bound) * (bound⁻¹ * bound) := by ring1
      _ = 1 := by rw [Fraction.Field.inv_mul_cancel _ positive.ne', Fraction.one_mul]
  have exactQuadrance (index : Fin size) :
      normSq (rescaled index) = bound⁻¹ ^ 2 * normSq (values index) :=
    (congrArg normSq (map_apply (scale bound⁻¹) values index)).trans (normSq_scale _ _)
  refine ⟨fun index => ?_, ?_⟩
  · have bounded := le_maximum (fun position => Components.maximum (values position)) index
    have squared := pow_le_pow_direct (Components.maximum_nonnegative _) bounded 2
    calc
      _ = _ := exactQuadrance index
      _ ≤ bound⁻¹ ^ 2 * (2 * bound ^ 2) :=
        mul_le_mul_of_nonneg_left_direct
          ((Components.normSq_le_twice_maximum_sq _).trans
            (mul_le_mul_of_nonneg_left_direct squared (by decide))) invNonnegative
      _ = 2 * (bound⁻¹ ^ 2 * bound ^ 2) := by ring1
      _ = 2 := by rw [cancel]; decide
  · rcases maximum_attained (fun position => Components.maximum (values position)) positive with ⟨index, read⟩
    have bounded : bound ^ 2 ≤ normSq (values index) :=
      (congrArg (fun value : Rational => value ^ 2) read).trans_le (Components.maximum_sq_le_normSq _)
    calc
      1 = bound⁻¹ ^ 2 * bound ^ 2 := cancel.symm
      _ ≤ bound⁻¹ ^ 2 * normSq (values index) := mul_le_mul_of_nonneg_left_direct bounded invNonnegative
      _ = normSq (rescaled index) := (exactQuadrance index).symm
      _ ≤ vector rescaled := coordinate_le_vector rescaled index

/-- Rescaling by the original coordinate scale recovers each input component exactly. -/
public theorem coordinateScale_rescaled_apply {size : Nat} (values : Vec Canonical size)
    (positive : 0 < coordinateScale values) (index : Fin size) :
    scale (coordinateScale values) (map (scale (coordinateScale values)⁻¹) values index) = values index := by
  rw [map_apply, scale_scale, Fraction.Field.mul_inv_cancel _ positive.ne']
  apply Purelib.Data.Gaussian.Basic.ext
  · rw [scale_re, Fraction.one_mul]
  · rw [scale_im, Fraction.one_mul]

end Purelib.LinearAlgebra.Gaussian.Norm
