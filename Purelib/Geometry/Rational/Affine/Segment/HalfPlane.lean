module

public import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-!
# Quantitative real half-planes of affine segments

A common real-coordinate endpoint margin persists on the same unit-clock
segment. Its square is a quadrance floor throughout that original chord.
-/

public section

namespace Purelib.Geometry.Rational.Affine.Segment

open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order

/-- A common endpoint real-coordinate margin persists along the original affine segment.

The same two endpoints and rational unit parameter determine the convex
real-coordinate reading. No restriction on either imaginary coordinate is
needed, and stationary segments remain included.
-/
theorem line_real_lower (first last : Canonical) {margin time : Rational}
    (firstLower : margin ≤ first.re) (lastLower : margin ≤ last.re)
    (inside : 0 ≤ time ∧ time ≤ 1) : margin ≤ (line first (last - first) time).re := by
  have reading : (line first (last - first) time).re =
      (1 - time) * first.re + time * last.re := by
    simpa only [-eq_self, -iff_self, Basic.one_mul] using
      rotated_line_real_eq_convex 1 first last time
  have endpointBound := Arithmetic.add_le_add_direct
    (Arithmetic.mul_le_mul_of_nonneg_left_direct firstLower (Arithmetic.sub_nonneg_direct inside.2))
    (Arithmetic.mul_le_mul_of_nonneg_left_direct lastLower inside.1)
  exact (show margin = (1 - time) * margin + time * margin by ring1).trans_le
    (endpointBound.trans_eq reading.symm)

/-- Squaring a nonnegative common real-coordinate margin gives a floor for the same complete chord.

The real-coordinate lower bound pays its square. The imaginary square is
nonnegative, so adding it gives the original Gaussian quadrance without
replacing the affine program or its unit clock.
-/
theorem normSq_line_lower_of_real (first last : Canonical) {margin time : Rational}
    (nonnegative : 0 ≤ margin) (firstLower : margin ≤ first.re) (lastLower : margin ≤ last.re)
    (inside : 0 ≤ time ∧ time ≤ 1) : margin ^ 2 ≤ normSq (line first (last - first) time) := by
  have realLower := line_real_lower first last firstLower lastLower inside
  have realSquare := Arithmetic.pow_le_pow_direct nonnegative realLower 2
  have imaginary := Arithmetic.sq_nonneg_direct (line first (last - first) time).im
  have coordinateBound : (line first (last - first) time).re ^ 2 ≤
      normSq (line first (last - first) time) := by
    calc
      _ = (line first (last - first) time).re ^ 2 + 0 := by ring1
      _ ≤ (line first (last - first) time).re ^ 2 + (line first (last - first) time).im ^ 2 :=
        Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl _) imaginary
      _ = _ := rfl
  exact realSquare.trans coordinateBound

/-- A common real projection margin persists on the same affine segment for one retained scalar.

The scalar is fixed on both endpoint readings. The original rotated-line
identity gives the same convex combination without changing the chord.
-/
theorem line_rotated_real_lower (scalar first last : Canonical) {margin time : Rational}
    (firstLower : margin ≤ (scalar * first).re) (lastLower : margin ≤ (scalar * last).re)
    (inside : 0 ≤ time ∧ time ≤ 1) : margin ≤ (scalar * line first (last - first) time).re := by
  have endpointBound := Arithmetic.add_le_add_direct
    (Arithmetic.mul_le_mul_of_nonneg_left_direct firstLower (Arithmetic.sub_nonneg_direct inside.2))
    (Arithmetic.mul_le_mul_of_nonneg_left_direct lastLower inside.1)
  exact (show margin = (1 - time) * margin + time * margin by ring1).trans_le
    (endpointBound.trans_eq (rotated_line_real_eq_convex scalar first last time).symm)

/-- The same retained nonzero scalar projection gives a positive-scale quadrance floor on the original chord.

The endpoint projection margin pays the scaled chord's quadrance. Exact
Gaussian multiplication and positive scalar quadrance then divide that
bound back to the original, unchanged affine segment.
-/
theorem normSq_line_lower_of_rotated_real (scalar first last : Canonical) (nonzero : scalar ≠ 0)
    {margin time : Rational} (nonnegative : 0 ≤ margin)
    (firstLower : margin ≤ (scalar * first).re) (lastLower : margin ≤ (scalar * last).re)
    (inside : 0 ≤ time ∧ time ≤ 1) :
    margin ^ 2 / normSq scalar ≤ normSq (line first (last - first) time) := by
  have scaled := normSq_line_lower_of_real (scalar * first) (scalar * last)
    nonnegative firstLower lastLower inside
  have reading : line (scalar * first) (scalar * last - scalar * first) time =
      scalar * line first (last - first) time := by
    have endpoints := congrArg₂ (fun source target : Canonical => line source (target - source) time)
      (Basic.mul_comm scalar first) (Basic.mul_comm scalar last)
    exact endpoints.trans ((line_mul_right first last scalar time).trans (Basic.mul_comm _ _))
  have productBound := scaled.trans_eq ((congrArg normSq reading).trans (Norm.Basic.normSq_mul scalar _))
  exact (Field.div_le_iff_pos (Norm.Basic.normSq_pos nonzero)).mpr
    (productBound.trans_eq (Fraction.Field.mul_comm _ _))

end Purelib.Geometry.Rational.Affine.Segment

end
