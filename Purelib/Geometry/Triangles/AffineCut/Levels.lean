module

public import Purelib.Geometry.Triangles.AffineCut
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Directed cuts from affine levels -/

namespace Purelib.Geometry.Triangles.AffineCut

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order

/-- Form an oriented line for the sign of an affine reading on the nonnegative second coordinate.

A nonconstant reading is represented exactly. For a constant reading the
line lies below the domain and carries the original constant in its directed
horizontal displacement. A zero constant gives the zero line level.
-/
public def lineOfAffine (offset x y : Rational) : Canonical × Canonical :=
  if x = 0 then
    if y = 0 then (⟨0, -1⟩, ⟨offset, -1⟩)
    else
      let height := -offset / y
      (⟨0, height⟩, ⟨y, height⟩)
  else
    let width := -offset / x
    (⟨width, 0⟩, ⟨width + y, -x⟩)

/-- The line level is the original affine value times an explicit positive factor.

The factor is one for any nonconstant input. For a constant input it is
one plus the original second coordinate, which is positive on the
specified domain. Strict signs and boundary equalities are preserved.
-/
public theorem level_lineOfAffine (offset x y : Rational) (point : Canonical) (above : 0 ≤ point.im) :
    let line := lineOfAffine offset x y
    ∃ factor, 0 < factor ∧ level line.1 line.2 point = (offset + x * point.re + y * point.im) * factor := by
  dsimp only
  unfold lineOfAffine
  by_cases first : x = 0
  · rw [ite_eq_left first]
    by_cases second : y = 0
    · rw [ite_eq_left second, first, second, level_eq]
      refine ⟨point.im + 1, ?_, ?_⟩
      · calc
          (0 : Rational) < 0 + 1 := by decide
          _ ≤ point.im + 1 := Arithmetic.add_le_add_direct above (le_refl _)
      · change (offset - 0) * (point.im - -1) - (-1 - -1) * (point.re - 0) =
          (offset + 0 * point.re + 0 * point.im) * (point.im + 1)
        ring1
    · rw [ite_eq_right second, first, level_eq]
      let h := -offset / y
      refine ⟨1, by decide, ?_⟩
      change (y - 0) * (point.im - h) - (h - h) * (point.re - 0) =
        (offset + 0 * point.re + y * point.im) * 1
      calc
        _ = y * point.im - h * y := by ring1
        _ = _ := by rw [Fraction.Field.div_mul_cancel_of_ne (-offset) y second]; ring1
  · rw [ite_eq_right first, level_eq]
    let w := -offset / x
    refine ⟨1, by decide, ?_⟩
    change (w + y - w) * (point.im - 0) - (-x - 0) * (point.re - w) =
      (offset + x * point.re + y * point.im) * 1
    calc
      _ = y * point.im + x * point.re - w * x := by ring1
      _ = _ := by rw [Fraction.Field.div_mul_cancel_of_ne (-offset) x first]; ring1

end Purelib.Geometry.Triangles.AffineCut
