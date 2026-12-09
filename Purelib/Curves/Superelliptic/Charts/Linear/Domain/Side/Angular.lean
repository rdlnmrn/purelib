module

public import Purelib.Curves.Superelliptic.Charts.Linear.Domain.Side
public import Purelib.Geometry.Plane.Quadrant
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Cast
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Box.Square.Reciprocal
import Purelib.Tactic.Ring

/-!
# Diagonal coordinates of the original reciprocal fan sectors

The two physical diagonals become coordinate axes for finite crossing
tests. A closed quadrant in those coordinates picks an original fan
side, retaining boundary ties and the actual zero apex. The coordinate
change commutes with the exact original affine path.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts.ReciprocalSector

open Purelib.Data.Fin.Cyclic
open Purelib.Data.Gaussian
open Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Box.Square

/-- The two signed diagonal readings of the supplied original reciprocal point. -/
@[expose] def diagonalCoordinates (point : Canonical) : Canonical :=
  ⟨point.re + point.im, point.re - point.im⟩

/-- Diagonal-coordinate cuts restage the same actual original affine input. -/
theorem diagonalCoordinates_line (first last : Canonical) (time : Fraction.Rational) :
    diagonalCoordinates (Affine.line first (last - first) time) =
      Affine.line (diagonalCoordinates first) (diagonalCoordinates last - diagonalCoordinates first) time := by
  apply Basic.ext
  · simp only [diagonalCoordinates, Affine.line, Basic.add_re, Basic.add_im, Basic.sub_re, Basic.sub_im,
      Basic.mul_re, Basic.mul_im, Cast.ofCoordinate_re, Cast.ofCoordinate_im]
    ring1
  · simp only [diagonalCoordinates, Affine.line, Basic.add_re, Basic.add_im, Basic.sub_re, Basic.sub_im,
      Basic.mul_re, Basic.mul_im, Cast.ofCoordinate_re, Cast.ofCoordinate_im]
    ring1

/-- A closed original diagonal quadrant belongs to the corresponding original reciprocal sector.

The first diagonal quadrant points to the right source side, and each
successive quadrant keeps the next original source side. Both axis ties
belong to the adjacent closed sectors, including the common apex.
-/
theorem of_diagonalQuadrant (point : Canonical) (quadrant : Quadrant)
    (member : Quadrant.Contains quadrant ⟨(diagonalCoordinates point).re, (diagonalCoordinates point).im⟩) :
    ReciprocalSector (Successor.cyclicSuccessor (by decide) quadrant) point := by
  let x := point.re
  let y := point.im
  have y_le_x (nonnegative : 0 ≤ x - y) : y ≤ x := le_of_sub_nonneg_direct nonnegative
  have x_le_y (nonnegative : 0 ≤ -(x - y)) : x ≤ y :=
    le_of_sub_nonneg_direct (nonnegative.trans_eq (by ring1))
  have negative_y_le_x (nonnegative : 0 ≤ x + y) : -y ≤ x :=
    le_of_sub_nonneg_direct (nonnegative.trans_eq (by ring1))
  have x_le_negative_y (nonnegative : 0 ≤ -(x + y)) : x ≤ -y :=
    le_of_sub_nonneg_direct (nonnegative.trans_eq (by ring1))
  have negative_x_le_y (nonnegative : 0 ≤ x + y) : -x ≤ y :=
    (neg_le_neg_direct (negative_y_le_x nonnegative)).trans_eq (by ring1)
  have y_le_negative_x (nonnegative : 0 ≤ -(x + y)) : y ≤ -x :=
    (show y = - -y by ring1).trans_le (neg_le_neg_direct (x_le_negative_y nonnegative))
  have sector (side : Fin 4) (bound : Fraction.Rational) (read : sideWeight point.conj side = bound)
      (signed : y ≤ bound ∧ x ≤ bound ∧ -y ≤ bound ∧ -x ≤ bound) : ReciprocalSector side point := by
    unfold ReciprocalSector
    rewrite [read]
    exact ⟨(show -(-y) = y by ring1).trans_le signed.1, signed.2⟩
  have positions := (by decide : ∀ index : Quadrant, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3) quadrant
  rcases positions with rfl | rfl | rfl | rfl
  · change (0 ≤ x + y) ∧ (0 ≤ x - y) at member
    exact sector 1 x rfl ⟨y_le_x member.2, Fraction.Order.Basic.le_refl x, negative_y_le_x member.1,
      (negative_x_le_y member.1).trans (y_le_x member.2)⟩
  · change (0 ≤ x - y) ∧ (0 ≤ -(x + y)) at member
    exact sector 2 (-y) rfl ⟨(y_le_x member.1).trans (x_le_negative_y member.2), x_le_negative_y member.2,
      Fraction.Order.Basic.le_refl _, neg_le_neg_direct (y_le_x member.1)⟩
  · change (0 ≤ -(x + y)) ∧ (0 ≤ -(x - y)) at member
    exact sector 3 (-x) rfl ⟨y_le_negative_x member.1, (x_le_y member.2).trans (y_le_negative_x member.1),
      neg_le_neg_direct (x_le_y member.2), Fraction.Order.Basic.le_refl _⟩
  · change (0 ≤ -(x - y)) ∧ (0 ≤ x + y) at member
    have bottom : sideWeight point.conj 0 = y := by
      change -(-y) = y
      ring1
    exact sector 0 y bottom ⟨Fraction.Order.Basic.le_refl _, x_le_y member.1,
      (negative_y_le_x member.2).trans (x_le_y member.1), negative_x_le_y member.2⟩

end Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts.ReciprocalSector
