module
public import Purelib.Data.Gaussian.Components.Basic
public import Purelib.Geometry.Rational.Box.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Order.Basic
public import Purelib.Geometry.Rational.Affine
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Fraction

open Purelib

open Purelib.Data.Gaussian

open Purelib.Geometry

section
@[expose] public section

/-!
# Triangulated finite surface energy

This module supplies the two-dimensional algebraic bridge for the second
Riemann bilinear relation.  A finite sample consists of a genuine oriented
triangulation, primitive values at its vertices, an exact identification of
its outer boundary with the displayed A/B period commutators, and a checked
lower-energy inequality on every face.  Incidence cancellation and finite
summation then derive the global surface lower theorem consumed by
`PreparedEnergy`; it is not repeated as an assumption.
-/

namespace Purelib.Geometry.Rational.Box.Gaussian.Corners

/-- The Gaussian point at the lower real and lower imaginary endpoints. -/
def lowerLeft (box : Rational.Box) :
  Data.Gaussian.Basic.Canonical :=
  Components.Basic.point box.xLower box.yLower

/-- The Gaussian point at the upper real and lower imaginary endpoints. -/
def lowerRight (box : Rational.Box) :
  Data.Gaussian.Basic.Canonical :=
  Components.Basic.point box.xUpper box.yLower

/-- The Gaussian point at the upper real and upper imaginary endpoints. -/
def upperRight (box : Rational.Box) :
  Data.Gaussian.Basic.Canonical :=
  Components.Basic.point box.xUpper box.yUpper

/-- The Gaussian point at the lower real and upper imaginary endpoints. -/
def upperLeft (box : Rational.Box) :
  Data.Gaussian.Basic.Canonical :=
  Components.Basic.point box.xLower box.yUpper

/-- The retained lower-left corner belongs to its same original closed box. -/
theorem lowerLeft_inside (box : Rational.Box) : box.Contains (lowerLeft box) :=
  ⟨Order.Basic.le_refl _, box.x_valid, Order.Basic.le_refl _, box.y_valid⟩

/-- The retained lower-right corner belongs to its same original closed box. -/
theorem lowerRight_inside (box : Rational.Box) : box.Contains (lowerRight box) :=
  ⟨box.x_valid, Order.Basic.le_refl _, Order.Basic.le_refl _, box.y_valid⟩

/-- The retained upper-right corner belongs to its same original closed box. -/
theorem upperRight_inside (box : Rational.Box) : box.Contains (upperRight box) :=
  ⟨box.x_valid, Order.Basic.le_refl _, box.y_valid, Order.Basic.le_refl _⟩

/-- The retained upper-left corner belongs to its same original closed box. -/
theorem upperLeft_inside (box : Rational.Box) : box.Contains (upperLeft box) :=
  ⟨Order.Basic.le_refl _, box.x_valid, box.y_valid, Order.Basic.le_refl _⟩

/-- The original starting corner of a counterclockwise bounded box side.

The four side codes are bottom, right, top and left. Each branch returns
one of the same original Gaussian endpoint constructors.
-/
def sideStart (box : Rational.Box) (side : Fin 4) : Data.Gaussian.Basic.Canonical :=
  if side.val = 0 then lowerLeft box
  else if side.val = 1 then lowerRight box
  else if side.val = 2 then upperRight box
  else upperLeft box

/-- The original terminal corner of a counterclockwise bounded box side. -/
def sideFinish (box : Rational.Box) (side : Fin 4) : Data.Gaussian.Basic.Canonical :=
  if side.val = 0 then lowerRight box
  else if side.val = 1 then upperRight box
  else if side.val = 2 then upperLeft box
  else lowerLeft box

end Purelib.Geometry.Rational.Box.Gaussian.Corners

end

public section

namespace Purelib.Geometry.Rational.Box.Gaussian.Corners

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational

/-- The starting endpoint of each original box side belongs to the same box. -/
theorem sideStart_inside (box : Box) (side : Fin 4) : box.Contains (sideStart box side) := by
  refine Fin.cases ?_ (fun side => Fin.cases ?_ (fun side =>
    Fin.cases ?_ (fun side => Fin.cases ?_ (fun empty => Fin.elim0 empty) side) side) side) side
  · exact ⟨Fraction.Order.Basic.le_refl _, box.x_valid, Fraction.Order.Basic.le_refl _, box.y_valid⟩
  · exact ⟨box.x_valid, Fraction.Order.Basic.le_refl _, Fraction.Order.Basic.le_refl _, box.y_valid⟩
  · exact ⟨box.x_valid, Fraction.Order.Basic.le_refl _, box.y_valid, Fraction.Order.Basic.le_refl _⟩
  · exact ⟨Fraction.Order.Basic.le_refl _, box.x_valid, box.y_valid, Fraction.Order.Basic.le_refl _⟩

/-- The terminal endpoint of each original box side belongs to the same box. -/
theorem sideFinish_inside (box : Box) (side : Fin 4) : box.Contains (sideFinish box side) := by
  refine Fin.cases ?_ (fun side => Fin.cases ?_ (fun side =>
    Fin.cases ?_ (fun side => Fin.cases ?_ (fun empty => Fin.elim0 empty) side) side) side) side
  · exact ⟨box.x_valid, Fraction.Order.Basic.le_refl _, Fraction.Order.Basic.le_refl _, box.y_valid⟩
  · exact ⟨box.x_valid, Fraction.Order.Basic.le_refl _, box.y_valid, Fraction.Order.Basic.le_refl _⟩
  · exact ⟨Fraction.Order.Basic.le_refl _, box.x_valid, box.y_valid, Fraction.Order.Basic.le_refl _⟩
  · exact ⟨Fraction.Order.Basic.le_refl _, box.x_valid, Fraction.Order.Basic.le_refl _, box.y_valid⟩

/-- Read the normalized oriented coordinate of a point along the same original box side.

Bottom and right use increasing coordinates; top and left use decreasing
coordinates. The original box endpoints and side code remain the parents.
A proper box supplies the nonzero denominator in the geometric laws.
-/
def sideParameter (box : Box) (side : Fin 4) (point : Canonical) : Rational :=
  if side.val = 0 then (point.re - box.xLower) / (box.xUpper - box.xLower)
  else if side.val = 1 then (point.im - box.yLower) / (box.yUpper - box.yLower)
  else if side.val = 2 then (box.xUpper - point.re) / (box.xUpper - box.xLower)
  else (box.yUpper - point.im) / (box.yUpper - box.yLower)

/-- Any actual box point gives bounded normalized coordinates on each of that box's four side directions. -/
theorem sideParameter_unit (box : Box) (proper : box.Proper) (point : Canonical)
    (inside : box.Contains point) (side : Fin 4) :
    0 ≤ sideParameter box side point ∧ sideParameter box side point ≤ 1 := by
  have bound {distance width : Rational} (nonnegative : 0 ≤ distance) (positive : 0 < width)
      (fits : distance ≤ width) : 0 ≤ distance / width ∧ distance / width ≤ 1 := by
    exact ⟨Field.div_nonneg_direct nonnegative positive.le,
      (Field.div_le_iff_pos positive).mpr (by rw [Fraction.Field.one_mul]; exact fits)⟩
  have codes : ∀ side : Fin 4, side = 0 ∨ side = 1 ∨ side = 2 ∨ side = 3 := by decide +kernel
  rcases codes side with rfl | rfl | rfl | rfl <;> unfold sideParameter
  · exact bound (Arithmetic.sub_nonneg_direct inside.1) (Arithmetic.sub_pos_direct proper.1)
      (Arithmetic.sub_le_sub_right_direct inside.2.1 _)
  · exact bound (Arithmetic.sub_nonneg_direct inside.2.2.1) (Arithmetic.sub_pos_direct proper.2)
      (Arithmetic.sub_le_sub_right_direct inside.2.2.2 _)
  · exact bound (Arithmetic.sub_nonneg_direct inside.2.1) (Arithmetic.sub_pos_direct proper.1)
      (Arithmetic.sub_le_sub_left_direct inside.1 _)
  · exact bound (Arithmetic.sub_nonneg_direct inside.2.2.2) (Arithmetic.sub_pos_direct proper.2)
      (Arithmetic.sub_le_sub_left_direct inside.2.2.1 _)

/-- Every original side starts at its actual normalized parameter zero. -/
theorem sideParameter_start (box : Box) (side : Fin 4) :
    sideParameter box side (sideStart box side) = 0 := by
  refine Fin.cases ?_ (fun side => Fin.cases ?_ (fun side =>
    Fin.cases ?_ (fun side => Fin.cases ?_ (fun empty => Fin.elim0 empty) side) side) side) side
  · change (box.xLower - box.xLower) / (box.xUpper - box.xLower) = 0
    rewrite [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  · change (box.yLower - box.yLower) / (box.yUpper - box.yLower) = 0
    rewrite [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  · change (box.xUpper - box.xUpper) / (box.xUpper - box.xLower) = 0
    rewrite [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  · change (box.yUpper - box.yUpper) / (box.yUpper - box.yLower) = 0
    rewrite [Fraction.Field.div_eq_mul_inv_direct]
    ring1

/-- Every original proper side ends at its actual normalized parameter one. -/
theorem sideParameter_finish (box : Box) (proper : box.Proper) (side : Fin 4) :
    sideParameter box side (sideFinish box side) = 1 := by
  have horizontal := (Arithmetic.sub_pos_direct proper.1).ne'
  have vertical := (Arithmetic.sub_pos_direct proper.2).ne'
  refine Fin.cases ?_ (fun side => Fin.cases ?_ (fun side =>
    Fin.cases ?_ (fun side => Fin.cases ?_ (fun empty => Fin.elim0 empty) side) side) side) side
  · change (box.xUpper - box.xLower) * (box.xUpper - box.xLower)⁻¹ = 1
    exact Fraction.Field.mul_inv_cancel _ horizontal
  · change (box.yUpper - box.yLower) * (box.yUpper - box.yLower)⁻¹ = 1
    exact Fraction.Field.mul_inv_cancel _ vertical
  · change (box.xUpper - box.xLower) * (box.xUpper - box.xLower)⁻¹ = 1
    exact Fraction.Field.mul_inv_cancel _ horizontal
  · change (box.yUpper - box.yLower) * (box.yUpper - box.yLower)⁻¹ = 1
    exact Fraction.Field.mul_inv_cancel _ vertical

/-- Proper boxes preserve strict orientation in the normalized coordinate of the same side. -/
theorem sideParameter_strict_of_proper (box nativeBox : Box) (proper : box.Proper) (leafProper : nativeBox.Proper)
    (side : Fin 4) :
    sideParameter box side (sideStart nativeBox side) < sideParameter box side (sideFinish nativeBox side) := by
  have scaled {first last width : Rational} (less : first < last) (positive : 0 < width) :
      first / width < last / width := by
    rw [Fraction.Field.div_eq_mul_inv_direct,
      Fraction.Field.div_eq_mul_inv_direct]
    exact Arithmetic.mul_lt_mul_of_pos_right_direct less (Fraction.Order.Field.inv_pos_direct positive)
  have horizontal := Arithmetic.sub_pos_direct proper.1
  have vertical := Arithmetic.sub_pos_direct proper.2
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun impossible => nomatch impossible)))) side
  · exact scaled (Arithmetic.sub_lt_sub_right_direct leafProper.1 box.xLower) horizontal
  · exact scaled (Arithmetic.sub_lt_sub_right_direct leafProper.2 box.yLower) vertical
  · exact scaled (Arithmetic.sub_lt_sub_left_direct leafProper.1 box.xUpper) horizontal
  · exact scaled (Arithmetic.sub_lt_sub_left_direct leafProper.2 box.yUpper) vertical

/-- The same oriented side coordinate preserves actual affine interpolation, including signed and stationary pieces. -/
theorem sideParameter_line (box : Box) (side : Fin 4) (first last : Canonical) (time : Rational) :
    sideParameter box side (Affine.line first (last - first) time) =
      sideParameter box side first + time * (sideParameter box side last - sideParameter box side first) := by
  refine Fin.cases ?_ (fun side => Fin.cases ?_ (fun side =>
    Fin.cases ?_ (fun side => Fin.cases ?_ (fun empty => Fin.elim0 empty) side) side) side) side
  · change (first.re + (time * (last.re - first.re) - 0 * (last.im - first.im)) - box.xLower) /
        (box.xUpper - box.xLower) = (first.re - box.xLower) / (box.xUpper - box.xLower) +
        time * ((last.re -
          box.xLower) / (box.xUpper - box.xLower) - (first.re - box.xLower) / (box.xUpper - box.xLower))
    repeat rewrite [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  · change (first.im + (time * (last.im - first.im) + 0 * (last.re - first.re)) - box.yLower) /
        (box.yUpper - box.yLower) = (first.im - box.yLower) / (box.yUpper - box.yLower) +
        time * ((last.im -
          box.yLower) / (box.yUpper - box.yLower) - (first.im - box.yLower) / (box.yUpper - box.yLower))
    repeat rewrite [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  · change (box.xUpper - (first.re + (time * (last.re - first.re) - 0 * (last.im - first.im)))) /
        (box.xUpper - box.xLower) = (box.xUpper - first.re) / (box.xUpper - box.xLower) +
        time * ((box.xUpper -
          last.re) / (box.xUpper - box.xLower) - (box.xUpper - first.re) / (box.xUpper - box.xLower))
    repeat rewrite [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  · change (box.yUpper - (first.im + (time * (last.im - first.im) + 0 * (last.re - first.re)))) /
        (box.yUpper - box.yLower) = (box.yUpper - first.im) / (box.yUpper - box.yLower) +
        time * ((box.yUpper -
          last.im) / (box.yUpper - box.yLower) - (box.yUpper - first.im) / (box.yUpper - box.yLower))
    repeat rewrite [Fraction.Field.div_eq_mul_inv_direct]
    ring1

/-- The same directed side of two boxes lies on one supporting line. -/
def SameSideSupport (parent child : Box) (side : Fin 4) : Prop :=
  if side.val = 0 then child.yLower = parent.yLower
  else if side.val = 1 then child.xUpper = parent.xUpper
  else if side.val = 2 then child.yUpper = parent.yUpper else child.xLower = parent.xLower

/-- The exact directed supporting line is unchanged when the parent and child box coincide. -/
theorem SameSideSupport.refl (box : Box) (side : Fin 4) : SameSideSupport box box side :=
  Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun impossible => nomatch impossible)))) side

/-- The original directed supporting line is retained by both consecutive restrictions. -/
theorem SameSideSupport.trans {parent child leaf : Box} {side : Fin 4}
    (first : SameSideSupport parent child side) (last : SameSideSupport child leaf side) :
    SameSideSupport parent leaf side := by
  revert first last
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun impossible => nomatch impossible)))) side
  · exact fun first last => Eq.trans last first
  · exact fun first last => Eq.trans last first
  · exact fun first last => Eq.trans last first
  · exact fun first last => Eq.trans last first

/-- The actual native starting endpoint reads its directed supporting line. -/
theorem SameSideSupport.start_iff (parent child : Box) (side : Fin 4) :
    SameSideSupport parent child side ↔
      (if side.val = 0 then (sideStart child side).im = parent.yLower
        else if side.val = 1 then (sideStart child side).re = parent.xUpper
        else if side.val = 2 then (sideStart child side).im = parent.yUpper
        else (sideStart child side).re = parent.xLower) :=
  Fin.cases Iff.rfl (Fin.cases Iff.rfl (Fin.cases Iff.rfl (Fin.cases Iff.rfl
    (fun impossible => nomatch impossible)))) side

/-- The actual native finishing endpoint reads its directed supporting line. -/
theorem SameSideSupport.finish_iff (parent child : Box) (side : Fin 4) :
    SameSideSupport parent child side ↔
      (if side.val = 0 then (sideFinish child side).im = parent.yLower
        else if side.val = 1 then (sideFinish child side).re = parent.xUpper
        else if side.val = 2 then (sideFinish child side).im = parent.yUpper
        else (sideFinish child side).re = parent.xLower) :=
  Fin.cases Iff.rfl (Fin.cases Iff.rfl (Fin.cases Iff.rfl (Fin.cases Iff.rfl
    (fun impossible => nomatch impossible)))) side

/-- A point on the actual supporting line of a proper box side is recovered from its same oriented coordinate.

The supporting-line equality is the true transverse coordinate, separate
from interval membership. No path, normalization or turn is reconstructed.
-/
theorem line_sideParameter (box : Box) (proper : box.Proper) (side : Fin 4) (point : Canonical)
    (onSide : if side.val = 0 then point.im = box.yLower
      else if side.val = 1 then point.re = box.xUpper
      else if side.val = 2 then point.im = box.yUpper else point.re = box.xLower) :
    Affine.line (sideStart box side) (sideFinish box side - sideStart box side)
      (sideParameter box side point) = point := by
  have horizontal := (Arithmetic.sub_pos_direct proper.1).ne'
  have vertical := (Arithmetic.sub_pos_direct proper.2).ne'
  revert onSide
  refine Fin.cases ?_ (fun side => Fin.cases ?_ (fun side =>
    Fin.cases ?_ (fun side => Fin.cases ?_ (fun empty => Fin.elim0 empty) side) side) side) side
  · intro onSide
    apply Data.Gaussian.Basic.ext
    · change box.xLower + (((point.re - box.xLower) / (box.xUpper - box.xLower)) *
        (box.xUpper - box.xLower) - 0 * (box.yLower - box.yLower)) = point.re
      rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ horizontal]
      ring1
    · change box.yLower + (((point.re - box.xLower) / (box.xUpper - box.xLower)) *
        (box.yLower - box.yLower) + 0 * (box.xUpper - box.xLower)) = point.im
      exact (by ring1 : _ = box.yLower).trans onSide.symm
  · intro onSide
    apply Data.Gaussian.Basic.ext
    · change box.xUpper + (((point.im - box.yLower) / (box.yUpper - box.yLower)) *
        (box.xUpper - box.xUpper) - 0 * (box.yUpper - box.yLower)) = point.re
      exact (by ring1 : _ = box.xUpper).trans onSide.symm
    · change box.yLower + (((point.im - box.yLower) / (box.yUpper - box.yLower)) *
        (box.yUpper - box.yLower) + 0 * (box.xUpper - box.xUpper)) = point.im
      rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ vertical]
      ring1
  · intro onSide
    apply Data.Gaussian.Basic.ext
    · change box.xUpper + (((box.xUpper - point.re) / (box.xUpper - box.xLower)) *
        (box.xLower - box.xUpper) - 0 * (box.yUpper - box.yUpper)) = point.re
      have paid := Fraction.Field.div_mul_cancel_of_ne (box.xUpper - point.re) _ horizontal
      calc
        _ = box.xUpper - ((box.xUpper - point.re) / (box.xUpper - box.xLower)) *
            (box.xUpper - box.xLower) := by ring1
        _ = point.re := by rewrite [paid]; ring1
    · change box.yUpper + (((box.xUpper - point.re) / (box.xUpper - box.xLower)) *
        (box.yUpper - box.yUpper) + 0 * (box.xLower - box.xUpper)) = point.im
      exact (by ring1 : _ = box.yUpper).trans onSide.symm
  · intro onSide
    apply Data.Gaussian.Basic.ext
    · change box.xLower + (((box.yUpper - point.im) / (box.yUpper - box.yLower)) *
        (box.xLower - box.xLower) - 0 * (box.yLower - box.yUpper)) = point.re
      exact (by ring1 : _ = box.xLower).trans onSide.symm
    · change box.yUpper + (((box.yUpper - point.im) / (box.yUpper - box.yLower)) *
        (box.yLower - box.yUpper) + 0 * (box.xLower - box.xLower)) = point.im
      have paid := Fraction.Field.div_mul_cancel_of_ne (box.yUpper - point.im) _ vertical
      calc
        _ = box.yUpper - ((box.yUpper - point.im) / (box.yUpper - box.yLower)) *
            (box.yUpper - box.yLower) := by ring1
        _ = point.im := by rewrite [paid]; ring1

/-- Every point of a closed box outside its interior lies on an original oriented side.

The returned side and unit parameter use the original box, including when
one or both coordinate intervals collapse. Division occurs only on a strictly
positive interval; a point box uses the initial corner at time zero.
-/
theorem boundary_side (box : Box) (point : Canonical) (inside : box.Contains point)
    (boundary : ¬ box.StrictContains point) :
    ∃ side : Fin 4, ∃ time : Rational, 0 ≤ time ∧ time ≤ 1 ∧
      Affine.line (sideStart box side) (sideFinish box side - sideStart box side) time = point := by
  by_cases xEqual : box.xLower = box.xUpper
  · have pointX : point.re = box.xUpper :=
      Fraction.Order.Basic.le_antisymm _ _ inside.2.1 (xEqual ▸ inside.1)
    by_cases yEqual : box.yLower = box.yUpper
    · have pointY : point.im = box.yLower :=
        Fraction.Order.Basic.le_antisymm _ _ (yEqual.symm ▸ inside.2.2.2) inside.2.2.1
      refine ⟨0, 0, by decide, by decide, ?_⟩
      apply Data.Gaussian.Basic.ext
      · change box.xLower + (0 * (box.xUpper - box.xLower) - 0 * (box.yLower - box.yLower)) = point.re
        calc
          _ = box.xLower := by ring1
          _ = point.re := xEqual.trans pointX.symm
      · change box.yLower + (0 * (box.yLower - box.yLower) + 0 * (box.xUpper - box.xLower)) = point.im
        exact (by ring1 : _ = box.yLower).trans pointY.symm
    · have yPositive : box.yLower < box.yUpper := lt_of_le_of_ne box.y_valid yEqual
      let time := (point.im - box.yLower) / (box.yUpper - box.yLower)
      have bounds := Field.fraction_inside yPositive ⟨inside.2.2.1, inside.2.2.2⟩
      refine ⟨1, time, bounds.1, bounds.2, ?_⟩
      apply Data.Gaussian.Basic.ext
      · change box.xUpper + (time * (box.xUpper - box.xUpper) - 0 * (box.yUpper - box.yLower)) = point.re
        exact (by ring1 : _ = box.xUpper).trans pointX.symm
      · change box.yLower + (time * (box.yUpper - box.yLower) + 0 * (box.xUpper - box.xUpper)) = point.im
        dsimp only [time]
        rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ (Arithmetic.sub_pos_direct yPositive).ne']
        ring1
  · have xPositive : box.xLower < box.xUpper := lt_of_le_of_ne box.x_valid xEqual
    by_cases yEqual : box.yLower = box.yUpper
    · have pointY : point.im = box.yLower :=
        Fraction.Order.Basic.le_antisymm _ _ (yEqual.symm ▸ inside.2.2.2) inside.2.2.1
      let time := (point.re - box.xLower) / (box.xUpper - box.xLower)
      have bounds := Field.fraction_inside xPositive ⟨inside.1, inside.2.1⟩
      refine ⟨0, time, bounds.1, bounds.2, ?_⟩
      apply Data.Gaussian.Basic.ext
      · change box.xLower + (time * (box.xUpper - box.xLower) - 0 * (box.yLower - box.yLower)) = point.re
        dsimp only [time]
        rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ (Arithmetic.sub_pos_direct xPositive).ne']
        ring1
      · change box.yLower + (time * (box.yLower - box.yLower) + 0 * (box.xUpper - box.xLower)) = point.im
        exact (by ring1 : _ = box.yLower).trans pointY.symm
    · have yPositive : box.yLower < box.yUpper := lt_of_le_of_ne box.y_valid yEqual
      have proper : box.Proper := ⟨xPositive, yPositive⟩
      by_cases bottom : point.im = box.yLower
      · have bounds := Field.fraction_inside xPositive ⟨inside.1, inside.2.1⟩
        exact ⟨0, sideParameter box 0 point, bounds.1, bounds.2,
          line_sideParameter box proper 0 point bottom⟩
      by_cases right : point.re = box.xUpper
      · have bounds := Field.fraction_inside yPositive ⟨inside.2.2.1, inside.2.2.2⟩
        exact ⟨1, sideParameter box 1 point, bounds.1, bounds.2,
          line_sideParameter box proper 1 point right⟩
      by_cases top : point.im = box.yUpper
      · have positive := Arithmetic.sub_pos_direct xPositive
        have lower := Field.div_nonneg_direct (Arithmetic.sub_nonneg_direct inside.2.1) positive.le
        have upper : (box.xUpper - point.re) / (box.xUpper - box.xLower) ≤ 1 := by
          apply (Field.div_le_iff_pos positive).mpr
          exact (Arithmetic.sub_le_sub_left_direct inside.1 box.xUpper).trans_eq (by ring1)
        exact ⟨2, sideParameter box 2 point, lower, upper, line_sideParameter box proper 2 point top⟩
      by_cases left : point.re = box.xLower
      · have positive := Arithmetic.sub_pos_direct yPositive
        have lower := Field.div_nonneg_direct (Arithmetic.sub_nonneg_direct inside.2.2.2) positive.le
        have upper : (box.yUpper - point.im) / (box.yUpper - box.yLower) ≤ 1 := by
          apply (Field.div_le_iff_pos positive).mpr
          exact (Arithmetic.sub_le_sub_left_direct inside.2.2.1 box.yUpper).trans_eq (by ring1)
        exact ⟨3, sideParameter box 3 point, lower, upper, line_sideParameter box proper 3 point left⟩
      · exact (boundary ⟨lt_of_le_of_ne inside.1 (Ne.symm left),
          lt_of_le_of_ne inside.2.1 right,
          lt_of_le_of_ne inside.2.2.1 (Ne.symm bottom),
          lt_of_le_of_ne inside.2.2.2 top⟩).elim

end Purelib.Geometry.Rational.Box.Gaussian.Corners

end
