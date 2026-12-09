module

public import Purelib.Geometry.Rational.Box.Gaussian.Corners
import Purelib.Geometry.Rational.Box.Dimensions
import Purelib.Geometry.Rational.Affine
import Purelib.Data.Gaussian.Cast
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Exact two-clock coordinates in the lower-left diagonal box halves -/

namespace Purelib.Geometry.Rational.Box.Gaussian.Corners

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction.Order

/-- Parameterize the two native counterclockwise triangles along the lower-left to upper-right diagonal. -/
@[expose] public def trianglePoint (box : Box) (half : Fin 2) (outer inner : Fraction.Rational) : Canonical :=
  Fin.cases (Affine.Triangle.point (lowerLeft box) (lowerRight box) (upperRight box) outer inner)
    (fun _ => Affine.Triangle.point (lowerLeft box) (upperRight box) (upperLeft box) outer inner) half

/-- The ratio of nonnegative ordered coordinates is a unit clock and recovers the numerator. -/
private theorem unit_ratio {numerator denominator : Fraction.Rational}
    (nonnegative : 0 ≤ numerator) (ordered : numerator ≤ denominator) :
    (0 ≤ numerator / denominator ∧ numerator / denominator ≤ 1) ∧
      denominator * (numerator / denominator) = numerator := by
  have denominatorNonnegative := nonnegative.trans ordered
  by_cases zero : denominator = 0
  · have numeratorZero : numerator = 0 := Basic.le_antisymm _ _
      (ordered.trans_eq zero) nonnegative
    rw [zero, numeratorZero, Fraction.Field.div_zero_direct, Fraction.Field.zero_mul_direct]
    exact ⟨⟨by decide, by decide⟩, rfl⟩
  · have positive : 0 < denominator := ⟨denominatorNonnegative, fun opposite =>
      zero (Basic.le_antisymm _ _ opposite denominatorNonnegative)⟩
    have divided : numerator / denominator ≤ 1 := (Field.div_le_iff_pos positive).mpr
      (ordered.trans_eq (Fraction.Field.one_mul _).symm)
    exact ⟨⟨Field.div_nonneg_direct nonnegative denominatorNonnegative, divided⟩,
      (Fraction.Field.mul_comm _ _).trans (Fraction.Field.div_mul_cancel_of_ne _ _ zero)⟩

/-- Read the native lower triangle in terms of its two affine clocks. -/
private theorem lower_coordinates (box : Box) (outer inner : Fraction.Rational) :
    (trianglePoint box 0 outer inner).re = box.xLower + outer * box.widthX ∧
      (trianglePoint box 0 outer inner).im = box.yLower + (outer * inner) * box.widthY := by
  let point := Affine.Triangle.point (lowerLeft box) (lowerRight box) (upperRight box) outer inner
  change point.re = _ ∧ point.im = _
  constructor <;>
    (dsimp only [point, Affine.Triangle.point, Affine.line, lowerLeft, lowerRight, upperRight,
      Box.widthX, Box.widthY, Gaussian.Components.Basic.point]
     simp only [Gaussian.Basic.add_re, Gaussian.Basic.add_im, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im,
       Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Cast.ofCoordinate_re, Gaussian.Cast.ofCoordinate_im]
     ring1)

/-- Read the native upper triangle in terms of its two affine clocks. -/
private theorem upper_coordinates (box : Box) (outer inner : Fraction.Rational) :
    (trianglePoint box 1 outer inner).re = box.xLower + (outer - outer * inner) * box.widthX ∧
      (trianglePoint box 1 outer inner).im = box.yLower + outer * box.widthY := by
  let point := Affine.Triangle.point (lowerLeft box) (upperRight box) (upperLeft box) outer inner
  change point.re = _ ∧ point.im = _
  constructor <;>
    (dsimp only [point, Affine.Triangle.point, Affine.line, lowerLeft, upperRight, upperLeft,
      Box.widthX, Box.widthY, Gaussian.Components.Basic.point]
     simp only [Gaussian.Basic.add_re, Gaussian.Basic.add_im, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im,
       Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Cast.ofCoordinate_re, Gaussian.Cast.ofCoordinate_im]
     ring1)

/-- Find the actual diagonal half and two exact unit clocks of a contained point.

The box has strictly positive widths. One comparison of the normalized
coordinates chooses the lower or upper triangle, including its diagonal
and corners. The result records exact reconstruction from both clocks.
-/
public def triangleClocks (box : Box) (proper : box.Proper) (point : Canonical) (inside : box.Contains point) :
    (half : Fin 2) × (outer : {clock : Fraction.Rational // 0 ≤ clock ∧ clock ≤ 1}) ×
      {inner : Fraction.Rational // (0 ≤ inner ∧ inner ≤ 1) ∧ trianglePoint box half outer.val inner = point} := by
  let x := (point.re - box.xLower) / box.widthX
  let y := (point.im - box.yLower) / box.widthY
  have xUnit : 0 ≤ x ∧ x ≤ 1 := Field.fraction_inside proper.1 ⟨inside.1, inside.2.1⟩
  have yUnit : 0 ≤ y ∧ y ≤ 1 := Field.fraction_inside proper.2 ⟨inside.2.2.1, inside.2.2.2⟩
  have xRead : box.xLower + x * box.widthX = point.re := by
    have width := (Arithmetic.sub_pos_direct proper.1).ne'
    have scaled : x * box.widthX = point.re - box.xLower :=
      Fraction.Field.div_mul_cancel_of_ne _ _ width
    rw [scaled]
    ring1
  have yRead : box.yLower + y * box.widthY = point.im := by
    have width := (Arithmetic.sub_pos_direct proper.2).ne'
    have scaled : y * box.widthY = point.im - box.yLower :=
      Fraction.Field.div_mul_cancel_of_ne _ _ width
    rw [scaled]
    ring1
  if lower : y ≤ x then
    let inner := y / x
    have paid := unit_ratio yUnit.1 lower
    have position := lower_coordinates box x inner
    refine ⟨0, ⟨x, xUnit⟩, ⟨inner, paid.1, ?_⟩⟩
    exact Gaussian.Basic.ext (position.1.trans xRead)
      (position.2.trans ((congrArg (fun value => box.yLower + value * box.widthY) paid.2).trans yRead))
  else
    have upper : x ≤ y := (Basic.le_total x y).resolve_right lower
    let inner := (y - x) / y
    have paid := unit_ratio (Arithmetic.sub_nonneg_direct upper)
      ((Arithmetic.sub_le_sub_left_direct xUnit.1 y).trans_eq (by ring1))
    have position := upper_coordinates box y inner
    have restored : y - y * inner = x := by
      rw [paid.2]
      ring1
    refine ⟨1, ⟨y, yUnit⟩, ⟨inner, paid.1, ?_⟩⟩
    exact Gaussian.Basic.ext (position.1.trans
      ((congrArg (fun value => box.xLower + value * box.widthX) restored).trans xRead)) (position.2.trans yRead)

end Purelib.Geometry.Rational.Box.Gaussian.Corners
