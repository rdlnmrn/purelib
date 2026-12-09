module

public import Purelib.Geometry.Rational.Affine.Triangle
public import Purelib.Geometry.Rational.Box.Square.Centered
public import Purelib.Data.Gaussian.Components.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# Axis-aligned right triangles in a retained centered square

The original Gaussian center and one nonnegative step determine the east
and north vertices. Their exact edge quadrances and determinant use that
same scalar step, and the original square contains both vertices when
the step is bounded by its retained radius. Explicit rational clocks also
cover each positive-width unit-height rectangle by its two oriented fans.
-/

public section

namespace Purelib.Geometry.Rational.Affine.Triangle.Right

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat
open Fraction.Order

/-- The Gaussian vertex one retained step east of the original center. -/
@[expose] def east (center : Canonical) (step : Fraction.Rational) : Canonical :=
  Components.Basic.point (center.re + step) center.im

/-- The Gaussian vertex one retained step north of the original center. -/
@[expose] def north (center : Canonical) (step : Fraction.Rational) : Canonical :=
  Components.Basic.point center.re (center.im + step)

/-- The directed east edge has exact quadrance equal to the square of its same step. -/
theorem east_normSq (center : Canonical) (step : Fraction.Rational) :
    normSq (east center step - center) = step ^ 2 := by
  unfold east Components.Basic.point normSq
  simp only [Gaussian.Basic.sub_re, Gaussian.Basic.sub_im]
  ring1

/-- The directed north edge has exact quadrance equal to the square of its same step. -/
theorem north_normSq (center : Canonical) (step : Fraction.Rational) :
    normSq (north center step - center) = step ^ 2 := by
  unfold north Components.Basic.point normSq
  simp only [Gaussian.Basic.sub_re, Gaussian.Basic.sub_im]
  ring1

/-- The original center, east vertex and north vertex have determinant equal to their squared step. -/
theorem determinant (center : Canonical) (step : Fraction.Rational) :
    Triangle.determinant center (east center step) (north center step) = step ^ 2 := by
  unfold Triangle.determinant east north Components.Basic.point
  ring1

/-- The original centered square contains its center and both vertices at every bounded nonnegative step. -/
theorem inside (center : Canonical) {radius step : Fraction.Rational}
    (radiusNonnegative : 0 ≤ radius) (stepNonnegative : 0 ≤ step) (bounded : step ≤ radius) :
    (Box.Square.Centered.Affine.centeredSquare center radius radiusNonnegative).Contains center ∧
    (Box.Square.Centered.Affine.centeredSquare center radius radiusNonnegative).Contains (east center step) ∧
    (Box.Square.Centered.Affine.centeredSquare center radius radiusNonnegative).Contains (north center step) := by
  have lower (coordinate : Fraction.Rational) : coordinate - radius ≤ coordinate :=
    (Arithmetic.sub_le_sub_left_direct radiusNonnegative coordinate).trans_eq (by ring1)
  have upper (coordinate : Fraction.Rational) : coordinate ≤ coordinate + radius :=
    (show coordinate = coordinate + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl _) radiusNonnegative)
  have shiftedLower (coordinate : Fraction.Rational) : coordinate - radius ≤ coordinate + step :=
    (lower coordinate).trans ((show coordinate = coordinate + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl _) stepNonnegative))
  have shiftedUpper (coordinate : Fraction.Rational) : coordinate + step ≤ coordinate + radius :=
    Arithmetic.add_le_add_direct (Basic.le_refl _) bounded
  exact ⟨⟨lower _, upper _, lower _, upper _⟩,
    ⟨⟨shiftedLower _, shiftedUpper _, lower _, upper _⟩,
      ⟨lower _, upper _, shiftedLower _, shiftedUpper _⟩⟩⟩

/-- Every point of a positive-width unit-height rectangle lies in one of its two oriented fans.

The first fan runs from the upper-left corner to the right vertical side;
the second runs from the lower-right corner to the left vertical side.
Explicit normalized horizontal coordinates determine both unit clocks.
At either zero outer clock, a direct apex witness avoids division by zero.
-/
theorem rectangle_fans {x0 x1 : Fraction.Rational} (ordered : x0 < x1) (point : Canonical)
    (horizontal : x0 ≤ point.re ∧ point.re ≤ x1) (vertical : 0 ≤ point.im ∧ point.im ≤ 1) :
    (∃ outer inner : Fraction.Rational, (0 ≤ outer ∧ outer ≤ 1) ∧ (0 ≤ inner ∧ inner ≤ 1) ∧
      line ⟨x0, 1⟩ (⟨x1, inner⟩ - ⟨x0, 1⟩) outer = point) ∨
    (∃ outer inner : Fraction.Rational, (0 ≤ outer ∧ outer ≤ 1) ∧ (0 ≤ inner ∧ inner ≤ 1) ∧
      line ⟨x1, 0⟩ (⟨x0, inner⟩ - ⟨x1, 0⟩) outer = point) := by
  let width := x1 - x0
  let u := (point.re - x0) / width
  let v := 1 - u
  have widthPositive : 0 < width := Arithmetic.sub_pos_direct ordered
  have uUnit : 0 ≤ u ∧ u ≤ 1 := Field.fraction_inside ordered horizontal
  have vUnit : 0 ≤ v ∧ v ≤ 1 :=
    ⟨Arithmetic.sub_nonneg_direct uUnit.2,
      (Arithmetic.sub_le_sub_left_direct uUnit.1 1).trans_eq (by ring1)⟩
  have product : width * u = point.re - x0 :=
    (show width * u = u * width by ring1).trans
      (Fraction.Field.div_mul_cancel_of_ne (point.re - x0) width widthPositive.ne')
  have upperHorizontal : x0 + (x1 - x0) * u = point.re :=
    (congrArg (fun value : Fraction.Rational => x0 + value) product).trans (by ring1)
  have lowerHorizontal : x1 - (x1 - x0) * v = point.re :=
    (show x1 - (x1 - x0) * v = x0 + (x1 - x0) * u by dsimp only [v]; ring1).trans
      upperHorizontal
  have upperPoint (outer inner : Fraction.Rational) :
      line (⟨x0, 1⟩ : Canonical) (⟨x1, inner⟩ - ⟨x0, 1⟩) outer =
        ⟨x0 + (x1 - x0) * outer, 1 - outer + outer * inner⟩ := by
    apply Gaussian.Basic.ext <;>
      simp only [-eq_self, -iff_self, line, Gaussian.Basic.add_re, Gaussian.Basic.add_im,
        Gaussian.Basic.sub_re, Gaussian.Basic.sub_im, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im,
        Gaussian.Cast.ofCoordinate_re, Gaussian.Cast.ofCoordinate_im] <;> ring1
  have lowerPoint (outer inner : Fraction.Rational) :
      line (⟨x1, 0⟩ : Canonical) (⟨x0, inner⟩ - ⟨x1, 0⟩) outer =
        ⟨x1 - (x1 - x0) * outer, outer * inner⟩ := by
    apply Gaussian.Basic.ext <;>
      simp only [-eq_self, -iff_self, line, Gaussian.Basic.add_re, Gaussian.Basic.add_im,
        Gaussian.Basic.sub_re, Gaussian.Basic.sub_im, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im,
        Gaussian.Cast.ofCoordinate_re, Gaussian.Cast.ofCoordinate_im] <;> ring1
  by_cases below : point.im ≤ v
  · by_cases atApex : v = 0
    · have heightZero : point.im = 0 :=
        Basic.le_antisymm point.im 0 (below.trans_eq atApex) vertical.1
      have height : v * 0 = point.im := (show v * 0 = 0 by ring1).trans heightZero.symm
      exact Or.inr ⟨v, 0, vUnit, by constructor <;> decide,
        (lowerPoint v 0).trans (Gaussian.Basic.ext lowerHorizontal height)⟩
    · have positive : 0 < v := Arithmetic.lt_of_not_ge_direct
        (fun reverse => atApex (Basic.le_antisymm v 0 reverse vUnit.1))
      let inner := point.im / v
      have innerUnit : 0 ≤ inner ∧ inner ≤ 1 :=
        ⟨Field.div_nonneg_direct vertical.1 positive.le,
          (Field.div_le_iff_pos positive).mpr
            (below.trans_eq (show v = 1 * v by ring1))⟩
      have height : v * inner = point.im :=
        (show v * inner = inner * v by ring1).trans
          (Fraction.Field.div_mul_cancel_of_ne point.im v positive.ne')
      exact Or.inr ⟨v, inner, vUnit, innerUnit,
        (lowerPoint v inner).trans (Gaussian.Basic.ext lowerHorizontal height)⟩
  · have above : v ≤ point.im := (Arithmetic.lt_of_not_ge_direct below).le
    by_cases atApex : u = 0
    · have vOne : v = 1 :=
        (congrArg (fun value : Fraction.Rational => 1 - value) atApex).trans (by ring1)
      have heightOne : point.im = 1 :=
        Basic.le_antisymm point.im 1 vertical.2 (vOne.symm.trans_le above)
      have height : 1 - u + u * 0 = point.im :=
        (show 1 - u + u * 0 = v by dsimp only [v]; ring1).trans (vOne.trans heightOne.symm)
      exact Or.inl ⟨u, 0, uUnit, by constructor <;> decide,
        (upperPoint u 0).trans (Gaussian.Basic.ext upperHorizontal height)⟩
    · have positive : 0 < u := Arithmetic.lt_of_not_ge_direct
        (fun reverse => atApex (Basic.le_antisymm u 0 reverse uUnit.1))
      let inner := (point.im - v) / u
      have numeratorUpper : point.im - v ≤ u :=
        (Arithmetic.sub_le_sub_right_direct vertical.2 v).trans_eq (by dsimp only [v]; ring1)
      have innerUnit : 0 ≤ inner ∧ inner ≤ 1 :=
        ⟨Field.div_nonneg_direct (Arithmetic.sub_nonneg_direct above) positive.le,
          (Field.div_le_iff_pos positive).mpr
            (numeratorUpper.trans_eq (show u = 1 * u by ring1))⟩
      have cancel : u * inner = point.im - v :=
        (show u * inner = inner * u by ring1).trans
          (Fraction.Field.div_mul_cancel_of_ne (point.im - v) u positive.ne')
      have height : 1 - u + u * inner = point.im :=
        (congrArg (fun value : Fraction.Rational => 1 - u + value) cancel).trans
          (by dsimp only [v]; ring1)
      exact Or.inl ⟨u, inner, uUnit, innerUnit,
        (upperPoint u inner).trans (Gaussian.Basic.ext upperHorizontal height)⟩

end Purelib.Geometry.Rational.Affine.Triangle.Right
