module

meta import Purelib.Elab.ConstructiveInjectivity
public import Purelib.Geometry.Plane.Metric.UpperHalfPlane
public import Purelib.Data.Gaussian.Field
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Tactic.Ring

/-! Rational Möbius transformations of the upper half-plane. -/

public section

namespace Purelib.Geometry.Plane.Metric.UpperHalfPlane

open Purelib.Data
open Purelib.Data.Gaussian
open Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order.Arithmetic (mul_pos_direct)

set_option genInjectivity false in
/-- A real rational fractional linear transformation with positive determinant. -/
structure Mobius where
  /-- Upper left coefficient. -/ a : Rational
  /-- Upper right coefficient. -/ b : Rational
  /-- Lower left coefficient. -/ c : Rational
  /-- Lower right coefficient. -/ d : Rational
  /-- The transformation preserves the positive half-plane. -/ positive : 0 < a * d - b * c

constructive_injectivity Mobius

namespace Mobius

/-- The determinant of the retained rational coefficients. -/
@[expose] def determinant (map : Mobius) : Rational := map.a * map.d - map.b * map.c

/-- The affine numerator of the retained fraction. -/
@[expose] def numerator (map : Mobius) (z : Canonical) : Canonical :=
  (⟨map.a, 0⟩ : Canonical) * z + (⟨map.b, 0⟩ : Canonical)

/-- The affine denominator of the retained fraction. -/
@[expose] def denominator (map : Mobius) (z : Canonical) : Canonical :=
  (⟨map.c, 0⟩ : Canonical) * z + (⟨map.d, 0⟩ : Canonical)

/-- Apply the original rational fractional transformation. -/
@[expose] def apply (map : Mobius) (z : Canonical) : Canonical :=
  map.numerator z / map.denominator z

/-- The identity Möbius transformation. -/
@[expose] def id : Mobius :=
  ⟨1, 0, 0, 1, by decide +kernel⟩

/-- Composition of two positive-determinant Möbius transformations by matrix product. -/
@[expose] def comp (outer inner : Mobius) : Mobius :=
  ⟨outer.a * inner.a + outer.b * inner.c,
   outer.a * inner.b + outer.b * inner.d,
   outer.c * inner.a + outer.d * inner.c,
   outer.c * inner.b + outer.d * inner.d,
   by
     have detMul : (outer.a * inner.a + outer.b * inner.c) * (outer.c * inner.b + outer.d * inner.d) -
         (outer.a * inner.b + outer.b * inner.d) * (outer.c * inner.a + outer.d * inner.c) =
         (outer.a * outer.d - outer.b * outer.c) * (inner.a * inner.d - inner.b * inner.c) := by
       ring1
     rw [detMul]
     exact mul_pos_direct outer.positive inner.positive⟩

/-- The adjugate inverse of a positive-determinant Möbius transformation. -/
@[expose] def inv (map : Mobius) : Mobius :=
  ⟨map.d, -map.b, -map.c, map.a, by
    have detEq : map.d * map.a - (-map.b) * (-map.c) = map.a * map.d - map.b * map.c := by ring1
    rw [detEq]
    exact map.positive⟩

/-- The identity Möbius transformation fixes every point. -/
theorem apply_id (z : Canonical) : id.apply z = z := by
  have num : id.numerator z = z := by
    apply Basic.ext <;> simp only [id, numerator, Basic.add_re, Basic.add_im, Basic.mul_re, Basic.mul_im] <;> ring1
  have den : id.denominator z = 1 := by
    apply Basic.ext <;> simp only [id, denominator, Basic.add_re, Basic.add_im, Basic.mul_re, Basic.mul_im,
      Basic.one_re, Basic.one_im] <;> ring1
  change id.numerator z * (id.denominator z)⁻¹ = z
  rw [num, den, Gaussian.Field.inv_eq, Gaussian.Field.inv_one_direct, mul_one]

/-- The denominator has no zero at positive height. -/
theorem denominator_ne_zero (map : Mobius) {z : Canonical} (height : 0 < z.im) :
    map.denominator z ≠ 0 := by
  intro vanished
  have imag := congrArg Canonical.im vanished
  have cz : map.c * z.im = 0 := by
    change (_ * _ + _ * _) + 0 = 0 at imag
    exact (show map.c * z.im = (map.c * z.im + 0 * z.re) + 0 by ring1).trans imag
  have cZero : map.c = 0 := by
    apply Fraction.Field.mul_right_cancel_of_ne height.ne'
    rw [cz, Fraction.Field.zero_mul_direct]
  have real := congrArg Canonical.re vanished
  have dZero : map.d = 0 := by
    change (map.c * z.re - 0 * z.im) + map.d = 0 at real
    rw [cZero] at real
    exact (show map.d = (0 * z.re - 0 * z.im) + map.d by ring1).trans real
  have positive := map.positive
  rw [cZero, dZero, Fraction.Field.mul_zero_direct, Fraction.Field.mul_zero_direct, sub_self] at positive
  exact positive.2 (Fraction.Order.Basic.le_refl 0)

/-- Clearing the squared denominator gives the exact transformed height. -/
theorem height_mul (map : Mobius) {z : Canonical} (height : 0 < z.im) :
    (map.apply z).im * Norm.Basic.normSq (map.denominator z) = map.determinant * z.im := by
  let den := Norm.Basic.normSq (map.denominator z)
  have denNonzero : den ≠ 0 := (Norm.Basic.normSq_pos (map.denominator_ne_zero height)).ne'
  change ((map.numerator z) * (map.denominator z)⁻¹).im * den = _
  rw [Gaussian.Field.inv_eq, Basic.mul_im]
  change ((map.numerator z).re * (- (map.denominator z).im / den) +
    (map.numerator z).im * ((map.denominator z).re / den)) * den = _
  calc
    _ = (map.numerator z).re * (-(map.denominator z).im / den * den) +
        (map.numerator z).im * ((map.denominator z).re / den * den) := by ring1
    _ = _ := by
      rw [Fraction.Field.div_mul_cancel_of_ne _ _ denNonzero,
        Fraction.Field.div_mul_cancel_of_ne _ _ denNonzero]
      simp only [numerator, denominator, determinant, Basic.add_re, Basic.add_im,
        Basic.mul_re, Basic.mul_im]
      ring1

/-- The new height is the old height times the determinant over denominator quadrance. -/
theorem height_eq (map : Mobius) {z : Canonical} (height : 0 < z.im) :
    (map.apply z).im = map.determinant * z.im / Norm.Basic.normSq (map.denominator z) := by
  have nonzero := (Norm.Basic.normSq_pos (map.denominator_ne_zero height)).ne'
  apply Fraction.Field.mul_right_cancel_of_ne nonzero
  rw [map.height_mul height, Fraction.Field.div_mul_cancel_of_ne _ _ nonzero]

/-- Positive height is preserved. -/
theorem height_pos (map : Mobius) {z : Canonical} (height : 0 < z.im) :
    0 < (map.apply z).im := by
  rw [map.height_eq height]
  exact Fraction.Order.Field.div_pos_direct (mul_pos_direct map.positive height)
    (Norm.Basic.normSq_pos (map.denominator_ne_zero height))

/-- Matrix-product composition matches sequential application on the upper half-plane. -/
theorem apply_comp (outer inner : Mobius) {z : Canonical} (height : 0 < z.im) :
    (outer.comp inner).apply z = outer.apply (inner.apply z) := by
  have hDenInner := inner.denominator_ne_zero height
  have hDenComp := (outer.comp inner).denominator_ne_zero height
  have hDenOuter := outer.denominator_ne_zero (inner.height_pos height)
  have hCancel : inner.apply z * inner.denominator z = inner.numerator z := by
    change inner.numerator z * (inner.denominator z)⁻¹ * inner.denominator z = inner.numerator z
    rw [mul_assoc, Gaussian.Field.inv_eq, Gaussian.Field.inv_mul _ hDenInner, mul_one]
  have hNum : outer.numerator (inner.apply z) * inner.denominator z = (outer.comp inner).numerator z := by
    calc
      outer.numerator (inner.apply z) * inner.denominator z
          = (⟨outer.a, 0⟩ : Canonical) * (inner.apply z * inner.denominator z) +
            (⟨outer.b, 0⟩ : Canonical) * inner.denominator z := by
            unfold numerator; ring1
      _ = (⟨outer.a, 0⟩ : Canonical) * inner.numerator z + (⟨outer.b, 0⟩ : Canonical) * inner.denominator z := by
            rw [hCancel]
      _ = (outer.comp inner).numerator z := by
            apply Basic.ext <;> simp only [comp, numerator, denominator, Basic.add_re, Basic.add_im,
              Basic.mul_re, Basic.mul_im] <;> ring1
  have hDen : outer.denominator (inner.apply z) * inner.denominator z = (outer.comp inner).denominator z := by
    calc
      outer.denominator (inner.apply z) * inner.denominator z
          = (⟨outer.c, 0⟩ : Canonical) * (inner.apply z * inner.denominator z) +
            (⟨outer.d, 0⟩ : Canonical) * inner.denominator z := by
            unfold denominator; ring1
      _ = (⟨outer.c, 0⟩ : Canonical) * inner.numerator z + (⟨outer.d, 0⟩ : Canonical) * inner.denominator z := by
            rw [hCancel]
      _ = (outer.comp inner).denominator z := by
            apply Basic.ext <;> simp only [comp, numerator, denominator, Basic.add_re, Basic.add_im,
              Basic.mul_re, Basic.mul_im] <;> ring1
  apply Gaussian.Field.mul_right_cancel_of_ne (Gaussian.Field.mul_ne_zero_direct hDenComp hDenOuter)
  have lhsEq : (outer.comp inner).apply z * ((outer.comp inner).denominator z * outer.denominator (inner.apply z)) =
      (outer.comp inner).numerator z * outer.denominator (inner.apply z) := by
    change (outer.comp inner).numerator z * ((outer.comp inner).denominator z)⁻¹ *
      ((outer.comp inner).denominator z * outer.denominator (inner.apply z)) = _
    calc
      _ = (outer.comp inner).numerator z *
          (((outer.comp inner).denominator z)⁻¹ * (outer.comp inner).denominator z) *
          outer.denominator (inner.apply z) := by ring1
      _ = (outer.comp inner).numerator z * outer.denominator (inner.apply z) := by
          rw [Gaussian.Field.inv_eq, Gaussian.Field.inv_mul _ hDenComp, mul_one]
  have rhsEq : outer.apply (inner.apply z) * ((outer.comp inner).denominator z * outer.denominator (inner.apply z)) =
      outer.numerator (inner.apply z) * (outer.comp inner).denominator z := by
    change outer.numerator (inner.apply z) * (outer.denominator (inner.apply z))⁻¹ *
      ((outer.comp inner).denominator z * outer.denominator (inner.apply z)) = _
    calc
      _ = outer.numerator (inner.apply z) *
          ((outer.denominator (inner.apply z))⁻¹ * outer.denominator (inner.apply z)) *
          (outer.comp inner).denominator z := by ring1
      _ = outer.numerator (inner.apply z) * (outer.comp inner).denominator z := by
          rw [Gaussian.Field.inv_eq, Gaussian.Field.inv_mul _ hDenOuter, mul_one]
  rw [lhsEq, rhsEq]
  apply Gaussian.Field.mul_right_cancel_of_ne hDenInner
  calc
    (outer.comp inner).numerator z * outer.denominator (inner.apply z) * inner.denominator z
        = (outer.comp inner).numerator z * (outer.denominator (inner.apply z) * inner.denominator z) := by ring1
    _ = (outer.numerator (inner.apply z) * inner.denominator z) * (outer.comp inner).denominator z := by
        rw [hDen, ← hNum]
    _ = outer.numerator (inner.apply z) * (outer.comp inner).denominator z * inner.denominator z := by ring1

/-- The adjugate inverse cancels application on the upper half-plane. -/
theorem apply_inv (map : Mobius) {z : Canonical} (height : 0 < z.im) :
    map.inv.apply (map.apply z) = z := by
  rw [← apply_comp map.inv map height]
  have hDet : (⟨map.determinant, 0⟩ : Canonical) ≠ 0 := fun zero =>
    map.positive.ne' (congrArg Canonical.re zero)
  have hNum : (map.inv.comp map).numerator z = (⟨map.determinant, 0⟩ : Canonical) * z := by
    apply Basic.ext <;> simp only [inv, comp, numerator, determinant, Basic.add_re, Basic.add_im,
      Basic.mul_re, Basic.mul_im] <;> ring1
  have hDen : (map.inv.comp map).denominator z = (⟨map.determinant, 0⟩ : Canonical) := by
    apply Basic.ext <;> simp only [inv, comp, denominator, determinant, Basic.add_re, Basic.add_im,
      Basic.mul_re, Basic.mul_im] <;> ring1
  change (map.inv.comp map).numerator z * ((map.inv.comp map).denominator z)⁻¹ = z
  rw [hNum, hDen]
  calc
    (⟨map.determinant, 0⟩ : Canonical) * z * (⟨map.determinant, 0⟩ : Canonical)⁻¹
        = z * ((⟨map.determinant, 0⟩ : Canonical) * (⟨map.determinant, 0⟩ : Canonical)⁻¹) := by ring1
    _ = z := by rw [Gaussian.Field.inv_eq, Gaussian.Field.mul_inv _ hDet, mul_one]

/-- The difference of two images has the original cross-product denominator. -/
theorem difference (map : Mobius) {z w : Canonical} (hz : 0 < z.im) (hw : 0 < w.im) :
    map.apply z - map.apply w =
      ((⟨map.determinant, 0⟩ : Canonical) * (z - w)) / (map.denominator z * map.denominator w) := by
  unfold apply
  rw [Gaussian.Field.div_sub_div _ _ _ _ (map.denominator_ne_zero hz) (map.denominator_ne_zero hw)]
  congr 1
  apply Basic.ext <;> simp only [numerator, denominator, determinant, Basic.add_re, Basic.add_im,
    Basic.sub_re, Basic.sub_im, Basic.mul_re, Basic.mul_im] <;> ring1

/-- The tangent map uses the exact difference coefficient with both base points equal. -/
@[expose] def tangent (map : Mobius) (z direction : Canonical) : Canonical :=
  ((⟨map.determinant, 0⟩ : Canonical) * direction) / (map.denominator z * map.denominator z)

/-- Clearing the scale of the image of a chord or tangent gives its original quadrance times
the squared determinant. -/
private theorem scaled_quadrance (map : Mobius) {z w : Canonical} (hz : 0 < z.im) (hw : 0 < w.im)
    (direction : Canonical) :
    let n := Norm.Basic.normSq (map.denominator z)
    let m := Norm.Basic.normSq (map.denominator w)
    Norm.Basic.normSq (((⟨map.determinant, 0⟩ : Canonical) * direction) /
      (map.denominator z * map.denominator w)) * (n * m) =
      map.determinant ^ 2 * Norm.Basic.normSq direction := by
  have nz := map.denominator_ne_zero hz
  have nw := map.denominator_ne_zero hw
  dsimp only
  rw [Gaussian.Field.normSq_div _ _ (Gaussian.Field.mul_ne_zero_direct nz nw),
    Norm.Basic.normSq_mul, Norm.Basic.normSq_mul, ← Fraction.Field.div_eq_mul_inv_direct,
    Fraction.Field.div_mul_cancel_of_ne _ _ (Fraction.Field.mul_ne_zero_direct
      (Norm.Basic.normSq_pos nz).ne' (Norm.Basic.normSq_pos nw).ne')]
  change (map.determinant ^ 2 + (0 : Rational) ^ 2) * Norm.Basic.normSq direction = _
  ring1

/-- The product of transformed heights has the same denominator scale as chord quadrance. -/
private theorem scaled_heights (map : Mobius) {z w : Canonical} (hz : 0 < z.im) (hw : 0 < w.im) :
    (map.apply z).im * (map.apply w).im *
      (Norm.Basic.normSq (map.denominator z) * Norm.Basic.normSq (map.denominator w)) =
      map.determinant ^ 2 * (z.im * w.im) := by
  calc
    _ = ((map.apply z).im * Norm.Basic.normSq (map.denominator z)) *
        ((map.apply w).im * Norm.Basic.normSq (map.denominator w)) := by ring1
    _ = _ := by
      rw [map.height_mul hz, map.height_mul hw]
      ring1

/-- The two common scales cancel in the ratio of the original quantities. -/
private theorem ratio_eq {imageNum imageDen originalNum originalDen scale detSq : Rational}
    (imageDenNonzero : imageDen ≠ 0) (originalDenNonzero : originalDen ≠ 0) (scaleNonzero : scale ≠ 0)
    (num : imageNum * scale = detSq * originalNum)
    (den : imageDen * scale = detSq * originalDen) :
    imageNum / imageDen = originalNum / originalDen := by
  apply Fraction.Field.div_eq_div_of_cross_mul imageDenNonzero originalDenNonzero
  apply Fraction.Field.mul_right_cancel_of_ne scaleNonzero
  calc
    _ = (imageNum * scale) * originalDen := by ring1
    _ = originalNum * (imageDen * scale) := by
      rw [num, den]
      ring1
    _ = _ := by ring1

/-- Squared chord displacement divided by the product of the two heights. -/
@[expose] def separation (z w : Canonical) : Rational :=
  Norm.Basic.normSq (z - w) / (z.im * w.im)

/-- The rational two-point invariant is preserved by every positive-determinant Möbius transformation. -/
theorem separation_eq (map : Mobius) {z w : Canonical} (hz : 0 < z.im) (hw : 0 < w.im) :
    separation (map.apply z) (map.apply w) = separation z w := by
  unfold separation
  apply ratio_eq (mul_pos_direct (map.height_pos hz) (map.height_pos hw)).ne'
    (mul_pos_direct hz hw).ne' (mul_pos_direct
      (Norm.Basic.normSq_pos (map.denominator_ne_zero hz))
      (Norm.Basic.normSq_pos (map.denominator_ne_zero hw))).ne'
  · rw [map.difference hz hw]
    exact map.scaled_quadrance hz hw _
  · exact map.scaled_heights hz hw

/-- The coordinate form of the metric reads tangent quadrance divided by the squared height. -/
private theorem metric_quadrance (z direction : Canonical) (height : z.im ≠ 0) :
    (metric.formAt ⟨z.re, z.im⟩).quadrance ⟨direction.re, direction.im⟩ =
      Norm.Basic.normSq direction / (z.im * z.im) := by
  rw [formAt ⟨z.re, z.im⟩ height, Gram.quadrance, Gram.pairing, Gram.ofCoefficients_matrix,
    Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_mul_direct]
  change _ = (direction.re ^ 2 + direction.im ^ 2) * (z.im⁻¹ * z.im⁻¹)
  ring1

/-- The exact rational tangent map preserves the upper-half-plane metric quadrance. -/
theorem tangent_quadrance_eq (map : Mobius) {z : Canonical} (height : 0 < z.im) (direction : Canonical) :
    (metric.formAt ⟨(map.apply z).re, (map.apply z).im⟩).quadrance
      ⟨(map.tangent z direction).re, (map.tangent z direction).im⟩ =
    (metric.formAt ⟨z.re, z.im⟩).quadrance ⟨direction.re, direction.im⟩ := by
  rw [metric_quadrance _ _ (map.height_pos height).ne', metric_quadrance _ _ height.ne']
  apply ratio_eq (mul_pos_direct (map.height_pos height) (map.height_pos height)).ne'
    (mul_pos_direct height height).ne' (mul_pos_direct
      (Norm.Basic.normSq_pos (map.denominator_ne_zero height))
      (Norm.Basic.normSq_pos (map.denominator_ne_zero height))).ne'
  · exact map.scaled_quadrance height height direction
  · exact map.scaled_heights height height

end Mobius

end Purelib.Geometry.Plane.Metric.UpperHalfPlane

end
