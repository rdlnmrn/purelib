module

public import Purelib.Geometry.Rational.Box.Square.Collar
public import Purelib.Geometry.Rational.Box.Square.Cap
public import Purelib.Data.Gaussian.Scale
import Purelib.Geometry.Rational.Box.Square.Symmetric.Norm
import Purelib.Geometry.Rational.Box.Square.Centered
import Purelib.Geometry.Rational.Box.Segment
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Data.Gaussian.Cast
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# True reciprocal square sides in their original collar strips

The reciprocal of the original collar radius determines one positive source
square. Its actual inverse sides retain the four signed strip routes, rather
than the chords between inverse endpoints. Their radial multiples remain
in the original inner square, including the common zero apex.
-/

public section

namespace Purelib.Geometry.Rational.Box.Square.Collar

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Affine
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Scale (scale)

/-- The source-square half-width whose reciprocal side fits the original collar. -/
@[expose] def reciprocalRadius (collar : Collar) : Fraction.Rational := collar.radius⁻¹

/-- The original positive collar radius gives a positive reciprocal source radius. -/
theorem reciprocalRadius_positive (collar : Collar) : 0 < collar.reciprocalRadius :=
  Field.inv_pos_direct collar.positive

/-- Multiplying the two original reciprocal radii gives the exact unit. -/
theorem radius_mul_reciprocalRadius (collar : Collar) : collar.radius * collar.reciprocalRadius = 1 :=
  Fraction.Field.mul_inv_cancel collar.radius collar.positive.ne'

/-- Inverting the retained reciprocal radius recovers the same original collar radius. -/
private theorem reciprocalRadius_inverse (collar : Collar) : collar.reciprocalRadius⁻¹ = collar.radius := by
  apply Fraction.Field.mul_right_cancel_of_ne collar.reciprocalRadius_positive.ne'
  exact (Fraction.Field.inv_mul_cancel collar.reciprocalRadius collar.reciprocalRadius_positive.ne').trans
    collar.radius_mul_reciprocalRadius.symm

/-- The exact signed strip route of bottom, right, top and left reciprocal sides. -/
@[expose] def reciprocalSide (side : Fin 4) : Fin 4 :=
  if side.val = 0 then 2 else if side.val = 1 then 1 else if side.val = 2 then 0 else 3

/-- An actual source-square boundary point is separated from zero by the same positive radius.

The boundary quadrance is at least the square of the positive reciprocal
radius. A zero point would contradict that scalar lower bound.
-/
private theorem boundary_nonzero (collar : Collar) {point : Canonical}
    (boundary : Box.Boundary.OnBoxBoundary
      (Box.symmetric collar.reciprocalRadius collar.reciprocalRadius_positive.le) point) : point ≠ 0 := by
  have bound := (Symmetric.Norm.symmetric_boundary_norm_bounds collar.reciprocalRadius_positive.le boundary).1
  have positive := Arithmetic.pow_pos_direct collar.reciprocalRadius_positive 2
  intro zero
  have lower := Eq.mp (congrArg (fun value : Canonical =>
    collar.reciprocalRadius ^ 2 ≤ Gaussian.Norm.Basic.normSq value) zero) bound
  exact positive.2 (lower.trans_eq Gaussian.Norm.Basic.normSq_zero)

/-- The true inverse of a source-square boundary point lies in the same original inner square.

Inverting the positive boundary quadrance bounds the inverse point's
quadrance by the original collar radius squared. The centered-square
containment law then supplies both coordinate bounds.
-/
private theorem boundary_inverse_inside (collar : Collar) {point : Canonical}
    (boundary : Box.Boundary.OnBoxBoundary
      (Box.symmetric collar.reciprocalRadius collar.reciprocalRadius_positive.le) point) :
    collar.innerBox.Contains point⁻¹ := by
  have bound := (Symmetric.Norm.symmetric_boundary_norm_bounds collar.reciprocalRadius_positive.le boundary).1
  have inverted := Field.inv_le_inv_of_pos_direct
    (Arithmetic.pow_pos_direct collar.reciprocalRadius_positive 2) bound
  have power : (collar.reciprocalRadius ^ 2)⁻¹ = collar.radius ^ 2 :=
    (Fraction.Field.inv_pow_direct collar.reciprocalRadius 2).trans
      (congrArg (fun value : Fraction.Rational => value ^ 2) collar.reciprocalRadius_inverse)
  have inverseNorm : Gaussian.Norm.Basic.normSq point⁻¹ = (Gaussian.Norm.Basic.normSq point)⁻¹ :=
    (congrArg Gaussian.Norm.Basic.normSq (Gaussian.Field.inv_eq point)).trans
      (Gaussian.Field.normSq_inv point (collar.boundary_nonzero boundary))
  have actual : Gaussian.Norm.Basic.normSq point⁻¹ ≤ collar.radius ^ 2 :=
    inverseNorm.trans_le (inverted.trans_eq power)
  have centered := Box.Square.Centered.centeredBox_contains_of_normSq_sub_le
    (center := 0) (value := point⁻¹) collar.positive.le
      ((congrArg Gaussian.Norm.Basic.normSq (Gaussian.Basic.sub_zero point⁻¹)).trans_le actual)
  change 0 - collar.radius ≤ (point⁻¹).re ∧ (point⁻¹).re ≤ 0 + collar.radius ∧
    0 - collar.radius ≤ (point⁻¹).im ∧ (point⁻¹).im ≤ 0 + collar.radius at centered
  change -collar.radius ≤ (point⁻¹).re ∧ (point⁻¹).re ≤ collar.radius ∧
    -collar.radius ≤ (point⁻¹).im ∧ (point⁻¹).im ≤ collar.radius
  have lower : 0 - collar.radius = -collar.radius := by ring1
  have upper : 0 + collar.radius = collar.radius := Fraction.Field.zero_add _
  exact Eq.mp (congrArg₂ (fun low high : Fraction.Rational =>
    low ≤ (point⁻¹).re ∧ (point⁻¹).re ≤ high ∧ low ≤ (point⁻¹).im ∧ (point⁻¹).im ≤ high) lower upper) centered

/-- The same source boundary quadrance pays the exact positive strip-neck coordinate.

The source quadrance is at most twice the reciprocal radius squared.
Multiplication by the collar's half-radius neck reduces that upper bound
to the original reciprocal radius, with a positive denominator.
-/
private theorem boundary_normal_lower (collar : Collar) {point : Canonical}
    (boundary : Box.Boundary.OnBoxBoundary
      (Box.symmetric collar.reciprocalRadius collar.reciprocalRadius_positive.le) point) :
    collar.neck ≤ collar.reciprocalRadius / Gaussian.Norm.Basic.normSq point := by
  have upper := (Symmetric.Norm.symmetric_boundary_norm_bounds collar.reciprocalRadius_positive.le boundary).2
  have normPositive := Gaussian.Norm.Basic.normSq_pos (collar.boundary_nonzero boundary)
  apply (Field.le_div_iff_pos normPositive).mpr
  have multiplied := Arithmetic.mul_le_mul_of_nonneg_left_direct upper collar.neck_positive.le
  have paid : collar.neck * (2 * collar.reciprocalRadius ^ 2) = collar.reciprocalRadius := by
    change (collar.radius / 2) * (2 * collar.reciprocalRadius ^ 2) = _
    have twoCancel := Fraction.Field.div_mul_cancel_of_ne collar.radius 2 (by decide)
    calc
      (collar.radius / 2) * (2 * collar.reciprocalRadius ^ 2) =
          ((collar.radius / 2) * 2) * (collar.reciprocalRadius * collar.reciprocalRadius) := by ring1
      _ = (collar.radius * collar.reciprocalRadius) * collar.reciprocalRadius :=
        (congrArg (fun value : Fraction.Rational => value *
          (collar.reciprocalRadius * collar.reciprocalRadius)) twoCancel).trans (by ring1)
      _ = collar.reciprocalRadius :=
        (congrArg (fun value : Fraction.Rational => value * collar.reciprocalRadius)
          collar.radius_mul_reciprocalRadius).trans (Fraction.one_mul _)
  exact multiplied.trans_eq paid

/-- Each true reciprocal side lies in its original signed collar strip for every unit clock.

The original side remains an affine source segment before inversion.
Boundary quadrance supplies the common denominator bound; the original
fixed side coordinate determines the signed strip without a search.
-/
theorem reciprocal_edge_inside (collar : Collar) (side : Fin 4) {time : Fraction.Rational}
    (unit : 0 ≤ time ∧ time ≤ 1) :
    (collar.box (reciprocalSide side)).Contains (Square.edgePoint collar.reciprocalRadius side time)⁻¹ := by
  let point := Square.edgePoint collar.reciprocalRadius side time
  have boundary := Square.edgePoint_onBoundary collar.reciprocalRadius_positive.le side unit
  have inner := collar.boundary_inverse_inside boundary
  have refines : collar.innerBox.Refines collar.outerBox :=
    ⟨Arithmetic.neg_le_neg_direct collar.small.le, collar.small.le,
      Arithmetic.neg_le_neg_direct collar.small.le, collar.small.le⟩
  have outer := refines.contains inner
  have normal := collar.boundary_normal_lower boundary
  have real : (point⁻¹).re = point.re / Gaussian.Norm.Basic.normSq point := by
    rw [Gaussian.Field.inv_eq]
    rfl
  have imaginary : (point⁻¹).im = -point.im / Gaussian.Norm.Basic.normSq point := by
    rw [Gaussian.Field.inv_eq]
    rfl
  by_cases zero : side.val = 0
  · have same : side = 0 := Fin.ext zero
    subst side
    have coordinate : point.im = -collar.reciprocalRadius :=
      Segment.line_im_of_eq (corner collar.reciprocalRadius 0) (corner collar.reciprocalRadius 1) rfl time
    have signed : (point⁻¹).im = collar.reciprocalRadius / Gaussian.Norm.Basic.normSq point :=
      imaginary.trans (congrArg (fun value : Fraction.Rational => value / Gaussian.Norm.Basic.normSq point)
        ((congrArg (fun value : Fraction.Rational => -value) coordinate).trans (by ring1)))
    exact ⟨outer.1, outer.2.1, normal.trans_eq signed.symm, outer.2.2.2⟩
  by_cases one : side.val = 1
  · have same : side = 1 := Fin.ext one
    subst side
    have coordinate : point.re = collar.reciprocalRadius :=
      Segment.line_re_of_eq (corner collar.reciprocalRadius 1) (corner collar.reciprocalRadius 2) rfl time
    have signed := real.trans (congrArg (fun value : Fraction.Rational =>
      value / Gaussian.Norm.Basic.normSq point) coordinate)
    exact ⟨normal.trans_eq signed.symm, outer.2.1, outer.2.2.1, outer.2.2.2⟩
  by_cases two : side.val = 2
  · have same : side = 2 := Fin.ext two
    subst side
    have coordinate : point.im = collar.reciprocalRadius :=
      Segment.line_im_of_eq (corner collar.reciprocalRadius 2) (corner collar.reciprocalRadius 3) rfl time
    have signed : (point⁻¹).im = -(collar.reciprocalRadius / Gaussian.Norm.Basic.normSq point) :=
      imaginary.trans ((congrArg (fun value : Fraction.Rational => -value /
        Gaussian.Norm.Basic.normSq point) coordinate).trans (by
          rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
          ring1))
    exact ⟨outer.1, outer.2.1, outer.2.2.1,
      signed.trans_le (Arithmetic.neg_le_neg_direct normal)⟩
  have same : side = 3 := Fin.ext (by have bounded := side.isLt; omega0)
  subst side
  have coordinate : point.re = -collar.reciprocalRadius :=
    Segment.line_re_of_eq (corner collar.reciprocalRadius 3) (corner collar.reciprocalRadius 0) rfl time
  have signed : (point⁻¹).re = -(collar.reciprocalRadius / Gaussian.Norm.Basic.normSq point) :=
    real.trans ((congrArg (fun value : Fraction.Rational => value /
      Gaussian.Norm.Basic.normSq point) coordinate).trans (by
        rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
        ring1))
  exact ⟨outer.1, signed.trans_le (Arithmetic.neg_le_neg_direct normal), outer.2.2.1, outer.2.2.2⟩

/-- Every radial multiple of a true reciprocal side remains in the same original inner square.

The whole radial fan, including its common zero apex, stays inside the
original convex square. No reciprocal endpoint chord replaces the actual
source-side inverse.
-/
theorem reciprocal_radial_inside (collar : Collar) (side : Fin 4) {radial time : Fraction.Rational}
    (radialUnit : 0 ≤ radial ∧ radial ≤ 1) (timeUnit : 0 ≤ time ∧ time ≤ 1) :
    collar.innerBox.Contains (scale radial (Square.edgePoint collar.reciprocalRadius side time)⁻¹) := by
  have zero : collar.innerBox.Contains 0 :=
    ⟨(Arithmetic.neg_lt_neg_direct collar.positive).le, collar.positive.le,
      (Arithmetic.neg_lt_neg_direct collar.positive).le, collar.positive.le⟩
  have boundary := Square.edgePoint_onBoundary collar.reciprocalRadius_positive.le side timeUnit
  have actual := Box.contains_line zero (collar.boundary_inverse_inside boundary) radialUnit
  have same : line 0 ((Square.edgePoint collar.reciprocalRadius side time)⁻¹ - 0) radial =
      scale radial (Square.edgePoint collar.reciprocalRadius side time)⁻¹ := by
    apply Gaussian.Basic.ext <;>
      simp only [-eq_self, -iff_self, line, Gaussian.Basic.zero_re, Gaussian.Basic.zero_im,
        Gaussian.Basic.add_re, Gaussian.Basic.add_im, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im,
        Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Cast.ofCoordinate_re,
        Gaussian.Cast.ofCoordinate_im, Gaussian.Scale.scale_re, Gaussian.Scale.scale_im] <;> ring1
  exact Eq.mp (congrArg collar.innerBox.Contains same) actual

end Purelib.Geometry.Rational.Box.Square.Collar
