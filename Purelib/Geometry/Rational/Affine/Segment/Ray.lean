module

public import Purelib.Geometry.Rational.Affine.Triangle
public import Purelib.Data.Gaussian.Scale
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# Exact positive-ray crossings of rational segments

The signed determinant is affine in the original clock. A transverse
crossing yields one exact rational clock, with a finite check of its unit
bounds and positive ray factor.
-/

public section

namespace Purelib.Geometry.Rational.Affine.Segment.Ray

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Scale (scale)
open Purelib.Data.Rat
open Triangle (determinant)

/-- Recover the ray factor from a nonzero coordinate of its direction. -/
def factor (direction point : Canonical) : Fraction.Rational :=
  if direction.re = 0 then point.im / direction.im else point.re / direction.re

/-- The computed factor recovers any actual scaling of the same nonzero direction. -/
theorem factor_of_scale {direction point : Canonical} {scalar : Fraction.Rational}
    (nonzero : direction ≠ 0) (same : point = scale scalar direction) :
    factor direction point = scalar := by
  by_cases realZero : direction.re = 0
  · have imaginaryNonzero : direction.im ≠ 0 :=
      fun imaginaryZero => nonzero (Gaussian.Basic.ext (realZero.trans Gaussian.Basic.zero_re.symm)
        (imaginaryZero.trans Gaussian.Basic.zero_im.symm))
    unfold factor
    rw [ite_eq_left realZero]
    apply Fraction.Field.mul_right_cancel_of_ne imaginaryNonzero
    exact (Fraction.Field.div_mul_cancel_of_ne _ _ imaginaryNonzero).trans
      ((congrArg (fun value : Canonical => value.im) same).trans (Gaussian.Scale.scale_im _ _))
  · unfold factor
    rw [ite_eq_right realZero]
    apply Fraction.Field.mul_right_cancel_of_ne realZero
    exact (Fraction.Field.div_mul_cancel_of_ne _ _ realZero).trans
      ((congrArg (fun value : Canonical => value.re) same).trans (Gaussian.Scale.scale_re _ _))

/-- The original directed segment reaches the positive ray at the supplied closed unit clock.

The predicate uses an exact Gaussian equality with the computed factor.
The determinant alone allows negative ray scales and points beyond the
endpoints.
-/
def Hit (first last direction : Canonical) (clock : Fraction.Rational) : Prop :=
  let point := line first (last - first) clock
  let scalar := factor direction point
  (0 ≤ clock ∧ clock ≤ 1) ∧ 0 < scalar ∧ point = scale scalar direction

/-- The unit-clock and ray-coordinate tests characterize the original hit. -/
theorem Hit.coordinates_iff (first last direction : Canonical) (clock : Fraction.Rational) :
    let point := line first (last - first) clock
    let scalar := factor direction point
    ((0 ≤ clock ∧ clock ≤ 1) ∧ 0 < scalar ∧ point = scale scalar direction) ↔ Hit first last direction clock :=
  Iff.rfl

/-- The finite clock bounds, scale sign and exact Gaussian equality decide a positive-ray hit. -/
instance (first last direction : Canonical) (clock : Fraction.Rational) :
    Decidable (Hit first last direction clock) :=
  decidable_of_iff _ (Hit.coordinates_iff first last direction clock)

/-- Read the original unit bounds of an exact positive-ray hit. -/
theorem Hit.unit {first last direction : Canonical} {clock : Fraction.Rational}
    (hit : Hit first last direction clock) : 0 ≤ clock ∧ clock ≤ 1 :=
  hit.1

/-- Read the exact positive ray factor and its Gaussian equality at the original clock. -/
theorem Hit.read {first last direction : Canonical} {clock : Fraction.Rational}
    (hit : Hit first last direction clock) :
    let point := line first (last - first) clock
    0 < factor direction point ∧ point = scale (factor direction point) direction :=
  hit.2

/-- Every positive scaling at a closed unit clock is recognized by the exact hit predicate. -/
theorem Hit.of_scale {first last direction : Canonical} {clock scalar : Fraction.Rational}
    (nonzero : direction ≠ 0) (unit : 0 ≤ clock ∧ clock ≤ 1) (positive : 0 < scalar)
    (same : line first (last - first) clock = scale scalar direction) :
    Hit first last direction clock := by
  refine ⟨unit, ?_, ?_⟩
  · exact (factor_of_scale nonzero same).symm ▸ positive
  · exact same.trans (congrArg (fun value => scale value direction) (factor_of_scale nonzero same).symm)

/-- A point on a rational ray has zero directed determinant at its original Gaussian value. -/
theorem determinant_eq_zero_of_scale {direction point : Canonical} {scalar : Fraction.Rational}
    (same : point = scale scalar direction) : determinant 0 direction point = 0 := by
  rw [same]
  simp only [-eq_self, -iff_self, determinant, Gaussian.Basic.zero_re, Gaussian.Basic.zero_im,
    Gaussian.Scale.scale_re, Gaussian.Scale.scale_im]
  ring1

/-- An exact positive-ray hit lies on the same supporting line. -/
theorem Hit.determinant_eq_zero {first last direction : Canonical} {clock : Fraction.Rational}
    (hit : Hit first last direction clock) :
    determinant 0 direction (line first (last - first) clock) = 0 :=
  determinant_eq_zero_of_scale hit.read.2

/-- Independent endpoints cannot both lie on a common line through the origin in a nonzero direction.

The original affine clock reads the supplied endpoints at zero and one. If
both direction determinants vanish there, two scalar determinant identities
annihilate both coordinates of the direction by the same nonzero endpoint
determinant.
-/
theorem not_collinear_of_endpoint_determinant_ne_zero {first last direction : Canonical}
    (nonzero : direction ≠ 0) (independent : determinant 0 first last ≠ 0) :
    ¬ ∀ clock : Fraction.Rational, determinant 0 direction (line first (last - first) clock) = 0 := by
  intro onLine
  have firstZero : determinant 0 direction first = 0 :=
    (congrArg (determinant 0 direction) (line_zero first (last - first))).symm.trans (onLine 0)
  have lastZero : determinant 0 direction last = 0 :=
    (congrArg (determinant 0 direction) (line_one first last)).symm.trans (onLine 1)
  have realRead : direction.re * determinant 0 first last =
      first.re * determinant 0 direction last - last.re * determinant 0 direction first := by
    simp only [-eq_self, -iff_self, determinant, Gaussian.Basic.zero_re, Gaussian.Basic.zero_im]
    ring1
  have imaginaryRead : direction.im * determinant 0 first last =
      first.im * determinant 0 direction last - last.im * determinant 0 direction first := by
    simp only [-eq_self, -iff_self, determinant, Gaussian.Basic.zero_re, Gaussian.Basic.zero_im]
    ring1
  have cancel (coordinate : Fraction.Rational)
      (zero : coordinate * determinant 0 first last = 0) : coordinate = 0 :=
    Fraction.Field.mul_right_cancel_of_ne independent
      (zero.trans (Fraction.Field.zero_mul_direct _).symm)
  have realZero := cancel direction.re (realRead.trans (by
    rw [firstZero, lastZero]
    ring1))
  have imaginaryZero := cancel direction.im (imaginaryRead.trans (by
    rw [firstZero, lastZero]
    ring1))
  exact nonzero (Gaussian.Basic.ext (realZero.trans Gaussian.Basic.zero_re.symm)
    (imaginaryZero.trans Gaussian.Basic.zero_im.symm))

set_option genInjectivity false in
/-- The rational intersection outcome for one exact ordered segment and ray direction.

The transverse case keeps its sole supporting-line clock even if the
positive ray and unit bounds reject it. The other outcomes distinguish a
separate parallel line and a supporting-line degeneracy at every clock.
-/
inductive Crossing (first last direction : Canonical) where
  /-- Retain the exact rational clock, its supporting-line equality and the positive-ray decision. -/
  | transverse (clock : Fraction.Rational)
      (onLine : determinant 0 direction (line first (last - first) clock) = 0)
      (unique : ∀ time, determinant 0 direction (line first (last - first) time) = 0 → time = clock)
      (hit : Decidable (Hit first last direction clock))
  /-- The determinant stays nonzero at every rational clock. -/
  | parallel (offLine : ∀ time, determinant 0 direction (line first (last - first) time) ≠ 0)
  /-- The determinant vanishes at every rational clock. -/
  | collinear (onLine : ∀ time, determinant 0 direction (line first (last - first) time) = 0)

/-- Solve the exact supporting-line clock and decide whether the positive ray meets its original segment.

A zero determinant slope is handled by the starting determinant. Otherwise
the candidate is minus that determinant divided by the slope. All claims
refer to the original affine point and direction.
-/
def crossing (first last direction : Canonical) : Crossing first last direction := by
  let offset := determinant 0 direction first
  let slope := determinant 0 direction last - offset
  have affine (time : Fraction.Rational) :
      determinant 0 direction (line first (last - first) time) = offset + time * slope :=
    Triangle.determinant_line 0 direction first last time
  by_cases zeroSlope : slope = 0
  · have constant (time : Fraction.Rational) :
        determinant 0 direction (line first (last - first) time) = offset := by
      rw [affine time, zeroSlope]
      ring1
    by_cases zeroOffset : offset = 0
    · exact .collinear (fun time => (constant time).trans zeroOffset)
    · exact .parallel (fun time same => zeroOffset ((constant time).symm.trans same))
  · let clock := -offset / slope
    have product : clock * slope = -offset := Fraction.Field.div_mul_cancel_of_ne _ _ zeroSlope
    have onLine : determinant 0 direction (line first (last - first) clock) = 0 := by
      rw [affine clock, product]
      ring1
    have unique (time : Fraction.Rational)
        (same : determinant 0 direction (line first (last - first) time) = 0) : time = clock := by
      have reading := (affine time).symm.trans same
      apply Fraction.Field.mul_right_cancel_of_ne zeroSlope
      calc
        time * slope = -offset + (offset + time * slope) := by ring1
        _ = -offset := by
          rw [reading]
          ring1
        _ = clock * slope := product.symm
    exact .transverse clock onLine unique (inferInstanceAs (Decidable (Hit first last direction clock)))

end Purelib.Geometry.Rational.Affine.Segment.Ray
