module

public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap
public import Purelib.Geometry.Space.Sphere.Stereographic.Primitive.Homotopy
import Purelib.Data.Gaussian.Cast
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Rational chord contraction of the original triangle

The original axis chord is contracted by the existing nonsingular straight
homotopy. Every original rational triangle point has an explicit rational
square preimage: its two nonnegative axis coordinates sum to the scale,
and their normalized second coordinate gives chord time. The center is
handled directly. This concerns the actual triangle, without a unit-circle
radial inverse or a curved-region integration premise.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle.Radial

open Purelib.Data
open Purelib.Data.Gaussian.RationalEmbedding
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point

/-- Read the original axis triangle's actual chord at its same original affine parameter. -/
@[expose] def chord (index : Quadrant) (time : Rational) : Point Rational :=
  Triangle.parameterize index (1 - time) time

/-- Contract the same original chord point through the existing actual straight homotopy. -/
@[expose] def parameterize (index : Quadrant) (scale time : Rational) : Point Rational :=
  Primitive.Homotopy.contract (chord index time) scale

/-- The actual contraction reads the same original triangle with its explicit polynomial barycentric coordinates. -/
theorem parameterize_readback (index : Quadrant) (scale time : Rational) :
    parameterize index scale time = Triangle.parameterize index (scale * (1 - time)) (scale * time) := by
  dsimp only [parameterize, chord]
  rewrite [Primitive.Homotopy.contract_readback, Triangle.parameterize_readback, Triangle.parameterize_readback]
  have indices : ∀ index : Quadrant, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 := by decide
  rcases indices index with rfl | rfl | rfl | rfl <;>
    dsimp only [Quadrant.rotate_zero, Quadrant.rotate_one, Quadrant.rotate_two, Quadrant.rotate_three] <;>
    apply Point.ext <;> ring1

/-- Inverse rotation reads both actual polynomial barycentric coordinates of the same contraction. -/
theorem unrotate_parameterize (index : Quadrant) (scale time : Rational) :
    Quadrant.unrotate index (parameterize index scale time) = ⟨scale * (1 - time), scale * time⟩ := by
  rewrite [parameterize_readback, Triangle.parameterize_readback, Quadrant.unrotate_rotate]
  rfl

/-- The actual unit parameter square lies in the same original triangle. -/
theorem contains (index : Quadrant) (scale time : Rational)
    (scaleLower : 0 ≤ scale) (scaleUpper : scale ≤ 1) (timeLower : 0 ≤ time) (timeUpper : time ≤ 1) :
    Contains index (parameterize index scale time) := by
  rewrite [parameterize_readback]
  apply Triangle.parameterize_contains
  · exact Arithmetic.mul_nonneg_direct scaleLower (Arithmetic.sub_nonneg_direct timeUpper)
  · exact Arithmetic.mul_nonneg_direct scaleLower timeLower
  · have total : scale * (1 - time) + scale * time = scale := by ring1
    rewrite [total]
    exact scaleUpper

/-- The original chord contraction begins at the actual nonsingular chart center. -/
theorem parameterize_zero (index : Quadrant) (time : Rational) :
    parameterize index 0 time = ⟨0, 0⟩ := Primitive.Homotopy.contract_zero _

/-- At unit scale the same contraction reads its original stored affine chord point. -/
theorem parameterize_one (index : Quadrant) (time : Rational) :
    parameterize index 1 time = chord index time := Primitive.Homotopy.contract_one _

/-- The triangle's unit-scale edge and the cap's terminal-time edge are the same actual original chord. -/
theorem chord_agreement (boundaries : Boundaries) (index : Quadrant) (time : Rational) :
    parameterize index 1 time = Cap.parameterize boundaries index time 1 :=
  (parameterize_one index time).trans (Cap.parameterize_terminal boundaries index time).symm

/-- Compute the rational scale and normalized chord time from the same original triangle point. -/
@[expose] def coordinates (index : Quadrant) (original : Point Rational) : Point Rational :=
  let axis := Quadrant.unrotate index original
  let scale := axis.x + axis.y
  ⟨scale, if scale = 0 then 0 else axis.y / scale⟩

/-- An actual original triangle point with zero coordinate sum is the chart center. -/
private theorem zero_sum (index : Quadrant) (original : Point Rational) (inside : Contains index original)
    (total : (Quadrant.unrotate index original).x + (Quadrant.unrotate index original).y = 0) :
    original = ⟨0, 0⟩ := by
  let axis := Quadrant.unrotate index original
  have lowerFirst : 0 ≤ axis.x := inside.1.2.1
  have lowerSecond : 0 ≤ axis.y := inside.1.2.2
  have firstBound := Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl axis.x) lowerSecond
  have secondBound := Arithmetic.add_le_add_direct lowerFirst (Fraction.Order.Basic.le_refl axis.y)
  have firstZero : axis.x + 0 = axis.x := by ring1
  rewrite [firstZero, total] at firstBound
  rewrite [Fraction.Field.zero_add, total] at secondBound
  have first := Fraction.Order.Basic.le_antisymm _ _ firstBound lowerFirst
  have second := Fraction.Order.Basic.le_antisymm _ _ secondBound lowerSecond
  have same : axis = ⟨0, 0⟩ := Point.ext first second
  have recovery := Quadrant.rotate_unrotate index original
  change Quadrant.rotate index axis = original at recovery
  rewrite [same] at recovery
  have indices : ∀ index : Quadrant, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 := by decide
  rcases indices index with rfl | rfl | rfl | rfl <;>
    dsimp only [Quadrant.rotate_zero, Quadrant.rotate_one, Quadrant.rotate_two, Quadrant.rotate_three] at recovery <;>
    apply recovery.symm.trans <;> apply Point.ext <;> ring1

/-- A nonzero coordinate sum recovers the original rational point through its actual normalized chord coordinates. -/
private theorem recover (index : Quadrant) (original : Point Rational)
    (nonzero : (Quadrant.unrotate index original).x + (Quadrant.unrotate index original).y ≠ 0) :
    parameterize index ((Quadrant.unrotate index original).x + (Quadrant.unrotate index original).y)
      ((Quadrant.unrotate index original).y /
        ((Quadrant.unrotate index original).x + (Quadrant.unrotate index original).y)) = original := by
  let axis := Quadrant.unrotate index original
  have second : (axis.y / (axis.x + axis.y)) * (axis.x + axis.y) = axis.y :=
    Fraction.Field.div_mul_cancel_of_ne _ _ nonzero
  have first : (axis.x + axis.y) * (1 - axis.y / (axis.x + axis.y)) = axis.x := by
    calc
      _ = axis.x + axis.y - (axis.y / (axis.x + axis.y)) * (axis.x + axis.y) := by ring1
      _ = _ := by rewrite [second]; ring1
  rewrite [parameterize_readback]
  change Triangle.parameterize index ((axis.x + axis.y) * (1 - axis.y / (axis.x + axis.y)))
    ((axis.x + axis.y) * (axis.y / (axis.x + axis.y))) = _
  rewrite [first, Fraction.Field.mul_comm (axis.x + axis.y), second, Triangle.parameterize_readback]
  exact Quadrant.rotate_unrotate index original

/-- Every original rational triangle point has a constructed preimage in the same closed unit square. -/
theorem covers (index : Quadrant) (original : Point Rational) (inside : Contains index original) :
    0 ≤ (coordinates index original).x ∧ (coordinates index original).x ≤ 1 ∧
      0 ≤ (coordinates index original).y ∧ (coordinates index original).y ≤ 1 ∧
      parameterize index (coordinates index original).x (coordinates index original).y = original := by
  let axis := Quadrant.unrotate index original
  have firstLower : 0 ≤ axis.x := inside.1.2.1
  have secondLower : 0 ≤ axis.y := inside.1.2.2
  have scaleLower := Arithmetic.add_le_add_direct firstLower secondLower
  have zero : (0 : Rational) + 0 = 0 := by ring1
  rewrite [zero] at scaleLower
  have scaleUpper : axis.x + axis.y ≤ 1 := inside.2
  change 0 ≤ axis.x + axis.y ∧ axis.x + axis.y ≤ 1 ∧
    0 ≤ (if axis.x + axis.y = 0 then 0 else axis.y / (axis.x + axis.y)) ∧
      (if axis.x + axis.y = 0 then 0 else axis.y / (axis.x + axis.y)) ≤ 1 ∧
        parameterize index (axis.x + axis.y)
          (if axis.x + axis.y = 0 then 0 else axis.y / (axis.x + axis.y)) = original
  by_cases collapsed : axis.x + axis.y = 0
  · simp only [-eq_self, -iff_self, ite_eq_left collapsed]
    refine ⟨scaleLower, scaleUpper, by decide, by decide, ?_⟩
    rewrite [collapsed, parameterize_zero]
    exact (zero_sum index original inside collapsed).symm
  · have positive : 0 < axis.x + axis.y := lt_of_le_of_ne scaleLower (Ne.symm collapsed)
    simp only [-eq_self, -iff_self, ite_eq_right collapsed]
    refine ⟨scaleLower, scaleUpper, Fraction.Order.Field.div_nonneg_direct secondLower scaleLower, ?_, ?_⟩
    · apply (Fraction.Order.Field.div_le_iff_pos positive).mpr
      have bound := Arithmetic.add_le_add_direct firstLower (Fraction.Order.Basic.le_refl axis.y)
      rewrite [Fraction.Field.zero_add] at bound
      rewrite [Fraction.Field.one_mul]
      exact bound
    · exact recover index original collapsed

/-- The actual normalized coordinates recover both original nonzero contraction parameters. -/
theorem coordinates_parameterize (index : Quadrant) (scale time : Rational) (nonzero : scale ≠ 0) :
    coordinates index (parameterize index scale time) = ⟨scale, time⟩ := by
  dsimp only [coordinates]
  rewrite [unrotate_parameterize]
  have total : scale * (1 - time) + scale * time = scale := by ring1
  rewrite [total, ite_eq_right nonzero]
  apply Point.ext
  · rfl
  · change scale * time / scale = time
    apply Fraction.Field.mul_right_cancel_of_ne nonzero
    rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ nonzero]
    ring1

/-- Original rational point data certified as bounded contraction parameters for the same original triangle point. -/
abbrev Parameters (index : Quadrant) (original : Point Rational) :=
  { parameters : Point Rational // Contains index original ∧
      0 ≤ parameters.x ∧ parameters.x ≤ 1 ∧ 0 ≤ parameters.y ∧ parameters.y ≤ 1 ∧
        parameterize index parameters.x parameters.y = original }

namespace Parameters

/-- Compute and retain the actual rational inverse once with its original region and point indices. -/
@[expose] def ofPoint (index : Quadrant) (original : Point Rational) (inside : Contains index original) :
    Parameters index original :=
  let parameters := coordinates index original
  ⟨parameters, inside, covers index original inside⟩

/-- The retained original triangle parameters are precisely their original rational coordinate computation. -/
theorem ofPoint_coordinates (index : Quadrant) (original : Point Rational) (inside : Contains index original) :
    (ofPoint index original inside).val = coordinates index original := rfl

end Parameters

/-- Any supplied original homotopy certificate reads the actual contracted density on the same original chord. -/
theorem certificate_derivative (index : Quadrant) (scale time : Rational)
    (certificate : RationalPolynomial.Primitive.Certificate
      (Primitive.Homotopy.candidate (chord index time)).derivative (Primitive.Homotopy.candidate (chord index time))) :
    certificate.computation.differentiated.eval (Gaussian.Cast.Path.ofCoordinate scale) =
      PolynomialEmbedding.coordinate (scale * density.eval (Point.environment (parameterize index scale time))) := by
  rewrite [certificate.computation.differentiated_eq]
  exact Primitive.Homotopy.candidate_derivative_eval (chord index time) scale

/-- Strict scale and chord parameters place the original contraction in the genuine open disk sector. -/
theorem strict_contains (index : Quadrant) (scale time : Rational)
    (scalePositive : 0 < scale) (scaleUpper : scale < 1) (timePositive : 0 < time) (timeUpper : time < 1) :
    Sector.StrictContains index (parameterize index scale time) := by
  have firstPositive := Arithmetic.mul_pos_direct scalePositive (Arithmetic.sub_pos_direct timeUpper)
  have lastPositive := Arithmetic.mul_pos_direct scalePositive timePositive
  refine ⟨?_, ?_, ?_⟩
  · rewrite [parameterize_readback, Triangle.parameterize_readback, radiusSquared_eval, Quadrant.rotate_radius]
    have cross := Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 2)
      (Arithmetic.mul_nonneg_direct firstPositive.le lastPositive.le)
    have sumBound : (scale * (1 - time)) * (scale * (1 - time)) + (scale * time) * (scale * time) ≤
        (scale * (1 - time) + scale * time) * (scale * (1 - time) + scale * time) :=
      Arithmetic.le_of_sub_nonneg_direct (cross.trans_eq (by ring1))
    calc
      _ ≤ (scale * (1 - time) + scale * time) * (scale * (1 - time) + scale * time) := sumBound
      _ = scale * scale := by ring1
      _ ≤ scale := (Arithmetic.mul_le_mul_of_nonneg_right_direct scaleUpper.le scalePositive.le).trans_eq
        (Fraction.Field.one_mul scale)
      _ < 1 := scaleUpper
  · rewrite [unrotate_parameterize]
    exact firstPositive
  · rewrite [unrotate_parameterize]
    exact lastPositive

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle.Radial
