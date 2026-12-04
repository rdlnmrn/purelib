module

public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Map.RadialPolygonInverse
import Purelib.Tactic.Ring

/-! The original polygon with a zero initial time is a radial segment. -/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Map.RadialPolygon

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point
open Purelib.RationalFunctions.Curve.RationalCurve

variable {boundaries : Boundaries} {index : Quadrant}

/-- Each original polygon point at zero initial time is on the terminal radial segment.

The radius is the last original arc coefficient, and retains the upper bound
from the original triangle weights. No ray-factor denominator is used.
-/
theorem zero_time_segment (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (a b d : Rational) (aLower : 0 ≤ a) (ab : a ≤ b)
    {point : Point Rational} (member : Contains prepared a b 0 d point) :
    ∃ radius : Rational, 0 ≤ radius ∧ radius ≤ b ∧
      (ofPrepared prepared).eval ⟨radius, d⟩ = point := by
  obtain ⟨first, last, hf, hl, _, upper, reading⟩ :=
    arc_coefficients prepared a b 0 d aLower ab member
  have lastBound : last ≤ b := by
    have add : last ≤ first + last := by
      have h := Arithmetic.add_le_add_direct hf (Order.Basic.le_refl last)
      exact (show last = (0 : Rational) + last by ring1).trans_le h
    exact add.trans upper
  have zeroArc : boundaries.point index 1 0 = Quadrant.axis index :=
    (boundaries.arc_endpoints index).1
  refine ⟨last, hl, lastBound, ?_⟩
  apply Eq.trans _ reading
  rewrite [zeroArc, Map.eval]
  apply Point.ext <;> dsimp only [Cap.parameterize, Affine.affineCombination,
    Affine.affineCombinationThree] <;> ring1

/-- Every point on the terminal radial segment belongs to the original polygon.

The witness is the original upper triangle's endpoint chord, with weight
`radius / b` when the outer scale is positive. The zero scale is handled directly.
-/
theorem zero_time_radial (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (a b d radius : Rational) (aLower : 0 ≤ a) (ab : a ≤ b)
    (radiusLower : 0 ≤ radius) (radiusUpper : radius ≤ b) :
    Contains prepared a b 0 d ((ofPrepared prepared).eval ⟨radius, d⟩) := by
  have bLower := aLower.trans ab
  by_cases zero : b = 0
  · have radiusZero : radius = 0 := Order.Basic.le_antisymm radius 0
      (radiusUpper.trans_eq zero) radiusLower
    subst radius
    subst b
    have point : (ofPrepared prepared).eval ⟨0, d⟩ =
        ArcChord.originalCapChord prepared 0 0 d 0 := by
      dsimp only [ArcChord.originalCapChord]
      repeat rewrite [Map.eval, Cap.parameterize_zero]
      apply Point.ext <;> ring1
    rewrite [point]
    exact upper_chord prepared a 0 0 d 0 (by decide) (by decide)
  · have bPositive : 0 < b := ⟨bLower, fun reverse => zero
      (Order.Basic.le_antisymm b 0 reverse bLower)⟩
    let weight := radius / b
    have weightLower : 0 ≤ weight := Order.Field.div_nonneg_direct radiusLower bPositive.le
    have weightUpper : weight ≤ 1 := (Order.Field.div_le_iff_pos bPositive).mpr (by
      exact radiusUpper.trans_eq (by ring1))
    have product : weight * b = radius := Field.div_mul_cancel_of_ne _ _ bPositive.ne'
    have point : ArcChord.originalCapChord prepared b 0 d weight =
        (ofPrepared prepared).eval ⟨radius, d⟩ := by
      dsimp only [ArcChord.originalCapChord]
      repeat rewrite [Map.eval]
      rewrite [Cap.parameterize_initial]
      apply Point.ext <;> dsimp only [Cap.parameterize, Affine.affineCombination]
      all_goals first
      | calc
          _ = (1 - weight * b) * (Quadrant.axis index).x +
              (weight * b) * (boundaries.point index 1 d).x := by ring1
          _ = _ := by rewrite [product]; rfl
      | calc
          _ = (1 - weight * b) * (Quadrant.axis index).y +
              (weight * b) * (boundaries.point index 1 d).y := by ring1
          _ = _ := by rewrite [product]; rfl
    have member := upper_chord prepared a b 0 d weight weightLower weightUpper
    rewrite [point] at member
    exact member

/-- Original zero-initial-time polygon membership is exactly its terminal radial segment. -/
theorem zero_time_iff (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (a b d : Rational) (aLower : 0 ≤ a) (ab : a ≤ b) (point : Point Rational) :
    Contains prepared a b 0 d point ↔
      ∃ radius : Rational, 0 ≤ radius ∧ radius ≤ b ∧
        (ofPrepared prepared).eval ⟨radius, d⟩ = point := by
  constructor
  · exact zero_time_segment prepared a b d aLower ab
  · rintro ⟨radius, lower, upper, rfl⟩
    exact zero_time_radial prepared a b d radius aLower ab lower upper

/-- A non-axis member recovers its terminal time and a positive bounded radius.

The recovered coordinates belong to the same original map and point, including
when the two scales coincide or the inner scale is zero.
-/
theorem zero_time_coordinates (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (a b d : Rational) (aLower : 0 ≤ a) (ab : a ≤ b) (bUpper : b ≤ 1)
    (dPositive : 0 < d) (dUpper : d ≤ 1)
    {point : Point Rational} (member : Contains prepared a b 0 d point)
    (nonaxis : point ≠ Quadrant.axis index) :
    (Cap.coordinates index point).y = d ∧
    0 < (Cap.coordinates index point).x ∧ (Cap.coordinates index point).x ≤ b ∧
    (ofPrepared prepared).eval (Cap.coordinates index point) = point := by
  obtain ⟨radius, lower, upper, reading⟩ := zero_time_segment prepared a b d aLower ab member
  have radiusNonzero : radius ≠ 0 := by
    intro zero
    apply nonaxis
    rewrite [← reading, zero, Map.eval]
    exact Cap.parameterize_zero boundaries index d
  have radiusPositive : 0 < radius := lt_of_le_of_ne lower (Ne.symm radiusNonzero)
  have coordinate := Cap.coordinates_parameterize boundaries index radius d radiusPositive
    (upper.trans bUpper) dPositive dUpper
  have coordinate' : Cap.coordinates index ((ofPrepared prepared).eval ⟨radius, d⟩) =
      (⟨radius, d⟩ : Point Rational) := by
    rewrite [Map.eval]
    exact coordinate
  rewrite [reading] at coordinate'
  have x := congrArg Point.x coordinate'
  have y := congrArg Point.y coordinate'
  exact ⟨y, x.symm ▸ radiusPositive, x.symm ▸ upper,
    (coordinates_readback prepared a b 0 d aLower ab bUpper (by decide)
      dPositive.le dUpper member).2.2.2.2⟩

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Map.RadialPolygon
