module
import Purelib.Data.Rat.Fraction.Order.Field

public import Purelib.Geometry.Triangles.InteriorPoint.Overlap
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Bounds.Abs
public import Purelib.Data.Rat.Bounds.AccuracyRadius
import Purelib.Data.Rat.Bounds.Scale
import Purelib.Tactic.Ring

/-! # Exterior stability of rational triangles -/

public section

namespace Purelib.Geometry.Triangles.LiesOnTriangle

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Plane.Point.Vector (displacement)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open InteriorPoint (affineCoordinates affineCoordinates_readback affineCoordinates_factory)

/-- An exterior point has a negative original affine coordinate.

The coordinates are the executable signed determinant quotients at the same
vertices. The nonzero signed area permits either orientation, and the third
coordinate is the remaining normalized weight.
-/
theorem negative_affine_coordinate (q a b c : Point Rational)
    (nonzero : positionDeterminant (displacement c a) (displacement c b) ≠ 0)
    (outside : ¬ LiesOnTriangle q a b c) :
    (affineCoordinates q a b c).x < 0 ∨ (affineCoordinates q a b c).y < 0 ∨
      1 - (affineCoordinates q a b c).x - (affineCoordinates q a b c).y < 0 := by
  by_cases hx : 0 ≤ (affineCoordinates q a b c).x
  · by_cases hy : 0 ≤ (affineCoordinates q a b c).y
    · by_cases hz : 0 ≤ 1 - (affineCoordinates q a b c).x - (affineCoordinates q a b c).y
      · exact (outside (ofWeights q a b c _ _ _ hx hy hz (by ring1)
          (affineCoordinates_readback q a b c nonzero))).elim
      · exact Or.inr (Or.inr (Arithmetic.lt_of_not_ge_direct hz))
    · exact Or.inr (Or.inl (Arithmetic.lt_of_not_ge_direct hy))
  · exact Or.inl (Arithmetic.lt_of_not_ge_direct hx)

/-- A two-coordinate affine increment is bounded by the original coefficient magnitudes. -/
private theorem affine_increment_bound (u v dx dy radius : Rational)
    (hx : Fraction.abs dx ≤ radius) (hy : Fraction.abs dy ≤ radius) :
    Fraction.abs (u * dx + v * dy) ≤ (Fraction.abs u + Fraction.abs v) * radius := by
  have first := Arithmetic.mul_le_mul_of_nonneg_left_direct hx (Arithmetic.abs_nonneg_direct u)
  have second := Arithmetic.mul_le_mul_of_nonneg_left_direct hy (Arithmetic.abs_nonneg_direct v)
  calc
    _ ≤ Fraction.abs (u * dx) + Fraction.abs (v * dy) := Bounds.Abs.abs_add_le_direct _ _
    _ = Fraction.abs u * Fraction.abs dx + Fraction.abs v * Fraction.abs dy := by
      rw [Bounds.Abs.abs_mul_direct, Bounds.Abs.abs_mul_direct]
    _ ≤ Fraction.abs u * radius + Fraction.abs v * radius := Arithmetic.add_le_add_direct first second
    _ = _ := by ring1

/-- Compute a radius from a negative affine value and its two coefficients.

For a negative value this is a positive rational, small enough to preserve the
sign under coordinate perturbations bounded by that radius.
-/
@[expose] def scalarRadius (value u v : Rational) : Rational :=
  Bounds.AccuracyRadius.accuracyRadius
    ((-value) / (Fraction.abs u + Fraction.abs v + 1))

/-- The radius is positive when the original affine value is negative. -/
private theorem scalarRadius_positive {value u v : Rational} (negative : value < 0) :
    0 < scalarRadius value u v := by
  have positive : 0 < -value := by
    have h := Arithmetic.neg_lt_neg_direct negative
    exact (show -(0 : Rational) = 0 by ring1) ▸ h
  have cost : 0 ≤ Fraction.abs u + Fraction.abs v :=
    Arithmetic.add_le_add_direct (Arithmetic.abs_nonneg_direct u) (Arithmetic.abs_nonneg_direct v)
  have divisor : 0 < Fraction.abs u + Fraction.abs v + 1 :=
    Arithmetic.add_pos_of_nonneg_of_pos_direct cost (by decide)
  exact Bounds.AccuracyRadius.accuracyRadius_pos (Field.div_pos_direct positive divisor)

/-- A perturbation inside the computed radius preserves the negative affine value. -/
private theorem scalarRadius_preserves {value u v dx dy : Rational} (negative : value < 0)
    (hx : Fraction.abs dx < scalarRadius value u v)
    (hy : Fraction.abs dy < scalarRadius value u v) : value + (u * dx + v * dy) < 0 := by
  let cost := Fraction.abs u + Fraction.abs v
  have costNonnegative : 0 ≤ cost :=
    Arithmetic.add_le_add_direct (Arithmetic.abs_nonneg_direct u) (Arithmetic.abs_nonneg_direct v)
  have positive : 0 < -value := by
    have h := Arithmetic.neg_lt_neg_direct negative
    exact (show -(0 : Rational) = 0 by ring1) ▸ h
  have divisor : 0 < cost + 1 := Arithmetic.add_pos_of_nonneg_of_pos_direct costNonnegative (by decide)
  let threshold := (-value) / (cost + 1)
  have thresholdPositive : 0 < threshold := Field.div_pos_direct positive divisor
  have quarterLess : threshold / 4 < threshold := by
    apply (Field.div_lt_iff_pos (by decide : (0 : Rational) < 4)).mpr
    have extra := Arithmetic.mul_pos_direct (by decide : (0 : Rational) < 3) thresholdPositive
    exact (show threshold = 0 + threshold by ring1).trans_lt
      ((Arithmetic.add_lt_add_right_direct extra threshold).trans_eq (by ring1))
  have radiusSmall : scalarRadius value u v < (-value) / (cost + 1) := by
    exact (Basic.min_le_right (1 : Rational) (threshold / 4)).trans_lt quarterLess
  have paid := Bounds.Scale.coefficient_mul_lt_of_radius_lt_div_add_one costNonnegative
    (scalarRadius_positive negative).le radiusSmall
  have bound := affine_increment_bound u v dx dy (scalarRadius value u v) hx.le hy.le
  have raw : u * dx + v * dy ≤ Fraction.abs (u * dx + v * dy) := Basic.le_max_left _ _
  have delta : u * dx + v * dy < -value := raw.trans_lt (bound.trans_lt paid)
  exact (Arithmetic.add_lt_add_left_direct delta value).trans_eq (by ring1)

/-- Compute a radius from the first negative original affine coordinate.

The branches retain the original vertex coordinates and signed area. The
third branch uses the normalized third barycentric coordinate, including when
the query lies on an extension of an original edge line.
-/
@[expose] def exteriorRadius (q a b c : Point Rational) : Rational :=
  let area := positionDeterminant (displacement c a) (displacement c b)
  let x := (affineCoordinates q a b c).x
  let y := (affineCoordinates q a b c).y
  let ux := (b.y - c.y) / area
  let vx := -(b.x - c.x) / area
  let uy := -(a.y - c.y) / area
  let vy := (a.x - c.x) / area
  if x < 0 then scalarRadius x ux vx
  else if y < 0 then scalarRadius y uy vy
  else scalarRadius (1 - x - y) (-ux - uy) (-vx - vy)

/-- The computed exterior radius is positive for an original nondegenerate outside query. -/
theorem exteriorRadius_positive (q a b c : Point Rational)
    (nonzero : positionDeterminant (displacement c a) (displacement c b) ≠ 0)
    (outside : ¬ LiesOnTriangle q a b c) : 0 < exteriorRadius q a b c := by
  have negative := negative_affine_coordinate q a b c nonzero outside
  unfold exteriorRadius
  dsimp only
  split
  · exact scalarRadius_positive ‹_›
  · split
    · exact scalarRadius_positive ‹_›
    · apply scalarRadius_positive
      rcases negative with hx | hy | hz
      · exact (‹¬ _› hx).elim
      · exact (‹¬ _› hy).elim
      · exact hz

/-- Perturbing a point changes its two original affine coordinates linearly. -/
private theorem affineCoordinates_increment (p q a b c : Point Rational) :
    let area := positionDeterminant (displacement c a) (displacement c b)
    (affineCoordinates p a b c).x = (affineCoordinates q a b c).x +
      ((b.y - c.y) / area * (p.x - q.x) + -(b.x - c.x) / area * (p.y - q.y)) ∧
    (affineCoordinates p a b c).y = (affineCoordinates q a b c).y +
      (-(a.y - c.y) / area * (p.x - q.x) + (a.x - c.x) / area * (p.y - q.y)) := by
  rw [affineCoordinates_factory, affineCoordinates_factory,
    cornerCoordinates_factory, cornerCoordinates_factory]
  dsimp only [positionDeterminant, displacement]
  constructor <;> simp only [Fraction.Field.div_eq_mul_inv_direct] <;> ring1

/-- Membership makes both computed coordinates and their normalized remainder nonnegative. -/
private theorem affineCoordinates_nonnegative (p a b c : Point Rational)
    (nonzero : positionDeterminant (displacement c a) (displacement c b) ≠ 0)
    (member : LiesOnTriangle p a b c) :
    0 ≤ (affineCoordinates p a b c).x ∧ 0 ≤ (affineCoordinates p a b c).y ∧
      0 ≤ 1 - (affineCoordinates p a b c).x - (affineCoordinates p a b c).y := by
  have area : Crossing.side c a b = positionDeterminant (displacement c a) (displacement c b) := by
    dsimp only [Crossing.side, positionDeterminant, displacement]
    ring1
  have valid := candidate_valid p a b c (area ▸ nonzero) member
  dsimp only at valid
  have first : (affineCoordinates p a b c).x = Crossing.side p b c / Crossing.side c a b := by
    rw [affineCoordinates_factory, cornerCoordinates_factory]
    dsimp only [Crossing.side, positionDeterminant, displacement]
    congr 1 <;> ring1
  have second : (affineCoordinates p a b c).y = Crossing.side p c a / Crossing.side c a b := by
    rw [affineCoordinates_factory, cornerCoordinates_factory]
    dsimp only [Crossing.side, positionDeterminant, displacement]
    congr 1; ring1
  refine ⟨first.symm ▸ valid.1, second.symm ▸ valid.2.1, ?_⟩
  rw [first, second]
  have remainder : 1 - Crossing.side p b c / Crossing.side c a b -
      Crossing.side p c a / Crossing.side c a b = Crossing.side p a b / Crossing.side c a b := by
    calc
      _ = (Crossing.side p b c / Crossing.side c a b +
        Crossing.side p c a / Crossing.side c a b + Crossing.side p a b / Crossing.side c a b) -
        Crossing.side p b c / Crossing.side c a b - Crossing.side p c a / Crossing.side c a b := by
          rw [valid.2.2.2.1]
      _ = _ := by ring1
  exact remainder.symm ▸ valid.2.2.1

/-- Every point strictly within the computed coordinate radius remains outside the same triangle. -/
theorem exteriorRadius_excludes (q a b c p : Point Rational)
    (nonzero : positionDeterminant (displacement c a) (displacement c b) ≠ 0)
    (outside : ¬ LiesOnTriangle q a b c)
    (hx : Fraction.abs (p.x - q.x) < exteriorRadius q a b c)
    (hy : Fraction.abs (p.y - q.y) < exteriorRadius q a b c) :
    ¬ LiesOnTriangle p a b c := by
  intro member
  have nonnegative := affineCoordinates_nonnegative p a b c nonzero member
  have negative := negative_affine_coordinate q a b c nonzero outside
  have increment := affineCoordinates_increment p q a b c
  unfold exteriorRadius at hx hy
  dsimp only at hx hy increment
  by_cases firstNegative : (affineCoordinates q a b c).x < 0
  · rw [ite_eq_left firstNegative] at hx hy
    have strict := scalarRadius_preserves firstNegative hx hy
    exact (not_lt_of_ge nonnegative.1) (increment.1.symm ▸ strict)
  · rw [ite_eq_right firstNegative] at hx hy
    by_cases secondNegative : (affineCoordinates q a b c).y < 0
    · rw [ite_eq_left secondNegative] at hx hy
      have strict := scalarRadius_preserves secondNegative hx hy
      exact (not_lt_of_ge nonnegative.2.1) (increment.2.symm ▸ strict)
    · rw [ite_eq_right secondNegative] at hx hy
      have thirdNegative : 1 - (affineCoordinates q a b c).x -
          (affineCoordinates q a b c).y < 0 := by
        rcases negative with h | h | h
        · exact (firstNegative h).elim
        · exact (secondNegative h).elim
        · exact h
      have strict := scalarRadius_preserves thirdNegative hx hy
      have reading : 1 - (affineCoordinates p a b c).x - (affineCoordinates p a b c).y =
          (1 - (affineCoordinates q a b c).x - (affineCoordinates q a b c).y) +
          ((-((b.y - c.y) / positionDeterminant (displacement c a) (displacement c b)) -
            (-(a.y - c.y) / positionDeterminant (displacement c a) (displacement c b))) * (p.x - q.x) +
           (-(-(b.x - c.x) / positionDeterminant (displacement c a) (displacement c b)) -
            ((a.x - c.x) / positionDeterminant (displacement c a) (displacement c b))) * (p.y - q.y)) := by
        rw [increment.1, increment.2]
        ring1
      exact (not_lt_of_ge nonnegative.2.2) (reading.symm ▸ strict)

/-- The computed positive radius and its all-point exclusion certificate for the original triangle. -/
@[expose] def exteriorClearance (q a b c : Point Rational)
    (nonzero : positionDeterminant (displacement c a) (displacement c b) ≠ 0)
    (outside : ¬ LiesOnTriangle q a b c) :
    { radius : Rational // 0 < radius ∧ ∀ p : Point Rational,
      Fraction.abs (p.x - q.x) < radius → Fraction.abs (p.y - q.y) < radius →
        ¬ LiesOnTriangle p a b c } :=
  ⟨exteriorRadius q a b c, exteriorRadius_positive q a b c nonzero outside,
    fun p hx hy => exteriorRadius_excludes q a b c p nonzero outside hx hy⟩

end Purelib.Geometry.Triangles.LiesOnTriangle
