module

import Purelib.Geometry.Triangles.Metric.Direction
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic

/-!
# Exact rational directed-ray regressions

The four axes keep their orientations, opposite rays stay distinct, and
same-parameter products retain their positive metric parameter. Actual metric
corner caches distinguish right, acute and obtuse pairings after normalization.
-/

namespace TestPurelib.Geometry.Rational.TurningDirections

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Algebra.Quadratic
open Purelib.Geometry
open Purelib.Geometry.Rational.Plane.Turn (Direction)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Plane (Point)
open Plane.Point.Determinant (positionDeterminant)
open Plane.Point.Vector (displacement)

/-- A quarter-turn direction in the original positive parameter two. -/
private def quarter : Direction (2 : Rational) := Direction.ofPair ⟨0, 1⟩ (by
  intro zero
  have imaginary := congrArg Pair.im zero
  exact (by decide : (1 : Rational) ≠ 0) imaginary)

/-- Two quarter turns project to the opposite real direction. -/
theorem quarter_squared : Direction.multiply (by decide) quarter quarter = Direction.one.opposite := by
  apply Direction.ext
  apply Pair.ext <;> decide

/-- The opposite real directions multiply to the positive real direction. -/
theorem opposite_squared :
    Direction.multiply (by decide : (0 : Rational) < 2)
      Direction.one.opposite Direction.one.opposite = Direction.one := by
  apply Direction.ext
  apply Pair.ext <;> decide

/-- Positive and negative real rays are distinct canonical directions. -/
theorem opposite_distinct : (Direction.one : Direction (2 : Rational)) ≠ Direction.one.opposite := by
  intro same
  have real := congrArg (fun direction : Direction (2 : Rational) => direction.value.re) same
  change (1 : Rational) = -1 at real
  exact (by decide : (1 : Rational) ≠ -1) real

/-- Conjugating the positive imaginary ray gives the negative imaginary ray. -/
theorem imaginary_reversal : quarter.conjugate = quarter.opposite := by
  apply Direction.ext
  apply Pair.ext <;> decide

/-- Preparation of the original zero pair explains its violation of ray admission. -/
theorem reject_zero :
    (match Direction.prepare (0 : Pair Rational (2 : Rational)) with
    | .zero _ => True
    | _ => False) := by
  change True
  exact True.intro

/-- Preparation retains the actual L1 norm used to normalize the original pair. -/
theorem retained_length :
    (match Direction.prepare (⟨2, 3⟩ : Pair Rational (2 : Rational)) with
    | .normalized _ length _ _ _ _ => length = 5
    | _ => False) := by
  change (2 : Rational) + 3 = 5
  decide

/-- The original standard local triangle has positive oriented determinant. -/
private theorem unit_orientation :
    0 < positionDeterminant
      (displacement (⟨0, 0⟩ : Point Rational) ⟨1, 0⟩)
      (displacement ⟨0, 0⟩ ⟨0, 1⟩) := by
  change (0 : Rational) < (1 - 0) * (1 - 0) - (0 - 0) * (0 - 0)
  decide

/-- The original standard triangle's acute corner in its off-diagonal Gram metric. -/
private def acute := Triangles.Metric.Corner.ofVertices (Gram.ofCoefficients (2 : Rational) 1 3)
  ⟨0, 0⟩ ⟨1, 0⟩ ⟨0, 1⟩ unit_orientation

/-- The original standard triangle's obtuse corner in its off-diagonal Gram metric. -/
private def obtuse := Triangles.Metric.Corner.ofVertices (Gram.ofCoefficients (2 : Rational) (-1) 3)
  ⟨0, 0⟩ ⟨1, 0⟩ ⟨0, 1⟩ unit_orientation

/-- The original standard triangle's right corner in its Euclidean Gram metric. -/
private def right := Triangles.Metric.Corner.ofVertices (Gram.ofCoefficients (1 : Rational) 0 1)
  ⟨0, 0⟩ ⟨1, 0⟩ ⟨0, 1⟩ unit_orientation

/-- The actual Euclidean corner from the first axis to the rational vector one plus two imaginary units. -/
private def oneTwo := Triangles.Metric.Corner.ofVertices (Gram.ofCoefficients (1 : Rational) 0 1)
  ⟨0, 0⟩ ⟨1, 0⟩ ⟨1, 2⟩ (by decide)

/-- The actual one-plus-two-imaginary corner retains both original metric-turn coordinates. -/
theorem one_two_corner : oneTwo.turn.re = 1 ∧ oneTwo.turn.im = 2 := by
  constructor <;> decide

/-- Canonical direction normalizes that actual one-plus-two-imaginary corner by its original L1 norm three. -/
theorem one_two_direction : oneTwo.direction.value.re = 1 / 3 ∧ oneTwo.direction.value.im = 2 / 3 := by
  constructor <;> decide

/-- An acute metric corner retains positive real and imaginary direction coordinates. -/
theorem acute_corner : acute.direction.value.re = 1 / 2 ∧ acute.direction.value.im = 1 / 2 := by
  constructor <;> decide

/-- An obtuse metric corner retains a negative real and positive imaginary coordinate. -/
theorem obtuse_corner : obtuse.direction.value.re = -(1 / 2) ∧ obtuse.direction.value.im = 1 / 2 := by
  constructor <;> decide

/-- A right metric corner retains the positive imaginary axis. -/
theorem right_corner : right.direction.value.re = 0 ∧ right.direction.value.im = 1 := by
  constructor <;> decide

end TestPurelib.Geometry.Rational.TurningDirections
