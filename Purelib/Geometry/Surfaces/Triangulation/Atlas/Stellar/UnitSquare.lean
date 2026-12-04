module

public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar
public import Purelib.Geometry.Rational.Box.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # The two positively oriented pieces of the rational unit square -/

namespace Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Triangle.UnitSquare

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Triangles (LiesOnTriangle)
open Purelib.Geometry.Rational (Box)

/-- The original unit-square triangle below the diagonal. -/
@[expose] public def lower : Triangle :=
  ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩, by decide +kernel⟩

/-- The original unit-square triangle above the diagonal. -/
@[expose] public def upper : Triangle :=
  ⟨⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 1⟩, by decide +kernel⟩

/-- Select the actual oriented triangle from the original square. -/
@[expose] public def triangle (above : Bool) : Triangle :=
  if above then upper else lower

/-- The two remaining barycentric coefficients have sum at most one. -/
private theorem tail_le_one (first second third : Rational) (firstNonnegative : 0 ≤ first)
    (sum : first + second + third = 1) : second + third ≤ 1 := by
  have translated := Arithmetic.add_le_add_right_direct firstNonnegative (second + third)
  rw [show (0 : Rational) + (second + third) = second + third by ring1,
    show first + (second + third) = first + second + third by ring1, sum] at translated
  exact translated

/-- Closed membership in the lower triangle is the displayed pair of ordered coordinates. -/
public theorem lower_contains (point : Point Rational) :
    lower.Contains point ↔ 0 ≤ point.y ∧ point.y ≤ point.x ∧ point.x ≤ 1 := by
  constructor
  · intro inside
    obtain ⟨a, b, c, aNonnegative, bNonnegative, cNonnegative, sum, readback⟩ := inside
    have x : point.x = b + c := (congrArg Point.x readback).symm.trans (by
      dsimp only [lower, Affine.affineCombinationThree]
      ring1)
    have y : point.y = c := (congrArg Point.y readback).symm.trans (by
      dsimp only [lower, Affine.affineCombinationThree]
      ring1)
    rw [x, y]
    have ordered := Arithmetic.add_le_add_right_direct bNonnegative c
    rw [show (0 : Rational) + c = c by ring1] at ordered
    exact ⟨cNonnegative, ordered, tail_le_one _ _ _ aNonnegative sum⟩
  · intro ⟨nonnegative, ordered, bounded⟩
    exact LiesOnTriangle.ofWeights point _ _ _ (1 - point.x) (point.x - point.y) point.y
      (Arithmetic.sub_nonneg_direct bounded) (Arithmetic.sub_nonneg_direct ordered) nonnegative
      (by ring1) (by apply Point.ext <;> dsimp only [lower, Affine.affineCombinationThree] <;> ring1)

/-- Closed membership in the upper triangle is the complementary ordered-coordinate condition. -/
public theorem upper_contains (point : Point Rational) :
    upper.Contains point ↔ 0 ≤ point.x ∧ point.x ≤ point.y ∧ point.y ≤ 1 := by
  constructor
  · intro inside
    obtain ⟨a, b, c, aNonnegative, bNonnegative, cNonnegative, sum, readback⟩ := inside
    have x : point.x = b := (congrArg Point.x readback).symm.trans (by
      dsimp only [upper, Affine.affineCombinationThree]
      ring1)
    have y : point.y = b + c := (congrArg Point.y readback).symm.trans (by
      dsimp only [upper, Affine.affineCombinationThree]
      ring1)
    rw [x, y]
    have ordered := Arithmetic.add_le_add_right_direct cNonnegative b
    rw [show (0 : Rational) + b = b by ring1, show c + b = b + c by ring1] at ordered
    exact ⟨bNonnegative, ordered, tail_le_one _ _ _ aNonnegative sum⟩
  · intro ⟨nonnegative, ordered, bounded⟩
    exact LiesOnTriangle.ofWeights point _ _ _ (1 - point.y) point.x (point.y - point.x)
      (Arithmetic.sub_nonneg_direct bounded) nonnegative (Arithmetic.sub_nonneg_direct ordered)
      (by ring1) (by apply Point.ext <;> dsimp only [upper, Affine.affineCombinationThree] <;> ring1)

/-- Each original selected triangle lies in the same closed unit square. -/
public theorem inside (above : Bool) (point : Point Rational) (member : (triangle above).Contains point) :
    Box.unit.Contains ⟨point.x, point.y⟩ := by
  cases above
  · obtain ⟨yNonnegative, ordered, xUpper⟩ := (lower_contains point).mp member
    exact ⟨yNonnegative.trans ordered, xUpper, yNonnegative, ordered.trans xUpper⟩
  · obtain ⟨xNonnegative, ordered, yUpper⟩ := (upper_contains point).mp member
    exact ⟨xNonnegative, ordered.trans yUpper, xNonnegative.trans ordered, yUpper⟩

/-- Locate a square point in its selected diagonal triangle, retaining membership in the actual piece. -/
public def locate (point : Point Rational) (member : Box.unit.Contains ⟨point.x, point.y⟩) :
    {above : Bool // (triangle above).Contains point} :=
  if ordered : point.x ≤ point.y then
    ⟨true, (upper_contains point).mpr ⟨member.1, ordered, member.2.2.2⟩⟩
  else
    ⟨false, (lower_contains point).mpr ⟨member.2.2.1,
      (Arithmetic.lt_of_not_ge_direct ordered).le, member.2.1⟩⟩

/-- The original lower triangle's bottom edge reads the displayed square coordinates. -/
public theorem lower_bottom (time : Rational) :
    lower.edge 0 time = ⟨time, 0⟩ := by
  apply Point.ext
  · change (1 - time) * 0 + time * 1 = time
    ring1
  · change (1 - time) * 0 + time * 0 = 0
    ring1

/-- The original lower triangle's right edge reads the displayed square coordinates. -/
public theorem lower_right (time : Rational) :
    lower.edge 1 time = ⟨1, time⟩ := by
  apply Point.ext
  · change (1 - time) * 1 + time * 1 = 1
    ring1
  · change (1 - time) * 0 + time * 1 = time
    ring1

/-- The original lower triangle's diagonal edge reads the displayed square coordinates. -/
public theorem lower_diagonal (time : Rational) :
    lower.edge 2 time = ⟨1 - time, 1 - time⟩ := by
  apply Point.ext
  · change (1 - time) * 1 + time * 0 = 1 - time
    ring1
  · change (1 - time) * 1 + time * 0 = 1 - time
    ring1

/-- The original upper triangle's diagonal edge reads the displayed square coordinates. -/
public theorem upper_diagonal (time : Rational) :
    upper.edge 0 time = ⟨time, time⟩ := by
  apply Point.ext
  · change (1 - time) * 0 + time * 1 = time
    ring1
  · change (1 - time) * 0 + time * 1 = time
    ring1

/-- The original upper triangle's top edge reads the displayed square coordinates. -/
public theorem upper_top (time : Rational) :
    upper.edge 1 time = ⟨1 - time, 1⟩ := by
  apply Point.ext
  · change (1 - time) * 1 + time * 0 = 1 - time
    ring1
  · change (1 - time) * 1 + time * 1 = 1
    ring1

/-- The original upper triangle's left edge reads the displayed square coordinates. -/
public theorem upper_left (time : Rational) :
    upper.edge 2 time = ⟨0, 1 - time⟩ := by
  apply Point.ext
  · change (1 - time) * 0 + time * 0 = 0
    ring1
  · change (1 - time) * 1 + time * 0 = 1 - time
    ring1

end Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Triangle.UnitSquare
