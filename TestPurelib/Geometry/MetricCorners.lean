module

import Purelib.Geometry.Triangles.Metric
import Purelib.Geometry.Triangles.Metric.Lifted
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Data.Rat.Fraction.Order.Basic

/-!
# Exact metric-corner and half-open dissection regressions

A translated skew triangle uses a nonorthonormal positive Gram chart. Axis,
internal seam, terminal and zero-vector cases check the geometric conventions.
Invalid metrics retain the specific failed principal minor.
-/

namespace TestPurelib.Geometry.MetricCorners

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Cast (fromInt natCast_eq_fromInt)
open Purelib.Geometry
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Metric
open Purelib.Geometry.Rational.Plane.Turn (Lifted)
open Point.Vector (displacement opposite)
open Point.Determinant (positionDeterminant)

/-- A positive rational chart with a genuine off-diagonal metric coefficient. -/
private def skew : Gram Rational := Gram.ofCoefficients 2 1 3

/-- The original skew chart has positive leading minors. -/
private theorem skew_positive : skew.Positive := by
  constructor
  · change (0 : Rational) < 2
    decide
  · change (0 : Rational) < 2 * 3 - 1 * 1
    decide

/-- The translated triangle's actual oriented area is positive. -/
private theorem translated_orientation :
    0 < positionDeterminant (displacement (⟨3, -2⟩ : Point Rational) ⟨5, -2⟩)
      (displacement ⟨3, -2⟩ ⟨2, 1⟩) := by
  change (0 : Rational) < (5 - 3) * (1 - -2) - (2 - 3) * (-2 - -2)
  decide

/-- Construct all three corner caches and their dissection from a translated skew triangle. -/
private def translated : Triangles.Metric.Dissection skew ⟨3, -2⟩ ⟨5, -2⟩ ⟨2, 1⟩ :=
  Triangles.Metric.Dissection.ofVertices skew skew_positive _ _ _ translated_orientation

/-- The retained first corner reads its pairing in the actual skew metric. -/
theorem skew_corner_pairing : translated.first.turn.re = 2 := by
  change (2 : Rational) * (5 - 3) * (2 - 3) + 1 * (5 - 3) * (1 - -2) +
    1 * (-2 - -2) * (2 - 3) + 3 * (-2 - -2) * (1 - -2) = 2
  decide

/-- The original Gram determinant is the quadratic parameter of all three retained turns. -/
theorem skew_determinant : skew.determinant = 5 := by
  change (2 : Rational) * 3 - 1 * 1 = 5
  decide

/-- The three cached original corners retain their exact metric pair coordinates. -/
theorem skew_corner_coordinates :
    translated.first.turn.re = 2 ∧ translated.first.turn.im = 6 ∧
    translated.second.turn.re = 6 ∧ translated.second.turn.im = 6 ∧
    translated.third.turn.re = 21 ∧ translated.third.turn.im = 6 := by
  repeat' constructor <;> decide

/-- The three original turn norms are the products of their original side quadrances. -/
theorem skew_corner_norms :
    translated.first.turn.norm = 184 ∧ translated.second.turn.norm = 216 ∧
      translated.third.turn.norm = 621 := by
  constructor
  · rw [translated.first.turn_eq, Gram.turn_norm]
    rw [show (184 : Rational) = fromInt 184 from
      natCast_eq_fromInt 184]
    decide
  · constructor
    · rw [translated.second.turn_eq, Gram.turn_norm]
      rw [show (216 : Rational) = fromInt 216 from
        natCast_eq_fromInt 216]
      decide
    · rw [translated.third.turn_eq, Gram.turn_norm]
      rw [show (621 : Rational) = fromInt 621 from
        natCast_eq_fromInt 621]
      decide

/-- All three retained corner norms are strictly positive. -/
theorem skew_corner_norms_positive :
    0 < translated.first.turn.norm ∧ 0 < translated.second.turn.norm ∧
      0 < translated.third.turn.norm := by
  rw [skew_corner_norms.1, skew_corner_norms.2.1, skew_corner_norms.2.2]
  rw [show (184 : Rational) = fromInt 184 from
    natCast_eq_fromInt 184,
    show (216 : Rational) = fromInt 216 from
      natCast_eq_fromInt 216,
    show (621 : Rational) = fromInt 621 from
      natCast_eq_fromInt 621]
  repeat' constructor <;> decide

/-- The first turn and half-turned third turn compose through the actual cached seam. -/
theorem skew_seam_composition :
    translated.first.turn * translated.third.turn =
      Purelib.Algebra.Quadratic.Pair.scale (skew.quadrance translated.first.right)
        (skew.turn translated.first.left translated.second.left) := by
  rw [translated.first.turn_eq, translated.third_turn]
  exact skew.turn_compose _ _ _

/-- Both coordinates of the actual parameter-five product use the retained original corners. -/
theorem skew_seam_product_coordinates :
    (translated.first.turn * translated.third.turn).re = -138 ∧
      (translated.first.turn * translated.third.turn).im = 138 := by
  constructor
  · change translated.first.turn.re * translated.third.turn.re -
      skew.determinant * translated.first.turn.im * translated.third.turn.im = -138
    rw [skew_corner_coordinates.1, skew_corner_coordinates.2.2.2.2.1,
      skew_corner_coordinates.2.1, skew_corner_coordinates.2.2.2.2.2, skew_determinant]
    rw [show (138 : Rational) = fromInt 138 from
      natCast_eq_fromInt 138]
    decide
  · change translated.first.turn.re * translated.third.turn.im +
      translated.first.turn.im * translated.third.turn.re = 138
    rw [skew_corner_coordinates.1, skew_corner_coordinates.2.2.2.2.2,
      skew_corner_coordinates.2.1, skew_corner_coordinates.2.2.2.2.1]
    rw [show (138 : Rational) = fromInt 138 from
      natCast_eq_fromInt 138]
    decide

/-- Every vector satisfies the constructed skew-triangle partition. -/
theorem skew_partition (vector : Point Rational) :
    Sector.HalfTurnContains skew translated.first.left vector ↔
      Sector.Contains translated.first.left translated.first.right vector ∨
        Sector.Contains (opposite translated.third.left) (opposite translated.third.right) vector ∨
          Sector.Contains translated.second.left translated.second.right vector :=
  translated.partition vector

/-- The ordered boundary vectors are the caches of the original translated triangle. -/
theorem skew_boundary_readbacks :
    translated.first.left = ⟨2, 0⟩ ∧ translated.first.right = ⟨-1, 3⟩ ∧
      opposite translated.third.right = ⟨-3, 3⟩ ∧
        opposite translated.first.left = ⟨-2, 0⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply Point.ext <;> decide

/-- The cached initial ray belongs to the half turn and exactly its first piece. -/
theorem skew_initial_boundary :
    Sector.HalfTurnContains skew translated.first.left translated.first.left ∧
      Sector.Contains translated.first.left translated.first.right translated.first.left ∧
      ¬ Sector.Contains (opposite translated.third.left) (opposite translated.third.right)
        translated.first.left ∧
      ¬ Sector.Contains translated.second.left translated.second.right translated.first.left := by
  have orientation : 0 < positionDeterminant translated.first.left translated.first.right := by
    change (0 : Rational) < (5 - 3) * (1 - -2) - (2 - 3) * (-2 - -2)
    decide
  have first := Sector.initial_included _ _ orientation
  have disjoint := translated.disjoint translated.first.left
  exact ⟨(translated.partition _).mpr (Or.inl first), first,
    fun middle => disjoint.1 ⟨first, middle⟩, fun last => disjoint.2.2 ⟨first, last⟩⟩

/-- The first cached seam is excluded from the first piece and included in the middle. -/
theorem skew_first_seam_boundary :
    Sector.HalfTurnContains skew translated.first.left translated.first.right ∧
      ¬ Sector.Contains translated.first.left translated.first.right translated.first.right ∧
      Sector.Contains (opposite translated.third.left) (opposite translated.third.right)
        translated.first.right ∧
      ¬ Sector.Contains translated.second.left translated.second.right translated.first.right := by
  have orientation : 0 < positionDeterminant (opposite translated.third.left)
      (opposite translated.third.right) := by
    change (0 : Rational) < (-1) * 3 - (-3) * 3
    decide
  have middle : Sector.Contains (opposite translated.third.left) (opposite translated.third.right)
      translated.first.right := by
    rw [← translated.seams.1]
    exact Sector.initial_included _ _ orientation
  exact ⟨(translated.partition _).mpr (Or.inr (Or.inl middle)),
    Sector.terminal_excluded _ _, middle,
    fun last => (translated.disjoint _).2.1 ⟨middle, last⟩⟩

/-- The second cached seam is excluded from the middle and included in the final piece. -/
theorem skew_second_seam_boundary :
    Sector.HalfTurnContains skew translated.first.left (opposite translated.third.right) ∧
      ¬ Sector.Contains translated.first.left translated.first.right (opposite translated.third.right) ∧
      ¬ Sector.Contains (opposite translated.third.left) (opposite translated.third.right)
        (opposite translated.third.right) ∧
      Sector.Contains translated.second.left translated.second.right (opposite translated.third.right) := by
  have orientation : 0 < positionDeterminant translated.second.left translated.second.right := by
    change (0 : Rational) < (-3) * 0 - (-2) * 3
    decide
  have last : Sector.Contains translated.second.left translated.second.right
      (opposite translated.third.right) := by
    rw [translated.seams.2.1]
    exact Sector.initial_included _ _ orientation
  exact ⟨(translated.partition _).mpr (Or.inr (Or.inr last)),
    fun first => (translated.disjoint _).2.2 ⟨first, last⟩,
    Sector.terminal_excluded _ _, last⟩

/-- Zero lies outside the cached half turn and all three pieces. -/
theorem skew_zero_boundary :
    ¬ Sector.HalfTurnContains skew translated.first.left ⟨0, 0⟩ ∧
      ¬ Sector.Contains translated.first.left translated.first.right ⟨0, 0⟩ ∧
      ¬ Sector.Contains (opposite translated.third.left) (opposite translated.third.right) ⟨0, 0⟩ ∧
      ¬ Sector.Contains translated.second.left translated.second.right ⟨0, 0⟩ := by
  have first := Sector.zero_excluded translated.first.left translated.first.right
  have middle := Sector.zero_excluded (opposite translated.third.left) (opposite translated.third.right)
  have last := Sector.zero_excluded translated.second.left translated.second.right
  exact ⟨fun half => ((translated.partition _).mp half).elim first (fun rest => rest.elim middle last),
    first, middle, last⟩

/-- The opposite cached initial ray lies outside the half turn and all three pieces. -/
theorem skew_terminal_boundary :
    ¬ Sector.HalfTurnContains skew translated.first.left (opposite translated.first.left) ∧
      ¬ Sector.Contains translated.first.left translated.first.right (opposite translated.first.left) ∧
      ¬ Sector.Contains (opposite translated.third.left) (opposite translated.third.right)
        (opposite translated.first.left) ∧
      ¬ Sector.Contains translated.second.left translated.second.right (opposite translated.first.left) := by
  have half : ¬ Sector.HalfTurnContains skew translated.first.left (opposite translated.first.left) := by
    change ¬ ((0 : Rational) < 2 * 0 - (-2) * 0 ∨
      2 * 0 - (-2) * 0 = 0 ∧ 0 < 2 * 2 * (-2) + 1 * 2 * 0 + 1 * 0 * (-2) + 3 * 0 * 0)
    decide
  exact ⟨half, fun first => half ((translated.partition _).mpr (Or.inl first)),
    fun middle => half ((translated.partition _).mpr (Or.inr (Or.inl middle))),
    fun last => half ((translated.partition _).mpr (Or.inr (Or.inr last)))⟩

/-- The actual translated skew-triangle corners compose to a lifted half turn with zero winding. -/
theorem skew_lifted_sum : translated.liftedSum skew_positive = Lifted.halfTurn skew_positive.2 :=
  translated.liftedSum_eq_halfTurn skew_positive

/-- The standard initial axis belongs to the first piece. -/
theorem initial_axis : Sector.Contains (⟨1, 0⟩ : Point Rational) ⟨0, 1⟩ ⟨1, 0⟩ := by
  constructor
  · change (0 : Rational) ≤ 1 * 0 - 1 * 0
    decide
  · change (0 : Rational) < 1 * 1 - 0 * 0
    decide

/-- The first seam belongs to the following piece. -/
theorem first_seam : Sector.Contains (⟨0, 1⟩ : Point Rational) ⟨-1, 1⟩ ⟨0, 1⟩ := by
  constructor
  · change (0 : Rational) ≤ 0 * 1 - 0 * 1
    decide
  · change (0 : Rational) < 0 * 1 - -1 * 1
    decide

/-- The second seam belongs to the final piece. -/
theorem second_seam : Sector.Contains (⟨-1, 1⟩ : Point Rational) ⟨-1, 0⟩ ⟨-1, 1⟩ := by
  constructor
  · change (0 : Rational) ≤ -1 * 1 - -1 * 1
    decide
  · change (0 : Rational) < -1 * 0 - -1 * 1
    decide

/-- The terminal opposite ray is excluded from the original metric half plane. -/
theorem terminal_axis : ¬ Sector.HalfTurnContains skew (⟨1, 0⟩ : Point Rational) ⟨-1, 0⟩ := by
  change ¬ ((0 : Rational) < 1 * 0 - -1 * 0 ∨
    1 * 0 - -1 * 0 = 0 ∧ 0 < 2 * 1 * -1 + 1 * 1 * 0 + 1 * 0 * -1 + 3 * 0 * 0)
  decide

/-- The zero vector cannot be mistaken for an initial or terminal ray. -/
theorem zero_vector : ¬ Sector.Contains (⟨1, 0⟩ : Point Rational) ⟨0, 1⟩ ⟨0, 0⟩ :=
  Sector.zero_excluded _ _

/-- Preparation identifies failure of the first principal minor. -/
theorem reject_first :
    (match (Gram.ofCoefficients (-1 : Rational) 0 1).prepare with
    | .nonpositiveFirst _ => True
    | _ => False) := by
  change True
  exact True.intro

/-- Preparation identifies a failed determinant after the first principal minor passes. -/
theorem reject_determinant :
    (match (Gram.ofCoefficients (1 : Rational) 2 1).prepare with
    | .nonpositiveDeterminant _ _ => True
    | _ => False) := by
  change True
  exact True.intro

end TestPurelib.Geometry.MetricCorners
