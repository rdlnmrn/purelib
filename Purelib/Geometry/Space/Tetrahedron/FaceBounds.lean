module

public import Purelib.Geometry.Space.Tetrahedron.Fiber
public import Purelib.Data.Rat.Interval.Basic
import Purelib.Data.Rat.Interval.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Affine bounds from the vertices of a tetrahedron face

Select the vertices by their original labels. The interval hull of their
scalar readings encloses the corresponding affine reading of every point
supported on those vertices.
-/

namespace Purelib.Geometry.Space.Tetrahedron.Barycentric

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Fraction.Order.Arithmetic (mul_le_mul_of_nonneg_left_direct)
open Interval (Bounds)
open Interval.Arithmetic (constant hull hull_contains_left hull_contains_right)

/-- A vertex outside the face reads the original selected vertex in its place. -/
private def vertexBounds (values : Fin 4 → Rational) (labels : Fin 4 → Bool)
    (side : Bool) (selected vertex : Fin 4) : Bounds :=
  constant (if labels vertex = side then values vertex else values selected)

/-- The interval hull of the original readings on the specified face. -/
public def faceBounds (values : Fin 4 → Rational) (labels : Fin 4 → Bool)
    (side : Bool) (selected : Fin 4) (_selectedLabel : labels selected = side) : Bounds :=
  let range := vertexBounds values labels side selected
  hull (hull (range 0) (range 1)) (hull (range 2) (range 3))

/-- The face interval contains every original reading on the face. -/
public theorem faceBounds_vertex (values : Fin 4 → Rational) (labels : Fin 4 → Bool)
    (side : Bool) (selected : Fin 4) (selectedLabel : labels selected = side)
    (vertex : Fin 4) (label : labels vertex = side) :
    (faceBounds values labels side selected selectedLabel).Contains (values vertex) := by
  let range := vertexBounds values labels side selected
  have own : (range vertex).Contains (values vertex) := by
    change (constant (if labels vertex = side then values vertex else values selected)).Contains (values vertex)
    rw [ite_eq_left label]
    exact ⟨le_rfl, le_rfl⟩
  have all : ∀ slot : Fin 4, slot = 0 ∨ slot = 1 ∨ slot = 2 ∨ slot = 3 := by decide
  rcases all vertex with equal | equal | equal | equal <;> cases equal
  · exact hull_contains_left _ _ (hull_contains_left _ _ own)
  · exact hull_contains_left _ _ (hull_contains_right _ _ own)
  · exact hull_contains_right _ _ (hull_contains_left _ _ own)
  · exact hull_contains_right _ _ (hull_contains_right _ _ own)

/-- The lower endpoint of a hull is the lower endpoint of one of its original intervals. -/
private theorem hull_lower (first last : Bounds) :
    (hull first last).lower = first.lower ∨ (hull first last).lower = last.lower := by
  change min first.lower last.lower = first.lower ∨ min first.lower last.lower = last.lower
  cases Basic.le_total first.lower last.lower with
  | inl forward => exact Or.inl (Basic.min_eq_left forward)
  | inr reverse => exact Or.inr (Basic.min_eq_right reverse)

/-- The upper endpoint of a hull is the upper endpoint of one of its original intervals. -/
private theorem hull_upper (first last : Bounds) :
    (hull first last).upper = first.upper ∨ (hull first last).upper = last.upper := by
  change max first.upper last.upper = first.upper ∨ max first.upper last.upper = last.upper
  cases Basic.le_total first.upper last.upper with
  | inl forward => exact Or.inr (Basic.max_eq_right forward)
  | inr reverse => exact Or.inl (Basic.max_eq_left reverse)

/-- Either endpoint of a displayed vertex interval reads an actual vertex of the original face. -/
private theorem vertexBounds_attained (values : Fin 4 → Rational) (labels : Fin 4 → Bool)
    (side : Bool) (selected vertex : Fin 4) (selectedLabel : labels selected = side) :
    ∃ original, labels original = side ∧
      (vertexBounds values labels side selected vertex).lower = values original ∧
      (vertexBounds values labels side selected vertex).upper = values original := by
  by_cases onFace : labels vertex = side
  · refine ⟨vertex, onFace, ?_⟩
    unfold vertexBounds
    rw [ite_eq_left onFace]
    exact ⟨rfl, rfl⟩
  · refine ⟨selected, selectedLabel, ?_⟩
    unfold vertexBounds
    rw [ite_eq_right onFace]
    exact ⟨rfl, rfl⟩

/-- The lower endpoint is attained at an original labeled vertex. -/
public theorem faceBounds_lower_attained (values : Fin 4 → Rational) (labels : Fin 4 → Bool)
    (side : Bool) (seed : Fin 4) (sameSide : labels seed = side) :
    ∃ original, labels original = side ∧ (faceBounds values labels side seed sameSide).lower = values original := by
  let range := vertexBounds values labels side seed
  let first := hull (range 0) (range 1)
  let last := hull (range 2) (range 3)
  have member (vertex : Fin 4) (equals : (hull first last).lower = (range vertex).lower) :
      ∃ original, labels original = side ∧ (hull first last).lower = values original := by
    obtain ⟨original, label, lower, _⟩ := vertexBounds_attained values labels side seed vertex sameSide
    exact ⟨original, label, equals.trans lower⟩
  change ∃ original, labels original = side ∧ (hull first last).lower = values original
  cases hull_lower first last with
  | inl firstEq =>
    cases hull_lower (range 0) (range 1) with
    | inl inner => exact member 0 (firstEq.trans inner)
    | inr inner => exact member 1 (firstEq.trans inner)
  | inr lastEq =>
    cases hull_lower (range 2) (range 3) with
    | inl inner => exact member 2 (lastEq.trans inner)
    | inr inner => exact member 3 (lastEq.trans inner)

/-- The upper endpoint is attained at an original labeled vertex. -/
public theorem faceBounds_upper_attained (values : Fin 4 → Rational) (labels : Fin 4 → Bool)
    (side : Bool) (seed : Fin 4) (sameSide : labels seed = side) :
    ∃ original, labels original = side ∧ (faceBounds values labels side seed sameSide).upper = values original := by
  let range := vertexBounds values labels side seed
  let first := hull (range 0) (range 1)
  let last := hull (range 2) (range 3)
  have member (vertex : Fin 4) (equals : (hull first last).upper = (range vertex).upper) :
      ∃ original, labels original = side ∧ (hull first last).upper = values original := by
    obtain ⟨original, label, _, upper⟩ := vertexBounds_attained values labels side seed vertex sameSide
    exact ⟨original, label, equals.trans upper⟩
  change ∃ original, labels original = side ∧ (hull first last).upper = values original
  cases hull_upper first last with
  | inl firstEq =>
    cases hull_upper (range 0) (range 1) with
    | inl inner => exact member 0 (firstEq.trans inner)
    | inr inner => exact member 1 (firstEq.trans inner)
  | inr lastEq =>
    cases hull_upper (range 2) (range 3) with
    | inl inner => exact member 2 (lastEq.trans inner)
    | inr inner => exact member 3 (lastEq.trans inner)

/-- Original barycentric weights preserve an interval containing the readings on their support. -/
public theorem affine_mem {values : Fin 4 → Rational} (point : Barycentric) (bounds : Bounds)
    (inside : ∀ vertex, point.weight vertex ≠ 0 → bounds.Contains (values vertex)) :
    bounds.Contains (point.affine values) := by
  have lower : ∀ vertex, point.weight vertex * bounds.lower ≤ point.weight vertex * values vertex := by
    intro vertex
    by_cases zero : point.weight vertex = 0
    · rw [zero, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left_direct (inside vertex zero).1 (point.nonnegative vertex)
  have upper : ∀ vertex, point.weight vertex * values vertex ≤ point.weight vertex * bounds.upper := by
    intro vertex
    by_cases zero : point.weight vertex = 0
    · rw [zero, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left_direct (inside vertex zero).2 (point.nonnegative vertex)
  have lowerSum := sumFin_le lower
  have upperSum := sumFin_le upper
  rw [sumFin_mul_right point.weight bounds.lower, point.total, one_mul] at lowerSum
  rw [sumFin_mul_right point.weight bounds.upper, point.total, one_mul] at upperSum
  exact ⟨lowerSum, upperSum⟩

/-- The original affine reading stays between the retained face endpoints.

The point has zero barycentric weight at every vertex outside the face.
Its original nonnegative weights sum to one.
-/
public theorem faceBounds_affine (point : Barycentric) (values : Fin 4 → Rational)
    (labels : Fin 4 → Bool) (side : Bool) (selected : Fin 4) (selectedLabel : labels selected = side)
    (outside : ∀ vertex, labels vertex ≠ side → point.weight vertex = 0) :
    (faceBounds values labels side selected selectedLabel).Contains (point.affine values) := by
  apply point.affine_mem
  intro vertex nonzero
  if label : labels vertex = side then
    exact faceBounds_vertex values labels side selected selectedLabel vertex label
  else
    exact (nonzero (outside vertex label)).elim

end Purelib.Geometry.Space.Tetrahedron.Barycentric
