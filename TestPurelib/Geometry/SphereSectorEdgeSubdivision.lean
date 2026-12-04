module

import Purelib.Geometry.Triangles.ClippedTriangle.Fan.EdgeSubdivision
import Purelib.Geometry.Rational.Affine

/-! Ordinary-import clients of affine subdivision through original grid cuts. -/

namespace TestPurelib.Geometry.SphereSectorEdgeSubdivision

open Purelib.Geometry.Triangles.ClippedTriangle.Fan
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Triangles
open Purelib.Geometry.Rational

/-- An x/y cut sequence keeps the independently cut triangle and its affine children in agreement. -/
example (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    continuationReading [(.x, 2, true), (.y, 2, true)] ⟨⟨-1, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩⟩ =
      continuationReading [(.x, 2, true), (.y, 2, true)]
        ⟨⟨-1, 0⟩, Affine.line ⟨-1, 0⟩ (⟨1, 0⟩ - ⟨-1, 0⟩) time, ⟨0, 2⟩⟩ +
      continuationReading [(.x, 2, true), (.y, 2, true)]
        ⟨Affine.line ⟨-1, 0⟩ (⟨1, 0⟩ - ⟨-1, 0⟩) time, ⟨1, 0⟩, ⟨0, 2⟩⟩ := by
  apply continuationReading_subdivide_contained _ _ _ _ _ lower upper
  intro step member
  have cases : step = (.x, 2, true) ∨ step = (.y, 2, true) := by
    rcases List.mem_cons.mp member with first | rest
    · exact Or.inl first
    · rcases List.mem_cons.mp rest with second | impossible
      · exact Or.inr second
      · exact (List.not_mem_nil impossible).elim
  rcases cases with equal | equal <;> cases equal <;>
    (refine ⟨?_, ?_, ?_⟩ <;> rw [ClippedTriangle.reading_axis] <;> decide +kernel)

/-- Endpoint subdivision remains valid even for an arbitrary crossing suffix. -/
example (steps : List (ClippedTriangle.Axis × Rational × Bool)) (a b c : Canonical) :
    continuationReading ((.x, 0, true) :: steps) ⟨a, b, c⟩ =
      continuationReading ((.x, 0, true) :: steps) ⟨a, Affine.line a (b - a) 1, c⟩ +
        continuationReading ((.x, 0, true) :: steps) ⟨Affine.line a (b - a) 1, b, c⟩ :=
  continuationReading_subdivide_one _ _ _ _

/-- An exterior x cut preserves subdivision through any subsequent actual grid cuts. -/
example (steps : List (ClippedTriangle.Axis × Rational × Bool)) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    continuationReading ((.x, 2, true) :: steps) ⟨⟨3, 0⟩, ⟨4, 0⟩, ⟨3, 2⟩⟩ =
      continuationReading ((.x, 2, true) :: steps)
        ⟨⟨3, 0⟩, Affine.line ⟨3, 0⟩ (⟨4, 0⟩ - ⟨3, 0⟩) time, ⟨3, 2⟩⟩ +
      continuationReading ((.x, 2, true) :: steps)
        ⟨Affine.line ⟨3, 0⟩ (⟨4, 0⟩ - ⟨3, 0⟩) time, ⟨4, 0⟩, ⟨3, 2⟩⟩ := by
  apply continuationReading_subdivide_opposite _ _ _ _ _ _ _ _ lower upper
  refine ⟨?_, ?_, ?_⟩ <;> rw [AffineCut.reading_opposite, ClippedTriangle.reading_axis] <;> decide +kernel

/-- Two diagonals with a common affine point give the same two-triangle reading. -/
example (a b c d : Canonical) (s t : Rational)
    (sl : 0 ≤ s) (su : s ≤ 1) (tl : 0 ≤ t) (tu : t ≤ 1)
    (meet : Affine.line a (c - a) s = Affine.line b (d - b) t) :
    continuationReading [] ⟨a, b, c⟩ + continuationReading [] ⟨a, c, d⟩ =
      continuationReading [] ⟨a, b, d⟩ + continuationReading [] ⟨b, c, d⟩ :=
  continuationReading_diagonal_flip_of_subdivision []
    (fun a b c time _ _ => continuationReading_subdivide_empty a b c time)
    a b c d s t sl su tl tu meet

/-- An actual crossing x cut retains the midpoint subdivision through arbitrary later cuts. -/
example (steps : List (ClippedTriangle.Axis × Rational × Bool)) :
    continuationReading ((.x, 0, true) :: steps) ⟨⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩⟩ =
      continuationReading ((.x, 0, true) :: steps)
        ⟨⟨1, 0⟩, Affine.line ⟨1, 0⟩ (⟨-1, 0⟩ - ⟨1, 0⟩) (1 / 2), ⟨0, 1⟩⟩ +
      continuationReading ((.x, 0, true) :: steps)
        ⟨Affine.line ⟨1, 0⟩ (⟨-1, 0⟩ - ⟨1, 0⟩) (1 / 2), ⟨-1, 0⟩, ⟨0, 1⟩⟩ :=
  continuationReading_subdivide_crossing_midpoint steps

/-- The original y-cut crossing fraction splits a nondegenerate triangle through any later cuts. -/
example (steps : List (ClippedTriangle.Axis × Rational × Bool)) :
    let t := AffineCut.fraction
      (AffineCut.reading false (ClippedTriangle.lineStart .y 0) (ClippedTriangle.lineEnd .y 0) ⟨1, 2⟩)
      (AffineCut.reading false (ClippedTriangle.lineStart .y 0) (ClippedTriangle.lineEnd .y 0) ⟨0, -1⟩)
    continuationReading ((.y, 0, true) :: steps) ⟨⟨1, 2⟩, ⟨0, -1⟩, ⟨2, -2⟩⟩ =
      continuationReading ((.y, 0, true) :: steps)
        ⟨⟨1, 2⟩, Affine.line ⟨1, 2⟩ (⟨0, -1⟩ - ⟨1, 2⟩) t, ⟨2, -2⟩⟩ +
      continuationReading ((.y, 0, true) :: steps)
        ⟨Affine.line ⟨1, 2⟩ (⟨0, -1⟩ - ⟨1, 2⟩) t, ⟨0, -1⟩, ⟨2, -2⟩⟩ := by
  apply continuationReading_subdivide_at_crossing
  all_goals (rw [ClippedTriangle.level_y]; decide +kernel)

/-- The actual child crossing lies between the independently computed original axis crossings. -/
example (axis : ClippedTriangle.Axis) (cut : Rational) (a b c : Canonical) (time : Rational)
    (apex : 0 < AffineCut.reading false (ClippedTriangle.lineStart axis cut)
      (ClippedTriangle.lineEnd axis cut) a)
    (bOpposite : AffineCut.reading false (ClippedTriangle.lineStart axis cut)
      (ClippedTriangle.lineEnd axis cut) b ≤ 0)
    (cOpposite : AffineCut.reading false (ClippedTriangle.lineStart axis cut)
      (ClippedTriangle.lineEnd axis cut) c ≤ 0)
    (lower : 0 ≤ time)
    (before : time ≤ AffineCut.fraction
      (AffineCut.reading false (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) a)
      (AffineCut.reading false (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) b))
    (middle : 0 < AffineCut.reading false (ClippedTriangle.lineStart axis cut)
      (ClippedTriangle.lineEnd axis cut) (Affine.line a (b - a) time)) :
    let first := ClippedTriangle.lineStart axis cut
    let last := ClippedTriangle.lineEnd axis cut
    let m := Affine.line a (b - a) time
    let p := ClippedTriangle.toCanonical (ClippedTriangle.crossingPoint first last false
      (ClippedTriangle.toPoint a) (ClippedTriangle.toPoint b))
    let q := ClippedTriangle.toCanonical (ClippedTriangle.crossingPoint first last false
      (ClippedTriangle.toPoint a) (ClippedTriangle.toPoint c))
    let r := ClippedTriangle.toCanonical (ClippedTriangle.crossingPoint first last false
      (ClippedTriangle.toPoint m) (ClippedTriangle.toPoint c))
    ∃ k : Rational, 0 ≤ k ∧ k ≤ 1 ∧ r = Affine.line q (p - q) k := by
  let first := ClippedTriangle.lineStart axis cut
  let last := ClippedTriangle.lineEnd axis cut
  let m := Affine.line a (b - a) time
  let s := AffineCut.fraction (AffineCut.reading false first last a) (AffineCut.reading false first last b)
  let u := AffineCut.fraction (AffineCut.reading false first last m) (AffineCut.reading false first last c)
  refine ⟨(time * (1 - u)) / s, ?_⟩
  exact childCrossing_between_originals first last a b c false time apex bOpposite cOpposite lower before middle

/-- Original and child caches refine their shared fan for the empty actual suffix. -/
example {first last : Canonical}
    {triangle childTriangle : Purelib.Topology.Mesh.CoordinateTriangulation.CoordinateTriangle}
    {apex : AffineCut.Apex first last triangle} {childApex : AffineCut.Apex first last childTriangle}
    (original : AffineCut.CrossingCache first last triangle apex)
    (child : AffineCut.CrossingCache first last childTriangle childApex) (time : Rational)
    (sameSide : childApex.2.val = apex.2.val)
    (firstEq : child.original.first = Affine.line original.original.first
      (original.original.second - original.original.first) time)
    (secondEq : child.original.second = original.original.second)
    (thirdEq : child.original.third = original.original.third)
    (lower : 0 ≤ time) (before : time ≤ original.fractions.1) :
    continuationReading [] ⟨original.points.1, original.original.third, original.points.2⟩ =
      continuationReading [] ⟨child.points.1, original.original.third, child.points.2⟩ +
        continuationReading [] ⟨child.points.2, original.original.third, original.points.2⟩ :=
  continuationReading_refine_original_child_fans []
    (fun a b c time _ _ => continuationReading_subdivide_empty a b c time)
    original child time sameSide firstEq secondEq thirdEq lower before

/-- A strict positive-apex x crossing retains its actual selected triangle through any suffix. -/
example (steps : List (ClippedTriangle.Axis × Rational × Bool)) :
    let first := ClippedTriangle.lineStart .x 0
    let last := ClippedTriangle.lineEnd .x 0
    let a : Canonical := ⟨-1, 0⟩
    let b : Canonical := ⟨1, 0⟩
    let c : Canonical := ⟨1, 2⟩
    let p := ClippedTriangle.toCanonical (ClippedTriangle.crossingPoint first last true
      (ClippedTriangle.toPoint a) (ClippedTriangle.toPoint b))
    let q := ClippedTriangle.toCanonical (ClippedTriangle.crossingPoint first last true
      (ClippedTriangle.toPoint a) (ClippedTriangle.toPoint c))
    continuationReading ((.x, 0, true) :: steps) ⟨a, b, c⟩ = continuationReading steps ⟨a, p, q⟩ := by
  apply continuationReading_first_positive
  all_goals (rw [ClippedTriangle.level_x]; decide +kernel)

/-- Opposite-direction axis cuts retain the same strict crossing point. -/
example (axis : ClippedTriangle.Axis) (cut : Rational) (a b : Canonical)
    (outside : 0 < AffineCut.reading false (ClippedTriangle.lineStart axis cut)
      (ClippedTriangle.lineEnd axis cut) a)
    (inside : AffineCut.reading false (ClippedTriangle.lineStart axis cut)
      (ClippedTriangle.lineEnd axis cut) b < 0) :
    ClippedTriangle.toCanonical (ClippedTriangle.crossingPoint (ClippedTriangle.lineStart axis cut)
      (ClippedTriangle.lineEnd axis cut) false (ClippedTriangle.toPoint a) (ClippedTriangle.toPoint b)) =
    ClippedTriangle.toCanonical (ClippedTriangle.crossingPoint (ClippedTriangle.lineStart axis cut)
      (ClippedTriangle.lineEnd axis cut) true (ClippedTriangle.toPoint b) (ClippedTriangle.toPoint a)) := by
  have equal := crossingPoint_reverse (ClippedTriangle.lineStart axis cut)
    (ClippedTriangle.lineEnd axis cut) a b false outside inside
  exact equal

/-- A strict x crossing before its midpoint preserves independently cut children through the same suffix. -/
example (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (subdivide : ∀ (a b c : Canonical) (time : Rational), 0 ≤ time → time ≤ 1 →
      continuationReading steps ⟨a, b, c⟩ =
        continuationReading steps ⟨a, Affine.line a (b - a) time, c⟩ +
          continuationReading steps ⟨Affine.line a (b - a) time, b, c⟩) :
    continuationReading ((.x, 0, true) :: steps) ⟨⟨1, 0⟩, ⟨-1, 0⟩, ⟨-1, 1⟩⟩ =
      continuationReading ((.x, 0, true) :: steps)
        ⟨⟨1, 0⟩, Affine.line ⟨1, 0⟩ (⟨-1, 0⟩ - ⟨1, 0⟩) (1 / 4), ⟨-1, 1⟩⟩ +
      continuationReading ((.x, 0, true) :: steps)
        ⟨Affine.line ⟨1, 0⟩ (⟨-1, 0⟩ - ⟨1, 0⟩) (1 / 4), ⟨-1, 0⟩, ⟨-1, 1⟩⟩ := by
  apply continuationReading_subdivide_through_crossing_closed steps subdivide
  · rw [ClippedTriangle.level_x]; decide +kernel
  · rw [ClippedTriangle.level_x]; decide +kernel
  · rw [ClippedTriangle.level_x]; decide +kernel
  · rw [ClippedTriangle.level_x]; decide +kernel
  · decide +kernel
  · decide +kernel

/-- A non-midpoint split before an x crossing retains a repeated cut-boundary vertex. -/
example (steps : List (ClippedTriangle.Axis × Rational × Bool)) :
    continuationReading ((.x, 0, true) :: steps) ⟨⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩⟩ =
      continuationReading ((.x, 0, true) :: steps)
        ⟨⟨1, 0⟩, Affine.line ⟨1, 0⟩ (⟨-1, 0⟩ - ⟨1, 0⟩) (1 / 4), ⟨0, 1⟩⟩ +
      continuationReading ((.x, 0, true) :: steps)
        ⟨Affine.line ⟨1, 0⟩ (⟨-1, 0⟩ - ⟨1, 0⟩) (1 / 4), ⟨-1, 0⟩, ⟨0, 1⟩⟩ := by
  apply continuationReading_subdivide_before_boundary
  all_goals (rw [ClippedTriangle.level_x]; decide +kernel)

/-- A y-cut split at its non-midpoint crossing retains an independent boundary vertex. -/
example (steps : List (ClippedTriangle.Axis × Rational × Bool)) :
    continuationReading ((.y, 0, true) :: steps) ⟨⟨0, 2⟩, ⟨0, -1⟩, ⟨1, 0⟩⟩ =
      continuationReading ((.y, 0, true) :: steps)
        ⟨⟨0, 2⟩, Affine.line ⟨0, 2⟩ (⟨0, -1⟩ - ⟨0, 2⟩) (2 / 3), ⟨1, 0⟩⟩ +
      continuationReading ((.y, 0, true) :: steps)
        ⟨Affine.line ⟨0, 2⟩ (⟨0, -1⟩ - ⟨0, 2⟩) (2 / 3), ⟨0, -1⟩, ⟨1, 0⟩⟩ := by
  apply continuationReading_subdivide_on_crossing_closed
  · rw [ClippedTriangle.level_y]; decide +kernel
  · rw [ClippedTriangle.level_y]; decide +kernel
  · rw [ClippedTriangle.level_y]; decide +kernel
  · rw [ClippedTriangle.level_y]; decide +kernel
  · decide +kernel
  · decide +kernel

/-- A post-crossing x split compares the independently cut fans through the same suffix. -/
example (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (subdivide : ∀ (a b c : Canonical) (time : Rational), 0 ≤ time → time ≤ 1 →
      continuationReading steps ⟨a, b, c⟩ =
        continuationReading steps ⟨a, Affine.line a (b - a) time, c⟩ +
          continuationReading steps ⟨Affine.line a (b - a) time, b, c⟩) :
    continuationReading ((.x, 0, true) :: steps) ⟨⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩⟩ =
      continuationReading ((.x, 0, true) :: steps)
        ⟨⟨1, 0⟩, Affine.line ⟨1, 0⟩ (⟨-1, 0⟩ - ⟨1, 0⟩) (3 / 4), ⟨0, 1⟩⟩ +
      continuationReading ((.x, 0, true) :: steps)
        ⟨Affine.line ⟨1, 0⟩ (⟨-1, 0⟩ - ⟨1, 0⟩) (3 / 4), ⟨-1, 0⟩, ⟨0, 1⟩⟩ := by
  apply continuationReading_subdivide_first_negative steps subdivide
  · rw [ClippedTriangle.level_x]; decide +kernel
  · rw [ClippedTriangle.level_x]; decide +kernel
  · rw [ClippedTriangle.level_x]; decide +kernel
  · decide +kernel
  · decide +kernel

/-- The opposite y half also preserves a post-crossing split with a boundary vertex. -/
example (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (subdivide : ∀ (a b c : Canonical) (time : Rational), 0 ≤ time → time ≤ 1 →
      continuationReading steps ⟨a, b, c⟩ =
        continuationReading steps ⟨a, Affine.line a (b - a) time, c⟩ +
          continuationReading steps ⟨Affine.line a (b - a) time, b, c⟩) :
    continuationReading ((.y, 0, false) :: steps) ⟨⟨0, 1⟩, ⟨0, -1⟩, ⟨1, 0⟩⟩ =
      continuationReading ((.y, 0, false) :: steps)
        ⟨⟨0, 1⟩, Affine.line ⟨0, 1⟩ (⟨0, -1⟩ - ⟨0, 1⟩) (3 / 4), ⟨1, 0⟩⟩ +
      continuationReading ((.y, 0, false) :: steps)
        ⟨Affine.line ⟨0, 1⟩ (⟨0, -1⟩ - ⟨0, 1⟩) (3 / 4), ⟨0, -1⟩, ⟨1, 0⟩⟩ := by
  apply continuationReading_subdivide_first_negative_side steps subdivide
  · rw [ClippedTriangle.level_y]; decide +kernel
  · rw [ClippedTriangle.level_y]; decide +kernel
  · rw [ClippedTriangle.level_y]; decide +kernel
  · decide +kernel
  · decide +kernel

/-- Every bounded split of a strict positive-apex x crossing works on either selected side. -/
example (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (subdivide : ∀ (a b c : Canonical) (time : Rational), 0 ≤ time → time ≤ 1 →
      continuationReading steps ⟨a, b, c⟩ =
        continuationReading steps ⟨a, Affine.line a (b - a) time, c⟩ +
          continuationReading steps ⟨Affine.line a (b - a) time, b, c⟩)
    (side : Bool) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    continuationReading ((.x, 0, side) :: steps) ⟨⟨-1, 0⟩, ⟨1, 0⟩, ⟨1, 2⟩⟩ =
      continuationReading ((.x, 0, side) :: steps)
        ⟨⟨-1, 0⟩, Affine.line ⟨-1, 0⟩ (⟨1, 0⟩ - ⟨-1, 0⟩) time, ⟨1, 2⟩⟩ +
      continuationReading ((.x, 0, side) :: steps)
        ⟨Affine.line ⟨-1, 0⟩ (⟨1, 0⟩ - ⟨-1, 0⟩) time, ⟨1, 0⟩, ⟨1, 2⟩⟩ := by
  apply continuationReading_subdivide_first_positive_side steps subdivide
  · rw [ClippedTriangle.level_x]; decide +kernel
  · rw [ClippedTriangle.level_x]; decide +kernel
  · rw [ClippedTriangle.level_x]; decide +kernel
  · exact lower
  · exact upper

/-- An arbitrary bounded split opposite a strict positive y apex uses the actual child crossing. -/
example (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (subdivide : ∀ (a b c : Canonical) (time : Rational), 0 ≤ time → time ≤ 1 →
      continuationReading steps ⟨a, b, c⟩ =
        continuationReading steps ⟨a, Affine.line a (b - a) time, c⟩ +
          continuationReading steps ⟨Affine.line a (b - a) time, b, c⟩)
    (side : Bool) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    continuationReading ((.y, 0, side) :: steps) ⟨⟨0, 1⟩, ⟨2, 2⟩, ⟨0, -1⟩⟩ =
      continuationReading ((.y, 0, side) :: steps)
        ⟨⟨0, 1⟩, Affine.line ⟨0, 1⟩ (⟨2, 2⟩ - ⟨0, 1⟩) time, ⟨0, -1⟩⟩ +
      continuationReading ((.y, 0, side) :: steps)
        ⟨Affine.line ⟨0, 1⟩ (⟨2, 2⟩ - ⟨0, 1⟩) time, ⟨2, 2⟩, ⟨0, -1⟩⟩ := by
  apply continuationReading_subdivide_opposite_positive_side steps subdivide
  · rw [ClippedTriangle.level_y]; decide +kernel
  · rw [ClippedTriangle.level_y]; decide +kernel
  · rw [ClippedTriangle.level_y]; decide +kernel
  · exact lower
  · exact upper

/-- Either x half preserves every bounded split opposite a strict negative apex. -/
example (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (subdivide : ∀ (a b c : Canonical) (time : Rational), 0 ≤ time → time ≤ 1 →
      continuationReading steps ⟨a, b, c⟩ =
        continuationReading steps ⟨a, Affine.line a (b - a) time, c⟩ +
          continuationReading steps ⟨Affine.line a (b - a) time, b, c⟩)
    (side : Bool) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    continuationReading ((.x, 0, side) :: steps) ⟨⟨-1, 0⟩, ⟨-2, 2⟩, ⟨1, 0⟩⟩ =
      continuationReading ((.x, 0, side) :: steps)
        ⟨⟨-1, 0⟩, Affine.line ⟨-1, 0⟩ (⟨-2, 2⟩ - ⟨-1, 0⟩) time, ⟨1, 0⟩⟩ +
      continuationReading ((.x, 0, side) :: steps)
        ⟨Affine.line ⟨-1, 0⟩ (⟨-2, 2⟩ - ⟨-1, 0⟩) time, ⟨-2, 2⟩, ⟨1, 0⟩⟩ := by
  apply continuationReading_subdivide_opposite_negative_side steps subdivide
  · rw [ClippedTriangle.level_x]; decide +kernel
  · rw [ClippedTriangle.level_x]; decide +kernel
  · rw [ClippedTriangle.level_x]; decide +kernel
  · exact lower
  · exact upper

/-- A strict mixed x crossing before the cut compares the actual selected fans. -/
example (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (subdivide : ∀ (a b c : Canonical) (time : Rational), 0 ≤ time → time ≤ 1 →
      continuationReading steps ⟨a, b, c⟩ =
        continuationReading steps ⟨a, Affine.line a (b - a) time, c⟩ +
          continuationReading steps ⟨Affine.line a (b - a) time, b, c⟩)
    (side : Bool) :
    continuationReading ((.x, 0, side) :: steps) ⟨⟨-2, 0⟩, ⟨1, 0⟩, ⟨-1, 1⟩⟩ =
      continuationReading ((.x, 0, side) :: steps)
        ⟨⟨-2, 0⟩, Affine.line ⟨-2, 0⟩ (⟨1, 0⟩ - ⟨-2, 0⟩) (1 / 2), ⟨-1, 1⟩⟩ +
      continuationReading ((.x, 0, side) :: steps)
        ⟨Affine.line ⟨-2, 0⟩ (⟨1, 0⟩ - ⟨-2, 0⟩) (1 / 2), ⟨1, 0⟩, ⟨-1, 1⟩⟩ := by
  apply continuationReading_mixed_positive_before_side steps subdivide
  · rw [ClippedTriangle.level_x]; decide +kernel
  · rw [ClippedTriangle.level_x]; decide +kernel
  · rw [ClippedTriangle.level_x]; decide +kernel
  · rw [ClippedTriangle.level_x]; decide +kernel
  · decide +kernel
  · decide +kernel

/-- Every bounded mixed y crossing split works on either independently selected half. -/
example (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (subdivide : ∀ (a b c : Canonical) (time : Rational), 0 ≤ time → time ≤ 1 →
      continuationReading steps ⟨a, b, c⟩ =
        continuationReading steps ⟨a, Affine.line a (b - a) time, c⟩ +
          continuationReading steps ⟨Affine.line a (b - a) time, b, c⟩)
    (side : Bool) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    continuationReading ((.y, 0, side) :: steps) ⟨⟨0, -2⟩, ⟨0, 1⟩, ⟨1, -1⟩⟩ =
      continuationReading ((.y, 0, side) :: steps)
        ⟨⟨0, -2⟩, Affine.line ⟨0, -2⟩ (⟨0, 1⟩ - ⟨0, -2⟩) time, ⟨1, -1⟩⟩ +
      continuationReading ((.y, 0, side) :: steps)
        ⟨Affine.line ⟨0, -2⟩ (⟨0, 1⟩ - ⟨0, -2⟩) time, ⟨0, 1⟩, ⟨1, -1⟩⟩ := by
  apply continuationReading_subdivide_mixed_positive_side steps subdivide
  · rw [ClippedTriangle.level_y]; decide +kernel
  · rw [ClippedTriangle.level_y]; decide +kernel
  · rw [ClippedTriangle.level_y]; decide +kernel
  · exact lower
  · exact upper

/-- Every bounded opposite mixed x split works on either selected half. -/
example (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (subdivide : ∀ (a b c : Canonical) (time : Rational), 0 ≤ time → time ≤ 1 →
      continuationReading steps ⟨a, b, c⟩ =
        continuationReading steps ⟨a, Affine.line a (b - a) time, c⟩ +
          continuationReading steps ⟨Affine.line a (b - a) time, b, c⟩)
    (side : Bool) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    continuationReading ((.x, 0, side) :: steps) ⟨⟨2, 0⟩, ⟨-1, 0⟩, ⟨1, 1⟩⟩ =
      continuationReading ((.x, 0, side) :: steps)
        ⟨⟨2, 0⟩, Affine.line ⟨2, 0⟩ (⟨-1, 0⟩ - ⟨2, 0⟩) time, ⟨1, 1⟩⟩ +
      continuationReading ((.x, 0, side) :: steps)
        ⟨Affine.line ⟨2, 0⟩ (⟨-1, 0⟩ - ⟨2, 0⟩) time, ⟨-1, 0⟩, ⟨1, 1⟩⟩ := by
  apply continuationReading_subdivide_mixed_negative_side steps subdivide
  · rw [ClippedTriangle.level_x]; decide +kernel
  · rw [ClippedTriangle.level_x]; decide +kernel
  · rw [ClippedTriangle.level_x]; decide +kernel
  · exact lower
  · exact upper

/-- All strict cut-level inputs use the actual same-suffix subdivision interface. -/
example (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (subdivide : ∀ (a b c : Canonical) (time : Rational), 0 ≤ time → time ≤ 1 →
      continuationReading steps ⟨a, b, c⟩ =
        continuationReading steps ⟨a, Affine.line a (b - a) time, c⟩ +
          continuationReading steps ⟨Affine.line a (b - a) time, b, c⟩)
    (axis : ClippedTriangle.Axis) (cut : Rational) (side : Bool) (a b c : Canonical) (time : Rational)
    (aNonzero : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) a ≠ 0)
    (bNonzero : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) b ≠ 0)
    (cNonzero : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) c ≠ 0)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    continuationReading ((axis, cut, side) :: steps) ⟨a, b, c⟩ =
      continuationReading ((axis, cut, side) :: steps) ⟨a, Affine.line a (b - a) time, c⟩ +
        continuationReading ((axis, cut, side) :: steps) ⟨Affine.line a (b - a) time, b, c⟩ :=
  continuationReading_subdivide_strict_vertices steps subdivide axis cut side a b c time
    aNonzero bNonzero cNonzero lower upper

/-- A first vertex on an arbitrary cut supports every bounded split and either side. -/
example (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (subdivide : ∀ (a b c : Canonical) (time : Rational), 0 ≤ time → time ≤ 1 →
      continuationReading steps ⟨a, b, c⟩ =
        continuationReading steps ⟨a, Affine.line a (b - a) time, c⟩ +
          continuationReading steps ⟨Affine.line a (b - a) time, b, c⟩)
    (axis : ClippedTriangle.Axis) (cut : Rational) (side : Bool) (a b c : Canonical) (time : Rational)
    (aZero : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) a = 0)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    continuationReading ((axis, cut, side) :: steps) ⟨a, b, c⟩ =
      continuationReading ((axis, cut, side) :: steps) ⟨a, Affine.line a (b - a) time, c⟩ +
        continuationReading ((axis, cut, side) :: steps) ⟨Affine.line a (b - a) time, b, c⟩ :=
  continuationReading_subdivide_first_boundary steps subdivide axis cut side a b c time aZero lower upper

/-- Every actual cut sequence supports every bounded affine edge split. -/
example (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (a b c : Canonical) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    continuationReading steps ⟨a, b, c⟩ =
      continuationReading steps ⟨a, Affine.line a (b - a) time, c⟩ +
        continuationReading steps ⟨Affine.line a (b - a) time, b, c⟩ :=
  continuationReading_subdivide steps a b c time lower upper

/-- The actual retained cuts have zero continued split defect for any suffix. -/
example (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (axis : ClippedTriangle.Axis) (cut : Rational) (side : Bool)
    (triangles : List Purelib.Topology.Mesh.CoordinateTriangulation.CoordinateTriangle) :
    continuationDefect steps side (cutAll axis cut triangles) = 0 :=
  continuationDefect_of_edgeSubdivision steps axis cut side (cutAll axis cut triangles)
    (continuationReading_subdivide steps)

/-- A repeated boundary vertex survives independently executed crossing cuts and suffixes. -/
example (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    continuationReading ((.x, 0, true) :: (.y, 0, false) :: steps)
        ⟨⟨0, 0⟩, ⟨1, 2⟩, ⟨0, 0⟩⟩ =
      continuationReading ((.x, 0, true) :: (.y, 0, false) :: steps)
        ⟨⟨0, 0⟩, Affine.line ⟨0, 0⟩ (⟨1, 2⟩ - ⟨0, 0⟩) time, ⟨0, 0⟩⟩ +
      continuationReading ((.x, 0, true) :: (.y, 0, false) :: steps)
        ⟨Affine.line ⟨0, 0⟩ (⟨1, 2⟩ - ⟨0, 0⟩) time, ⟨1, 2⟩, ⟨0, 0⟩⟩ :=
  continuationReading_subdivide _ _ _ _ time lower upper

end TestPurelib.Geometry.SphereSectorEdgeSubdivision
