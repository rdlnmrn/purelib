module

import Purelib.Geometry.Triangles.InteriorPoint
import Purelib.Geometry.Rational.Box.Gaussian.Corners
import Purelib.Geometry.Triangles.Crossing.Chain
import Purelib.Geometry.Triangles.BoxRefinement.FlipBoundary
public import Purelib.Geometry.Triangles.BoxRefinement.InteriorDisjoint.Boundary
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring
import Purelib.Geometry.Triangles.SignedArea

/-! # Shared interior points at refinement corners -/

public section

namespace Purelib.Geometry.Triangles.BoxRefinement

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Plane.Point.Vector (displacement)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Geometry.Triangles
open Purelib.Geometry.Triangles.Crossing.Chain (point)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)

attribute [local instance high] Purelib.Algebra.Group.Negation.subNegZeroMonoid

/-- A ray inside a corner cone meets a bounded original segment strictly inside the triangle.

The ray follows the segment from the common corner to the supplied endpoint.
Its positive computed parameter is at most one, and the strict witness keeps
the original triangle vertices and the same point on that segment.
-/
theorem corner_ray_segment (base first last endpoint : Point Rational)
    (positive : 0 < positionDeterminant (displacement base first) (displacement base last))
    (gates : 0 < positionDeterminant (displacement base first) (displacement base endpoint) ∧
      0 < positionDeterminant (displacement base endpoint) (displacement base last)) :
    ∃ time : Rational, ∃ inside : InteriorPoint first last base,
      0 < time ∧ time ≤ 1 ∧
        inside.point = Affine.affineCombination (1 - time) base time endpoint := by
  let direction := displacement base endpoint
  let area := positionDeterminant (displacement base first) (displacement base last)
  let coordinates := LiesOnTriangle.cornerCoordinates
    (displacement base first) (displacement base last) direction area
  have nonnegative : 0 ≤ coordinates.x ∧ 0 ≤ coordinates.y :=
    LiesOnTriangle.cornerCoordinates_nonnegative _ _ direction area positive coordinates rfl
      ⟨gates.1.le, gates.2.le⟩
  let time := min 1 (LiesOnTriangle.rayBudget coordinates)
  have timePositive : 0 < time := Basic.lt_min (by decide)
    (LiesOnTriangle.rayBudget_positive coordinates nonnegative)
  let sample : Point Rational := ⟨base.x + time * direction.x, base.y + time * direction.y⟩
  let inside := InteriorPoint.ofCornerRay base first last direction area positive rfl
    coordinates rfl time timePositive (Basic.min_le_right _ _) gates sample rfl
  refine ⟨time, inside, timePositive, Basic.min_le_left _ _, ?_⟩
  calc
    inside.point = sample := InteriorPoint.ofCornerRay_point base first last direction area positive rfl
      coordinates rfl time timePositive (Basic.min_le_right _ _) gates sample rfl
    _ = Affine.affineCombination (1 - time) base time endpoint := by
      apply Point.ext <;> dsimp only [sample, direction, displacement, Affine.affineCombination] <;> ring1

/-- An upper diagonal face with its third vertex left of a proper box meets its left side strictly.

The selected point has positive barycentric coordinates in the actual
oriented diagonal triangle and a bounded parameter on the original box side.
No closed-box assumption is made on the third vertex.
-/
theorem upper_left_outside_ray (box : Box) (proper : box.Proper) (apex : Point Rational)
    (outside : apex.x < box.xLower)
    (positive : 0 < positionDeterminant
      (displacement (point (Corners.lowerLeft box)) (point (Corners.upperRight box)))
      (displacement (point (Corners.lowerLeft box)) apex)) :
    ∃ time : Rational, ∃ inside : InteriorPoint
      (point (Corners.upperRight box)) apex (point (Corners.lowerLeft box)),
      0 < time ∧ time ≤ 1 ∧ inside.point = Affine.affineCombination (1 - time)
        (point (Corners.lowerLeft box)) time (point (Corners.upperLeft box)) := by
  apply corner_ray_segment _ _ _ _ positive
  constructor
  · have area : positionDeterminant
        (displacement (point (Corners.lowerLeft box)) (point (Corners.upperRight box)))
        (displacement (point (Corners.lowerLeft box)) (point (Corners.upperLeft box))) =
        (box.xUpper - box.xLower) * (box.yUpper - box.yLower) := by
      dsimp only [positionDeterminant, displacement, point, Corners.lowerLeft,
        Corners.upperRight, Corners.upperLeft, Components.Basic.point]
      ring1
    rw [area]
    exact Arithmetic.mul_pos_direct (Arithmetic.sub_pos_direct proper.1) (Arithmetic.sub_pos_direct proper.2)
  · have area : positionDeterminant
        (displacement (point (Corners.lowerLeft box)) (point (Corners.upperLeft box)))
        (displacement (point (Corners.lowerLeft box)) apex) =
        (box.yUpper - box.yLower) * (box.xLower - apex.x) := by
      dsimp only [positionDeterminant, displacement, point, Corners.lowerLeft,
        Corners.upperLeft, Components.Basic.point]
      ring1
    rw [area]
    exact Arithmetic.mul_pos_direct (Arithmetic.sub_pos_direct proper.2) (Arithmetic.sub_pos_direct outside)

/-- An outside-left diagonal occurrence and a full left-side occurrence have the same index.

Both occurrences belong to the supplied refinement and retain their actual
cyclic vertices and nonzero areas. The constructed point is strict in the
diagonal face and lies on the original full left side, hence the refinement's
strict-interior uniqueness identifies their original indices.
-/
theorem Refinement.upper_left_outside_unique {original : CoordinateTriangle}
    {faces : List CoordinateTriangle} (work : Refinement original faces)
    (unique : work.StrictInteriorUnique) (box : Box) (proper : box.Proper)
    (diagonalIndex sideIndex : Fin faces.length) (apex other : Canonical)
    (diagonalCycle : CyclicFace (faces.get diagonalIndex)
      (Corners.lowerLeft box) (Corners.upperRight box) apex)
    (sideCycle : CyclicFace (faces.get sideIndex)
      (Corners.upperLeft box) (Corners.lowerLeft box) other)
    (outside : (point apex).x < box.xLower)
    (positive : 0 < positionDeterminant
      (displacement (point (Corners.lowerLeft box)) (point (Corners.upperRight box)))
      (displacement (point (Corners.lowerLeft box)) (point apex)))
    (diagonalNonzero : coordinateTriangleArea (faces.get diagonalIndex).first
      (faces.get diagonalIndex).second (faces.get diagonalIndex).third ≠ 0)
    (sideNonzero : coordinateTriangleArea (faces.get sideIndex).first
      (faces.get sideIndex).second (faces.get sideIndex).third ≠ 0) :
    sideIndex = diagonalIndex := by
  obtain ⟨time, inside, timePositive, timeUpper, reading⟩ :=
    upper_left_outside_ray box proper (point apex) outside positive
  obtain ⟨strict, strictReading⟩ := diagonalCycle.fromStrictInterior inside.rotate.rotate
  have member : LiesOnTriangle inside.point (point (Corners.upperLeft box))
      (point (Corners.lowerLeft box)) (point other) := by
    apply LiesOnTriangle.ofWeights _ _ _ _ time (1 - time) 0
      timePositive.le (Arithmetic.sub_nonneg_direct timeUpper) (by decide) (by ring1)
    rw [reading]
    apply Point.ext <;> dsimp only [Affine.affineCombinationThree, Affine.affineCombination] <;> ring1
  have closed := (sideCycle.cover inside.point).mpr member
  exact work.closed_strict_unique unique sideIndex diagonalIndex inside.point closed strict
    strictReading sideNonzero diagonalNonzero

/-- A positive diagonal occurrence cannot extend strictly left of a full left-side occurrence.

The two actual nonzero occurrences belong to the same strictly unique
refinement. Equality of their indices would put the upper-left box corner
among the diagonal triangle's vertices, contradicting properness or the
strictly outside apex.
-/
theorem Refinement.upper_left_outside_impossible {original : CoordinateTriangle}
    {faces : List CoordinateTriangle} (work : Refinement original faces)
    (unique : work.StrictInteriorUnique) (box : Box) (proper : box.Proper)
    (diagonalIndex sideIndex : Fin faces.length) (apex other : Canonical)
    (diagonalCycle : CyclicFace (faces.get diagonalIndex)
      (Corners.lowerLeft box) (Corners.upperRight box) apex)
    (sideCycle : CyclicFace (faces.get sideIndex)
      (Corners.upperLeft box) (Corners.lowerLeft box) other)
    (outside : (point apex).x < box.xLower)
    (positive : 0 < positionDeterminant
      (displacement (point (Corners.lowerLeft box)) (point (Corners.upperRight box)))
      (displacement (point (Corners.lowerLeft box)) (point apex)))
    (diagonalNonzero : coordinateTriangleArea (faces.get diagonalIndex).first
      (faces.get diagonalIndex).second (faces.get diagonalIndex).third ≠ 0)
    (sideNonzero : coordinateTriangleArea (faces.get sideIndex).first
      (faces.get sideIndex).second (faces.get sideIndex).third ≠ 0) : False := by
  have same := work.upper_left_outside_unique unique box proper diagonalIndex sideIndex apex other
    diagonalCycle sideCycle outside positive diagonalNonzero sideNonzero
  have vertex : VertexAt (faces.get sideIndex) (Corners.upperLeft box) :=
    sideCycle.vertex.mpr (.inl rfl)
  rw [same] at vertex
  rcases diagonalCycle.vertex.mp vertex with first | second | third
  · have equality := congrArg (fun value : Canonical => value.im) first
    change box.yLower = box.yUpper at equality
    exact proper.2.ne equality
  · have equality := congrArg (fun value : Canonical => value.re) second
    change box.xUpper = box.xLower at equality
    exact proper.1.ne equality.symm
  · have equality := congrArg (fun value : Canonical => value.re) third
    change apex.re = box.xLower at equality
    exact outside.ne equality

/-- A positive diagonal occurrence cannot extend above a full top-side occurrence.

The actual top-side occurrence and the diagonal occurrence belong to the same
strictly unique refinement and have nonzero areas. A computed strict point of
the diagonal face lies on the top side; occurrence uniqueness and the retained
cyclic vertices then contradict the strictly outside apex.
-/
theorem Refinement.upper_top_outside_impossible {original : CoordinateTriangle}
    {faces : List CoordinateTriangle} (work : Refinement original faces)
    (unique : work.StrictInteriorUnique) (box : Box) (proper : box.Proper)
    (diagonalIndex sideIndex : Fin faces.length) (apex other : Canonical)
    (diagonalCycle : CyclicFace (faces.get diagonalIndex)
      (Corners.lowerLeft box) (Corners.upperRight box) apex)
    (sideCycle : CyclicFace (faces.get sideIndex)
      (Corners.upperRight box) (Corners.upperLeft box) other)
    (outside : box.yUpper < (point apex).y)
    (positive : 0 < positionDeterminant
      (displacement (point (Corners.lowerLeft box)) (point (Corners.upperRight box)))
      (displacement (point (Corners.lowerLeft box)) (point apex)))
    (diagonalNonzero : coordinateTriangleArea (faces.get diagonalIndex).first
      (faces.get diagonalIndex).second (faces.get diagonalIndex).third ≠ 0)
    (sideNonzero : coordinateTriangleArea (faces.get sideIndex).first
      (faces.get sideIndex).second (faces.get sideIndex).third ≠ 0) : False := by
  have rotated : 0 < positionDeterminant
      (displacement (point (Corners.upperRight box)) (point apex))
      (displacement (point (Corners.upperRight box)) (point (Corners.lowerLeft box))) := by
    have same : positionDeterminant
        (displacement (point (Corners.upperRight box)) (point apex))
        (displacement (point (Corners.upperRight box)) (point (Corners.lowerLeft box))) =
        positionDeterminant
          (displacement (point (Corners.lowerLeft box)) (point (Corners.upperRight box)))
          (displacement (point (Corners.lowerLeft box)) (point apex)) := by
      dsimp only [positionDeterminant, displacement]
      ring1
    rw [same]
    exact positive
  have gates : 0 < positionDeterminant
      (displacement (point (Corners.upperRight box)) (point apex))
      (displacement (point (Corners.upperRight box)) (point (Corners.upperLeft box))) ∧
      0 < positionDeterminant
        (displacement (point (Corners.upperRight box)) (point (Corners.upperLeft box)))
        (displacement (point (Corners.upperRight box)) (point (Corners.lowerLeft box))) := by
    constructor
    · have area : positionDeterminant
          (displacement (point (Corners.upperRight box)) (point apex))
          (displacement (point (Corners.upperRight box)) (point (Corners.upperLeft box))) =
          (box.xUpper - box.xLower) * ((point apex).y - box.yUpper) := by
        dsimp only [positionDeterminant, displacement, point, Corners.upperRight,
          Corners.upperLeft, Components.Basic.point]
        ring1
      rw [area]
      exact Arithmetic.mul_pos_direct (Arithmetic.sub_pos_direct proper.1) (Arithmetic.sub_pos_direct outside)
    · have area : positionDeterminant
          (displacement (point (Corners.upperRight box)) (point (Corners.upperLeft box)))
          (displacement (point (Corners.upperRight box)) (point (Corners.lowerLeft box))) =
          (box.xUpper - box.xLower) * (box.yUpper - box.yLower) := by
        dsimp only [positionDeterminant, displacement, point, Corners.lowerLeft,
          Corners.upperRight, Corners.upperLeft, Components.Basic.point]
        ring1
      rw [area]
      exact Arithmetic.mul_pos_direct (Arithmetic.sub_pos_direct proper.1) (Arithmetic.sub_pos_direct proper.2)
  obtain ⟨time, inside, timePositive, timeUpper, reading⟩ := corner_ray_segment
    (point (Corners.upperRight box)) (point apex) (point (Corners.lowerLeft box))
    (point (Corners.upperLeft box)) rotated gates
  obtain ⟨strict, strictReading⟩ := diagonalCycle.fromStrictInterior inside.rotate
  have member : LiesOnTriangle inside.point (point (Corners.upperRight box))
      (point (Corners.upperLeft box)) (point other) := by
    apply LiesOnTriangle.ofWeights _ _ _ _ (1 - time) time 0
      (Arithmetic.sub_nonneg_direct timeUpper) timePositive.le (by decide) (by ring1)
    rw [reading]
    apply Point.ext <;> dsimp only [Affine.affineCombinationThree, Affine.affineCombination] <;> ring1
  have closed := (sideCycle.cover inside.point).mpr member
  have same := work.closed_strict_unique unique sideIndex diagonalIndex inside.point closed strict
    strictReading sideNonzero diagonalNonzero
  have vertex : VertexAt (faces.get sideIndex) (Corners.upperLeft box) :=
    sideCycle.vertex.mpr (.inr (.inl rfl))
  rw [same] at vertex
  rcases diagonalCycle.vertex.mp vertex with first | second | third
  · have equality := congrArg (fun value : Canonical => value.im) first
    change box.yLower = box.yUpper at equality
    exact proper.2.ne equality
  · have equality := congrArg (fun value : Canonical => value.re) second
    change box.xUpper = box.xLower at equality
    exact proper.1.ne equality.symm
  · have equality := congrArg (fun value : Canonical => value.im) third
    change apex.im = box.yUpper at equality
    exact outside.ne equality.symm

/-- A common strict corner direction gives actual shared interior points.

Both triangles have the same original corner and positive orientation. The
same direction lies strictly between each pair of original corner rays. The
construction uses the minimum of the two computed positive ray budgets, so
both witnesses retain exactly the same point and their own original vertices.
-/
theorem common_corner_ray (base first last otherFirst otherLast direction : Point Rational)
    (firstPositive : 0 < positionDeterminant (displacement base first) (displacement base last))
    (secondPositive : 0 < positionDeterminant (displacement base otherFirst) (displacement base otherLast))
    (firstGates : 0 < positionDeterminant (displacement base first) direction ∧
      0 < positionDeterminant direction (displacement base last))
    (secondGates : 0 < positionDeterminant (displacement base otherFirst) direction ∧
      0 < positionDeterminant direction (displacement base otherLast)) :
    ∃ firstPoint : InteriorPoint first last base,
      ∃ secondPoint : InteriorPoint otherFirst otherLast base, firstPoint.point = secondPoint.point := by
  let firstArea := positionDeterminant (displacement base first) (displacement base last)
  let secondArea := positionDeterminant (displacement base otherFirst) (displacement base otherLast)
  let firstCoordinates := LiesOnTriangle.cornerCoordinates
    (displacement base first) (displacement base last) direction firstArea
  let secondCoordinates := LiesOnTriangle.cornerCoordinates
    (displacement base otherFirst) (displacement base otherLast) direction secondArea
  have firstNonnegative : 0 ≤ firstCoordinates.x ∧ 0 ≤ firstCoordinates.y :=
    LiesOnTriangle.cornerCoordinates_nonnegative _ _ direction firstArea firstPositive firstCoordinates rfl
      ⟨firstGates.1.le, firstGates.2.le⟩
  have secondNonnegative : 0 ≤ secondCoordinates.x ∧ 0 ≤ secondCoordinates.y :=
    LiesOnTriangle.cornerCoordinates_nonnegative _ _ direction secondArea secondPositive secondCoordinates rfl
      ⟨secondGates.1.le, secondGates.2.le⟩
  let time := min (LiesOnTriangle.rayBudget firstCoordinates) (LiesOnTriangle.rayBudget secondCoordinates)
  have timePositive : 0 < time := Basic.lt_min
    (LiesOnTriangle.rayBudget_positive firstCoordinates firstNonnegative)
    (LiesOnTriangle.rayBudget_positive secondCoordinates secondNonnegative)
  let sample : Point Rational := ⟨base.x + time * direction.x, base.y + time * direction.y⟩
  let firstPoint := InteriorPoint.ofCornerRay base first last direction firstArea firstPositive rfl
    firstCoordinates rfl time timePositive (Basic.min_le_left _ _) firstGates sample rfl
  let secondPoint := InteriorPoint.ofCornerRay base otherFirst otherLast direction secondArea secondPositive rfl
    secondCoordinates rfl time timePositive (Basic.min_le_right _ _) secondGates sample rfl
  refine ⟨firstPoint, secondPoint, ?_⟩
  exact (InteriorPoint.ofCornerRay_point base first last direction firstArea firstPositive rfl
    firstCoordinates rfl time timePositive (Basic.min_le_left _ _) firstGates sample rfl).trans
      (InteriorPoint.ofCornerRay_point base otherFirst otherLast direction secondArea secondPositive rfl
        secondCoordinates rfl time timePositive (Basic.min_le_right _ _) secondGates sample rfl).symm

/-- Choose a positive finite step that preserves a strict scalar inequality. -/
private theorem positive_scaled_add (value slope : Rational) (positive : 0 < value) :
    ∃ time : Rational, 0 < time ∧ 0 < value + time * slope := by
  let cost := Fraction.abs slope
  let time := min 1 (value / (cost + 1))
  have costNonnegative : 0 ≤ cost := Arithmetic.abs_nonneg_direct slope
  have denominatorPositive : 0 < cost + 1 :=
    Arithmetic.add_pos_of_nonneg_of_pos_direct costNonnegative (by decide)
  have timePositive : 0 < time := Basic.lt_min (by decide) (Field.div_pos_direct positive denominatorPositive)
  have bound : cost * time < value := Field.mul_min_one_div_lt costNonnegative positive
  have negSlope : -cost ≤ slope := by
    have bound : -slope ≤ Fraction.abs slope := Basic.le_max_right _ _
    have reversed := Arithmetic.neg_le_neg_direct bound
    exact reversed.trans_eq (by ring1)
  have scaled := Arithmetic.mul_le_mul_of_nonneg_left_direct negSlope timePositive.le
  refine ⟨time, timePositive, ?_⟩
  have lower : value - cost * time ≤ value + time * slope := by
    calc
      _ = time * (-cost) + value := by ring1
      _ ≤ time * slope + value := Arithmetic.add_le_add_right_direct scaled value
      _ = _ := by ring1
  exact (Arithmetic.sub_pos_direct bound).trans_le lower

/-- Two positive corner cones sharing a final ray have a common strict point.

The final ray of the first triangle is collinear with the second triangle's
final ray. The first triangle's initial ray is strictly on the positive side
of that common ray. A computed positive perturbation of the common ray lies
strictly inside both cones, and the two resulting witnesses retain their own
original vertices and exactly the same point.
-/
theorem common_last_corner_ray (base first last otherFirst otherLast : Point Rational)
    (firstPositive : 0 < positionDeterminant (displacement base first) (displacement base last))
    (secondPositive : 0 < positionDeterminant (displacement base otherFirst) (displacement base otherLast))
    (common : positionDeterminant (displacement base otherLast) (displacement base last) = 0)
    (toward : 0 < positionDeterminant (displacement base first) (displacement base otherLast)) :
    ∃ firstPoint : InteriorPoint first last base,
      ∃ secondPoint : InteriorPoint otherFirst otherLast base, firstPoint.point = secondPoint.point := by
  let u := displacement base otherLast
  let v := displacement base first
  let w := displacement base otherFirst
  obtain ⟨time, timePositive, shiftedPositive⟩ := positive_scaled_add
    (positionDeterminant w u) (positionDeterminant w v) secondPositive
  let direction : Point Rational := ⟨u.x + time * v.x, u.y + time * v.y⟩
  apply common_corner_ray base first last otherFirst otherLast direction firstPositive secondPositive
  constructor
  · have identity : positionDeterminant v direction = positionDeterminant v u := by
      dsimp only [direction, positionDeterminant]
      ring1
    rw [identity]
    exact toward
  · have identity : positionDeterminant direction (displacement base last) =
        positionDeterminant u (displacement base last) + time *
          positionDeterminant v (displacement base last) := by
      dsimp only [direction, positionDeterminant]
      ring1
    rw [identity, common]
    have result := Arithmetic.mul_pos_direct timePositive firstPositive
    have zero : (0 : Rational) + time * positionDeterminant v (displacement base last) =
        time * positionDeterminant v (displacement base last) := by ring1
    exact result.trans_eq zero.symm
  constructor
  · have identity : positionDeterminant w direction =
        positionDeterminant w u + time * positionDeterminant w v := by
      dsimp only [direction, positionDeterminant]
      ring1
    rw [identity]
    exact shiftedPositive
  · have identity : positionDeterminant direction u = time * positionDeterminant v u := by
      dsimp only [direction, positionDeterminant]
      ring1
    rw [identity]
    exact Arithmetic.mul_pos_direct timePositive toward

/-- Two positive corner cones sharing an initial ray have a common strict point.

The initial ray of the first triangle is collinear with the second triangle's
initial ray. The first triangle's final ray lies strictly on the positive side
of that common ray. The computed common direction retains both original
triangles and gives strict witnesses at the same point.
-/
theorem common_first_corner_ray (base first last otherFirst otherLast : Point Rational)
    (firstPositive : 0 < positionDeterminant (displacement base first) (displacement base last))
    (secondPositive : 0 < positionDeterminant (displacement base otherFirst) (displacement base otherLast))
    (common : positionDeterminant (displacement base first) (displacement base otherFirst) = 0)
    (toward : 0 < positionDeterminant (displacement base otherFirst) (displacement base last)) :
    ∃ firstPoint : InteriorPoint first last base,
      ∃ secondPoint : InteriorPoint otherFirst otherLast base, firstPoint.point = secondPoint.point := by
  let u := displacement base otherFirst
  let v := displacement base last
  let w := displacement base otherLast
  obtain ⟨time, timePositive, shiftedPositive⟩ := positive_scaled_add
    (positionDeterminant u w) (positionDeterminant v w) secondPositive
  let direction : Point Rational := ⟨u.x + time * v.x, u.y + time * v.y⟩
  apply common_corner_ray base first last otherFirst otherLast direction firstPositive secondPositive
  constructor
  · have identity : positionDeterminant (displacement base first) direction =
        positionDeterminant (displacement base first) u + time *
          positionDeterminant (displacement base first) v := by
      dsimp only [direction, positionDeterminant]
      ring1
    rw [identity, common]
    have result := Arithmetic.mul_pos_direct timePositive firstPositive
    have zero : (0 : Rational) + time * positionDeterminant (displacement base first) v =
        time * positionDeterminant (displacement base first) v := by ring1
    exact result.trans_eq zero.symm
  · have identity : positionDeterminant direction v = positionDeterminant u v := by
      dsimp only [direction, positionDeterminant]
      ring1
    rw [identity]
    exact toward
  constructor
  · have identity : positionDeterminant u direction = time * positionDeterminant u v := by
      dsimp only [direction, positionDeterminant]
      ring1
    rw [identity]
    exact Arithmetic.mul_pos_direct timePositive toward
  · have identity : positionDeterminant direction w =
        positionDeterminant u w + time * positionDeterminant v w := by
      dsimp only [direction, positionDeterminant]
      ring1
    rw [identity]
    exact shiftedPositive

/-- Shared strict points of cyclic face presentations identify their actual indices. -/
theorem Refinement.cyclic_strict_unique {original : CoordinateTriangle} {faces : List CoordinateTriangle}
    (work : Refinement original faces) (unique : work.StrictInteriorUnique)
    (firstIndex secondIndex : Fin faces.length) {a b c d e f : Canonical}
    (firstCycle : CyclicFace (faces.get firstIndex) a b c)
    (secondCycle : CyclicFace (faces.get secondIndex) d e f)
    (first : InteriorPoint (point a) (point b) (point c))
    (second : InteriorPoint (point d) (point e) (point f)) (same : first.point = second.point)
    (firstNonzero : coordinateTriangleArea (faces.get firstIndex).first
      (faces.get firstIndex).second (faces.get firstIndex).third ≠ 0)
    (secondNonzero : coordinateTriangleArea (faces.get secondIndex).first
      (faces.get secondIndex).second (faces.get secondIndex).third ≠ 0) :
    firstIndex = secondIndex := by
  obtain ⟨firstInside, firstReading⟩ := firstCycle.fromStrictInterior first
  obtain ⟨secondInside, secondReading⟩ := secondCycle.fromStrictInterior second
  exact unique firstIndex secondIndex firstInside secondInside firstNonzero secondNonzero
    (firstReading.trans (same.trans secondReading.symm))

/-- Shared strict points identify actual occurrences with reversed cyclic presentations.

The input points use the geometric vertex order while each actual face has
the opposite cyclic order. Swapping the final barycentric weights retains the
same points and applies the original refinement's occurrence uniqueness.
-/
private theorem Refinement.reversed_cyclic_strict_unique {original : CoordinateTriangle}
    {faces : List CoordinateTriangle} (work : Refinement original faces)
    (unique : work.StrictInteriorUnique) (firstIndex secondIndex : Fin faces.length)
    {a b c d e f : Canonical}
    (firstCycle : CyclicFace (faces.get firstIndex) a c b)
    (secondCycle : CyclicFace (faces.get secondIndex) d f e)
    (first : InteriorPoint (point a) (point b) (point c))
    (second : InteriorPoint (point d) (point e) (point f)) (same : first.point = second.point)
    (firstNonzero : coordinateTriangleArea (faces.get firstIndex).first
      (faces.get firstIndex).second (faces.get firstIndex).third ≠ 0)
    (secondNonzero : coordinateTriangleArea (faces.get secondIndex).first
      (faces.get secondIndex).second (faces.get secondIndex).third ≠ 0) :
    firstIndex = secondIndex := by
  apply work.cyclic_strict_unique unique firstIndex secondIndex firstCycle secondCycle
    (swapLast first) (swapLast second) _ firstNonzero secondNonzero
  exact (swapLast_point first).trans (same.trans (swapLast_point second).symm)

/-- A positive diagonal apex on the left-side line is the upper-left corner.

Both nonzero face occurrences belong to the same strictly unique refinement.
The full left-side face has positive inward orientation. Their actual shared
corner rays construct a common strict point, so the two indices agree; the
retained cyclic vertices then identify the diagonal apex with the box corner.
-/
theorem Refinement.upper_left_boundary_apex {original : CoordinateTriangle}
    {faces : List CoordinateTriangle} (work : Refinement original faces)
    (unique : work.StrictInteriorUnique) (box : Box) (proper : box.Proper)
    (diagonalIndex sideIndex : Fin faces.length) (apex other : Canonical)
    (diagonalCycle : CyclicFace (faces.get diagonalIndex)
      (Corners.lowerLeft box) (Corners.upperRight box) apex)
    (sideCycle : CyclicFace (faces.get sideIndex)
      (Corners.upperLeft box) (Corners.lowerLeft box) other)
    (boundary : (point apex).x = box.xLower)
    (positive : 0 < positionDeterminant
      (displacement (point (Corners.lowerLeft box)) (point (Corners.upperRight box)))
      (displacement (point (Corners.lowerLeft box)) (point apex)))
    (sidePositive : 0 < positionDeterminant
      (displacement (point (Corners.lowerLeft box)) (point other))
      (displacement (point (Corners.lowerLeft box)) (point (Corners.upperLeft box))))
    (diagonalNonzero : coordinateTriangleArea (faces.get diagonalIndex).first
      (faces.get diagonalIndex).second (faces.get diagonalIndex).third ≠ 0)
    (sideNonzero : coordinateTriangleArea (faces.get sideIndex).first
      (faces.get sideIndex).second (faces.get sideIndex).third ≠ 0) :
    apex = Corners.upperLeft box := by
  have common : positionDeterminant
      (displacement (point (Corners.lowerLeft box)) (point (Corners.upperLeft box)))
      (displacement (point (Corners.lowerLeft box)) (point apex)) = 0 := by
    dsimp only [positionDeterminant, displacement, point, Corners.lowerLeft,
      Corners.upperLeft, Components.Basic.point] at boundary ⊢
    rw [boundary]
    ring1
  have toward : 0 < positionDeterminant
      (displacement (point (Corners.lowerLeft box)) (point (Corners.upperRight box)))
      (displacement (point (Corners.lowerLeft box)) (point (Corners.upperLeft box))) := by
    have area : positionDeterminant
        (displacement (point (Corners.lowerLeft box)) (point (Corners.upperRight box)))
        (displacement (point (Corners.lowerLeft box)) (point (Corners.upperLeft box))) =
        (box.xUpper - box.xLower) * (box.yUpper - box.yLower) := by
      dsimp only [positionDeterminant, displacement, point, Corners.lowerLeft,
        Corners.upperRight, Corners.upperLeft, Components.Basic.point]
      ring1
    rw [area]
    exact Arithmetic.mul_pos_direct (Arithmetic.sub_pos_direct proper.1) (Arithmetic.sub_pos_direct proper.2)
  obtain ⟨first, second, same⟩ := common_last_corner_ray
    (point (Corners.lowerLeft box)) (point (Corners.upperRight box)) (point apex)
    (point other) (point (Corners.upperLeft box)) positive sidePositive common toward
  have sameIndex := work.cyclic_strict_unique unique diagonalIndex sideIndex
    diagonalCycle sideCycle first.rotate.rotate second.rotate same diagonalNonzero sideNonzero
  have vertex : VertexAt (faces.get sideIndex) (Corners.upperLeft box) :=
    sideCycle.vertex.mpr (.inl rfl)
  rw [← sameIndex] at vertex
  rcases diagonalCycle.vertex.mp vertex with firstCorner | secondCorner | apexCorner
  · have equality := congrArg (fun value : Canonical => value.im) firstCorner
    change box.yLower = box.yUpper at equality
    exact (proper.2.ne equality).elim
  · have equality := congrArg (fun value : Canonical => value.re) secondCorner
    change box.xUpper = box.xLower at equality
    exact (proper.1.ne equality.symm).elim
  · exact apexCorner

/-- A positive diagonal apex on the top-side line is the upper-left corner.

The actual nonzero diagonal and full top-side occurrences belong to the same
strictly unique refinement. Positive inward orientation and their common
corner rays provide a shared strict point; their cyclic vertices then identify
the diagonal apex with the original upper-left corner.
-/
theorem Refinement.upper_top_boundary_apex {original : CoordinateTriangle}
    {faces : List CoordinateTriangle} (work : Refinement original faces)
    (unique : work.StrictInteriorUnique) (box : Box) (proper : box.Proper)
    (diagonalIndex sideIndex : Fin faces.length) (apex other : Canonical)
    (diagonalCycle : CyclicFace (faces.get diagonalIndex)
      (Corners.lowerLeft box) (Corners.upperRight box) apex)
    (sideCycle : CyclicFace (faces.get sideIndex)
      (Corners.upperRight box) (Corners.upperLeft box) other)
    (boundary : (point apex).y = box.yUpper)
    (positive : 0 < positionDeterminant
      (displacement (point (Corners.lowerLeft box)) (point (Corners.upperRight box)))
      (displacement (point (Corners.lowerLeft box)) (point apex)))
    (sidePositive : 0 < positionDeterminant
      (displacement (point (Corners.upperRight box)) (point (Corners.upperLeft box)))
      (displacement (point (Corners.upperRight box)) (point other)))
    (diagonalNonzero : coordinateTriangleArea (faces.get diagonalIndex).first
      (faces.get diagonalIndex).second (faces.get diagonalIndex).third ≠ 0)
    (sideNonzero : coordinateTriangleArea (faces.get sideIndex).first
      (faces.get sideIndex).second (faces.get sideIndex).third ≠ 0) :
    apex = Corners.upperLeft box := by
  have rotated : 0 < positionDeterminant
      (displacement (point (Corners.upperRight box)) (point apex))
      (displacement (point (Corners.upperRight box)) (point (Corners.lowerLeft box))) := by
    have same : positionDeterminant
        (displacement (point (Corners.upperRight box)) (point apex))
        (displacement (point (Corners.upperRight box)) (point (Corners.lowerLeft box))) =
        positionDeterminant
          (displacement (point (Corners.lowerLeft box)) (point (Corners.upperRight box)))
          (displacement (point (Corners.lowerLeft box)) (point apex)) := by
      dsimp only [positionDeterminant, displacement]
      ring1
    rw [same]
    exact positive
  have common : positionDeterminant
      (displacement (point (Corners.upperRight box)) (point apex))
      (displacement (point (Corners.upperRight box)) (point (Corners.upperLeft box))) = 0 := by
    dsimp only [positionDeterminant, displacement, point, Corners.upperRight,
      Corners.upperLeft, Components.Basic.point] at boundary ⊢
    rw [boundary]
    ring1
  have toward : 0 < positionDeterminant
      (displacement (point (Corners.upperRight box)) (point (Corners.upperLeft box)))
      (displacement (point (Corners.upperRight box)) (point (Corners.lowerLeft box))) := by
    have area : positionDeterminant
        (displacement (point (Corners.upperRight box)) (point (Corners.upperLeft box)))
        (displacement (point (Corners.upperRight box)) (point (Corners.lowerLeft box))) =
        (box.xUpper - box.xLower) * (box.yUpper - box.yLower) := by
      dsimp only [positionDeterminant, displacement, point, Corners.lowerLeft,
        Corners.upperRight, Corners.upperLeft, Components.Basic.point]
      ring1
    rw [area]
    exact Arithmetic.mul_pos_direct (Arithmetic.sub_pos_direct proper.1) (Arithmetic.sub_pos_direct proper.2)
  obtain ⟨first, second, same⟩ := common_first_corner_ray
    (point (Corners.upperRight box)) (point apex) (point (Corners.lowerLeft box))
    (point (Corners.upperLeft box)) (point other) rotated sidePositive common toward
  have sameIndex := work.cyclic_strict_unique unique diagonalIndex sideIndex
    diagonalCycle sideCycle first.rotate second.rotate.rotate same diagonalNonzero sideNonzero
  have vertex : VertexAt (faces.get sideIndex) (Corners.upperLeft box) :=
    sideCycle.vertex.mpr (.inr (.inl rfl))
  rw [← sameIndex] at vertex
  rcases diagonalCycle.vertex.mp vertex with firstCorner | secondCorner | apexCorner
  · have equality := congrArg (fun value : Canonical => value.im) firstCorner
    change box.yLower = box.yUpper at equality
    exact (proper.2.ne equality).elim
  · have equality := congrArg (fun value : Canonical => value.re) secondCorner
    change box.xUpper = box.xLower at equality
    exact (proper.1.ne equality.symm).elim
  · exact apexCorner

/-- A positively oriented upper-diagonal point has the remaining two strict box bounds.

The left and top bounds may be equalities. Positive width and height and the
actual diagonal determinant force the point strictly left of the right side
and strictly above the bottom side.
-/
theorem upper_diagonal_remaining_bounds (box : Box) (proper : box.Proper) (apex : Point Rational)
    (left : box.xLower ≤ apex.x) (top : apex.y ≤ box.yUpper)
    (positive : 0 < positionDeterminant
      (displacement (point (Corners.lowerLeft box)) (point (Corners.upperRight box)))
      (displacement (point (Corners.lowerLeft box)) apex)) :
    apex.x < box.xUpper ∧ box.yLower < apex.y := by
  let width := box.xUpper - box.xLower
  let height := box.yUpper - box.yLower
  have wp : 0 < width := Arithmetic.sub_pos_direct proper.1
  have hp : 0 < height := Arithmetic.sub_pos_direct proper.2
  have area : positionDeterminant
      (displacement (point (Corners.lowerLeft box)) (point (Corners.upperRight box)))
      (displacement (point (Corners.lowerLeft box)) apex) =
      width * (apex.y - box.yLower) - height * (apex.x - box.xLower) := by
    dsimp only [width, height, positionDeterminant, displacement, point, Corners.lowerLeft,
      Corners.upperRight, Components.Basic.point]
    ring1
  have strict : height * (apex.x - box.xLower) < width * (apex.y - box.yLower) :=
    Arithmetic.lt_of_sub_pos_direct (positive.trans_eq area)
  constructor
  · apply Arithmetic.lt_of_not_ge_direct
    intro right
    have ybound := Arithmetic.sub_le_sub_right_direct top box.yLower
    have xbound := Arithmetic.sub_le_sub_right_direct right box.xLower
    have ymul := Arithmetic.mul_le_mul_of_nonneg_left_direct ybound wp.le
    have xmul := Arithmetic.mul_le_mul_of_nonneg_left_direct xbound hp.le
    have upper : width * (apex.y - box.yLower) ≤ height * (apex.x - box.xLower) := by
      calc
        _ ≤ width * height := ymul
        _ = height * width := by ring1
        _ ≤ _ := xmul
    exact (not_lt_of_ge upper) strict
  · apply Arithmetic.lt_of_not_ge_direct
    intro bottom
    have ybound := Arithmetic.sub_le_sub_right_direct bottom box.yLower
    have ymul := Arithmetic.mul_le_mul_of_nonneg_left_direct ybound wp.le
    have xnonnegative : 0 ≤ apex.x - box.xLower := Arithmetic.sub_nonneg_direct left
    have xmul : 0 ≤ height * (apex.x - box.xLower) := Arithmetic.mul_nonneg_direct hp.le xnonnegative
    have upper : width * (apex.y - box.yLower) ≤ height * (apex.x - box.xLower) := by
      calc
        _ ≤ width * (box.yLower - box.yLower) := ymul
        _ = 0 := by ring1
        _ ≤ _ := xmul
    exact (not_lt_of_ge upper) strict

/-- A non-interior positive diagonal apex is the upper-left box corner.

The two full top and left box-side occurrences are actual nonzero positively
oriented faces of the same strictly unique refinement. The diagonal apex is
an actual vertex of the selected occurrence, and no actual refinement vertex
lies strictly inside the box. Outside-coordinate exclusions and constructive
shared-ray intersections force the apex to the original upper-left corner.
-/
theorem Refinement.upper_diagonal_apex {original : CoordinateTriangle}
    {faces : List CoordinateTriangle} (work : Refinement original faces)
    (unique : work.StrictInteriorUnique) (box : Box) (proper : box.Proper)
    (noInterior : ∀ (index : Fin faces.length) (vertex : Canonical),
      VertexAt (faces.get index) vertex → ¬ box.StrictContains vertex)
    (diagonalIndex leftIndex topIndex : Fin faces.length) (apex leftOther topOther : Canonical)
    (diagonalCycle : CyclicFace (faces.get diagonalIndex)
      (Corners.lowerLeft box) (Corners.upperRight box) apex)
    (leftCycle : CyclicFace (faces.get leftIndex)
      (Corners.upperLeft box) (Corners.lowerLeft box) leftOther)
    (topCycle : CyclicFace (faces.get topIndex)
      (Corners.upperRight box) (Corners.upperLeft box) topOther)
    (positive : 0 < positionDeterminant
      (displacement (point (Corners.lowerLeft box)) (point (Corners.upperRight box)))
      (displacement (point (Corners.lowerLeft box)) (point apex)))
    (leftPositive : 0 < positionDeterminant
      (displacement (point (Corners.lowerLeft box)) (point leftOther))
      (displacement (point (Corners.lowerLeft box)) (point (Corners.upperLeft box))))
    (topPositive : 0 < positionDeterminant
      (displacement (point (Corners.upperRight box)) (point (Corners.upperLeft box)))
      (displacement (point (Corners.upperRight box)) (point topOther)))
    (diagonalNonzero : coordinateTriangleArea (faces.get diagonalIndex).first
      (faces.get diagonalIndex).second (faces.get diagonalIndex).third ≠ 0)
    (leftNonzero : coordinateTriangleArea (faces.get leftIndex).first
      (faces.get leftIndex).second (faces.get leftIndex).third ≠ 0)
    (topNonzero : coordinateTriangleArea (faces.get topIndex).first
      (faces.get topIndex).second (faces.get topIndex).third ≠ 0) :
    apex = Corners.upperLeft box := by
  have left : box.xLower ≤ (point apex).x := Arithmetic.le_of_not_gt_direct (fun outside =>
    work.upper_left_outside_impossible unique box proper diagonalIndex leftIndex apex leftOther
      diagonalCycle leftCycle outside positive diagonalNonzero leftNonzero)
  have top : (point apex).y ≤ box.yUpper := Arithmetic.le_of_not_gt_direct (fun outside =>
    work.upper_top_outside_impossible unique box proper diagonalIndex topIndex apex topOther
      diagonalCycle topCycle outside positive diagonalNonzero topNonzero)
  have bounds := upper_diagonal_remaining_bounds box proper (point apex) left top positive
  have noInside := noInterior diagonalIndex apex (diagonalCycle.vertex.mpr (.inr (.inr rfl)))
  by_cases leftBoundary : (point apex).x = box.xLower
  · exact work.upper_left_boundary_apex unique box proper diagonalIndex leftIndex apex leftOther
      diagonalCycle leftCycle leftBoundary positive leftPositive diagonalNonzero leftNonzero
  · by_cases topBoundary : (point apex).y = box.yUpper
    · exact work.upper_top_boundary_apex unique box proper diagonalIndex topIndex apex topOther
        diagonalCycle topCycle topBoundary positive topPositive diagonalNonzero topNonzero
    · have leftStrict : box.xLower < (point apex).x := lt_of_le_of_ne left (Ne.symm leftBoundary)
      have topStrict : (point apex).y < box.yUpper := lt_of_le_of_ne top topBoundary
      apply (noInside ?_).elim
      exact ⟨leftStrict, bounds.1, bounds.2, topStrict⟩

/-- A positive nonzero refinement occurrence orients every other nonzero occurrence positively.

Both indices select actual occurrences of the same original refinement. Its
nonnegative retained orientation factors first transfer the source sign to
the original face, then the target's nonzero area makes its factor strictly
positive. Cyclic presentations retain the original target determinant.
-/
theorem Refinement.cyclic_positive_of_positive {original : CoordinateTriangle}
    {faces : List CoordinateTriangle} (work : Refinement original faces)
    (sourceIndex targetIndex : Fin faces.length) {a b c d e f : Canonical}
    (sourceCycle : CyclicFace (faces.get sourceIndex) a b c)
    (targetCycle : CyclicFace (faces.get targetIndex) d e f)
    (sourcePositive : 0 < positionDeterminant (displacement (point a) (point b))
      (displacement (point a) (point c)))
    (targetNonzero : coordinateTriangleArea (faces.get targetIndex).first
      (faces.get targetIndex).second (faces.get targetIndex).third ≠ 0) :
    0 < positionDeterminant (displacement (point d) (point e)) (displacement (point d) (point f)) := by
  have sourceArea : 0 < coordinateTriangleArea (faces.get sourceIndex).first
      (faces.get sourceIndex).second (faces.get sourceIndex).third := by
    rw [sourceCycle.area, signed_determinant]
    exact Field.div_pos_direct sourcePositive (by decide)
  obtain ⟨sourceFactor, sourceNonnegative, sourceReading⟩ :=
    work.factor (faces.get sourceIndex) (List.getElem_mem sourceIndex.isLt)
  have originalPositive : 0 < coordinateTriangleArea original.first original.second original.third :=
    Arithmetic.pos_of_mul_pos_right_direct (sourceArea.trans_eq sourceReading) sourceNonnegative
  obtain ⟨targetFactor, targetNonnegative, targetReading⟩ :=
    work.factor (faces.get targetIndex) (List.getElem_mem targetIndex.isLt)
  have targetFactorNonzero : targetFactor ≠ 0 := by
    intro zero
    apply targetNonzero
    calc
      _ = targetFactor * coordinateTriangleArea original.first original.second original.third := targetReading
      _ = 0 := by rw [zero]; ring1
  have targetFactorPositive : 0 < targetFactor :=
    lt_of_le_of_ne targetNonnegative (Ne.symm targetFactorNonzero)
  have targetArea : 0 < coordinateTriangleArea (faces.get targetIndex).first
      (faces.get targetIndex).second (faces.get targetIndex).third :=
    (Arithmetic.mul_pos_direct targetFactorPositive originalPositive).trans_eq targetReading.symm
  rw [targetCycle.area, signed_determinant] at targetArea
  have multiplied := (Field.lt_div_iff_pos (by decide : (0 : Rational) < 2)).mp targetArea
  exact (show (0 : Rational) = 0 * 2 by ring1).trans_lt multiplied

/-- Actual upper-diagonal and full-side incidences identify the original upper half.

The original refinement retains the three selected nonzero occurrences,
strict-interior uniqueness, and no strictly interior vertex. The two full
box-side occurrences have positive inward orientations. Their orientation
and the original refinement's nonnegative factors determine the diagonal
orientation, then constructive overlap identifies its actual apex and cyclic
half-face presentation.
-/
theorem Refinement.upper_half_of_incidences {original : CoordinateTriangle}
    {faces : List CoordinateTriangle} (work : Refinement original faces)
    (unique : work.StrictInteriorUnique) (box : Box) (proper : box.Proper)
    (noInterior : ∀ (index : Fin faces.length) (vertex : Canonical),
      VertexAt (faces.get index) vertex → ¬ box.StrictContains vertex)
    (diagonalIndex leftIndex topIndex : Fin faces.length) (apex leftOther topOther : Canonical)
    (diagonalCycle : CyclicFace (faces.get diagonalIndex)
      (Corners.lowerLeft box) (Corners.upperRight box) apex)
    (leftCycle : CyclicFace (faces.get leftIndex)
      (Corners.upperLeft box) (Corners.lowerLeft box) leftOther)
    (topCycle : CyclicFace (faces.get topIndex)
      (Corners.upperRight box) (Corners.upperLeft box) topOther)
    (leftPositive : 0 < positionDeterminant
      (displacement (point (Corners.lowerLeft box)) (point leftOther))
      (displacement (point (Corners.lowerLeft box)) (point (Corners.upperLeft box))))
    (topPositive : 0 < positionDeterminant
      (displacement (point (Corners.upperRight box)) (point (Corners.upperLeft box)))
      (displacement (point (Corners.upperRight box)) (point topOther)))
    (diagonalNonzero : coordinateTriangleArea (faces.get diagonalIndex).first
      (faces.get diagonalIndex).second (faces.get diagonalIndex).third ≠ 0)
    (leftNonzero : coordinateTriangleArea (faces.get leftIndex).first
      (faces.get leftIndex).second (faces.get leftIndex).third ≠ 0)
    (topNonzero : coordinateTriangleArea (faces.get topIndex).first
      (faces.get topIndex).second (faces.get topIndex).third ≠ 0) :
    apex = Corners.upperLeft box ∧ CyclicFace (faces.get diagonalIndex)
      (Corners.lowerLeft box) (Corners.upperRight box) (Corners.upperLeft box) := by
  have positive := work.cyclic_positive_of_positive topIndex diagonalIndex topCycle diagonalCycle
    topPositive diagonalNonzero
  have apexCorner := work.upper_diagonal_apex unique box proper noInterior
    diagonalIndex leftIndex topIndex apex leftOther topOther diagonalCycle leftCycle topCycle
    positive leftPositive topPositive diagonalNonzero leftNonzero topNonzero
  exact ⟨apexCorner, apexCorner ▸ diagonalCycle⟩

/-- A strict corner ray crossing another occurrence's full edge identifies their indices.

The first occurrence is presented cyclically at the actual ray corner. The
second occurrence retains the full edge in either direction. The computed
strict point stays on that edge, so the refinement's closed/strict uniqueness
identifies the two original nonzero occurrence indices.
-/
theorem Refinement.corner_ray_edge_unique {original : CoordinateTriangle}
    {faces : List CoordinateTriangle} (work : Refinement original faces)
    (unique : work.StrictInteriorUnique) (strictIndex edgeIndex : Fin faces.length)
    (base first last endpoint other : Canonical)
    (strictCycle : CyclicFace (faces.get strictIndex) first last base)
    (edgeCycle : CyclicFace (faces.get edgeIndex) base endpoint other ∨
      CyclicFace (faces.get edgeIndex) endpoint base other)
    (positive : 0 < positionDeterminant (displacement (point base) (point first))
      (displacement (point base) (point last)))
    (gates : 0 < positionDeterminant (displacement (point base) (point first))
        (displacement (point base) (point endpoint)) ∧
      0 < positionDeterminant (displacement (point base) (point endpoint))
        (displacement (point base) (point last)))
    (strictNonzero : coordinateTriangleArea (faces.get strictIndex).first
      (faces.get strictIndex).second (faces.get strictIndex).third ≠ 0)
    (edgeNonzero : coordinateTriangleArea (faces.get edgeIndex).first
      (faces.get edgeIndex).second (faces.get edgeIndex).third ≠ 0) : edgeIndex = strictIndex := by
  obtain ⟨time, inside, timePositive, timeUpper, reading⟩ :=
    corner_ray_segment (point base) (point first) (point last) (point endpoint) positive gates
  obtain ⟨strict, strictReading⟩ := strictCycle.fromStrictInterior inside
  have forward : LiesOnTriangle inside.point (point base) (point endpoint) (point other) := by
    apply LiesOnTriangle.ofWeights _ _ _ _ (1 - time) time 0
      (Arithmetic.sub_nonneg_direct timeUpper) timePositive.le (by decide) (by ring1)
    rw [reading]
    apply Point.ext <;> dsimp only [Affine.affineCombinationThree, Affine.affineCombination] <;> ring1
  have closed : FaceContains (faces.get edgeIndex) inside.point := by
    rcases edgeCycle with cycle | cycle
    · exact (cycle.cover inside.point).mpr forward
    · have reverse : LiesOnTriangle inside.point (point endpoint) (point base) (point other) := by
        apply LiesOnTriangle.ofWeights _ _ _ _ time (1 - time) 0
          timePositive.le (Arithmetic.sub_nonneg_direct timeUpper) (by decide) (by ring1)
        rw [reading]
        apply Point.ext <;> dsimp only [Affine.affineCombinationThree, Affine.affineCombination] <;> ring1
      exact (cycle.cover inside.point).mpr reverse
  exact work.closed_strict_unique unique edgeIndex strictIndex inside.point closed strict
    strictReading edgeNonzero strictNonzero

/-- A strict ray and a full edge identify reversed occurrences of the same refinement.

The ray uses positive geometric order, while the actual face presentations
use the opposite order. The original strict point and both occurrence indices
are retained through the point-preserving vertex swap.
-/
private theorem Refinement.reversed_corner_ray_edge_unique {original : CoordinateTriangle}
    {faces : List CoordinateTriangle} (work : Refinement original faces)
    (unique : work.StrictInteriorUnique) (strictIndex edgeIndex : Fin faces.length)
    (base first last endpoint other : Canonical)
    (strictCycle : CyclicFace (faces.get strictIndex) first base last)
    (edgeCycle : CyclicFace (faces.get edgeIndex) base other endpoint ∨
      CyclicFace (faces.get edgeIndex) endpoint other base)
    (positive : 0 < positionDeterminant (displacement (point base) (point first))
      (displacement (point base) (point last)))
    (gates : 0 < positionDeterminant (displacement (point base) (point first))
        (displacement (point base) (point endpoint)) ∧
      0 < positionDeterminant (displacement (point base) (point endpoint))
        (displacement (point base) (point last)))
    (strictNonzero : coordinateTriangleArea (faces.get strictIndex).first
      (faces.get strictIndex).second (faces.get strictIndex).third ≠ 0)
    (edgeNonzero : coordinateTriangleArea (faces.get edgeIndex).first
      (faces.get edgeIndex).second (faces.get edgeIndex).third ≠ 0) : edgeIndex = strictIndex := by
  obtain ⟨time, inside, timePositive, timeUpper, reading⟩ :=
    corner_ray_segment (point base) (point first) (point last) (point endpoint) positive gates
  obtain ⟨strict, strictReading⟩ := strictCycle.fromStrictInterior (swapLast inside)
  have closed : FaceContains (faces.get edgeIndex) inside.point := by
    rcases edgeCycle with cycle | cycle
    · apply (cycle.cover inside.point).mpr
      apply LiesOnTriangle.ofWeights _ _ _ _ (1 - time) 0 time
        (Arithmetic.sub_nonneg_direct timeUpper) (by decide) timePositive.le (by ring1)
      rw [reading]
      apply Point.ext <;> dsimp only [Affine.affineCombinationThree, Affine.affineCombination] <;> ring1
    · apply (cycle.cover inside.point).mpr
      apply LiesOnTriangle.ofWeights _ _ _ _ time 0 (1 - time)
        timePositive.le (by decide) (Arithmetic.sub_nonneg_direct timeUpper) (by ring1)
      rw [reading]
      apply Point.ext <;> dsimp only [Affine.affineCombinationThree, Affine.affineCombination] <;> ring1
  exact work.closed_strict_unique unique edgeIndex strictIndex inside.point closed strict
    (strictReading.trans (swapLast_point inside)) edgeNonzero strictNonzero

/-- A positive lower-diagonal occurrence cannot extend right of a full right-side occurrence.

The two actual nonzero occurrences belong to the same strictly unique
refinement. A constructed strict diagonal point on the full side identifies
their indices; the original cyclic vertices contradict the outside apex.
-/
theorem Refinement.lower_right_outside_impossible {original : CoordinateTriangle}
    {faces : List CoordinateTriangle} (work : Refinement original faces)
    (unique : work.StrictInteriorUnique) (box : Box) (proper : box.Proper)
    (diagonalIndex sideIndex : Fin faces.length) (apex other : Canonical)
    (diagonalCycle : CyclicFace (faces.get diagonalIndex)
      (Corners.upperRight box) (Corners.lowerLeft box) apex)
    (sideCycle : CyclicFace (faces.get sideIndex)
      (Corners.lowerRight box) (Corners.upperRight box) other)
    (outside : box.xUpper < (point apex).x)
    (positive : 0 < positionDeterminant
      (displacement (point (Corners.upperRight box)) (point (Corners.lowerLeft box)))
      (displacement (point (Corners.upperRight box)) (point apex)))
    (diagonalNonzero : coordinateTriangleArea (faces.get diagonalIndex).first
      (faces.get diagonalIndex).second (faces.get diagonalIndex).third ≠ 0)
    (sideNonzero : coordinateTriangleArea (faces.get sideIndex).first
      (faces.get sideIndex).second (faces.get sideIndex).third ≠ 0) : False := by
  have gates : 0 < positionDeterminant
      (displacement (point (Corners.upperRight box)) (point (Corners.lowerLeft box)))
      (displacement (point (Corners.upperRight box)) (point (Corners.lowerRight box))) ∧
      0 < positionDeterminant
        (displacement (point (Corners.upperRight box)) (point (Corners.lowerRight box)))
        (displacement (point (Corners.upperRight box)) (point apex)) := by
    constructor
    · have area : positionDeterminant
          (displacement (point (Corners.upperRight box)) (point (Corners.lowerLeft box)))
          (displacement (point (Corners.upperRight box)) (point (Corners.lowerRight box))) =
          (box.xUpper - box.xLower) * (box.yUpper - box.yLower) := by
        dsimp only [positionDeterminant, displacement, point, Corners.lowerLeft,
          Corners.upperRight, Corners.lowerRight, Components.Basic.point]
        ring1
      rw [area]
      exact Arithmetic.mul_pos_direct (Arithmetic.sub_pos_direct proper.1) (Arithmetic.sub_pos_direct proper.2)
    · have area : positionDeterminant
          (displacement (point (Corners.upperRight box)) (point (Corners.lowerRight box)))
          (displacement (point (Corners.upperRight box)) (point apex)) =
          (box.yUpper - box.yLower) * ((point apex).x - box.xUpper) := by
        dsimp only [positionDeterminant, displacement, point, Corners.upperRight,
          Corners.lowerRight, Components.Basic.point]
        ring1
      rw [area]
      exact Arithmetic.mul_pos_direct (Arithmetic.sub_pos_direct proper.2) (Arithmetic.sub_pos_direct outside)
  have same := work.corner_ray_edge_unique unique diagonalIndex sideIndex
    (Corners.upperRight box) (Corners.lowerLeft box) apex (Corners.lowerRight box) other
    diagonalCycle.rotate (.inr sideCycle) positive gates diagonalNonzero sideNonzero
  have vertex : VertexAt (faces.get sideIndex) (Corners.lowerRight box) := sideCycle.vertex.mpr (.inl rfl)
  rw [same] at vertex
  rcases diagonalCycle.vertex.mp vertex with first | second | third
  · have equality := congrArg (fun value : Canonical => value.im) first
    change box.yUpper = box.yLower at equality
    exact proper.2.ne equality.symm
  · have equality := congrArg (fun value : Canonical => value.re) second
    change box.xLower = box.xUpper at equality
    exact proper.1.ne equality
  · have equality := congrArg (fun value : Canonical => value.re) third
    change apex.re = box.xUpper at equality
    exact outside.ne equality.symm

/-- A positive lower-diagonal occurrence cannot extend below a full bottom-side occurrence.

The actual nonzero diagonal and bottom-side faces belong to one strictly
unique refinement. A strict point of the diagonal face lies on the original
bottom edge, forcing equal indices and contradicting the outside vertex.
-/
theorem Refinement.lower_bottom_outside_impossible {original : CoordinateTriangle}
    {faces : List CoordinateTriangle} (work : Refinement original faces)
    (unique : work.StrictInteriorUnique) (box : Box) (proper : box.Proper)
    (diagonalIndex sideIndex : Fin faces.length) (apex other : Canonical)
    (diagonalCycle : CyclicFace (faces.get diagonalIndex)
      (Corners.upperRight box) (Corners.lowerLeft box) apex)
    (sideCycle : CyclicFace (faces.get sideIndex)
      (Corners.lowerLeft box) (Corners.lowerRight box) other)
    (outside : (point apex).y < box.yLower)
    (positive : 0 < positionDeterminant
      (displacement (point (Corners.upperRight box)) (point (Corners.lowerLeft box)))
      (displacement (point (Corners.upperRight box)) (point apex)))
    (diagonalNonzero : coordinateTriangleArea (faces.get diagonalIndex).first
      (faces.get diagonalIndex).second (faces.get diagonalIndex).third ≠ 0)
    (sideNonzero : coordinateTriangleArea (faces.get sideIndex).first
      (faces.get sideIndex).second (faces.get sideIndex).third ≠ 0) : False := by
  have rotated : 0 < positionDeterminant
      (displacement (point (Corners.lowerLeft box)) (point apex))
      (displacement (point (Corners.lowerLeft box)) (point (Corners.upperRight box))) := by
    have same : positionDeterminant
        (displacement (point (Corners.lowerLeft box)) (point apex))
        (displacement (point (Corners.lowerLeft box)) (point (Corners.upperRight box))) =
        positionDeterminant
          (displacement (point (Corners.upperRight box)) (point (Corners.lowerLeft box)))
          (displacement (point (Corners.upperRight box)) (point apex)) := by
      dsimp only [positionDeterminant, displacement]
      ring1
    rw [same]
    exact positive
  have gates : 0 < positionDeterminant
      (displacement (point (Corners.lowerLeft box)) (point apex))
      (displacement (point (Corners.lowerLeft box)) (point (Corners.lowerRight box))) ∧
      0 < positionDeterminant
        (displacement (point (Corners.lowerLeft box)) (point (Corners.lowerRight box)))
        (displacement (point (Corners.lowerLeft box)) (point (Corners.upperRight box))) := by
    constructor
    · have area : positionDeterminant
          (displacement (point (Corners.lowerLeft box)) (point apex))
          (displacement (point (Corners.lowerLeft box)) (point (Corners.lowerRight box))) =
          (box.xUpper - box.xLower) * (box.yLower - (point apex).y) := by
        dsimp only [positionDeterminant, displacement, point, Corners.lowerLeft,
          Corners.lowerRight, Components.Basic.point]
        ring1
      rw [area]
      exact Arithmetic.mul_pos_direct (Arithmetic.sub_pos_direct proper.1) (Arithmetic.sub_pos_direct outside)
    · have area : positionDeterminant
          (displacement (point (Corners.lowerLeft box)) (point (Corners.lowerRight box)))
          (displacement (point (Corners.lowerLeft box)) (point (Corners.upperRight box))) =
          (box.xUpper - box.xLower) * (box.yUpper - box.yLower) := by
        dsimp only [positionDeterminant, displacement, point, Corners.lowerLeft,
          Corners.upperRight, Corners.lowerRight, Components.Basic.point]
        ring1
      rw [area]
      exact Arithmetic.mul_pos_direct (Arithmetic.sub_pos_direct proper.1) (Arithmetic.sub_pos_direct proper.2)
  have same := work.corner_ray_edge_unique unique diagonalIndex sideIndex
    (Corners.lowerLeft box) apex (Corners.upperRight box) (Corners.lowerRight box) other
    diagonalCycle.rotate.rotate (.inl sideCycle) rotated gates diagonalNonzero sideNonzero
  have vertex : VertexAt (faces.get sideIndex) (Corners.lowerRight box) := sideCycle.vertex.mpr (.inr (.inl rfl))
  rw [same] at vertex
  rcases diagonalCycle.vertex.mp vertex with first | second | third
  · have equality := congrArg (fun value : Canonical => value.im) first
    change box.yUpper = box.yLower at equality
    exact proper.2.ne equality.symm
  · have equality := congrArg (fun value : Canonical => value.re) second
    change box.xLower = box.xUpper at equality
    exact proper.1.ne equality
  · have equality := congrArg (fun value : Canonical => value.im) third
    change apex.im = box.yLower at equality
    exact outside.ne equality

/-- A positive lower-diagonal apex on the right-side line is the lower-right corner.

The original nonzero diagonal and full right-side occurrences share a corner
ray and have positive inward orientations. Their computed common strict point
identifies the actual indices, and their retained vertices identify the apex.
-/
theorem Refinement.lower_right_boundary_apex {original : CoordinateTriangle}
    {faces : List CoordinateTriangle} (work : Refinement original faces)
    (unique : work.StrictInteriorUnique) (box : Box) (proper : box.Proper)
    (diagonalIndex sideIndex : Fin faces.length) (apex other : Canonical)
    (diagonalCycle : CyclicFace (faces.get diagonalIndex)
      (Corners.upperRight box) (Corners.lowerLeft box) apex)
    (sideCycle : CyclicFace (faces.get sideIndex)
      (Corners.lowerRight box) (Corners.upperRight box) other)
    (boundary : (point apex).x = box.xUpper)
    (positive : 0 < positionDeterminant
      (displacement (point (Corners.upperRight box)) (point (Corners.lowerLeft box)))
      (displacement (point (Corners.upperRight box)) (point apex)))
    (sidePositive : 0 < positionDeterminant
      (displacement (point (Corners.upperRight box)) (point other))
      (displacement (point (Corners.upperRight box)) (point (Corners.lowerRight box))))
    (diagonalNonzero : coordinateTriangleArea (faces.get diagonalIndex).first
      (faces.get diagonalIndex).second (faces.get diagonalIndex).third ≠ 0)
    (sideNonzero : coordinateTriangleArea (faces.get sideIndex).first
      (faces.get sideIndex).second (faces.get sideIndex).third ≠ 0) :
    apex = Corners.lowerRight box := by
  have common : positionDeterminant
      (displacement (point (Corners.upperRight box)) (point (Corners.lowerRight box)))
      (displacement (point (Corners.upperRight box)) (point apex)) = 0 := by
    dsimp only [positionDeterminant, displacement, point, Corners.upperRight,
      Corners.lowerRight, Components.Basic.point] at boundary ⊢
    rw [boundary]
    ring1
  have toward : 0 < positionDeterminant
      (displacement (point (Corners.upperRight box)) (point (Corners.lowerLeft box)))
      (displacement (point (Corners.upperRight box)) (point (Corners.lowerRight box))) := by
    have area : positionDeterminant
        (displacement (point (Corners.upperRight box)) (point (Corners.lowerLeft box)))
        (displacement (point (Corners.upperRight box)) (point (Corners.lowerRight box))) =
        (box.xUpper - box.xLower) * (box.yUpper - box.yLower) := by
      dsimp only [positionDeterminant, displacement, point, Corners.lowerLeft,
        Corners.upperRight, Corners.lowerRight, Components.Basic.point]
      ring1
    rw [area]
    exact Arithmetic.mul_pos_direct (Arithmetic.sub_pos_direct proper.1) (Arithmetic.sub_pos_direct proper.2)
  obtain ⟨first, second, same⟩ := common_last_corner_ray
    (point (Corners.upperRight box)) (point (Corners.lowerLeft box)) (point apex)
    (point other) (point (Corners.lowerRight box)) positive sidePositive common toward
  have sameIndex := work.cyclic_strict_unique unique diagonalIndex sideIndex
    diagonalCycle sideCycle first.rotate.rotate second.rotate same diagonalNonzero sideNonzero
  have vertex : VertexAt (faces.get sideIndex) (Corners.lowerRight box) := sideCycle.vertex.mpr (.inl rfl)
  rw [← sameIndex] at vertex
  rcases diagonalCycle.vertex.mp vertex with firstCorner | secondCorner | apexCorner
  · have equality := congrArg (fun value : Canonical => value.im) firstCorner
    change box.yUpper = box.yLower at equality
    exact (proper.2.ne equality.symm).elim
  · have equality := congrArg (fun value : Canonical => value.re) secondCorner
    change box.xLower = box.xUpper at equality
    exact (proper.1.ne equality).elim
  · exact apexCorner

/-- A positive lower-diagonal apex on the bottom-side line is the lower-right corner.

The original nonzero diagonal and full bottom-side occurrences share a corner
ray and have positive inward orientations. Their computed common strict point
identifies the actual indices, and their retained vertices identify the apex.
-/
theorem Refinement.lower_bottom_boundary_apex {original : CoordinateTriangle}
    {faces : List CoordinateTriangle} (work : Refinement original faces)
    (unique : work.StrictInteriorUnique) (box : Box) (proper : box.Proper)
    (diagonalIndex sideIndex : Fin faces.length) (apex other : Canonical)
    (diagonalCycle : CyclicFace (faces.get diagonalIndex)
      (Corners.upperRight box) (Corners.lowerLeft box) apex)
    (sideCycle : CyclicFace (faces.get sideIndex)
      (Corners.lowerLeft box) (Corners.lowerRight box) other)
    (boundary : (point apex).y = box.yLower)
    (positive : 0 < positionDeterminant
      (displacement (point (Corners.upperRight box)) (point (Corners.lowerLeft box)))
      (displacement (point (Corners.upperRight box)) (point apex)))
    (sidePositive : 0 < positionDeterminant
      (displacement (point (Corners.lowerLeft box)) (point (Corners.lowerRight box)))
      (displacement (point (Corners.lowerLeft box)) (point other)))
    (diagonalNonzero : coordinateTriangleArea (faces.get diagonalIndex).first
      (faces.get diagonalIndex).second (faces.get diagonalIndex).third ≠ 0)
    (sideNonzero : coordinateTriangleArea (faces.get sideIndex).first
      (faces.get sideIndex).second (faces.get sideIndex).third ≠ 0) :
    apex = Corners.lowerRight box := by
  have rotated : 0 < positionDeterminant
      (displacement (point (Corners.lowerLeft box)) (point apex))
      (displacement (point (Corners.lowerLeft box)) (point (Corners.upperRight box))) := by
    have same : positionDeterminant
        (displacement (point (Corners.lowerLeft box)) (point apex))
        (displacement (point (Corners.lowerLeft box)) (point (Corners.upperRight box))) =
        positionDeterminant
          (displacement (point (Corners.upperRight box)) (point (Corners.lowerLeft box)))
          (displacement (point (Corners.upperRight box)) (point apex)) := by
      dsimp only [positionDeterminant, displacement]
      ring1
    rw [same]
    exact positive
  have common : positionDeterminant
      (displacement (point (Corners.lowerLeft box)) (point apex))
      (displacement (point (Corners.lowerLeft box)) (point (Corners.lowerRight box))) = 0 := by
    dsimp only [positionDeterminant, displacement, point, Corners.lowerLeft,
      Corners.lowerRight, Components.Basic.point] at boundary ⊢
    rw [boundary]
    ring1
  have toward : 0 < positionDeterminant
      (displacement (point (Corners.lowerLeft box)) (point (Corners.lowerRight box)))
      (displacement (point (Corners.lowerLeft box)) (point (Corners.upperRight box))) := by
    have area : positionDeterminant
        (displacement (point (Corners.lowerLeft box)) (point (Corners.lowerRight box)))
        (displacement (point (Corners.lowerLeft box)) (point (Corners.upperRight box))) =
        (box.xUpper - box.xLower) * (box.yUpper - box.yLower) := by
      dsimp only [positionDeterminant, displacement, point, Corners.lowerLeft,
        Corners.upperRight, Corners.lowerRight, Components.Basic.point]
      ring1
    rw [area]
    exact Arithmetic.mul_pos_direct (Arithmetic.sub_pos_direct proper.1) (Arithmetic.sub_pos_direct proper.2)
  obtain ⟨first, second, same⟩ := common_first_corner_ray
    (point (Corners.lowerLeft box)) (point apex) (point (Corners.upperRight box))
    (point (Corners.lowerRight box)) (point other) rotated sidePositive common toward
  have sameIndex := work.cyclic_strict_unique unique diagonalIndex sideIndex
    diagonalCycle sideCycle first.rotate second.rotate.rotate same diagonalNonzero sideNonzero
  have vertex : VertexAt (faces.get sideIndex) (Corners.lowerRight box) := sideCycle.vertex.mpr (.inr (.inl rfl))
  rw [← sameIndex] at vertex
  rcases diagonalCycle.vertex.mp vertex with firstCorner | secondCorner | apexCorner
  · have equality := congrArg (fun value : Canonical => value.im) firstCorner
    change box.yUpper = box.yLower at equality
    exact (proper.2.ne equality.symm).elim
  · have equality := congrArg (fun value : Canonical => value.re) secondCorner
    change box.xLower = box.xUpper at equality
    exact (proper.1.ne equality).elim
  · exact apexCorner

/-- A positively oriented lower-diagonal point has the remaining two strict box bounds.

The right and bottom bounds may be equalities. Positive width and height and
the actual diagonal determinant force the point strictly right of the left
side and strictly below the top side.
-/
theorem lower_diagonal_remaining_bounds (box : Box) (proper : box.Proper) (apex : Point Rational)
    (right : apex.x ≤ box.xUpper) (bottom : box.yLower ≤ apex.y)
    (positive : 0 < positionDeterminant
      (displacement (point (Corners.upperRight box)) (point (Corners.lowerLeft box)))
      (displacement (point (Corners.upperRight box)) apex)) :
    box.xLower < apex.x ∧ apex.y < box.yUpper := by
  let width := box.xUpper - box.xLower
  let height := box.yUpper - box.yLower
  have wp : 0 < width := Arithmetic.sub_pos_direct proper.1
  have hp : 0 < height := Arithmetic.sub_pos_direct proper.2
  have area : positionDeterminant
      (displacement (point (Corners.upperRight box)) (point (Corners.lowerLeft box)))
      (displacement (point (Corners.upperRight box)) apex) =
      width * (box.yUpper - apex.y) - height * (box.xUpper - apex.x) := by
    dsimp only [width, height, positionDeterminant, displacement, point, Corners.lowerLeft,
      Corners.upperRight, Components.Basic.point]
    ring1
  have strict : height * (box.xUpper - apex.x) < width * (box.yUpper - apex.y) :=
    Arithmetic.lt_of_sub_pos_direct (positive.trans_eq area)
  constructor
  · apply Arithmetic.lt_of_not_ge_direct
    intro left
    have ybound := Arithmetic.sub_le_sub_left_direct bottom box.yUpper
    have xbound := Arithmetic.sub_le_sub_left_direct left box.xUpper
    have ymul := Arithmetic.mul_le_mul_of_nonneg_left_direct ybound wp.le
    have xmul := Arithmetic.mul_le_mul_of_nonneg_left_direct xbound hp.le
    have upper : width * (box.yUpper - apex.y) ≤ height * (box.xUpper - apex.x) := by
      calc
        _ ≤ width * height := ymul
        _ = height * width := by ring1
        _ ≤ _ := xmul
    exact (not_lt_of_ge upper) strict
  · apply Arithmetic.lt_of_not_ge_direct
    intro top
    have ybound := Arithmetic.sub_le_sub_left_direct top box.yUpper
    have ymul := Arithmetic.mul_le_mul_of_nonneg_left_direct ybound wp.le
    have xnonnegative : 0 ≤ box.xUpper - apex.x := Arithmetic.sub_nonneg_direct right
    have xmul : 0 ≤ height * (box.xUpper - apex.x) := Arithmetic.mul_nonneg_direct hp.le xnonnegative
    have upper : width * (box.yUpper - apex.y) ≤ height * (box.xUpper - apex.x) := by
      calc
        _ ≤ width * (box.yUpper - box.yUpper) := ymul
        _ = 0 := by ring1
        _ ≤ _ := xmul
    exact (not_lt_of_ge upper) strict

/-- A non-interior positive lower-diagonal apex is the lower-right box corner.

The actual nonzero bottom and right side occurrences have positive inward
orientations in the same strictly unique refinement. No actual refinement
vertex lies strictly inside the box. Outside-coordinate exclusions and
constructive shared-ray intersections force the apex to the original corner.
-/
theorem Refinement.lower_diagonal_apex {original : CoordinateTriangle}
    {faces : List CoordinateTriangle} (work : Refinement original faces)
    (unique : work.StrictInteriorUnique) (box : Box) (proper : box.Proper)
    (noInterior : ∀ (index : Fin faces.length) (vertex : Canonical),
      VertexAt (faces.get index) vertex → ¬ box.StrictContains vertex)
    (diagonalIndex rightIndex bottomIndex : Fin faces.length) (apex rightOther bottomOther : Canonical)
    (diagonalCycle : CyclicFace (faces.get diagonalIndex)
      (Corners.upperRight box) (Corners.lowerLeft box) apex)
    (rightCycle : CyclicFace (faces.get rightIndex)
      (Corners.lowerRight box) (Corners.upperRight box) rightOther)
    (bottomCycle : CyclicFace (faces.get bottomIndex)
      (Corners.lowerLeft box) (Corners.lowerRight box) bottomOther)
    (positive : 0 < positionDeterminant
      (displacement (point (Corners.upperRight box)) (point (Corners.lowerLeft box)))
      (displacement (point (Corners.upperRight box)) (point apex)))
    (rightPositive : 0 < positionDeterminant
      (displacement (point (Corners.upperRight box)) (point rightOther))
      (displacement (point (Corners.upperRight box)) (point (Corners.lowerRight box))))
    (bottomPositive : 0 < positionDeterminant
      (displacement (point (Corners.lowerLeft box)) (point (Corners.lowerRight box)))
      (displacement (point (Corners.lowerLeft box)) (point bottomOther)))
    (diagonalNonzero : coordinateTriangleArea (faces.get diagonalIndex).first
      (faces.get diagonalIndex).second (faces.get diagonalIndex).third ≠ 0)
    (rightNonzero : coordinateTriangleArea (faces.get rightIndex).first
      (faces.get rightIndex).second (faces.get rightIndex).third ≠ 0)
    (bottomNonzero : coordinateTriangleArea (faces.get bottomIndex).first
      (faces.get bottomIndex).second (faces.get bottomIndex).third ≠ 0) :
    apex = Corners.lowerRight box := by
  have right : (point apex).x ≤ box.xUpper := Arithmetic.le_of_not_gt_direct (fun outside =>
    work.lower_right_outside_impossible unique box proper diagonalIndex rightIndex apex rightOther
      diagonalCycle rightCycle outside positive diagonalNonzero rightNonzero)
  have bottom : box.yLower ≤ (point apex).y := Arithmetic.le_of_not_gt_direct (fun outside =>
    work.lower_bottom_outside_impossible unique box proper diagonalIndex bottomIndex apex bottomOther
      diagonalCycle bottomCycle outside positive diagonalNonzero bottomNonzero)
  have bounds := lower_diagonal_remaining_bounds box proper (point apex) right bottom positive
  have noInside := noInterior diagonalIndex apex (diagonalCycle.vertex.mpr (.inr (.inr rfl)))
  by_cases rightBoundary : (point apex).x = box.xUpper
  · exact work.lower_right_boundary_apex unique box proper diagonalIndex rightIndex apex rightOther
      diagonalCycle rightCycle rightBoundary positive rightPositive diagonalNonzero rightNonzero
  · by_cases bottomBoundary : (point apex).y = box.yLower
    · exact work.lower_bottom_boundary_apex unique box proper diagonalIndex bottomIndex apex bottomOther
        diagonalCycle bottomCycle bottomBoundary positive bottomPositive diagonalNonzero bottomNonzero
    · have rightStrict : (point apex).x < box.xUpper := lt_of_le_of_ne right rightBoundary
      have bottomStrict : box.yLower < (point apex).y := lt_of_le_of_ne bottom (Ne.symm bottomBoundary)
      apply (noInside ?_).elim
      exact ⟨bounds.1, rightStrict, bottomStrict, bounds.2⟩

/-- Actual lower-diagonal and full-side incidences identify the original lower half.

The original refinement retains the three selected nonzero occurrences,
strict-interior uniqueness and no strictly interior vertex. Positive inward
bottom and right incidences determine the diagonal orientation through the
original refinement factors, then identify its actual apex and half-face.
-/
theorem Refinement.lower_half_of_incidences {original : CoordinateTriangle}
    {faces : List CoordinateTriangle} (work : Refinement original faces)
    (unique : work.StrictInteriorUnique) (box : Box) (proper : box.Proper)
    (noInterior : ∀ (index : Fin faces.length) (vertex : Canonical),
      VertexAt (faces.get index) vertex → ¬ box.StrictContains vertex)
    (diagonalIndex rightIndex bottomIndex : Fin faces.length) (apex rightOther bottomOther : Canonical)
    (diagonalCycle : CyclicFace (faces.get diagonalIndex)
      (Corners.upperRight box) (Corners.lowerLeft box) apex)
    (rightCycle : CyclicFace (faces.get rightIndex)
      (Corners.lowerRight box) (Corners.upperRight box) rightOther)
    (bottomCycle : CyclicFace (faces.get bottomIndex)
      (Corners.lowerLeft box) (Corners.lowerRight box) bottomOther)
    (rightPositive : 0 < positionDeterminant
      (displacement (point (Corners.upperRight box)) (point rightOther))
      (displacement (point (Corners.upperRight box)) (point (Corners.lowerRight box))))
    (bottomPositive : 0 < positionDeterminant
      (displacement (point (Corners.lowerLeft box)) (point (Corners.lowerRight box)))
      (displacement (point (Corners.lowerLeft box)) (point bottomOther)))
    (diagonalNonzero : coordinateTriangleArea (faces.get diagonalIndex).first
      (faces.get diagonalIndex).second (faces.get diagonalIndex).third ≠ 0)
    (rightNonzero : coordinateTriangleArea (faces.get rightIndex).first
      (faces.get rightIndex).second (faces.get rightIndex).third ≠ 0)
    (bottomNonzero : coordinateTriangleArea (faces.get bottomIndex).first
      (faces.get bottomIndex).second (faces.get bottomIndex).third ≠ 0) :
    apex = Corners.lowerRight box ∧ CyclicFace (faces.get diagonalIndex)
      (Corners.upperRight box) (Corners.lowerLeft box) (Corners.lowerRight box) := by
  have positive := work.cyclic_positive_of_positive bottomIndex diagonalIndex bottomCycle diagonalCycle
    bottomPositive diagonalNonzero
  have apexCorner := work.lower_diagonal_apex unique box proper noInterior
    diagonalIndex rightIndex bottomIndex apex rightOther bottomOther diagonalCycle rightCycle bottomCycle
    positive rightPositive bottomPositive diagonalNonzero rightNonzero bottomNonzero
  exact ⟨apexCorner, apexCorner ▸ diagonalCycle⟩

/-- Actual diagonal and full-side incidences identify both original positive box halves.

The two distinct nonzero diagonal occurrences and all four nonzero positively
oriented inward side occurrences belong to the same strictly unique original
refinement, whose actual vertices avoid the strict box interior. The original
indices and cyclic presentations are retained; no recovery run or side
incidence is constructed by this theorem.
-/
theorem Refinement.positive_halves_of_incidences {original : CoordinateTriangle}
    {faces : List CoordinateTriangle} (work : Refinement original faces)
    (unique : work.StrictInteriorUnique) (box : Box) (proper : box.Proper)
    (noInterior : ∀ (index : Fin faces.length) (vertex : Canonical),
      VertexAt (faces.get index) vertex → ¬ box.StrictContains vertex)
    (upperIndex lowerIndex leftIndex topIndex rightIndex bottomIndex : Fin faces.length)
    (distinct : upperIndex ≠ lowerIndex) (upperApex lowerApex leftOther topOther rightOther bottomOther : Canonical)
    (upperCycle : CyclicFace (faces.get upperIndex)
      (Corners.lowerLeft box) (Corners.upperRight box) upperApex)
    (lowerCycle : CyclicFace (faces.get lowerIndex)
      (Corners.upperRight box) (Corners.lowerLeft box) lowerApex)
    (leftCycle : CyclicFace (faces.get leftIndex)
      (Corners.upperLeft box) (Corners.lowerLeft box) leftOther)
    (topCycle : CyclicFace (faces.get topIndex)
      (Corners.upperRight box) (Corners.upperLeft box) topOther)
    (rightCycle : CyclicFace (faces.get rightIndex)
      (Corners.lowerRight box) (Corners.upperRight box) rightOther)
    (bottomCycle : CyclicFace (faces.get bottomIndex)
      (Corners.lowerLeft box) (Corners.lowerRight box) bottomOther)
    (leftPositive : 0 < positionDeterminant
      (displacement (point (Corners.lowerLeft box)) (point leftOther))
      (displacement (point (Corners.lowerLeft box)) (point (Corners.upperLeft box))))
    (topPositive : 0 < positionDeterminant
      (displacement (point (Corners.upperRight box)) (point (Corners.upperLeft box)))
      (displacement (point (Corners.upperRight box)) (point topOther)))
    (rightPositive : 0 < positionDeterminant
      (displacement (point (Corners.upperRight box)) (point rightOther))
      (displacement (point (Corners.upperRight box)) (point (Corners.lowerRight box))))
    (bottomPositive : 0 < positionDeterminant
      (displacement (point (Corners.lowerLeft box)) (point (Corners.lowerRight box)))
      (displacement (point (Corners.lowerLeft box)) (point bottomOther)))
    (upperNonzero : coordinateTriangleArea (faces.get upperIndex).first
      (faces.get upperIndex).second (faces.get upperIndex).third ≠ 0)
    (lowerNonzero : coordinateTriangleArea (faces.get lowerIndex).first
      (faces.get lowerIndex).second (faces.get lowerIndex).third ≠ 0)
    (leftNonzero : coordinateTriangleArea (faces.get leftIndex).first
      (faces.get leftIndex).second (faces.get leftIndex).third ≠ 0)
    (topNonzero : coordinateTriangleArea (faces.get topIndex).first
      (faces.get topIndex).second (faces.get topIndex).third ≠ 0)
    (rightNonzero : coordinateTriangleArea (faces.get rightIndex).first
      (faces.get rightIndex).second (faces.get rightIndex).third ≠ 0)
    (bottomNonzero : coordinateTriangleArea (faces.get bottomIndex).first
      (faces.get bottomIndex).second (faces.get bottomIndex).third ≠ 0) :
    upperApex = Corners.upperLeft box ∧ lowerApex = Corners.lowerRight box ∧
      CyclicFace (faces.get upperIndex)
        (Corners.lowerLeft box) (Corners.upperRight box) (Corners.upperLeft box) ∧
      CyclicFace (faces.get lowerIndex)
        (Corners.lowerLeft box) (Corners.lowerRight box) (Corners.upperRight box) ∧
      upperIndex ≠ lowerIndex := by
  have upper := work.upper_half_of_incidences unique box proper noInterior upperIndex leftIndex topIndex
    upperApex leftOther topOther upperCycle leftCycle topCycle leftPositive topPositive
    upperNonzero leftNonzero topNonzero
  have lower := work.lower_half_of_incidences unique box proper noInterior lowerIndex rightIndex bottomIndex
    lowerApex rightOther bottomOther lowerCycle rightCycle bottomCycle rightPositive bottomPositive
    lowerNonzero rightNonzero bottomNonzero
  exact ⟨upper.1, lower.1, upper.2, lower.2.rotate, distinct⟩

/-- A negative refinement occurrence orients every other nonzero occurrence negatively.

Both indices select actual occurrences of the same original refinement. Its
nonnegative orientation factors transfer the source sign to the original
face, and a nonzero target area makes its own factor strictly positive.
-/
theorem Refinement.cyclic_negative_of_negative {original : CoordinateTriangle}
    {faces : List CoordinateTriangle} (work : Refinement original faces)
    (sourceIndex targetIndex : Fin faces.length) {a b c d e f : Canonical}
    (sourceCycle : CyclicFace (faces.get sourceIndex) a b c)
    (targetCycle : CyclicFace (faces.get targetIndex) d e f)
    (sourceNegative : positionDeterminant (displacement (point a) (point b))
      (displacement (point a) (point c)) < 0)
    (targetNonzero : coordinateTriangleArea (faces.get targetIndex).first
      (faces.get targetIndex).second (faces.get targetIndex).third ≠ 0) :
    positionDeterminant (displacement (point d) (point e)) (displacement (point d) (point f)) < 0 := by
  have sourceArea : coordinateTriangleArea (faces.get sourceIndex).first
      (faces.get sourceIndex).second (faces.get sourceIndex).third < 0 := by
    rw [sourceCycle.area, signed_determinant]
    apply (Field.div_lt_iff_pos (by decide : (0 : Rational) < 2)).mpr
    exact sourceNegative.trans_eq (by ring1)
  obtain ⟨sourceFactor, sourceNonnegative, sourceReading⟩ :=
    work.factor (faces.get sourceIndex) (List.getElem_mem sourceIndex.isLt)
  have originalNegative : coordinateTriangleArea original.first original.second original.third < 0 := by
    apply Arithmetic.lt_of_not_ge_direct
    intro originalNonnegative
    have factorNonnegative := Arithmetic.mul_nonneg_direct sourceNonnegative originalNonnegative
    have sourceNonnegative : 0 ≤ coordinateTriangleArea (faces.get sourceIndex).first
        (faces.get sourceIndex).second (faces.get sourceIndex).third :=
      factorNonnegative.trans_eq sourceReading.symm
    exact (not_lt_of_ge sourceNonnegative) sourceArea
  obtain ⟨targetFactor, targetNonnegative, targetReading⟩ :=
    work.factor (faces.get targetIndex) (List.getElem_mem targetIndex.isLt)
  have targetFactorNonzero : targetFactor ≠ 0 := by
    intro zero
    apply targetNonzero
    calc
      _ = targetFactor * coordinateTriangleArea original.first original.second original.third := targetReading
      _ = 0 := by rw [zero]; ring1
  have targetFactorPositive : 0 < targetFactor :=
    lt_of_le_of_ne targetNonnegative (Ne.symm targetFactorNonzero)
  have targetArea : coordinateTriangleArea (faces.get targetIndex).first
      (faces.get targetIndex).second (faces.get targetIndex).third < 0 :=
    targetReading.trans_lt (Arithmetic.mul_neg_of_pos_of_neg_direct targetFactorPositive originalNegative)
  rw [targetCycle.area, signed_determinant] at targetArea
  have multiplied := (Field.div_lt_iff_pos (by decide : (0 : Rational) < 2)).mp targetArea
  exact multiplied.trans_eq (by ring1)

/-- A reversed diagonal occurrence has the indicated boundary apex. -/
private theorem Refinement.reversed_upper_left_boundary_apex {original : CoordinateTriangle}
    {faces : List CoordinateTriangle} (work : Refinement original faces)
    (unique : work.StrictInteriorUnique) (box : Box) (proper : box.Proper)
    (diagonalIndex sideIndex : Fin faces.length) (apex other : Canonical)
    (diagonalCycle : CyclicFace (faces.get diagonalIndex)
      (Corners.lowerLeft box) apex (Corners.upperRight box))
    (sideCycle : CyclicFace (faces.get sideIndex)
      (Corners.upperLeft box) other (Corners.lowerLeft box))
    (boundary : (point apex).x = box.xLower)
    (positive : 0 < positionDeterminant
      (displacement (point (Corners.lowerLeft box)) (point (Corners.upperRight box)))
      (displacement (point (Corners.lowerLeft box)) (point apex)))
    (sidePositive : 0 < positionDeterminant
      (displacement (point (Corners.lowerLeft box)) (point other))
      (displacement (point (Corners.lowerLeft box)) (point (Corners.upperLeft box))))
    (diagonalNonzero : coordinateTriangleArea (faces.get diagonalIndex).first
      (faces.get diagonalIndex).second (faces.get diagonalIndex).third ≠ 0)
    (sideNonzero : coordinateTriangleArea (faces.get sideIndex).first
      (faces.get sideIndex).second (faces.get sideIndex).third ≠ 0) :
    apex = Corners.upperLeft box := by
  have common : positionDeterminant
      (displacement (point (Corners.lowerLeft box)) (point (Corners.upperLeft box)))
      (displacement (point (Corners.lowerLeft box)) (point apex)) = 0 := by
    dsimp only [positionDeterminant, displacement, point, Corners.lowerLeft,
      Corners.upperLeft, Components.Basic.point] at boundary ⊢
    rw [boundary]
    ring1
  have toward : 0 < positionDeterminant
      (displacement (point (Corners.lowerLeft box)) (point (Corners.upperRight box)))
      (displacement (point (Corners.lowerLeft box)) (point (Corners.upperLeft box))) := by
    have area : positionDeterminant
        (displacement (point (Corners.lowerLeft box)) (point (Corners.upperRight box)))
        (displacement (point (Corners.lowerLeft box)) (point (Corners.upperLeft box))) =
        (box.xUpper - box.xLower) * (box.yUpper - box.yLower) := by
      dsimp only [positionDeterminant, displacement, point, Corners.lowerLeft,
        Corners.upperRight, Corners.upperLeft, Components.Basic.point]
      ring1
    rw [area]
    exact Arithmetic.mul_pos_direct (Arithmetic.sub_pos_direct proper.1) (Arithmetic.sub_pos_direct proper.2)
  obtain ⟨first, second, same⟩ := common_last_corner_ray
    (point (Corners.lowerLeft box)) (point (Corners.upperRight box)) (point apex)
    (point other) (point (Corners.upperLeft box)) positive sidePositive common toward
  have sameIndex := work.reversed_cyclic_strict_unique unique diagonalIndex sideIndex
    diagonalCycle sideCycle first.rotate.rotate second.rotate same diagonalNonzero sideNonzero
  have vertex : VertexAt (faces.get sideIndex) (Corners.upperLeft box) :=
    sideCycle.vertex.mpr (.inl rfl)
  rw [← sameIndex] at vertex
  rcases diagonalCycle.vertex.mp vertex with firstCorner | apexCorner | secondCorner
  · have equality := congrArg (fun value : Canonical => value.im) firstCorner
    change box.yLower = box.yUpper at equality
    exact (proper.2.ne equality).elim
  · exact apexCorner
  · have equality := congrArg (fun value : Canonical => value.re) secondCorner
    change box.xUpper = box.xLower at equality
    exact (proper.1.ne equality.symm).elim

/-- A reversed diagonal occurrence has the indicated boundary apex. -/
private theorem Refinement.reversed_upper_top_boundary_apex {original : CoordinateTriangle}
    {faces : List CoordinateTriangle} (work : Refinement original faces)
    (unique : work.StrictInteriorUnique) (box : Box) (proper : box.Proper)
    (diagonalIndex sideIndex : Fin faces.length) (apex other : Canonical)
    (diagonalCycle : CyclicFace (faces.get diagonalIndex)
      (Corners.lowerLeft box) apex (Corners.upperRight box))
    (sideCycle : CyclicFace (faces.get sideIndex)
      (Corners.upperRight box) other (Corners.upperLeft box))
    (boundary : (point apex).y = box.yUpper)
    (positive : 0 < positionDeterminant
      (displacement (point (Corners.lowerLeft box)) (point (Corners.upperRight box)))
      (displacement (point (Corners.lowerLeft box)) (point apex)))
    (sidePositive : 0 < positionDeterminant
      (displacement (point (Corners.upperRight box)) (point (Corners.upperLeft box)))
      (displacement (point (Corners.upperRight box)) (point other)))
    (diagonalNonzero : coordinateTriangleArea (faces.get diagonalIndex).first
      (faces.get diagonalIndex).second (faces.get diagonalIndex).third ≠ 0)
    (sideNonzero : coordinateTriangleArea (faces.get sideIndex).first
      (faces.get sideIndex).second (faces.get sideIndex).third ≠ 0) :
    apex = Corners.upperLeft box := by
  have rotated : 0 < positionDeterminant
      (displacement (point (Corners.upperRight box)) (point apex))
      (displacement (point (Corners.upperRight box)) (point (Corners.lowerLeft box))) := by
    have same : positionDeterminant
        (displacement (point (Corners.upperRight box)) (point apex))
        (displacement (point (Corners.upperRight box)) (point (Corners.lowerLeft box))) =
        positionDeterminant
          (displacement (point (Corners.lowerLeft box)) (point (Corners.upperRight box)))
          (displacement (point (Corners.lowerLeft box)) (point apex)) := by
      dsimp only [positionDeterminant, displacement]
      ring1
    rw [same]
    exact positive
  have common : positionDeterminant
      (displacement (point (Corners.upperRight box)) (point apex))
      (displacement (point (Corners.upperRight box)) (point (Corners.upperLeft box))) = 0 := by
    dsimp only [positionDeterminant, displacement, point, Corners.upperRight,
      Corners.upperLeft, Components.Basic.point] at boundary ⊢
    rw [boundary]
    ring1
  have toward : 0 < positionDeterminant
      (displacement (point (Corners.upperRight box)) (point (Corners.upperLeft box)))
      (displacement (point (Corners.upperRight box)) (point (Corners.lowerLeft box))) := by
    have area : positionDeterminant
        (displacement (point (Corners.upperRight box)) (point (Corners.upperLeft box)))
        (displacement (point (Corners.upperRight box)) (point (Corners.lowerLeft box))) =
        (box.xUpper - box.xLower) * (box.yUpper - box.yLower) := by
      dsimp only [positionDeterminant, displacement, point, Corners.lowerLeft,
        Corners.upperRight, Corners.upperLeft, Components.Basic.point]
      ring1
    rw [area]
    exact Arithmetic.mul_pos_direct (Arithmetic.sub_pos_direct proper.1) (Arithmetic.sub_pos_direct proper.2)
  obtain ⟨first, second, same⟩ := common_first_corner_ray
    (point (Corners.upperRight box)) (point apex) (point (Corners.lowerLeft box))
    (point (Corners.upperLeft box)) (point other) rotated sidePositive common toward
  have sameIndex := work.reversed_cyclic_strict_unique unique diagonalIndex sideIndex
    diagonalCycle sideCycle first.rotate second.rotate.rotate same diagonalNonzero sideNonzero
  have vertex : VertexAt (faces.get sideIndex) (Corners.upperLeft box) :=
    sideCycle.vertex.mpr (.inr (.inr rfl))
  rw [← sameIndex] at vertex
  rcases diagonalCycle.vertex.mp vertex with firstCorner | apexCorner | secondCorner
  · have equality := congrArg (fun value : Canonical => value.im) firstCorner
    change box.yLower = box.yUpper at equality
    exact (proper.2.ne equality).elim
  · exact apexCorner
  · have equality := congrArg (fun value : Canonical => value.re) secondCorner
    change box.xUpper = box.xLower at equality
    exact (proper.1.ne equality.symm).elim

/-- A reversed diagonal occurrence has the indicated boundary apex. -/
private theorem Refinement.reversed_lower_right_boundary_apex {original : CoordinateTriangle}
    {faces : List CoordinateTriangle} (work : Refinement original faces)
    (unique : work.StrictInteriorUnique) (box : Box) (proper : box.Proper)
    (diagonalIndex sideIndex : Fin faces.length) (apex other : Canonical)
    (diagonalCycle : CyclicFace (faces.get diagonalIndex)
      (Corners.upperRight box) apex (Corners.lowerLeft box))
    (sideCycle : CyclicFace (faces.get sideIndex)
      (Corners.lowerRight box) other (Corners.upperRight box))
    (boundary : (point apex).x = box.xUpper)
    (positive : 0 < positionDeterminant
      (displacement (point (Corners.upperRight box)) (point (Corners.lowerLeft box)))
      (displacement (point (Corners.upperRight box)) (point apex)))
    (sidePositive : 0 < positionDeterminant
      (displacement (point (Corners.upperRight box)) (point other))
      (displacement (point (Corners.upperRight box)) (point (Corners.lowerRight box))))
    (diagonalNonzero : coordinateTriangleArea (faces.get diagonalIndex).first
      (faces.get diagonalIndex).second (faces.get diagonalIndex).third ≠ 0)
    (sideNonzero : coordinateTriangleArea (faces.get sideIndex).first
      (faces.get sideIndex).second (faces.get sideIndex).third ≠ 0) :
    apex = Corners.lowerRight box := by
  have common : positionDeterminant
      (displacement (point (Corners.upperRight box)) (point (Corners.lowerRight box)))
      (displacement (point (Corners.upperRight box)) (point apex)) = 0 := by
    dsimp only [positionDeterminant, displacement, point, Corners.upperRight,
      Corners.lowerRight, Components.Basic.point] at boundary ⊢
    rw [boundary]
    ring1
  have toward : 0 < positionDeterminant
      (displacement (point (Corners.upperRight box)) (point (Corners.lowerLeft box)))
      (displacement (point (Corners.upperRight box)) (point (Corners.lowerRight box))) := by
    have area : positionDeterminant
        (displacement (point (Corners.upperRight box)) (point (Corners.lowerLeft box)))
        (displacement (point (Corners.upperRight box)) (point (Corners.lowerRight box))) =
        (box.xUpper - box.xLower) * (box.yUpper - box.yLower) := by
      dsimp only [positionDeterminant, displacement, point, Corners.lowerLeft,
        Corners.upperRight, Corners.lowerRight, Components.Basic.point]
      ring1
    rw [area]
    exact Arithmetic.mul_pos_direct (Arithmetic.sub_pos_direct proper.1) (Arithmetic.sub_pos_direct proper.2)
  obtain ⟨first, second, same⟩ := common_last_corner_ray
    (point (Corners.upperRight box)) (point (Corners.lowerLeft box)) (point apex)
    (point other) (point (Corners.lowerRight box)) positive sidePositive common toward
  have sameIndex := work.reversed_cyclic_strict_unique unique diagonalIndex sideIndex
    diagonalCycle sideCycle first.rotate.rotate second.rotate same diagonalNonzero sideNonzero
  have vertex : VertexAt (faces.get sideIndex) (Corners.lowerRight box) := sideCycle.vertex.mpr (.inl rfl)
  rw [← sameIndex] at vertex
  rcases diagonalCycle.vertex.mp vertex with firstCorner | apexCorner | secondCorner
  · have equality := congrArg (fun value : Canonical => value.im) firstCorner
    change box.yUpper = box.yLower at equality
    exact (proper.2.ne equality.symm).elim
  · exact apexCorner
  · have equality := congrArg (fun value : Canonical => value.re) secondCorner
    change box.xLower = box.xUpper at equality
    exact (proper.1.ne equality).elim

/-- A reversed diagonal occurrence has the indicated boundary apex. -/
private theorem Refinement.reversed_lower_bottom_boundary_apex {original : CoordinateTriangle}
    {faces : List CoordinateTriangle} (work : Refinement original faces)
    (unique : work.StrictInteriorUnique) (box : Box) (proper : box.Proper)
    (diagonalIndex sideIndex : Fin faces.length) (apex other : Canonical)
    (diagonalCycle : CyclicFace (faces.get diagonalIndex)
      (Corners.upperRight box) apex (Corners.lowerLeft box))
    (sideCycle : CyclicFace (faces.get sideIndex)
      (Corners.lowerLeft box) other (Corners.lowerRight box))
    (boundary : (point apex).y = box.yLower)
    (positive : 0 < positionDeterminant
      (displacement (point (Corners.upperRight box)) (point (Corners.lowerLeft box)))
      (displacement (point (Corners.upperRight box)) (point apex)))
    (sidePositive : 0 < positionDeterminant
      (displacement (point (Corners.lowerLeft box)) (point (Corners.lowerRight box)))
      (displacement (point (Corners.lowerLeft box)) (point other)))
    (diagonalNonzero : coordinateTriangleArea (faces.get diagonalIndex).first
      (faces.get diagonalIndex).second (faces.get diagonalIndex).third ≠ 0)
    (sideNonzero : coordinateTriangleArea (faces.get sideIndex).first
      (faces.get sideIndex).second (faces.get sideIndex).third ≠ 0) :
    apex = Corners.lowerRight box := by
  have rotated : 0 < positionDeterminant
      (displacement (point (Corners.lowerLeft box)) (point apex))
      (displacement (point (Corners.lowerLeft box)) (point (Corners.upperRight box))) := by
    have same : positionDeterminant
        (displacement (point (Corners.lowerLeft box)) (point apex))
        (displacement (point (Corners.lowerLeft box)) (point (Corners.upperRight box))) =
        positionDeterminant
          (displacement (point (Corners.upperRight box)) (point (Corners.lowerLeft box)))
          (displacement (point (Corners.upperRight box)) (point apex)) := by
      dsimp only [positionDeterminant, displacement]
      ring1
    rw [same]
    exact positive
  have common : positionDeterminant
      (displacement (point (Corners.lowerLeft box)) (point apex))
      (displacement (point (Corners.lowerLeft box)) (point (Corners.lowerRight box))) = 0 := by
    dsimp only [positionDeterminant, displacement, point, Corners.lowerLeft,
      Corners.lowerRight, Components.Basic.point] at boundary ⊢
    rw [boundary]
    ring1
  have toward : 0 < positionDeterminant
      (displacement (point (Corners.lowerLeft box)) (point (Corners.lowerRight box)))
      (displacement (point (Corners.lowerLeft box)) (point (Corners.upperRight box))) := by
    have area : positionDeterminant
        (displacement (point (Corners.lowerLeft box)) (point (Corners.lowerRight box)))
        (displacement (point (Corners.lowerLeft box)) (point (Corners.upperRight box))) =
        (box.xUpper - box.xLower) * (box.yUpper - box.yLower) := by
      dsimp only [positionDeterminant, displacement, point, Corners.lowerLeft,
        Corners.upperRight, Corners.lowerRight, Components.Basic.point]
      ring1
    rw [area]
    exact Arithmetic.mul_pos_direct (Arithmetic.sub_pos_direct proper.1) (Arithmetic.sub_pos_direct proper.2)
  obtain ⟨first, second, same⟩ := common_first_corner_ray
    (point (Corners.lowerLeft box)) (point apex) (point (Corners.upperRight box))
    (point (Corners.lowerRight box)) (point other) rotated sidePositive common toward
  have sameIndex := work.reversed_cyclic_strict_unique unique diagonalIndex sideIndex
    diagonalCycle sideCycle first.rotate second.rotate.rotate same diagonalNonzero sideNonzero
  have vertex : VertexAt (faces.get sideIndex) (Corners.lowerRight box) := sideCycle.vertex.mpr (.inr (.inr rfl))
  rw [← sameIndex] at vertex
  rcases diagonalCycle.vertex.mp vertex with firstCorner | apexCorner | secondCorner
  · have equality := congrArg (fun value : Canonical => value.im) firstCorner
    change box.yUpper = box.yLower at equality
    exact (proper.2.ne equality.symm).elim
  · exact apexCorner
  · have equality := congrArg (fun value : Canonical => value.re) secondCorner
    change box.xLower = box.xUpper at equality
    exact (proper.1.ne equality).elim

/-- A reversed diagonal occurrence cannot extend beyond this full box side. -/
private theorem Refinement.reversed_lower_right_outside_impossible {original : CoordinateTriangle}
    {faces : List CoordinateTriangle} (work : Refinement original faces)
    (unique : work.StrictInteriorUnique) (box : Box) (proper : box.Proper)
    (diagonalIndex sideIndex : Fin faces.length) (apex other : Canonical)
    (diagonalCycle : CyclicFace (faces.get diagonalIndex)
      (Corners.upperRight box) apex (Corners.lowerLeft box))
    (sideCycle : CyclicFace (faces.get sideIndex)
      (Corners.lowerRight box) other (Corners.upperRight box))
    (outside : box.xUpper < (point apex).x)
    (positive : 0 < positionDeterminant
      (displacement (point (Corners.upperRight box)) (point (Corners.lowerLeft box)))
      (displacement (point (Corners.upperRight box)) (point apex)))
    (diagonalNonzero : coordinateTriangleArea (faces.get diagonalIndex).first
      (faces.get diagonalIndex).second (faces.get diagonalIndex).third ≠ 0)
    (sideNonzero : coordinateTriangleArea (faces.get sideIndex).first
      (faces.get sideIndex).second (faces.get sideIndex).third ≠ 0) : False := by
  have gates : 0 < positionDeterminant
      (displacement (point (Corners.upperRight box)) (point (Corners.lowerLeft box)))
      (displacement (point (Corners.upperRight box)) (point (Corners.lowerRight box))) ∧
      0 < positionDeterminant
        (displacement (point (Corners.upperRight box)) (point (Corners.lowerRight box)))
        (displacement (point (Corners.upperRight box)) (point apex)) := by
    constructor
    · have area : positionDeterminant
          (displacement (point (Corners.upperRight box)) (point (Corners.lowerLeft box)))
          (displacement (point (Corners.upperRight box)) (point (Corners.lowerRight box))) =
          (box.xUpper - box.xLower) * (box.yUpper - box.yLower) := by
        dsimp only [positionDeterminant, displacement, point, Corners.lowerLeft,
          Corners.upperRight, Corners.lowerRight, Components.Basic.point]
        ring1
      rw [area]
      exact Arithmetic.mul_pos_direct (Arithmetic.sub_pos_direct proper.1) (Arithmetic.sub_pos_direct proper.2)
    · have area : positionDeterminant
          (displacement (point (Corners.upperRight box)) (point (Corners.lowerRight box)))
          (displacement (point (Corners.upperRight box)) (point apex)) =
          (box.yUpper - box.yLower) * ((point apex).x - box.xUpper) := by
        dsimp only [positionDeterminant, displacement, point, Corners.upperRight,
          Corners.lowerRight, Components.Basic.point]
        ring1
      rw [area]
      exact Arithmetic.mul_pos_direct (Arithmetic.sub_pos_direct proper.2) (Arithmetic.sub_pos_direct outside)
  have same := work.reversed_corner_ray_edge_unique unique diagonalIndex sideIndex
    (Corners.upperRight box) (Corners.lowerLeft box) apex (Corners.lowerRight box) other
    diagonalCycle.rotate.rotate (.inr sideCycle) positive gates diagonalNonzero sideNonzero
  have vertex : VertexAt (faces.get sideIndex) (Corners.lowerRight box) := sideCycle.vertex.mpr (.inl rfl)
  rw [same] at vertex
  rcases diagonalCycle.vertex.mp vertex with first | third | second
  · have equality := congrArg (fun value : Canonical => value.im) first
    change box.yUpper = box.yLower at equality
    exact proper.2.ne equality.symm
  · have equality := congrArg (fun value : Canonical => value.re) third
    change apex.re = box.xUpper at equality
    exact outside.ne equality.symm
  · have equality := congrArg (fun value : Canonical => value.re) second
    change box.xLower = box.xUpper at equality
    exact proper.1.ne equality

/-- A reversed diagonal occurrence cannot extend beyond this full box side. -/
private theorem Refinement.reversed_lower_bottom_outside_impossible {original : CoordinateTriangle}
    {faces : List CoordinateTriangle} (work : Refinement original faces)
    (unique : work.StrictInteriorUnique) (box : Box) (proper : box.Proper)
    (diagonalIndex sideIndex : Fin faces.length) (apex other : Canonical)
    (diagonalCycle : CyclicFace (faces.get diagonalIndex)
      (Corners.upperRight box) apex (Corners.lowerLeft box))
    (sideCycle : CyclicFace (faces.get sideIndex)
      (Corners.lowerLeft box) other (Corners.lowerRight box))
    (outside : (point apex).y < box.yLower)
    (positive : 0 < positionDeterminant
      (displacement (point (Corners.upperRight box)) (point (Corners.lowerLeft box)))
      (displacement (point (Corners.upperRight box)) (point apex)))
    (diagonalNonzero : coordinateTriangleArea (faces.get diagonalIndex).first
      (faces.get diagonalIndex).second (faces.get diagonalIndex).third ≠ 0)
    (sideNonzero : coordinateTriangleArea (faces.get sideIndex).first
      (faces.get sideIndex).second (faces.get sideIndex).third ≠ 0) : False := by
  have rotated : 0 < positionDeterminant
      (displacement (point (Corners.lowerLeft box)) (point apex))
      (displacement (point (Corners.lowerLeft box)) (point (Corners.upperRight box))) := by
    have same : positionDeterminant
        (displacement (point (Corners.lowerLeft box)) (point apex))
        (displacement (point (Corners.lowerLeft box)) (point (Corners.upperRight box))) =
        positionDeterminant
          (displacement (point (Corners.upperRight box)) (point (Corners.lowerLeft box)))
          (displacement (point (Corners.upperRight box)) (point apex)) := by
      dsimp only [positionDeterminant, displacement]
      ring1
    rw [same]
    exact positive
  have gates : 0 < positionDeterminant
      (displacement (point (Corners.lowerLeft box)) (point apex))
      (displacement (point (Corners.lowerLeft box)) (point (Corners.lowerRight box))) ∧
      0 < positionDeterminant
        (displacement (point (Corners.lowerLeft box)) (point (Corners.lowerRight box)))
        (displacement (point (Corners.lowerLeft box)) (point (Corners.upperRight box))) := by
    constructor
    · have area : positionDeterminant
          (displacement (point (Corners.lowerLeft box)) (point apex))
          (displacement (point (Corners.lowerLeft box)) (point (Corners.lowerRight box))) =
          (box.xUpper - box.xLower) * (box.yLower - (point apex).y) := by
        dsimp only [positionDeterminant, displacement, point, Corners.lowerLeft,
          Corners.lowerRight, Components.Basic.point]
        ring1
      rw [area]
      exact Arithmetic.mul_pos_direct (Arithmetic.sub_pos_direct proper.1) (Arithmetic.sub_pos_direct outside)
    · have area : positionDeterminant
          (displacement (point (Corners.lowerLeft box)) (point (Corners.lowerRight box)))
          (displacement (point (Corners.lowerLeft box)) (point (Corners.upperRight box))) =
          (box.xUpper - box.xLower) * (box.yUpper - box.yLower) := by
        dsimp only [positionDeterminant, displacement, point, Corners.lowerLeft,
          Corners.upperRight, Corners.lowerRight, Components.Basic.point]
        ring1
      rw [area]
      exact Arithmetic.mul_pos_direct (Arithmetic.sub_pos_direct proper.1) (Arithmetic.sub_pos_direct proper.2)
  have same := work.reversed_corner_ray_edge_unique unique diagonalIndex sideIndex
    (Corners.lowerLeft box) apex (Corners.upperRight box) (Corners.lowerRight box) other
    diagonalCycle.rotate (.inl sideCycle) rotated gates diagonalNonzero sideNonzero
  have vertex : VertexAt (faces.get sideIndex) (Corners.lowerRight box) := sideCycle.vertex.mpr (.inr (.inr rfl))
  rw [same] at vertex
  rcases diagonalCycle.vertex.mp vertex with first | third | second
  · have equality := congrArg (fun value : Canonical => value.im) first
    change box.yUpper = box.yLower at equality
    exact proper.2.ne equality.symm
  · have equality := congrArg (fun value : Canonical => value.im) third
    change apex.im = box.yLower at equality
    exact outside.ne equality
  · have equality := congrArg (fun value : Canonical => value.re) second
    change box.xLower = box.xUpper at equality
    exact proper.1.ne equality

/-- A reversed outside diagonal and full left side share their occurrence index. -/
private theorem Refinement.reversed_upper_left_outside_unique {original : CoordinateTriangle}
    {faces : List CoordinateTriangle} (work : Refinement original faces)
    (unique : work.StrictInteriorUnique) (box : Box) (proper : box.Proper)
    (diagonalIndex sideIndex : Fin faces.length) (apex other : Canonical)
    (diagonalCycle : CyclicFace (faces.get diagonalIndex)
      (Corners.lowerLeft box) apex (Corners.upperRight box))
    (sideCycle : CyclicFace (faces.get sideIndex)
      (Corners.upperLeft box) other (Corners.lowerLeft box))
    (outside : (point apex).x < box.xLower)
    (positive : 0 < positionDeterminant
      (displacement (point (Corners.lowerLeft box)) (point (Corners.upperRight box)))
      (displacement (point (Corners.lowerLeft box)) (point apex)))
    (diagonalNonzero : coordinateTriangleArea (faces.get diagonalIndex).first
      (faces.get diagonalIndex).second (faces.get diagonalIndex).third ≠ 0)
    (sideNonzero : coordinateTriangleArea (faces.get sideIndex).first
      (faces.get sideIndex).second (faces.get sideIndex).third ≠ 0) :
    sideIndex = diagonalIndex := by
  obtain ⟨time, inside, timePositive, timeUpper, reading⟩ :=
    upper_left_outside_ray box proper (point apex) outside positive
  obtain ⟨strict, strictReading⟩ := diagonalCycle.fromStrictInterior (swapLast inside.rotate.rotate)
  have member : LiesOnTriangle inside.point (point (Corners.upperLeft box))
      (point other) (point (Corners.lowerLeft box)) := by
    apply LiesOnTriangle.ofWeights _ _ _ _ time 0 (1 - time)
      timePositive.le (by decide) (Arithmetic.sub_nonneg_direct timeUpper) (by ring1)
    rw [reading]
    apply Point.ext <;> dsimp only [Affine.affineCombinationThree, Affine.affineCombination] <;> ring1
  have closed := (sideCycle.cover inside.point).mpr member
  exact work.closed_strict_unique unique sideIndex diagonalIndex inside.point closed strict
    (strictReading.trans (swapLast_point inside.rotate.rotate)) sideNonzero diagonalNonzero

/-- A reversed diagonal cannot extend left of its full box side. -/
private theorem Refinement.reversed_upper_left_outside_impossible {original : CoordinateTriangle}
    {faces : List CoordinateTriangle} (work : Refinement original faces)
    (unique : work.StrictInteriorUnique) (box : Box) (proper : box.Proper)
    (diagonalIndex sideIndex : Fin faces.length) (apex other : Canonical)
    (diagonalCycle : CyclicFace (faces.get diagonalIndex)
      (Corners.lowerLeft box) apex (Corners.upperRight box))
    (sideCycle : CyclicFace (faces.get sideIndex)
      (Corners.upperLeft box) other (Corners.lowerLeft box))
    (outside : (point apex).x < box.xLower)
    (positive : 0 < positionDeterminant
      (displacement (point (Corners.lowerLeft box)) (point (Corners.upperRight box)))
      (displacement (point (Corners.lowerLeft box)) (point apex)))
    (diagonalNonzero : coordinateTriangleArea (faces.get diagonalIndex).first
      (faces.get diagonalIndex).second (faces.get diagonalIndex).third ≠ 0)
    (sideNonzero : coordinateTriangleArea (faces.get sideIndex).first
      (faces.get sideIndex).second (faces.get sideIndex).third ≠ 0) : False := by
  have same := work.reversed_upper_left_outside_unique unique box proper diagonalIndex sideIndex apex other
    diagonalCycle sideCycle outside positive diagonalNonzero sideNonzero
  have vertex : VertexAt (faces.get sideIndex) (Corners.upperLeft box) :=
    sideCycle.vertex.mpr (.inl rfl)
  rw [same] at vertex
  rcases diagonalCycle.vertex.mp vertex with first | third | second
  · have equality := congrArg (fun value : Canonical => value.im) first
    change box.yLower = box.yUpper at equality
    exact proper.2.ne equality
  · have equality := congrArg (fun value : Canonical => value.re) third
    change apex.re = box.xLower at equality
    exact outside.ne equality
  · have equality := congrArg (fun value : Canonical => value.re) second
    change box.xUpper = box.xLower at equality
    exact proper.1.ne equality.symm

/-- A reversed diagonal cannot extend above its full box side. -/
private theorem Refinement.reversed_upper_top_outside_impossible {original : CoordinateTriangle}
    {faces : List CoordinateTriangle} (work : Refinement original faces)
    (unique : work.StrictInteriorUnique) (box : Box) (proper : box.Proper)
    (diagonalIndex sideIndex : Fin faces.length) (apex other : Canonical)
    (diagonalCycle : CyclicFace (faces.get diagonalIndex)
      (Corners.lowerLeft box) apex (Corners.upperRight box))
    (sideCycle : CyclicFace (faces.get sideIndex)
      (Corners.upperRight box) other (Corners.upperLeft box))
    (outside : box.yUpper < (point apex).y)
    (positive : 0 < positionDeterminant
      (displacement (point (Corners.lowerLeft box)) (point (Corners.upperRight box)))
      (displacement (point (Corners.lowerLeft box)) (point apex)))
    (diagonalNonzero : coordinateTriangleArea (faces.get diagonalIndex).first
      (faces.get diagonalIndex).second (faces.get diagonalIndex).third ≠ 0)
    (sideNonzero : coordinateTriangleArea (faces.get sideIndex).first
      (faces.get sideIndex).second (faces.get sideIndex).third ≠ 0) : False := by
  have rotated : 0 < positionDeterminant
      (displacement (point (Corners.upperRight box)) (point apex))
      (displacement (point (Corners.upperRight box)) (point (Corners.lowerLeft box))) := by
    have same : positionDeterminant
        (displacement (point (Corners.upperRight box)) (point apex))
        (displacement (point (Corners.upperRight box)) (point (Corners.lowerLeft box))) =
        positionDeterminant
          (displacement (point (Corners.lowerLeft box)) (point (Corners.upperRight box)))
          (displacement (point (Corners.lowerLeft box)) (point apex)) := by
      dsimp only [positionDeterminant, displacement]
      ring1
    rw [same]
    exact positive
  have gates : 0 < positionDeterminant
      (displacement (point (Corners.upperRight box)) (point apex))
      (displacement (point (Corners.upperRight box)) (point (Corners.upperLeft box))) ∧
      0 < positionDeterminant
        (displacement (point (Corners.upperRight box)) (point (Corners.upperLeft box)))
        (displacement (point (Corners.upperRight box)) (point (Corners.lowerLeft box))) := by
    constructor
    · have area : positionDeterminant
          (displacement (point (Corners.upperRight box)) (point apex))
          (displacement (point (Corners.upperRight box)) (point (Corners.upperLeft box))) =
          (box.xUpper - box.xLower) * ((point apex).y - box.yUpper) := by
        dsimp only [positionDeterminant, displacement, point, Corners.upperRight,
          Corners.upperLeft, Components.Basic.point]
        ring1
      rw [area]
      exact Arithmetic.mul_pos_direct (Arithmetic.sub_pos_direct proper.1) (Arithmetic.sub_pos_direct outside)
    · have area : positionDeterminant
          (displacement (point (Corners.upperRight box)) (point (Corners.upperLeft box)))
          (displacement (point (Corners.upperRight box)) (point (Corners.lowerLeft box))) =
          (box.xUpper - box.xLower) * (box.yUpper - box.yLower) := by
        dsimp only [positionDeterminant, displacement, point, Corners.lowerLeft,
          Corners.upperRight, Corners.upperLeft, Components.Basic.point]
        ring1
      rw [area]
      exact Arithmetic.mul_pos_direct (Arithmetic.sub_pos_direct proper.1) (Arithmetic.sub_pos_direct proper.2)
  have same := work.reversed_corner_ray_edge_unique unique diagonalIndex sideIndex
    (Corners.upperRight box) apex (Corners.lowerLeft box) (Corners.upperLeft box) other
    diagonalCycle.rotate (.inl sideCycle) rotated gates diagonalNonzero sideNonzero
  have vertex : VertexAt (faces.get sideIndex) (Corners.upperLeft box) :=
    sideCycle.vertex.mpr (.inr (.inr rfl))
  rw [same] at vertex
  rcases diagonalCycle.vertex.mp vertex with first | third | second
  · have equality := congrArg (fun value : Canonical => value.im) first
    change box.yLower = box.yUpper at equality
    exact proper.2.ne equality
  · have equality := congrArg (fun value : Canonical => value.im) third
    change apex.im = box.yUpper at equality
    exact outside.ne equality.symm
  · have equality := congrArg (fun value : Canonical => value.re) second
    change box.xUpper = box.xLower at equality
    exact proper.1.ne equality.symm

/-- A reversed diagonal apex without a strict interior vertex is its box corner. -/
private theorem Refinement.reversed_upper_diagonal_apex {original : CoordinateTriangle}
    {faces : List CoordinateTriangle} (work : Refinement original faces)
    (unique : work.StrictInteriorUnique) (box : Box) (proper : box.Proper)
    (noInterior : ∀ (index : Fin faces.length) (vertex : Canonical),
      VertexAt (faces.get index) vertex → ¬ box.StrictContains vertex)
    (diagonalIndex leftIndex topIndex : Fin faces.length) (apex leftOther topOther : Canonical)
    (diagonalCycle : CyclicFace (faces.get diagonalIndex)
      (Corners.lowerLeft box) apex (Corners.upperRight box))
    (leftCycle : CyclicFace (faces.get leftIndex)
      (Corners.upperLeft box) leftOther (Corners.lowerLeft box))
    (topCycle : CyclicFace (faces.get topIndex)
      (Corners.upperRight box) topOther (Corners.upperLeft box))
    (positive : 0 < positionDeterminant
      (displacement (point (Corners.lowerLeft box)) (point (Corners.upperRight box)))
      (displacement (point (Corners.lowerLeft box)) (point apex)))
    (leftPositive : 0 < positionDeterminant
      (displacement (point (Corners.lowerLeft box)) (point leftOther))
      (displacement (point (Corners.lowerLeft box)) (point (Corners.upperLeft box))))
    (topPositive : 0 < positionDeterminant
      (displacement (point (Corners.upperRight box)) (point (Corners.upperLeft box)))
      (displacement (point (Corners.upperRight box)) (point topOther)))
    (diagonalNonzero : coordinateTriangleArea (faces.get diagonalIndex).first
      (faces.get diagonalIndex).second (faces.get diagonalIndex).third ≠ 0)
    (leftNonzero : coordinateTriangleArea (faces.get leftIndex).first
      (faces.get leftIndex).second (faces.get leftIndex).third ≠ 0)
    (topNonzero : coordinateTriangleArea (faces.get topIndex).first
      (faces.get topIndex).second (faces.get topIndex).third ≠ 0) :
    apex = Corners.upperLeft box := by
  have left : box.xLower ≤ (point apex).x := Arithmetic.le_of_not_gt_direct (fun outside =>
    work.reversed_upper_left_outside_impossible unique box proper diagonalIndex leftIndex apex leftOther
      diagonalCycle leftCycle outside positive diagonalNonzero leftNonzero)
  have top : (point apex).y ≤ box.yUpper := Arithmetic.le_of_not_gt_direct (fun outside =>
    work.reversed_upper_top_outside_impossible unique box proper diagonalIndex topIndex apex topOther
      diagonalCycle topCycle outside positive diagonalNonzero topNonzero)
  have bounds := upper_diagonal_remaining_bounds box proper (point apex) left top positive
  have noInside := noInterior diagonalIndex apex (diagonalCycle.vertex.mpr (.inr (.inl rfl)))
  by_cases leftBoundary : (point apex).x = box.xLower
  · exact work.reversed_upper_left_boundary_apex unique box proper diagonalIndex leftIndex apex leftOther
      diagonalCycle leftCycle leftBoundary positive leftPositive diagonalNonzero leftNonzero
  · by_cases topBoundary : (point apex).y = box.yUpper
    · exact work.reversed_upper_top_boundary_apex unique box proper diagonalIndex topIndex apex topOther
        diagonalCycle topCycle topBoundary positive topPositive diagonalNonzero topNonzero
    · have leftStrict : box.xLower < (point apex).x := lt_of_le_of_ne left (Ne.symm leftBoundary)
      have topStrict : (point apex).y < box.yUpper := lt_of_le_of_ne top topBoundary
      apply (noInside ?_).elim
      exact ⟨leftStrict, bounds.1, bounds.2, topStrict⟩

/-- A reversed diagonal apex without a strict interior vertex is its box corner. -/
private theorem Refinement.reversed_lower_diagonal_apex {original : CoordinateTriangle}
    {faces : List CoordinateTriangle} (work : Refinement original faces)
    (unique : work.StrictInteriorUnique) (box : Box) (proper : box.Proper)
    (noInterior : ∀ (index : Fin faces.length) (vertex : Canonical),
      VertexAt (faces.get index) vertex → ¬ box.StrictContains vertex)
    (diagonalIndex rightIndex bottomIndex : Fin faces.length) (apex rightOther bottomOther : Canonical)
    (diagonalCycle : CyclicFace (faces.get diagonalIndex)
      (Corners.upperRight box) apex (Corners.lowerLeft box))
    (rightCycle : CyclicFace (faces.get rightIndex)
      (Corners.lowerRight box) rightOther (Corners.upperRight box))
    (bottomCycle : CyclicFace (faces.get bottomIndex)
      (Corners.lowerLeft box) bottomOther (Corners.lowerRight box))
    (positive : 0 < positionDeterminant
      (displacement (point (Corners.upperRight box)) (point (Corners.lowerLeft box)))
      (displacement (point (Corners.upperRight box)) (point apex)))
    (rightPositive : 0 < positionDeterminant
      (displacement (point (Corners.upperRight box)) (point rightOther))
      (displacement (point (Corners.upperRight box)) (point (Corners.lowerRight box))))
    (bottomPositive : 0 < positionDeterminant
      (displacement (point (Corners.lowerLeft box)) (point (Corners.lowerRight box)))
      (displacement (point (Corners.lowerLeft box)) (point bottomOther)))
    (diagonalNonzero : coordinateTriangleArea (faces.get diagonalIndex).first
      (faces.get diagonalIndex).second (faces.get diagonalIndex).third ≠ 0)
    (rightNonzero : coordinateTriangleArea (faces.get rightIndex).first
      (faces.get rightIndex).second (faces.get rightIndex).third ≠ 0)
    (bottomNonzero : coordinateTriangleArea (faces.get bottomIndex).first
      (faces.get bottomIndex).second (faces.get bottomIndex).third ≠ 0) :
    apex = Corners.lowerRight box := by
  have right : (point apex).x ≤ box.xUpper := Arithmetic.le_of_not_gt_direct (fun outside =>
    work.reversed_lower_right_outside_impossible unique box proper diagonalIndex rightIndex apex rightOther
      diagonalCycle rightCycle outside positive diagonalNonzero rightNonzero)
  have bottom : box.yLower ≤ (point apex).y := Arithmetic.le_of_not_gt_direct (fun outside =>
    work.reversed_lower_bottom_outside_impossible unique box proper diagonalIndex bottomIndex apex bottomOther
      diagonalCycle bottomCycle outside positive diagonalNonzero bottomNonzero)
  have bounds := lower_diagonal_remaining_bounds box proper (point apex) right bottom positive
  have noInside := noInterior diagonalIndex apex (diagonalCycle.vertex.mpr (.inr (.inl rfl)))
  by_cases rightBoundary : (point apex).x = box.xUpper
  · exact work.reversed_lower_right_boundary_apex unique box proper diagonalIndex rightIndex apex rightOther
      diagonalCycle rightCycle rightBoundary positive rightPositive diagonalNonzero rightNonzero
  · by_cases bottomBoundary : (point apex).y = box.yLower
    · exact work.reversed_lower_bottom_boundary_apex unique box proper diagonalIndex bottomIndex apex bottomOther
        diagonalCycle bottomCycle bottomBoundary positive bottomPositive diagonalNonzero bottomNonzero
    · have rightStrict : (point apex).x < box.xUpper := lt_of_le_of_ne right rightBoundary
      have bottomStrict : box.yLower < (point apex).y := lt_of_le_of_ne bottom (Ne.symm bottomBoundary)
      apply (noInside ?_).elim
      exact ⟨bounds.1, rightStrict, bottomStrict, bounds.2⟩

/-- Reversed cyclic presentations transfer a positive geometric determinant. -/
private theorem Refinement.reversed_cyclic_positive_of_positive {original : CoordinateTriangle}
    {faces : List CoordinateTriangle} (work : Refinement original faces)
    (sourceIndex targetIndex : Fin faces.length) {a b c d e f : Canonical}
    (sourceCycle : CyclicFace (faces.get sourceIndex) a c b)
    (targetCycle : CyclicFace (faces.get targetIndex) d f e)
    (sourcePositive : 0 < positionDeterminant (displacement (point a) (point b))
      (displacement (point a) (point c)))
    (targetNonzero : coordinateTriangleArea (faces.get targetIndex).first
      (faces.get targetIndex).second (faces.get targetIndex).third ≠ 0) :
    0 < positionDeterminant (displacement (point d) (point e)) (displacement (point d) (point f)) := by
  have sourceNegative : positionDeterminant (displacement (point a) (point c))
      (displacement (point a) (point b)) < 0 := by
    calc
      _ = 0 - positionDeterminant (displacement (point a) (point b))
        (displacement (point a) (point c)) := by dsimp only [positionDeterminant]; ring1
      _ < 0 := Arithmetic.sub_neg_direct sourcePositive
  have targetNegative := work.cyclic_negative_of_negative sourceIndex targetIndex
    sourceCycle targetCycle sourceNegative targetNonzero
  apply Arithmetic.lt_of_sub_neg_direct
  calc
    0 - positionDeterminant (displacement (point d) (point e)) (displacement (point d) (point f)) =
        positionDeterminant (displacement (point d) (point f)) (displacement (point d) (point e)) := by
          dsimp only [positionDeterminant]; ring1
    _ < 0 := targetNegative

/-- Reversed incidences identify the indicated original half. -/
private theorem Refinement.reversed_upper_half_of_incidences {original : CoordinateTriangle}
    {faces : List CoordinateTriangle} (work : Refinement original faces)
    (unique : work.StrictInteriorUnique) (box : Box) (proper : box.Proper)
    (noInterior : ∀ (index : Fin faces.length) (vertex : Canonical),
      VertexAt (faces.get index) vertex → ¬ box.StrictContains vertex)
    (diagonalIndex leftIndex topIndex : Fin faces.length) (apex leftOther topOther : Canonical)
    (diagonalCycle : CyclicFace (faces.get diagonalIndex)
      (Corners.lowerLeft box) apex (Corners.upperRight box))
    (leftCycle : CyclicFace (faces.get leftIndex)
      (Corners.upperLeft box) leftOther (Corners.lowerLeft box))
    (topCycle : CyclicFace (faces.get topIndex)
      (Corners.upperRight box) topOther (Corners.upperLeft box))
    (leftPositive : 0 < positionDeterminant
      (displacement (point (Corners.lowerLeft box)) (point leftOther))
      (displacement (point (Corners.lowerLeft box)) (point (Corners.upperLeft box))))
    (topPositive : 0 < positionDeterminant
      (displacement (point (Corners.upperRight box)) (point (Corners.upperLeft box)))
      (displacement (point (Corners.upperRight box)) (point topOther)))
    (diagonalNonzero : coordinateTriangleArea (faces.get diagonalIndex).first
      (faces.get diagonalIndex).second (faces.get diagonalIndex).third ≠ 0)
    (leftNonzero : coordinateTriangleArea (faces.get leftIndex).first
      (faces.get leftIndex).second (faces.get leftIndex).third ≠ 0)
    (topNonzero : coordinateTriangleArea (faces.get topIndex).first
      (faces.get topIndex).second (faces.get topIndex).third ≠ 0) :
    apex = Corners.upperLeft box ∧ CyclicFace (faces.get diagonalIndex)
      (Corners.lowerLeft box) (Corners.upperLeft box) (Corners.upperRight box) := by
  have positive := work.reversed_cyclic_positive_of_positive topIndex diagonalIndex topCycle diagonalCycle
    topPositive diagonalNonzero
  have apexCorner := work.reversed_upper_diagonal_apex unique box proper noInterior
    diagonalIndex leftIndex topIndex apex leftOther topOther diagonalCycle leftCycle topCycle
    positive leftPositive topPositive diagonalNonzero leftNonzero topNonzero
  exact ⟨apexCorner, apexCorner ▸ diagonalCycle⟩

/-- Reversed incidences identify the indicated original half. -/
private theorem Refinement.reversed_lower_half_of_incidences {original : CoordinateTriangle}
    {faces : List CoordinateTriangle} (work : Refinement original faces)
    (unique : work.StrictInteriorUnique) (box : Box) (proper : box.Proper)
    (noInterior : ∀ (index : Fin faces.length) (vertex : Canonical),
      VertexAt (faces.get index) vertex → ¬ box.StrictContains vertex)
    (diagonalIndex rightIndex bottomIndex : Fin faces.length) (apex rightOther bottomOther : Canonical)
    (diagonalCycle : CyclicFace (faces.get diagonalIndex)
      (Corners.upperRight box) apex (Corners.lowerLeft box))
    (rightCycle : CyclicFace (faces.get rightIndex)
      (Corners.lowerRight box) rightOther (Corners.upperRight box))
    (bottomCycle : CyclicFace (faces.get bottomIndex)
      (Corners.lowerLeft box) bottomOther (Corners.lowerRight box))
    (rightPositive : 0 < positionDeterminant
      (displacement (point (Corners.upperRight box)) (point rightOther))
      (displacement (point (Corners.upperRight box)) (point (Corners.lowerRight box))))
    (bottomPositive : 0 < positionDeterminant
      (displacement (point (Corners.lowerLeft box)) (point (Corners.lowerRight box)))
      (displacement (point (Corners.lowerLeft box)) (point bottomOther)))
    (diagonalNonzero : coordinateTriangleArea (faces.get diagonalIndex).first
      (faces.get diagonalIndex).second (faces.get diagonalIndex).third ≠ 0)
    (rightNonzero : coordinateTriangleArea (faces.get rightIndex).first
      (faces.get rightIndex).second (faces.get rightIndex).third ≠ 0)
    (bottomNonzero : coordinateTriangleArea (faces.get bottomIndex).first
      (faces.get bottomIndex).second (faces.get bottomIndex).third ≠ 0) :
    apex = Corners.lowerRight box ∧ CyclicFace (faces.get diagonalIndex)
      (Corners.upperRight box) (Corners.lowerRight box) (Corners.lowerLeft box) := by
  have positive := work.reversed_cyclic_positive_of_positive bottomIndex diagonalIndex bottomCycle diagonalCycle
    bottomPositive diagonalNonzero
  have apexCorner := work.reversed_lower_diagonal_apex unique box proper noInterior
    diagonalIndex rightIndex bottomIndex apex rightOther bottomOther diagonalCycle rightCycle bottomCycle
    positive rightPositive bottomPositive diagonalNonzero rightNonzero bottomNonzero
  exact ⟨apexCorner, apexCorner ▸ diagonalCycle⟩

/-- Actual reversed diagonal and full-side incidences identify both original box halves.

The two distinct nonzero diagonal occurrences, four inward full-side
occurrences and their geometric determinant signs belong to the same
strictly unique refinement, whose actual vertices avoid the box interior.
The original indices and reversed cyclic presentations are retained; no
recovery run or side incidence is constructed by this theorem.
-/
theorem Refinement.negative_halves_of_incidences {original : CoordinateTriangle}
    {faces : List CoordinateTriangle} (work : Refinement original faces)
    (unique : work.StrictInteriorUnique) (box : Box) (proper : box.Proper)
    (noInterior : ∀ (index : Fin faces.length) (vertex : Canonical),
      VertexAt (faces.get index) vertex → ¬ box.StrictContains vertex)
    (upperIndex lowerIndex leftIndex topIndex rightIndex bottomIndex : Fin faces.length)
    (distinct : upperIndex ≠ lowerIndex) (upperApex lowerApex leftOther topOther rightOther bottomOther : Canonical)
    (upperCycle : CyclicFace (faces.get upperIndex)
      (Corners.lowerLeft box) upperApex (Corners.upperRight box))
    (lowerCycle : CyclicFace (faces.get lowerIndex)
      (Corners.upperRight box) lowerApex (Corners.lowerLeft box))
    (leftCycle : CyclicFace (faces.get leftIndex)
      (Corners.upperLeft box) leftOther (Corners.lowerLeft box))
    (topCycle : CyclicFace (faces.get topIndex)
      (Corners.upperRight box) topOther (Corners.upperLeft box))
    (rightCycle : CyclicFace (faces.get rightIndex)
      (Corners.lowerRight box) rightOther (Corners.upperRight box))
    (bottomCycle : CyclicFace (faces.get bottomIndex)
      (Corners.lowerLeft box) bottomOther (Corners.lowerRight box))
    (leftPositive : 0 < positionDeterminant
      (displacement (point (Corners.lowerLeft box)) (point leftOther))
      (displacement (point (Corners.lowerLeft box)) (point (Corners.upperLeft box))))
    (topPositive : 0 < positionDeterminant
      (displacement (point (Corners.upperRight box)) (point (Corners.upperLeft box)))
      (displacement (point (Corners.upperRight box)) (point topOther)))
    (rightPositive : 0 < positionDeterminant
      (displacement (point (Corners.upperRight box)) (point rightOther))
      (displacement (point (Corners.upperRight box)) (point (Corners.lowerRight box))))
    (bottomPositive : 0 < positionDeterminant
      (displacement (point (Corners.lowerLeft box)) (point (Corners.lowerRight box)))
      (displacement (point (Corners.lowerLeft box)) (point bottomOther)))
    (upperNonzero : coordinateTriangleArea (faces.get upperIndex).first
      (faces.get upperIndex).second (faces.get upperIndex).third ≠ 0)
    (lowerNonzero : coordinateTriangleArea (faces.get lowerIndex).first
      (faces.get lowerIndex).second (faces.get lowerIndex).third ≠ 0)
    (leftNonzero : coordinateTriangleArea (faces.get leftIndex).first
      (faces.get leftIndex).second (faces.get leftIndex).third ≠ 0)
    (topNonzero : coordinateTriangleArea (faces.get topIndex).first
      (faces.get topIndex).second (faces.get topIndex).third ≠ 0)
    (rightNonzero : coordinateTriangleArea (faces.get rightIndex).first
      (faces.get rightIndex).second (faces.get rightIndex).third ≠ 0)
    (bottomNonzero : coordinateTriangleArea (faces.get bottomIndex).first
      (faces.get bottomIndex).second (faces.get bottomIndex).third ≠ 0) :
    upperApex = Corners.upperLeft box ∧ lowerApex = Corners.lowerRight box ∧
      CyclicFace (faces.get upperIndex)
        (Corners.lowerLeft box) (Corners.upperLeft box) (Corners.upperRight box) ∧
      CyclicFace (faces.get lowerIndex)
        (Corners.lowerLeft box) (Corners.upperRight box) (Corners.lowerRight box) ∧
      upperIndex ≠ lowerIndex := by
  have upper := work.reversed_upper_half_of_incidences unique box proper noInterior upperIndex leftIndex topIndex
    upperApex leftOther topOther upperCycle leftCycle topCycle leftPositive topPositive
    upperNonzero leftNonzero topNonzero
  have lower := work.reversed_lower_half_of_incidences unique box proper noInterior lowerIndex rightIndex bottomIndex
    lowerApex rightOther bottomOther lowerCycle rightCycle bottomCycle rightPositive bottomPositive
    lowerNonzero rightNonzero bottomNonzero
  exact ⟨upper.1, lower.1, upper.2, lower.2.rotate.rotate, distinct⟩
end Purelib.Geometry.Triangles.BoxRefinement
