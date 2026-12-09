module

public import Purelib.Geometry.Triangles.BoxRefinement.InteriorDisjoint
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring
import Purelib.Geometry.Triangles.SignedArea

/-! # Strict interiors of the replacement faces of a diagonal flip -/

public section

namespace Purelib.Geometry.Triangles.BoxRefinement

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane
open Point.Vector (displacement)
open Point.Determinant (positionDeterminant)
open Purelib.Geometry.Triangles (InteriorPoint)
open Purelib.Geometry.Triangles.Crossing.Chain (point)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)

attribute [local instance high] Purelib.Algebra.Group.Negation.subNegZeroMonoid

/-- The two literal replacement triangles have disjoint strict interiors.

The bounded common point of the original diagonals and the nonzero area of
the first replacement imply the required separation, including endpoint
crossings. The strict witnesses retain their original points and weights.
-/
theorem DiagonalCrossing.newFaces_disjoint {a b c d : Canonical}
    (crossing : DiagonalCrossing a b c d)
    (first : InteriorPoint (point a) (point b) (point d))
    (second : InteriorPoint (point b) (point c) (point d))
    (nonzero : coordinateTriangleArea a b d ≠ 0) : first.point ≠ second.point := by
  intro same
  let A := positionDeterminant (displacement (point b) (point d)) (displacement (point b) (point a))
  let C := positionDeterminant (displacement (point b) (point d)) (displacement (point b) (point c))
  have areaNonzero : A ≠ 0 := by
    intro zero
    apply nonzero
    rw [signed_determinant]
    have cyclic : positionDeterminant (displacement (point a) (point b))
        (displacement (point a) (point d)) = A := by
      dsimp only [A, displacement, positionDeterminant]
      ring1
    rw [cyclic, zero, Fraction.Field.zero_div_direct]
  have crossingSide : (1 - crossing.firstTime) * A + crossing.firstTime * C = 0 := by
    have common := crossing.first_eq.symm.trans crossing.second_eq
    have x := congrArg Point.x common
    have y := congrArg Point.y common
    dsimp only [Point.Affine.affineCombination] at x y
    dsimp only [A, C, displacement, positionDeterminant]
    calc
      _ = -((point d).y * ((1 - crossing.firstTime) * (point a).x +
            crossing.firstTime * (point c).x -
            ((1 - crossing.secondTime) * (point b).x + crossing.secondTime * (point d).x)) -
          (point d).x * ((1 - crossing.firstTime) * (point a).y +
            crossing.firstTime * (point c).y -
            ((1 - crossing.secondTime) * (point b).y + crossing.secondTime * (point d).y)) +
          (point b).x * ((1 - crossing.firstTime) * (point a).y +
            crossing.firstTime * (point c).y -
            ((1 - crossing.secondTime) * (point b).y + crossing.secondTime * (point d).y)) -
          (point b).y * ((1 - crossing.firstTime) * (point a).x +
            crossing.firstTime * (point c).x -
            ((1 - crossing.secondTime) * (point b).x + crossing.secondTime * (point d).x))) := by ring1
      _ = 0 := by rw [x, y]; ring1
  have firstSide := first.rotate.first_area
  have secondSide := second.third_area
  change positionDeterminant (displacement (point b) (point d))
    (displacement (point b) first.point) = first.firstWeight * A at firstSide
  have reverse : positionDeterminant (displacement (point d) (point b))
      (displacement (point d) second.point) =
      -positionDeterminant (displacement (point b) (point d))
        (displacement (point b) second.point) := by
    dsimp only [displacement, positionDeterminant]
    ring1
  have reverseArea : positionDeterminant (displacement (point b) (point c))
      (displacement (point b) (point d)) = -C := by
    dsimp only [C, displacement, positionDeterminant]
    ring1
  rw [reverse, reverseArea] at secondSide
  have weightsSide : first.firstWeight * A = second.secondWeight * C := by
    rw [same] at firstSide
    calc
      _ = positionDeterminant (displacement (point b) (point d))
          (displacement (point b) second.point) := firstSide.symm
      _ = second.secondWeight * C := by
        have equation := congrArg Neg.neg secondSide
        calc
          _ = -(-positionDeterminant (displacement (point b) (point d))
              (displacement (point b) second.point)) := by ring1
          _ = -(second.secondWeight * -C) := equation
          _ = _ := by ring1
  have positive : 0 < (1 - crossing.firstTime) * second.secondWeight +
      crossing.firstTime * first.firstWeight := by
    by_cases zero : crossing.firstTime = 0
    · have complement : 0 < 1 - crossing.firstTime := by rw [zero]; decide
      exact Arithmetic.add_pos_of_pos_of_nonneg_direct
        (Arithmetic.mul_pos_direct complement second.secondPositive)
        (Arithmetic.mul_nonneg_direct crossing.firstLower first.firstPositive.le)
    · have timePositive : 0 < crossing.firstTime := lt_of_le_of_ne crossing.firstLower (Ne.symm zero)
      exact Arithmetic.add_pos_of_nonneg_of_pos_direct
        (Arithmetic.mul_nonneg_direct (Arithmetic.sub_nonneg_direct crossing.firstUpper) second.secondPositive.le)
        (Arithmetic.mul_pos_direct timePositive first.firstPositive)
  have vanished : ((1 - crossing.firstTime) * second.secondWeight +
      crossing.firstTime * first.firstWeight) * A = 0 := by
    calc
      _ = second.secondWeight * ((1 - crossing.firstTime) * A + crossing.firstTime * C) +
          crossing.firstTime * (first.firstWeight * A - second.secondWeight * C) := by ring1
      _ = 0 := by rw [crossingSide, weightsSide]; ring1
  exact (Fraction.mul_ne_zero positive.ne' areaNonzero) vanished

private theorem cyclicStrict {face : CoordinateTriangle} {a b c : Canonical}
    (cycle : CyclicFace face a b c) (witness : FaceInterior face) :
    ∃ standard : InteriorPoint (point a) (point b) (point c), standard.point = witness.point := by
  rcases cycle with same | same | same
  · cases same
    exact ⟨witness, rfl⟩
  · cases same
    exact ⟨witness.rotate.rotate, rfl⟩
  · cases same
    exact ⟨witness.rotate, rfl⟩

/-- Cyclic presentations of the actual two replacement faces remain disjoint.

The faces and strict witnesses are those supplied to the flip; cyclic
rotation only transports their exact points and signed areas.
-/
theorem DiagonalCrossing.cyclic_newFaces_disjoint {a b c d : Canonical}
    (crossing : DiagonalCrossing a b c d) {newLeft newRight : CoordinateTriangle}
    (newFirst : CyclicFace newLeft a b d) (newSecond : CyclicFace newRight b c d)
    (first : FaceInterior newLeft) (second : FaceInterior newRight)
    (firstNonzero : coordinateTriangleArea newLeft.first newLeft.second newLeft.third ≠ 0)
    (_secondNonzero : coordinateTriangleArea newRight.first newRight.second newRight.third ≠ 0) :
    first.point ≠ second.point := by
  have nonzero : coordinateTriangleArea a b d ≠ 0 := fun zero => firstNonzero (newFirst.area.trans zero)
  obtain ⟨standardFirst, firstPoint⟩ := cyclicStrict newFirst first
  obtain ⟨standardSecond, secondPoint⟩ := cyclicStrict newSecond second
  intro same
  exact crossing.newFaces_disjoint standardFirst standardSecond nonzero
    (firstPoint.trans (same.trans secondPoint.symm))

end Purelib.Geometry.Triangles.BoxRefinement
