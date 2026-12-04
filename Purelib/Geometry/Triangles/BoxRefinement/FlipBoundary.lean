module

public import Purelib.Geometry.Triangles.BoxRefinement
import Purelib.Geometry.Triangles.BoxRefinement.StrictCrossing.Reversal
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-! # Boundaries of a diagonal flip -/

public section

namespace Purelib.Geometry.Triangles.BoxRefinement

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Plane.Point.Vector (displacement)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Triangles.Crossing.Chain (point)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Integration.Energy.AffineTriangle (coordinateTriangleArea)

/-- A point is strictly inside one original face or lies on the original diagonal.

The two alternatives retain the original ordered faces, and the diagonal
alternative retains a bounded first-to-third parameter for the same point.
-/
abbrev OldDiagonalLocation (a b c d : Canonical) (query : Point Rational) :=
  Sum {value : InteriorPoint (point a) (point b) (point c) // value.point = query}
    (Sum {value : InteriorPoint (point a) (point c) (point d) // value.point = query}
      {time : Rational // 0 ≤ time ∧ time ≤ 1 ∧
        Affine.affineCombination (1 - time) (point a) time (point c) = query})

/-- A point lies strictly in one of two retained face occurrences or on their original diagonal. -/
abbrev OldFaceLocation (first second : CoordinateTriangle) (a c : Canonical) (query : Point Rational) :=
  Sum {value : InteriorPoint (point first.first) (point first.second) (point first.third) // value.point = query}
    (Sum {value : InteriorPoint (point second.first) (point second.second) (point second.third) //
        value.point = query}
      {time : Rational // 0 ≤ time ∧ time ≤ 1 ∧
        Affine.affineCombination (1 - time) (point a) time (point c) = query})

/-- The selected old-face alternative, when present, has nonzero signed area. -/
abbrev OldFaceLocation.Nonzero {first second : CoordinateTriangle} {a c : Canonical} {query : Point Rational}
    (location : OldFaceLocation first second a c query) : Prop :=
  match location with
  | .inl _ => coordinateTriangleArea first.first first.second first.third ≠ 0
  | .inr (.inl _) => coordinateTriangleArea second.first second.second second.third ≠ 0
  | .inr (.inr _) => True

/-- A strict point of the first new triangle cannot lie on the old outer edge from the second to the third corner.

The retained diagonal intersection may be at either endpoint of the new diagonal.
The new triangle's signed determinant is nonzero; its retained crossing then
forces the original first-diagonal parameter to be positive.
-/
theorem DiagonalCrossing.first_new_avoids_second_old_edge {a b c d : Canonical}
    (crossing : DiagonalCrossing a b c d)
    (nonzero : positionDeterminant (displacement (point a) (point b))
      (displacement (point a) (point d)) ≠ 0)
    (inside : InteriorPoint (point a) (point b) (point d))
    (time : Rational) (lower : 0 ≤ time)
    (reading : Affine.affineCombination (1 - time) (point b) time (point c) = inside.point) : False := by
  let A := positionDeterminant (displacement (point b) (point d)) (displacement (point b) (point a))
  let C := positionDeterminant (displacement (point b) (point d)) (displacement (point b) (point c))
  have aNonzero : A ≠ 0 := by
    intro zero
    apply nonzero
    have cyclic : A = positionDeterminant (displacement (point a) (point b))
        (displacement (point a) (point d)) := by
      dsimp only [A, displacement, positionDeterminant, point]
      ring1
    exact cyclic ▸ zero
  have crossX := (congrArg Point.x crossing.first_eq).symm.trans (congrArg Point.x crossing.second_eq)
  have crossY := (congrArg Point.y crossing.first_eq).symm.trans (congrArg Point.y crossing.second_eq)
  change (1 - crossing.firstTime) * a.re + crossing.firstTime * c.re =
    (1 - crossing.secondTime) * b.re + crossing.secondTime * d.re at crossX
  change (1 - crossing.firstTime) * a.im + crossing.firstTime * c.im =
    (1 - crossing.secondTime) * b.im + crossing.secondTime * d.im at crossY
  have line : (1 - crossing.firstTime) * A + crossing.firstTime * C = 0 := by
    dsimp only [A, C, displacement, positionDeterminant, point]
    calc
      _ = (d.re - b.re) * ((1 - crossing.firstTime) * a.im + crossing.firstTime * c.im -
            ((1 - crossing.secondTime) * b.im + crossing.secondTime * d.im)) -
          ((1 - crossing.firstTime) * a.re + crossing.firstTime * c.re -
            ((1 - crossing.secondTime) * b.re + crossing.secondTime * d.re)) * (d.im - b.im) := by ring1
      _ = 0 := by rw [crossX, crossY]; ring1
  have positive : 0 < crossing.firstTime := by
    apply lt_of_le_of_ne crossing.firstLower
    intro zero
    apply aNonzero
    calc
      A = (1 - crossing.firstTime) * A + crossing.firstTime * C := by rw [← zero]; ring1
      _ = 0 := line
  have query : inside.firstWeight * A = time * C := by
    have first := inside.second_area
    have cyclic : positionDeterminant (displacement (point a) (point b))
        (displacement (point a) (point d)) = A := by
      dsimp only [A, displacement, positionDeterminant, point]
      ring1
    rw [cyclic, ← reading] at first
    have segment : positionDeterminant (displacement (point b) (point d))
        (displacement (point b) (Affine.affineCombination (1 - time) (point b) time (point c))) = time * C := by
      dsimp only [C, displacement, positionDeterminant, Affine.affineCombination, point]
      ring1
    exact first.symm.trans segment
  have coefficient : 0 < time * (1 - crossing.firstTime) + crossing.firstTime * inside.firstWeight :=
    Arithmetic.add_pos_of_nonneg_of_pos_direct
      (Arithmetic.mul_nonneg_direct lower (Arithmetic.sub_nonneg_direct crossing.firstUpper))
      (Arithmetic.mul_pos_direct positive inside.firstPositive)
  have impossible : (time * (1 - crossing.firstTime) + crossing.firstTime * inside.firstWeight) * A = 0 := by
    calc
      _ = time * ((1 - crossing.firstTime) * A + crossing.firstTime * C) +
          crossing.firstTime * (inside.firstWeight * A - time * C) := by ring1
      _ = 0 := by rw [line, query]; ring1
  exact (Fraction.Field.mul_ne_zero_direct coefficient.ne' aNonzero) impossible

/-- Swap the final two vertices while retaining the original strict point. -/
def swapLast {a b c : Point Rational} (inside : InteriorPoint a b c) : InteriorPoint a c b where
  firstWeight := inside.firstWeight
  secondWeight := inside.thirdWeight
  thirdWeight := inside.secondWeight
  firstPositive := inside.firstPositive
  secondPositive := inside.thirdPositive
  thirdPositive := inside.secondPositive
  normalized := by
    calc
      _ = inside.firstWeight + inside.secondWeight + inside.thirdWeight := by ring1
      _ = 1 := inside.normalized
  point := inside.point
  point_eq := inside.point_eq.trans (by
    apply Point.ext <;> dsimp only [Affine.affineCombinationThree] <;> ring1)

/-- Swapping the final vertices retains the original strict point. -/
theorem swapLast_point {a b c : Point Rational} (inside : InteriorPoint a b c) :
    (swapLast inside).point = inside.point := (rfl)

/-- A strict point of the first new triangle also avoids the old outer edge from the fourth to the third corner.

The same actual crossing and point are used after reversing the second
diagonal. The result includes its endpoint intersections.
-/
theorem DiagonalCrossing.first_new_avoids_fourth_old_edge {a b c d : Canonical}
    (crossing : DiagonalCrossing a b c d)
    (nonzero : positionDeterminant (displacement (point a) (point b))
      (displacement (point a) (point d)) ≠ 0)
    (inside : InteriorPoint (point a) (point b) (point d))
    (time : Rational) (lower : 0 ≤ time)
    (reading : Affine.affineCombination (1 - time) (point d) time (point c) = inside.point) : False := by
  have reverseNonzero : positionDeterminant (displacement (point a) (point d))
      (displacement (point a) (point b)) ≠ 0 := by
    intro zero
    apply nonzero
    have opposite : positionDeterminant (displacement (point a) (point b))
        (displacement (point a) (point d)) =
      -positionDeterminant (displacement (point a) (point d))
        (displacement (point a) (point b)) := by
      dsimp only [displacement, positionDeterminant]
      ring1
    rw [opposite, zero]
    ring1
  exact crossing.reverseSecond.first_new_avoids_second_old_edge reverseNonzero (swapLast inside) time lower reading

/-- A strict point in a nonzero triangle cannot lie on its first edge's supporting line. -/
private theorem avoids_first_edge {a b c : Point Rational}
    (nonzero : positionDeterminant (displacement a b) (displacement a c) ≠ 0)
    (inside : InteriorPoint a b c) (time : Rational)
    (reading : Affine.affineCombination (1 - time) a time b = inside.point) : False := by
  have area := inside.first_area
  rw [← reading] at area
  have zero : positionDeterminant (displacement a b)
      (displacement a (Affine.affineCombination (1 - time) a time b)) = 0 := by
    dsimp only [displacement, positionDeterminant, Affine.affineCombination]
    ring1
  exact (Fraction.Field.mul_ne_zero_direct inside.thirdPositive.ne' nonzero)
    (area.symm.trans zero)

/-- A strict point in a nonzero triangle cannot lie on its third edge's supporting line. -/
private theorem avoids_third_edge {a b c : Point Rational}
    (nonzero : positionDeterminant (displacement a b) (displacement a c) ≠ 0)
    (inside : InteriorPoint a b c) (time : Rational)
    (reading : Affine.affineCombination (1 - time) c time a = inside.point) : False := by
  have area := inside.third_area
  rw [← reading] at area
  have zero : positionDeterminant (displacement c a)
      (displacement c (Affine.affineCombination (1 - time) c time a)) = 0 := by
    dsimp only [displacement, positionDeterminant, Affine.affineCombination]
    ring1
  exact (Fraction.Field.mul_ne_zero_direct inside.secondPositive.ne' nonzero)
    (area.symm.trans zero)

/-- Reversing an affine segment preserves its actual point. -/
private theorem reverseReading {a b q : Point Rational} (time : Rational)
    (reading : Affine.affineCombination (1 - time) a time b = q) :
    Affine.affineCombination (1 - (1 - time)) b (1 - time) a = q := by
  apply Eq.trans _ reading
  apply Point.ext <;> dsimp only [Affine.affineCombination] <;> ring1

/-- A complementary bounded segment parameter remains bounded. -/
private theorem reverseUpper (time : Rational) (lower : 0 ≤ time) : 1 - time ≤ 1 := by
  apply Arithmetic.le_of_sub_nonneg_direct
  have same : (1 : Rational) - (1 - time) = time := by ring1
  rw [same]
  exact lower

/-- A zero coordinate area has zero determinant at the same ordered corners. -/
private theorem determinantZero {a b c : Canonical} (zero : coordinateTriangleArea a b c = 0) :
    positionDeterminant (displacement (point a) (point b))
      (displacement (point a) (point c)) = 0 := by
  have area : coordinateTriangleArea a b c =
      positionDeterminant (displacement (point a) (point b))
        (displacement (point a) (point c)) / 2 := by
    dsimp only [coordinateTriangleArea, displacement, positionDeterminant, point]
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  rw [zero] at area
  have scaled := congrArg (fun value : Rational => value * 2) area
  rw [Fraction.Field.div_mul_cancel_of_ne _ 2 (by decide)] at scaled
  calc
    _ = 0 * 2 := scaled.symm
    _ = 0 := by ring1

/-- A strict first-new-face point cannot lie on a diagonal collinear with its first edge. -/
private theorem avoids_first_collinear_diagonal {a b c d : Point Rational}
    (nonzero : positionDeterminant (displacement a b) (displacement a d) ≠ 0)
    (inside : InteriorPoint a b d)
    (oldZero : positionDeterminant (displacement a b) (displacement a c) = 0)
    (time : Rational) (reading : Affine.affineCombination (1 - time) a time c = inside.point) : False := by
  have area := inside.first_area
  rw [← reading] at area
  have line : positionDeterminant (displacement a b)
      (displacement a (Affine.affineCombination (1 - time) a time c)) = 0 := by
    calc
      _ = time * positionDeterminant (displacement a b) (displacement a c) := by
        dsimp only [displacement, positionDeterminant, Affine.affineCombination]
        ring1
      _ = 0 := by rw [oldZero]; ring1
  exact (Fraction.Field.mul_ne_zero_direct inside.thirdPositive.ne' nonzero)
    (area.symm.trans line)

/-- A strict first-new-face point cannot lie on a diagonal collinear with its third edge. -/
private theorem avoids_third_collinear_diagonal {a b c d : Point Rational}
    (nonzero : positionDeterminant (displacement a b) (displacement a d) ≠ 0)
    (inside : InteriorPoint a b d)
    (oldZero : positionDeterminant (displacement a c) (displacement a d) = 0)
    (time : Rational) (reading : Affine.affineCombination (1 - time) a time c = inside.point) : False := by
  have area := inside.third_area
  rw [← reading] at area
  have line : positionDeterminant (displacement d a)
      (displacement d (Affine.affineCombination (1 - time) a time c)) = 0 := by
    calc
      _ = time * positionDeterminant (displacement a c) (displacement a d) := by
        dsimp only [displacement, positionDeterminant, Affine.affineCombination]
        ring1
      _ = 0 := by rw [oldZero]; ring1
  exact (Fraction.Field.mul_ne_zero_direct inside.secondPositive.ne' nonzero)
    (area.symm.trans line)

/-- An old first-face interior witness for a strict new-first-face point has nonzero old area.

If the old face had zero area, its point would lie on an old edge. Both old
outer edges are excluded by the new strict point and the retained crossing;
the old diagonal is collinear with the new face's first edge in this case.
-/
theorem DiagonalCrossing.first_new_first_old_area_ne_zero {a b c d : Canonical}
    (crossing : DiagonalCrossing a b c d)
    (nonzero : positionDeterminant (displacement (point a) (point b))
      (displacement (point a) (point d)) ≠ 0)
    (inside : InteriorPoint (point a) (point b) (point d))
    (old : InteriorPoint (point a) (point b) (point c)) (reading : old.point = inside.point) :
    coordinateTriangleArea a b c ≠ 0 := by
  intro zero
  have determinant := determinantZero zero
  have member : LiesOnTriangle inside.point (point a) (point b) (point c) :=
    LiesOnTriangle.ofWeights _ _ _ _ old.firstWeight old.secondWeight old.thirdWeight
      old.firstPositive.le old.secondPositive.le old.thirdPositive.le old.normalized (old.point_eq.symm.trans reading)
  obtain ⟨time, lower, _upper, edge⟩ := LiesOnTriangle.zero_area_edge determinant member
  rcases edge with first | second | third
  · exact avoids_first_edge nonzero inside time first
  · exact crossing.first_new_avoids_second_old_edge nonzero inside time lower second
  · exact avoids_first_collinear_diagonal nonzero inside determinant (1 - time) (reverseReading time third)

/-- An old second-face interior witness for a strict new-first-face point has nonzero old area.

The old outer edges are excluded using the retained bounded crossing, and
the diagonal case is excluded by collinearity with the new face's third edge.
-/
theorem DiagonalCrossing.first_new_second_old_area_ne_zero {a b c d : Canonical}
    (crossing : DiagonalCrossing a b c d)
    (nonzero : positionDeterminant (displacement (point a) (point b))
      (displacement (point a) (point d)) ≠ 0)
    (inside : InteriorPoint (point a) (point b) (point d))
    (old : InteriorPoint (point a) (point c) (point d)) (reading : old.point = inside.point) :
    coordinateTriangleArea a c d ≠ 0 := by
  intro zero
  have determinant := determinantZero zero
  have member : LiesOnTriangle inside.point (point a) (point c) (point d) :=
    LiesOnTriangle.ofWeights _ _ _ _ old.firstWeight old.secondWeight old.thirdWeight
      old.firstPositive.le old.secondPositive.le old.thirdPositive.le old.normalized (old.point_eq.symm.trans reading)
  obtain ⟨time, _lower, upper, edge⟩ := LiesOnTriangle.zero_area_edge determinant member
  rcases edge with first | second | third
  · exact avoids_third_collinear_diagonal nonzero inside determinant time first
  · exact crossing.first_new_avoids_fourth_old_edge nonzero inside (1 - time)
      (Arithmetic.sub_nonneg_direct upper) (reverseReading time second)
  · exact avoids_third_edge nonzero inside time third

/-- Classify a strict point of the first new face against the original two faces and diagonal.

The supplied nonzero determinant permits either orientation. The result keeps
the actual point and original vertices, and the diagonal alternative includes
both endpoints. The crossing's parameters may themselves be endpoints.
-/
def DiagonalCrossing.classifyFirstNew {a b c d : Canonical}
    (crossing : DiagonalCrossing a b c d)
    (nonzero : positionDeterminant (displacement (point a) (point b))
      (displacement (point a) (point d)) ≠ 0)
    (inside : InteriorPoint (point a) (point b) (point d)) :
    OldDiagonalLocation a b c d inside.point := by
  have newMember : LiesOnTriangle inside.point (point a) (point b) (point d) :=
    LiesOnTriangle.ofWeights _ _ _ _ inside.firstWeight inside.secondWeight inside.thirdWeight
      inside.firstPositive.le inside.secondPositive.le inside.thirdPositive.le inside.normalized inside.point_eq.symm
  have oldMember := (crossing.cover inside.point).mpr (.inl newMember)
  match LiesOnTriangle.decideMembership inside.point (point a) (point b) (point c) with
  | .inside weights =>
    match insertion weights with
    | .firstSecond time _ _ reading => exact (avoids_first_edge nonzero inside time reading).elim
    | .secondThird time lower _ reading =>
      exact (crossing.first_new_avoids_second_old_edge nonzero inside time lower reading).elim
    | .thirdFirst time lower upper reading =>
      exact .inr (.inr ⟨1 - time, Arithmetic.sub_nonneg_direct upper, reverseUpper time lower,
        reverseReading time reading⟩)
    | .interior value reading => exact .inl ⟨value, reading⟩
  | .outside firstReject =>
    match LiesOnTriangle.decideMembership inside.point (point a) (point c) (point d) with
    | .inside weights =>
      match insertion weights with
      | .firstSecond time lower upper reading => exact .inr (.inr ⟨time, lower, upper, reading⟩)
      | .secondThird time lower upper reading =>
        exact (crossing.first_new_avoids_fourth_old_edge nonzero inside (1 - time)
          (Arithmetic.sub_nonneg_direct upper) (reverseReading time reading)).elim
      | .thirdFirst time _ _ reading => exact (avoids_third_edge nonzero inside time reading).elim
      | .interior value reading => exact .inr (.inl ⟨value, reading⟩)
    | .outside secondReject => exact (oldMember.elim firstReject secondReject).elim

/-- Reverse the first retained diagonal while keeping its crossing coordinate. -/
private def reverseFirst {a b c d : Canonical} (crossing : DiagonalCrossing a b c d) :
    DiagonalCrossing c b a d :=
  ⟨crossing.crossing, 1 - crossing.firstTime, crossing.secondTime,
    Arithmetic.sub_nonneg_direct crossing.firstUpper, reverseUpper crossing.firstTime crossing.firstLower,
    crossing.secondLower, crossing.secondUpper,
    (reverseReading crossing.firstTime crossing.first_eq.symm).symm, crossing.second_eq⟩

/-- Classify a strict point of the second new face against the original faces and diagonal.

The classification reuses the first-face construction on the same crossing
with both diagonal directions reversed. The returned witnesses refer to the
original ordered faces and the original first-to-third diagonal.
-/
def DiagonalCrossing.classifySecondNew {a b c d : Canonical}
    (crossing : DiagonalCrossing a b c d)
    (nonzero : positionDeterminant (displacement (point b) (point c))
      (displacement (point b) (point d)) ≠ 0)
    (inside : InteriorPoint (point b) (point c) (point d)) :
    OldDiagonalLocation a b c d inside.point := by
  have cyclicNonzero : positionDeterminant (displacement (point c) (point d))
      (displacement (point c) (point b)) ≠ 0 := by
    intro zero
    apply nonzero
    have cyclic : positionDeterminant (displacement (point b) (point c))
        (displacement (point b) (point d)) =
      positionDeterminant (displacement (point c) (point d))
        (displacement (point c) (point b)) := by
      dsimp only [displacement, positionDeterminant]
      ring1
    exact cyclic.trans zero
  match (reverseFirst crossing.reverseSecond).classifyFirstNew cyclicNonzero inside.rotate with
  | .inl ⟨value, reading⟩ => exact .inr (.inl ⟨value.rotate.rotate, reading⟩)
  | .inr (.inl ⟨value, reading⟩) => exact .inl ⟨value.rotate, reading⟩
  | .inr (.inr ⟨time, lower, upper, reading⟩) =>
    exact .inr (.inr ⟨1 - time, Arithmetic.sub_nonneg_direct upper, reverseUpper time lower,
      reverseReading time reading⟩)

/-- A nonzero signed coordinate area has a nonzero corresponding determinant. -/
private theorem determinantNonzero {a b c : Canonical} (nonzero : coordinateTriangleArea a b c ≠ 0) :
    positionDeterminant (displacement (point a) (point b))
      (displacement (point a) (point c)) ≠ 0 := by
  intro zero
  apply nonzero
  change ((b.re - a.re) * (c.im - a.im) - (b.im - a.im) * (c.re - a.re)) / 2 = 0
  change (b.re - a.re) * (c.im - a.im) - (c.re - a.re) * (b.im - a.im) = 0 at zero
  have same : (b.re - a.re) * (c.im - a.im) - (b.im - a.im) * (c.re - a.re) = 0 := by
    calc
      _ = (b.re - a.re) * (c.im - a.im) - (c.re - a.re) * (b.im - a.im) := by ring1
      _ = 0 := zero
  rw [same]
  decide

/-- Cyclic rotation preserves a nonzero determinant. -/
private theorem cyclicNonzero {a b c : Point Rational}
    (nonzero : positionDeterminant (displacement a b) (displacement a c) ≠ 0) :
    positionDeterminant (displacement b c) (displacement b a) ≠ 0 := by
  intro zero
  apply nonzero
  have cyclic : positionDeterminant (displacement a b) (displacement a c) =
      positionDeterminant (displacement b c) (displacement b a) := by
    dsimp only [displacement, positionDeterminant]
    ring1
  exact cyclic.trans zero

/-- A strict second-new-face point and an old first-face interior witness force nonzero old area. -/
theorem DiagonalCrossing.second_new_first_old_area_ne_zero {a b c d : Canonical}
    (crossing : DiagonalCrossing a b c d)
    (nonzero : positionDeterminant (displacement (point b) (point c))
      (displacement (point b) (point d)) ≠ 0)
    (inside : InteriorPoint (point b) (point c) (point d))
    (old : InteriorPoint (point a) (point b) (point c)) (reading : old.point = inside.point) :
    coordinateTriangleArea a b c ≠ 0 := by
  have rotated := (reverseFirst crossing.reverseSecond).first_new_second_old_area_ne_zero
    (cyclicNonzero nonzero) inside.rotate old.rotate.rotate reading
  intro zero
  apply rotated
  rw [Purelib.Integration.Energy.AffineTriangle.coordinateTriangleArea_cyclic b c a,
    Purelib.Integration.Energy.AffineTriangle.coordinateTriangleArea_cyclic a b c]
  exact zero

/-- A strict second-new-face point and an old second-face interior witness force nonzero old area. -/
theorem DiagonalCrossing.second_new_second_old_area_ne_zero {a b c d : Canonical}
    (crossing : DiagonalCrossing a b c d)
    (nonzero : positionDeterminant (displacement (point b) (point c))
      (displacement (point b) (point d)) ≠ 0)
    (inside : InteriorPoint (point b) (point c) (point d))
    (old : InteriorPoint (point a) (point c) (point d)) (reading : old.point = inside.point) :
    coordinateTriangleArea a c d ≠ 0 := by
  have rotated := (reverseFirst crossing.reverseSecond).first_new_first_old_area_ne_zero
    (cyclicNonzero nonzero) inside.rotate old.rotate reading
  intro zero
  apply rotated
  rw [Purelib.Integration.Energy.AffineTriangle.coordinateTriangleArea_cyclic a c d]
  exact zero

/-- Decide equality of a face and three displayed coordinates componentwise. -/
private def faceEquals (face : CoordinateTriangle) (a b c : Canonical) :
    Decidable (face = ⟨a, b, c⟩) := by
  cases face with
  | mk first second third =>
    if sameFirst : first = a then
      if sameSecond : second = b then
        if sameThird : third = c then
          cases sameFirst
          cases sameSecond
          cases sameThird
          exact .isTrue rfl
        else
          exact .isFalse (fun equal => sameThird (congrArg CoordinateTriangle.third equal))
      else
        exact .isFalse (fun equal => sameSecond (congrArg CoordinateTriangle.second equal))
    else
      exact .isFalse (fun equal => sameFirst (congrArg CoordinateTriangle.first equal))

/-- Rotate an interior witness to the actual retained cyclic face presentation. -/
private def cyclicInterior {a b c : Canonical} (face : CoordinateTriangle) (cycle : CyclicFace face a b c)
    (inside : InteriorPoint (point a) (point b) (point c)) :
    {value : InteriorPoint (point face.first) (point face.second) (point face.third) //
      value.point = inside.point} := by
  letI : Decidable (face = ⟨a, b, c⟩) := faceEquals face a b c
  by_cases first : face = ⟨a, b, c⟩
  · cases first
    exact ⟨inside, rfl⟩
  · letI : Decidable (face = ⟨b, c, a⟩) := faceEquals face b c a
    by_cases second : face = ⟨b, c, a⟩
    · cases second
      exact ⟨inside.rotate, rfl⟩
    · have third : face = ⟨c, a, b⟩ := by
        rcases cycle with same | same | same
        · exact (first same).elim
        · exact (second same).elim
        · exact same
      cases third
      exact ⟨inside.rotate.rotate, rfl⟩

/-- Rotate a retained face's interior witness back to its displayed cyclic corners. -/
private def uncyclicInterior {a b c : Canonical} (face : CoordinateTriangle) (cycle : CyclicFace face a b c)
    (inside : InteriorPoint (point face.first) (point face.second) (point face.third)) :
    {value : InteriorPoint (point a) (point b) (point c) // value.point = inside.point} := by
  letI : Decidable (face = ⟨a, b, c⟩) := faceEquals face a b c
  by_cases first : face = ⟨a, b, c⟩
  · cases first
    exact ⟨inside, rfl⟩
  · letI : Decidable (face = ⟨b, c, a⟩) := faceEquals face b c a
    by_cases second : face = ⟨b, c, a⟩
    · cases second
      exact ⟨inside.rotate.rotate, rfl⟩
    · have third : face = ⟨c, a, b⟩ := by
        rcases cycle with same | same | same
        · exact (first same).elim
        · exact (second same).elim
        · exact same
      cases third
      exact ⟨inside.rotate, rfl⟩

/-- Attach old-face area evidence to an already selected location without recomputing it. -/
private def certifyOldFace {first second : CoordinateTriangle} {a c : Canonical} {query : Point Rational}
    (location : OldFaceLocation first second a c query)
    (firstNonzero : ∀ value : InteriorPoint (point first.first) (point first.second) (point first.third),
      value.point = query → coordinateTriangleArea first.first first.second first.third ≠ 0)
    (secondNonzero : ∀ value : InteriorPoint (point second.first) (point second.second) (point second.third),
      value.point = query → coordinateTriangleArea second.first second.second second.third ≠ 0) :
    {result : OldFaceLocation first second a c query // result.Nonzero} := by
  refine ⟨location, ?_⟩
  cases location with
  | inl value => exact firstNonzero value.val value.property
  | inr rest =>
    cases rest with
    | inl value => exact secondNonzero value.val value.property
    | inr _ => exact True.intro

/-- Read a corner-indexed classification at the two actual retained old occurrences. -/
private def retainOldFaces {a b c d : Canonical} {query : Point Rational}
    (first second : CoordinateTriangle) (firstCycle : CyclicFace first a b c)
    (secondCycle : CyclicFace second a c d) (location : OldDiagonalLocation a b c d query) :
    OldFaceLocation first second a c query := by
  match location with
  | .inl ⟨inside, reading⟩ =>
    let selected := cyclicInterior first firstCycle inside
    exact .inl ⟨selected.val, selected.property.trans reading⟩
  | .inr (.inl ⟨inside, reading⟩) =>
    let selected := cyclicInterior second secondCycle inside
    exact .inr (.inl ⟨selected.val, selected.property.trans reading⟩)
  | .inr (.inr segment) => exact .inr (.inr segment)

/-- Classify a strict point of the actual first replacement occurrence of a flip.

The cyclic presentation and nonzero signed area belong to the supplied face;
the resulting old-face or bounded-diagonal witness keeps the same point.
-/
def DiagonalCrossing.classifyFirstOccurrence {a b c d : Canonical}
    (crossing : DiagonalCrossing a b c d) (face : CoordinateTriangle)
    (cycle : CyclicFace face a b d)
    (nonzero : coordinateTriangleArea face.first face.second face.third ≠ 0)
    (inside : InteriorPoint (point face.first) (point face.second) (point face.third)) :
    OldDiagonalLocation a b c d inside.point := by
  letI : Decidable (face = ⟨a, b, d⟩) := faceEquals face a b d
  by_cases first : face = ⟨a, b, d⟩
  · cases first
    exact crossing.classifyFirstNew (determinantNonzero nonzero) inside
  · letI : Decidable (face = ⟨b, d, a⟩) := faceEquals face b d a
    by_cases second : face = ⟨b, d, a⟩
    · cases second
      exact crossing.classifyFirstNew (cyclicNonzero (cyclicNonzero (determinantNonzero nonzero)))
        inside.rotate.rotate
    · have third : face = ⟨d, a, b⟩ := by
        rcases cycle with same | same | same
        · exact (first same).elim
        · exact (second same).elim
        · exact same
      cases third
      exact crossing.classifyFirstNew (cyclicNonzero (determinantNonzero nonzero)) inside.rotate

/-- Classify a strict point of the actual second replacement occurrence of a flip.

The supplied cyclic face and signed-area evidence remain attached to this
occurrence, while the result refers to the original corners and point.
-/
def DiagonalCrossing.classifySecondOccurrence {a b c d : Canonical}
    (crossing : DiagonalCrossing a b c d) (face : CoordinateTriangle)
    (cycle : CyclicFace face b c d)
    (nonzero : coordinateTriangleArea face.first face.second face.third ≠ 0)
    (inside : InteriorPoint (point face.first) (point face.second) (point face.third)) :
    OldDiagonalLocation a b c d inside.point := by
  letI : Decidable (face = ⟨b, c, d⟩) := faceEquals face b c d
  by_cases first : face = ⟨b, c, d⟩
  · cases first
    exact crossing.classifySecondNew (determinantNonzero nonzero) inside
  · letI : Decidable (face = ⟨c, d, b⟩) := faceEquals face c d b
    by_cases second : face = ⟨c, d, b⟩
    · cases second
      exact crossing.classifySecondNew (cyclicNonzero (cyclicNonzero (determinantNonzero nonzero)))
        inside.rotate.rotate
    · have third : face = ⟨d, b, c⟩ := by
        rcases cycle with same | same | same
        · exact (first same).elim
        · exact (second same).elim
        · exact same
      cases third
      exact crossing.classifySecondNew (cyclicNonzero (determinantNonzero nonzero)) inside.rotate

/-- Classify the actual first new occurrence against the two retained old occurrences.

Each supplied cyclic presentation belongs to its own occurrence, even when
the face coordinate values coincide. The alternative preserves the point and
the original bounded first-to-third diagonal.
-/
def DiagonalCrossing.classifyFirstFlip {a b c d : Canonical}
    (crossing : DiagonalCrossing a b c d) (oldFirst oldSecond newFace : CoordinateTriangle)
    (oldFirstCycle : CyclicFace oldFirst a b c) (oldSecondCycle : CyclicFace oldSecond a c d)
    (newCycle : CyclicFace newFace a b d)
    (nonzero : coordinateTriangleArea newFace.first newFace.second newFace.third ≠ 0)
    (inside : InteriorPoint (point newFace.first) (point newFace.second) (point newFace.third)) :
    OldFaceLocation oldFirst oldSecond a c inside.point :=
  retainOldFaces oldFirst oldSecond oldFirstCycle oldSecondCycle
    (crossing.classifyFirstOccurrence newFace newCycle nonzero inside)

/-- Classify the actual second new occurrence against the two retained old occurrences.

The same old occurrences, crossing and query are retained through the
cyclic presentations; the bounded-diagonal case includes its endpoints.
-/
def DiagonalCrossing.classifySecondFlip {a b c d : Canonical}
    (crossing : DiagonalCrossing a b c d) (oldFirst oldSecond newFace : CoordinateTriangle)
    (oldFirstCycle : CyclicFace oldFirst a b c) (oldSecondCycle : CyclicFace oldSecond a c d)
    (newCycle : CyclicFace newFace b c d)
    (nonzero : coordinateTriangleArea newFace.first newFace.second newFace.third ≠ 0)
    (inside : InteriorPoint (point newFace.first) (point newFace.second) (point newFace.third)) :
    OldFaceLocation oldFirst oldSecond a c inside.point :=
  retainOldFaces oldFirst oldSecond oldFirstCycle oldSecondCycle
    (crossing.classifySecondOccurrence newFace newCycle nonzero inside)

/-- Certify the selected first-new-face classification without recomputing its location.

Each returned old-face interior alternative has nonzero signed area. The
original diagonal alternative, point, face occurrences and crossing are kept.
-/
def DiagonalCrossing.classifyFirstFlipWithArea {a b c d : Canonical}
    (crossing : DiagonalCrossing a b c d) (oldFirst oldSecond newFace : CoordinateTriangle)
    (oldFirstCycle : CyclicFace oldFirst a b c) (oldSecondCycle : CyclicFace oldSecond a c d)
    (newCycle : CyclicFace newFace a b d)
    (nonzero : coordinateTriangleArea newFace.first newFace.second newFace.third ≠ 0)
    (inside : InteriorPoint (point newFace.first) (point newFace.second) (point newFace.third)) :
    {result : OldFaceLocation oldFirst oldSecond a c inside.point // result.Nonzero} := by
  let newPoint := uncyclicInterior newFace newCycle inside
  have originalNonzero : coordinateTriangleArea a b d ≠ 0 := fun zero => nonzero (newCycle.area.trans zero)
  let result := crossing.classifyFirstFlip oldFirst oldSecond newFace oldFirstCycle oldSecondCycle newCycle
    nonzero inside
  apply certifyOldFace result
  · intro old reading zero
    let oldPoint := uncyclicInterior oldFirst oldFirstCycle old
    have same : oldPoint.val.point = newPoint.val.point :=
      oldPoint.property.trans (reading.trans newPoint.property.symm)
    have area := crossing.first_new_first_old_area_ne_zero (determinantNonzero originalNonzero)
      newPoint.val oldPoint.val same
    exact area (oldFirstCycle.area.symm.trans zero)
  · intro old reading zero
    let oldPoint := uncyclicInterior oldSecond oldSecondCycle old
    have same : oldPoint.val.point = newPoint.val.point :=
      oldPoint.property.trans (reading.trans newPoint.property.symm)
    have area := crossing.first_new_second_old_area_ne_zero (determinantNonzero originalNonzero)
      newPoint.val oldPoint.val same
    exact area (oldSecondCycle.area.symm.trans zero)

/-- Certify the selected second-new-face classification without recomputing its location.

The two old-face alternatives retain nonzero signed area, while the original
bounded diagonal and all supplied occurrence presentations remain unchanged.
-/
def DiagonalCrossing.classifySecondFlipWithArea {a b c d : Canonical}
    (crossing : DiagonalCrossing a b c d) (oldFirst oldSecond newFace : CoordinateTriangle)
    (oldFirstCycle : CyclicFace oldFirst a b c) (oldSecondCycle : CyclicFace oldSecond a c d)
    (newCycle : CyclicFace newFace b c d)
    (nonzero : coordinateTriangleArea newFace.first newFace.second newFace.third ≠ 0)
    (inside : InteriorPoint (point newFace.first) (point newFace.second) (point newFace.third)) :
    {result : OldFaceLocation oldFirst oldSecond a c inside.point // result.Nonzero} := by
  let newPoint := uncyclicInterior newFace newCycle inside
  have originalNonzero : coordinateTriangleArea b c d ≠ 0 := fun zero => nonzero (newCycle.area.trans zero)
  let result := crossing.classifySecondFlip oldFirst oldSecond newFace oldFirstCycle oldSecondCycle newCycle
    nonzero inside
  apply certifyOldFace result
  · intro old reading zero
    let oldPoint := uncyclicInterior oldFirst oldFirstCycle old
    have same : oldPoint.val.point = newPoint.val.point :=
      oldPoint.property.trans (reading.trans newPoint.property.symm)
    have area := crossing.second_new_first_old_area_ne_zero (determinantNonzero originalNonzero)
      newPoint.val oldPoint.val same
    exact area (oldFirstCycle.area.symm.trans zero)
  · intro old reading zero
    let oldPoint := uncyclicInterior oldSecond oldSecondCycle old
    have same : oldPoint.val.point = newPoint.val.point :=
      oldPoint.property.trans (reading.trans newPoint.property.symm)
    have area := crossing.second_new_second_old_area_ne_zero (determinantNonzero originalNonzero)
      newPoint.val oldPoint.val same
    exact area (oldSecondCycle.area.symm.trans zero)

/-- The first strengthened classification retains the exact selected location. -/
theorem DiagonalCrossing.classifyFirstFlipWithArea_readback {a b c d : Canonical}
    (crossing : DiagonalCrossing a b c d) (oldFirst oldSecond newFace : CoordinateTriangle)
    (oldFirstCycle : CyclicFace oldFirst a b c) (oldSecondCycle : CyclicFace oldSecond a c d)
    (newCycle : CyclicFace newFace a b d)
    (nonzero : coordinateTriangleArea newFace.first newFace.second newFace.third ≠ 0)
    (inside : InteriorPoint (point newFace.first) (point newFace.second) (point newFace.third)) :
    (crossing.classifyFirstFlipWithArea oldFirst oldSecond newFace oldFirstCycle oldSecondCycle newCycle
      nonzero inside).val =
      crossing.classifyFirstFlip oldFirst oldSecond newFace oldFirstCycle oldSecondCycle newCycle nonzero inside :=
  (rfl)

/-- The second strengthened classification retains the exact selected location. -/
theorem DiagonalCrossing.classifySecondFlipWithArea_readback {a b c d : Canonical}
    (crossing : DiagonalCrossing a b c d) (oldFirst oldSecond newFace : CoordinateTriangle)
    (oldFirstCycle : CyclicFace oldFirst a b c) (oldSecondCycle : CyclicFace oldSecond a c d)
    (newCycle : CyclicFace newFace b c d)
    (nonzero : coordinateTriangleArea newFace.first newFace.second newFace.third ≠ 0)
    (inside : InteriorPoint (point newFace.first) (point newFace.second) (point newFace.third)) :
    (crossing.classifySecondFlipWithArea oldFirst oldSecond newFace oldFirstCycle oldSecondCycle newCycle
      nonzero inside).val =
      crossing.classifySecondFlip oldFirst oldSecond newFace oldFirstCycle oldSecondCycle newCycle nonzero inside :=
  (rfl)

end Purelib.Geometry.Triangles.BoxRefinement
