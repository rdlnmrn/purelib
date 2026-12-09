module
import Purelib.Data.Rat.Fraction.Order.Field

public import Purelib.Geometry.Triangles.InteriorPoint
public import Purelib.Geometry.Triangles.Containment.Decision
public import Purelib.Geometry.Triangles.BoxSeparation
public import Purelib.Geometry.Triangles.BoxSeparation.Diagonal
import Purelib.Geometry.Rational.Box.Convex
import Purelib.Geometry.Rational.Box.Interior.Transport
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Interior perturbations of a triangle member

A closed member and an original positive barycentric point determine a
positive barycentric point at each positive, subunit interpolation parameter.
The operation retains the original member and the actual affine interpolation.
-/

public section

namespace Purelib.Geometry.Triangles.BoxRefinement.StrictOverlap

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Plane.Point.Vector (displacement)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)

attribute [local instance high] Purelib.Algebra.Group.Negation.subNegZeroMonoid

/-- Recover executable original-vertex weights from a certified closed member.

The decision computes the weights and its rejection branch contradicts the
supplied membership proof; no witness is extracted from that proposition.
-/
def memberWeights {point a b c : Point Rational} (member : LiesOnTriangle point a b c) :
    LiesOnTriangle.Weights point a b c :=
  match LiesOnTriangle.decideMembership point a b c with
  | .inside weights => weights
  | .outside outside => (outside member).elim

/-- Interpolate a closed member towards a retained interior point of the same triangle.

For every positive parameter at most one, the computed weights are strictly
positive. The retained point is the original affine combination of the closed
member and the supplied interior point.
-/
def interpolate {point a b c : Point Rational} (weights : LiesOnTriangle.Weights point a b c)
    (interior : InteriorPoint a b c) (time : Rational) (positive : 0 < time)
    (upper : time ≤ 1) : InteriorPoint a b c where
  firstEntry := ⟨(1 - time) * weights.firstWeight + time * interior.firstWeight,
    Arithmetic.add_pos_of_nonneg_of_pos_direct
      (Arithmetic.mul_nonneg_direct (Arithmetic.sub_nonneg_direct upper) weights.firstNonnegative)
      (Arithmetic.mul_pos_direct positive interior.firstPositive)⟩
  secondEntry := ⟨(1 - time) * weights.secondWeight + time * interior.secondWeight,
    Arithmetic.add_pos_of_nonneg_of_pos_direct
      (Arithmetic.mul_nonneg_direct (Arithmetic.sub_nonneg_direct upper) weights.secondNonnegative)
      (Arithmetic.mul_pos_direct positive interior.secondPositive)⟩
  thirdEntry := ⟨(1 - time) * weights.thirdWeight + time * interior.thirdWeight,
    Arithmetic.add_pos_of_nonneg_of_pos_direct
      (Arithmetic.mul_nonneg_direct (Arithmetic.sub_nonneg_direct upper) weights.thirdNonnegative)
      (Arithmetic.mul_pos_direct positive interior.thirdPositive)⟩
  normalized := by
    calc
      _ = (1 - time) * (weights.firstWeight + weights.secondWeight + weights.thirdWeight) +
          time * (interior.firstWeight + interior.secondWeight + interior.thirdWeight) := by ring1
      _ = 1 := by rewrite [weights.normalized, interior.normalized]; ring1
  point := Affine.affineCombination (1 - time) point time interior.point
  point_eq := by
    calc
      _ = Affine.affineCombination (1 - time)
          (Affine.affineCombinationThree weights.firstWeight a weights.secondWeight b
            weights.thirdWeight c) time interior.point :=
        congrArg (fun p => Affine.affineCombination (1 - time) p time interior.point)
          weights.readback.symm
      _ = Affine.affineCombination (1 - time)
          (Affine.affineCombinationThree weights.firstWeight a weights.secondWeight b
            weights.thirdWeight c) time
          (Affine.affineCombinationThree interior.firstWeight a interior.secondWeight b
            interior.thirdWeight c) :=
        congrArg (fun p => Affine.affineCombination (1 - time)
          (Affine.affineCombinationThree weights.firstWeight a weights.secondWeight b
            weights.thirdWeight c) time p) interior.point_eq
      _ = _ := by
        apply Point.ext <;> dsimp only [Affine.affineCombination, Affine.affineCombinationThree] <;> ring1

/-- The perturbation retains the original member-to-interior interpolation exactly. -/
theorem interpolate_point {point a b c : Point Rational} (weights : LiesOnTriangle.Weights point a b c)
    (interior : InteriorPoint a b c) (time : Rational) (positive : 0 < time)
    (upper : time ≤ 1) :
    (interpolate weights interior time positive upper).point =
      Affine.affineCombination (1 - time) point time interior.point := by rfl

/-- The same perturbation stays in the original box when its target lies in the closed box.

The starting point is strictly interior, and a parameter strictly below one
keeps all four original box inequalities strict, even for a boundary target.
-/
theorem interpolate_strict_box {point a b c : Point Rational}
    (weights : LiesOnTriangle.Weights point a b c) (interior : InteriorPoint a b c)
    (box : Box)
    (start : box.StrictContains (BoxSeparation.boxPoint point))
    (target : box.Contains (BoxSeparation.boxPoint interior.point))
    (time : Rational) (positive : 0 < time) (upper : time < 1) :
    box.StrictContains (BoxSeparation.boxPoint
      (interpolate weights interior time positive upper.le).point) := by
  change box.StrictContains ⟨(1 - time) * point.x + time * interior.point.x,
    (1 - time) * point.y + time * interior.point.y⟩
  exact Box.strictContains_affine start target positive.le upper

/-- A common nonnegative bound for both original coordinate displacements. -/
def displacementBound (point target : Point Rational) : Rational :=
  max (Fraction.abs (target.x - point.x)) (Fraction.abs (target.y - point.y))

/-- A positive rational interpolation step controlled by the original box and target. -/
def boxStep (box : Box) (point target : Point Rational) : Rational :=
  min (1 / 2) (Box.Interior.strictCoordinateGap box (BoxSeparation.boxPoint point) /
    (displacementBound point target + 1))

private theorem displacement_nonnegative (point target : Point Rational) :
    0 ≤ displacementBound point target :=
  (Arithmetic.abs_nonneg_direct _).trans (Basic.le_max_left _ _)

/-- The box step is strictly positive and strictly less than one. -/
theorem boxStep_bounds (box : Box) (point target : Point Rational)
    (inside : box.StrictContains (BoxSeparation.boxPoint point)) :
    0 < boxStep box point target ∧ boxStep box point target < 1 := by
  have den : 0 < displacementBound point target + 1 :=
    Arithmetic.add_pos_of_nonneg_of_pos_direct (displacement_nonnegative point target) (by decide)
  constructor
  · exact Basic.lt_min (by decide) (Field.div_pos_direct (Box.Interior.strictCoordinateGap_pos inside) den)
  · exact (Basic.min_le_left _ _).trans_lt (by decide)

private theorem boxStep_cost (box : Box) (point target : Point Rational)
    (inside : box.StrictContains (BoxSeparation.boxPoint point)) :
    displacementBound point target * boxStep box point target <
      Box.Interior.strictCoordinateGap box (BoxSeparation.boxPoint point) := by
  have bound : boxStep box point target ≤
      min 1 (Box.Interior.strictCoordinateGap box (BoxSeparation.boxPoint point) /
        (displacementBound point target + 1)) :=
    Basic.le_min ((Basic.min_le_left _ _).trans (by decide)) (Basic.min_le_right _ _)
  exact (Arithmetic.mul_le_mul_of_nonneg_left_direct bound
    (displacement_nonnegative point target)).trans_lt
      (Field.mul_min_one_div_lt (displacement_nonnegative point target)
        (Box.Interior.strictCoordinateGap_pos inside))

/-- The selected interpolation remains strict in the original box for any rational target.

The target need not lie in the box. The computed positive step pays the four
original coordinate clearances against both signed coordinate displacements.
-/
theorem boxStep_strict (box : Box) (point target : Point Rational)
    (inside : box.StrictContains (BoxSeparation.boxPoint point)) :
    box.StrictContains (BoxSeparation.boxPoint
      (Affine.affineCombination (1 - boxStep box point target) point
        (boxStep box point target) target)) := by
  let t := boxStep box point target
  let gap := Box.Interior.strictCoordinateGap box (BoxSeparation.boxPoint point)
  let cost := displacementBound point target
  have tNonnegative : 0 ≤ t := (boxStep_bounds box point target inside).1.le
  have costBound : cost * t < gap := boxStep_cost box point target inside
  have dx : target.x - point.x ≤ cost :=
    (Basic.le_max_left _ _).trans (Basic.le_max_left _ _)
  have ndx : -(target.x - point.x) ≤ cost :=
    (Basic.le_max_right _ _).trans (Basic.le_max_left _ _)
  have dy : target.y - point.y ≤ cost :=
    (Basic.le_max_left _ _).trans (Basic.le_max_right _ _)
  have ndy : -(target.y - point.y) ≤ cost :=
    (Basic.le_max_right _ _).trans (Basic.le_max_right _ _)
  have bound {value : Rational} (hle : value ≤ cost) : t * value ≤ cost * t := by
    have weak := Arithmetic.mul_le_mul_of_nonneg_right_direct hle tNonnegative
    have commute : t * value = value * t := by ring1
    exact commute.trans_le weak
  apply Box.Interior.strictContains_of_near costBound
  change -(cost * t) ≤ ((1 - t) * point.x + t * target.x) - point.x ∧
    ((1 - t) * point.x + t * target.x) - point.x ≤ cost * t ∧
    -(cost * t) ≤ ((1 - t) * point.y + t * target.y) - point.y ∧
    ((1 - t) * point.y + t * target.y) - point.y ≤ cost * t
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := Arithmetic.neg_le_neg_direct (bound ndx)
    calc
      _ ≤ -(t * (-(target.x - point.x))) := h
      _ = ((1 - t) * point.x + t * target.x) - point.x := by ring1
  · calc
      _ = t * (target.x - point.x) := by ring1
      _ ≤ _ := bound dx
  · have h := Arithmetic.neg_le_neg_direct (bound ndy)
    calc
      _ ≤ -(t * (-(target.y - point.y))) := h
      _ = ((1 - t) * point.y + t * target.y) - point.y := by ring1
  · calc
      _ = t * (target.y - point.y) := by ring1
      _ ≤ _ := bound dy

/-- The original triangle's equal-weight rational interior point. -/
@[expose] def centroid (a b c : Point Rational) : InteriorPoint a b c :=
  InteriorPoint.ofWeights a b c (1 / 3) (1 / 3) (1 / 3)
    (by decide) (by decide) (by decide) (by decide)

/-- A positive barycentric point of the original triangle strictly inside the original box.

The selected point follows the segment from the supplied closed member to the
original triangle's equal-weight interior point. The box step is computed
from that same starting point, target and box; no containment of the target is
assumed. Both triangle orientations are admitted.
-/
def boxInterior (box : Box) {point a b c : Point Rational}
    (member : LiesOnTriangle point a b c)
    (inside : box.StrictContains (BoxSeparation.boxPoint point)) :
    {value : InteriorPoint a b c // box.StrictContains (BoxSeparation.boxPoint value.point)} := by
  let center := centroid a b c
  let time := boxStep box point center.point
  have timeBounds : 0 < time ∧ time < 1 := boxStep_bounds box point center.point inside
  let value := interpolate (memberWeights member) center time timeBounds.1 timeBounds.2.le
  refine ⟨value, ?_⟩
  have reading := interpolate_point (memberWeights member) center time timeBounds.1 timeBounds.2.le
  have strict := boxStep_strict box point center.point inside
  change box.StrictContains (BoxSeparation.boxPoint value.point)
  rw [reading]
  exact strict

/-- The box-interior point is the selected affine step from the supplied original point. -/
theorem boxInterior_point (box : Box) {point a b c : Point Rational}
    (member : LiesOnTriangle point a b c)
    (inside : box.StrictContains (BoxSeparation.boxPoint point)) :
    (boxInterior box member inside).val.point =
      Affine.affineCombination (1 - boxStep box point (centroid a b c).point) point
        (boxStep box point (centroid a b c).point) (centroid a b c).point := by
  exact interpolate_point (memberWeights member) (centroid a b c)
    (boxStep box point (centroid a b c).point)
    (boxStep_bounds box point (centroid a b c).point inside).1
    (boxStep_bounds box point (centroid a b c).point inside).2.le

/-- The signed side of the ascending diagonal of the original box. -/
def diagonalSide (box : Box) (point : Point Rational) : Rational :=
  (box.xUpper - box.xLower) * (point.y - box.yLower) -
    (box.yUpper - box.yLower) * (point.x - box.xLower)

private theorem first_vertex (a b c : Point Rational) : LiesOnTriangle a a b c := by
  refine LiesOnTriangle.ofWeights a a b c 1 0 0 (by decide) (by decide) (by decide) (by decide) ?_
  apply Point.ext <;> dsimp only [Affine.affineCombinationThree] <;> ring1

private theorem second_vertex (a b c : Point Rational) : LiesOnTriangle b a b c := by
  refine LiesOnTriangle.ofWeights b a b c 0 1 0 (by decide) (by decide) (by decide) (by decide) ?_
  apply Point.ext <;> dsimp only [Affine.affineCombinationThree] <;> ring1

private theorem third_vertex (a b c : Point Rational) : LiesOnTriangle c a b c := by
  refine LiesOnTriangle.ofWeights c a b c 0 0 1 (by decide) (by decide) (by decide) (by decide) ?_
  apply Point.ext <;> dsimp only [Affine.affineCombinationThree] <;> ring1

private theorem some_vertex_off_diagonal (box : Box) (proper : box.Proper) (a b c : Point Rational)
    (nonzero : positionDeterminant (displacement a b) (displacement a c) ≠ 0)
    (firstZero : diagonalSide box a = 0) (secondZero : diagonalSide box b = 0) :
    diagonalSide box c ≠ 0 := by
  intro thirdZero
  have identity : (box.xUpper - box.xLower) *
      positionDeterminant (displacement a b) (displacement a c) =
      (b.x - a.x) * (diagonalSide box c - diagonalSide box a) -
        (c.x - a.x) * (diagonalSide box b - diagonalSide box a) := by
    unfold diagonalSide positionDeterminant displacement
    ring1
  have productZero : (box.xUpper - box.xLower) *
      positionDeterminant (displacement a b) (displacement a c) = 0 := by
    rewrite [identity, firstZero, secondZero, thirdZero]
    ring1
  exact (Fraction.mul_ne_zero (Arithmetic.sub_pos_direct proper.1).ne' nonzero) productZero

/-- Select an actual original triangle vertex away from the proper box diagonal.

The original nonzero signed coordinate area and positive box width exclude all
three vertices lying on that line, regardless of triangle orientation.
-/
def offDiagonalVertex (box : Box) (proper : box.Proper) (a b c : Point Rational)
    (nonzero : positionDeterminant (displacement a b) (displacement a c) ≠ 0) :
    {point : Point Rational // LiesOnTriangle point a b c ∧ diagonalSide box point ≠ 0} := by
  if first : diagonalSide box a ≠ 0 then
    exact ⟨a, first_vertex a b c, first⟩
  else if second : diagonalSide box b ≠ 0 then
    exact ⟨b, second_vertex a b c, second⟩
  else
    have firstZero : diagonalSide box a = 0 := by
      by_cases h : diagonalSide box a = 0
      · exact h
      · exact (first h).elim
    have secondZero : diagonalSide box b = 0 := by
      by_cases h : diagonalSide box b = 0
      · exact h
      · exact (second h).elim
    exact ⟨c, third_vertex a b c, some_vertex_off_diagonal box proper a b c nonzero firstZero secondZero⟩

/-- Diagonal side is affine along the original segment. -/
theorem diagonalSide_affine (box : Box) (first last : Point Rational) (time : Rational) :
    diagonalSide box (Affine.affineCombination (1 - time) first time last) =
      (1 - time) * diagonalSide box first + time * diagonalSide box last := by
  unfold diagonalSide Affine.affineCombination
  ring1

/-- Move an original triangle interior point off the actual box diagonal.

The input and result retain strictly positive original-triangle weights and
strict membership in the same box. A point already off the diagonal is kept;
otherwise the procedure moves towards a selected original vertex using the
same box-safe step. Both triangle orientations are admitted.
-/
def avoidDiagonal (box : Box) (proper : box.Proper) {a b c : Point Rational}
    (nonzero : positionDeterminant (displacement a b) (displacement a c) ≠ 0)
    (seed : InteriorPoint a b c) (inside : box.StrictContains (BoxSeparation.boxPoint seed.point)) :
    {value : InteriorPoint a b c // box.StrictContains (BoxSeparation.boxPoint value.point) ∧
      diagonalSide box value.point ≠ 0} := by
  if off : diagonalSide box seed.point ≠ 0 then
    exact ⟨seed, inside, off⟩
  else
    have on : diagonalSide box seed.point = 0 := by
      by_cases h : diagonalSide box seed.point = 0
      · exact h
      · exact (off h).elim
    let vertex := offDiagonalVertex box proper a b c nonzero
    let time := boxStep box seed.point vertex.val
    have bounds : 0 < time ∧ time < 1 := boxStep_bounds box seed.point vertex.val inside
    have complement : 0 < 1 - time := Arithmetic.sub_pos_direct bounds.2
    have complementBound : 1 - time ≤ 1 := by
      have bound := Arithmetic.sub_le_sub_left_direct bounds.1.le (1 : Rational)
      exact bound.trans_eq (by ring1)
    let value := interpolate (memberWeights vertex.property.1) seed (1 - time) complement complementBound
    have reading : value.point = Affine.affineCombination (1 - time) seed.point time vertex.val := by
      have original := interpolate_point (memberWeights vertex.property.1) seed (1 - time)
        complement complementBound
      apply original.trans
      apply Point.ext <;> dsimp only [Affine.affineCombination] <;> ring1
    have stays : box.StrictContains (BoxSeparation.boxPoint value.point) := by
      rw [reading]
      exact boxStep_strict box seed.point vertex.val inside
    have sideReading : diagonalSide box value.point = time * diagonalSide box vertex.val := by
      rw [reading, diagonalSide_affine, on]
      ring1
    have away : diagonalSide box value.point ≠ 0 := by
      intro zero
      exact (Fraction.mul_ne_zero bounds.1.ne' vertex.property.2) (sideReading.symm.trans zero)
    exact ⟨value, stays, away⟩

/-- Construct a triangle-interior point strictly inside the box and away from its diagonal.

Both successive steps retain the original triangle and box; the first begins
at the supplied closed member, and the second is used only on the diagonal.
-/
def boxInteriorOffDiagonal (box : Box) (proper : box.Proper) {point a b c : Point Rational}
    (nonzero : positionDeterminant (displacement a b) (displacement a c) ≠ 0)
    (member : LiesOnTriangle point a b c)
    (inside : box.StrictContains (BoxSeparation.boxPoint point)) :
    {value : InteriorPoint a b c // box.StrictContains (BoxSeparation.boxPoint value.point) ∧
      diagonalSide box value.point ≠ 0} :=
  avoidDiagonal box proper nonzero (boxInterior box member inside).val (boxInterior box member inside).property

set_option genInjectivity false in
/-- A strict point of the original triangle and one of the two original box halves. -/
inductive BoxOverlap (box : Box) (point a b c : Point Rational) where
  /-- The point lies in the lower-right diagonal half. -/
  | below (member : LiesOnTriangle point a b c)
      (inside : box.StrictContains (BoxSeparation.boxPoint point))
      (triangle : InteriorPoint a b c)
      (half : InteriorPoint (Crossing.Chain.point (Box.Gaussian.Corners.lowerLeft box))
        (Crossing.Chain.point (Box.Gaussian.Corners.lowerRight box))
        (Crossing.Chain.point (Box.Gaussian.Corners.upperRight box)))
      (same : half.point = triangle.point) : BoxOverlap box point a b c
  /-- The point lies in the upper-left diagonal half. -/
  | above (member : LiesOnTriangle point a b c)
      (inside : box.StrictContains (BoxSeparation.boxPoint point))
      (triangle : InteriorPoint a b c)
      (half : InteriorPoint (Crossing.Chain.point (Box.Gaussian.Corners.lowerLeft box))
        (Crossing.Chain.point (Box.Gaussian.Corners.upperRight box))
        (Crossing.Chain.point (Box.Gaussian.Corners.upperLeft box)))
      (same : half.point = triangle.point) : BoxOverlap box point a b c

constructive_injectivity BoxOverlap

/-- Construct a strict overlap with an actual original diagonal half.

The supplied closed triangle member starts the perturbation, and a diagonal
tie is resolved by moving toward an original vertex off that line. Nonzero
signed area permits either orientation of the original triangle.
-/
def boxOverlap (box : Box) (proper : box.Proper) {point a b c : Point Rational}
    (nonzero : positionDeterminant (displacement a b) (displacement a c) ≠ 0)
    (member : LiesOnTriangle point a b c)
    (inside : box.StrictContains (BoxSeparation.boxPoint point)) : BoxOverlap box point a b c := by
  let value := boxInteriorOffDiagonal box proper nonzero member inside
  have side_eq : Crossing.side value.val.point
      (Crossing.Chain.point (Box.Gaussian.Corners.lowerLeft box))
      (Crossing.Chain.point (Box.Gaussian.Corners.upperRight box)) =
      diagonalSide box value.val.point := by
    dsimp only [Crossing.side, Crossing.Chain.point, Box.Gaussian.Corners.lowerLeft,
      Box.Gaussian.Corners.upperRight, displacement, positionDeterminant,
      Purelib.Data.Gaussian.Components.Basic.point, diagonalSide]
    ring1
  match BoxSeparation.classifyDiagonal box proper value.val.point value.property.1 with
  | .below _ half same => exact .below member inside value.val half same
  | .above _ half same => exact .above member inside value.val half same
  | .tie zero => exact (value.property.2 (side_eq.symm.trans zero)).elim

end Purelib.Geometry.Triangles.BoxRefinement.StrictOverlap
