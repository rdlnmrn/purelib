module

import Purelib.Geometry.Triangles.BoxRefinement.StrictOverlap
meta import Purelib.Geometry.Triangles.BoxRefinement.StrictOverlap

/-! Ordinary-import checks for positive interpolation from an original boundary point. -/

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Triangles
open Purelib.Geometry.Triangles.BoxRefinement.StrictOverlap

private def a : Point Rational := ⟨0, 0⟩
private def b : Point Rational := ⟨1, 0⟩
private def c : Point Rational := ⟨0, 1⟩
private def boundary : Point Rational := ⟨1 / 2, 1 / 2⟩

private def boundaryWeights : LiesOnTriangle.Weights boundary a b c :=
  ⟨⟨0, by decide⟩, ⟨1 / 2, by decide⟩, ⟨1 / 2, by decide⟩, by decide, by decide⟩

private def upper : InteriorPoint a b c :=
  InteriorPoint.ofWeights a b c (1 / 4) (1 / 4) (1 / 2)
    (by decide) (by decide) (by decide) (by decide)

private def lower : InteriorPoint a b c :=
  InteriorPoint.ofWeights a b c (1 / 4) (1 / 2) (1 / 4)
    (by decide) (by decide) (by decide) (by decide)

example : (interpolate boundaryWeights upper (1 / 2) (by decide) (by decide)).point =
    ⟨3 / 8, 1 / 2⟩ := by
  rewrite [interpolate_point]
  decide +kernel

example : (interpolate boundaryWeights lower (1 / 2) (by decide) (by decide)).point =
    ⟨1 / 2, 3 / 8⟩ := by
  rewrite [interpolate_point]
  decide +kernel

private theorem boundaryStrict : Box.unit.StrictContains
    (BoxSeparation.boxPoint boundary) := by
  change (0 : Rational) < 1 / 2 ∧ 1 / 2 < 1 ∧ 0 < 1 / 2 ∧ 1 / 2 < 1
  exact ⟨by decide, by decide, by decide, by decide⟩

private def remote : Point Rational := ⟨4, -3⟩

example : Box.unit.StrictContains
    (BoxSeparation.boxPoint (Affine.affineCombination
      (1 - boxStep Box.unit boundary remote) boundary
      (boxStep Box.unit boundary remote) remote)) :=
  boxStep_strict _ _ _ boundaryStrict

private theorem reversedMember : LiesOnTriangle boundary a c b :=
  LiesOnTriangle.ofWeights boundary a c b 0 (1 / 2) (1 / 2)
    (by decide) (by decide) (by decide) (by decide) (by decide)

example : Box.unit.StrictContains
    (BoxSeparation.boxPoint (boxInterior Box.unit
      reversedMember boundaryStrict).val.point) :=
  (boxInterior Box.unit reversedMember boundaryStrict).property

example : (boxInterior Box.unit reversedMember boundaryStrict).val.point =
    Affine.affineCombination
      (1 - boxStep Box.unit boundary (centroid a c b).point) boundary
      (boxStep Box.unit boundary (centroid a c b).point)
      (centroid a c b).point :=
  boxInterior_point _ reversedMember boundaryStrict

private theorem unitProper : Box.unit.Proper := by
  change (0 : Rational) < 1 ∧ (0 : Rational) < 1
  exact ⟨by decide, by decide⟩

private theorem areaNonzero :
    Determinant.positionDeterminant
      (Vector.displacement a b)
      (Vector.displacement a c) ≠ 0 := by decide

private theorem reversedAreaNonzero :
    Determinant.positionDeterminant
      (Vector.displacement a c)
      (Vector.displacement a b) ≠ 0 := by decide

private def belowPoint : Point Rational := ⟨3 / 4, 1 / 8⟩
private def abovePoint : Point Rational := ⟨1 / 8, 3 / 4⟩

private theorem belowMember : LiesOnTriangle belowPoint a b c :=
  LiesOnTriangle.ofWeights belowPoint a b c (1 / 8) (3 / 4) (1 / 8)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem aboveMember : LiesOnTriangle abovePoint a c b :=
  LiesOnTriangle.ofWeights abovePoint a c b (1 / 8) (3 / 4) (1 / 8)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem belowStrict : Box.unit.StrictContains (BoxSeparation.boxPoint belowPoint) := by
  change (0 : Rational) < 3 / 4 ∧ 3 / 4 < 1 ∧ 0 < 1 / 8 ∧ 1 / 8 < 1
  exact ⟨by decide, by decide, by decide, by decide⟩

private theorem aboveStrict : Box.unit.StrictContains (BoxSeparation.boxPoint abovePoint) := by
  change (0 : Rational) < 1 / 8 ∧ 1 / 8 < 1 ∧ 0 < 3 / 4 ∧ 3 / 4 < 1
  exact ⟨by decide, by decide, by decide, by decide⟩

private theorem boundaryMember : LiesOnTriangle boundary a b c :=
  LiesOnTriangle.ofWeights boundary a b c 0 (1 / 2) (1 / 2)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private def halfTag {box : Box} {point a b c : Point Rational} : BoxOverlap box point a b c → Bool
  | .below .. => false
  | .above .. => true

/-- info: [false, true, false] -/
#guard_msgs in
#eval [halfTag (boxOverlap Box.unit unitProper areaNonzero belowMember belowStrict),
  halfTag (boxOverlap Box.unit unitProper reversedAreaNonzero aboveMember aboveStrict),
  halfTag (boxOverlap Box.unit unitProper areaNonzero boundaryMember boundaryStrict)]
