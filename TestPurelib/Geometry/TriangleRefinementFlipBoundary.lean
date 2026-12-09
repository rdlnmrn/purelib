module

import Purelib.Geometry.Triangles.BoxRefinement.FlipBoundary
meta import Purelib.Geometry.Triangles.BoxRefinement.FlipBoundary

/-! Ordinary-import regressions for the original bounded diagonal flip. -/

namespace TestPurelib.Geometry.TriangleRefinementFlipBoundary

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Plane.Point.Vector (displacement)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Triangles
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Geometry.Triangles.Crossing.Chain (point)

private def a : Canonical := ⟨0, 0⟩
private def b : Canonical := ⟨1, 0⟩
private def c : Canonical := ⟨2, 0⟩
private def d : Canonical := ⟨0, 2⟩

/-- The second diagonal starts at the actual old-diagonal midpoint. -/
private def atSecondStart : DiagonalCrossing a b c d :=
  ⟨b, ⟨1 / 2, by decide, by decide, by decide⟩, ⟨0, by decide, by decide, by decide⟩⟩

/-- Equal positive weights select a point in the first new face. -/
private def firstInside : InteriorPoint (point a) (point b) (point d) :=
  InteriorPoint.ofWeights _ _ _ (1 / 2) (1 / 4) (1 / 4)
    (by decide) (by decide) (by decide) (by decide)

/-- The public vertex swap preserves the original strict point. -/
example : (swapLast firstInside).point = firstInside.point := swapLast_point firstInside

/-- Equal positive weights select a point in the second new face. -/
private def secondInside : InteriorPoint (point b) (point c) (point d) :=
  InteriorPoint.ofWeights _ _ _ (1 / 2) (1 / 4) (1 / 4)
    (by decide) (by decide) (by decide) (by decide)

/-- The first new face classifies against the original faces at a second-parameter endpoint. -/
example := atSecondStart.classifyFirstNew (by decide) firstInside

/-- The second new face uses the same original crossing and point. -/
example := atSecondStart.classifySecondNew (by decide) secondInside

/-- Reversing the second diagonal gives its other endpoint and the opposite orientation. -/
private def atSecondEnd : DiagonalCrossing a d c b :=
  ⟨b, ⟨1 / 2, by decide, by decide, by decide⟩, ⟨1, by decide, by decide, by decide⟩⟩

private def reversedFirstInside : InteriorPoint (point a) (point d) (point b) :=
  InteriorPoint.ofWeights _ _ _ (1 / 2) (1 / 4) (1 / 4)
    (by decide) (by decide) (by decide) (by decide)

private def reversedSecondInside : InteriorPoint (point d) (point c) (point b) :=
  InteriorPoint.ofWeights _ _ _ (1 / 2) (1 / 4) (1 / 4)
    (by decide) (by decide) (by decide) (by decide)

/-- Both new occurrences remain available with reversed orientation. -/
example := atSecondEnd.classifyFirstNew (by decide) reversedFirstInside
example := atSecondEnd.classifySecondNew (by decide) reversedSecondInside

private def left : Canonical := ⟨-1, 0⟩
private def right : Canonical := ⟨1, 0⟩
private def top : Canonical := ⟨0, 2⟩

/-- The first old-diagonal endpoint is the crossing; the second new face is nonzero. -/
private def atFirstStart : DiagonalCrossing a left top right :=
  ⟨a, ⟨0, by decide, by decide, by decide⟩, ⟨1 / 2, by decide, by decide, by decide⟩⟩

private def startInside : InteriorPoint (point left) (point top) (point right) :=
  InteriorPoint.ofWeights _ _ _ (1 / 2) (1 / 4) (1 / 4)
    (by decide) (by decide) (by decide) (by decide)

example := atFirstStart.classifySecondNew (by decide) startInside

/-- The last old-diagonal endpoint is the crossing; the first new face is nonzero. -/
private def atFirstEnd : DiagonalCrossing top left a right :=
  ⟨a, ⟨1, by decide, by decide, by decide⟩, ⟨1 / 2, by decide, by decide, by decide⟩⟩

private def endInside : InteriorPoint (point top) (point left) (point right) :=
  InteriorPoint.ofWeights _ _ _ (1 / 2) (1 / 4) (1 / 4)
    (by decide) (by decide) (by decide) (by decide)

example := atFirstEnd.classifyFirstNew (by decide) endInside

/-- The same endpoint crossing with the new diagonal reversed has the opposite orientation. -/
private def atFirstStartReverse : DiagonalCrossing a right top left :=
  ⟨a, ⟨0, by decide, by decide, by decide⟩, ⟨1 / 2, by decide, by decide, by decide⟩⟩

private def startInsideReverse : InteriorPoint (point right) (point top) (point left) :=
  InteriorPoint.ofWeights _ _ _ (1 / 2) (1 / 4) (1 / 4)
    (by decide) (by decide) (by decide) (by decide)

example := atFirstStartReverse.classifySecondNew (by decide) startInsideReverse

private def atFirstEndReverse : DiagonalCrossing top right a left :=
  ⟨a, ⟨1, by decide, by decide, by decide⟩, ⟨1 / 2, by decide, by decide, by decide⟩⟩

private def endInsideReverse : InteriorPoint (point top) (point right) (point left) :=
  InteriorPoint.ofWeights _ _ _ (1 / 2) (1 / 4) (1 / 4)
    (by decide) (by decide) (by decide) (by decide)

example := atFirstEndReverse.classifyFirstNew (by decide) endInsideReverse

private def squareB : Canonical := ⟨2, 0⟩
private def squareC : Canonical := ⟨2, 2⟩

/-- The two square diagonals meet strictly at their common original midpoint. -/
private def squareCrossing : DiagonalCrossing a squareB squareC d :=
  ⟨⟨1, 1⟩, ⟨1 / 2, by decide, by decide, by decide⟩, ⟨1 / 2, by decide, by decide, by decide⟩⟩

/-- This strict new-face point is on the original diagonal. -/
private def squareFirstInside : InteriorPoint (point a) (point squareB) (point d) :=
  InteriorPoint.ofWeights _ _ _ (1 / 2) (1 / 4) (1 / 4)
    (by decide) (by decide) (by decide) (by decide)

private def squareSecondInside : InteriorPoint (point squareB) (point squareC) (point d) :=
  InteriorPoint.ofWeights _ _ _ (1 / 4) (1 / 2) (1 / 4)
    (by decide) (by decide) (by decide) (by decide)

example := squareCrossing.classifyFirstNew (by decide) squareFirstInside
example := squareCrossing.classifySecondNew (by decide) squareSecondInside

/-- The first query's actual diagonal parameter and coordinate are retained. -/
example : Affine.affineCombination (1 - (1 / 4 : Rational)) (point a) (1 / 4) (point squareC) =
    squareFirstInside.point := by decide

/-- Each cyclic presentation is classified using its actual replacement occurrence. -/
example := squareCrossing.classifyFirstOccurrence ⟨a, squareB, d⟩ (.inl rfl)
  (by decide) squareFirstInside
example := squareCrossing.classifyFirstOccurrence ⟨squareB, d, a⟩ (.inr (.inl rfl))
  (by decide) squareFirstInside.rotate
example := squareCrossing.classifyFirstOccurrence ⟨d, a, squareB⟩ (.inr (.inr rfl))
  (by decide) squareFirstInside.rotate.rotate
example := squareCrossing.classifySecondOccurrence ⟨squareB, squareC, d⟩ (.inl rfl)
  (by decide) squareSecondInside
example := squareCrossing.classifySecondOccurrence ⟨squareC, d, squareB⟩ (.inr (.inl rfl))
  (by decide) squareSecondInside.rotate
example := squareCrossing.classifySecondOccurrence ⟨d, squareB, squareC⟩ (.inr (.inr rfl))
  (by decide) squareSecondInside.rotate.rotate

/-- Read which original face or bounded diagonal the executable classifier selected. -/
private def locationTag {a b c d : Canonical} {query : Purelib.Geometry.Plane.Point Rational} :
    OldDiagonalLocation a b c d query → Nat
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

/-- info: [1, 1, 0, 0, 0, 2, 0, 2, 2, 2] -/
#guard_msgs in
#eval [locationTag (atSecondStart.classifyFirstNew (by decide) firstInside),
  locationTag (atSecondStart.classifySecondNew (by decide) secondInside),
  locationTag (atSecondEnd.classifyFirstNew (by decide) reversedFirstInside),
  locationTag (atSecondEnd.classifySecondNew (by decide) reversedSecondInside),
  locationTag (atFirstStart.classifySecondNew (by decide) startInside),
  locationTag (atFirstEnd.classifyFirstNew (by decide) endInside),
  locationTag (atFirstStartReverse.classifySecondNew (by decide) startInsideReverse),
  locationTag (atFirstEndReverse.classifyFirstNew (by decide) endInsideReverse),
  locationTag (squareCrossing.classifyFirstNew (by decide) squareFirstInside),
  locationTag (squareCrossing.classifySecondNew (by decide) squareSecondInside)]

/-- The actual old and new occurrences may use different cyclic presentations. -/
example := squareCrossing.classifyFirstFlip
  ⟨squareB, squareC, a⟩ ⟨d, a, squareC⟩ ⟨squareB, d, a⟩
  (.inr (.inl rfl)) (.inr (.inr rfl)) (.inr (.inl rfl))
  (by decide) squareFirstInside.rotate

example := squareCrossing.classifySecondFlip
  ⟨squareB, squareC, a⟩ ⟨d, a, squareC⟩ ⟨d, squareB, squareC⟩
  (.inr (.inl rfl)) (.inr (.inr rfl)) (.inr (.inr rfl))
  (by decide) squareSecondInside.rotate.rotate

private def firstSideInside : InteriorPoint (point a) (point squareB) (point d) :=
  InteriorPoint.ofWeights _ _ _ (1 / 4) (1 / 2) (1 / 4)
    (by decide) (by decide) (by decide) (by decide)

private def secondSideInside : InteriorPoint (point a) (point squareB) (point d) :=
  InteriorPoint.ofWeights _ _ _ (1 / 4) (1 / 4) (1 / 2)
    (by decide) (by decide) (by decide) (by decide)

private def faceLocationTag {first second : Purelib.Topology.Mesh.CoordinateTriangulation.CoordinateTriangle}
    {a c : Canonical} {query : Purelib.Geometry.Plane.Point Rational} : OldFaceLocation first second a c query → Nat
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

/-- info: [0, 1, 2] -/
#guard_msgs in
#eval [faceLocationTag (squareCrossing.classifyFirstFlip
    ⟨squareB, squareC, a⟩ ⟨d, a, squareC⟩ ⟨squareB, d, a⟩
    (.inr (.inl rfl)) (.inr (.inr rfl)) (.inr (.inl rfl)) (by decide) firstSideInside.rotate),
  faceLocationTag (squareCrossing.classifyFirstFlip
    ⟨squareB, squareC, a⟩ ⟨d, a, squareC⟩ ⟨d, a, squareB⟩
    (.inr (.inl rfl)) (.inr (.inr rfl)) (.inr (.inr rfl)) (by decide) secondSideInside.rotate.rotate),
  faceLocationTag (squareCrossing.classifySecondFlip
    ⟨squareB, squareC, a⟩ ⟨d, a, squareC⟩ ⟨d, squareB, squareC⟩
    (.inr (.inl rfl)) (.inr (.inr rfl)) (.inr (.inr rfl)) (by decide) squareSecondInside.rotate.rotate)]

/-- The strengthened result certifies the selected old face and retains the original location. -/
example := squareCrossing.classifyFirstFlipWithArea
  ⟨squareB, squareC, a⟩ ⟨d, a, squareC⟩ ⟨squareB, d, a⟩
  (.inr (.inl rfl)) (.inr (.inr rfl)) (.inr (.inl rfl))
  (by decide) firstSideInside.rotate

example := squareCrossing.classifySecondFlipWithArea
  ⟨squareB, squareC, a⟩ ⟨d, a, squareC⟩ ⟨d, squareB, squareC⟩
  (.inr (.inl rfl)) (.inr (.inr rfl)) (.inr (.inr rfl))
  (by decide) squareSecondInside.rotate.rotate

example := squareCrossing.classifyFirstFlipWithArea_readback
  ⟨squareB, squareC, a⟩ ⟨d, a, squareC⟩ ⟨squareB, d, a⟩
  (.inr (.inl rfl)) (.inr (.inr rfl)) (.inr (.inl rfl))
  (by decide) firstSideInside.rotate

example := squareCrossing.classifySecondFlipWithArea_readback
  ⟨squareB, squareC, a⟩ ⟨d, a, squareC⟩ ⟨d, squareB, squareC⟩
  (.inr (.inl rfl)) (.inr (.inr rfl)) (.inr (.inr rfl))
  (by decide) squareSecondInside.rotate.rotate

/-- Both endpoint crossings still classify through the nonzero-area contract. -/
example := atFirstStart.classifySecondFlipWithArea
  ⟨a, left, top⟩ ⟨a, top, right⟩ ⟨left, top, right⟩
  (.inl rfl) (.inl rfl) (.inl rfl) (by decide) startInside

example := atFirstEnd.classifyFirstFlipWithArea
  ⟨top, left, a⟩ ⟨top, a, right⟩ ⟨top, left, right⟩
  (.inl rfl) (.inl rfl) (.inl rfl) (by decide) endInside

example := atSecondStart.classifyFirstFlipWithArea
  ⟨a, b, c⟩ ⟨a, c, d⟩ ⟨a, b, d⟩
  (.inl rfl) (.inl rfl) (.inl rfl) (by decide) firstInside

example := atSecondEnd.classifySecondFlipWithArea
  ⟨a, d, c⟩ ⟨a, c, b⟩ ⟨d, c, b⟩
  (.inl rfl) (.inl rfl) (.inl rfl) (by decide) reversedSecondInside

/-- info: [0, 1, 2] -/
#guard_msgs in
#eval [faceLocationTag (squareCrossing.classifyFirstFlipWithArea
    ⟨squareB, squareC, a⟩ ⟨d, a, squareC⟩ ⟨squareB, d, a⟩
    (.inr (.inl rfl)) (.inr (.inr rfl)) (.inr (.inl rfl)) (by decide) firstSideInside.rotate).val,
  faceLocationTag (squareCrossing.classifyFirstFlipWithArea
    ⟨squareB, squareC, a⟩ ⟨d, a, squareC⟩ ⟨d, a, squareB⟩
    (.inr (.inl rfl)) (.inr (.inr rfl)) (.inr (.inr rfl)) (by decide) secondSideInside.rotate.rotate).val,
  faceLocationTag (squareCrossing.classifySecondFlipWithArea
    ⟨squareB, squareC, a⟩ ⟨d, a, squareC⟩ ⟨d, squareB, squareC⟩
    (.inr (.inl rfl)) (.inr (.inr rfl)) (.inr (.inr rfl)) (by decide) squareSecondInside.rotate.rotate).val]

end TestPurelib.Geometry.TriangleRefinementFlipBoundary
