module

public import Purelib.Geometry.Triangles.ClippedTriangle.Fan.PlanarTarget
public import Purelib.Geometry.Triangles.BoxRefinement.LineCuts.RectangleCover
public import Purelib.Geometry.Triangles.BoxRefinement.IncidenceBoundary.Reverse
public import Purelib.Geometry.Rational.Box.Content
import Purelib.Geometry.Triangles.ClippedTriangle.Fan.Orientation
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Tactic.Ring
import Purelib.Geometry.Triangles.SignedArea

/-! # Signed target mass of an exact indexed projected fan cover -/

namespace Purelib.Geometry.Triangles.ClippedTriangle.Fan.PlanarTarget

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_neg)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Content (boxContent)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Geometry.Triangles.BoxRefinement.IncidenceBoundary
  (reverseFace reverseFaces reverseSide reverseSeam reverseIncidence reverseOuter_distant)
open Purelib.Geometry.Triangles.Crossing.Chain (point)
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- Choose the vertices used to check positive face areas at the same original face indices. -/
@[expose] public def orientedFaces {count : Nat} (faces : Fin count → CoordinateTriangle) (reverse : Bool)
    (face : Fin count) : CoordinateTriangle :=
  if reverse then reverseFaces faces face else faces face

/-- The original closed barycentric point lies in the same face with reversed vertex order. -/
private theorem contains_reverse {face : CoordinateTriangle} {query : Canonical}
    (inside : FaceContains face (point query)) : FaceContains (reverseFace face) (point query) := by
  obtain ⟨first, second, third, lower, middle, upper, normalized, reading⟩ := inside
  refine LiesOnTriangle.ofWeights _ _ _ _ first third second lower upper middle ?_ ?_
  · exact (show first + third + second = first + second + third by ring1).trans normalized
  · apply Eq.trans _ reading
    apply Point.ext <;> dsimp only [Affine.affineCombinationThree, reverseFace] <;> ring1

/-- The actual original signed clip sum is the rectangle area with the raw fan orientation.

A single cover of the original faces supplies either orientation. For a
negative source the proof transports the same indexed seam, boundary and
point selections to reversed faces and reads back the original signed clips.
-/
public theorem signed_cellArea_sum {count : Nat} (box : Box) (proper : box.Proper)
    (faces : Fin count → CoordinateTriangle) (reverse : Bool)
    (coverage : RectangleCover.Scans faces box)
    (covered : ∀ half child, ((coverage half).placements.get child).Complete)
    (positive : ∀ i, let face := orientedFaces faces reverse i
      0 < coordinateTriangleArea face.first face.second face.third)
    (separated : ∀ i j, ∀ inside : FaceInterior (orientedFaces faces reverse i),
      FaceContains (orientedFaces faces reverse j) inside.point → i = j)
    (outer : List (IndexedSide (List.ofFn faces)))
    (seams : List (IndexedSeamPair (List.ofFn faces)))
    (outerDistinct : outer.Nodup) (pairedDistinct : (IndexedSeamPair.sideBank seams []).Nodup)
    (seamSeparated : ∀ side ∈ outer, side ∉ IndexedSeamPair.sideBank seams [])
    (exhaustive : ∀ side : IndexedSide (List.ofFn faces), side.CoveredBy outer seams [])
    (distant : ∀ edge ∈ outer, ∀ p : Canonical,
      DiagonalCrossing.SegmentPosition p (sourceCoordinates (List.ofFn faces) edge.val).1
        (sourceCoordinates (List.ofFn faces) edge.val).2 → ¬ box.Contains p) :
    sumFin (fun i => cellArea box (faces i)) = (if reverse then -1 else 1) * boxContent box := by
  let cover := fun query (strict : box.StrictContains query) =>
    RectangleCover.locate coverage proper covered query strict.contains
  cases reverse with
  | false =>
    have area := cellArea_sum box proper faces cover positive separated outer seams []
      outerDistinct pairedDistinct seamSeparated exhaustive distant
    change _ = 1 * boxContent box
    rw [Purelib.Data.Rat.Fraction.Field.one_mul]
    exact area
  | true =>
    let reversedOuter := outer.map (reverseSide faces)
    let reversedSeams := seams.map (reverseSeam faces)
    have retained := reverseIncidence outer seams outerDistinct pairedDistinct seamSeparated exhaustive
    let reversedCover (query : Canonical) (strict : box.StrictContains query) :=
      let original := cover query strict
      (⟨original.val, contains_reverse original.property⟩ :
        {i : Fin count // FaceContains (reverseFaces faces i) (point query)})
    have area : sumFin (fun i => cellArea box (reverseFaces faces i)) = boxContent box :=
      cellArea_sum box proper (reverseFaces faces) reversedCover positive separated reversedOuter reversedSeams []
        retained.1 retained.2.1 retained.2.2.1 retained.2.2.2 (reverseOuter_distant outer box distant)
    have reverseArea : sumFin (fun i => cellArea box (reverseFaces faces i)) =
        -(sumFin (fun i => cellArea box (faces i))) :=
      (sumFin_congr (fun i => cellArea_reverse box (faces i).first (faces i).second (faces i).third)).trans
        (sumFin_neg (fun i => cellArea box (faces i)))
    change _ = (-1 : Rational) * boxContent box
    calc
      _ = -(-(sumFin (fun i => cellArea box (faces i)))) := by ring1
      _ = -(sumFin (fun i => cellArea box (reverseFaces faces i))) := congrArg Neg.neg reverseArea.symm
      _ = (-1 : Rational) * boxContent box := by rw [area]; ring1

end Purelib.Geometry.Triangles.ClippedTriangle.Fan.PlanarTarget
