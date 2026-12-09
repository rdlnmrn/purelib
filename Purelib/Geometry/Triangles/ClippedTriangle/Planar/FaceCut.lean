module

public import Purelib.Geometry.Triangles.ClippedTriangle.Planar.SelectedSideCrossing
public import Purelib.Geometry.Triangles.ClippedTriangle.Planar.SelectedCutAccounting
public import Purelib.Geometry.Triangles.ClippedTriangle.Planar.SideAreaFlux
-- Corner scalar bounds compare the private sample and side-point bodies.
import Purelib.Geometry.Triangles.BoxRefinement
import Purelib.Geometry.Triangles.BoxRefinement.CornerClosure
import Purelib.Data.List.Filter
import Purelib.Tactic.Ring
import Purelib.Geometry.Triangles.SignedArea

/-! # Original inside-cell side crossings

Supported cuts retain the selected face and incidence occurrence banks of the
same omitted grid cell, including zero-area faces and mixed seams. -/

public section

namespace Purelib.Geometry.Triangles.ClippedTriangle.Planar

open Purelib.Geometry.Triangles.ClippedTriangle.Fan
open Purelib.Data.List
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Geometry.Triangles
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Geometry.Triangles.Crossing
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

private theorem split_face_cuts {faces : List CoordinateTriangle} (box : Box) (boundary : Fin 4)
    (cut : Rational) (sides : List (IndexedSide faces)) :
    supportedScalarCutSum box boundary cut sides =
      supportedScalarCutSum box boundary cut (sides.filter zeroFaceSide) +
      supportedScalarCutSum box boundary cut (sides.filter fun side =>
        let face := faces.get side.val.source
        decide (coordinateTriangleArea face.first face.second face.third ≠ 0)) := by
  induction sides with
  | nil => change (0 : Rational) = 0 + 0; ring1
  | cons side rest ih =>
    let face := faces.get side.val.source
    by_cases zero : coordinateTriangleArea face.first face.second face.third = 0
    · have yes : zeroFaceSide side = true := decide_eq_true zero
      have no : (decide (coordinateTriangleArea face.first face.second face.third ≠ 0)) = false :=
        decide_eq_false (fun h => h zero)
      rw [Filter.filter_cons, Filter.filter_cons, yes, no]
      change supportedScalarCut box boundary cut side + supportedScalarCutSum box boundary cut rest =
        (supportedScalarCut box boundary cut side + supportedScalarCutSum box boundary cut (rest.filter zeroFaceSide)) +
          supportedScalarCutSum box boundary cut (rest.filter fun side =>
            let face := faces.get side.val.source
            decide (coordinateTriangleArea face.first face.second face.third ≠ 0))
      rw [ih]
      ring1
    · have no : zeroFaceSide side = false := decide_eq_false zero
      have yes : (decide (coordinateTriangleArea face.first face.second face.third ≠ 0)) = true :=
        decide_eq_true zero
      rw [Filter.filter_cons, Filter.filter_cons, no, yes]
      change supportedScalarCut box boundary cut side + supportedScalarCutSum box boundary cut rest =
        supportedScalarCutSum box boundary cut (rest.filter zeroFaceSide) +
          (supportedScalarCut box boundary cut side + _)
      rw [ih]
      ring1

/-- Zero-area cyclic folds leave the selected nonzero occurrence fold unchanged. -/
theorem FilteredIncidence.faceSides_eq_nonzero_cut {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) (boundary : Fin 4) (cut : Rational) :
    supportedScalarCutSum box boundary cut work.faceSides =
      supportedScalarCutSum box boundary cut work.nonzeroFaceSides := by
  have split := split_face_cuts box boundary cut work.faceSides
  change supportedScalarCutSum box boundary cut work.faceSides =
    supportedScalarCutSum box boundary cut (work.faceSides.filter zeroFaceSide) +
      supportedScalarCutSum box boundary cut work.nonzeroFaceSides at split
  rw [work.zeroFaceSides_supportedScalarCut boundary cut] at split
  calc
    _ = 0 + supportedScalarCutSum box boundary cut work.nonzeroFaceSides := split
    _ = _ := by ring1

/-- Each original corner-side scalar lies strictly between its box-side endpoints. -/
theorem cornerSide_scalar_strict (box : Box) (proper : box.Proper)
    (faces : List CoordinateTriangle) (boundary : Fin 4) :
    sideLower box boundary < sideScalar boundary (cornerSidePoint box boundary faces) ∧
      sideScalar boundary (cornerSidePoint box boundary faces) < sideUpper box boundary := by
  have strict := cornerSample_strict box proper boundary faces
  revert strict
  refine Fin.cases ?_ (fun s => Fin.cases ?_ (fun s => Fin.cases ?_
    (fun s => Fin.cases ?_ (fun empty => Fin.elim0 empty) s) s) s) boundary
  · intro h; exact ⟨h.1, h.2.1⟩
  · intro h; exact ⟨h.2.2.1, h.2.2.2⟩
  · intro h; exact ⟨h.1, h.2.1⟩
  · intro h; exact ⟨h.2.2.1, h.2.2.2⟩

/-- The original face determinant is twice its signed coordinate area. -/
theorem face_side_eq_twice_area (face : CoordinateTriangle) :
    side (Chain.point face.third) (Chain.point face.first) (Chain.point face.second) =
      coordinateTriangleArea face.first face.second face.third * 2 := by
  dsimp only [side, Chain.point, Purelib.Geometry.Plane.Point.Determinant.positionDeterminant,
    Purelib.Geometry.Plane.Point.Vector.displacement, coordinateTriangleArea]
  rw [Purelib.Data.Rat.Fraction.Field.div_mul_cancel_of_ne _ _ (by decide)]
  ring1

end Purelib.Geometry.Triangles.ClippedTriangle.Planar
