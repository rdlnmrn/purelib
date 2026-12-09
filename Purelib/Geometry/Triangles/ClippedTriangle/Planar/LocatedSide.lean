module
public import Purelib.Geometry.Triangles.BoxRefinement.FlipIndexed

public import Purelib.Geometry.Triangles.ClippedTriangle.Planar.SelectedBoundary
public import Purelib.Geometry.Triangles.BoxRefinement.CornerClosure
public import Purelib.Geometry.Triangles.ClippedTriangle.Planar.SideFlux
import Purelib.Geometry.Triangles.BoxRefinement.StrictCrossing
import Purelib.Tactic.Ring
import Purelib.Geometry.Triangles.SignedArea

/-! # Original located side

The located side uses the same original cut sequence and leaf index as the
filtered incidence selection. -/

public section

namespace Purelib.Geometry.Triangles.ClippedTriangle.Planar

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)
open Purelib.Geometry.Triangles
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Geometry.Triangles.Crossing.Chain (point)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- A strict side on an original proper-box line supplies supported endpoints and a strict scalar cut. -/
private theorem strictSide_scalar (box : Box) (proper : box.Proper) (boundary : Fin 4)
    (q a b : Canonical)
    (strict : LiesOnTriangle.StrictSide (point q) (point a) (point b)
      (point (Corners.sideStart box boundary)) (point (Corners.sideFinish box boundary))) :
    sideDistance box boundary a = 0 ∧ sideDistance box boundary b = 0 ∧
      min (sideScalar boundary a) (sideScalar boundary b) < sideScalar boundary q ∧
      sideScalar boundary q < max (sideScalar boundary a) (sideScalar boundary b) := by
  have support (v : Canonical) (onLine : Crossing.side (point v)
      (point (Corners.sideStart box boundary)) (point (Corners.sideFinish box boundary)) = 0) :
      sideDistance box boundary v = 0 := by
    have reading : AffineCut.reading true (Corners.sideStart box boundary)
        (Corners.sideFinish box boundary) v = 0 := by
      rw [AffineCut.reading_true, AffineCut.level_eq]
      have same : Crossing.side (point v) (point (Corners.sideStart box boundary))
          (point (Corners.sideFinish box boundary)) =
          ((Corners.sideFinish box boundary).re - (Corners.sideStart box boundary).re) *
            (v.im - (Corners.sideStart box boundary).im) -
          ((Corners.sideFinish box boundary).im - (Corners.sideStart box boundary).im) *
            (v.re - (Corners.sideStart box boundary).re) := by
        dsimp only [Crossing.side, Purelib.Geometry.Plane.Point.Determinant.positionDeterminant,
          Purelib.Geometry.Plane.Point.Vector.displacement, point]
        ring1
      exact same.symm.trans onLine
    rw [side_reading] at reading
    exact Purelib.Algebra.Field.ExplicitField.eq_zero_of_mul_eq_zero_left
      (sideLength_pos box proper boundary).ne' reading
  have ha := support a strict.first_on
  have hb := support b strict.second_on
  have distinct : sideScalar boundary a ≠ sideScalar boundary b := by
    intro same
    have equal := (supported_scalar_eq boundary a b ha hb).mpr same
    exact strict.distinct (congrArg point equal)
  obtain ⟨t, positive, below, reading⟩ := strict.parameter
  have scalarReading : (1 - t) * sideScalar boundary a + t * sideScalar boundary b =
      sideScalar boundary q := by
    revert reading
    refine Fin.cases ?_ (fun s => Fin.cases ?_ (fun s => Fin.cases ?_
      (fun s => Fin.cases ?_ (fun empty => Fin.elim0 empty) s) s) s) boundary
    · intro h; exact congrArg Point.x h
    · intro h; exact congrArg Point.y h
    · intro h; exact congrArg Point.x h
    · intro h; exact congrArg Point.y h
  have bounds := DiagonalCrossing.scalar_strict_inside distinct positive below
  rw [scalarReading] at bounds
  exact ⟨ha, hb, bounds⟩

/-- A cyclic side is supported on the box line and strictly contains the scalar query. -/
abbrev ScalarSide (box : Box) (boundary : Fin 4) (q : Canonical)
    (face : CoordinateTriangle) (slot : Fin 3) : Prop :=
  let a := (coordinateSide face slot).1
  let b := (coordinateSide face slot).2
  sideDistance box boundary a = 0 ∧ sideDistance box boundary b = 0 ∧
    min (sideScalar boundary a) (sideScalar boundary b) < sideScalar boundary q ∧
    sideScalar boundary q < max (sideScalar boundary a) (sideScalar boundary b)

/-- Choose the first supported cyclic side containing the scalar query, defaulting to the third. -/
@[expose] def scalarSideSlot (box : Box) (boundary : Fin 4) (q : Canonical)
    (face : CoordinateTriangle) : Fin 3 :=
  if ScalarSide box boundary q face 0 then 0
  else if ScalarSide box boundary q face 1 then 1 else 2

/-- A matching cyclic side makes the executable selection match as well. -/
private theorem scalarSideSlot_valid (box : Box) (boundary : Fin 4) (q : Canonical)
    (face : CoordinateTriangle) (existsSlot : ∃ slot, ScalarSide box boundary q face slot) :
    ScalarSide box boundary q face (scalarSideSlot box boundary q face) := by
  by_cases first : ScalarSide box boundary q face 0
  · rw [scalarSideSlot, ite_eq_left first]
    exact first
  · by_cases second : ScalarSide box boundary q face 1
    · rw [scalarSideSlot, ite_eq_right first, ite_eq_left second]
      exact second
    · rw [scalarSideSlot, ite_eq_right first, ite_eq_right second]
      obtain ⟨slot, found⟩ := existsSlot
      refine Fin.cases ?_ (fun s => Fin.cases ?_ (fun s => Fin.cases ?_
        (fun empty => Fin.elim0 empty) s) s) slot found
      · exact fun found => (first found).elim
      · exact fun found => (second found).elim
      · exact fun found => found

attribute [local irreducible] boxLineSequence LineSequence.build LineSequence.leaves in
/-- The strict side of the located original leaf is selected at its original index.

The cyclic slot, supporting box side, strict segment and nonzero parent all
belong to the location constructed from the original four-cut sequence.
-/
theorem FilteredIncidence.locatedSide {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) (proper : box.Proper)
    (corners : ∀ i : Fin 4, FaceContains original (point (Corners.sideStart box i)))
    (boundary : Fin 4) (accuracy : Rational) (positive : 0 < accuracy) :
    let sequence := boxLineSequence box original
    let result := sequence.locate_cornerSide box proper .original corners boundary accuracy positive
    let location := result.2.val
    coordinateTriangleArea location.parent.first location.parent.second location.parent.third ≠ 0 ∧
    ∃ slot : Fin 3,
      let selected := indexedSideAt location.faceIndex slot
      selectedSide work.selected.val selected = true ∧
      LiesOnTriangle.StrictSide (point (cornerSidePoint box boundary sequence.leaves))
        (point (coordinateSide location.parent slot).1) (point (coordinateSide location.parent slot).2)
        (point (Corners.sideStart box boundary)) (point (Corners.sideFinish box boundary)) := by
  let sequence := boxLineSequence box original
  let result := sequence.locate_cornerSide box proper .original corners boundary accuracy positive
  let location := result.2.val
  have contained : VertexwiseContained box (sequence.leaves[location.faceIndex.val]'location.faceIndex.isLt) := by
    rw [location.face_at]
    exact result.2.property.2.2.2.2.1
  have selected : selectedIndex work.selected.val location.faceIndex.val = true :=
    (work.selectedIndex_contained location.faceIndex).mpr contained
  have strict := sequence.locate_cornerSide_strict box proper .original corners boundary accuracy positive
  refine ⟨result.2.property.2.2.2.2.2.1, ?_⟩
  rcases strict with first | second | third
  · exact ⟨0, selected, first⟩
  · exact ⟨1, selected, second⟩
  · exact ⟨2, selected, third⟩

attribute [local irreducible] boxLineSequence LineSequence.build LineSequence.leaves in
/-- The original located leaf has an executable selected slot with a supported strict scalar cut.

The chosen slot belongs to the same original leaf index selected by the filtered
incidence and retains its nonzero parent; no exposed-boundary claim is made.
-/
theorem FilteredIncidence.locatedScalarSide {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) (proper : box.Proper)
    (corners : ∀ i : Fin 4, FaceContains original (point (Corners.sideStart box i)))
    (boundary : Fin 4) (accuracy : Rational) (positive : 0 < accuracy) :
    let sequence := boxLineSequence box original
    let result := sequence.locate_cornerSide box proper .original corners boundary accuracy positive
    let location := result.2.val
    let q := cornerSidePoint box boundary sequence.leaves
    let slot := scalarSideSlot box boundary q location.parent
    coordinateTriangleArea location.parent.first location.parent.second location.parent.third ≠ 0 ∧
      selectedSide work.selected.val (indexedSideAt location.faceIndex slot) = true ∧
      ScalarSide box boundary q location.parent slot := by
  let sequence := boxLineSequence box original
  let result := sequence.locate_cornerSide box proper .original corners boundary accuracy positive
  let location := result.2.val
  let q := cornerSidePoint box boundary sequence.leaves
  have source := work.locatedSide proper corners boundary accuracy positive
  obtain ⟨nonzero, slot, _, strict⟩ := source
  have existsSlot : ∃ slot, ScalarSide box boundary q location.parent slot :=
    ⟨slot, strictSide_scalar box proper boundary q _ _ strict⟩
  have contained : VertexwiseContained box (sequence.leaves[location.faceIndex.val]'location.faceIndex.isLt) := by
    rw [location.face_at]
    exact result.2.property.2.2.2.2.1
  have selectedIndex : selectedIndex work.selected.val location.faceIndex.val = true :=
    (work.selectedIndex_contained location.faceIndex).mpr contained
  exact ⟨nonzero, selectedIndex, scalarSideSlot_valid box boundary q location.parent existsSlot⟩

end Purelib.Geometry.Triangles.ClippedTriangle.Planar
