module

public import Purelib.Geometry.Triangles.ClippedTriangle.Planar.ContainedBoundaryArea
import Purelib.Data.List.Map
import Purelib.Tactic.Ring
import Purelib.Geometry.Triangles.SignedArea

/-! # Scalar crossings of original side occurrences

The supported-cut fold and interval crossing fold use the same indexed
occurrences and original endpoint readings. -/

public section

namespace Purelib.Geometry.Triangles.ClippedTriangle.Planar

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.List
open Purelib.Geometry.Triangles
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Geometry.Triangles.Crossing
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Geometry.Triangles.BoxRefinement.IncidenceBoundary
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Topology.Mesh (CoordinateTriangulation)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- A supported original-occurrence fold is its scalar-bank crossing fold.

Each supplied occurrence has both original endpoints on the selected side.
The list and endpoint orientations are retained, including repetitions and
collapsed occurrences. -/
theorem occurrence_supportedCut_crossings {box : Box} {face : CoordinateTriangle}
    (boundary : Fin 4) (cut : Rational)
    (sides : List (IndexedSide (boxLineSequence box face).leaves))
    (supported : ∀ side ∈ sides, sideSupport side boundary) :
    supportedScalarCutSum box boundary cut sides =
      IntervalFlux.crossings (occurrenceScalarBank boundary sides) cut := by
  induction sides with
  | nil => rfl
  | cons side rest ih =>
    have support := supported side (List.Mem.head _)
    have coordinates := edge_coordinates cornerIndex _ cornerIndex_coordinates side
    change sideDistance box boundary (sourceCoordinates _ side.val).1 = 0 ∧
      sideDistance box boundary (sourceCoordinates _ side.val).2 = 0 at support
    have current : supportedScalarCut box boundary cut side =
        (if sideScalar boundary (CoordinateTriangulation.vertexAt
          (CoordinateTriangulation.triangleVertices (boxLineSequence box face).leaves)
          (edge cornerIndex side).start) ≤ cut then 1 else 0) -
        (if sideScalar boundary (CoordinateTriangulation.vertexAt
          (CoordinateTriangulation.triangleVertices (boxLineSequence box face).leaves)
          (edge cornerIndex side).finish) ≤ cut then 1 else 0) := by
      unfold supportedScalarCut
      dsimp only
      rw [ite_eq_left support, ← coordinates]
    have tail := ih (fun item member => supported item (List.Mem.tail side member))
    change supportedScalarCut box boundary cut side + supportedScalarCutSum box boundary cut rest = _
    change _ = ((if sideScalar boundary (CoordinateTriangulation.vertexAt
          (CoordinateTriangulation.triangleVertices (boxLineSequence box face).leaves)
          (edge cornerIndex side).start) ≤ cut then 1 else 0) -
        (if sideScalar boundary (CoordinateTriangulation.vertexAt
          (CoordinateTriangulation.triangleVertices (boxLineSequence box face).leaves)
          (edge cornerIndex side).finish) ≤ cut then 1 else 0)) + _
    rw [current, tail]
    rfl

/-- Transfer indexed endpoint side equations to original occurrence support. -/
private theorem support_of_endpoints {box : Box} {face : CoordinateTriangle}
    (boundary : Fin 4) (sides : List (IndexedSide (boxLineSequence box face).leaves))
    (onSide : ∀ e ∈ sides.map (edge cornerIndex),
      sideDistance box boundary (boundaryCoordinates box face e.start) = 0 ∧
      sideDistance box boundary (boundaryCoordinates box face e.finish) = 0) :
    ∀ side ∈ sides, sideSupport side boundary := by
  intro side member
  have h := onSide (edge cornerIndex side) (Map.mem_map.mpr ⟨side, member, rfl⟩)
  have coords := edge_coordinates cornerIndex _ cornerIndex_coordinates side
  constructor
  · exact (congrArg (sideDistance box boundary) (congrArg Prod.fst coords)).symm.trans h.1
  · exact (congrArg (sideDistance box boundary) (congrArg Prod.snd coords)).symm.trans h.2

/-- The original endpoints in the bottom bank have bottom support. -/
private theorem BoundaryBanks.bottom_support {box : Box} {face : CoordinateTriangle}
    {work : FilteredIncidence box face} (banks : BoundaryBanks work) :
    ∀ side ∈ banks.bottom, sideSupport side 0 := by
  apply support_of_endpoints 0 banks.bottom
  intro e member
  have h := banks.bottom_on e member
  constructor
  · rw [sideDistance_bottom, h.1]; ring1
  · rw [sideDistance_bottom, h.2]; ring1

/-- The original endpoints in the right bank have right support. -/
private theorem BoundaryBanks.right_support {box : Box} {face : CoordinateTriangle}
    {work : FilteredIncidence box face} (banks : BoundaryBanks work) :
    ∀ side ∈ banks.right, sideSupport side 1 := by
  apply support_of_endpoints 1 banks.right
  intro e member
  have h := banks.right_on e member
  constructor
  · rw [sideDistance_right, h.1]; ring1
  · rw [sideDistance_right, h.2]; ring1

/-- The original endpoints in the top bank have top support. -/
private theorem BoundaryBanks.top_support {box : Box} {face : CoordinateTriangle}
    {work : FilteredIncidence box face} (banks : BoundaryBanks work) :
    ∀ side ∈ banks.top, sideSupport side 2 := by
  apply support_of_endpoints 2 banks.top
  intro e member
  have h := banks.top_on e member
  constructor
  · rw [sideDistance_top, h.1]; ring1
  · rw [sideDistance_top, h.2]; ring1

/-- The original endpoints in the left bank have left support. -/
private theorem BoundaryBanks.left_support {box : Box} {face : CoordinateTriangle}
    {work : FilteredIncidence box face} (banks : BoundaryBanks work) :
    ∀ side ∈ banks.left, sideSupport side 3 := by
  apply support_of_endpoints 3 banks.left
  intro e member
  have h := banks.left_on e member
  constructor
  · rw [sideDistance_left, h.1]; ring1
  · rw [sideDistance_left, h.2]; ring1

/-- Occurrences supported on a different side have zero supported cut. -/
private theorem other_cut_zero {box : Box} {face : CoordinateTriangle}
    (proper : box.Proper) (boundary other : Fin 4) (different : boundary ≠ other)
    (cut : Rational) (sides : List (IndexedSide (boxLineSequence box face).leaves))
    (supported : ∀ side ∈ sides, sideSupport side other) :
    supportedScalarCutSum box boundary cut sides = 0 := by
  induction sides with
  | nil => rfl
  | cons side rest ih =>
    have otherSupport := supported side (List.Mem.head _)
    have current : supportedScalarCut box boundary cut side = 0 := by
      by_cases h : sideDistance box boundary (sourceCoordinates _ side.val).1 = 0 ∧
          sideDistance box boundary (sourceCoordinates _ side.val).2 = 0
      · exact supportedScalarCut_of_collapsed box boundary cut side
          (equal_of_two_side_supports box proper boundary other different _ _ h otherSupport)
      · exact supportedScalarCut_of_unsupported box boundary cut side h
    have tail := ih (fun item member => supported item (List.Mem.tail side member))
    change supportedScalarCut box boundary cut side + supportedScalarCutSum box boundary cut rest = 0
    rw [current, tail]
    ring1

/-- The original combined cut equals the cut on its corresponding supplied bank. -/
private theorem BoundaryBanks.cut_partition {box : Box} {face : CoordinateTriangle}
    {work : FilteredIncidence box face} (banks : BoundaryBanks work) (proper : box.Proper)
    (boundary : Fin 4) (cut : Rational) :
    supportedScalarCutSum box boundary cut (work.boundarySides ++ work.exposedSides) =
      supportedScalarCutSum box boundary cut
        (if boundary.val = 0 then banks.bottom else if boundary.val = 1 then banks.right
          else if boundary.val = 2 then banks.top else banks.left) := by
  have partition := supportedScalarCutSum_perm box boundary cut banks.partition
  rw [supportedScalarCutSum_append box boundary cut (banks.bottom ++ banks.right ++ banks.top) banks.left,
    supportedScalarCutSum_append box boundary cut (banks.bottom ++ banks.right) banks.top,
    supportedScalarCutSum_append box boundary cut banks.bottom banks.right] at partition
  revert partition
  refine Fin.cases ?_ (fun s => Fin.cases ?_ (fun s => Fin.cases ?_
    (fun s => Fin.cases ?_ (fun empty => Fin.elim0 empty) s) s) s) boundary
  · intro h
    change supportedScalarCutSum box 0 cut (work.boundarySides ++ work.exposedSides) =
      supportedScalarCutSum box 0 cut banks.bottom + supportedScalarCutSum box 0 cut banks.right +
        supportedScalarCutSum box 0 cut banks.top + supportedScalarCutSum box 0 cut banks.left at h
    have a := other_cut_zero proper 0 1 (by decide) cut banks.right banks.right_support
    have b := other_cut_zero proper 0 2 (by decide) cut banks.top banks.top_support
    have c := other_cut_zero proper 0 3 (by decide) cut banks.left banks.left_support
    rw [a, b, c] at h
    change _ = supportedScalarCutSum box 0 cut banks.bottom
    calc
      _ = _ := h
      _ = _ := by ring1
  · intro h
    change supportedScalarCutSum box 1 cut (work.boundarySides ++ work.exposedSides) =
      supportedScalarCutSum box 1 cut banks.bottom + supportedScalarCutSum box 1 cut banks.right +
        supportedScalarCutSum box 1 cut banks.top + supportedScalarCutSum box 1 cut banks.left at h
    have a := other_cut_zero proper 1 0 (by decide) cut banks.bottom banks.bottom_support
    have b := other_cut_zero proper 1 2 (by decide) cut banks.top banks.top_support
    have c := other_cut_zero proper 1 3 (by decide) cut banks.left banks.left_support
    rw [a, b, c] at h
    change _ = supportedScalarCutSum box 1 cut banks.right
    calc
      _ = _ := h
      _ = _ := by ring1
  · intro h
    change supportedScalarCutSum box 2 cut (work.boundarySides ++ work.exposedSides) =
      supportedScalarCutSum box 2 cut banks.bottom + supportedScalarCutSum box 2 cut banks.right +
        supportedScalarCutSum box 2 cut banks.top + supportedScalarCutSum box 2 cut banks.left at h
    have a := other_cut_zero proper 2 0 (by decide) cut banks.bottom banks.bottom_support
    have b := other_cut_zero proper 2 1 (by decide) cut banks.right banks.right_support
    have c := other_cut_zero proper 2 3 (by decide) cut banks.left banks.left_support
    rw [a, b, c] at h
    change _ = supportedScalarCutSum box 2 cut banks.top
    calc
      _ = _ := h
      _ = _ := by ring1
  · intro h
    change supportedScalarCutSum box 3 cut (work.boundarySides ++ work.exposedSides) =
      supportedScalarCutSum box 3 cut banks.bottom + supportedScalarCutSum box 3 cut banks.right +
        supportedScalarCutSum box 3 cut banks.top + supportedScalarCutSum box 3 cut banks.left at h
    have a := other_cut_zero proper 3 0 (by decide) cut banks.bottom banks.bottom_support
    have b := other_cut_zero proper 3 1 (by decide) cut banks.right banks.right_support
    have c := other_cut_zero proper 3 2 (by decide) cut banks.top banks.top_support
    rw [a, b, c] at h
    change _ = supportedScalarCutSum box 3 cut banks.left
    calc
      _ = _ := h
      _ = _ := by ring1

/-- The bottom bank has the original face's signed crossing at the strict corner cut.

The supplied bank is part of the actual original boundary and exposed occurrence
partition. Corner ties retain their original occurrences and contribute zero.
-/
theorem BoundaryBanks.bottom_signed_crossing {box : Box} {face : CoordinateTriangle}
    {work : FilteredIncidence box face} (banks : BoundaryBanks work) (proper : box.Proper)
    (corners : ∀ side : Fin 4, FaceContains face (Chain.point (Corners.sideStart box side)))
    (accuracy : Rational) (positive : 0 < accuracy) :
    let cut := sideScalar 0 (cornerSidePoint box 0 (boxLineSequence box face).leaves)
    (sideLower box 0 < cut ∧ cut < sideUpper box 0) ∧
    (0 < coordinateTriangleArea face.first face.second face.third →
      IntervalFlux.crossings (occurrenceScalarBank 0 banks.bottom) cut = 1) ∧
    (coordinateTriangleArea face.first face.second face.third < 0 →
      IntervalFlux.crossings (occurrenceScalarBank 0 banks.bottom) cut = -1) := by
  let cut := sideScalar 0 (cornerSidePoint box 0 (boxLineSequence box face).leaves)
  have signed := work.contained_original_signed_cut proper corners 0 accuracy positive
  change (0 < coordinateTriangleArea face.first face.second face.third →
      supportedScalarCutSum box 0 cut (work.boundarySides ++ work.exposedSides) = 1) ∧
    (coordinateTriangleArea face.first face.second face.third < 0 →
      supportedScalarCutSum box 0 cut (work.boundarySides ++ work.exposedSides) = -1) at signed
  rw [banks.cut_partition proper 0 cut] at signed
  change (0 < coordinateTriangleArea face.first face.second face.third →
      supportedScalarCutSum box 0 cut banks.bottom = 1) ∧
    (coordinateTriangleArea face.first face.second face.third < 0 →
      supportedScalarCutSum box 0 cut banks.bottom = -1) at signed
  rw [occurrence_supportedCut_crossings 0 cut banks.bottom banks.bottom_support] at signed
  exact ⟨cornerSide_scalar_strict box proper _ 0, signed⟩

/-- The right bank has the original face's signed crossing at the strict corner cut.

The supplied bank is part of the actual original boundary and exposed occurrence
partition. Corner ties retain their original occurrences and contribute zero.
-/
theorem BoundaryBanks.right_signed_crossing {box : Box} {face : CoordinateTriangle}
    {work : FilteredIncidence box face} (banks : BoundaryBanks work) (proper : box.Proper)
    (corners : ∀ side : Fin 4, FaceContains face (Chain.point (Corners.sideStart box side)))
    (accuracy : Rational) (positive : 0 < accuracy) :
    let cut := sideScalar 1 (cornerSidePoint box 1 (boxLineSequence box face).leaves)
    (sideLower box 1 < cut ∧ cut < sideUpper box 1) ∧
    (0 < coordinateTriangleArea face.first face.second face.third →
      IntervalFlux.crossings (occurrenceScalarBank 1 banks.right) cut = 1) ∧
    (coordinateTriangleArea face.first face.second face.third < 0 →
      IntervalFlux.crossings (occurrenceScalarBank 1 banks.right) cut = -1) := by
  let cut := sideScalar 1 (cornerSidePoint box 1 (boxLineSequence box face).leaves)
  have signed := work.contained_original_signed_cut proper corners 1 accuracy positive
  change (0 < coordinateTriangleArea face.first face.second face.third →
      supportedScalarCutSum box 1 cut (work.boundarySides ++ work.exposedSides) = 1) ∧
    (coordinateTriangleArea face.first face.second face.third < 0 →
      supportedScalarCutSum box 1 cut (work.boundarySides ++ work.exposedSides) = -1) at signed
  rw [banks.cut_partition proper 1 cut] at signed
  change (0 < coordinateTriangleArea face.first face.second face.third →
      supportedScalarCutSum box 1 cut banks.right = 1) ∧
    (coordinateTriangleArea face.first face.second face.third < 0 →
      supportedScalarCutSum box 1 cut banks.right = -1) at signed
  rw [occurrence_supportedCut_crossings 1 cut banks.right banks.right_support] at signed
  exact ⟨cornerSide_scalar_strict box proper _ 1, signed⟩

/-- The top bank has the original face's signed crossing at the strict corner cut.

The supplied bank is part of the actual original boundary and exposed occurrence
partition. Corner ties retain their original occurrences and contribute zero.
-/
theorem BoundaryBanks.top_signed_crossing {box : Box} {face : CoordinateTriangle}
    {work : FilteredIncidence box face} (banks : BoundaryBanks work) (proper : box.Proper)
    (corners : ∀ side : Fin 4, FaceContains face (Chain.point (Corners.sideStart box side)))
    (accuracy : Rational) (positive : 0 < accuracy) :
    let cut := sideScalar 2 (cornerSidePoint box 2 (boxLineSequence box face).leaves)
    (sideLower box 2 < cut ∧ cut < sideUpper box 2) ∧
    (0 < coordinateTriangleArea face.first face.second face.third →
      IntervalFlux.crossings (occurrenceScalarBank 2 banks.top) cut = -1) ∧
    (coordinateTriangleArea face.first face.second face.third < 0 →
      IntervalFlux.crossings (occurrenceScalarBank 2 banks.top) cut = 1) := by
  let cut := sideScalar 2 (cornerSidePoint box 2 (boxLineSequence box face).leaves)
  have signed := work.contained_original_signed_cut proper corners 2 accuracy positive
  change (0 < coordinateTriangleArea face.first face.second face.third →
      supportedScalarCutSum box 2 cut (work.boundarySides ++ work.exposedSides) = -1) ∧
    (coordinateTriangleArea face.first face.second face.third < 0 →
      supportedScalarCutSum box 2 cut (work.boundarySides ++ work.exposedSides) = 1) at signed
  rw [banks.cut_partition proper 2 cut] at signed
  change (0 < coordinateTriangleArea face.first face.second face.third →
      supportedScalarCutSum box 2 cut banks.top = -1) ∧
    (coordinateTriangleArea face.first face.second face.third < 0 →
      supportedScalarCutSum box 2 cut banks.top = 1) at signed
  rw [occurrence_supportedCut_crossings 2 cut banks.top banks.top_support] at signed
  exact ⟨cornerSide_scalar_strict box proper _ 2, signed⟩

/-- The left bank has the original face's signed crossing at the strict corner cut.

The supplied bank is part of the actual original boundary and exposed occurrence
partition. Corner ties retain their original occurrences and contribute zero.
-/
theorem BoundaryBanks.left_signed_crossing {box : Box} {face : CoordinateTriangle}
    {work : FilteredIncidence box face} (banks : BoundaryBanks work) (proper : box.Proper)
    (corners : ∀ side : Fin 4, FaceContains face (Chain.point (Corners.sideStart box side)))
    (accuracy : Rational) (positive : 0 < accuracy) :
    let cut := sideScalar 3 (cornerSidePoint box 3 (boxLineSequence box face).leaves)
    (sideLower box 3 < cut ∧ cut < sideUpper box 3) ∧
    (0 < coordinateTriangleArea face.first face.second face.third →
      IntervalFlux.crossings (occurrenceScalarBank 3 banks.left) cut = -1) ∧
    (coordinateTriangleArea face.first face.second face.third < 0 →
      IntervalFlux.crossings (occurrenceScalarBank 3 banks.left) cut = 1) := by
  let cut := sideScalar 3 (cornerSidePoint box 3 (boxLineSequence box face).leaves)
  have signed := work.contained_original_signed_cut proper corners 3 accuracy positive
  change (0 < coordinateTriangleArea face.first face.second face.third →
      supportedScalarCutSum box 3 cut (work.boundarySides ++ work.exposedSides) = -1) ∧
    (coordinateTriangleArea face.first face.second face.third < 0 →
      supportedScalarCutSum box 3 cut (work.boundarySides ++ work.exposedSides) = 1) at signed
  rw [banks.cut_partition proper 3 cut] at signed
  change (0 < coordinateTriangleArea face.first face.second face.third →
      supportedScalarCutSum box 3 cut banks.left = -1) ∧
    (coordinateTriangleArea face.first face.second face.third < 0 →
      supportedScalarCutSum box 3 cut banks.left = 1) at signed
  rw [occurrence_supportedCut_crossings 3 cut banks.left banks.left_support] at signed
  exact ⟨cornerSide_scalar_strict box proper _ 3, signed⟩

end Purelib.Geometry.Triangles.ClippedTriangle.Planar

end
