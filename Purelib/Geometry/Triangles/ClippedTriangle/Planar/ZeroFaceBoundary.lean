module

public import Purelib.Geometry.Triangles.ClippedTriangle.Planar.EndpointBalance
public import Purelib.Geometry.Triangles.ClippedTriangle.Planar.SideFlux
-- The selected cyclic occurrence enumeration has a private body in its owner.
import Purelib.Geometry.Triangles.ClippedTriangle.Planar.SelectedBoundary
import Purelib.Data.List.Filter
import Purelib.Data.List.Flatten
import Purelib.Data.List.Map
import Purelib.Data.List.Membership
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Nodup
import Purelib.Topology.Polygon.Stokes.Relabeling
import Purelib.Tactic.Ring
import Purelib.Data.List.Permutation
import Purelib.Integration.Energy.AffineTriangle

/-! # Zero-face original boundary occurrences

Zero tests read the retained original face at each indexed side. The mixed
seam bank retains the oriented side belonging to the zero-area face.
-/

public section

namespace Purelib.Geometry.Triangles.ClippedTriangle.Planar

open Purelib.Data.List
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Geometry.Triangles.BoxRefinement.IncidenceBoundary
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Topology.Mesh (CoordinateTriangulation)
open Purelib.Topology.Polygon
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Integration.Energy.AffineTriangle (coordinateTriangleArea)

/-- Test the coordinate area of the original face incident to this side. -/
@[expose] def zeroFaceSide {faces : List CoordinateTriangle} (side : IndexedSide faces) : Bool :=
  let face := faces[side.val.source.val]'side.val.source.isLt
  decide (coordinateTriangleArea face.first face.second face.third = 0)

/-- Retain precisely the zero-face sides in the original exposed-side order. -/
@[expose] def FilteredIncidence.zeroExposedSides {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) : List (IndexedSide (boxLineSequence box original).leaves) :=
  work.exposedSides.filter zeroFaceSide

/-- Retain the zero-face side of a both-selected mixed-area original seam. -/
@[expose] def mixedSeamZeroSides (selected : List (CoordinateTriangle × Nat))
    {faces : List CoordinateTriangle} (seam : IndexedSeamPair faces) : List (IndexedSide faces) :=
  match seamDisposition selected seam with
  | .both =>
    if zeroFaceSide seam.reverseSide then
      if zeroFaceSide seam.forwardSide then [] else [seam.reverseSide]
    else
      if zeroFaceSide seam.forwardSide then [seam.forwardSide] else []
  | _ => []

/-- Enumerate mixed seams in the original cached seam-bank order. -/
@[expose] def FilteredIncidence.mixedZeroSeamSides {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) : List (IndexedSide (boxLineSequence box original).leaves) :=
  work.indexed.val.1.flatMap (mixedSeamZeroSides work.selected.val)

private theorem filter_perm {α : Type} (predicate : α → Bool) {left right : List α}
    (permutation : List.Perm left right) : List.Perm (left.filter predicate) (right.filter predicate) := by
  induction permutation with
  | nil => exact .nil
  | cons head tail ih =>
      rw [Filter.filter_cons, Filter.filter_cons]
      cases predicate head with
      | false =>
          rw [ite_eq_right (by intro impossible; nomatch impossible),
            ite_eq_right (by intro impossible; nomatch impossible)]
          exact ih
      | true =>
          rw [ite_eq_left rfl, ite_eq_left rfl]
          exact .cons head ih
  | swap first second tail =>
      rw [Filter.filter_cons, Filter.filter_cons]
      cases hfirst : predicate first <;> cases hsecond : predicate second <;>
        rw [Filter.filter_cons, Filter.filter_cons, hfirst, hsecond] <;>
        first | exact Permutation.refl _ | exact .swap _ _ _
  | trans first second ihFirst ihSecond => exact .trans ihFirst ihSecond

/-- Filtering the original selected incidence permutation preserves every zero-face slot. -/
theorem FilteredIncidence.zeroFaceSides_perm_incidence {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) :
    List.Perm (work.faceSides.filter zeroFaceSide) (work.incidenceSides.filter zeroFaceSide) :=
  filter_perm zeroFaceSide work.faceSides_perm_incidenceSides

/-- The original selected cyclic enumeration and selected side bank agree after the zero test. -/
theorem FilteredIncidence.zeroEnumeratedSides_perm_faceSides {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) :
    List.Perm (work.enumeratedSides.filter zeroFaceSide) (work.faceSides.filter zeroFaceSide) :=
  filter_perm zeroFaceSide work.enumeratedSides_perm_faceSides

private theorem zero_cyclic_area {faces : List CoordinateTriangle} (face : Fin faces.length) :
    CoordinateBoundary.edgeSum (CoordinateTriangulation.vertexAt (CoordinateTriangulation.triangleVertices faces))
      (((List.ofFn fun corner : Fin 3 => faceSide face corner).filter zeroFaceSide).map (edge cornerIndex)) = 0 := by
  change CoordinateBoundary.edgeSum _
    (([faceSide face 0, faceSide face 1, faceSide face 2].filter zeroFaceSide).map (edge cornerIndex)) = 0
  cases test : zeroFaceSide (faceSide face 0) with
  | false =>
    have first : zeroFaceSide (faceSide face 1) = false := test
    have second : zeroFaceSide (faceSide face 2) = false := test
    rw [Filter.filter_cons, Filter.filter_cons, Filter.filter_cons, test, first, second]
    rfl
  | true =>
    have first : zeroFaceSide (faceSide face 1) = true := test
    have second : zeroFaceSide (faceSide face 2) = true := test
    have zero : coordinateTriangleArea (faces[face.val]'face.isLt).first
        (faces[face.val]'face.isLt).second (faces[face.val]'face.isLt).third = 0 :=
      of_decide_eq_true test
    rw [Filter.filter_cons, Filter.filter_cons, Filter.filter_cons, test, first, second]
    change CoordinateBoundary.edgeArea
      (CoordinateTriangulation.vertexAt (CoordinateTriangulation.triangleVertices faces) (cornerIndex face 0))
      (CoordinateTriangulation.vertexAt (CoordinateTriangulation.triangleVertices faces) (cornerIndex face 1)) +
      (CoordinateBoundary.edgeArea
      (CoordinateTriangulation.vertexAt (CoordinateTriangulation.triangleVertices faces) (cornerIndex face 1))
      (CoordinateTriangulation.vertexAt (CoordinateTriangulation.triangleVertices faces) (cornerIndex face 2)) +
      (CoordinateBoundary.edgeArea
      (CoordinateTriangulation.vertexAt (CoordinateTriangulation.triangleVertices faces) (cornerIndex face 2))
      (CoordinateTriangulation.vertexAt (CoordinateTriangulation.triangleVertices faces) (cornerIndex face 0)) + 0)) = 0
    rw [cornerIndex_coordinates face 0, cornerIndex_coordinates face 1, cornerIndex_coordinates face 2]
    change CoordinateBoundary.edgeArea (faces[face.val]'face.isLt).first (faces[face.val]'face.isLt).second +
      (CoordinateBoundary.edgeArea (faces[face.val]'face.isLt).second (faces[face.val]'face.isLt).third +
      (CoordinateBoundary.edgeArea (faces[face.val]'face.isLt).third (faces[face.val]'face.isLt).first + 0)) = 0
    rw [CoordinateBoundary.triangle_area] at zero
    calc
      _ = (CoordinateBoundary.edgeArea (faces[face.val]'face.isLt).first (faces[face.val]'face.isLt).second +
        CoordinateBoundary.edgeArea (faces[face.val]'face.isLt).second (faces[face.val]'face.isLt).third) +
        CoordinateBoundary.edgeArea (faces[face.val]'face.isLt).third (faces[face.val]'face.isLt).first := by ring1
      _ = 0 := zero

private theorem zero_cyclic_list {faces : List CoordinateTriangle} (indices : List (Fin faces.length)) :
    CoordinateBoundary.edgeSum (CoordinateTriangulation.vertexAt (CoordinateTriangulation.triangleVertices faces))
      (((indices.flatMap fun face => List.ofFn fun corner : Fin 3 => faceSide face corner).filter zeroFaceSide).map
        (edge cornerIndex)) = 0 := by
  induction indices with
  | nil => rfl
  | cons face rest ih =>
    change CoordinateBoundary.edgeSum _
      ((((List.ofFn fun corner : Fin 3 => faceSide face corner) ++
        rest.flatMap (fun face => List.ofFn fun corner : Fin 3 => faceSide face corner)).filter zeroFaceSide).map
          (edge cornerIndex)) = 0
    rw [Filter.filter_append, Map.map_append, CoordinateBoundary.edgeSum_append, zero_cyclic_area, ih]
    rfl

/-- The selected zero-area face occurrences have vanishing cyclic coordinate edge sum.

Each retained original face contributes its three cyclic side slots. Their
coordinate readbacks give its signed area, which is zero by the filter test.
-/
theorem FilteredIncidence.zeroFaceSides_area_zero {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) :
    CoordinateBoundary.edgeSum (CoordinateTriangulation.vertexAt
      (CoordinateTriangulation.triangleVertices (boxLineSequence box original).leaves))
      ((work.faceSides.filter zeroFaceSide).map (edge cornerIndex)) = 0 := by
  have reorder := Stokes.EdgeReordering.ofPermutation
    (Permutation.map (edge cornerIndex) work.zeroEnumeratedSides_perm_faceSides)
  rw [← CoordinateBoundary.edgeSum_reordering _ reorder]
  unfold FilteredIncidence.enumeratedSides
  let indices := (List.ofFn fun index : Fin work.selected.val.length => index).map work.selectedFaceIndex
  have flat : ((List.ofFn fun index : Fin work.selected.val.length => index).flatMap
      (fun index => List.ofFn fun corner : Fin 3 => faceSide (work.selectedFaceIndex index) corner)) =
      indices.flatMap (fun face => List.ofFn fun corner : Fin 3 => faceSide face corner) := by
    unfold indices
    exact (Flatten.flatMap_map (fun face => List.ofFn fun corner : Fin 3 => faceSide face corner)
      work.selectedFaceIndex (List.ofFn fun index : Fin work.selected.val.length => index)).symm
  rw [flat]
  exact zero_cyclic_list indices

private theorem zero_seam_area {faces : List CoordinateTriangle}
    (selected : List (CoordinateTriangle × Nat)) (seam : IndexedSeamPair faces) :
    CoordinateBoundary.edgeSum (CoordinateTriangulation.vertexAt (CoordinateTriangulation.triangleVertices faces))
      (((selectedSeamSides selected seam).filter zeroFaceSide).map (edge cornerIndex)) =
    CoordinateBoundary.edgeSum (CoordinateTriangulation.vertexAt (CoordinateTriangulation.triangleVertices faces))
      (((exposedSeamSides selected seam).filter zeroFaceSide).map (edge cornerIndex)) +
    CoordinateBoundary.edgeSum (CoordinateTriangulation.vertexAt (CoordinateTriangulation.triangleVertices faces))
      ((mixedSeamZeroSides selected seam).map (edge cornerIndex)) := by
  cases disposition : seamDisposition selected seam with
  | both =>
    have cancel := selectedSeamSides_both_zero selected seam disposition
    rw [selectedSeamSides, exposedSeamSides, mixedSeamZeroSides, disposition,
      Filter.filter_cons, Filter.filter_cons, List.filter_nil]
    cases reverse : zeroFaceSide seam.reverseSide <;> cases forward : zeroFaceSide seam.forwardSide
    · change (0 : Rational) = 0 + 0
      ring1
    · change CoordinateBoundary.edgeSum _ [edge cornerIndex seam.forwardSide] =
        0 + CoordinateBoundary.edgeSum _ [edge cornerIndex seam.forwardSide]
      exact (Fraction.Field.zero_add _).symm
    · change CoordinateBoundary.edgeSum _ [edge cornerIndex seam.reverseSide] =
        0 + CoordinateBoundary.edgeSum _ [edge cornerIndex seam.reverseSide]
      exact (Fraction.Field.zero_add _).symm
    · change CoordinateBoundary.edgeSum _ [edge cornerIndex seam.reverseSide, edge cornerIndex seam.forwardSide] = 0 + 0
      rw [Fraction.Field.zero_add]
      rw [selectedSeamSides, disposition] at cancel
      exact cancel
  | forwardOnly =>
    rw [selectedSeamSides, exposedSeamSides, mixedSeamZeroSides, disposition,
      Filter.filter_cons, List.filter_nil]
    cases forward : zeroFaceSide seam.forwardSide
    · change (0 : Rational) = 0 + 0
      ring1
    · change CoordinateBoundary.edgeSum _ [edge cornerIndex seam.forwardSide] =
        CoordinateBoundary.edgeSum _ [edge cornerIndex seam.forwardSide] + 0
      exact (_root_.add_zero _).symm
  | reverseOnly =>
    rw [selectedSeamSides, exposedSeamSides, mixedSeamZeroSides, disposition,
      Filter.filter_cons, List.filter_nil]
    cases reverse : zeroFaceSide seam.reverseSide
    · change (0 : Rational) = 0 + 0
      ring1
    · change CoordinateBoundary.edgeSum _ [edge cornerIndex seam.reverseSide] =
        CoordinateBoundary.edgeSum _ [edge cornerIndex seam.reverseSide] + 0
      exact (_root_.add_zero _).symm
  | neither =>
    rw [selectedSeamSides, exposedSeamSides, mixedSeamZeroSides, disposition]
    change (0 : Rational) = 0 + 0
    ring1

private theorem zero_seam_bank {faces : List CoordinateTriangle}
    (selected : List (CoordinateTriangle × Nat)) (seams : List (IndexedSeamPair faces)) :
    CoordinateBoundary.edgeSum (CoordinateTriangulation.vertexAt (CoordinateTriangulation.triangleVertices faces))
      (((seams.flatMap (selectedSeamSides selected)).filter zeroFaceSide).map (edge cornerIndex)) =
    CoordinateBoundary.edgeSum (CoordinateTriangulation.vertexAt (CoordinateTriangulation.triangleVertices faces))
      (((seams.flatMap (exposedSeamSides selected)).filter zeroFaceSide).map (edge cornerIndex)) +
    CoordinateBoundary.edgeSum (CoordinateTriangulation.vertexAt (CoordinateTriangulation.triangleVertices faces))
      ((seams.flatMap (mixedSeamZeroSides selected)).map (edge cornerIndex)) := by
  induction seams with
  | nil =>
    change (0 : Rational) = 0 + 0
    ring1
  | cons seam rest ih =>
    change CoordinateBoundary.edgeSum _ (((selectedSeamSides selected seam ++
      rest.flatMap (selectedSeamSides selected)).filter zeroFaceSide).map (edge cornerIndex)) =
      CoordinateBoundary.edgeSum _ (((exposedSeamSides selected seam ++
        rest.flatMap (exposedSeamSides selected)).filter zeroFaceSide).map (edge cornerIndex)) +
      CoordinateBoundary.edgeSum _ ((mixedSeamZeroSides selected seam ++
        rest.flatMap (mixedSeamZeroSides selected)).map (edge cornerIndex))
    rw [Filter.filter_append, Filter.filter_append, Map.map_append, Map.map_append, Map.map_append,
      CoordinateBoundary.edgeSum_append, CoordinateBoundary.edgeSum_append, CoordinateBoundary.edgeSum_append,
      zero_seam_area, ih]
    ring1

private theorem zero_loop_area {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) :
    CoordinateBoundary.edgeSum (CoordinateTriangulation.vertexAt
      (CoordinateTriangulation.triangleVertices (boxLineSequence box original).leaves))
      ((work.loopSides.filter zeroFaceSide).map (edge cornerIndex)) = 0 := by
  apply CoordinateBoundary.loops_zero
  intro item member
  obtain ⟨side, sideMember, equal⟩ := Map.mem_map.mp member
  have originalMember := (Filter.mem_filter.mp sideMember).1
  unfold FilteredIncidence.loopSides at originalMember
  have source := (Filter.mem_filter.mp originalMember).1
  obtain ⟨loop, _, same⟩ := Map.mem_map.mp source
  cases same
  cases equal
  exact loop_coordinates cornerIndex _ cornerIndex_coordinates loop

/-- The zero-face selected boundary, exposed sides and mixed seams have zero total.

The original occurrence permutation partitions the selected slots into boundary,
seam and loop banks. Reversed zero/zero seams and equal-endpoint loops cancel,
while mixed seams retain the directed side of their zero-area incident face.
-/
theorem FilteredIncidence.zero_boundary_exposed_mixed_area {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) :
    CoordinateBoundary.edgeSum (CoordinateTriangulation.vertexAt
      (CoordinateTriangulation.triangleVertices (boxLineSequence box original).leaves))
      ((work.boundarySides.filter zeroFaceSide).map (edge cornerIndex)) +
    CoordinateBoundary.edgeSum (CoordinateTriangulation.vertexAt
      (CoordinateTriangulation.triangleVertices (boxLineSequence box original).leaves))
      (work.zeroExposedSides.map (edge cornerIndex)) +
    CoordinateBoundary.edgeSum (CoordinateTriangulation.vertexAt
      (CoordinateTriangulation.triangleVertices (boxLineSequence box original).leaves))
      (work.mixedZeroSeamSides.map (edge cornerIndex)) = 0 := by
  have zero := work.zeroFaceSides_area_zero
  have reorder := Stokes.EdgeReordering.ofPermutation
    (Permutation.map (edge cornerIndex) work.zeroFaceSides_perm_incidence)
  rw [CoordinateBoundary.edgeSum_reordering _ reorder, work.incidenceSides_eq, work.internalSides_eq,
    Filter.filter_append, Filter.filter_append, Map.map_append, Map.map_append,
    CoordinateBoundary.edgeSum_append, CoordinateBoundary.edgeSum_append, zero_loop_area] at zero
  change _ + (CoordinateBoundary.edgeSum _
    (((work.indexed.val.1.flatMap (selectedSeamSides work.selected.val)).filter zeroFaceSide).map
      (edge cornerIndex)) + 0) = 0 at zero
  rw [zero_seam_bank] at zero
  change _ + (CoordinateBoundary.edgeSum _ (work.zeroExposedSides.map (edge cornerIndex)) +
    CoordinateBoundary.edgeSum _ (work.mixedZeroSeamSides.map (edge cornerIndex)) + 0) = 0 at zero
  calc
    _ = _ + (CoordinateBoundary.edgeSum _ (work.zeroExposedSides.map (edge cornerIndex)) +
      CoordinateBoundary.edgeSum _ (work.mixedZeroSeamSides.map (edge cornerIndex)) + 0) := by ring1
    _ = 0 := zero

private theorem zero_cyclic_endpoint {faces : List CoordinateTriangle} (face : Fin faces.length)
    (reading : Fin (CoordinateTriangulation.triangleVertices faces).length → Rational) :
    endpointSum reading (((List.ofFn fun corner : Fin 3 => faceSide face corner).filter zeroFaceSide).map
      (edge cornerIndex)) = 0 := by
  change endpointSum reading (([faceSide face 0, faceSide face 1, faceSide face 2].filter zeroFaceSide).map
    (edge cornerIndex)) = 0
  cases test : zeroFaceSide (faceSide face 0) with
  | false =>
    have first : zeroFaceSide (faceSide face 1) = false := test
    have second : zeroFaceSide (faceSide face 2) = false := test
    rw [Filter.filter_cons, Filter.filter_cons, Filter.filter_cons, test, first, second]
    rfl
  | true =>
    have first : zeroFaceSide (faceSide face 1) = true := test
    have second : zeroFaceSide (faceSide face 2) = true := test
    rw [Filter.filter_cons, Filter.filter_cons, Filter.filter_cons, test, first, second]
    change reading (cornerIndex face 1) - reading (cornerIndex face 0) +
      (reading (cornerIndex face 2) - reading (cornerIndex face 1) +
      (reading (cornerIndex face 0) - reading (cornerIndex face 2) + 0)) = 0
    ring1

private theorem zero_cyclic_endpoint_list {faces : List CoordinateTriangle}
    (reading : Fin (CoordinateTriangulation.triangleVertices faces).length → Rational)
    (indices : List (Fin faces.length)) :
    endpointSum reading (((indices.flatMap fun face => List.ofFn fun corner : Fin 3 =>
      faceSide face corner).filter zeroFaceSide).map (edge cornerIndex)) = 0 := by
  induction indices with
  | nil => rfl
  | cons face rest ih =>
    change endpointSum reading ((((List.ofFn fun corner : Fin 3 => faceSide face corner) ++
      rest.flatMap (fun face => List.ofFn fun corner : Fin 3 => faceSide face corner)).filter
      zeroFaceSide).map (edge cornerIndex)) = 0
    rw [Filter.filter_append, Map.map_append, endpointSum_append, zero_cyclic_endpoint, ih]
    rfl

private theorem zero_face_endpoint {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original)
    (reading : Fin (CoordinateTriangulation.triangleVertices (boxLineSequence box original).leaves).length → Rational) :
    endpointSum reading ((work.faceSides.filter zeroFaceSide).map (edge cornerIndex)) = 0 := by
  have reorder := Stokes.EdgeReordering.ofPermutation
    (Permutation.map (edge cornerIndex) work.zeroEnumeratedSides_perm_faceSides)
  rw [← endpointSum_perm reading reorder]
  unfold FilteredIncidence.enumeratedSides
  let indices := (List.ofFn fun index : Fin work.selected.val.length => index).map work.selectedFaceIndex
  have flat : ((List.ofFn fun index : Fin work.selected.val.length => index).flatMap
      (fun index => List.ofFn fun corner : Fin 3 => faceSide (work.selectedFaceIndex index) corner)) =
      indices.flatMap (fun face => List.ofFn fun corner : Fin 3 => faceSide face corner) := by
    unfold indices
    exact (Flatten.flatMap_map (fun face => List.ofFn fun corner : Fin 3 => faceSide face corner)
      work.selectedFaceIndex (List.ofFn fun index : Fin work.selected.val.length => index)).symm
  rw [flat]
  exact zero_cyclic_endpoint_list reading indices

private theorem zero_seam_endpoint {faces : List CoordinateTriangle}
    (reading : Fin (CoordinateTriangulation.triangleVertices faces).length → Rational)
    (selected : List (CoordinateTriangle × Nat)) (seam : IndexedSeamPair faces) :
    endpointSum reading (((selectedSeamSides selected seam).filter zeroFaceSide).map (edge cornerIndex)) =
    endpointSum reading (((exposedSeamSides selected seam).filter zeroFaceSide).map (edge cornerIndex)) +
    endpointSum reading ((mixedSeamZeroSides selected seam).map (edge cornerIndex)) := by
  cases disposition : seamDisposition selected seam with
  | both =>
    have reversed := cornerIndex_seam_edges seam
    rw [selectedSeamSides, exposedSeamSides, mixedSeamZeroSides, disposition,
      Filter.filter_cons, Filter.filter_cons, List.filter_nil]
    cases reverse : zeroFaceSide seam.reverseSide <;> cases forward : zeroFaceSide seam.forwardSide
    · change (0 : Rational) = 0 + 0
      ring1
    · change endpointSum reading [edge cornerIndex seam.forwardSide] =
        0 + endpointSum reading [edge cornerIndex seam.forwardSide]
      ring1
    · change endpointSum reading [edge cornerIndex seam.reverseSide] =
        0 + endpointSum reading [edge cornerIndex seam.reverseSide]
      ring1
    · change reading (edge cornerIndex seam.reverseSide).finish -
        reading (edge cornerIndex seam.reverseSide).start +
        (reading (edge cornerIndex seam.forwardSide).finish -
        reading (edge cornerIndex seam.forwardSide).start + 0) = 0 + 0
      rw [reversed]
      change reading (edge cornerIndex seam.forwardSide).start -
        reading (edge cornerIndex seam.forwardSide).finish +
        (reading (edge cornerIndex seam.forwardSide).finish -
        reading (edge cornerIndex seam.forwardSide).start + 0) = 0 + 0
      ring1
  | forwardOnly =>
    rw [selectedSeamSides, exposedSeamSides, mixedSeamZeroSides, disposition,
      Filter.filter_cons, List.filter_nil]
    cases forward : zeroFaceSide seam.forwardSide
    · change (0 : Rational) = 0 + 0
      ring1
    · change endpointSum reading [edge cornerIndex seam.forwardSide] =
        endpointSum reading [edge cornerIndex seam.forwardSide] + 0
      exact (_root_.add_zero _).symm
  | reverseOnly =>
    rw [selectedSeamSides, exposedSeamSides, mixedSeamZeroSides, disposition,
      Filter.filter_cons, List.filter_nil]
    cases reverse : zeroFaceSide seam.reverseSide
    · change (0 : Rational) = 0 + 0
      ring1
    · change endpointSum reading [edge cornerIndex seam.reverseSide] =
        endpointSum reading [edge cornerIndex seam.reverseSide] + 0
      exact (_root_.add_zero _).symm
  | neither =>
    rw [selectedSeamSides, exposedSeamSides, mixedSeamZeroSides, disposition]
    change (0 : Rational) = 0 + 0
    ring1

private theorem zero_seam_endpoint_bank {faces : List CoordinateTriangle}
    (reading : Fin (CoordinateTriangulation.triangleVertices faces).length → Rational)
    (selected : List (CoordinateTriangle × Nat)) (seams : List (IndexedSeamPair faces)) :
    endpointSum reading (((seams.flatMap (selectedSeamSides selected)).filter zeroFaceSide).map (edge cornerIndex)) =
    endpointSum reading (((seams.flatMap (exposedSeamSides selected)).filter zeroFaceSide).map (edge cornerIndex)) +
    endpointSum reading ((seams.flatMap (mixedSeamZeroSides selected)).map (edge cornerIndex)) := by
  induction seams with
  | nil => change (0 : Rational) = 0 + 0; ring1
  | cons seam rest ih =>
    change endpointSum reading (((selectedSeamSides selected seam ++
      rest.flatMap (selectedSeamSides selected)).filter zeroFaceSide).map (edge cornerIndex)) =
      endpointSum reading (((exposedSeamSides selected seam ++
        rest.flatMap (exposedSeamSides selected)).filter zeroFaceSide).map (edge cornerIndex)) +
      endpointSum reading ((mixedSeamZeroSides selected seam ++
        rest.flatMap (mixedSeamZeroSides selected)).map (edge cornerIndex))
    rw [Filter.filter_append, Filter.filter_append, Map.map_append, Map.map_append, Map.map_append,
      endpointSum_append, endpointSum_append, endpointSum_append, zero_seam_endpoint, ih]
    ring1

private theorem zero_loop_endpoint {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original)
    (reading : Fin (CoordinateTriangulation.triangleVertices (boxLineSequence box original).leaves).length → Rational) :
    endpointSum reading ((work.loopSides.filter zeroFaceSide).map (edge cornerIndex)) = 0 := by
  have loops : ∀ item ∈ (work.loopSides.filter zeroFaceSide).map (edge cornerIndex), item.start = item.finish := by
    intro item member
    obtain ⟨side, sideMember, equal⟩ := Map.mem_map.mp member
    have originalMember := (Filter.mem_filter.mp sideMember).1
    unfold FilteredIncidence.loopSides at originalMember
    have source := (Filter.mem_filter.mp originalMember).1
    obtain ⟨loop, _, same⟩ := Map.mem_map.mp source
    cases same
    cases equal
    have coords := loop_coordinates cornerIndex _ cornerIndex_coordinates loop
    exact cornerIndex_coherent loop.side.val.source loop.side.val.source
      loop.side.val.first loop.side.val.last coords
  generalize h : (work.loopSides.filter zeroFaceSide).map (edge cornerIndex) = sides at loops ⊢
  clear h
  induction sides with
  | nil => rfl
  | cons side rest ih =>
    have same := loops side (List.Mem.head rest)
    have tail := ih (fun item member => loops item (List.Mem.tail side member))
    change reading side.finish - reading side.start + endpointSum reading rest = 0
    rw [same, tail]
    ring1

/-- The original zero-face boundary, exposed and mixed-seam banks have zero endpoint coboundary.

Each selected zero face contributes its cyclic original slots. Reversed seam pairs and
loops cancel at their coherent original vertex indices for every rational reading.
-/
theorem FilteredIncidence.zero_boundary_exposed_mixed_endpoint {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original)
    (reading : Fin (CoordinateTriangulation.triangleVertices (boxLineSequence box original).leaves).length → Rational) :
    endpointSum reading ((work.boundarySides.filter zeroFaceSide).map (edge cornerIndex)) +
    endpointSum reading (work.zeroExposedSides.map (edge cornerIndex)) +
    endpointSum reading (work.mixedZeroSeamSides.map (edge cornerIndex)) = 0 := by
  have zero := zero_face_endpoint work reading
  have reorder := Stokes.EdgeReordering.ofPermutation
    (Permutation.map (edge cornerIndex) work.zeroFaceSides_perm_incidence)
  rw [endpointSum_perm reading reorder, work.incidenceSides_eq, work.internalSides_eq,
    Filter.filter_append, Filter.filter_append, Map.map_append, Map.map_append,
    endpointSum_append, endpointSum_append, zero_loop_endpoint] at zero
  change _ + (endpointSum reading
    (((work.indexed.val.1.flatMap (selectedSeamSides work.selected.val)).filter zeroFaceSide).map
      (edge cornerIndex)) + 0) = 0 at zero
  rw [zero_seam_endpoint_bank] at zero
  change _ + (endpointSum reading (work.zeroExposedSides.map (edge cornerIndex)) +
    endpointSum reading (work.mixedZeroSeamSides.map (edge cornerIndex)) + 0) = 0 at zero
  calc
    _ = _ + (endpointSum reading (work.zeroExposedSides.map (edge cornerIndex)) +
      endpointSum reading (work.mixedZeroSeamSides.map (edge cornerIndex)) + 0) := by ring1
    _ = 0 := zero

/-- A zero-area triangle with two points on a box side and the third off it has
identical side-scalar readings at the two supported points. -/
theorem zeroArea_supported_scalar_eq (box : Box) (boundary : Fin 4) (a b c : Canonical)
    (zero : coordinateTriangleArea a b c = 0)
    (ha : sideDistance box boundary a = 0) (hb : sideDistance box boundary b = 0)
    (hc : sideDistance box boundary c ≠ 0) :
    sideScalar boundary a = sideScalar boundary b := by
  let determinant := (b.re - a.re) * (c.im - a.im) - (b.im - a.im) * (c.re - a.re)
  have determinantZero : determinant = 0 := by
    have h := congrArg (fun value : Rational => value * 2) zero
    change (determinant / 2) * 2 = 0 * 2 at h
    rw [Fraction.Field.div_mul_cancel_of_ne determinant 2 (by decide)] at h
    calc
      determinant = 0 * 2 := h
      _ = 0 := Fraction.Field.zero_mul_direct 2
  have crossZero : (sideScalar boundary b - sideScalar boundary a) *
      (sideDistance box boundary c - sideDistance box boundary a) -
      (sideDistance box boundary b - sideDistance box boundary a) *
      (sideScalar boundary c - sideScalar boundary a) = 0 := by
    revert determinantZero
    refine Fin.cases ?_ (fun s => Fin.cases ?_ (fun s => Fin.cases ?_
      (fun s => Fin.cases ?_ (fun empty => Fin.elim0 empty) s) s) s) boundary
    · intro h
      rw [sideDistance_bottom, sideDistance_bottom, sideDistance_bottom]
      change (b.re - a.re) * ((c.im - box.yLower) - (a.im - box.yLower)) -
        ((b.im - box.yLower) - (a.im - box.yLower)) * (c.re - a.re) = 0
      calc
        _ = determinant := by dsimp only [determinant]; ring1
        _ = 0 := h
    · intro h
      change (b.im - a.im) * (sideDistance box (1 : Fin 4) c - sideDistance box (1 : Fin 4) a) -
        (sideDistance box (1 : Fin 4) b - sideDistance box (1 : Fin 4) a) * (c.im - a.im) = 0
      rw [sideDistance_right, sideDistance_right, sideDistance_right]
      calc
        _ = determinant := by dsimp only [determinant]; ring1
        _ = 0 := h
    · intro h
      change (b.re - a.re) * (sideDistance box (2 : Fin 4) c - sideDistance box (2 : Fin 4) a) -
        (sideDistance box (2 : Fin 4) b - sideDistance box (2 : Fin 4) a) * (c.re - a.re) = 0
      rw [sideDistance_top, sideDistance_top, sideDistance_top]
      calc
        _ = -determinant := by dsimp only [determinant]; ring1
        _ = 0 := by rw [h]; ring1
    · intro h
      change (b.im - a.im) * (sideDistance box (3 : Fin 4) c - sideDistance box (3 : Fin 4) a) -
        (sideDistance box (3 : Fin 4) b - sideDistance box (3 : Fin 4) a) * (c.im - a.im) = 0
      rw [sideDistance_left, sideDistance_left, sideDistance_left]
      calc
        _ = -determinant := by dsimp only [determinant]; ring1
        _ = 0 := by rw [h]; ring1
  rw [ha, hb] at crossZero
  have productZero : (sideScalar boundary b - sideScalar boundary a) *
      sideDistance box boundary c = 0 := by
    calc
      _ = (sideScalar boundary b - sideScalar boundary a) * (sideDistance box boundary c - 0) -
          (0 - 0) * (sideScalar boundary c - sideScalar boundary a) := by ring1
      _ = 0 := crossZero
  have scalarZero : sideScalar boundary b - sideScalar boundary a = 0 := by
    by_cases equal : sideScalar boundary b - sideScalar boundary a = 0
    · exact equal
    · exact False.elim ((Fraction.Field.mul_ne_zero_direct equal hc) productZero)
  calc
    sideScalar boundary a = (sideScalar boundary b - (sideScalar boundary b - sideScalar boundary a)) := by ring1
    _ = sideScalar boundary b := by rw [scalarZero]; ring1

/-- The signed scalar-cut contribution of one original indexed side.

Only an occurrence whose two actual endpoints lie on the chosen box side
contributes; the sign uses the source-minus-target convention of interval crossings.
-/
@[expose] def supportedScalarCut {faces : List CoordinateTriangle} (box : Box) (boundary : Fin 4)
    (cut : Rational) (side : IndexedSide faces) : Rational :=
  let endpoints := sourceCoordinates faces side.val
  if sideDistance box boundary endpoints.1 = 0 ∧ sideDistance box boundary endpoints.2 = 0 then
    (if sideScalar boundary endpoints.1 ≤ cut then 1 else 0) -
      (if sideScalar boundary endpoints.2 ≤ cut then 1 else 0)
  else 0

/-- A side that is not supported at both endpoints contributes no scalar cut. -/
theorem supportedScalarCut_of_unsupported {faces : List CoordinateTriangle} (box : Box)
    (boundary : Fin 4) (cut : Rational) (side : IndexedSide faces)
    (unsupported : ¬ (sideDistance box boundary (sourceCoordinates faces side.val).1 = 0 ∧
      sideDistance box boundary (sourceCoordinates faces side.val).2 = 0)) :
    supportedScalarCut box boundary cut side = 0 := by
  unfold supportedScalarCut
  rw [ite_eq_right unsupported]

/-- An original occurrence with equal endpoint readings contributes zero, even at a corner. -/
theorem supportedScalarCut_of_collapsed {faces : List CoordinateTriangle} (box : Box)
    (boundary : Fin 4) (cut : Rational) (side : IndexedSide faces)
    (same : (sourceCoordinates faces side.val).1 = (sourceCoordinates faces side.val).2) :
    supportedScalarCut box boundary cut side = 0 := by
  unfold supportedScalarCut
  dsimp only
  split
  · rw [same]
    ring1
  · rfl

/-- The supported cut between two coordinate readings. -/
private def pointSupportedCut (box : Box) (boundary : Fin 4) (cut : Rational)
    (first last : Canonical) : Rational :=
  if sideDistance box boundary first = 0 ∧ sideDistance box boundary last = 0 then
    (if sideScalar boundary first ≤ cut then 1 else 0) -
      (if sideScalar boundary last ≤ cut then 1 else 0)
  else 0

/-- The three original cyclic sides of a zero-area face have zero supported cut.

The test uses both actual endpoints for each side. If exactly two vertices lie
on the box side, collinearity forces their scalar readings to agree.
-/
theorem zeroArea_cyclic_supportedScalarCut {faces : List CoordinateTriangle}
    (box : Box) (boundary : Fin 4) (cut : Rational) (face : Fin faces.length)
    (zero : coordinateTriangleArea (faces[face.val]'face.isLt).first
      (faces[face.val]'face.isLt).second (faces[face.val]'face.isLt).third = 0) :
    supportedScalarCut box boundary cut (faceSide face 0) +
      supportedScalarCut box boundary cut (faceSide face 1) +
      supportedScalarCut box boundary cut (faceSide face 2) = 0 := by
  let a := (faces[face.val]'face.isLt).first
  let b := (faces[face.val]'face.isLt).second
  let c := (faces[face.val]'face.isLt).third
  change pointSupportedCut box boundary cut a b + pointSupportedCut box boundary cut b c +
    pointSupportedCut box boundary cut c a = 0
  change coordinateTriangleArea a b c = 0 at zero
  unfold pointSupportedCut
  by_cases ha : sideDistance box boundary a = 0
  · by_cases hb : sideDistance box boundary b = 0
    · by_cases hc : sideDistance box boundary c = 0
      · rw [ite_eq_left (show sideDistance box boundary a = 0 ∧
            sideDistance box boundary b = 0 from ⟨ha, hb⟩),
          ite_eq_left (show sideDistance box boundary b = 0 ∧
            sideDistance box boundary c = 0 from ⟨hb, hc⟩),
          ite_eq_left (show sideDistance box boundary c = 0 ∧
            sideDistance box boundary a = 0 from ⟨hc, ha⟩)]
        ring1
      · rw [ite_eq_left (show sideDistance box boundary a = 0 ∧
            sideDistance box boundary b = 0 from ⟨ha, hb⟩),
          ite_eq_right (show ¬ (sideDistance box boundary b = 0 ∧
            sideDistance box boundary c = 0) from fun h => hc h.2),
          ite_eq_right (show ¬ (sideDistance box boundary c = 0 ∧
            sideDistance box boundary a = 0) from fun h => hc h.1)]
        have same := zeroArea_supported_scalar_eq box boundary a b c zero ha hb hc
        rw [same]
        ring1
    · by_cases hc : sideDistance box boundary c = 0
      · rw [ite_eq_right (show ¬ (sideDistance box boundary a = 0 ∧
            sideDistance box boundary b = 0) from fun h => hb h.2),
          ite_eq_right (show ¬ (sideDistance box boundary b = 0 ∧
            sideDistance box boundary c = 0) from fun h => hb h.1),
          ite_eq_left (show sideDistance box boundary c = 0 ∧
            sideDistance box boundary a = 0 from ⟨hc, ha⟩)]
        have rotated := (Purelib.Integration.Energy.AffineTriangle.coordinateTriangleArea_cyclic b c a).trans
          ((Purelib.Integration.Energy.AffineTriangle.coordinateTriangleArea_cyclic a b c).trans zero)
        have same := zeroArea_supported_scalar_eq box boundary c a b rotated hc ha hb
        rw [same]
        ring1
      · rw [ite_eq_right (show ¬ (sideDistance box boundary a = 0 ∧
            sideDistance box boundary b = 0) from fun h => hb h.2),
          ite_eq_right (show ¬ (sideDistance box boundary b = 0 ∧
            sideDistance box boundary c = 0) from fun h => hb h.1),
          ite_eq_right (show ¬ (sideDistance box boundary c = 0 ∧
            sideDistance box boundary a = 0) from fun h => hc h.1)]
        ring1
  · by_cases hb : sideDistance box boundary b = 0
    · by_cases hc : sideDistance box boundary c = 0
      · rw [ite_eq_right (show ¬ (sideDistance box boundary a = 0 ∧
            sideDistance box boundary b = 0) from fun h => ha h.1),
          ite_eq_left (show sideDistance box boundary b = 0 ∧
            sideDistance box boundary c = 0 from ⟨hb, hc⟩),
          ite_eq_right (show ¬ (sideDistance box boundary c = 0 ∧
            sideDistance box boundary a = 0) from fun h => ha h.2)]
        have rotated := (Purelib.Integration.Energy.AffineTriangle.coordinateTriangleArea_cyclic a b c).trans zero
        have same := zeroArea_supported_scalar_eq box boundary b c a rotated hb hc ha
        rw [same]
        ring1
      · rw [ite_eq_right (show ¬ (sideDistance box boundary a = 0 ∧
            sideDistance box boundary b = 0) from fun h => ha h.1),
          ite_eq_right (show ¬ (sideDistance box boundary b = 0 ∧
            sideDistance box boundary c = 0) from fun h => hc h.2),
          ite_eq_right (show ¬ (sideDistance box boundary c = 0 ∧
            sideDistance box boundary a = 0) from fun h => hc h.1)]
        ring1
    · by_cases hc : sideDistance box boundary c = 0
      · rw [ite_eq_right (show ¬ (sideDistance box boundary a = 0 ∧
            sideDistance box boundary b = 0) from fun h => ha h.1),
          ite_eq_right (show ¬ (sideDistance box boundary b = 0 ∧
            sideDistance box boundary c = 0) from fun h => hb h.1),
          ite_eq_right (show ¬ (sideDistance box boundary c = 0 ∧
            sideDistance box boundary a = 0) from fun h => ha h.2)]
        ring1
      · rw [ite_eq_right (show ¬ (sideDistance box boundary a = 0 ∧
            sideDistance box boundary b = 0) from fun h => ha h.1),
          ite_eq_right (show ¬ (sideDistance box boundary b = 0 ∧
            sideDistance box boundary c = 0) from fun h => hb h.1),
          ite_eq_right (show ¬ (sideDistance box boundary c = 0 ∧
            sideDistance box boundary a = 0) from fun h => hc h.1)]
        ring1

/-- Sum the supported scalar-cut contributions in original occurrence order. -/
@[expose] def supportedScalarCutSum {faces : List CoordinateTriangle} (box : Box) (boundary : Fin 4)
    (cut : Rational) : List (IndexedSide faces) → Rational
  | [] => 0
  | side :: rest => supportedScalarCut box boundary cut side + supportedScalarCutSum box boundary cut rest

/-- Concatenation preserves the original supported-cut fold. -/
theorem supportedScalarCutSum_append {faces : List CoordinateTriangle} (box : Box) (boundary : Fin 4)
    (cut : Rational) (left right : List (IndexedSide faces)) :
    supportedScalarCutSum box boundary cut (left ++ right) =
      supportedScalarCutSum box boundary cut left + supportedScalarCutSum box boundary cut right := by
  induction left with
  | nil =>
    change supportedScalarCutSum box boundary cut right = 0 + supportedScalarCutSum box boundary cut right
    ring1
  | cons side rest ih =>
    change supportedScalarCut box boundary cut side + supportedScalarCutSum box boundary cut (rest ++ right) = _
    rw [ih]
    change _ = (supportedScalarCut box boundary cut side + supportedScalarCutSum box boundary cut rest) + _
    ring1

/-- Reordering original occurrences preserves their supported-cut fold. -/
theorem supportedScalarCutSum_perm {faces : List CoordinateTriangle} (box : Box) (boundary : Fin 4)
    (cut : Rational) {left right : List (IndexedSide faces)} (permutation : List.Perm left right) :
    supportedScalarCutSum box boundary cut left = supportedScalarCutSum box boundary cut right := by
  induction permutation with
  | nil => rfl
  | cons side tail ih => exact congrArg (fun value => supportedScalarCut box boundary cut side + value) ih
  | swap first second tail =>
    change supportedScalarCut box boundary cut second + (supportedScalarCut box boundary cut first + _) =
      supportedScalarCut box boundary cut first + (supportedScalarCut box boundary cut second + _)
    ring1
  | trans first second ihFirst ihSecond => exact ihFirst.trans ihSecond

/-- A zero-filtered original face contributes zero supported cut. -/
private theorem zero_cyclic_cut {faces : List CoordinateTriangle} (face : Fin faces.length)
    (box : Box) (boundary : Fin 4) (cut : Rational) :
    supportedScalarCutSum box boundary cut ((List.ofFn fun corner : Fin 3 => faceSide face corner).filter
      zeroFaceSide) = 0 := by
  change supportedScalarCutSum box boundary cut
    ([faceSide face 0, faceSide face 1, faceSide face 2].filter zeroFaceSide) = 0
  cases test : zeroFaceSide (faceSide face 0) with
  | false =>
    have first : zeroFaceSide (faceSide face 1) = false := test
    have second : zeroFaceSide (faceSide face 2) = false := test
    rw [Filter.filter_cons, Filter.filter_cons, Filter.filter_cons, test, first, second]
    rfl
  | true =>
    have first : zeroFaceSide (faceSide face 1) = true := test
    have second : zeroFaceSide (faceSide face 2) = true := test
    have zero : coordinateTriangleArea (faces[face.val]'face.isLt).first
        (faces[face.val]'face.isLt).second (faces[face.val]'face.isLt).third = 0 := of_decide_eq_true test
    rw [Filter.filter_cons, Filter.filter_cons, Filter.filter_cons, test, first, second]
    change supportedScalarCut box boundary cut (faceSide face 0) +
      (supportedScalarCut box boundary cut (faceSide face 1) +
        (supportedScalarCut box boundary cut (faceSide face 2) + 0)) = 0
    have balance := zeroArea_cyclic_supportedScalarCut box boundary cut face zero
    calc
      _ = (supportedScalarCut box boundary cut (faceSide face 0) +
        supportedScalarCut box boundary cut (faceSide face 1)) +
        supportedScalarCut box boundary cut (faceSide face 2) := by ring1
      _ = 0 := balance

/-- A list of original faces contributes zero after the zero-area filter. -/
private theorem zero_cyclic_cut_list {faces : List CoordinateTriangle} (box : Box) (boundary : Fin 4)
    (cut : Rational) (indices : List (Fin faces.length)) :
    supportedScalarCutSum box boundary cut ((indices.flatMap fun face =>
      List.ofFn fun corner : Fin 3 => faceSide face corner).filter zeroFaceSide) = 0 := by
  induction indices with
  | nil => rfl
  | cons face rest ih =>
    change supportedScalarCutSum box boundary cut (((List.ofFn fun corner : Fin 3 => faceSide face corner) ++
      rest.flatMap (fun face => List.ofFn fun corner : Fin 3 => faceSide face corner)).filter zeroFaceSide) = 0
    rw [Filter.filter_append, supportedScalarCutSum_append, zero_cyclic_cut, ih]
    rfl

/-- The selected original zero-area face occurrences have vanishing supported-cut fold. -/
theorem FilteredIncidence.zeroFaceSides_supportedScalarCut {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) (boundary : Fin 4) (cut : Rational) :
    supportedScalarCutSum box boundary cut (work.faceSides.filter zeroFaceSide) = 0 := by
  rw [← supportedScalarCutSum_perm box boundary cut work.zeroEnumeratedSides_perm_faceSides]
  unfold FilteredIncidence.enumeratedSides
  let indices := (List.ofFn fun index : Fin work.selected.val.length => index).map work.selectedFaceIndex
  have flat : ((List.ofFn fun index : Fin work.selected.val.length => index).flatMap
      (fun index => List.ofFn fun corner : Fin 3 => faceSide (work.selectedFaceIndex index) corner)) =
      indices.flatMap (fun face => List.ofFn fun corner : Fin 3 => faceSide face corner) := by
    unfold indices
    exact (Flatten.flatMap_map (fun face => List.ofFn fun corner : Fin 3 => faceSide face corner)
      work.selectedFaceIndex (List.ofFn fun index : Fin work.selected.val.length => index)).symm
  rw [flat]
  exact zero_cyclic_cut_list box boundary cut indices

/-- A reversed original seam pair has opposite supported-cut contributions. -/
theorem supportedScalarCut_seam {faces : List CoordinateTriangle} (box : Box) (boundary : Fin 4)
    (cut : Rational) (seam : IndexedSeamPair faces) :
    supportedScalarCut box boundary cut seam.reverseSide +
      supportedScalarCut box boundary cut seam.forwardSide = 0 := by
  unfold supportedScalarCut
  rw [seam.reverseSide_coordinates]
  dsimp only [Prod.swap]
  let first := (sourceCoordinates faces seam.forwardSide.val).1
  let last := (sourceCoordinates faces seam.forwardSide.val).2
  by_cases support : sideDistance box boundary first = 0 ∧ sideDistance box boundary last = 0
  · have reverse : sideDistance box boundary last = 0 ∧ sideDistance box boundary first = 0 :=
      ⟨support.2, support.1⟩
    rw [ite_eq_left reverse, ite_eq_left support]
    ring1
  · have reverse : ¬ (sideDistance box boundary last = 0 ∧ sideDistance box boundary first = 0) :=
      fun h => support ⟨h.2, h.1⟩
    rw [ite_eq_right reverse, ite_eq_right support]
    ring1

/-- The zero-filtered sides of one retained seam split into exposed and mixed sides. -/
private theorem zero_seam_cut {faces : List CoordinateTriangle} (box : Box) (boundary : Fin 4)
    (cut : Rational) (selected : List (CoordinateTriangle × Nat)) (seam : IndexedSeamPair faces) :
    supportedScalarCutSum box boundary cut ((selectedSeamSides selected seam).filter zeroFaceSide) =
    supportedScalarCutSum box boundary cut ((exposedSeamSides selected seam).filter zeroFaceSide) +
    supportedScalarCutSum box boundary cut (mixedSeamZeroSides selected seam) := by
  cases disposition : seamDisposition selected seam with
  | both =>
    rw [selectedSeamSides, exposedSeamSides, mixedSeamZeroSides, disposition,
      Filter.filter_cons, Filter.filter_cons, List.filter_nil]
    cases reverse : zeroFaceSide seam.reverseSide <;> cases forward : zeroFaceSide seam.forwardSide
    · change (0 : Rational) = 0 + 0; ring1
    · change supportedScalarCut box boundary cut seam.forwardSide + 0 =
        0 + (supportedScalarCut box boundary cut seam.forwardSide + 0)
      ring1
    · change supportedScalarCut box boundary cut seam.reverseSide + 0 =
        0 + (supportedScalarCut box boundary cut seam.reverseSide + 0)
      ring1
    · change supportedScalarCut box boundary cut seam.reverseSide +
        (supportedScalarCut box boundary cut seam.forwardSide + 0) = 0 + 0
      have zero := supportedScalarCut_seam box boundary cut seam
      calc
        _ = supportedScalarCut box boundary cut seam.reverseSide +
          supportedScalarCut box boundary cut seam.forwardSide := by ring1
        _ = 0 := zero
        _ = 0 + 0 := by ring1
  | forwardOnly =>
    rw [selectedSeamSides, exposedSeamSides, mixedSeamZeroSides, disposition,
      Filter.filter_cons, List.filter_nil]
    cases forward : zeroFaceSide seam.forwardSide
    · change (0 : Rational) = 0 + 0; ring1
    · change supportedScalarCut box boundary cut seam.forwardSide + 0 =
        (supportedScalarCut box boundary cut seam.forwardSide + 0) + 0
      ring1
  | reverseOnly =>
    rw [selectedSeamSides, exposedSeamSides, mixedSeamZeroSides, disposition,
      Filter.filter_cons, List.filter_nil]
    cases reverse : zeroFaceSide seam.reverseSide
    · change (0 : Rational) = 0 + 0; ring1
    · change supportedScalarCut box boundary cut seam.reverseSide + 0 =
        (supportedScalarCut box boundary cut seam.reverseSide + 0) + 0
      ring1
  | neither =>
    rw [selectedSeamSides, exposedSeamSides, mixedSeamZeroSides, disposition]
    change (0 : Rational) = 0 + 0
    ring1

/-- The retained ordered seam bank preserves both exposed and mixed contributions. -/
private theorem zero_seam_cut_bank {faces : List CoordinateTriangle} (box : Box) (boundary : Fin 4)
    (cut : Rational) (selected : List (CoordinateTriangle × Nat)) (seams : List (IndexedSeamPair faces)) :
    supportedScalarCutSum box boundary cut ((seams.flatMap (selectedSeamSides selected)).filter zeroFaceSide) =
    supportedScalarCutSum box boundary cut ((seams.flatMap (exposedSeamSides selected)).filter zeroFaceSide) +
    supportedScalarCutSum box boundary cut (seams.flatMap (mixedSeamZeroSides selected)) := by
  induction seams with
  | nil => change (0 : Rational) = 0 + 0; ring1
  | cons seam rest ih =>
    change supportedScalarCutSum box boundary cut ((selectedSeamSides selected seam ++
      rest.flatMap (selectedSeamSides selected)).filter zeroFaceSide) =
      supportedScalarCutSum box boundary cut ((exposedSeamSides selected seam ++
        rest.flatMap (exposedSeamSides selected)).filter zeroFaceSide) +
      supportedScalarCutSum box boundary cut (mixedSeamZeroSides selected seam ++
        rest.flatMap (mixedSeamZeroSides selected))
    rw [Filter.filter_append, Filter.filter_append, supportedScalarCutSum_append,
      supportedScalarCutSum_append, supportedScalarCutSum_append, zero_seam_cut, ih]
    ring1

/-- Original selected zero-area loop occurrences contribute no supported cut. -/
private theorem zero_loop_cut {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) (boundary : Fin 4) (cut : Rational) :
    supportedScalarCutSum box boundary cut (work.loopSides.filter zeroFaceSide) = 0 := by
  have loops : ∀ side ∈ work.loopSides.filter zeroFaceSide, supportedScalarCut box boundary cut side = 0 := by
    intro side sideMember
    have originalMember := (Filter.mem_filter.mp sideMember).1
    unfold FilteredIncidence.loopSides at originalMember
    have source := (Filter.mem_filter.mp originalMember).1
    obtain ⟨loop, _, same⟩ := Map.mem_map.mp source
    cases same
    apply supportedScalarCut_of_collapsed
    exact (congrArg Prod.fst loop.coordinates).trans (congrArg Prod.snd loop.coordinates).symm
  generalize h : work.loopSides.filter zeroFaceSide = sides at loops ⊢
  clear h
  induction sides with
  | nil => rfl
  | cons side rest ih =>
    have same := loops side (List.Mem.head rest)
    have tail := ih (fun item member => loops item (List.Mem.tail side member))
    change supportedScalarCut box boundary cut side + supportedScalarCutSum box boundary cut rest = 0
    rw [same, tail]
    ring1

/-- Zero-area boundary, exposed and mixed-seam occurrences have zero supported-cut sum.

The original selected face slots are reordered into their retained incidence
banks. Reversed seams and collapsed loops cancel; mixed seams stay in the sum.
-/
theorem FilteredIncidence.zero_boundary_exposed_mixed_supportedScalarCut {box : Box}
    {original : CoordinateTriangle} (work : FilteredIncidence box original)
    (boundary : Fin 4) (cut : Rational) :
    supportedScalarCutSum box boundary cut (work.boundarySides.filter zeroFaceSide) +
    supportedScalarCutSum box boundary cut work.zeroExposedSides +
    supportedScalarCutSum box boundary cut work.mixedZeroSeamSides = 0 := by
  have zero := work.zeroFaceSides_supportedScalarCut boundary cut
  rw [supportedScalarCutSum_perm box boundary cut work.zeroFaceSides_perm_incidence,
    work.incidenceSides_eq, work.internalSides_eq, Filter.filter_append, Filter.filter_append,
    supportedScalarCutSum_append, supportedScalarCutSum_append, zero_loop_cut] at zero
  change _ + (supportedScalarCutSum box boundary cut
    ((work.indexed.val.1.flatMap (selectedSeamSides work.selected.val)).filter zeroFaceSide) + 0) = 0 at zero
  rw [zero_seam_cut_bank] at zero
  change _ + (supportedScalarCutSum box boundary cut work.zeroExposedSides +
    supportedScalarCutSum box boundary cut work.mixedZeroSeamSides + 0) = 0 at zero
  calc
    _ = _ + (supportedScalarCutSum box boundary cut work.zeroExposedSides +
      supportedScalarCutSum box boundary cut work.mixedZeroSeamSides + 0) := by ring1
    _ = 0 := zero

/-- A supported side-position fold agrees with the scalar crossing fold on the same positions. -/
private theorem sidePositions_supportedCut_crossings_aux {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) (proper : box.Proper) (boundary : Fin 4) (cut : Rational)
    (positions : List (Fin work.exposedSides.length))
    (members : ∀ position ∈ positions, position ∈ work.sidePositions boundary) :
    supportedScalarCutSum box boundary cut (positions.map work.exposedAt) =
      IntervalFlux.crossings (positions.map fun position =>
        let e := edge cornerIndex (work.exposedAt position)
        let vertices := CoordinateTriangulation.triangleVertices (boxLineSequence box original).leaves
        (sideScalar boundary (CoordinateTriangulation.vertexAt vertices e.start),
          sideScalar boundary (CoordinateTriangulation.vertexAt vertices e.finish))) cut := by
  induction positions with
  | nil => rfl
  | cons position rest ih =>
    have supported := work.sidePositions_support proper boundary position (members position (List.Mem.head _))
    have coordinates := edge_coordinates cornerIndex _ cornerIndex_coordinates (work.exposedAt position)
    have current : supportedScalarCut box boundary cut (work.exposedAt position) =
        (if sideScalar boundary (CoordinateTriangulation.vertexAt
          (CoordinateTriangulation.triangleVertices (boxLineSequence box original).leaves)
          (edge cornerIndex (work.exposedAt position)).start) ≤ cut then 1 else 0) -
        (if sideScalar boundary (CoordinateTriangulation.vertexAt
          (CoordinateTriangulation.triangleVertices (boxLineSequence box original).leaves)
          (edge cornerIndex (work.exposedAt position)).finish) ≤ cut then 1 else 0) := by
      unfold supportedScalarCut
      dsimp only
      rw [ite_eq_left supported, ← coordinates]
    have tail := ih (fun item member => members item (List.Mem.tail position member))
    change supportedScalarCut box boundary cut (work.exposedAt position) +
      supportedScalarCutSum box boundary cut (rest.map work.exposedAt) = _
    change _ = ((if sideScalar boundary (CoordinateTriangulation.vertexAt
          (CoordinateTriangulation.triangleVertices (boxLineSequence box original).leaves)
          (edge cornerIndex (work.exposedAt position)).start) ≤ cut then 1 else 0) -
        (if sideScalar boundary (CoordinateTriangulation.vertexAt
          (CoordinateTriangulation.triangleVertices (boxLineSequence box original).leaves)
          (edge cornerIndex (work.exposedAt position)).finish) ≤ cut then 1 else 0)) + _
    rw [current, tail]
    rfl

/-- The original side-position cut fold is the crossing fold of its retained scalar bank.

The same position list and original indexed endpoint readings are used on both
sides; a proper box supplies the existing partition's support certificate.
-/
theorem FilteredIncidence.sidePositions_supportedCut_crossings {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) (proper : box.Proper) (boundary : Fin 4) (cut : Rational) :
    supportedScalarCutSum box boundary cut ((work.sidePositions boundary).map work.exposedAt) =
      IntervalFlux.crossings (work.sideScalarBank boundary) cut := by
  exact sidePositions_supportedCut_crossings_aux work proper boundary cut _ (fun _ member => member)

/-- Selected zero-face positions read their own ordered subfold of the original scalar bank. -/
theorem FilteredIncidence.zeroSidePositions_supportedCut_crossings {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) (proper : box.Proper) (boundary : Fin 4) (cut : Rational) :
    let positions := (work.sidePositions boundary).filter (fun position => zeroFaceSide (work.exposedAt position))
    supportedScalarCutSum box boundary cut (positions.map work.exposedAt) =
      IntervalFlux.crossings (positions.map fun position =>
        let e := edge cornerIndex (work.exposedAt position)
        let vertices := CoordinateTriangulation.triangleVertices (boxLineSequence box original).leaves
        (sideScalar boundary (CoordinateTriangulation.vertexAt vertices e.start),
          sideScalar boundary (CoordinateTriangulation.vertexAt vertices e.finish))) cut := by
  apply sidePositions_supportedCut_crossings_aux work proper boundary cut
  intro position member
  exact (Filter.mem_filter.mp member).1

/-- A zero rational difference identifies its two endpoints. -/
private theorem supportedCut_eq_of_sub_zero (a b : Rational) (zero : a - b = 0) : a = b := by
  calc
    a = (a - b) + b := by ring1
    _ = 0 + b := congrArg (fun value : Rational => value + b) zero
    _ = b := by ring1

/-- Two points supported by two distinct sides of a proper box coincide.

Opposite sides are disjoint by properness. Adjacent sides fix both coordinate
readings, so a side with two support labels is a collapsed occurrence.
-/
theorem equal_of_two_side_supports (box : Box) (proper : box.Proper) (first second : Fin 4)
    (different : first ≠ second) (a b : Canonical)
    (firstSupport : sideDistance box first a = 0 ∧ sideDistance box first b = 0)
    (secondSupport : sideDistance box second a = 0 ∧ sideDistance box second b = 0) : a = b := by
  have bottom (point : Canonical) (h : sideDistance box 0 point = 0) : point.im = box.yLower :=
    supportedCut_eq_of_sub_zero _ _ ((sideDistance_bottom box point).symm.trans h)
  have right (point : Canonical) (h : sideDistance box 1 point = 0) : point.re = box.xUpper :=
    (supportedCut_eq_of_sub_zero _ _ ((sideDistance_right box point).symm.trans h)).symm
  have top (point : Canonical) (h : sideDistance box 2 point = 0) : point.im = box.yUpper :=
    (supportedCut_eq_of_sub_zero _ _ ((sideDistance_top box point).symm.trans h)).symm
  have left (point : Canonical) (h : sideDistance box 3 point = 0) : point.re = box.xLower :=
    supportedCut_eq_of_sub_zero _ _ ((sideDistance_left box point).symm.trans h)
  revert firstSupport secondSupport different
  refine Fin.cases ?_ (fun n => Fin.cases ?_ (fun n => Fin.cases ?_
    (fun n => Fin.cases ?_ (fun empty => Fin.elim0 empty) n) n) n) first
  · refine Fin.cases ?_ (fun n => Fin.cases ?_ (fun n => Fin.cases ?_
      (fun n => Fin.cases ?_ (fun empty => Fin.elim0 empty) n) n) n) second
    · intro different firstSupport secondSupport
      change (0 : Fin 4) ≠ 0 at different
      exact False.elim (different rfl)
    · intro different firstSupport secondSupport
      change sideDistance box (0 : Fin 4) a = 0 ∧
        sideDistance box (0 : Fin 4) b = 0 at firstSupport
      change sideDistance box (1 : Fin 4) a = 0 ∧
        sideDistance box (1 : Fin 4) b = 0 at secondSupport
      exact Canonical.ext ((right a secondSupport.1).trans (right b secondSupport.2).symm)
        ((bottom a firstSupport.1).trans (bottom b firstSupport.2).symm)
    · intro different firstSupport secondSupport
      change sideDistance box (0 : Fin 4) a = 0 ∧
        sideDistance box (0 : Fin 4) b = 0 at firstSupport
      change sideDistance box (2 : Fin 4) a = 0 ∧
        sideDistance box (2 : Fin 4) b = 0 at secondSupport
      have same : box.yLower = box.yUpper :=
        (bottom a firstSupport.1).symm.trans (top a secondSupport.1)
      have strict := proper.2
      rw [same] at strict
      exact False.elim ((lt_irrefl _) strict)
    · intro different firstSupport secondSupport
      change sideDistance box (0 : Fin 4) a = 0 ∧
        sideDistance box (0 : Fin 4) b = 0 at firstSupport
      change sideDistance box (3 : Fin 4) a = 0 ∧
        sideDistance box (3 : Fin 4) b = 0 at secondSupport
      exact Canonical.ext ((left a secondSupport.1).trans (left b secondSupport.2).symm)
        ((bottom a firstSupport.1).trans (bottom b firstSupport.2).symm)
  · refine Fin.cases ?_ (fun n => Fin.cases ?_ (fun n => Fin.cases ?_
      (fun n => Fin.cases ?_ (fun empty => Fin.elim0 empty) n) n) n) second
    · intro different firstSupport secondSupport
      change sideDistance box (1 : Fin 4) a = 0 ∧
        sideDistance box (1 : Fin 4) b = 0 at firstSupport
      change sideDistance box (0 : Fin 4) a = 0 ∧
        sideDistance box (0 : Fin 4) b = 0 at secondSupport
      exact Canonical.ext ((right a firstSupport.1).trans (right b firstSupport.2).symm)
        ((bottom a secondSupport.1).trans (bottom b secondSupport.2).symm)
    · intro different firstSupport secondSupport
      change (1 : Fin 4) ≠ 1 at different
      exact False.elim (different rfl)
    · intro different firstSupport secondSupport
      change sideDistance box (1 : Fin 4) a = 0 ∧
        sideDistance box (1 : Fin 4) b = 0 at firstSupport
      change sideDistance box (2 : Fin 4) a = 0 ∧
        sideDistance box (2 : Fin 4) b = 0 at secondSupport
      exact Canonical.ext ((right a firstSupport.1).trans (right b firstSupport.2).symm)
        ((top a secondSupport.1).trans (top b secondSupport.2).symm)
    · intro different firstSupport secondSupport
      change sideDistance box (1 : Fin 4) a = 0 ∧
        sideDistance box (1 : Fin 4) b = 0 at firstSupport
      change sideDistance box (3 : Fin 4) a = 0 ∧
        sideDistance box (3 : Fin 4) b = 0 at secondSupport
      have same : box.xLower = box.xUpper :=
        (left a secondSupport.1).symm.trans (right a firstSupport.1)
      have strict := proper.1
      rw [same] at strict
      exact False.elim ((lt_irrefl _) strict)
  · refine Fin.cases ?_ (fun n => Fin.cases ?_ (fun n => Fin.cases ?_
      (fun n => Fin.cases ?_ (fun empty => Fin.elim0 empty) n) n) n) second
    · intro different firstSupport secondSupport
      change sideDistance box (2 : Fin 4) a = 0 ∧
        sideDistance box (2 : Fin 4) b = 0 at firstSupport
      change sideDistance box (0 : Fin 4) a = 0 ∧
        sideDistance box (0 : Fin 4) b = 0 at secondSupport
      have same : box.yLower = box.yUpper :=
        (bottom a secondSupport.1).symm.trans (top a firstSupport.1)
      have strict := proper.2
      rw [same] at strict
      exact False.elim ((lt_irrefl _) strict)
    · intro different firstSupport secondSupport
      change sideDistance box (2 : Fin 4) a = 0 ∧
        sideDistance box (2 : Fin 4) b = 0 at firstSupport
      change sideDistance box (1 : Fin 4) a = 0 ∧
        sideDistance box (1 : Fin 4) b = 0 at secondSupport
      exact Canonical.ext ((right a secondSupport.1).trans (right b secondSupport.2).symm)
        ((top a firstSupport.1).trans (top b firstSupport.2).symm)
    · intro different firstSupport secondSupport
      change (2 : Fin 4) ≠ 2 at different
      exact False.elim (different rfl)
    · intro different firstSupport secondSupport
      change sideDistance box (2 : Fin 4) a = 0 ∧
        sideDistance box (2 : Fin 4) b = 0 at firstSupport
      change sideDistance box (3 : Fin 4) a = 0 ∧
        sideDistance box (3 : Fin 4) b = 0 at secondSupport
      exact Canonical.ext ((left a secondSupport.1).trans (left b secondSupport.2).symm)
        ((top a firstSupport.1).trans (top b firstSupport.2).symm)
  · refine Fin.cases ?_ (fun n => Fin.cases ?_ (fun n => Fin.cases ?_
      (fun n => Fin.cases ?_ (fun empty => Fin.elim0 empty) n) n) n) second
    · intro different firstSupport secondSupport
      change sideDistance box (3 : Fin 4) a = 0 ∧
        sideDistance box (3 : Fin 4) b = 0 at firstSupport
      change sideDistance box (0 : Fin 4) a = 0 ∧
        sideDistance box (0 : Fin 4) b = 0 at secondSupport
      exact Canonical.ext ((left a firstSupport.1).trans (left b firstSupport.2).symm)
        ((bottom a secondSupport.1).trans (bottom b secondSupport.2).symm)
    · intro different firstSupport secondSupport
      change sideDistance box (3 : Fin 4) a = 0 ∧
        sideDistance box (3 : Fin 4) b = 0 at firstSupport
      change sideDistance box (1 : Fin 4) a = 0 ∧
        sideDistance box (1 : Fin 4) b = 0 at secondSupport
      have same : box.xLower = box.xUpper :=
        (left a firstSupport.1).symm.trans (right a secondSupport.1)
      have strict := proper.1
      rw [same] at strict
      exact False.elim ((lt_irrefl _) strict)
    · intro different firstSupport secondSupport
      change sideDistance box (3 : Fin 4) a = 0 ∧
        sideDistance box (3 : Fin 4) b = 0 at firstSupport
      change sideDistance box (2 : Fin 4) a = 0 ∧
        sideDistance box (2 : Fin 4) b = 0 at secondSupport
      exact Canonical.ext ((left a firstSupport.1).trans (left b firstSupport.2).symm)
        ((top a secondSupport.1).trans (top b secondSupport.2).symm)
    · intro different firstSupport secondSupport
      change (3 : Fin 4) ≠ 3 at different
      exact False.elim (different rfl)

/-- An exposed side assigned elsewhere has zero supported cut on this side.

A second support label forces its endpoints to coincide in a proper box. If it
is not supported on this side, its cut already vanishes by definition.
-/
theorem FilteredIncidence.supportedScalarCut_of_otherSide {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) (proper : box.Proper)
    (side : IndexedSide (boxLineSequence box original).leaves)
    (member : side ∈ work.exposedSides) (boundary : Fin 4) (cut : Rational)
    (different : supportingSide side ≠ boundary) : supportedScalarCut box boundary cut side = 0 := by
  let ends := sourceCoordinates (boxLineSequence box original).leaves side.val
  by_cases supported : sideDistance box boundary ends.1 = 0 ∧ sideDistance box boundary ends.2 = 0
  · have other := work.supportingSide_support proper side member
    change sideDistance box (supportingSide side) ends.1 = 0 ∧
      sideDistance box (supportingSide side) ends.2 = 0 at other
    have same := equal_of_two_side_supports box proper boundary (supportingSide side)
      (Ne.symm different) ends.1 ends.2 supported other
    exact supportedScalarCut_of_collapsed box boundary cut side same
  · apply supportedScalarCut_of_unsupported
    exact supported

/-- Decide membership of an original exposed position by structural finite-index equality. -/
@[instance_reducible] private def positionMembership {size : Nat} (position : Fin size) (positions : List (Fin size)) :
    Decidable (position ∈ positions) :=
  @Purelib.Data.List.Membership.decideEq (Fin size) (instDecidableEqFin size) position positions

attribute [local instance 1002] positionMembership

/-- Restricting exposed positions to their assigned side drops only zero cuts. -/
private theorem exposed_position_filter {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) (proper : box.Proper) (boundary : Fin 4) (cut : Rational)
    (positions : List (Fin work.exposedSides.length)) :
    supportedScalarCutSum box boundary cut (positions.map work.exposedAt) =
      supportedScalarCutSum box boundary cut
        ((positions.filter fun position => decide (position ∈ work.sidePositions boundary)).map work.exposedAt) := by
  induction positions with
  | nil => rfl
  | cons position rest ih =>
    rw [Filter.filter_cons]
    by_cases assigned : position ∈ work.sidePositions boundary
    · rw [decide_eq_true assigned, ite_eq_left rfl]
      change supportedScalarCut box boundary cut (work.exposedAt position) + _ =
        supportedScalarCut box boundary cut (work.exposedAt position) + _
      exact congrArg (fun value => supportedScalarCut box boundary cut (work.exposedAt position) + value) ih
    · rw [decide_eq_false assigned, ite_eq_right (by decide : false ≠ true)]
      have different : supportingSide (work.exposedAt position) ≠ boundary := by
        intro equal
        exact assigned ((work.mem_sidePositions boundary position).mpr equal)
      have member : work.exposedAt position ∈ work.exposedSides := by
        rw [← work.exposedAt_readback]
        exact OfFn.Basic.mem_ofFn.mpr ⟨position, rfl⟩
      have zeroCut := work.supportedScalarCut_of_otherSide proper (work.exposedAt position)
        member boundary cut different
      change supportedScalarCut box boundary cut (work.exposedAt position) + _ = _
      rw [zeroCut, ih]
      ring1

/-- The complete exposed supported-cut fold equals the original side scalar-bank crossings.

Every original exposed occurrence is retained. Occurrences assigned to another
side contribute zero, including collapsed sides supported at a corner tie.
-/
theorem FilteredIncidence.exposed_supportedCut_crossings {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) (proper : box.Proper) (boundary : Fin 4) (cut : Rational) :
    supportedScalarCutSum box boundary cut work.exposedSides =
      IntervalFlux.crossings (work.sideScalarBank boundary) cut := by
  let all := List.ofFn fun position : Fin work.exposedSides.length => position
  let selected := all.filter fun position => decide (position ∈ work.sidePositions boundary)
  have permutation : List.Perm selected (work.sidePositions boundary) := by
    apply Permutation.of_nodup_mem_iff
    · apply Filter.pairwise_filter
      exact OfFn.Nodup.nodup_ofFn_of_injective (fun _ _ equal => equal)
    · exact work.sidePositions_nodup boundary
    · intro position
      constructor
      · intro member
        exact of_decide_eq_true (Filter.mem_filter.mp member).2
      · intro member
        apply Filter.mem_filter.mpr
        exact ⟨OfFn.Basic.mem_ofFn.mpr ⟨position, rfl⟩, decide_eq_true member⟩
  have fold := exposed_position_filter work proper boundary cut all
  have readback : all.map work.exposedAt = work.exposedSides := by
    unfold all
    rw [OfFn.Basic.map_ofFn]
    exact work.exposedAt_readback
  rw [readback] at fold
  calc
    _ = supportedScalarCutSum box boundary cut (selected.map work.exposedAt) := fold
    _ = supportedScalarCutSum box boundary cut ((work.sidePositions boundary).map work.exposedAt) :=
      supportedScalarCutSum_perm box boundary cut (Permutation.map work.exposedAt permutation)
    _ = _ := work.sidePositions_supportedCut_crossings proper boundary cut

/-- Restricting to assigned positions drops only zero supported-cut contributions. -/
private theorem zeroExposed_position_filter {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) (proper : box.Proper) (boundary : Fin 4) (cut : Rational)
    (positions : List (Fin work.exposedSides.length)) :
    supportedScalarCutSum box boundary cut ((positions.map work.exposedAt).filter zeroFaceSide) =
      supportedScalarCutSum box boundary cut
        (((positions.filter fun position => decide (position ∈ work.sidePositions boundary)).filter
          fun position => zeroFaceSide (work.exposedAt position)).map work.exposedAt) := by
  induction positions with
  | nil => rfl
  | cons position rest ih =>
    change supportedScalarCutSum box boundary cut
      ((work.exposedAt position :: rest.map work.exposedAt).filter zeroFaceSide) = _
    rw [Filter.filter_cons, Filter.filter_cons]
    by_cases assigned : position ∈ work.sidePositions boundary
    · rw [decide_eq_true assigned, ite_eq_left rfl, Filter.filter_cons]
      cases zero : zeroFaceSide (work.exposedAt position) with
      | false => exact ih
      | true =>
        change supportedScalarCut box boundary cut (work.exposedAt position) + _ =
          supportedScalarCut box boundary cut (work.exposedAt position) + _
        exact congrArg (fun value => supportedScalarCut box boundary cut (work.exposedAt position) + value) ih
    · rw [decide_eq_false assigned, ite_eq_right (by decide : false ≠ true)]
      cases zero : zeroFaceSide (work.exposedAt position) with
      | false =>
        exact ih
      | true =>
        have different : supportingSide (work.exposedAt position) ≠ boundary := by
          intro equal
          exact assigned ((work.mem_sidePositions boundary position).mpr equal)
        have member : work.exposedAt position ∈ work.exposedSides := by
          rw [← work.exposedAt_readback]
          exact OfFn.Basic.mem_ofFn.mpr ⟨position, rfl⟩
        have zeroCut := work.supportedScalarCut_of_otherSide proper (work.exposedAt position)
          member boundary cut different
        change supportedScalarCut box boundary cut (work.exposedAt position) + _ = _
        rw [zeroCut, ih]
        ring1

/-- The zero-exposed supported cut is the crossing fold of the original selected side positions.

The side positions are filtered by their original zero-face test without
identifying repeated occurrences. An occurrence assigned to another side
contributes zero even when its collapsed endpoints lie at a corner tie.
-/
theorem FilteredIncidence.zeroExposed_supportedCut_crossings {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) (proper : box.Proper) (boundary : Fin 4) (cut : Rational) :
    let positions := (work.sidePositions boundary).filter (fun position => zeroFaceSide (work.exposedAt position))
    supportedScalarCutSum box boundary cut work.zeroExposedSides =
      IntervalFlux.crossings (positions.map fun position =>
        let e := edge cornerIndex (work.exposedAt position)
        let vertices := CoordinateTriangulation.triangleVertices (boxLineSequence box original).leaves
        (sideScalar boundary (CoordinateTriangulation.vertexAt vertices e.start),
          sideScalar boundary (CoordinateTriangulation.vertexAt vertices e.finish))) cut := by
  let all := List.ofFn fun position : Fin work.exposedSides.length => position
  let selected := all.filter fun position => decide (position ∈ work.sidePositions boundary)
  have permutation : List.Perm selected (work.sidePositions boundary) := by
    apply Permutation.of_nodup_mem_iff
    · apply Filter.pairwise_filter
      exact OfFn.Nodup.nodup_ofFn_of_injective (fun _ _ equal => equal)
    · exact work.sidePositions_nodup boundary
    · intro position
      constructor
      · intro member
        exact of_decide_eq_true (Filter.mem_filter.mp member).2
      · intro member
        apply Filter.mem_filter.mpr
        exact ⟨OfFn.Basic.mem_ofFn.mpr ⟨position, rfl⟩, decide_eq_true member⟩
  have fold := zeroExposed_position_filter work proper boundary cut all
  have readback : all.map work.exposedAt = work.exposedSides := by
    unfold all
    rw [OfFn.Basic.map_ofFn]
    exact work.exposedAt_readback
  rw [readback] at fold
  change supportedScalarCutSum box boundary cut work.zeroExposedSides =
    supportedScalarCutSum box boundary cut
      ((selected.filter (fun position => zeroFaceSide (work.exposedAt position))).map work.exposedAt) at fold
  have retained := Permutation.map work.exposedAt (filter_perm (fun position => zeroFaceSide (work.exposedAt position))
    permutation)
  calc
    _ = supportedScalarCutSum box boundary cut
      ((selected.filter (fun position => zeroFaceSide (work.exposedAt position))).map work.exposedAt) := fold
    _ = supportedScalarCutSum box boundary cut
      (((work.sidePositions boundary).filter (fun position => zeroFaceSide (work.exposedAt position))).map
        work.exposedAt) := supportedScalarCutSum_perm box boundary cut retained
    _ = _ := work.zeroSidePositions_supportedCut_crossings proper boundary cut

end Purelib.Geometry.Triangles.ClippedTriangle.Planar

end
