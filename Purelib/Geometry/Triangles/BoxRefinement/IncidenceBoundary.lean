module

public import Purelib.Geometry.Triangles.BoxRefinement
public import Purelib.Topology.Polygon.Stokes
public import Purelib.Geometry.Polygons.SignedArea.CoordinateBoundary
import Purelib.Data.List.Flatten
import Purelib.Data.List.Map
import Purelib.Data.List.Nodup
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Nodup
import Purelib.Data.List.Permutation
import Purelib.Topology.Mesh.CoordinateTriangulation
import Purelib.Topology.Polygon.Stokes.Relabeling

/-! # Original incidence endpoint readback

The edge attached to an indexed side uses its original face and corner slots.
Coordinate correspondence is read from those slots, so equal coordinate values
never identify the side occurrences themselves.
-/

public section

namespace Purelib.Geometry.Triangles.BoxRefinement.IncidenceBoundary

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Topology.Mesh (CoordinateTriangulation)
open Purelib.Topology.Polygon
open Purelib.Topology.Polygon.Stokes (OrientedEdge OrientedTriangle)
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Data.List

/-- The original cyclic side at one face occurrence and one corner slot. -/
@[expose] def faceSide {faces : List CoordinateTriangle}
    (face : Fin faces.length) (corner : Fin 3) : IndexedSide faces :=
  ⟨⟨face, corner, (crossingChildSource 0 corner).last⟩, rfl⟩

/-- Enumerate each original face occurrence and its three cyclic sides in order. -/
@[expose] def faceSides (faces : List CoordinateTriangle) : List (IndexedSide faces) :=
  (List.ofFn fun face : Fin faces.length => face).flatMap fun face =>
    List.ofFn fun corner : Fin 3 => faceSide face corner

/-- The face-side enumeration contains each indexed side occurrence. -/
theorem faceSides_complete {faces : List CoordinateTriangle} (side : IndexedSide faces) :
    side ∈ faceSides faces := by
  apply Flatten.mem_flatMap.mpr
  refine ⟨side.val.source, OfFn.Basic.mem_ofFn.mpr ⟨side.val.source, rfl⟩, ?_⟩
  apply OfFn.Basic.mem_ofFn.mpr
  refine ⟨side.val.first, ?_⟩
  apply Subtype.ext
  exact indexedSide_eq_of_indices _ _ rfl rfl

/-- The enumeration distinguishes face and corner slots, even when coordinates coincide. -/
theorem faceSides_nodup (faces : List CoordinateTriangle) : (faceSides faces).Nodup := by
  apply Nodup.flatMap
  · apply OfFn.Nodup.nodup_ofFn_of_injective
    intro first last same
    exact same
  · intro face _
    apply OfFn.Nodup.nodup_ofFn_of_injective
    intro first last same
    exact congrArg (fun side : IndexedSide faces => side.val.first) same
  · intro first _ last _ different side inFirst inLast
    obtain ⟨firstCorner, firstRead⟩ := OfFn.Basic.mem_ofFn.mp inFirst
    obtain ⟨lastCorner, lastRead⟩ := OfFn.Basic.mem_ofFn.mp inLast
    have same := firstRead.trans lastRead.symm
    exact different (congrArg (fun entry : IndexedSide faces => entry.val.source) same)

/-- The actual descendants of the three original boundary side occurrences. -/
def boundaryBank {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork) :
    List (IndexedSide work.leaves) :=
  retained.boundarySides 0 ++ (retained.boundarySides 1 ++ retained.boundarySides 2)

/-- The combined retained bank keeps boundary descendants, seam sides and loops in order. -/
def incidenceBank {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork) :
    List (IndexedSide work.leaves) :=
  boundaryBank retained ++ IndexedSeamPair.sideBank retained.indexedSeams.1 retained.indexedSeams.2

/-- The retained incidence bank consists of its boundary and internal side occurrences. -/
theorem incidenceBank_eq {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork) :
    incidenceBank retained = boundaryBank retained ++
      IndexedSeamPair.sideBank retained.indexedSeams.1 retained.indexedSeams.2 := (rfl)

/-- Membership in the boundary bank identifies an original side and its retained descendant. -/
theorem boundaryBank_mem {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    (side : IndexedSide work.leaves) :
    side ∈ boundaryBank retained ↔ ∃ original : Fin 3, side ∈ retained.boundarySides original := by
  unfold boundaryBank
  constructor
  · intro member
    cases Membership.mem_append.mp member with
    | inl first => exact ⟨0, first⟩
    | inr rest =>
      cases Membership.mem_append.mp rest with
      | inl second => exact ⟨1, second⟩
      | inr third => exact ⟨2, third⟩
  · rintro ⟨original, member⟩
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun impossible => Fin.elim0 impossible))) original member
    · intro first
      exact Membership.mem_append.mpr (Or.inl first)
    · intro second
      exact Membership.mem_append.mpr (Or.inr (Membership.mem_append.mpr (Or.inl second)))
    · intro third
      exact Membership.mem_append.mpr (Or.inr (Membership.mem_append.mpr (Or.inr third)))

/-- The three original boundary traces have no repeated face-side occurrence. -/
theorem boundaryBank_nodup {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork) :
    (boundaryBank retained).Nodup := by
  have separate (first last : Fin 3) (different : first ≠ last)
      (left : IndexedSide work.leaves) (inLeft : left ∈ retained.boundarySides first)
      (right : IndexedSide work.leaves) (inRight : right ∈ retained.boundarySides last) : left ≠ right := by
    intro same
    exact different (retained.boundarySides_unique first last left inLeft (same.symm ▸ inRight))
  unfold boundaryBank
  apply Nodup.nodup_append (retained.boundarySides_nodup 0)
  · exact Nodup.nodup_append (retained.boundarySides_nodup 1) (retained.boundarySides_nodup 2)
      (separate 1 2 (by decide))
  · intro left inLeft right inRight
    cases Membership.mem_append.mp inRight with
    | inl inSecond => exact separate 0 1 (by decide) left inLeft right inSecond
    | inr inThird => exact separate 0 2 (by decide) left inLeft right inThird

/-- The combined bank has no repeated face-side occurrence. -/
theorem incidenceBank_nodup {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork) :
    (incidenceBank retained).Nodup := by
  apply Nodup.nodup_append (boundaryBank_nodup retained) retained.indexedSeams_sideBank_nodup
  intro left leftMember right rightMember same
  obtain ⟨original, member⟩ := (boundaryBank_mem retained left).mp leftMember
  apply retained.boundarySides_separate original left member
  apply IndexedSeamPair.sideBank_origin _ _ left
  exact same.symm ▸ rightMember

/-- Every original face-side slot is present in the combined retained bank. -/
theorem incidenceBank_complete {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    (side : IndexedSide work.leaves) : side ∈ incidenceBank retained := by
  apply Membership.mem_append.mpr
  cases retained.cover side with
  | inl boundary => exact Or.inl ((boundaryBank_mem retained side).mpr boundary)
  | inr internal => exact Or.inr (IndexedSeamPair.sideBank_mem _ _ side internal)

/-- The retained incidence bank reorders the exhaustive original face-side occurrences.

Both lists consist of face and corner slots. The proof preserves occurrence
multiplicities before any vertex-label or coordinate interpretation.
-/
theorem faceSides_perm_incidenceBank {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork) :
    List.Perm (faceSides work.leaves) (incidenceBank retained) := by
  apply Permutation.of_nodup_mem_iff (faceSides_nodup _) (incidenceBank_nodup retained)
  intro side
  exact ⟨fun _ => incidenceBank_complete retained side, fun _ => faceSides_complete side⟩

/-- The actual transported original incidence bank reorders all final indexed face sides.

The input boundary and pair/loop lists must be exhaustive and internally
distinct, with no shared side occurrences. Both the final boundary and
the pair/loop bank come from the original retained transport computations.
-/
theorem faceSides_perm_transportedIncidence {lines : List (Canonical × Canonical)}
    {faces : List CoordinateTriangle} {work : LineSequence lines faces}
    (boundary : List (IndexedSide faces)) (sideTransport : work.SideTransport boundary)
    (seams : List (IndexedSeamPair faces)) (loops : List (IndexedLoop faces))
    (transport : work.SeamPairTransport (seams.map IndexedSeamPair.candidate) (loops.map IndexedLoop.candidate))
    (boundaryDistinct : boundary.Nodup) (seamDistinct : (IndexedSeamPair.sideBank seams loops).Nodup)
    (separated : ∀ side ∈ boundary, side ∉ IndexedSeamPair.sideBank seams loops)
    (covered : ∀ side : IndexedSide faces, side.CoveredBy boundary seams loops) :
    let result := (transport.indexedOutputs seams loops rfl rfl).val
    List.Perm (faceSides work.leaves)
      (sideTransport.sources ++ IndexedSeamPair.sideBank result.1 result.2) := by
  let result := (transport.indexedOutputs seams loops rfl rfl).val
  have independent := transport.preservesBoundarySeparation boundary sideTransport seams loops rfl rfl
    (fun side member classified => separated side member (IndexedSeamPair.sideBank_mem _ _ _ classified))
  have distinct : (sideTransport.sources ++ IndexedSeamPair.sideBank result.1 result.2).Nodup := by
    apply Nodup.nodup_append (sideTransport.sources_nodup boundaryDistinct)
      (transport.sideBank_nodup seams loops rfl rfl seamDistinct)
    intro left leftMember right rightMember same
    have rightMember : left ∈ IndexedSeamPair.sideBank result.1 result.2 := same.symm ▸ rightMember
    exact independent left leftMember (IndexedSeamPair.sideBank_origin _ _ _ rightMember)
  have exhaustive := transport.preservesCoverage boundary sideTransport seams loops rfl rfl covered
  apply Permutation.of_nodup_mem_iff (faceSides_nodup _) distinct
  intro side
  refine ⟨fun _ => ?_, fun _ => faceSides_complete side⟩
  apply Membership.mem_append.mpr
  have coverage := exhaustive side
  have coverageRead := (side.coveredBy_iff _ _ _).mp coverage
  rcases coverageRead with external | internal
  · exact .inl external
  · exact .inr (IndexedSeamPair.sideBank_mem _ _ _ internal)

/-- Read the two original corner indices of one retained face-side occurrence. -/
@[expose] def edge {faces : List CoordinateTriangle} {vertexCount : Nat}
    (vertices : Fin faces.length → Fin 3 → Fin vertexCount) (side : IndexedSide faces) :
    OrientedEdge vertexCount :=
  ⟨vertices side.val.source side.val.first, vertices side.val.source side.val.last⟩

/-- Read the three vertex labels of one original face occurrence in cyclic order. -/
@[expose] def indexedFace {faces : List CoordinateTriangle} {vertexCount : Nat}
    (vertices : Fin faces.length → Fin 3 → Fin vertexCount) (face : Fin faces.length) :
    OrientedTriangle vertexCount :=
  ⟨vertices face 0, vertices face 1, vertices face 2⟩

/-- Mapping a flattened finite family preserves the order of every fiber. -/
private theorem map_flatMap {Alpha Beta Gamma : Type} (values : List Alpha)
    (fiber : Alpha → List Beta) (value : Beta → Gamma) :
    (values.flatMap fiber).map value = values.flatMap (fun entry => (fiber entry).map value) := by
  induction values with
  | nil => rfl
  | cons head tail ih =>
    change (fiber head ++ tail.flatMap fiber).map value =
      (fiber head).map value ++ tail.flatMap (fun entry => (fiber entry).map value)
    rw [Map.map_append, ih]

/-- Mapping the original face-side slots gives precisely the indexed triangle edge occurrences. -/
theorem faceSides_edges {faces : List CoordinateTriangle} {vertexCount : Nat}
    (vertices : Fin faces.length → Fin 3 → Fin vertexCount) :
    (faceSides faces).map (edge vertices) = Stokes.triangleEdgeOccurrences (indexedFace vertices) := by
  have indexed : (List.ofFn fun face : Fin faces.length => face).flatMap
      (fun face => (indexedFace vertices face).boundary) =
      Stokes.triangleEdgeOccurrences (indexedFace vertices) := by
    unfold Stokes.triangleEdgeOccurrences
    rw [← Flatten.flatMap_map OrientedTriangle.boundary (indexedFace vertices), OfFn.Basic.map_ofFn]
    rfl
  unfold faceSides Stokes.triangleEdgeOccurrences
  change _ = Stokes.triangleEdgeOccurrences (indexedFace vertices)
  rw [← indexed, map_flatMap]
  apply Flatten.flatMap_congr_direct
  intro face _
  rw [OfFn.Basic.map_ofFn]
  rfl

/-- Original face edges reorder to the mapped retained boundary, seam and loop occurrence bank. -/
theorem edge_reordering {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    {vertexCount : Nat} (vertices : Fin work.leaves.length → Fin 3 → Fin vertexCount) :
    Stokes.EdgeReordering (Stokes.triangleEdgeOccurrences (indexedFace vertices))
      ((incidenceBank retained).map (edge vertices)) := by
  apply Stokes.EdgeReordering.ofPermutation
  rw [← faceSides_edges vertices]
  exact Permutation.map (edge vertices) (faceSides_perm_incidenceBank retained)

/-- The edge endpoints read the actual coordinates of the same indexed side.

The supplied corner table is indexed by the original face and corner slots;
its readback is required for each slot, including repeated coordinates.
-/
theorem edge_coordinates {faces : List CoordinateTriangle} {vertexCount : Nat}
    (vertices : Fin faces.length → Fin 3 → Fin vertexCount) (coordinates : Fin vertexCount → Canonical)
    (readback : ∀ face corner, coordinates (vertices face corner) =
      coordinateCorner (faces[face.val]'face.isLt) corner) (side : IndexedSide faces) :
    (coordinates (edge vertices side).start, coordinates (edge vertices side).finish) =
      sourceCoordinates faces side.val := by
  change (coordinates (vertices side.val.source side.val.first),
    coordinates (vertices side.val.source side.val.last)) = _
  rw [readback, readback]
  rfl

/-- The two retained seam occurrences read opposite coordinate endpoints.

The sides remain the original indexed occurrences. Equal coordinate readings
alone do not identify their vertex indices.
-/
theorem seam_coordinates {faces : List CoordinateTriangle} {vertexCount : Nat}
    (vertices : Fin faces.length → Fin 3 → Fin vertexCount) (coordinates : Fin vertexCount → Canonical)
    (readback : ∀ face corner, coordinates (vertices face corner) =
      coordinateCorner (faces[face.val]'face.isLt) corner) (pair : IndexedSeamPair faces) :
    coordinates (edge vertices pair.reverseSide).start = coordinates (edge vertices pair.forwardSide).finish ∧
      coordinates (edge vertices pair.reverseSide).finish = coordinates (edge vertices pair.forwardSide).start := by
  have reverse := edge_coordinates vertices coordinates readback pair.reverseSide
  have forward := edge_coordinates vertices coordinates readback pair.forwardSide
  have correspondence := reverse.trans (pair.reverseSide_coordinates.trans (congrArg Prod.swap forward.symm))
  exact ⟨congrArg Prod.fst correspondence, congrArg Prod.snd correspondence⟩

/-- An injective coordinate realization makes the retained seam edges reverse by index.

The injectivity witness is additional evidence about the supplied vertex
realization; the original incidence banks themselves only compare coordinates.
-/
theorem seam_edges {faces : List CoordinateTriangle} {vertexCount : Nat}
    (vertices : Fin faces.length → Fin 3 → Fin vertexCount) (coordinates : Fin vertexCount → Canonical)
    (readback : ∀ face corner, coordinates (vertices face corner) =
      coordinateCorner (faces[face.val]'face.isLt) corner)
    (injective : Function.Injective coordinates) (pair : IndexedSeamPair faces) :
    edge vertices pair.reverseSide = (edge vertices pair.forwardSide).reverse := by
  obtain ⟨first, last⟩ := seam_coordinates vertices coordinates readback pair
  cases reverseEdge : edge vertices pair.reverseSide with
  | mk reverseStart reverseFinish =>
    cases forwardEdge : edge vertices pair.forwardSide with
    | mk forwardStart forwardFinish =>
      rw [reverseEdge, forwardEdge] at first last
      change coordinates reverseStart = coordinates forwardFinish at first
      change coordinates reverseFinish = coordinates forwardStart at last
      change OrientedEdge.mk reverseStart reverseFinish = OrientedEdge.mk forwardFinish forwardStart
      rw [injective first, injective last]

/-- Every original face corner occurs in the coordinate triangle's retained vertex bank. -/
theorem corner_mem {faces : List CoordinateTriangle} (face : Fin faces.length) (corner : Fin 3) :
    coordinateCorner (faces[face.val]'face.isLt) corner ∈ CoordinateTriangulation.triangleVertices faces := by
  have members := CoordinateTriangulation.triangleVertices_mem (List.getElem_mem face.isLt)
  exact Fin.cases members.1 (Fin.cases members.2.1 (Fin.cases members.2.2
    (fun impossible => Fin.elim0 impossible))) corner

/-- Look up an original corner in the ordered vertex bank built from all face corners.

The first-occurrence lookup gives shared coordinate values a shared vertex
index; the face and corner occurrences remain separate in `faceSides`.
-/
def cornerIndex {faces : List CoordinateTriangle} (face : Fin faces.length) (corner : Fin 3) :
    Fin (CoordinateTriangulation.triangleVertices faces).length :=
  (CoordinateTriangulation.lookupVertex (coordinateCorner (faces[face.val]'face.isLt) corner)
    (CoordinateTriangulation.triangleVertices faces) (corner_mem face corner)).index

/-- Reading a selected corner index returns the original coordinate. -/
theorem cornerIndex_coordinates {faces : List CoordinateTriangle} (face : Fin faces.length) (corner : Fin 3) :
    CoordinateTriangulation.vertexAt (CoordinateTriangulation.triangleVertices faces) (cornerIndex face corner) =
      coordinateCorner (faces[face.val]'face.isLt) corner :=
  (CoordinateTriangulation.lookupVertex _ _ (corner_mem face corner)).coordinate_eq

/-- Equal corner readings use the same selected first-occurrence vertex index. -/
theorem cornerIndex_coherent {faces : List CoordinateTriangle}
    (firstFace lastFace : Fin faces.length) (firstCorner lastCorner : Fin 3)
    (equal : CoordinateTriangulation.vertexAt (CoordinateTriangulation.triangleVertices faces)
        (cornerIndex firstFace firstCorner) =
      CoordinateTriangulation.vertexAt (CoordinateTriangulation.triangleVertices faces)
        (cornerIndex lastFace lastCorner)) :
    cornerIndex firstFace firstCorner = cornerIndex lastFace lastCorner := by
  apply CoordinateTriangulation.lookupVertex_same
  exact (cornerIndex_coordinates firstFace firstCorner).symm.trans
    (equal.trans (cornerIndex_coordinates lastFace lastCorner))

/-- First-occurrence corner labels make each actual retained seam a reversed pair of edges. -/
theorem cornerIndex_seam_edges {faces : List CoordinateTriangle} (pair : IndexedSeamPair faces) :
    edge (cornerIndex (faces := faces)) pair.reverseSide =
      (edge (cornerIndex (faces := faces)) pair.forwardSide).reverse := by
  have readings := seam_coordinates (cornerIndex (faces := faces))
    (CoordinateTriangulation.vertexAt (CoordinateTriangulation.triangleVertices faces))
    cornerIndex_coordinates pair
  have first := cornerIndex_coherent pair.reverseSide.val.source pair.forwardSide.val.source
    pair.reverseSide.val.first pair.forwardSide.val.last readings.1
  have last := cornerIndex_coherent pair.reverseSide.val.source pair.forwardSide.val.source
    pair.reverseSide.val.last pair.forwardSide.val.first readings.2
  exact congrArg₂ OrientedEdge.mk first last

/-- The original singleton loop occurrence reads equal coordinate endpoints. -/
theorem loop_coordinates {faces : List CoordinateTriangle} {vertexCount : Nat}
    (vertices : Fin faces.length → Fin 3 → Fin vertexCount) (coordinates : Fin vertexCount → Canonical)
    (readback : ∀ face corner, coordinates (vertices face corner) =
      coordinateCorner (faces[face.val]'face.isLt) corner) (loop : IndexedLoop faces) :
    coordinates (edge vertices loop.side).start = coordinates (edge vertices loop.side).finish := by
  have reading := (edge_coordinates vertices coordinates readback loop.side).trans loop.coordinates
  exact (congrArg Prod.fst reading).trans (congrArg Prod.snd reading).symm

/-- The retained pair occurrences become consecutive reversed edges under the coherent corner labels. -/
theorem pairBank_edges {faces : List CoordinateTriangle} (pairs : List (IndexedSeamPair faces)) :
    (pairs.flatMap (fun pair => [pair.reverseSide, pair.forwardSide])).map (edge cornerIndex) =
      Stokes.pairedEdgeOccurrences (pairs.map (fun pair => edge cornerIndex pair.reverseSide)) := by
  induction pairs with
  | nil => rfl
  | cons pair rest ih =>
      change edge cornerIndex pair.reverseSide :: edge cornerIndex pair.forwardSide ::
        (rest.flatMap (fun pair => [pair.reverseSide, pair.forwardSide])).map (edge cornerIndex) =
        edge cornerIndex pair.reverseSide :: (edge cornerIndex pair.reverseSide).reverse ::
          Stokes.pairedEdgeOccurrences (rest.map (fun pair => edge cornerIndex pair.reverseSide))
      have reversed := congrArg OrientedEdge.reverse (cornerIndex_seam_edges pair)
      rw [OrientedEdge.reverse_reverse] at reversed
      rw [← reversed, ih]

/-- The original face edges reorder into the retained boundary, paired seams and loops. -/
theorem original_edge_reordering {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork) :
    Stokes.EdgeReordering (Stokes.triangleEdgeOccurrences (indexedFace cornerIndex))
      ((boundaryBank retained).map (edge cornerIndex) ++
        Stokes.pairedEdgeOccurrences (retained.indexedSeams.1.map (fun pair => edge cornerIndex pair.reverseSide)) ++
        retained.indexedSeams.2.map (fun loop => edge cornerIndex loop.side)) := by
  have ordering := edge_reordering retained cornerIndex
  unfold incidenceBank at ordering
  rw [IndexedSeamPair.sideBank_eq, Map.map_append, Map.map_append, pairBank_edges] at ordering
  rw [Map.map_map] at ordering
  rw [← List.append_assoc] at ordering
  exact ordering

/-- The face-area fold equals the fold of the actual retained original boundary descendants.

Seam and loop occurrences are cancelled using their original indexed endpoints;
no selected-region or geometric coverage assertion is made.
-/
theorem areaSum_eq_boundary {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork) :
    CoordinateFan.areaSum work.leaves =
      CoordinateBoundary.edgeSum (CoordinateTriangulation.vertexAt
        (CoordinateTriangulation.triangleVertices work.leaves))
        ((boundaryBank retained).map (edge cornerIndex)) := by
  apply CoordinateBoundary.areaSum_eq_boundary work.leaves
    (CoordinateTriangulation.vertexAt (CoordinateTriangulation.triangleVertices work.leaves))
    (indexedFace cornerIndex)
  · intro i
    exact cornerIndex_coordinates i 0
  · intro i
    exact cornerIndex_coordinates i 1
  · intro i
    exact cornerIndex_coordinates i 2
  · exact original_edge_reordering retained
  · intro item member
    obtain ⟨loop, _, same⟩ := Map.mem_map.mp member
    subst item
    exact loop_coordinates cornerIndex _ cornerIndex_coordinates loop

end Purelib.Geometry.Triangles.BoxRefinement.IncidenceBoundary

end
