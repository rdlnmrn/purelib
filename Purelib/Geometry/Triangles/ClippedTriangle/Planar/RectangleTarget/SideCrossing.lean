module

public import Purelib.Geometry.Triangles.ClippedTriangle.Planar.FaceCut
public import Purelib.Geometry.Rectangle.Partition.PreparedBoxTriangulation
public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Rectangle
import Purelib.Geometry.Triangles.Containment.Boundary
public import Purelib.Geometry.Triangles.BoxRefinement.InteriorDisjoint
import Purelib.Geometry.Triangles.BoxRefinement.StrictOverlap
import Purelib.Geometry.Triangles.InteriorPoint.Overlap
import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.Data.List.Flatten
import Purelib.Data.List.OfFn.Basic
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Geometry.Triangles.BoxRefinement.StrictCrossing
import Purelib.Geometry.Rectangle.Partition.PreparedSegmentCuts
import Purelib.Geometry.Projective.Hermitian.Box.Sample
import Purelib.Data.List.Map
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring
import Purelib.Geometry.Triangles.SignedArea

/-! Signed crossing of the actual selected source leaves on a target side. -/

namespace Purelib.Geometry.Triangles.ClippedTriangle.Planar.RectangleTarget

open Purelib.Data.List
open Purelib.Data.Rat
open Purelib.Data.Rat.Interval
open Purelib.Algebra.FiniteSum.Fin
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Geometry.Rectangle.Partition.PreparedBoxTriangulation
open Purelib.Geometry.Triangles
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Geometry.Triangles.Crossing.Chain (point)
open Purelib.Topology.Mesh
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Geometry.Rectangle.Partition
open Purelib.Geometry.Projective
open Purelib.Geometry.Surfaces.Triangulation.Atlas
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)

/-- A positive local interval around a retained point meets the proper original interval. -/
private theorem windowOrdered (lo hi q radius : Rational) (proper : lo < hi)
    (inside : lo ≤ q ∧ q ≤ hi) (positive : 0 < radius) :
    max lo (q - radius) < min hi (q + radius) := by
  have left : q - radius < q := by
    apply Arithmetic.lt_of_sub_pos_direct
    have reading : q - (q - radius) = radius := by ring1
    rw [reading]
    exact positive
  have right : q < q + radius := by
    apply Arithmetic.lt_of_sub_pos_direct
    have reading : q + radius - q = radius := by ring1
    rw [reading]
    exact positive
  exact Basic.lt_min (Basic.max_lt proper (left.trans_le inside.2))
    (Basic.max_lt (inside.1.trans_lt right) (left.trans right))

/-- Strict membership in the symmetric interval gives the exact scalar distance bound. -/
private theorem windowClose (q p radius : Rational)
    (lower : q - radius < p) (upper : p < q + radius) :
    Fraction.abs (p - q) < radius := by
  cases Basic.le_total q p with
  | inl above =>
      rw [Bounds.Abs.abs_of_nonnegative (Arithmetic.sub_nonneg_direct above)]
      have same : q + radius - q = radius := by ring1
      exact (Arithmetic.sub_lt_sub_right_direct upper q).trans_eq same
  | inr below =>
      rw [Bounds.Abs.abs_of_nonpositive (Boundary.sub_nonpositive_iff.mpr below)]
      have same : q - (q - radius) = radius := by ring1
      have distance : -(p - q) = q - p := by ring1
      rw [distance]
      exact (Arithmetic.sub_lt_sub_left_direct lower q).trans_eq same

/-- A proper sub-box inside the original box and the ball of the given coordinate clearance. -/
private def insideWindow (target : Box) (proper : target.Proper) (q : Canonical)
    (inside : target.Contains q) (radius : Rational) (positive : 0 < radius) :
    {window : Box // window.Proper} :=
  let horizontal := windowOrdered _ _ _ radius proper.1 ⟨inside.1, inside.2.1⟩ positive
  let vertical := windowOrdered _ _ _ radius proper.2 ⟨inside.2.2.1, inside.2.2.2⟩ positive
  ⟨⟨max target.xLower (q.re - radius), min target.xUpper (q.re + radius),
    max target.yLower (q.im - radius), min target.yUpper (q.im + radius),
    horizontal.le, vertical.le⟩, horizontal, vertical⟩

/-- The retained strict sample stays inside the target and the exact clearance. -/
private theorem insideWindow_bounds (target : Box) (proper : target.Proper) (q : Canonical)
    (inside : target.Contains q) (radius : Rational) (positive : 0 < radius) (sample : Canonical)
    (present : (insideWindow target proper q inside radius positive).val.StrictContains sample) :
    target.StrictContains sample ∧
      Fraction.abs (sample.re - q.re) < radius ∧ Fraction.abs (sample.im - q.im) < radius := by
  change max target.xLower (q.re - radius) < sample.re ∧ sample.re < min target.xUpper (q.re + radius) ∧
    max target.yLower (q.im - radius) < sample.im ∧ sample.im < min target.yUpper (q.im + radius) at present
  refine ⟨⟨(Basic.le_max_left _ _).trans_lt present.1, present.2.1.trans_le (Basic.min_le_left _ _),
    (Basic.le_max_left _ _).trans_lt present.2.2.1, present.2.2.2.trans_le (Basic.min_le_left _ _)⟩, ?_, ?_⟩
  · exact windowClose _ _ _ ((Basic.le_max_right _ _).trans_lt present.1)
      (present.2.1.trans_le (Basic.min_le_right _ _))
  · exact windowClose _ _ _ ((Basic.le_max_right _ _).trans_lt present.2.2.1)
      (present.2.2.2.trans_le (Basic.min_le_right _ _))

/-- A nonzero-area selected leaf of the same original cut sequence contains the query. -/
private abbrev SelectedLeafAt (target : Box) (original : CoordinateTriangle) (query : Canonical) : Prop :=
  let leaves := (boxLineSequence target original).leaves
  let work := filteredIncidence target original
  ∃ index : Fin leaves.length,
    let face := leaves.get index
    selectedIndex work.selected.val index.val = true ∧
      coordinateTriangleArea face.first face.second face.third ≠ 0 ∧
      FaceContains face (point query)

/-- Recover the same selected leaf near the boundary query from the actual inward sample. -/
private theorem selected_of_sample (target : Box) (proper : target.Proper) (original : CoordinateTriangle)
    (query : Canonical) (bank : List CoordinateTriangle)
    (included : ∀ face ∈ (boxLineSequence target original).leaves, face ∈ bank)
    {window : Box} (sample : Hermitian.Box.Sample (bank.map faceBarrier) window)
    (strict : target.StrictContains sample.point)
    (near : Fraction.abs (sample.point.re - query.re) < (exteriorFloor (point query) bank).val ∧
      Fraction.abs (sample.point.im - query.im) < (exteriorFloor (point query) bank).val)
    (source : FaceContains original (point sample.point)) : SelectedLeafAt target original query := by
  let cuts := boxLineSequence target original
  let work := filteredIncidence target original
  have refined : Refinement original cuts.leaves := by
    simpa only [List.nil_append, List.append_nil] using (cuts.refine [] [] .original)
  let found := locate sample.point cuts.leaves ((refined.cover (point sample.point)).mp source)
  let index := found.faceIndex
  have read : cuts.leaves.get index = found.parent := found.face_at
  have member : found.parent ∈ cuts.leaves := by
    rw [← read]
    exact List.getElem_mem _
  have regular := sample.regular (faceBarrier found.parent)
    (Map.mem_map_of_mem (f := faceBarrier) (included found.parent member)) (faceBarrier_nonzero found.parent)
  have nonzero : coordinateTriangleArea found.parent.first found.parent.second found.parent.third ≠ 0 :=
    fun zero => regular (faceBarrier_zero_of_area_zero found.parent found.weights zero)
  have boundaryMember := (exteriorFloor (point query) bank).property.2 found.parent (included found.parent member)
    (point sample.point) (determinant_ne_zero_of_area_ne_zero found.parent nonzero)
    near.1 near.2 found.weights.contains
  cases cuts.classify_box target proper found.parent member with
  | inl contained =>
      refine ⟨index, (work.selectedIndex_contained index).mpr ?_, ?_⟩
      · change VertexwiseContained target (cuts.leaves.get index)
        rw [read]
        exact contained
      · rw [read]
        exact ⟨nonzero, boundaryMember⟩
  | inr exterior =>
      exact (exterior sample.point strict found.weights.contains).elim

/-- The actual two-face rectangle cuts supply a selected nonzero leaf at each nested closed target query. -/
private theorem rectangle_nonzeroLeaf (source target : Box) (sourceProper : source.Proper)
    (targetProper : target.Proper) (nested : target.Refines source) (query : Canonical)
    (closed : target.Contains query) :
    SelectedLeafAt target (upperTriangle source) query ∨
      SelectedLeafAt target (lowerTriangle source) query := by
  let upper := upperTriangle source
  let lower := lowerTriangle source
  let upperLeaves := (boxLineSequence target upper).leaves
  let lowerLeaves := (boxLineSequence target lower).leaves
  let bank := upperLeaves ++ lowerLeaves
  let clearance := exteriorFloor (point query) bank
  let window := insideWindow target targetProper query closed clearance.val clearance.property.1
  let sample := Hermitian.Box.sampleAvoidingForms (bank.map faceBarrier) window.val window.property
  have close := insideWindow_bounds target targetProper query closed clearance.val clearance.property.1
    sample.point sample.inside
  have coverage := (Rectangle.coverage source sourceProper rfl (point sample.point)).mp
    (nested.contains close.1.contains)
  cases coverage with
  | inl inside =>
      exact .inl (selected_of_sample target targetProper upper query bank
        (fun _ member => List.mem_append_left _ member) sample close.1 close.2 inside)
  | inr inside =>
      exact .inr (selected_of_sample target targetProper lower query bank
        (fun _ member => List.mem_append_right _ member) sample close.1 close.2 inside)

/-- The side determinant is the same original inward-distance reading. -/
private theorem boxSideReading (target : Box) (side : Fin 4) (query : Canonical) :
    Crossing.side (point query) (point (Corners.sideStart target side))
      (point (Corners.sideFinish target side)) =
        sideLength target side * sideDistance target side query := by
  rw [← side_reading, AffineCut.reading_true, AffineCut.level_eq]
  dsimp only [Crossing.side, Purelib.Geometry.Plane.Point.Determinant.positionDeterminant,
    Purelib.Geometry.Plane.Point.Vector.displacement, point]
  ring1

/-- The original directed side endpoints remain distinct in a proper box. -/
private theorem sideDistinct (target : Box) (proper : target.Proper) (side : Fin 4) :
    point (Corners.sideStart target side) ≠ point (Corners.sideFinish target side) := by
  refine Fin.cases ?_ (fun side => Fin.cases ?_ (fun side => Fin.cases ?_
    (fun side => Fin.cases ?_ (fun empty => Fin.elim0 empty) side) side) side) side
  · exact fun equal => proper.1.ne (congrArg Point.x equal)
  · exact fun equal => proper.2.ne (congrArg Point.y equal)
  · exact fun equal => proper.1.ne (congrArg Point.x equal).symm
  · exact fun equal => proper.2.ne (congrArg Point.y equal).symm

/-- A nonvertex point of the selected nondegenerate leaf lies on one of its actual cyclic sides. -/
private theorem strictLeafSide (target : Box) (proper : target.Proper) (boundary : Fin 4)
    (query : Canonical) (onSide : sideDistance target boundary query = 0)
    (face : CoordinateTriangle) (contained : VertexwiseContained target face)
    (area : coordinateTriangleArea face.first face.second face.third ≠ 0)
    (member : FaceContains face (point query))
    (avoids : query ≠ face.first ∧ query ≠ face.second ∧ query ≠ face.third) :
    ∃ slot : Fin 3,
      LiesOnTriangle.StrictSide (point query)
        (point (coordinateSide face slot).1) (point (coordinateSide face slot).2)
        (point (Corners.sideStart target boundary)) (point (Corners.sideFinish target boundary)) := by
  obtain ⟨a, b, c, ha, hb, hc, sum, readback⟩ := member
  let weights : LiesOnTriangle.Weights (point query) (point face.first) (point face.second) (point face.third) :=
    ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, sum, readback⟩
  have inward (v : Canonical) (inside : target.Contains v) :
      0 ≤ (1 : Rational) * Crossing.side (point v) (point (Corners.sideStart target boundary))
        (point (Corners.sideFinish target boundary)) := by
    rw [boxSideReading]
    have same : (1 : Rational) * (sideLength target boundary * sideDistance target boundary v) =
        sideLength target boundary * sideDistance target boundary v := by ring1
    rw [same]
    exact Arithmetic.mul_nonneg_direct (sideLength_pos target proper boundary).le
      (sideDistance_nonnegative target boundary v inside)
  have boundaryZero : Crossing.side (point query) (point (Corners.sideStart target boundary))
      (point (Corners.sideFinish target boundary)) = 0 := by
    rw [boxSideReading, onSide]
    ring1
  have determinant : Crossing.side (point face.third) (point face.first) (point face.second) ≠ 0 := by
    rw [face_side_eq_twice_area]
    exact fun zero => area (Purelib.Algebra.Field.ExplicitField.eq_zero_of_mul_eq_zero_right
      (by decide : (2 : Rational) ≠ 0) zero)
  have different (v : Canonical) (different : query ≠ v) : point query ≠ point v :=
    fun same => different (Canonical.ext (congrArg Point.x same) (congrArg Point.y same))
  rcases weights.strict_side_of_supporting_line 1 (by decide) (sideDistinct target proper boundary)
      determinant boundaryZero (inward _ contained.1) (inward _ contained.2.1) (inward _ contained.2.2)
      (different _ avoids.1) (different _ avoids.2.1) (different _ avoids.2.2) with first | second | third
  · exact ⟨0, first⟩
  · exact ⟨1, second⟩
  · exact ⟨2, third⟩

/-- The boundary location retains a selected cyclic side and the actual query it strictly contains. -/
private theorem selectedSide_of_leaf (target : Box) (proper : target.Proper) (original : CoordinateTriangle)
    (boundary : Fin 4) (query : Canonical) (onSide : sideDistance target boundary query = 0)
    (found : SelectedLeafAt target original query)
    (avoids : ∀ face ∈ (boxLineSequence target original).leaves,
      query ≠ face.first ∧ query ≠ face.second ∧ query ≠ face.third) :
    let leaves := (boxLineSequence target original).leaves
    let work := filteredIncidence target original
    ∃ chosen : IndexedSide leaves,
      selectedSide work.selected.val chosen = true ∧
      (let face := leaves.get chosen.val.source;
        coordinateTriangleArea face.first face.second face.third ≠ 0) ∧
      let ends := sourceCoordinates leaves chosen.val
      LiesOnTriangle.StrictSide (point query) (point ends.1) (point ends.2)
        (point (Corners.sideStart target boundary)) (point (Corners.sideFinish target boundary)) := by
  let leaves := (boxLineSequence target original).leaves
  let work := filteredIncidence target original
  obtain ⟨index, selected, area, cover⟩ := found
  let face := leaves.get index
  have contained : VertexwiseContained target face := (work.selectedIndex_contained index).mp selected
  have member : face ∈ leaves := List.getElem_mem _
  obtain ⟨slot, strict⟩ := strictLeafSide target proper boundary query onSide face
    contained area cover (avoids face member)
  let chosen : IndexedSide leaves := indexedSideAt index slot
  refine ⟨chosen, selected, area, ?_⟩
  rw [chosen.coordinates]
  exact strict

/-- A strict indexed side has the same supporting line and strictly ordered scalar cut. -/
private theorem strict_scalar (target : Box) (proper : target.Proper) (boundary : Fin 4)
    (query first last : Canonical)
    (strict : LiesOnTriangle.StrictSide (point query) (point first) (point last)
      (point (Corners.sideStart target boundary)) (point (Corners.sideFinish target boundary))) :
    sideDistance target boundary first = 0 ∧ sideDistance target boundary last = 0 ∧
      min (sideScalar boundary first) (sideScalar boundary last) < sideScalar boundary query ∧
      sideScalar boundary query < max (sideScalar boundary first) (sideScalar boundary last) := by
  have onLine (v : Canonical) (on : Crossing.side (point v) (point (Corners.sideStart target boundary))
      (point (Corners.sideFinish target boundary)) = 0) : sideDistance target boundary v = 0 := by
    rw [boxSideReading] at on
    exact Purelib.Algebra.Field.ExplicitField.eq_zero_of_mul_eq_zero_left
      (sideLength_pos target proper boundary).ne' on
  have firstOn := onLine first strict.first_on
  have lastOn := onLine last strict.second_on
  have distinct : sideScalar boundary first ≠ sideScalar boundary last :=
    fun same => strict.distinct (congrArg point ((supported_scalar_eq boundary first last firstOn lastOn).mpr same))
  obtain ⟨time, positive, below, reading⟩ := strict.parameter
  have scalar : (1 - time) * sideScalar boundary first + time * sideScalar boundary last =
      sideScalar boundary query := by
    revert reading
    refine Fin.cases ?_ (fun s => Fin.cases ?_ (fun s => Fin.cases ?_
      (fun s => Fin.cases ?_ (fun empty => Fin.elim0 empty) s) s) s) boundary
    · exact fun h => congrArg Point.x h
    · exact fun h => congrArg Point.y h
    · exact fun h => congrArg Point.x h
    · exact fun h => congrArg Point.y h
  have bound := DiagonalCrossing.scalar_strict_inside distinct positive below
  rw [scalar] at bound
  exact ⟨firstOn, lastOn, bound⟩

/-- Avoidance of the actual retained vertices excludes either endpoint of each original indexed side. -/
private theorem avoids_indexed {target : Box} {original : CoordinateTriangle} {query : Canonical}
    (avoids : ∀ face ∈ (boxLineSequence target original).leaves,
      query ≠ face.first ∧ query ≠ face.second ∧ query ≠ face.third)
    (side : IndexedSide (boxLineSequence target original).leaves) :
    query ≠ (sourceCoordinates (boxLineSequence target original).leaves side.val).1 ∧
      query ≠ (sourceCoordinates (boxLineSequence target original).leaves side.val).2 := by
  let leaves := (boxLineSequence target original).leaves
  let face := leaves.get side.val.source
  let slot := side.val.first
  have vertex (v : Canonical) (present : VertexAt face v) : query ≠ v := by
    have excluded := avoids face (List.getElem_mem _)
    rcases present with same | same | same
    · rw [← same]; exact excluded.1
    · rw [← same]; exact excluded.2.1
    · rw [← same]; exact excluded.2.2
  have cycle := CyclicFace.coordinateSide face slot
  rw [side.coordinates]
  exact ⟨vertex _ (cycle.vertex.mpr (.inl rfl)),
    vertex _ (cycle.vertex.mpr (.inr (.inl rfl)))⟩

/-- A positive source with a located selected leaf contributes one signed original boundary crossing. -/
private theorem signed_of_selectedLeaf (target : Box) (proper : target.Proper) (original : CoordinateTriangle)
    (positive : 0 < coordinateTriangleArea original.first original.second original.third)
    (boundary : Fin 4) (query : Canonical) (onSide : sideDistance target boundary query = 0)
    (found : SelectedLeafAt target original query)
    (avoids : ∀ face ∈ (boxLineSequence target original).leaves,
      query ≠ face.first ∧ query ≠ face.second ∧ query ≠ face.third) :
    let work := filteredIncidence target original
    supportedScalarCutSum target boundary (sideScalar boundary query) (work.boundarySides ++ work.exposedSides) =
      if boundary.val = 0 ∨ boundary.val = 1 then 1 else -1 := by
  let leaves := (boxLineSequence target original).leaves
  let work := filteredIncidence target original
  obtain ⟨chosen, selected, nonzero, strict⟩ :=
    selectedSide_of_leaf target proper original boundary query onSide found avoids
  have scalar := strict_scalar target proper boundary query _ _ strict
  have avoid (side : IndexedSide leaves) (_ : side ∈ work.nonzeroFaceSides)
      (support : sideDistance target boundary (sourceCoordinates leaves side.val).1 = 0 ∧
        sideDistance target boundary (sourceCoordinates leaves side.val).2 = 0) :
      sideAxis boundary (sourceCoordinates leaves side.val).1 ≠ sideScalar boundary query ∧
        sideAxis boundary (sourceCoordinates leaves side.val).2 ≠ sideScalar boundary query := by
    have different := avoids_indexed avoids side
    change sideScalar boundary (sourceCoordinates leaves side.val).1 ≠ sideScalar boundary query ∧
      sideScalar boundary (sourceCoordinates leaves side.val).2 ≠ sideScalar boundary query
    exact ⟨fun same => different.1 ((supported_scalar_eq boundary _ _ support.1 onSide).mpr same).symm,
      fun same => different.2 ((supported_scalar_eq boundary _ _ support.2 onSide).mpr same).symm⟩
  have signed := work.nonzeroFaceSides_signed_cut chosen selected nonzero boundary
    ⟨scalar.1, scalar.2.1⟩ (sideScalar boundary query) scalar.2.2 avoid
  have assembled := work.faceSides_supportedScalarCut boundary (sideScalar boundary query)
  rw [work.faceSides_eq_nonzero_cut boundary (sideScalar boundary query)] at assembled
  exact assembled.symm.trans (signed.1 positive)

/-- The scalar projection of the actual segment interpolates the original two side scalars. -/
private theorem segment_scalar (boundary : Fin 4) (first last : Canonical) (time : Rational) :
    sideScalar boundary (PreparedSegmentCuts.point first last time) =
      sideScalar boundary first + time * (sideScalar boundary last - sideScalar boundary first) := by
  refine Fin.cases ?_ (fun s => Fin.cases ?_ (fun s => Fin.cases ?_
    (fun s => Fin.cases ?_ (fun empty => Fin.elim0 empty) s) s) s) boundary <;> rfl

/-- An ordered supported scalar interval describes its actual segment on the same box side. -/
private theorem supported_segment (target : Box) (proper : target.Proper) (boundary : Fin 4)
    (first last query : Canonical)
    (firstOn : sideDistance target boundary first = 0) (lastOn : sideDistance target boundary last = 0)
    (queryOn : sideDistance target boundary query = 0)
    (order : sideScalar boundary first < sideScalar boundary last)
    (lower : sideScalar boundary first ≤ sideScalar boundary query)
    (upper : sideScalar boundary query ≤ sideScalar boundary last) :
    ∃ time : Rational, 0 ≤ time ∧ time ≤ 1 ∧
      PreparedSegmentCuts.point first last time = query := by
  let start := sideScalar boundary first
  let finish := sideScalar boundary last
  let depth := finish - start
  let offset := sideScalar boundary query - start
  let time := offset / depth
  have positive : 0 < depth := Arithmetic.sub_pos_direct order
  have left : 0 ≤ time := Field.div_nonneg_direct (Arithmetic.sub_nonneg_direct lower) positive.le
  have right : time ≤ 1 := by
    apply (Field.div_le_iff_pos positive).mpr
    have bound := Arithmetic.sub_le_sub_right_direct upper start
    calc
      offset ≤ depth := bound
      _ = 1 * depth := by ring1
  let value := PreparedSegmentCuts.point first last time
  have valueOn : sideDistance target boundary value = 0 := by
    have reading := AffineCut.reading_affine true (Corners.sideStart target boundary)
      (Corners.sideFinish target boundary) first last time
    rw [← PreparedSegmentCuts.point_eq_line, side_reading, side_reading, side_reading, firstOn, lastOn] at reading
    change sideLength target boundary * sideDistance target boundary value = _ at reading
    have zero : sideLength target boundary * sideDistance target boundary value = 0 :=
      reading.trans (by ring1)
    exact Purelib.Algebra.Field.ExplicitField.eq_zero_of_mul_eq_zero_left
      (sideLength_pos target proper boundary).ne' zero
  have scalar : sideScalar boundary value = sideScalar boundary query := by
    have cancel := Fraction.Field.div_mul_cancel_of_ne offset depth positive.ne'
    calc
      _ = start + time * depth := segment_scalar boundary first last time
      _ = start + offset := congrArg (start + ·) cancel
      _ = _ := by dsimp only [offset, start]; ring1
  exact ⟨time, left, right, (supported_scalar_eq boundary value query valueOn queryOn).mpr scalar⟩

/-- The closed segment between two original members stays in their original triangle. -/
private theorem segment_member (face : CoordinateTriangle) (first last : Canonical)
    (a : FaceContains face (point first)) (b : FaceContains face (point last))
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    FaceContains face (point (PreparedSegmentCuts.point first last time)) := by
  have input := LiesOnTriangle.segment time lower upper a b
  have readback :
      Affine.affineCombination (1 - time) (point first) time (point last) =
        point (PreparedSegmentCuts.point first last time) := by
    apply Point.ext <;> dsimp only [Affine.affineCombination, PreparedSegmentCuts.point, point] <;> ring1
  rw [← readback]
  exact input

/-- Both endpoints of the actual indexed cyclic side belong to the same original face. -/
private theorem endpoints_in_source (target : Box) (original : CoordinateTriangle)
    (side : IndexedSide (boxLineSequence target original).leaves) :
    let ends := sourceCoordinates (boxLineSequence target original).leaves side.val
    FaceContains original (point ends.1) ∧ FaceContains original (point ends.2) := by
  let cuts := boxLineSequence target original
  let leaf := cuts.leaves.get side.val.source
  let slot := side.val.first
  let pair := coordinateSide leaf slot
  let opposite := coordinateOpposite leaf slot
  have refined : Refinement original cuts.leaves := by
    simpa only [List.nil_append, List.append_nil] using (cuts.refine [] [] .original)
  let cycle := CyclicFace.coordinateSide leaf slot
  have member : leaf ∈ cuts.leaves := List.getElem_mem _
  have first : FaceContains leaf (point pair.1) := by
    apply (cycle.cover _).mpr
    exact ⟨1, 0, 0, by decide, by decide, by decide, by decide,
      by apply Point.ext <;> dsimp only [Affine.affineCombinationThree] <;> ring1⟩
  have last : FaceContains leaf (point pair.2) := by
    apply (cycle.cover _).mpr
    exact ⟨0, 1, 0, by decide, by decide, by decide, by decide,
      by apply Point.ext <;> dsimp only [Affine.affineCombinationThree] <;> ring1⟩
  rw [side.coordinates]
  exact ⟨(refined.cover _).mpr ⟨leaf, member, first⟩, (refined.cover _).mpr ⟨leaf, member, last⟩⟩

/-- A supported side from an original triangle missing the query contributes zero to the cut. -/
private theorem cut_of_outside_side (target : Box) (proper : target.Proper) (original : CoordinateTriangle)
    (boundary : Fin 4) (query : Canonical) (queryOn : sideDistance target boundary query = 0)
    (outside : ¬ FaceContains original (point query)) (side : IndexedSide (boxLineSequence target original).leaves) :
    supportedScalarCut target boundary (sideScalar boundary query) side = 0 := by
  let ends := sourceCoordinates (boxLineSequence target original).leaves side.val
  let a := sideScalar boundary ends.1
  let b := sideScalar boundary ends.2
  let q := sideScalar boundary query
  by_cases support : sideDistance target boundary ends.1 = 0 ∧ sideDistance target boundary ends.2 = 0
  · unfold supportedScalarCut
    rw [ite_eq_left support]
    have members := endpoints_in_source target original side
    by_cases first : a ≤ q
    · by_cases last : b ≤ q
      · rw [ite_eq_left first, ite_eq_left last]; ring1
      · have above : q < b := Arithmetic.lt_of_not_ge_direct last
        obtain ⟨t, lower, upper, readback⟩ := supported_segment target proper boundary ends.1 ends.2 query
          support.1 support.2 queryOn (first.trans_lt above) first above.le
        have member := segment_member original ends.1 ends.2 members.1 members.2 t lower upper
        rw [readback] at member
        exact (outside member).elim
    · by_cases last : b ≤ q
      · have above : q < a := Arithmetic.lt_of_not_ge_direct first
        obtain ⟨t, lower, upper, readback⟩ := supported_segment target proper boundary ends.2 ends.1 query
          support.2 support.1 queryOn (last.trans_lt above) last above.le
        have member := segment_member original ends.2 ends.1 members.2 members.1 t lower upper
        rw [readback] at member
        exact (outside member).elim
      · rw [ite_eq_right first, ite_eq_right last]; ring1
  · exact supportedScalarCut_of_unsupported target boundary q side support

/-- The retained bank of an original source triangle missing the query has zero crossing. -/
private theorem signed_of_outside (target : Box) (proper : target.Proper) (original : CoordinateTriangle)
    (boundary : Fin 4) (query : Canonical) (queryOn : sideDistance target boundary query = 0)
    (outside : ¬ FaceContains original (point query)) :
    let work := filteredIncidence target original
    supportedScalarCutSum target boundary (sideScalar boundary query) (work.boundarySides ++ work.exposedSides) =
      0 := by
  let work := filteredIncidence target original
  let leaves := (boxLineSequence target original).leaves
  have zero (bank : List (IndexedSide leaves)) :
      supportedScalarCutSum target boundary (sideScalar boundary query) bank = 0 := by
    induction bank with
    | nil => rfl
    | cons side rest ih =>
        change supportedScalarCut target boundary (sideScalar boundary query) side +
          supportedScalarCutSum target boundary (sideScalar boundary query) rest = 0
        rw [cut_of_outside_side target proper original boundary query queryOn outside side, ih]
        ring1
  exact zero (work.boundarySides ++ work.exposedSides)

/-- The selected leaf's retained refinement identifies its original parent membership. -/
private theorem selected_source {target : Box} {original : CoordinateTriangle} {query : Canonical}
    (found : SelectedLeafAt target original query) : FaceContains original (point query) := by
  let cuts := boxLineSequence target original
  have refined : Refinement original cuts.leaves := by
    simpa only [List.nil_append, List.append_nil] using (cuts.refine [] [] .original)
  obtain ⟨index, _, _, cover⟩ := found
  exact (refined.cover _).mpr ⟨cuts.leaves.get index, List.getElem_mem _, cover⟩

/-- The two original positive face occurrences have one net selected boundary crossing.

The query lies on the actual target box side and avoids the retained vertices
of both original cut sequences and the original shared source diagonal.
-/
public theorem signed_cut (source target : Box) (sourceProper : source.Proper)
    (targetProper : target.Proper) (nested : target.Refines source) (boundary : Fin 4) (query : Canonical)
    (closed : target.Contains query) (onSide : sideDistance target boundary query = 0)
    (offDiagonal : (Rectangle.normalize source (point query)).x ≠ (Rectangle.normalize source (point query)).y)
    (upperAvoid : ∀ face ∈ (boxLineSequence target (upperTriangle source)).leaves,
      query ≠ face.first ∧ query ≠ face.second ∧ query ≠ face.third)
    (lowerAvoid : ∀ face ∈ (boxLineSequence target (lowerTriangle source)).leaves,
      query ≠ face.first ∧ query ≠ face.second ∧ query ≠ face.third) :
    let upper := filteredIncidence target (upperTriangle source)
    let lower := filteredIncidence target (lowerTriangle source)
    supportedScalarCutSum target boundary (sideScalar boundary query) (upper.boundarySides ++ upper.exposedSides) +
      supportedScalarCutSum target boundary (sideScalar boundary query) (lower.boundarySides ++ lower.exposedSides) =
        if boundary.val = 0 ∨ boundary.val = 1 then 1 else -1 := by
  let upper := upperTriangle source
  let lower := lowerTriangle source
  have properBoxes (box : Box) (member : box ∈ [source]) : box.Proper := by
    cases member with
    | head => exact sourceProper
    | tail _ impossible => cases impossible
  have upperPos : 0 < coordinateTriangleArea upper.first upper.second upper.third :=
    boxTriangles_positive [source] properBoxes (List.Mem.tail _ (List.Mem.head _))
  have lowerPos : 0 < coordinateTriangleArea lower.first lower.second lower.third :=
    boxTriangles_positive [source] properBoxes (List.Mem.head _)
  have exclusive (up : FaceContains upper (point query)) (low : FaceContains lower (point query)) : False := by
    have both := (Rectangle.intersection source sourceProper rfl (point query)).mp ⟨up, low⟩
    exact offDiagonal both.2
  cases rectangle_nonzeroLeaf source target sourceProper targetProper nested query closed with
  | inl found =>
      have left := signed_of_selectedLeaf target targetProper upper upperPos boundary query onSide found upperAvoid
      have right := signed_of_outside target targetProper lower boundary query onSide
        (exclusive (selected_source found))
      exact (congrArg₂ (· + ·) left right).trans (by ring1)
  | inr found =>
      have left := signed_of_outside target targetProper upper boundary query onSide
        (fun covered => exclusive covered (selected_source found))
      have right := signed_of_selectedLeaf target targetProper lower lowerPos boundary query onSide found lowerAvoid
      exact (congrArg₂ (· + ·) left right).trans (by ring1)

/-- The exact ordered leaf bank of the original planar face occurrences. -/
private def planarLeaves {count : Nat} (target : Box) (faces : Fin count → CoordinateTriangle) :
    List CoordinateTriangle :=
  (List.ofFn faces).flatMap fun face => (boxLineSequence target face).leaves

/-- Every original indexed cut leaf occurs in the same overall retained bank. -/
private theorem mem_planarLeaves {count : Nat} (target : Box) (faces : Fin count → CoordinateTriangle)
    (index : Fin count) (leaf : CoordinateTriangle)
    (member : leaf ∈ (boxLineSequence target (faces index)).leaves) :
    leaf ∈ planarLeaves target faces :=
  Flatten.mem_flatMap.mpr ⟨faces index, OfFn.Basic.mem_ofFn.mpr ⟨index, rfl⟩, member⟩

/-- The original inward sample keeps the full finite exterior clearance and its location. -/
private def inwardSample {count : Nat} (target : Box) (proper : target.Proper)
    (faces : Fin count → CoordinateTriangle) (query : Canonical) (closed : target.Contains query) :
    let bank := planarLeaves target faces
    let clearance := exteriorFloor (point query) bank
    let window := insideWindow target proper query closed clearance.val clearance.property.1
    {sample : Hermitian.Box.Sample (bank.map faceBarrier) window.val //
      target.StrictContains sample.point ∧
        Fraction.abs (sample.point.re - query.re) < clearance.val ∧
        Fraction.abs (sample.point.im - query.im) < clearance.val} := by
  let bank := planarLeaves target faces
  let clearance := exteriorFloor (point query) bank
  let window := insideWindow target proper query closed clearance.val clearance.property.1
  let sample := Hermitian.Box.sampleAvoidingForms (bank.map faceBarrier) window.val window.property
  exact ⟨sample, insideWindow_bounds target proper query closed clearance.val clearance.property.1
    sample.point sample.inside⟩

/-- The original coverage selector's source index at the same computed inward sample. -/
public def inwardSourceIndex {count : Nat} (target : Box) (proper : target.Proper)
    (faces : Fin count → CoordinateTriangle) (query : Canonical) (closed : target.Contains query)
    (cover : ∀ p : Canonical, target.StrictContains p → {index : Fin count // FaceContains (faces index) (point p)}) :
    Fin count :=
  let sample := inwardSample target proper faces query closed
  (cover sample.val.point sample.property.1).val

/-- The independently computed original source index has a selected nonzero leaf at the boundary query. -/
private theorem inwardSource_leaf {count : Nat} (target : Box) (proper : target.Proper)
    (faces : Fin count → CoordinateTriangle) (query : Canonical) (closed : target.Contains query)
    (cover : ∀ p : Canonical, target.StrictContains p → {index : Fin count // FaceContains (faces index) (point p)}) :
    SelectedLeafAt target (faces (inwardSourceIndex target proper faces query closed cover)) query := by
  let sample := inwardSample target proper faces query closed
  let index := cover sample.val.point sample.property.1
  exact selected_of_sample target proper (faces index.val) query (planarLeaves target faces)
    (mem_planarLeaves target faces index.val) sample.val sample.property.1 sample.property.2 index.property

/-- An actual endpoint-avoiding supported cut gives the strict original oriented segment parameters. -/
private theorem strict_segment_split (target : Box) (proper : target.Proper) (boundary : Fin 4)
    (query first last : Canonical) (onSide : sideDistance target boundary query = 0)
    (firstOn : sideDistance target boundary first = 0) (lastOn : sideDistance target boundary last = 0)
    (between : min (sideScalar boundary first) (sideScalar boundary last) < sideScalar boundary query ∧
      sideScalar boundary query < max (sideScalar boundary first) (sideScalar boundary last)) :
    ∃ time : Rational, 0 < time ∧ time < 1 ∧
      point query = Affine.affineCombination (1 - time) (point first) time (point last) := by
  let a := sideScalar boundary first
  let b := sideScalar boundary last
  let cut := sideScalar boundary query
  let time := ConvexCombination.segmentParameter a b cut
  have strict : 0 < time ∧ time < 1 := DiagonalCrossing.strict_segment_parameter a b cut between
  have scalar := ConvexCombination.segmentParameter_interpolates a b cut ⟨between.1.le, between.2.le⟩
  let value := PreparedSegmentCuts.point first last time
  have valueOn : sideDistance target boundary value = 0 := by
    have reading := AffineCut.reading_affine true (Corners.sideStart target boundary)
      (Corners.sideFinish target boundary) first last time
    rw [← PreparedSegmentCuts.point_eq_line, side_reading, side_reading, side_reading, firstOn, lastOn] at reading
    change sideLength target boundary * sideDistance target boundary value = _ at reading
    have zero : sideLength target boundary * sideDistance target boundary value = 0 := reading.trans (by ring1)
    exact Purelib.Algebra.Field.ExplicitField.eq_zero_of_mul_eq_zero_left
      (sideLength_pos target proper boundary).ne' zero
  have same : value = query := (supported_scalar_eq boundary value query valueOn onSide).mpr
    ((segment_scalar boundary first last time).trans scalar)
  refine ⟨time, strict.1, strict.2, ?_⟩
  calc
    _ = point value := congrArg point same.symm
    _ = _ := by
      apply Point.ext <;> dsimp only [value, point, PreparedSegmentCuts.point, Affine.affineCombination] <;> ring1

/-- A closed point of a retained leaf belongs to its exact original parent. -/
private theorem leaf_source (target : Box) (original : CoordinateTriangle)
    (index : Fin (boxLineSequence target original).leaves.length) (query : Point Rational)
    (contains : FaceContains ((boxLineSequence target original).leaves.get index) query) :
    FaceContains original query := by
  let cuts := boxLineSequence target original
  have refined : Refinement original cuts.leaves := by
    simpa only [List.nil_append, List.append_nil] using (cuts.refine [] [] .original)
  exact (refined.cover _).mpr ⟨cuts.leaves.get index, List.getElem_mem _, contains⟩

/-- Two nonzero selected sides strictly crossing the same cut share a strict original-source point.

Both work records keep the original incidence and leaf indices. The common
strict leaf point lifts to closed original membership. The existing
constructive overlap perturbation then makes it strict in the first
original while remaining in the second selected leaf.
-/
private theorem selected_sources_touch (target : Box) (proper : target.Proper)
    (original other : CoordinateTriangle)
    (first : IndexedSide (boxLineSequence target original).leaves)
    (last : IndexedSide (boxLineSequence target other).leaves)
    (firstSelected : selectedSide (filteredIncidence target original).selected.val first = true)
    (lastSelected : selectedSide (filteredIncidence target other).selected.val last = true)
    (firstArea : let leaf := (boxLineSequence target original).leaves.get first.val.source
      coordinateTriangleArea leaf.first leaf.second leaf.third ≠ 0)
    (lastArea : let leaf := (boxLineSequence target other).leaves.get last.val.source
      coordinateTriangleArea leaf.first leaf.second leaf.third ≠ 0)
    (boundary : Fin 4) (query : Canonical) (queryOn : sideDistance target boundary query = 0)
    (firstStrict : let ends := sourceCoordinates (boxLineSequence target original).leaves first.val
      sideDistance target boundary ends.1 = 0 ∧ sideDistance target boundary ends.2 = 0 ∧
        min (sideScalar boundary ends.1) (sideScalar boundary ends.2) < sideScalar boundary query ∧
        sideScalar boundary query < max (sideScalar boundary ends.1) (sideScalar boundary ends.2))
    (lastStrict : let ends := sourceCoordinates (boxLineSequence target other).leaves last.val
      sideDistance target boundary ends.1 = 0 ∧ sideDistance target boundary ends.2 = 0 ∧
        min (sideScalar boundary ends.1) (sideScalar boundary ends.2) < sideScalar boundary query ∧
        sideScalar boundary query < max (sideScalar boundary ends.1) (sideScalar boundary ends.2)) :
    ∃ inside : FaceInterior original, FaceContains other inside.point := by
  let firstLeaf := (boxLineSequence target original).leaves.get first.val.source
  let lastLeaf := (boxLineSequence target other).leaves.get last.val.source
  let firstSide := coordinateSide firstLeaf first.val.first
  let lastSide := coordinateSide lastLeaf last.val.first
  let firstOpposite := coordinateOpposite firstLeaf first.val.first
  let lastOpposite := coordinateOpposite lastLeaf last.val.first
  have oppInside (face : CoordinateTriangle) (corner : Fin 3) (inside : VertexwiseContained target face) :
      target.Contains (coordinateOpposite face corner) := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun empty => Fin.elim0 empty))) corner
    · exact inside.2.2
    · exact inside.1
    · exact inside.2.1
  let firstWork := filteredIncidence target original
  let lastWork := filteredIncidence target other
  have oi := oppInside firstLeaf first.val.first ((firstWork.selectedIndex_contained first.val.source).mp firstSelected)
  have oj := oppInside lastLeaf last.val.first ((lastWork.selectedIndex_contained last.val.source).mp lastSelected)
  dsimp only at firstStrict lastStrict
  rw [first.coordinates] at firstStrict
  rw [last.coordinates] at lastStrict
  obtain ⟨s, sp, su, ss⟩ := strict_segment_split target proper boundary query firstSide.1 firstSide.2
    queryOn firstStrict.1 firstStrict.2.1 firstStrict.2.2
  obtain ⟨t, tp, tu, ts⟩ := strict_segment_split target proper boundary query lastSide.1 lastSide.2
    queryOn lastStrict.1 lastStrict.2.1 lastStrict.2.2
  let fa := CyclicFace.coordinateSide firstLeaf first.val.first
  let fb := CyclicFace.coordinateSide lastLeaf last.val.first
  obtain ⟨insideA, insideB, same⟩ := box_shared fa fb firstArea lastArea oi oj boundary
    firstStrict.1 firstStrict.2.1 lastStrict.1 lastStrict.2.1 s t sp su tp tu ss ts
  obtain ⟨origA, readA⟩ := fa.fromStrictInterior insideA
  obtain ⟨origB, readB⟩ := fb.fromStrictInterior insideB
  have closedA := leaf_source target original first.val.source origA.point origA.contains
  have both := InteriorPoint.sharedPoint (StrictOverlap.memberWeights closedA) origB
    (readB.trans (same.symm.trans readA.symm)) (determinant_ne_zero_of_area_ne_zero lastLeaf lastArea)
  exact ⟨both.first, both.pointsEqual ▸ leaf_source target other last.val.source both.second.point
    both.second.contains⟩

/-- The scalar readback of an original face's combined selected incidence bank at a target side cut. -/
@[expose] public def faceCutValue (target : Box) (original : CoordinateTriangle)
    (boundary : Fin 4) (cut : Rational) : Rational :=
  let work := filteredIncidence target original
  supportedScalarCutSum target boundary cut (work.boundarySides ++ work.exposedSides)

/-- The independently located original source supplies the unique signed contribution at a regular target query.

The coverage selector retains a literal index in the supplied planar face
family at an actual finite inward sample. Closed leaf coverage transports
its same leaf back to the side query. The separation hypothesis is source
geometry: a strict interior point of one original face belongs to another
original face only at the same index. It excludes competing selected
nonzero contributions even when a target side lies along an original seam.
-/
public theorem planar_signed_cut {count : Nat} (target : Box) (proper : target.Proper)
    (faces : Fin count → CoordinateTriangle)
    (cover : ∀ p : Canonical, target.StrictContains p → {index : Fin count // FaceContains (faces index) (point p)})
    (positive : ∀ i : Fin count, 0 < coordinateTriangleArea (faces i).first (faces i).second (faces i).third)
    (separated : ∀ i j : Fin count, ∀ inside : FaceInterior (faces i), FaceContains (faces j) inside.point → i = j)
    (boundary : Fin 4) (query : Canonical) (closed : target.Contains query)
    (queryOn : sideDistance target boundary query = 0)
    (avoids : ∀ i : Fin count, ∀ face ∈ (boxLineSequence target (faces i)).leaves,
      query ≠ face.first ∧ query ≠ face.second ∧ query ≠ face.third) :
    let index := inwardSourceIndex target proper faces query closed cover
    let contribution := fun i : Fin count => faceCutValue target (faces i) boundary (sideScalar boundary query)
    let sign : Rational := if boundary.val = 0 ∨ boundary.val = 1 then 1 else -1
    contribution index = sign ∧ (∀ i : Fin count, i ≠ index → contribution i = 0) ∧
      sumFin contribution = sign := by
  let index := inwardSourceIndex target proper faces query closed cover
  let contribution := fun i : Fin count => faceCutValue target (faces i) boundary (sideScalar boundary query)
  let sign : Rational := if boundary.val = 0 ∨ boundary.val = 1 then 1 else -1
  let original := faces index
  have found := inwardSource_leaf target proper faces query closed cover
  obtain ⟨selected, indexSelected, indexArea, strict⟩ :=
    selectedSide_of_leaf target proper original boundary query queryOn found (avoids index)
  have selectedStrict := strict_scalar target proper boundary query _ _ strict
  have onSelected : contribution index = sign :=
    signed_of_selectedLeaf target proper original (positive index) boundary query queryOn found (avoids index)
  have offSelected (i : Fin count) (different : i ≠ index) : contribution i = 0 := by
    let other := faces i
    let work := filteredIncidence target other
    let leaves := (boxLineSequence target other).leaves
    have zero : supportedScalarCutSum target boundary (sideScalar boundary query) work.nonzeroFaceSides = 0 := by
      apply scalar_sum_zero
      intro side member
      have endpoints (support : sideDistance target boundary (sourceCoordinates leaves side.val).1 = 0 ∧
          sideDistance target boundary (sourceCoordinates leaves side.val).2 = 0) :
          sideAxis boundary (sourceCoordinates leaves side.val).1 ≠ sideScalar boundary query ∧
            sideAxis boundary (sourceCoordinates leaves side.val).2 ≠ sideScalar boundary query := by
        have excluded := avoids_indexed (avoids i) side
        change sideScalar boundary (sourceCoordinates leaves side.val).1 ≠ sideScalar boundary query ∧
          sideScalar boundary (sourceCoordinates leaves side.val).2 ≠ sideScalar boundary query
        exact ⟨fun same => excluded.1 ((supported_scalar_eq boundary _ _ support.1 queryOn).mpr same).symm,
          fun same => excluded.2 ((supported_scalar_eq boundary _ _ support.2 queryOn).mpr same).symm⟩
      rcases scalar_cut_zero_or_between target boundary (sideScalar boundary query) side endpoints with zero | read
      · exact zero
      · have memberRead := (work.mem_nonzeroFaceSides side).mp member
        obtain ⟨inside, covered⟩ := selected_sources_touch target proper original other selected side
          indexSelected memberRead.1 indexArea memberRead.2 boundary query queryOn selectedStrict
          ⟨read.1.1, read.1.2, read.2⟩
        exact (different (separated index i inside covered).symm).elim
    have assembled := work.faceSides_supportedScalarCut boundary (sideScalar boundary query)
    rw [work.faceSides_eq_nonzero_cut boundary (sideScalar boundary query)] at assembled
    exact assembled.symm.trans zero
  refine ⟨onSelected, offSelected, ?_⟩
  have pivot (i : Fin count) : contribution i = if i = index then contribution i else 0 := by
    by_cases same : i = index
    · exact (ite_eq_left same).symm
    · rw [ite_eq_right same]
      exact offSelected i same
  exact (sumFin_congr pivot).trans ((sumFin_ite_eq index contribution).trans onSelected)

end Purelib.Geometry.Triangles.ClippedTriangle.Planar.RectangleTarget
