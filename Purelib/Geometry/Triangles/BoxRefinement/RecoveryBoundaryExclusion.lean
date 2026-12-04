module

public import Purelib.Geometry.Triangles.BoxRefinement.RecoverySelection
import Purelib.Geometry.Triangles.BoxRefinement.LoopSupport
-- Reduce the original retained cut and sequence traces to their actual branches.
import Purelib.Data.List.Flatten
import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.Tactic.Ring

/-! # Crossing exclusions for retained loop occurrences

A strict crossing of a collapsed side makes its vertex a strict position on
the original target. The finite incidence cover can use a separately proved
boundary and loop exclusion to retain its exact indexed seam and bank entry.
-/

public section

namespace Purelib.Geometry.Triangles.BoxRefinement

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Geometry.Triangles.Crossing.Chain (point)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.List

/-- Each actual retained box-cut loop lies on one of the original box side lines.

The side is selected from the four original cuts, preserving the given
incidence work and its indexed loop occurrence.
-/
theorem LineSequence.OriginalIncidenceWork.loop_on_box_side (box : Box)
    {face : CoordinateTriangle} {work : LineSequence (boxLines box) [face]}
    (retained : work.OriginalIncidenceWork) (i : Fin retained.indexedSeams.2.length) :
    ∃ side : Fin 4, AffineCut.level (Corners.sideStart box side) (Corners.sideFinish box side)
      (retained.indexedSeams.2[i.val]'i.isLt).vertex = 0 := by
  obtain ⟨line, member, onLine⟩ := retained.loop_on_original_line
    (retained.indexedSeams.2[i.val]'i.isLt) (List.getElem_mem i.isLt)
  change line ∈ [(Corners.sideStart box 0, Corners.sideFinish box 0),
    (Corners.sideStart box 1, Corners.sideFinish box 1),
    (Corners.sideStart box 2, Corners.sideFinish box 2),
    (Corners.sideStart box 3, Corners.sideFinish box 3)] at member
  cases member with
  | head => exact ⟨0, onLine⟩
  | tail _ member =>
    cases member with
    | head => exact ⟨1, onLine⟩
    | tail _ member =>
      cases member with
      | head => exact ⟨2, onLine⟩
      | tail _ member =>
        cases member with
        | head => exact ⟨3, onLine⟩
        | tail _ impossible => cases impossible

/-- The first endpoint has the zero position on its original segment. -/
def DiagonalCrossing.SegmentPosition.first (first last : Canonical) :
    DiagonalCrossing.SegmentPosition first first last := by
  refine ⟨0, by decide, by decide, ?_⟩
  apply Point.ext <;> dsimp only [Affine.affineCombination] <;> ring1

/-- The last endpoint has the unit position on its original segment. -/
def DiagonalCrossing.SegmentPosition.last (first last : Canonical) :
    DiagonalCrossing.SegmentPosition last first last := by
  refine ⟨1, by decide, by decide, ?_⟩
  apply Point.ext <;> dsimp only [Affine.affineCombination] <;> ring1

/-- Compose a bounded position between two bounded positions on one original segment.

The resulting parameter is the affine interpolation of the two original
parameters and retains the exact query and original segment endpoints.
-/
def DiagonalCrossing.SegmentPosition.compose {query left right first last : Canonical}
    (position : DiagonalCrossing.SegmentPosition query left right)
    (leftPosition : DiagonalCrossing.SegmentPosition left first last)
    (rightPosition : DiagonalCrossing.SegmentPosition right first last) :
    DiagonalCrossing.SegmentPosition query first last := by
  let time := leftPosition.time + position.time * (rightPosition.time - leftPosition.time)
  have bounds := Purelib.Geometry.Rational.Box.coordinate_between
    ⟨leftPosition.lower, leftPosition.upper⟩ ⟨rightPosition.lower, rightPosition.upper⟩
    ⟨position.lower, position.upper⟩
  refine ⟨time, bounds.1, bounds.2, ?_⟩
  calc
    Affine.affineCombination (1 - time) (point first) time (point last) =
        Affine.affineCombination (1 - position.time) (point left) position.time (point right) := by
      rw [← leftPosition.reading, ← rightPosition.reading]
      apply Point.ext <;> dsimp only [Affine.affineCombination, time] <;> ring1
    _ = point query := position.reading

/-- Every child of a single retained cut trace has both endpoints on its parent segment. -/
theorem CutEdgeTrace.coordinates_positions {lineFirst lineLast first last : Canonical}
    {faces : List CoordinateTriangle} (trace : CutEdgeTrace lineFirst lineLast first last faces)
    (ends : Canonical × Canonical) (member : ends ∈ trace.coordinates) :
    Nonempty (DiagonalCrossing.SegmentPosition ends.1 first last) ∧
      Nonempty (DiagonalCrossing.SegmentPosition ends.2 first last) := by
  cases trace with
  | whole edge side firstHalf lastHalf =>
      change ends ∈ [(first, last)] at member
      have same := Membership.mem_singleton.mp member
      cases same
      exact ⟨⟨DiagonalCrossing.SegmentPosition.first first last⟩,
        ⟨DiagonalCrossing.SegmentPosition.last first last⟩⟩
  | split middle position onLine distinct firstEdge lastEdge =>
      change ends ∈ [(first, middle), (middle, last)] at member
      rcases Membership.mem_cons.mp member with same | member
      · cases same
        exact ⟨⟨DiagonalCrossing.SegmentPosition.first first last⟩, ⟨position⟩⟩
      · have same := Membership.mem_singleton.mp member
        cases same
        exact ⟨⟨position⟩, ⟨DiagonalCrossing.SegmentPosition.last first last⟩⟩

/-- A child of one retained line cut has both indexed coordinates on the actual parent side. -/
theorem LineCuts.sideDescendants_positions {lineFirst lineLast : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts lineFirst lineLast faces) (parent : IndexedSide faces)
    (child : IndexedSide work.leaves) (member : child ∈ work.sideDescendants parent) :
    Nonempty (DiagonalCrossing.SegmentPosition (sourceCoordinates work.leaves child.val).1
      (sourceCoordinates faces parent.val).1 (sourceCoordinates faces parent.val).2) ∧
    Nonempty (DiagonalCrossing.SegmentPosition (sourceCoordinates work.leaves child.val).2
      (sourceCoordinates faces parent.val).1 (sourceCoordinates faces parent.val).2) := by
  let entry := (work.select parent.val.source).entry
  have index := (work.select parent.val.source).index_eq
  have coords := entry.traceEdge_sideCoordinates parent.val.first
  have parentEq := entry.indexedSide_coordinates parent index
  rw [entry.sideDescendants_indexedSide parent index] at member
  have childMember : sourceCoordinates work.leaves child.val ∈
      (entry.sideSources parent.val.first).map (fun item => sourceCoordinates work.leaves item.val) :=
    Map.mem_map_of_mem member
  rw [← coords] at childMember
  have result := (entry.traceEdge (CyclicFace.coordinateSide _ parent.val.first)).coordinates_positions
    (sourceCoordinates work.leaves child.val) childMember
  rw [parentEq] at result
  exact result

/-- Every descendant of an original indexed side retains both endpoints on that side.

The proof follows the actual one-cut side batches through the finite line
sequence, composing their retained bounded segment positions at every stage.
-/
theorem LineSequence.sideDescendants_positions {lines : List (Canonical × Canonical)}
    {faces : List CoordinateTriangle} (work : LineSequence lines faces) :
    ∀ (parent : IndexedSide faces) (child : IndexedSide work.leaves),
      child ∈ work.sideDescendants [parent] →
      Nonempty (DiagonalCrossing.SegmentPosition (sourceCoordinates work.leaves child.val).1
        (sourceCoordinates faces parent.val).1 (sourceCoordinates faces parent.val).2) ∧
      Nonempty (DiagonalCrossing.SegmentPosition (sourceCoordinates work.leaves child.val).2
        (sourceCoordinates faces parent.val).1 (sourceCoordinates faces parent.val).2) := by
  induction work with
  | nil =>
      intro parent child member
      change child ∈ [parent] at member
      have same := Membership.mem_singleton.mp member
      cases same
      exact ⟨⟨DiagonalCrossing.SegmentPosition.first _ _⟩,
        ⟨DiagonalCrossing.SegmentPosition.last _ _⟩⟩
  | cons cut tail ih =>
      intro parent child member
      have sources : (cut.sideBatch [parent]).sources = cut.sideDescendants parent := by
        rw [(cut.sideBatch [parent]).sources_eq]
        change cut.sideDescendants parent ++ [] = cut.sideDescendants parent
        exact Append.append_nil _
      change child ∈ tail.sideDescendants (cut.sideBatch [parent]).sources at member
      rw [sources, tail.sideDescendants_flatMap] at member
      obtain ⟨middle, inCut, inTail⟩ := Flatten.mem_flatMap.mp member
      obtain ⟨⟨middleFirst⟩, ⟨middleLast⟩⟩ := cut.sideDescendants_positions parent middle inCut
      obtain ⟨⟨childFirst⟩, ⟨childLast⟩⟩ := ih middle child inTail
      exact ⟨⟨childFirst.compose middleFirst middleLast⟩, ⟨childLast.compose middleFirst middleLast⟩⟩

/-- The retained original boundary side reads its original oriented coordinates. -/
theorem originalBoundarySide_coordinates (triangle : CoordinateTriangle) (side : Fin 3) :
    sourceCoordinates [triangle] (originalBoundarySide triangle side).val = coordinateSide triangle side :=
  originalBoundarySource_coordinates triangle side

/-- Each retained original-boundary descendant has both endpoints on its named original side. -/
theorem LineSequence.OriginalIncidenceWork.boundarySides_positions
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    (original : Fin 3) (child : IndexedSide work.leaves) (member : child ∈ retained.boundarySides original) :
    Nonempty (DiagonalCrossing.SegmentPosition (sourceCoordinates work.leaves child.val).1
      (sourceCoordinates [triangle] (originalBoundarySide triangle original).val).1
      (sourceCoordinates [triangle] (originalBoundarySide triangle original).val).2) ∧
    Nonempty (DiagonalCrossing.SegmentPosition (sourceCoordinates work.leaves child.val).2
      (sourceCoordinates [triangle] (originalBoundarySide triangle original).val).1
      (sourceCoordinates [triangle] (originalBoundarySide triangle original).val).2) := by
  rw [retained.boundarySides_eq] at member
  change child ∈ work.sideDescendants [originalBoundarySide triangle original] at member
  exact work.sideDescendants_positions (originalBoundarySide triangle original) child member

/-- Reverse a bounded position while retaining the same query and original segment. -/
def DiagonalCrossing.SegmentPosition.reverse {query first last : Canonical}
    (position : DiagonalCrossing.SegmentPosition query first last) :
    DiagonalCrossing.SegmentPosition query last first := by
  have upper : 1 - position.time ≤ 1 := by
    apply Arithmetic.le_of_sub_nonneg_direct
    have identity : (1 : Rational) - (1 - position.time) = position.time := by ring1
    rw [identity]
    exact position.lower
  refine ⟨1 - position.time, Arithmetic.sub_nonneg_direct position.upper, upper, ?_⟩
  calc
    Affine.affineCombination (1 - (1 - position.time)) (point last)
        (1 - position.time) (point first) =
        Affine.affineCombination (1 - position.time) (point first) position.time (point last) := by
      apply Point.ext <;> dsimp only [Affine.affineCombination] <;> ring1
    _ = point query := position.reading

/-- Reversing a strict position retains both strict bounds. -/
theorem DiagonalCrossing.SegmentPosition.reverse_strict {query first last : Canonical}
    (position : DiagonalCrossing.SegmentPosition query first last)
    (positive : 0 < position.time) (below : position.time < 1) :
    0 < position.reverse.time ∧ position.reverse.time < 1 := by
  change 0 < 1 - position.time ∧ 1 - position.time < 1
  refine ⟨Arithmetic.sub_pos_direct below, ?_⟩
  apply Arithmetic.lt_of_sub_pos_direct
  have identity : (1 : Rational) - (1 - position.time) = position.time := by ring1
  rw [identity]
  exact positive

/-- A strict position on the ascending diagonal lies strictly inside the proper box. -/
theorem DiagonalCrossing.SegmentPosition.diagonal_strict {box : Box} (proper : box.Proper)
    {vertex : Canonical} (position : DiagonalCrossing.SegmentPosition vertex
      (Corners.lowerLeft box) (Corners.upperRight box))
    (positive : 0 < position.time) (below : position.time < 1) : box.StrictContains vertex := by
  have coordinate (lower upper value : Rational) (width : lower < upper)
      (reading : (1 - position.time) * lower + position.time * upper = value) :
      lower < value ∧ value < upper := by
    have widthPositive := Arithmetic.sub_pos_direct width
    have leftPositive := Arithmetic.mul_pos_direct positive widthPositive
    have rightPositive := Arithmetic.mul_pos_direct (Arithmetic.sub_pos_direct below) widthPositive
    constructor
    · apply Arithmetic.lt_of_sub_pos_direct
      rw [← reading]
      have identity : (1 - position.time) * lower + position.time * upper - lower =
          position.time * (upper - lower) := by ring1
      rw [identity]
      exact leftPositive
    · apply Arithmetic.lt_of_sub_pos_direct
      rw [← reading]
      have identity : upper - ((1 - position.time) * lower + position.time * upper) =
          (1 - position.time) * (upper - lower) := by ring1
      rw [identity]
      exact rightPositive
  have realReading := congrArg Point.x position.reading
  have imagReading := congrArg Point.y position.reading
  change (1 - position.time) * box.xLower + position.time * box.xUpper = vertex.re at realReading
  change (1 - position.time) * box.yLower + position.time * box.yUpper = vertex.im at imagReading
  have horizontal := coordinate box.xLower box.xUpper vertex.re proper.1 realReading
  have vertical := coordinate box.yLower box.yUpper vertex.im proper.2 imagReading
  exact ⟨horizontal.1, horizontal.2, vertical.1, vertical.2⟩

/-- A strict point on the proper diagonal is not on any original box side line. -/
theorem DiagonalCrossing.SegmentPosition.diagonal_ne_side {box : Box} (proper : box.Proper)
    {vertex : Canonical} (position : DiagonalCrossing.SegmentPosition vertex
      (Corners.lowerLeft box) (Corners.upperRight box))
    (positive : 0 < position.time) (below : position.time < 1) (side : Fin 4) :
    AffineCut.level (Corners.sideStart box side) (Corners.sideFinish box side) vertex ≠ 0 := by
  have inside := position.diagonal_strict proper positive below
  have distance : 0 < sideDistance box side vertex := by
    refine Fin.cases ?_ (fun s => Fin.cases ?_ (fun s => Fin.cases ?_
      (fun s => Fin.cases ?_ (fun empty => Fin.elim0 empty) s) s) s) side
    · exact Arithmetic.sub_pos_direct inside.2.2.1
    · exact Arithmetic.sub_pos_direct inside.2.1
    · exact Arithmetic.sub_pos_direct inside.2.2.2
    · exact Arithmetic.sub_pos_direct inside.1
  have positiveLevel : 0 < AffineCut.reading true (Corners.sideStart box side)
      (Corners.sideFinish box side) vertex := by
    rw [side_reading]
    exact Arithmetic.mul_pos_direct (sideLength_pos box proper side) distance
  change 0 < AffineCut.level (Corners.sideStart box side) (Corners.sideFinish box side) vertex at positiveLevel
  exact ne_of_gt positiveLevel

/-- A strict crossing of a retained loop puts its original vertex strictly on the target.

The bounded position uses the crossing's actual target parameter. Strictness
alone does not exclude a collapsed side; an independent geometric exclusion
of this position is required.
-/
theorem IndexedLoop.crossing_position {faces : List CoordinateTriangle} (loop : IndexedLoop faces)
    (first last : Canonical)
    (crossing : StrictEdgeCrossing first last (sourceCoordinates faces loop.side.val).1
      (sourceCoordinates faces loop.side.val).2) :
    ∃ position : DiagonalCrossing.SegmentPosition loop.vertex first last,
      0 < position.time ∧ position.time < 1 := by
  rw [loop.coordinates] at crossing
  obtain ⟨value, strict⟩ := crossing
  have collapsed : Affine.affineCombination (1 - value.secondTime) (point loop.vertex)
      value.secondTime (point loop.vertex) = point loop.vertex := by
    apply Point.ext <;> dsimp only [Affine.affineCombination] <;> ring1
  exact ⟨⟨value.firstTime, value.firstLower, value.firstUpper,
    value.first_eq.symm.trans (value.second_eq.trans collapsed)⟩, strict.1, strict.2.1⟩

/-- A retained loop cannot be the selected crossing when its vertex avoids the target interior. -/
theorem IndexedLoop.ne_strictCrossingSide {faces : List CoordinateTriangle} (loop : IndexedLoop faces)
    (first last : Canonical) (nonzero : strictCrossingCount first last faces ≠ 0)
    (away : ∀ position : DiagonalCrossing.SegmentPosition loop.vertex first last,
      ¬ (0 < position.time ∧ position.time < 1)) :
    (strictCrossingSide first last faces nonzero).val ≠ loop.side := by
  intro same
  have crossing := (strictCrossingSide first last faces nonzero).property
  rw [same] at crossing
  obtain ⟨position, strict⟩ := loop.crossing_position first last crossing
  exact away position strict

/-- Excluding the selected boundary and loop branches retains the original seam and recovery entry.

The exclusions are supplied for the same original incidence work and target;
this conclusion does not assert that a flip is ready or that recovery terminates.
-/
theorem LineSequence.OriginalIncidenceWork.crossing_recovery_seam
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    (first last : Canonical) (nonzero : strictCrossingCount first last work.leaves ≠ 0)
    (boundary : ∀ original : Fin 3,
      (strictCrossingSide first last work.leaves nonzero).val ∉ retained.boundarySides original)
    (loops : ∀ index : Fin retained.indexedSeams.2.length,
      ∀ position : DiagonalCrossing.SegmentPosition
        (retained.indexedSeams.2[index.val]'index.isLt).vertex first last,
      ¬ (0 < position.time ∧ position.time < 1)) :
    let side := (strictCrossingSide first last work.leaves nonzero).val
    ∃ index : Fin retained.indexedSeams.1.length,
      let seam := retained.indexedSeams.1[index.val]'index.isLt
      (side = seam.reverseSide ∨ side = seam.forwardSide) ∧
      ∃ entry ∈ recoveryCandidates work.leaves first last,
        (⟨entry.first, entry.last, entry.pair⟩ : EdgeCandidate work.leaves) = seam.candidate ∧
        StrictEdgeCrossing first last entry.first entry.last := by
  cases retained.crossing_recovery_cover first last nonzero with
  | inl original =>
      obtain ⟨index, member⟩ := original
      exact (boundary index member).elim
  | inr rest =>
      cases rest with
      | inl looped =>
          obtain ⟨index, same⟩ := looped
          exact (((retained.indexedSeams.2[index.val]'index.isLt).ne_strictCrossingSide
            first last nonzero (loops index)) same).elim
      | inr seam => exact seam

end Purelib.Geometry.Triangles.BoxRefinement
