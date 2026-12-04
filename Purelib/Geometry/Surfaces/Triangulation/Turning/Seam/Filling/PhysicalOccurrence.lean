module

public import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling.Coordinates
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Path
import Purelib.Data.List.Reverse
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Frame

/-!
# Physical boundary corner occurrences

The backward leaf of an actual physical boundary row retains the original
positive corner scans. Its positions are indexed by the same open-link path;
the reversal changes their traversal order and orientation.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling.BoundaryCache

open Purelib.Topology
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner Incidence)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.List.OfFn
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Rational.Plane
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Geometry.Rational.Polygon.Turning renaming Realization → CoordinateRealization

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Surface.Triangulation.Gluing owner}
  {orders : VectorData (Surface.Triangulation.LinkOrder owner) vertexCount}
  {inputs : VectorData FaceData faceCount} {surface : Surface.Triangulation.Manifold gluing orders}
  {realization : Realization surface inputs} {parameter : Rational}
  {common : CommonParameter realization.bank parameter} {bank : Bank common}
  {vertex : Fin vertexCount} {openLink : (orders vertex).closed = false}
  (cached : BoundaryCache bank vertex openLink)
  (value : Based cached cached.outgoingRay.opposite)

/-- The stored corner word has exactly one occurrence for each retained path corner. -/
theorem entries_length : cached.entries.length = cached.path.crossings.length + 1 := by
  have word := cached.path.cornerAt_list
  have count := congrArg List.length word
  rw [Basic.length_ofFn] at count
  exact (congrArg List.length cached.entries_path).trans count.symm

/-- The same physical positive corner scan has one point per retained path corner. -/
theorem physical_points_length : value.corners.points.length = cached.path.crossings.length + 1 :=
  value.corners.points_length.trans cached.entries_length

/-- The actual reversed corner leaf of the physical row, before its retained half-period. -/
@[expose] def physicalBackward := CoordinateRealization.Refinement.backward value.corners
  value.backward value.backward_original

/-- Select the same original positive occurrence by its retained path index. -/
@[expose] def physicalPosition (index : Fin (cached.path.crossings.length + 1)) :
    (physicalBackward cached value).Position :=
  ⟨index.val, (physical_points_length cached value).symm ▸ index.isLt⟩

/-- The physical occurrence retains the original path index exactly. -/
theorem physicalPosition_val (index : Fin (cached.path.crossings.length + 1)) :
    (physicalPosition cached value index).val = index.val := (rfl)

/-- Every selected physical corner is traversed backward in the original row. -/
theorem physicalPosition_orientation (index : Fin (cached.path.crossings.length + 1)) :
    (physicalBackward cached value).orientation (physicalPosition cached value index) = false := (rfl)

/-- The physical reversed leaf reads its original positive comparisons in reverse order. -/
theorem physicalBackward_positions :
    (physicalBackward cached value).positions = value.backward.original.positions.reverse := (rfl)

/-- The physical occurrence reads the exact edge retained by the rebased positive corner scan. -/
theorem physicalPosition_edge (index : Fin (cached.path.crossings.length + 1)) :
    (physicalBackward cached value).edgeIndex (physicalPosition cached value index) =
      value.corners.edge ⟨index.val, value.corners.points_length ▸
        ((physicalPosition cached value index).isLt)⟩ := (rfl)

/-- The stored corner at a path index is the same original path occurrence. -/
theorem entries_at (index : Fin (cached.path.crossings.length + 1)) :
    cached.entries[index.val]'(cached.entries_length.symm ▸ index.isLt) = cached.path.cornerAt index := by
  have word := cached.entries_path.trans cached.path.cornerAt_list.symm
  exact (getElem_congr word rfl _).trans
    (Basic.getElem_ofFn cached.path.cornerAt index _)

/-- The reversed leaf enumerates every original positive position exactly once in reverse order. -/
theorem physicalBackward_order :
    (physicalBackward cached value).positions =
      (List.ofFn (fun index : Fin value.corners.points.length => index)).reverse :=
  (physicalBackward_positions cached value).trans (congrArg List.reverse value.backward.original.positions_eq)

/-- Select a physical occurrence by its position in the reversed traversal order.

The reflected index is computed from the same bounded original path count;
its result still names the original positive comparison in the backward leaf.
-/
@[expose] def reversePosition (index : Fin (cached.path.crossings.length + 1)) :
    (physicalBackward cached value).Position :=
  physicalPosition cached value ⟨cached.path.crossings.length + 1 - (index.val + 1),
    Nat.sub_lt (Nat.zero_lt_of_lt index.isLt) (Nat.zero_lt_succ _)⟩

/-- The reversed traversal position uses the reflected original path index. -/
theorem reversePosition_val (index : Fin (cached.path.crossings.length + 1)) :
    (reversePosition cached value index).val = cached.path.crossings.length + 1 - (index.val + 1) :=
  physicalPosition_val cached value _

/-- The backward occurrence enumeration has one entry per original retained path corner. -/
theorem physicalBackward_positions_length :
    (physicalBackward cached value).positions.length = cached.path.crossings.length + 1 :=
  (congrArg List.length (physicalBackward_order cached value)).trans
    ((Purelib.Data.List.Reverse.length_reverse _).trans
      (Basic.length_ofFn.trans (physical_points_length cached value)))

/-- Reading the reversed occurrence inventory selects the reflected original path index. -/
theorem reversePosition_readback (index : Fin (cached.path.crossings.length + 1)) :
    (physicalBackward cached value).positions[index.val]'
      ((physicalBackward_positions_length cached value).symm ▸ index.isLt) = reversePosition cached value index := by
  let entries : List (Fin value.corners.points.length) := List.ofFn (fun i => i)
  have inside : index.val < entries.length := by
    change index.val < (List.ofFn (fun i : Fin value.corners.points.length => i)).length
    rewrite [Basic.length_ofFn, physical_points_length cached value]
    exact index.isLt
  have reversedInside : index.val < entries.reverse.length :=
    (Purelib.Data.List.Reverse.length_reverse entries).symm ▸ inside
  have reflectedInside : entries.length - (index.val + 1) < entries.length :=
    Nat.sub_lt (Nat.zero_lt_of_lt inside) (Nat.zero_lt_succ _)
  have selected := Purelib.Data.List.Reverse.getElem_reverse entries index.val inside reversedInside reflectedInside
  have finalBound : entries.length - (index.val + 1) < value.corners.points.length := by
    exact Basic.length_ofFn ▸ reflectedInside
  let original : Fin value.corners.points.length := ⟨entries.length - (index.val + 1), finalBound⟩
  have originalRead := Basic.getElem_ofFn
    (fun i : Fin value.corners.points.length => i) original reflectedInside
  apply Fin.ext
  have positionBound : index.val < (physicalBackward cached value).positions.length :=
    (physicalBackward_positions_length cached value).symm ▸ index.isLt
  have first : (physicalBackward cached value).positions[index.val]'positionBound =
      entries.reverse[index.val]'reversedInside :=
    getElem_congr (physicalBackward_order cached value) rfl positionBound
  have read := congrArg Fin.val (first.trans (selected.trans originalRead))
  change _ = entries.length - (index.val + 1) at read
  have count : entries.length = cached.path.crossings.length + 1 :=
    Basic.length_ofFn.trans (physical_points_length cached value)
  have reflected := congrArg (fun length => length - (index.val + 1)) count
  exact read.trans (reflected.trans (reversePosition_val cached value index).symm)

/-- The selected comparison is the same original positive chain step, transported only along its edge equality. -/
theorem physicalPosition_comparison (index : Fin (cached.path.crossings.length + 1)) :
    HEq ((physicalBackward cached value).comparison (physicalPosition cached value index))
      (value.backward.original.step (physicalPosition cached value index)) :=
  (value.backward.original.step (physicalPosition cached value index)).cast_original
    (CoordinateRealization.Refinement.backward_edge_eq value.corners value.backward value.backward_original
      (physicalPosition cached value index))

/-- Embed an original backward occurrence in the same retained corner and half-period refinement. -/
@[expose] def refinementPosition (index : Fin (cached.path.crossings.length + 1)) :
    value.refinement.Position :=
  value.refinement_eq.symm ▸ (Sum.inl (physicalPosition cached value index))

/-- Refinement equality preserves a transported occurrence orientation. -/
private theorem orientation_transport {first last : Direction parameter}
    {points : List Canonical}
    (left right : CoordinateRealization.Refinement common.positive first last points)
    (same : left = right) (position : right.Position) :
    left.orientation (same.symm ▸ position) = right.orientation position := by
  cases same
  rfl

/-- Refinement equality preserves a transported occurrence edge. -/
private theorem edge_transport {first last : Direction parameter}
    {points : List Canonical}
    (left right : CoordinateRealization.Refinement common.positive first last points)
    (same : left = right) (position : right.Position) :
    left.edgeIndex (same.symm ▸ position) = right.edgeIndex position := by
  cases same
  rfl

/-- Refinement equality preserves a transported dependent comparison. -/
private theorem comparison_transport {first last : Direction parameter}
    {points : List Canonical}
    (left right : CoordinateRealization.Refinement common.positive first last points)
    (same : left = right) (position : right.Position) :
    HEq (left.comparison (same.symm ▸ position)) (right.comparison position) := by
  cases same
  rfl

/-- The embedded occurrence keeps its original backward orientation. -/
theorem refinementPosition_orientation (index : Fin (cached.path.crossings.length + 1)) :
    value.refinement.orientation (refinementPosition cached value index) = false :=
  orientation_transport (common := common) _ _ value.refinement_eq _

/-- The embedded occurrence keeps the same original positive corner edge. -/
theorem refinementPosition_edge (index : Fin (cached.path.crossings.length + 1)) :
    value.refinement.edgeIndex (refinementPosition cached value index) =
      (physicalBackward cached value).edgeIndex (physicalPosition cached value index) :=
  edge_transport (common := common) _ _ value.refinement_eq _

/-- The embedded occurrence reads the same original positive comparison cache. -/
theorem refinementPosition_comparison (index : Fin (cached.path.crossings.length + 1)) :
    HEq (value.refinement.comparison (refinementPosition cached value index))
      ((physicalBackward cached value).comparison (physicalPosition cached value index)) :=
  comparison_transport (common := common) _ _ value.refinement_eq _

/-- Select an original physical corner inside the joined seam and physical row.

The position passes through the retained physical refinement and its actual
endpoint cast; the supplied seam coordinates remain the left side of the row.
-/
def joinedPosition
    (actual : cached.transport.Coordinates cached.incomingVector cached.incoming_nonzero)
    (index : Fin (cached.path.crossings.length + 1)) : (value.join actual).2.Position :=
  value.joinPosition actual (refinementPosition cached value index)

/-- The joined position retains the physical corner's backward orientation. -/
theorem joinedPosition_orientation
    (actual : cached.transport.Coordinates cached.incomingVector cached.incoming_nonzero)
    (index : Fin (cached.path.crossings.length + 1)) :
    (value.join actual).2.orientation (joinedPosition cached value actual index) = false :=
  (value.joinPosition_orientation actual _).trans (refinementPosition_orientation cached value index)

/-- The joined position retains the exact original positive corner edge. -/
theorem joinedPosition_edge
    (actual : cached.transport.Coordinates cached.incomingVector cached.incoming_nonzero)
    (index : Fin (cached.path.crossings.length + 1)) :
    (value.join actual).2.edgeIndex (joinedPosition cached value actual index) =
      (physicalBackward cached value).edgeIndex (physicalPosition cached value index) :=
  (value.joinPosition_edge actual _).trans (refinementPosition_edge cached value index)

/-- The joined position retains the original positive comparison cache. -/
theorem joinedPosition_comparison
    (actual : cached.transport.Coordinates cached.incomingVector cached.incoming_nonzero)
    (index : Fin (cached.path.crossings.length + 1)) :
    HEq ((value.join actual).2.comparison (joinedPosition cached value actual index))
      ((physicalBackward cached value).comparison (physicalPosition cached value index)) :=
  (value.joinPosition_comparison actual _).trans (refinementPosition_comparison cached value index)

/-- Select a physical corner in the joined row in backward traversal order. -/
def joinedReversePosition
    (actual : cached.transport.Coordinates cached.incomingVector cached.incoming_nonzero)
    (index : Fin (cached.path.crossings.length + 1)) : (value.join actual).2.Position :=
  value.joinPosition actual (value.refinement_eq.symm ▸ Sum.inl (reversePosition cached value index))

/-- The joined reversed selector follows the actual backward leaf's ordered inventory. -/
theorem joinedReversePosition_readback
    (actual : cached.transport.Coordinates cached.incomingVector cached.incoming_nonzero)
    (index : Fin (cached.path.crossings.length + 1)) :
    value.joinPosition actual (value.refinement_eq.symm ▸ Sum.inl
      ((physicalBackward cached value).positions[index.val]'
        ((physicalBackward_positions_length cached value).symm ▸ index.isLt))) =
      joinedReversePosition cached value actual index :=
  congrArg (fun position => value.joinPosition actual (value.refinement_eq.symm ▸ Sum.inl position))
    (reversePosition_readback cached value index)

/-- The joined row retains seam occurrences before the complete physical refinement inventory. -/
theorem joinedPosition_order
    (actual : cached.transport.Coordinates cached.incomingVector cached.incoming_nonzero) :
    (value.join actual).2.positions =
      actual.2.positions.map (value.joinSeamPosition actual) ++
        value.refinement.positions.map (value.joinPosition actual) :=
  value.joinPosition_order actual

/-- Select the reflected original physical corner in the actual retained boundary row family.

The dependent transport uses the row family's original cached corner and seam
coordinates; the index names the same positive scan in backward traversal.
-/
def rowReversePosition (caches : Caches bank)
    (rays : VectorData (Direction parameter) owner.boundary.length)
    (rays_eq : ∀ cell, rays cell = boundaryRay common cell)
    (corners : BasedCaches caches) (coordinates : SeamCoordinates caches)
    (cell : Fin owner.boundary.length)
    (index : Fin ((caches cell).path.crossings.length + 1)) :
    ((rows caches rays rays_eq corners coordinates).get cell).2.Position :=
  (rows_get caches rays rays_eq corners coordinates cell).symm ▸
    boundaryRowPosition rays rays_eq cell (caches cell) (corners.get cell) (coordinates.get cell)
      ((corners.get cell).refinement_eq.symm ▸ Sum.inl
        (reversePosition (caches cell) (corners.get cell) index))

/-- Transporting a position through an equality of stored steps preserves its orientation. -/
private theorem row_orientation_transport {first last : Fin owner.boundary.length}
    {rays : Fin owner.boundary.length → Direction parameter}
    (left right : CoordinateRealization.Refinement.Step (positive := common.positive) rays first last)
    (same : left = right) (position : right.2.Position) :
    left.2.orientation (same.symm ▸ position) = right.2.orientation position := by
  cases same
  rfl

/-- The actual family row traverses each reflected physical corner backward. -/
theorem rowReversePosition_orientation (caches : Caches bank)
    (rays : VectorData (Direction parameter) owner.boundary.length)
    (rays_eq : ∀ cell, rays cell = boundaryRay common cell)
    (corners : BasedCaches caches) (coordinates : SeamCoordinates caches)
    (cell : Fin owner.boundary.length)
    (index : Fin ((caches cell).path.crossings.length + 1)) :
    ((rows caches rays rays_eq corners coordinates).get cell).2.orientation
      (rowReversePosition caches rays rays_eq corners coordinates cell index) = false := by
  let cached := caches cell
  let value := corners.get cell
  let position : value.refinement.Position :=
    value.refinement_eq.symm ▸ Sum.inl (reversePosition cached value index)
  have transported := row_orientation_transport (common := common) _ _
    (rows_get caches rays rays_eq corners coordinates cell)
    (boundaryRowPosition rays rays_eq cell cached value (coordinates.get cell) position)
  exact transported.trans ((boundaryRowPosition_orientation rays rays_eq cell cached value
    (coordinates.get cell) position).trans (orientation_transport (common := common) _ _ value.refinement_eq _))

/-- Transporting a position through an equality of stored steps preserves its edge. -/
private theorem row_edge_transport {first last : Fin owner.boundary.length}
    {rays : Fin owner.boundary.length → Direction parameter}
    (left right : CoordinateRealization.Refinement.Step (positive := common.positive) rays first last)
    (same : left = right) (position : right.2.Position) :
    left.2.edgeIndex (same.symm ▸ position) = right.2.edgeIndex position := by
  cases same
  rfl

/-- The actual family row reads the same original physical edge at the reflected index. -/
theorem rowReversePosition_edge (caches : Caches bank)
    (rays : VectorData (Direction parameter) owner.boundary.length)
    (rays_eq : ∀ cell, rays cell = boundaryRay common cell)
    (corners : BasedCaches caches) (coordinates : SeamCoordinates caches)
    (cell : Fin owner.boundary.length)
    (index : Fin ((caches cell).path.crossings.length + 1)) :
    ((rows caches rays rays_eq corners coordinates).get cell).2.edgeIndex
      (rowReversePosition caches rays rays_eq corners coordinates cell index) =
      ((caches cell).physicalBackward (corners.get cell)).edgeIndex
        (reversePosition (caches cell) (corners.get cell) index) := by
  let cached := caches cell
  let value := corners.get cell
  let position : value.refinement.Position :=
    value.refinement_eq.symm ▸ Sum.inl (reversePosition cached value index)
  have transported := row_edge_transport (common := common) _ _
    (rows_get caches rays rays_eq corners coordinates cell)
    (boundaryRowPosition rays rays_eq cell cached value (coordinates.get cell) position)
  exact transported.trans ((boundaryRowPosition_edge rays rays_eq cell cached value
    (coordinates.get cell) position).trans (edge_transport (common := common) _ _ value.refinement_eq _))

/-- Transporting a stored step position retains its dependent comparison. -/
private theorem row_comparison_transport {first last : Fin owner.boundary.length}
    {rays : Fin owner.boundary.length → Direction parameter}
    (left right : CoordinateRealization.Refinement.Step (positive := common.positive) rays first last)
    (same : left = right) (position : right.2.Position) :
    HEq (left.2.comparison (same.symm ▸ position)) (right.2.comparison position) := by
  cases same
  rfl

/-- The actual family row retains the independently scanned physical comparison. -/
theorem rowReversePosition_comparison (caches : Caches bank)
    (rays : VectorData (Direction parameter) owner.boundary.length)
    (rays_eq : ∀ cell, rays cell = boundaryRay common cell)
    (corners : BasedCaches caches) (coordinates : SeamCoordinates caches)
    (cell : Fin owner.boundary.length)
    (index : Fin ((caches cell).path.crossings.length + 1)) :
    HEq (((rows caches rays rays_eq corners coordinates).get cell).2.comparison
      (rowReversePosition caches rays rays_eq corners coordinates cell index))
      (((caches cell).physicalBackward (corners.get cell)).comparison
        (reversePosition (caches cell) (corners.get cell) index)) := by
  let cached := caches cell
  let value := corners.get cell
  let position : value.refinement.Position :=
    value.refinement_eq.symm ▸ Sum.inl (reversePosition cached value index)
  have transported := row_comparison_transport (common := common) _ _
    (rows_get caches rays rays_eq corners coordinates cell)
    (boundaryRowPosition rays rays_eq cell cached value (coordinates.get cell) position)
  exact transported.trans ((boundaryRowPosition_comparison rays rays_eq cell cached value
    (coordinates.get cell) position).trans (comparison_transport (common := common) _ _ value.refinement_eq _))

/-- Consecutive independently scanned reflected frame chords meet through the original path crossing.

Each chord uses its own normalized source and the inverse-prefix multiplier
of the retained path. This endpoint relation does not identify either scan
with the separately rebased physical row.
-/
theorem normalizedImage_adjacent {axes : Fin faceCount → Point Rational}
    (frames : DependentVector fun face => Gram.Frame (inputs face).form (common.maps.get face) (axes face))
    (segments : common.FrameSegments axes frames)
    (forward : Transport.Prefixes bank (Word.ofPath cached.path))
    (backward : Transport.InversePrefixes bank (Word.ofPath cached.path))
    (index : Fin cached.path.crossings.length) :
    let image := fun i => occurrenceImageComparison frames segments cached.path i backward
      (normalizedOccurrence frames segments cached.path i) (occurrenceFactorCache frames cached.path i backward)
    (image index.castSucc).traversal.terminal.direction = (image index.succ).traversal.initial.direction :=
  normalizedOccurrenceImage_adjacent frames segments cached.path forward backward index

/-- Read the original path index at a position in the backward physical traversal. -/
def reflectedIndex (index : Fin (cached.path.crossings.length + 1)) :
    Fin (cached.path.crossings.length + 1) :=
  ⟨cached.path.crossings.length + 1 - (index.val + 1),
    Nat.sub_lt (Nat.zero_lt_of_lt index.isLt) (Nat.zero_lt_succ _)⟩

/-- The backward selector uses exactly the reflected original path index. -/
theorem reversePosition_reflectedIndex (index : Fin (cached.path.crossings.length + 1)) :
    reversePosition cached value index = physicalPosition cached value (reflectedIndex cached index) := (rfl)

/-- Retain the actual inverse-prefix factor of the physical occurrence at a backward row position.

The factor is indexed by the reflected original path occurrence, rather
than the ordinal of the backward inventory. Its certificate retains the
original frame and inverse-prefix transport.
-/
def rowReverseFactor {axes : Fin faceCount → Point Rational}
    (frames : DependentVector fun face => Gram.Frame (inputs face).form (common.maps.get face) (axes face))
    (backward : Transport.InversePrefixes bank (Word.ofPath cached.path))
    (index : Fin (cached.path.crossings.length + 1)) :=
  occurrenceFactorCache frames cached.path (reflectedIndex cached index) backward

/-- The factor is the multiplier of the exact reflected original inverse-prefix cache. -/
theorem rowReverseFactor_original {axes : Fin faceCount → Point Rational}
    (frames : DependentVector fun face => Gram.Frame (inputs face).form (common.maps.get face) (axes face))
    (backward : Transport.InversePrefixes bank (Word.ofPath cached.path))
    (index : Fin (cached.path.crossings.length + 1)) :
    (rowReverseFactor cached frames backward index).val =
      Transport.frameMultiplier bank frames
        (Transport.pathInverse bank cached.path backward (reflectedIndex cached index)) :=
  (rowReverseFactor cached frames backward index).property.trans
    (occurrenceFactor_original frames cached.path (reflectedIndex cached index) backward)

/-- The reflected occurrence's actual inverse-prefix multiplier is nonzero. -/
theorem rowReverseFactor_nonzero {axes : Fin faceCount → Point Rational}
    (frames : DependentVector fun face => Gram.Frame (inputs face).form (common.maps.get face) (axes face))
    (backward : Transport.InversePrefixes bank (Word.ofPath cached.path))
    (index : Fin (cached.path.crossings.length + 1)) :
    (rowReverseFactor cached frames backward index).val ≠ 0 :=
  occurrenceFactorCache_nonzero frames cached.path (reflectedIndex cached index) backward _

/-- Select the same path corner in the positive physical realization's original entry word. -/
def physicalEntryIndex (index : Fin (cached.path.crossings.length + 1)) : Fin cached.entries.length :=
  ⟨index.val, (entries_length cached).symm ▸ index.isLt⟩

/-- A dependent comparison equality retains its full signed turn. -/
private theorem comparison_turn_of_heq {first last : PolynomialEdge}
    (left : Comparison first parameter) (right : Comparison last parameter)
    (edges : first = last) (same : HEq left right) :
    left.traversal.turn = right.traversal.turn := by
  cases edges
  exact congrArg (fun comparison : Comparison first parameter => comparison.traversal.turn) (eq_of_heq same)

/-- The physical positive corner and independent normalized frame scan have the same full corner turn.

Both original comparison owners remain independent. The physical segment's
stored turn is indexed by its original corner word, while the frame scan
retains that same geometric corner's complete signed lift. No endpoint,
cut, crossing or same-frame identification is inferred.
-/
theorem physical_normalized_turn {axes : Fin faceCount → Point Rational}
    (frames : DependentVector fun face => Gram.Frame (inputs face).form (common.maps.get face) (axes face))
    (segments : common.FrameSegments axes frames) (index : Fin (cached.path.crossings.length + 1)) :
    (value.corners.comparison (physicalEntryIndex cached index)).traversal.turn =
      (normalizedOccurrence frames segments cached.path index).comparison.traversal.turn := by
  let position := physicalEntryIndex cached index
  let physical := (value.corners.segment position).2
  have retained := comparison_turn_of_heq physical.comparison (value.corners.comparison position)
    (value.corners.segment_edge position) (value.corners.segment_comparison position)
  have entry := entries_at cached index
  have physicalTurn : (value.corners.comparison position).traversal.turn =
      common.corner (cached.path.cornerAt index) :=
    retained.symm.trans (physical.turn_eq.trans (congrArg common.corner entry))
  have normalizedTurn := (normalizedOccurrence frames segments cached.path index).turn_eq
  exact physicalTurn.trans (normalizedTurn.trans (common.frameSegmentAt_turn segments _)).symm

/-- Read the independently scanned frame chord at a backward physical occurrence.

The reflected index selects the original path corner. The physical positive
comparison and normalized frame scan have the same full corner turn, while
the normalized edge's raw reading is that of its own original frame segment.
These laws do not identify the physical scan's raw reading or cut.
-/
theorem reverseOccurrence_readings {axes : Fin faceCount → Point Rational}
    (frames : DependentVector fun face => Gram.Frame (inputs face).form (common.maps.get face) (axes face))
    (segments : common.FrameSegments axes frames) (index : Fin (cached.path.crossings.length + 1)) :
    let original := reflectedIndex cached index
    (value.corners.comparison (physicalEntryIndex cached original)).traversal.turn =
        (normalizedOccurrence frames segments cached.path original).comparison.traversal.turn ∧
      (normalizedOccurrence frames segments cached.path original).edge.doubledWinding =
        (common.frameSegmentAt segments (cached.path.cornerAt original)).edge.doubledWinding :=
  ⟨physical_normalized_turn cached value frames segments _, normalizedOccurrence_raw frames segments _ _⟩

/-- The actual inverse-prefix image has the inverse full turn of its original physical corner.

The source and image remain their independently computed affine scans.
Their full-time reflected-multiplier law and the physical corner's
original turn derive this equality; it does not identify endpoints or raw
cut crossings.
-/
theorem physical_image_turn {axes : Fin faceCount → Point Rational}
    (frames : DependentVector fun face => Gram.Frame (inputs face).form (common.maps.get face) (axes face))
    (segments : common.FrameSegments axes frames)
    (backward : Transport.InversePrefixes bank (Word.ofPath cached.path))
    (index : Fin (cached.path.crossings.length + 1)) :
    let source := normalizedOccurrence frames segments cached.path index
    let factor := occurrenceFactorCache frames cached.path index backward
    let image := occurrenceImageComparison frames segments cached.path index backward source factor
    image.traversal.turn = (value.corners.comparison (physicalEntryIndex cached index)).traversal.turn.inverse := by
  let source := normalizedOccurrence frames segments cached.path index
  let factor := occurrenceFactorCache frames cached.path index backward
  let image := occurrenceImageComparison frames segments cached.path index backward source factor
  have sourceUnit := normalizedOccurrence_unit frames segments cached.path index
  have imageUnit := occurrenceImage_unit frames segments cached.path index backward source factor
  have reflected := Comparison.reflected_multiply_readings source.comparison image
    (by rw [imageUnit.1, imageUnit.2]; decide) 1
    (by rw [imageUnit.1, sourceUnit.2]; decide)
    (by rw [imageUnit.2, sourceUnit.1]; decide)
    factor.val (occurrenceFactorCache_nonzero frames cached.path index backward factor)
    (fun time _ => occurrenceImage_whole frames segments cached.path index backward source factor time)
  exact reflected.2.2.1.trans (congrArg Lifted.inverse
    (physical_normalized_turn cached value frames segments index).symm)

/-- Two consecutive original physical corner edges cannot return to their starting point.

Their shared intermediate endpoint and both strictly positive corner
determinants belong to the same original positive realization. This does
not assert anything about the independent inverse-prefix scans.
-/
theorem physical_adjacent_not_closed (index : Fin cached.path.crossings.length) :
    Turn.Path.value (value.corners.edge (physicalEntryIndex cached index.castSucc)) parameter 0 ≠
      Turn.Path.value (value.corners.edge (physicalEntryIndex cached index.succ)) parameter 1 := by
  let first := physicalEntryIndex cached index.castSucc
  let last := physicalEntryIndex cached index.succ
  have meeting := value.corners.edge_meets first last rfl
  have positiveFirst := value.corners.edge_cross_pos
    (fun corner _ => common.corner_im_pos corner) first
  have positiveLast := value.corners.edge_cross_pos
    (fun corner _ => common.corner_im_pos corner) last
  intro closes
  rw [← meeting, ← closes] at positiveLast
  let a := Turn.Path.value (value.corners.edge first) parameter 0
  let b := Turn.Path.value (value.corners.edge first) parameter 1
  have opposite : b.re * a.im - b.im * a.re = -(a.re * b.im - a.im * b.re) := by ring1
  change 0 < b.re * a.im - b.im * a.re at positiveLast
  rw [opposite] at positiveLast
  have negative := Arithmetic.neg_lt_neg_direct positiveLast
  rw [neg_zero, neg_neg] at negative
  exact lt_asymm positiveFirst negative

/-- The two adjacent scans cannot both match their same original physical corners under one phase.

The independently scanned inverse-prefix images meet in original index
order. The original physical positive chain is traversed backward in the
opposite order, so a common phase cannot identify the two displayed
endpoint pairs. This is an obstruction to that particular correspondence,
not a claim about other occurrence maps, cuts, or complete scan readings.
-/
theorem normalizedImage_not_same_frame {axes : Fin faceCount → Point Rational}
    (frames : DependentVector fun face => Gram.Frame (inputs face).form (common.maps.get face) (axes face))
    (segments : common.FrameSegments axes frames)
    (forward : Transport.Prefixes bank (Word.ofPath cached.path))
    (backward : Transport.InversePrefixes bank (Word.ofPath cached.path))
    (phase : Direction parameter) (index : Fin cached.path.crossings.length) :
    let image := fun i => occurrenceImageComparison frames segments cached.path i backward
      (normalizedOccurrence frames segments cached.path i) (occurrenceFactorCache frames cached.path i backward)
    ¬ (Turn.Path.value (value.corners.edge (physicalEntryIndex cached index.castSucc)) parameter 0 =
        (Direction.multiply common.positive phase (image index.castSucc).traversal.terminal.direction).value ∧
      Turn.Path.value (value.corners.edge (physicalEntryIndex cached index.succ)) parameter 1 =
        (Direction.multiply common.positive phase (image index.succ).traversal.initial.direction).value) := by
  dsimp only
  intro same
  have adjacent := normalizedImage_adjacent cached frames segments forward backward index
  have mapped := congrArg (fun ray => (Direction.multiply common.positive phase ray).value) adjacent
  exact physical_adjacent_not_closed cached value index (same.1.trans (mapped.trans same.2.symm))

end Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling.BoundaryCache
