module

public import Purelib.Geometry.Triangles.BoxRefinement.LineCuts
-- The later dependent readbacks reduce the original retained cut data.
public import Purelib.Geometry.Triangles.Containment.Decision
public import Purelib.Geometry.Triangles.InteriorPoint
public import Purelib.Geometry.Triangles.AffineCut
-- The corner search retains the existing finite-avoidance sample and caches.
public import Purelib.Geometry.Projective.Hermitian.Box.Sample
-- The original box-side coordinates require the affine-cut reading body.
-- The local source-index correspondence reduces the original triangle-cut source tables.
import Purelib.Topology.Mesh.TriangleCut
import Purelib.Topology.Polygon.Stokes
public import Purelib.Geometry.Triangles.Crossing.Chain
public import Purelib.Geometry.Rational.Box.Gaussian.Corners
public import Purelib.Geometry.Polygons.SignedArea.CoordinateFan
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.List.Membership
import Purelib.Data.List.Map
import Purelib.Data.List.Flatten
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Nodup
import Purelib.Data.List.Nodup
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-! # Original oriented edge pairing through line cuts

The cut-entry selections retain the ordered original edge occurrences,
their local branches and the resulting indexed seam sides.
-/

public section

namespace Purelib.Geometry.Triangles.BoxRefinement

open Purelib.Data.List
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Plane.Point.Vector (displacement)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Geometry.Triangles.Crossing.Chain (point)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Topology.Mesh
open Purelib.Topology.Polygon.Stokes (EdgeReordering OrientedEdge OrientedTriangle pairedEdgeOccurrences)
open Purelib.Topology.Surface.Sewing
open Purelib.Integration.Energy
open Purelib.Integration.Energy.AffineTriangle (coordinateTriangleArea)
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Geometry.Projective.Hermitian (HermitianForm distanceSqForm)

set_option genInjectivity false in
/-- A directed-edge search either selects an occurrence or proves that none exists in the input list. -/
inductive EdgeSearch (first last : Canonical) (faces : List CoordinateTriangle) where
  /-- The first accepted original occurrence and its list decomposition. -/
  | found (selected : EdgeLocation first last faces)
  /-- Every input occurrence rejects the same directed edge. -/
  | absent (reject : ∀ face ∈ faces, ∀ opposite, ¬ CyclicFace face first last opposite)

constructive_injectivity EdgeSearch

/-- Search the actual ordered list once for its first directed edge occurrence.

The returned split retains repeated occurrences as distinct list positions.
An absent result proves exclusion only for this supplied list and edge.
-/
def locateEdge (first last : Canonical) : (faces : List CoordinateTriangle) → EdgeSearch first last faces
  | [] => .absent (by intro face member; nomatch member)
  | face :: rest =>
      match edgeDecision first last face with
      | .found opposite cycle => .found ⟨[], face, rest, rfl, opposite, cycle⟩
      | .absent reject =>
          match locateEdge first last rest with
          | .found selected => .found ⟨face :: selected.before, selected.face, selected.after,
              congrArg (List.cons face) selected.split_eq, selected.opposite, selected.cycle⟩
          | .absent remaining => .absent (by
              intro other member opposite cycle
              cases member with
              | head => exact reject opposite cycle
              | tail _ member => exact remaining other member opposite cycle)

/-- Rotate the same directed cyclic presentation to start at its second coordinate. -/
theorem CyclicFace.rotate {face : CoordinateTriangle} {a b c : Canonical}
    (cycle : CyclicFace face a b c) : CyclicFace face b c a := by
  rcases cycle with first | second | third
  · exact .inr (.inr first)
  · exact .inl second
  · exact .inr (.inl third)

/-- A directed cyclic edge in one face determines its opposite coordinate. -/
theorem CyclicFace.opposite_unique {face : CoordinateTriangle} {first last a b : Canonical}
    (left : CyclicFace face first last a) (right : CyclicFace face first last b) : a = b := by
  rcases left with left | left | left <;> rcases right with right | right | right <;>
    cases left <;> cases right <;> rfl

/-- Flip two separately located opposite edge occurrences through their actual bounded crossing.

The second search is indexed by the exact suffix after the first selected
occurrence. The unchanged prefix, intervening faces and suffix remain in
their original order, and the caller supplies the retained crossing of the
old and new original-coordinate diagonals.
-/
def EdgeLocation.flip {original : CoordinateTriangle} {faces : List CoordinateTriangle}
    {a c : Canonical} (left : EdgeLocation c a faces) (right : EdgeLocation a c left.after)
    (crossing : DiagonalCrossing a left.opposite c right.opposite)
    (previous : Refinement original faces) :
    Refinement original (left.before ++
      ((⟨a, left.opposite, right.opposite⟩ : CoordinateTriangle) ::
        (right.before ++ (⟨left.opposite, c, right.opposite⟩ : CoordinateTriangle) :: right.after))) := by
  have split : faces = left.before ++ (left.face :: (right.before ++ right.face :: right.after)) :=
    left.split_eq.trans (congrArg (fun tail => left.before ++ left.face :: tail) right.split_eq)
  exact .flip left.before right.before right.after a left.opposite c right.opposite left.face right.face
    ⟨a, left.opposite, right.opposite⟩ ⟨left.opposite, c, right.opposite⟩ left.cycle.rotate right.cycle
    (.inl rfl) (.inl rfl) crossing (split ▸ previous)

set_option genInjectivity false in
/-- Two original occurrences carrying opposite presentations of one directed diagonal.

The second occurrence is selected from the literal suffix after the first,
so the pair retains its original order and intervening occurrences.
-/
structure EdgePair (first last : Canonical) (faces : List CoordinateTriangle) where
  /-- The first occurrence carries the reverse directed edge. -/
  left : EdgeLocation last first faces
  /-- The later occurrence carries the forward directed edge. -/
  right : EdgeLocation first last left.after

constructive_injectivity EdgePair

/-- The bounded complete-list face position of an ordered pair's later occurrence. -/
@[expose] def EdgePair.rightFaceIndex {first last : Canonical} {faces : List CoordinateTriangle}
    (pair : EdgePair first last faces) : Fin faces.length :=
  ⟨pair.left.before.length + (pair.right.before.length + 1), by
    have lengths : faces.length = pair.left.before.length + (pair.left.after.length + 1) := by
      calc
        faces.length = (pair.left.before ++ pair.left.face :: pair.left.after).length :=
          congrArg List.length pair.left.split_eq
        _ = _ := by rw [Append.length_append]; rfl
    rw [lengths]
    exact Nat.add_lt_add_left (Nat.succ_lt_succ pair.right.faceIndex.isLt) _⟩

/-- The later face index follows the earlier prefix and the retained intervening list. -/
theorem EdgePair.rightFaceIndex_value {first last : Canonical} {faces : List CoordinateTriangle}
    (pair : EdgePair first last faces) :
    pair.rightFaceIndex.val = pair.left.before.length + (pair.right.before.length + 1) := (rfl)

/-- The two retained face occurrences of an ordered edge pair are strictly ordered. -/
theorem EdgePair.faceIndices_lt {first last : Canonical} {faces : List CoordinateTriangle}
    (pair : EdgePair first last faces) : pair.left.faceIndex.val < pair.rightFaceIndex.val :=
  Nat.lt_add_of_pos_right (Nat.zero_lt_succ _)

/-- Pair two actual opposite edges from successive ordered face lists.

The left occurrence stays in the first list and the right occurrence stays in
the second; their original prefixes, intervening faces and suffix are retained.
-/
@[expose] def EdgeLocation.pairAfter {first last : Canonical} {leftFaces rightFaces : List CoordinateTriangle}
    (left : EdgeLocation last first leftFaces) (right : EdgeLocation first last rightFaces) :
    EdgePair first last (leftFaces ++ rightFaces) := by
  have splitLeft : leftFaces ++ rightFaces =
      left.before ++ (left.face :: (left.after ++ rightFaces)) := by
    calc
      _ = (left.before ++ left.face :: left.after) ++ rightFaces :=
        congrArg (fun faces => faces ++ rightFaces) left.split_eq
      _ = _ := List.append_assoc left.before (left.face :: left.after) rightFaces
  let retainedLeft : EdgeLocation last first (leftFaces ++ rightFaces) :=
    ⟨left.before, left.face, left.after ++ rightFaces, splitLeft, left.opposite, left.cycle⟩
  have splitRight : left.after ++ rightFaces =
      (left.after ++ right.before) ++ right.face :: right.after := by
    calc
      _ = left.after ++ (right.before ++ right.face :: right.after) :=
        congrArg (fun faces => left.after ++ faces) right.split_eq
      _ = _ := (List.append_assoc left.after right.before (right.face :: right.after)).symm
  exact ⟨retainedLeft, ⟨left.after ++ right.before, right.face, right.after,
    splitRight, right.opposite, right.cycle⟩⟩

/-- Prepend unchanged occurrences to an ordered opposite-edge pair. -/
@[expose] def EdgePair.prepend {first last : Canonical} {faces : List CoordinateTriangle}
    (pair : EdgePair first last faces) (preceding : List CoordinateTriangle) :
    EdgePair first last (preceding ++ faces) :=
  ⟨pair.left.prepend preceding, pair.right⟩

/-- Append unchanged occurrences after an ordered opposite-edge pair. -/
@[expose] def EdgePair.append {first last : Canonical} {faces : List CoordinateTriangle}
    (pair : EdgePair first last faces) (following : List CoordinateTriangle) :
    EdgePair first last (faces ++ following) :=
  ⟨pair.left.append following, pair.right.append following⟩

/-- Lift both occurrences of a local edge pair from one actual cut entry.

The original local pair remains ordered among the preceding and following
cached leaf occurrences, without searching or recomputing the cut.
-/
@[expose] def LineCuts.Entry.liftPair {first last a b : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work) (pair : EdgePair a b localWork.val.1) :
    EdgePair a b work.leaves :=
  match entry with
  | .here tail => pair.append tail.leaves
  | .later _ otherWork entry => (entry.liftPair pair).prepend otherWork.val.1

/-- Lifting a pair uses the same retained edge lift for its earlier occurrence. -/
theorem LineCuts.Entry.liftPair_left {first last a b : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work) (pair : EdgePair a b localWork.val.1) :
    (entry.liftPair pair).left = entry.liftEdge pair.left := by
  induction entry with
  | here _ => rfl
  | later _ otherWork earlier ih =>
      change (earlier.liftPair pair).left.prepend otherWork.val.1 =
        (earlier.liftEdge pair.left).prepend otherWork.val.1
      exact congrArg (fun edge => edge.prepend otherWork.val.1) ih

/-- The earlier occurrence of a lifted pair has the exact lifted output-face index. -/
theorem LineCuts.Entry.liftPair_leftIndex {first last a b : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work) (pair : EdgePair a b localWork.val.1) :
    (entry.liftPair pair).left.faceIndex = (entry.liftLeaf pair.left.faceIndex).val := by
  rw [entry.liftPair_left pair]
  exact entry.liftEdge_faceIndex pair.left

/-- The later occurrence of a lifted pair has the exact lifted output-face index. -/
theorem LineCuts.Entry.liftPair_rightIndex {first last a b : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work) (pair : EdgePair a b localWork.val.1) :
    (entry.liftPair pair).rightFaceIndex = (entry.liftLeaf pair.rightFaceIndex).val := by
  apply Fin.ext
  induction entry with
  | here _ => rfl
  | later _ otherWork earlier ih =>
      change (otherWork.val.1 ++ (earlier.liftPair pair).left.before).length +
          ((earlier.liftPair pair).right.before.length + 1) =
        otherWork.val.1.length + (earlier.liftLeaf pair.rightFaceIndex).val.val
      rw [Append.length_append, Nat.add_assoc]
      exact congrArg (fun index => otherWork.val.1.length + index) ih

/-- Transporting a pair across an equality of face lists preserves both natural face positions. -/
theorem EdgePair.reindex_facePositions {a b : Canonical} {faces other : List CoordinateTriangle}
    (same : faces = other) (pair : EdgePair a b other) :
    let retained := Eq.mpr (congrArg (EdgePair a b) same) pair
    retained.left.faceIndex.val = pair.left.faceIndex.val ∧
      retained.rightFaceIndex.val = pair.rightFaceIndex.val := by
  cases same
  exact ⟨rfl, rfl⟩

/-- Lifting a pair through equal local leaves retains both of its original bounded face positions. -/
theorem LineCuts.Entry.liftReindexedPair_faceIndices {first last a b : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work) {other : List CoordinateTriangle}
    (same : localWork.val.1 = other) (pair : EdgePair a b other) :
    let retained := Eq.mpr (congrArg (EdgePair a b) same) pair
    (entry.liftPair retained).left.faceIndex =
        (entry.liftLeaf (pair.left.faceIndex.cast (congrArg List.length same).symm)).val ∧
      (entry.liftPair retained).rightFaceIndex =
        (entry.liftLeaf (pair.rightFaceIndex.cast (congrArg List.length same).symm)).val := by
  let retained := Eq.mpr (congrArg (EdgePair a b) same) pair
  have indices := pair.reindex_facePositions same
  have left : retained.left.faceIndex = pair.left.faceIndex.cast (congrArg List.length same).symm :=
    Fin.ext indices.1
  have right : retained.rightFaceIndex = pair.rightFaceIndex.cast (congrArg List.length same).symm :=
    Fin.ext indices.2
  exact ⟨(entry.liftPair_leftIndex retained).trans (congrArg (fun index => (entry.liftLeaf index).val) left),
    (entry.liftPair_rightIndex retained).trans (congrArg (fun index => (entry.liftLeaf index).val) right)⟩

/-- Both new internal edges of a cached crossing have opposite child occurrences.

The first pair is the cut segment and the second is the retained diagonal of
the opposite quadrilateral. Both use the literal ordered child list, including
coincident endpoints and zero-area children.
-/
@[expose] def crossingInternalPairs {first last : Canonical} {triangle : CoordinateTriangle}
    {apex : AffineCut.Apex first last triangle} (cached : AffineCut.CrossingCache first last triangle apex) :
    let leaves := [cached.children.2.2, cached.children.1, cached.children.2.1]
    EdgePair (cached.point 0) (cached.point 1) leaves ×
      EdgePair cached.original.third (cached.point 0) leaves := by
  dsimp only
  constructor
  · refine ⟨⟨[], cached.children.2.2, [cached.children.1, cached.children.2.1], rfl,
        cached.original.third, ?_⟩,
      ⟨[], cached.children.1, [cached.children.2.1], rfl, cached.original.first, ?_⟩⟩
    · right; left
      rw [cached.point_zero, cached.point_one, cached.children_eq, AffineCut.childFactory_third]
    · right; right
      rw [cached.point_zero, cached.point_one, cached.children_eq, AffineCut.childFactory_first]
  · refine ⟨⟨[], cached.children.2.2, [cached.children.1, cached.children.2.1], rfl,
        cached.point 1, ?_⟩,
      ⟨[cached.children.1], cached.children.2.1, [], rfl, cached.original.second, ?_⟩⟩
    · left
      rw [cached.point_zero, cached.point_one, cached.children_eq, AffineCut.childFactory_third]
    · right; left
      rw [cached.point_zero, cached.children_eq, AffineCut.childFactory_second]

/-- Lift both new internal crossing edges through their actual retained cut entry.

The local children and both pairs come from the selected classification and
its stored crossing cache; the full traversal retains their occurrence order.
-/
@[expose] def LineCuts.Entry.crossingInternalPairs {first last : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work) (apex : AffineCut.Apex first last cut.original)
    (branch : cut.classification = .inr (.inr apex)) :
    let cached := cutCrossingCache cut apex branch
    EdgePair (cached.point 0) (cached.point 1) work.leaves ×
      EdgePair cached.original.third (cached.point 0) work.leaves := by
  let cached := cutCrossingCache cut apex branch
  have same : localWork.val.1 = [cached.children.2.2, cached.children.1, cached.children.2.1] :=
    (congrArg (fun value : Σ leaves, Refinement face leaves => value.1) localWork.property).trans
      (cutFace_crossing_leaves cut apex branch)
  let pairs := _root_.Purelib.Geometry.Triangles.BoxRefinement.crossingInternalPairs cached
  exact ⟨entry.liftPair (Eq.mpr (congrArg (EdgePair (cached.point 0) (cached.point 1)) same) pairs.1),
    entry.liftPair (Eq.mpr (congrArg (EdgePair cached.original.third (cached.point 0)) same) pairs.2)⟩

/-- Both cached crossing pairs use the exact face occurrences of their indexed output seams.

The earlier `EdgePair` occurrence is the second source of each oriented
seam; the later occurrence is its first source. The source side indices remain
available in the same indexed seam even when coordinates coincide.
-/
theorem LineCuts.Entry.crossingInternalPairs_sourceIndices {first last : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work) (apex : AffineCut.Apex first last cut.original)
    (branch : cut.classification = .inr (.inr apex)) :
    let pairs := entry.crossingInternalPairs apex branch
    let firstSeam := entry.crossingOutputSeam apex branch 0
    let secondSeam := entry.crossingOutputSeam apex branch 1
    pairs.1.left.faceIndex = firstSeam.2.source ∧ pairs.1.rightFaceIndex = firstSeam.1.source ∧
      pairs.2.left.faceIndex = secondSeam.2.source ∧ pairs.2.rightFaceIndex = secondSeam.1.source := by
  let cached := cutCrossingCache cut apex branch
  have same : localWork.val.1 = [cached.children.2.2, cached.children.1, cached.children.2.1] :=
    (congrArg (fun value : Σ leaves, Refinement face leaves => value.1) localWork.property).trans
      (cutFace_crossing_leaves cut apex branch)
  let pairs := BoxRefinement.crossingInternalPairs cached
  have firstIndices := entry.liftReindexedPair_faceIndices same pairs.1
  have secondIndices := entry.liftReindexedPair_faceIndices same pairs.2
  exact ⟨firstIndices.1, firstIndices.2, secondIndices.1, secondIndices.2⟩

/-- A cyclic rotation of a face retains each of its original directed edges. -/
theorem CyclicFace.rotateFace {face : CoordinateTriangle} {a b c : Canonical}
    (cycle : CyclicFace face a b c) (turn : Fin 3) : CyclicFace (AffineCut.rotate face turn) a b c := by
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun impossible => nomatch impossible))) turn
  · rw [AffineCut.rotate_zero]
    exact cycle
  · change CyclicFace (AffineCut.rotate face 1) a b c
    rw [AffineCut.rotate_one]
    rcases cycle with same | same | same <;> cases same <;>
      first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl)
  · change CyclicFace (AffineCut.rotate face 2) a b c
    rw [AffineCut.rotate_two]
    rcases cycle with same | same | same <;> cases same <;>
      first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl)

/-- Both endpoints of a directed cyclic edge retain the face's selected half-plane. -/
theorem CyclicFace.edge_half {lineFirst lineLast a b c : Canonical} {face : CoordinateTriangle}
    (cycle : CyclicFace face a b c) (side : Bool) (half : AffineCut.InHalf side lineFirst lineLast face) :
    0 ≤ AffineCut.reading side lineFirst lineLast a ∧ 0 ≤ AffineCut.reading side lineFirst lineLast b := by
  rcases cycle with same | same | same
  · cases same
    exact ⟨half.1, half.2.1⟩
  · cases same
    exact ⟨half.2.2, half.1⟩
  · cases same
    exact ⟨half.2.1, half.2.2⟩

set_option genInjectivity false in
/-- The actual retained children along one directed original edge of a line cut.

A whole edge is retained as one occurrence. A split retains the original
bounded parameter, the same line point, and both directed child occurrences;
endpoint coincidences are retained rather than discarded.
-/
inductive CutEdgeTrace (lineFirst lineLast first last : Canonical) (faces : List CoordinateTriangle) where
  /-- The original directed edge remains as a whole child occurrence. -/
  | whole (edge : EdgeLocation first last faces) (side : Bool)
      (firstHalf : 0 ≤ AffineCut.reading side lineFirst lineLast first)
      (lastHalf : 0 ≤ AffineCut.reading side lineFirst lineLast last)
  /-- The two child edges meet at the actual bounded original line intersection. -/
  | split (middle : Canonical) (position : DiagonalCrossing.SegmentPosition middle first last)
      (onLine : AffineCut.level lineFirst lineLast middle = 0)
      (distinct : AffineCut.level lineFirst lineLast first ≠ AffineCut.level lineFirst lineLast last)
      (firstEdge : EdgeLocation first middle faces) (lastEdge : EdgeLocation middle last faces)

constructive_injectivity CutEdgeTrace

/-- Trace a specific rotated side of an actual cached crossing.

The side index selects the corresponding stored child occurrences directly,
including zero-length endpoint children and coincident base vertices.
-/
@[expose] def LineCuts.Entry.crossingIndexedTrace {lineFirst lineLast : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut lineFirst lineLast face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts lineFirst lineLast faces}
    (entry : LineCuts.Entry face cut localWork work) (apex : AffineCut.Apex lineFirst lineLast cut.original)
    (branch : cut.classification = .inr (.inr apex)) (side : Fin 3) :
    let cached := cutCrossingCache cut apex branch
    CutEdgeTrace lineFirst lineLast (coordinateSide cached.original side).1
      (coordinateSide cached.original side).2 work.leaves := by
  let cached := cutCrossingCache cut apex branch
  let edges := entry.crossingEdges apex branch
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun empty => Fin.elim0 empty))) side
  · have bounds := cached.time_bounds 0
    have reading : Affine.affineCombination (1 - cached.time 0) (point cached.original.first)
        (cached.time 0) (point cached.original.second) = point (cached.point 0) :=
      (affineLine_point _ _ _).symm.trans (congrArg point (cached.point_eq 0).symm)
    exact .split (cached.point 0) ⟨cached.time 0, bounds.1.le, bounds.2, reading⟩
      (cached.point_level 0) (cached.level_distinct 0) edges.1.1 edges.1.2
  · have half := cached.children_halves.2.1
    rw [cached.children_eq, AffineCut.childFactory_second] at half
    exact .whole edges.2.2 (!apex.2.val) half.2.1 half.2.2
  · have bounds := cached.time_bounds 1
    have reverse := reverse_bounds (cached.time 1) bounds.1.le bounds.2
    have reading : Affine.affineCombination (1 - cached.time 1) (point cached.original.first)
        (cached.time 1) (point cached.original.third) = point (cached.point 1) :=
      (affineLine_point _ _ _).symm.trans (congrArg point (cached.point_eq 1).symm)
    exact .split (cached.point 1) ⟨1 - cached.time 1, reverse.1, reverse.2,
      (reverse_point _ _ _).symm.trans reading⟩ (cached.point_level 1)
      (Ne.symm (cached.level_distinct 1)) edges.2.1.1 edges.2.1.2

/-- Read the output face occurrences of a cut-edge trace in directed order. -/
@[expose] def CutEdgeTrace.faceIndices {lineFirst lineLast first last : Canonical} {faces : List CoordinateTriangle} :
    CutEdgeTrace lineFirst lineLast first last faces → List (Fin faces.length)
  | .whole edge _ _ _ => [edge.faceIndex]
  | .split _ _ _ _ firstEdge lastEdge => [firstEdge.faceIndex, lastEdge.faceIndex]

/-- Read each traced directed child's original endpoint coordinates in order. -/
@[expose] def CutEdgeTrace.coordinates {lineFirst lineLast first last : Canonical} {faces : List CoordinateTriangle} :
    CutEdgeTrace lineFirst lineLast first last faces → List (Canonical × Canonical)
  | .whole _ _ _ _ => [(first, last)]
  | .split middle _ _ _ _ _ => [(first, middle), (middle, last)]

/-- Equal endpoint transport preserves a trace's ordered child coordinates. -/
theorem CutEdgeTrace.coordinates_reindex {lineFirst lineLast : Canonical} {faces : List CoordinateTriangle}
    {old new : Canonical × Canonical} (same : old = new)
    (trace : CutEdgeTrace lineFirst lineLast old.1 old.2 faces) :
    (Eq.mp (congrArg (fun ends : Canonical × Canonical =>
      CutEdgeTrace lineFirst lineLast ends.1 ends.2 faces) same) trace).coordinates = trace.coordinates := by
  cases same
  rfl

/-- A cached crossing trace reads exactly its indexed side descendants' coordinates. -/
theorem LineCuts.Entry.crossingIndexedTrace_coordinates {lineFirst lineLast : Canonical}
    {face : CoordinateTriangle} {cut : AffineCut.Cut lineFirst lineLast face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts lineFirst lineLast faces}
    (entry : LineCuts.Entry face cut localWork work) (apex : AffineCut.Apex lineFirst lineLast cut.original)
    (branch : cut.classification = .inr (.inr apex)) (side : Fin 3) :
    (entry.crossingIndexedTrace apex branch side).coordinates =
      (entry.crossingSideIndexed apex branch side).map (fun item => sourceCoordinates work.leaves item.val) := by
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun empty => Fin.elim0 empty))) side
  · exact (entry.crossingSideSources_coordinates apex branch 0).symm
  · exact (entry.crossingSideSources_coordinates apex branch 1).symm
  · exact (entry.crossingSideSources_coordinates apex branch 2).symm

/-- Indexed crossing descendants and the indexed edge trace select the same face occurrences.

The two split sides preserve their order and both endpoint occurrences. The
side tags remain in the original indexed descendants even if coordinates agree.
-/
theorem LineCuts.Entry.crossingIndexedTrace_faceIndices {lineFirst lineLast : Canonical}
    {face : CoordinateTriangle} {cut : AffineCut.Cut lineFirst lineLast face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts lineFirst lineLast faces}
    (entry : LineCuts.Entry face cut localWork work) (apex : AffineCut.Apex lineFirst lineLast cut.original)
    (branch : cut.classification = .inr (.inr apex)) (side : Fin 3) :
    (entry.crossingIndexedTrace apex branch side).faceIndices =
      (entry.crossingSideIndexed apex branch side).map (fun item => item.val.source) := by
  let cached := cutCrossingCache cut apex branch
  have same : localWork.val.1 = [cached.children.2.2, cached.children.1, cached.children.2.1] :=
    (congrArg (fun value : Σ leaves, Refinement face leaves => value.1) localWork.property).trans
      (cutFace_crossing_leaves cut apex branch)
  have retain : ∀ {a b : Canonical}
      (edge : EdgeLocation a b [cached.children.2.2, cached.children.1, cached.children.2.1]),
      (entry.liftEdge (Eq.mpr (congrArg (EdgeLocation a b) same) edge)).faceIndex =
        (entry.liftLeaf (edge.faceIndex.cast (congrArg List.length same).symm)).val := by
    intro a b edge
    have indices : (Eq.mpr (congrArg (EdgeLocation a b) same) edge).faceIndex =
        edge.faceIndex.cast (congrArg List.length same).symm :=
      Fin.ext (EdgeLocation.reindex_facePosition same edge)
    exact (entry.liftEdge_faceIndex _).trans (congrArg (fun index => (entry.liftLeaf index).val) indices)
  have first := retain (crossingFirstEdges cached).1
  have second := retain (crossingFirstEdges cached).2
  have base := retain (crossingBaseEdge cached)
  have lastFirst := retain (crossingLastEdges cached).1
  have lastSecond := retain (crossingLastEdges cached).2
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun empty => Fin.elim0 empty))) side
  · exact congrArg₂ List.cons first (congrArg₂ List.cons second rfl)
  · exact congrArg₂ List.cons base rfl
  · exact congrArg₂ List.cons lastFirst (congrArg₂ List.cons lastSecond rfl)

/-- Each cached crossing edge has the face occurrence of its indexed child side.

The five equations include both ordered children of each split side and the
whole base side; endpoint coincidences do not identify the occurrences.
-/
theorem LineCuts.Entry.crossingEdges_sourceIndices {lineFirst lineLast : Canonical}
    {face : CoordinateTriangle} {cut : AffineCut.Cut lineFirst lineLast face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts lineFirst lineLast faces}
    (entry : LineCuts.Entry face cut localWork work) (apex : AffineCut.Apex lineFirst lineLast cut.original)
    (branch : cut.classification = .inr (.inr apex)) :
    let edges := entry.crossingEdges apex branch
    edges.1.1.faceIndex = (entry.crossingOutputSource apex branch 0 0).source ∧
    edges.1.2.faceIndex = (entry.crossingOutputSource apex branch 1 0).source ∧
    edges.2.2.faceIndex = (entry.crossingOutputSource apex branch 1 1).source ∧
    edges.2.1.1.faceIndex = (entry.crossingOutputSource apex branch 2 1).source ∧
    edges.2.1.2.faceIndex = (entry.crossingOutputSource apex branch 0 2).source := by
  have first := entry.crossingIndexedTrace_faceIndices apex branch 0
  have base := entry.crossingIndexedTrace_faceIndices apex branch 1
  have last := entry.crossingIndexedTrace_faceIndices apex branch 2
  change [(entry.crossingEdges apex branch).1.1.faceIndex, (entry.crossingEdges apex branch).1.2.faceIndex] =
    [(entry.crossingOutputSource apex branch 0 0).source, (entry.crossingOutputSource apex branch 1 0).source] at first
  change [(entry.crossingEdges apex branch).2.2.faceIndex] =
    [(entry.crossingOutputSource apex branch 1 1).source] at base
  change [(entry.crossingEdges apex branch).2.1.1.faceIndex, (entry.crossingEdges apex branch).2.1.2.faceIndex] =
    [(entry.crossingOutputSource apex branch 2 1).source, (entry.crossingOutputSource apex branch 0 2).source] at last
  exact ⟨(List.cons.inj first).1, (List.cons.inj (List.cons.inj first).2).1,
    (List.cons.inj base).1, (List.cons.inj last).1, (List.cons.inj (List.cons.inj last).2).1⟩

/-- Trace the original indexed side using the retained cut branch.

Whole cuts preserve the original side, while crossing cuts select its rotated
index and the exact stored child edges. Coordinate ties do not choose a side.
-/
@[expose] def LineCuts.Entry.SideTrace.indexedTrace {lineFirst lineLast : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut lineFirst lineLast face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts lineFirst lineLast faces}
    {entry : LineCuts.Entry face cut localWork work} {side : Fin 3} (trace : entry.SideTrace side) :
    CutEdgeTrace lineFirst lineLast (coordinateSide face side).1 (coordinateSide face side).2 work.leaves := by
  cases trace with
  | whole same sign half =>
      have cycle := CyclicFace.coordinateSide face side
      have originalCycle : CyclicFace cut.original (coordinateSide face side).1
          (coordinateSide face side).2 (coordinateOpposite face side) :=
        Eq.mpr (congrArg (fun value => CyclicFace value _ _ _) cut.original_eq) cycle
      have bounds := originalCycle.edge_half sign half
      exact .whole (entry.wholeEdge same cycle) sign bounds.1 bounds.2
  | crossing apex branch =>
      have coordinates := entry.originalSideCrossing_coordinates apex branch side
      exact Eq.mp (congrArg (fun ends : Canonical × Canonical =>
        CutEdgeTrace lineFirst lineLast ends.1 ends.2 work.leaves) coordinates)
        (entry.crossingIndexedTrace apex branch (rotatedSideIndex apex.1 side))

/-- Reindexing endpoint coordinates preserves the trace's ordered face occurrences. -/
theorem CutEdgeTrace.faceIndices_reindex {lineFirst lineLast : Canonical} {faces : List CoordinateTriangle}
    {old new : Canonical × Canonical} (same : old = new)
    (trace : CutEdgeTrace lineFirst lineLast old.1 old.2 faces) :
    (Eq.mp (congrArg (fun ends : Canonical × Canonical =>
      CutEdgeTrace lineFirst lineLast ends.1 ends.2 faces) same) trace).faceIndices = trace.faceIndices := by
  cases same
  rfl

/-- A retained indexed trace has exactly the face positions of its indexed side descendants. -/
theorem LineCuts.Entry.SideTrace.indexedTrace_faceIndices {lineFirst lineLast : Canonical}
    {face : CoordinateTriangle} {cut : AffineCut.Cut lineFirst lineLast face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts lineFirst lineLast faces}
    {entry : LineCuts.Entry face cut localWork work} {side : Fin 3} (trace : entry.SideTrace side) :
    trace.indexedTrace.faceIndices = trace.sources.map (fun item => item.val.source) := by
  cases trace with
  | whole same sign half =>
      exact congrArg₂ List.cons (entry.wholeSideSource_faceIndex same side
        (CyclicFace.coordinateSide face side)).symm rfl
  | crossing apex branch =>
      exact (CutEdgeTrace.faceIndices_reindex (entry.originalSideCrossing_coordinates apex branch side)
        (entry.crossingIndexedTrace apex branch (rotatedSideIndex apex.1 side))).trans
        (entry.crossingIndexedTrace_faceIndices apex branch (rotatedSideIndex apex.1 side))

/-- An indexed side trace retains the ordered coordinates of the same indexed descendants. -/
theorem LineCuts.Entry.SideTrace.indexedTrace_coordinates {lineFirst lineLast : Canonical}
    {face : CoordinateTriangle} {cut : AffineCut.Cut lineFirst lineLast face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts lineFirst lineLast faces}
    {entry : LineCuts.Entry face cut localWork work} {side : Fin 3} (trace : entry.SideTrace side) :
    trace.indexedTrace.coordinates = trace.sources.map (fun item => sourceCoordinates work.leaves item.val) := by
  cases trace with
  | whole same sign half =>
      exact congrArg (fun ends => [ends]) (entry.wholeSideSource_coordinates same side).symm
  | crossing apex branch =>
      exact (CutEdgeTrace.coordinates_reindex (entry.originalSideCrossing_coordinates apex branch side)
        (entry.crossingIndexedTrace apex branch (rotatedSideIndex apex.1 side))).trans
        (entry.crossingIndexedTrace_coordinates apex branch (rotatedSideIndex apex.1 side))

/-- Trace a directed edge in the retained local leaves of an indexed side branch.

The supplied side trace selects the original cached cut. The resulting edges
are local to that exact cache, including both endpoint children.
-/
@[expose] def LineCuts.Entry.SideTrace.traceLocal {lineFirst lineLast a b opposite : Canonical}
    {face : CoordinateTriangle}
    {cut : AffineCut.Cut lineFirst lineLast face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts lineFirst lineLast faces}
    {entry : LineCuts.Entry face cut localWork work} {side : Fin 3}
    (trace : entry.SideTrace side) (cycle : CyclicFace face a b opposite) :
    CutEdgeTrace lineFirst lineLast a b localWork.val.1 := by
  have originalCycle : CyclicFace cut.original a b opposite :=
    Eq.mpr (congrArg (fun value => CyclicFace value a b opposite) cut.original_eq) cycle
  cases trace with
  | whole same sign half =>
      have bounds := originalCycle.edge_half sign half
      exact .whole (cutWholeEdge (localWork := localWork) same cycle) sign bounds.1 bounds.2
  | crossing apex branch =>
    let cached := cutCrossingCache cut apex branch
    have rotated : CyclicFace cached.original a b opposite :=
      Eq.mpr (congrArg (fun value => CyclicFace value a b opposite) cached.original_eq)
        (originalCycle.rotateFace apex.1)
    let edges := cutCrossingEdges (localWork := localWork) apex branch
    if first : cached.original.first = a ∧ cached.original.second = b then
      have bounds := cached.time_bounds 0
      have reading : Affine.affineCombination (1 - cached.time 0) (point cached.original.first)
          (cached.time 0) (point cached.original.second) = point (cached.point 0) := by
        exact (affineLine_point _ _ _).symm.trans (congrArg point (cached.point_eq 0).symm)
      rw [← first.1, ← first.2]
      exact .split (cached.point 0) ⟨cached.time 0, bounds.1.le, bounds.2, reading⟩
        (cached.point_level 0) (cached.level_distinct 0) edges.1.1 edges.1.2
    else if second : cached.original.third = a ∧ cached.original.first = b then
      have bounds := cached.time_bounds 1
      have reverse := reverse_bounds (cached.time 1) bounds.1.le bounds.2
      have reading : Affine.affineCombination (1 - cached.time 1) (point cached.original.first)
          (cached.time 1) (point cached.original.third) = point (cached.point 1) := by
        exact (affineLine_point _ _ _).symm.trans (congrArg point (cached.point_eq 1).symm)
      rw [← second.1, ← second.2]
      exact .split (cached.point 1) ⟨1 - cached.time 1, reverse.1, reverse.2,
        (reverse_point _ _ _).symm.trans reading⟩ (cached.point_level 1)
        (Ne.symm (cached.level_distinct 1)) edges.2.1.1 edges.2.1.2
    else if third : cached.original.second = a ∧ cached.original.third = b then
      have half := cached.children_halves.2.1
      rw [cached.children_eq, AffineCut.childFactory_second] at half
      rw [← third.1, ← third.2]
      exact .whole edges.2.2 (!apex.2.val) half.2.1 half.2.2
    else
      have impossible : False := by
        rcases rotated with same | same | same
        · exact first ⟨congrArg CoordinateTriangle.first same, congrArg CoordinateTriangle.second same⟩
        · exact second ⟨congrArg CoordinateTriangle.third same, congrArg CoordinateTriangle.first same⟩
        · exact third ⟨congrArg CoordinateTriangle.second same, congrArg CoordinateTriangle.third same⟩
      exact impossible.elim

/-- Lift every retained edge of a local cut trace through the same selected entry. -/
@[expose] def LineCuts.Entry.liftTrace {lineFirst lineLast a b : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut lineFirst lineLast face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts lineFirst lineLast faces}
    (entry : LineCuts.Entry face cut localWork work) :
    CutEdgeTrace lineFirst lineLast a b localWork.val.1 → CutEdgeTrace lineFirst lineLast a b work.leaves
  | .whole edge sign first last => .whole (entry.liftEdge edge) sign first last
  | .split middle position onLine distinct firstEdge lastEdge =>
      .split middle position onLine distinct (entry.liftEdge firstEdge) (entry.liftEdge lastEdge)

/-- Lifting a local trace retains the lifted face positions of its original edges. -/
theorem LineCuts.Entry.liftTrace_faceIndices {lineFirst lineLast a b : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut lineFirst lineLast face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts lineFirst lineLast faces}
    (entry : LineCuts.Entry face cut localWork work) (trace : CutEdgeTrace lineFirst lineLast a b localWork.val.1) :
    (entry.liftTrace trace).faceIndices = trace.faceIndices.map (fun index => (entry.liftLeaf index).val) := by
  cases trace with
  | whole edge sign first last =>
      exact congrArg₂ List.cons (entry.liftEdge_faceIndex edge) rfl
  | split middle position onLine distinct firstEdge lastEdge =>
      exact congrArg₂ List.cons (entry.liftEdge_faceIndex firstEdge)
        (congrArg₂ List.cons (entry.liftEdge_faceIndex lastEdge) rfl)

/-- Lifting a trace preserves the ordered endpoint coordinates of its children. -/
theorem LineCuts.Entry.liftTrace_coordinates {lineFirst lineLast a b : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut lineFirst lineLast face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts lineFirst lineLast faces}
    (entry : LineCuts.Entry face cut localWork work) (trace : CutEdgeTrace lineFirst lineLast a b localWork.val.1) :
    (entry.liftTrace trace).coordinates = trace.coordinates := by
  cases trace <;> rfl

/-- Trace a directed edge through the same retained branch and cached leaves. -/
@[expose] def LineCuts.Entry.SideTrace.traceEdge {lineFirst lineLast a b opposite : Canonical}
    {face : CoordinateTriangle}
    {cut : AffineCut.Cut lineFirst lineLast face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts lineFirst lineLast faces}
    {entry : LineCuts.Entry face cut localWork work} {side : Fin 3}
    (trace : entry.SideTrace side) (cycle : CyclicFace face a b opposite) :
    CutEdgeTrace lineFirst lineLast a b work.leaves :=
  entry.liftTrace (trace.traceLocal cycle)

namespace LineCuts.Entry

/-- The coordinate trace of the first rotated crossing side uses its indexed children. -/
theorem traceEdge_crossing_first {lineFirst lineLast opposite : Canonical}
    {face : CoordinateTriangle} {cut : AffineCut.Cut lineFirst lineLast face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts lineFirst lineLast faces}
    (entry : LineCuts.Entry face cut localWork work) (apex : AffineCut.Apex lineFirst lineLast cut.original)
    (branch : cut.classification = .inr (.inr apex)) (side : Fin 3)
    (cycle : CyclicFace face (cutCrossingCache cut apex branch).original.first
      (cutCrossingCache cut apex branch).original.second opposite) :
    (SideTrace.crossing (entry := entry) (side := side) apex branch).traceEdge cycle =
      entry.crossingIndexedTrace apex branch 0 := by
  unfold SideTrace.traceEdge SideTrace.traceLocal
  dsimp only [liftTrace]
  rw [dite_eq_left (And.intro rfl rfl)]
  rfl

/-- The coordinate trace of the last rotated crossing side uses its indexed children. -/
theorem traceEdge_crossing_last {lineFirst lineLast opposite : Canonical}
    {face : CoordinateTriangle} {cut : AffineCut.Cut lineFirst lineLast face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts lineFirst lineLast faces}
    (entry : LineCuts.Entry face cut localWork work) (apex : AffineCut.Apex lineFirst lineLast cut.original)
    (branch : cut.classification = .inr (.inr apex)) (side : Fin 3)
    (cycle : CyclicFace face (cutCrossingCache cut apex branch).original.third
      (cutCrossingCache cut apex branch).original.first opposite) :
    (SideTrace.crossing (entry := entry) (side := side) apex branch).traceEdge cycle =
      entry.crossingIndexedTrace apex branch 2 := by
  let cached := cutCrossingCache cut apex branch
  have notFirst : ¬ (cached.original.first = cached.original.third ∧
      cached.original.second = cached.original.first) := by
    intro same
    exact cached.level_distinct 1 (congrArg (AffineCut.level lineFirst lineLast) same.1)
  unfold SideTrace.traceEdge SideTrace.traceLocal
  dsimp only [liftTrace]
  rw [dite_eq_right notFirst, dite_eq_left (And.intro rfl rfl)]
  rfl

/-- The coordinate trace of the base crossing side uses its indexed whole child. -/
theorem traceEdge_crossing_base {lineFirst lineLast opposite : Canonical}
    {face : CoordinateTriangle} {cut : AffineCut.Cut lineFirst lineLast face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts lineFirst lineLast faces}
    (entry : LineCuts.Entry face cut localWork work) (apex : AffineCut.Apex lineFirst lineLast cut.original)
    (branch : cut.classification = .inr (.inr apex)) (side : Fin 3)
    (cycle : CyclicFace face (cutCrossingCache cut apex branch).original.second
      (cutCrossingCache cut apex branch).original.third opposite) :
    (SideTrace.crossing (entry := entry) (side := side) apex branch).traceEdge cycle =
      entry.crossingIndexedTrace apex branch 1 := by
  let cached := cutCrossingCache cut apex branch
  have notFirst : ¬ (cached.original.first = cached.original.second ∧
      cached.original.second = cached.original.third) := by
    intro same
    exact cached.level_distinct 0 (congrArg (AffineCut.level lineFirst lineLast) same.1)
  have notLast : ¬ (cached.original.third = cached.original.second ∧
      cached.original.first = cached.original.third) := by
    intro same
    exact cached.level_distinct 1 (congrArg (AffineCut.level lineFirst lineLast) same.2)
  unfold SideTrace.traceEdge SideTrace.traceLocal
  dsimp only [liftTrace]
  rw [dite_eq_right notFirst, dite_eq_right notLast, dite_eq_left (And.intro rfl rfl)]
  rfl

/-- A coordinate trace follows the specified rotated side of the retained crossing. -/
theorem traceEdge_crossing_indexed {lineFirst lineLast opposite : Canonical}
    {face : CoordinateTriangle} {cut : AffineCut.Cut lineFirst lineLast face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts lineFirst lineLast faces}
    (entry : LineCuts.Entry face cut localWork work) (apex : AffineCut.Apex lineFirst lineLast cut.original)
    (branch : cut.classification = .inr (.inr apex)) (side rotated : Fin 3)
    (cycle : CyclicFace face (coordinateSide (cutCrossingCache cut apex branch).original rotated).1
      (coordinateSide (cutCrossingCache cut apex branch).original rotated).2 opposite) :
    (SideTrace.crossing (entry := entry) (side := side) apex branch).traceEdge cycle =
      entry.crossingIndexedTrace apex branch rotated := by
  revert cycle
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun empty => Fin.elim0 empty))) rotated
  · intro cycle
    exact entry.traceEdge_crossing_first apex branch side cycle
  · intro cycle
    exact entry.traceEdge_crossing_base apex branch side cycle
  · intro cycle
    exact entry.traceEdge_crossing_last apex branch side cycle

/-- Transporting endpoint coordinates commutes with tracing the same retained branch. -/
theorem SideTrace.traceEdge_reindex {lineFirst lineLast opposite : Canonical}
    {face : CoordinateTriangle} {cut : AffineCut.Cut lineFirst lineLast face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts lineFirst lineLast faces}
    {entry : LineCuts.Entry face cut localWork work} {side : Fin 3} (trace : entry.SideTrace side)
    {old new : Canonical × Canonical} (same : old = new) (cycle : CyclicFace face old.1 old.2 opposite) :
    Eq.mp (congrArg (fun ends : Canonical × Canonical =>
      CutEdgeTrace lineFirst lineLast ends.1 ends.2 work.leaves) same) (trace.traceEdge cycle) =
      trace.traceEdge (Eq.mp (congrArg (fun ends : Canonical × Canonical =>
        CyclicFace face ends.1 ends.2 opposite) same) cycle) := by
  cases same
  rfl

/-- Tracing an original indexed side agrees with the existing coordinate trace.

The same retained cut branch supplies both results. In a crossing, the strict
apex reading distinguishes the selected cyclic side even if base coordinates
or split endpoints coincide.
-/
theorem SideTrace.traceEdge_indexedTrace {lineFirst lineLast : Canonical}
    {face : CoordinateTriangle} {cut : AffineCut.Cut lineFirst lineLast face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts lineFirst lineLast faces}
    {entry : LineCuts.Entry face cut localWork work} {side : Fin 3} (trace : entry.SideTrace side) :
    trace.traceEdge (CyclicFace.coordinateSide face side) = trace.indexedTrace := by
  cases trace with
  | whole same sign half => rfl
  | crossing apex branch =>
      let cached := cutCrossingCache cut apex branch
      let rotated := rotatedSideIndex apex.1 side
      have same := entry.originalSideCrossing_coordinates apex branch side
      let cycle : CyclicFace face (coordinateSide cached.original rotated).1
          (coordinateSide cached.original rotated).2 (coordinateOpposite face side) :=
        Eq.mpr (congrArg (fun ends : Canonical × Canonical =>
          CyclicFace face ends.1 ends.2 (coordinateOpposite face side)) same)
          (CyclicFace.coordinateSide face side)
      let selected : entry.SideTrace side := .crossing apex branch
      have branchMatch := entry.traceEdge_crossing_indexed apex branch side rotated cycle
      have transport := selected.traceEdge_reindex same cycle
      exact transport.symm.trans (congrArg (fun result => Eq.mp (congrArg (fun ends : Canonical × Canonical =>
        CutEdgeTrace lineFirst lineLast ends.1 ends.2 work.leaves) same) result) branchMatch)

end LineCuts.Entry

/-- Trace a directed edge through its original cut's retained branch. -/
@[expose] def LineCuts.Entry.traceEdge {lineFirst lineLast a b opposite : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut lineFirst lineLast face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts lineFirst lineLast faces}
    (entry : LineCuts.Entry face cut localWork work) (cycle : CyclicFace face a b opposite) :
    CutEdgeTrace lineFirst lineLast a b work.leaves :=
  (entry.sideTrace 0).traceEdge cycle

/-- The coordinate edge trace uses the same selected branch at every original side index. -/
theorem LineCuts.Entry.sideTrace_traceEdge {lineFirst lineLast a b opposite : Canonical}
    {face : CoordinateTriangle} {cut : AffineCut.Cut lineFirst lineLast face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts lineFirst lineLast faces}
    (entry : LineCuts.Entry face cut localWork work) (side : Fin 3) (cycle : CyclicFace face a b opposite) :
    (entry.sideTrace side).traceEdge cycle = entry.traceEdge cycle := by
  unfold LineCuts.Entry.traceEdge LineCuts.Entry.sideTrace
  generalize branch : entry.sideBranch = retained
  cases retained <;> rfl

/-- The actual coordinate trace of an original side uses exactly its indexed output face positions. -/
theorem LineCuts.Entry.traceEdge_sideSources {lineFirst lineLast : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut lineFirst lineLast face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts lineFirst lineLast faces}
    (entry : LineCuts.Entry face cut localWork work) (side : Fin 3) :
    (entry.traceEdge (CyclicFace.coordinateSide face side)).faceIndices =
      (entry.sideSources side).map (fun item => item.val.source) := by
  have agreement := (entry.sideTrace_traceEdge side (CyclicFace.coordinateSide face side)).symm.trans
    (entry.sideTrace side).traceEdge_indexedTrace
  exact (congrArg CutEdgeTrace.faceIndices agreement).trans (entry.sideTrace side).indexedTrace_faceIndices

/-- The actual coordinate trace reads its indexed descendants' original directed endpoints. -/
theorem LineCuts.Entry.traceEdge_sideCoordinates {lineFirst lineLast : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut lineFirst lineLast face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts lineFirst lineLast faces}
    (entry : LineCuts.Entry face cut localWork work) (side : Fin 3) :
    (entry.traceEdge (CyclicFace.coordinateSide face side)).coordinates =
      (entry.sideSources side).map (fun item => sourceCoordinates work.leaves item.val) := by
  have agreement := (entry.sideTrace_traceEdge side (CyclicFace.coordinateSide face side)).symm.trans
    (entry.sideTrace side).traceEdge_indexedTrace
  exact (congrArg CutEdgeTrace.coordinates agreement).trans (entry.sideTrace side).indexedTrace_coordinates

/-- A retained bounded segment point equals its original Gaussian affine computation. -/
theorem DiagonalCrossing.SegmentPosition.line_eq {query first last : Canonical}
    (position : DiagonalCrossing.SegmentPosition query first last) :
    Rational.Affine.line first (last - first) position.time = query := by
  have reading := (affineLine_point first last position.time).trans position.reading
  apply Canonical.ext
  · exact congrArg Point.x reading
  · exact congrArg Point.y reading

/-- Two points on the same nonconstant line reading and original segment coincide.

The two retained bounded interpolation parameters refer to the same ordered
original endpoints; the actual cutting line has distinct endpoint readings.
-/
theorem DiagonalCrossing.SegmentPosition.unique_on_line
    {lineFirst lineLast first last left right : Canonical}
    (leftPosition : DiagonalCrossing.SegmentPosition left first last)
    (rightPosition : DiagonalCrossing.SegmentPosition right first last)
    (distinct : AffineCut.level lineFirst lineLast first ≠ AffineCut.level lineFirst lineLast last)
    (leftLine : AffineCut.level lineFirst lineLast left = 0)
    (rightLine : AffineCut.level lineFirst lineLast right = 0) : left = right := by
  have leftZero : AffineCut.level lineFirst lineLast first + leftPosition.time *
      (AffineCut.level lineFirst lineLast last - AffineCut.level lineFirst lineLast first) = 0 := by
    have affine := AffineCut.reading_affine true lineFirst lineLast first last leftPosition.time
    change AffineCut.level lineFirst lineLast
        (Rational.Affine.line first (last - first) leftPosition.time) = _ at affine
    rw [leftPosition.line_eq] at affine
    exact affine.symm.trans leftLine
  have rightZero : AffineCut.level lineFirst lineLast first + rightPosition.time *
      (AffineCut.level lineFirst lineLast last - AffineCut.level lineFirst lineLast first) = 0 := by
    have affine := AffineCut.reading_affine true lineFirst lineLast first last rightPosition.time
    change AffineCut.level lineFirst lineLast
        (Rational.Affine.line first (last - first) rightPosition.time) = _ at affine
    rw [rightPosition.line_eq] at affine
    exact affine.symm.trans rightLine
  have denominator : AffineCut.level lineFirst lineLast last - AffineCut.level lineFirst lineLast first ≠ 0 := by
    intro zero
    apply distinct
    calc
      _ = (AffineCut.level lineFirst lineLast last - AffineCut.level lineFirst lineLast first) +
          AffineCut.level lineFirst lineLast first := by rw [zero]; ring1
      _ = _ := by ring1
  have sameTime : leftPosition.time = rightPosition.time := by
    apply Fraction.Field.mul_right_cancel_of_ne denominator
    calc
      _ = (AffineCut.level lineFirst lineLast first + leftPosition.time *
          (AffineCut.level lineFirst lineLast last - AffineCut.level lineFirst lineLast first)) -
            AffineCut.level lineFirst lineLast first := by ring1
      _ = -AffineCut.level lineFirst lineLast first := by rw [leftZero]; ring1
      _ = (AffineCut.level lineFirst lineLast first + rightPosition.time *
          (AffineCut.level lineFirst lineLast last - AffineCut.level lineFirst lineLast first)) -
            AffineCut.level lineFirst lineLast first := by rw [rightZero]; ring1
      _ = _ := by ring1
  exact leftPosition.line_eq.symm.trans
    ((congrArg (fun time => Rational.Affine.line first (last - first) time) sameTime).trans
      rightPosition.line_eq)

/-- Oppositely directed original segment positions have the same unique cutting-line point. -/
theorem DiagonalCrossing.SegmentPosition.unique_on_line_reverse
    {lineFirst lineLast first last left right : Canonical}
    (leftPosition : DiagonalCrossing.SegmentPosition left first last)
    (rightPosition : DiagonalCrossing.SegmentPosition right last first)
    (distinct : AffineCut.level lineFirst lineLast first ≠ AffineCut.level lineFirst lineLast last)
    (leftLine : AffineCut.level lineFirst lineLast left = 0)
    (rightLine : AffineCut.level lineFirst lineLast right = 0) : left = right := by
  have reverse := reverse_bounds rightPosition.time rightPosition.lower rightPosition.upper
  let rightForward : DiagonalCrossing.SegmentPosition right first last :=
    ⟨1 - rightPosition.time, reverse.1, reverse.2,
      (reverse_point _ _ _).symm.trans rightPosition.reading⟩
  exact leftPosition.unique_on_line rightForward distinct leftLine rightLine

set_option genInjectivity false in
/-- Two selected entries in their actual original order in a line-cut traversal.

Each selected entry retains its own exact cut and local work; the second is
strictly later in the original input list, including when face values agree.
-/
inductive LineCuts.Ordered {lineFirst lineLast : Canonical}
    (leftFace : CoordinateTriangle) (leftCut : AffineCut.Cut lineFirst lineLast leftFace)
    (leftWork : {value : Σ leaves, Refinement leftFace leaves // value = cutFace leftCut})
    (rightFace : CoordinateTriangle) (rightCut : AffineCut.Cut lineFirst lineLast rightFace)
    (rightWork : {value : Σ leaves, Refinement rightFace leaves // value = cutFace rightCut}) :
    {faces : List CoordinateTriangle} → LineCuts lineFirst lineLast faces → Type where
  /-- The first occurrence is the head and the second is selected in its actual tail. -/
  | here {rest : List CoordinateTriangle} (tail : LineCuts lineFirst lineLast rest)
      (right : LineCuts.Entry rightFace rightCut rightWork tail) :
      Ordered leftFace leftCut leftWork rightFace rightCut rightWork (.cons leftCut leftWork tail)
  /-- A preceding actual cut is retained before the same ordered selection. -/
  | later {other : CoordinateTriangle} {rest : List CoordinateTriangle}
      (otherCut : AffineCut.Cut lineFirst lineLast other)
      (otherWork : {value : Σ leaves, Refinement other leaves // value = cutFace otherCut})
      {tail : LineCuts lineFirst lineLast rest}
      (ordered : Ordered leftFace leftCut leftWork rightFace rightCut rightWork tail) :
      Ordered leftFace leftCut leftWork rightFace rightCut rightWork (.cons otherCut otherWork tail)

constructive_injectivity LineCuts.Ordered

/-- Recover the first actual entry path from the ordered selection. -/
@[expose] def LineCuts.Ordered.leftEntry {lineFirst lineLast : Canonical}
    {leftFace rightFace : CoordinateTriangle} {leftCut : AffineCut.Cut lineFirst lineLast leftFace}
    {leftWork : {value : Σ leaves, Refinement leftFace leaves // value = cutFace leftCut}}
    {rightCut : AffineCut.Cut lineFirst lineLast rightFace}
    {rightWork : {value : Σ leaves, Refinement rightFace leaves // value = cutFace rightCut}}
    {faces : List CoordinateTriangle} {work : LineCuts lineFirst lineLast faces}
    (ordered : LineCuts.Ordered leftFace leftCut leftWork rightFace rightCut rightWork work) :
    LineCuts.Entry leftFace leftCut leftWork work :=
  match ordered with
  | .here tail _ => .here tail
  | .later cut localWork tail => .later cut localWork tail.leftEntry

/-- Recover the second actual entry path from the ordered selection. -/
@[expose] def LineCuts.Ordered.rightEntry {lineFirst lineLast : Canonical}
    {leftFace rightFace : CoordinateTriangle} {leftCut : AffineCut.Cut lineFirst lineLast leftFace}
    {leftWork : {value : Σ leaves, Refinement leftFace leaves // value = cutFace leftCut}}
    {rightCut : AffineCut.Cut lineFirst lineLast rightFace}
    {rightWork : {value : Σ leaves, Refinement rightFace leaves // value = cutFace rightCut}}
    {faces : List CoordinateTriangle} {work : LineCuts lineFirst lineLast faces}
    (ordered : LineCuts.Ordered leftFace leftCut leftWork rightFace rightCut rightWork work) :
    LineCuts.Entry rightFace rightCut rightWork work :=
  match ordered with
  | .here _ right => .later leftCut leftWork right
  | .later cut localWork tail => .later cut localWork tail.rightEntry

/-- Read the original input position of the first selected occurrence. -/
@[expose] def LineCuts.Ordered.leftIndex {lineFirst lineLast : Canonical}
    {leftFace rightFace : CoordinateTriangle} {leftCut : AffineCut.Cut lineFirst lineLast leftFace}
    {leftWork : {value : Σ leaves, Refinement leftFace leaves // value = cutFace leftCut}}
    {rightCut : AffineCut.Cut lineFirst lineLast rightFace}
    {rightWork : {value : Σ leaves, Refinement rightFace leaves // value = cutFace rightCut}}
    {faces : List CoordinateTriangle} {work : LineCuts lineFirst lineLast faces}
    (ordered : LineCuts.Ordered leftFace leftCut leftWork rightFace rightCut rightWork work) : Nat :=
  match ordered with
  | .here _ _ => 0
  | .later _ _ tail => Nat.succ tail.leftIndex

/-- Read the original input position of the second selected occurrence. -/
@[expose] def LineCuts.Ordered.rightIndex {lineFirst lineLast : Canonical}
    {leftFace rightFace : CoordinateTriangle} {leftCut : AffineCut.Cut lineFirst lineLast leftFace}
    {leftWork : {value : Σ leaves, Refinement leftFace leaves // value = cutFace leftCut}}
    {rightCut : AffineCut.Cut lineFirst lineLast rightFace}
    {rightWork : {value : Σ leaves, Refinement rightFace leaves // value = cutFace rightCut}}
    {faces : List CoordinateTriangle} {work : LineCuts lineFirst lineLast faces}
    (ordered : LineCuts.Ordered leftFace leftCut leftWork rightFace rightCut rightWork work) : Nat :=
  match ordered with
  | .here _ right => Nat.succ right.index
  | .later _ _ tail => Nat.succ tail.rightIndex

/-- The first ordered position is the first retained entry's original index. -/
theorem LineCuts.Ordered.leftEntry_index {lineFirst lineLast : Canonical}
    {leftFace rightFace : CoordinateTriangle} {leftCut : AffineCut.Cut lineFirst lineLast leftFace}
    {leftWork : {value : Σ leaves, Refinement leftFace leaves // value = cutFace leftCut}}
    {rightCut : AffineCut.Cut lineFirst lineLast rightFace}
    {rightWork : {value : Σ leaves, Refinement rightFace leaves // value = cutFace rightCut}}
    {faces : List CoordinateTriangle} {work : LineCuts lineFirst lineLast faces}
    (ordered : LineCuts.Ordered leftFace leftCut leftWork rightFace rightCut rightWork work) :
    ordered.leftEntry.index = ordered.leftIndex := by
  induction ordered with
  | here => rfl
  | later _ _ _ ih => exact congrArg Nat.succ ih

/-- The second ordered position is the second retained entry's original index. -/
theorem LineCuts.Ordered.rightEntry_index {lineFirst lineLast : Canonical}
    {leftFace rightFace : CoordinateTriangle} {leftCut : AffineCut.Cut lineFirst lineLast leftFace}
    {leftWork : {value : Σ leaves, Refinement leftFace leaves // value = cutFace leftCut}}
    {rightCut : AffineCut.Cut lineFirst lineLast rightFace}
    {rightWork : {value : Σ leaves, Refinement rightFace leaves // value = cutFace rightCut}}
    {faces : List CoordinateTriangle} {work : LineCuts lineFirst lineLast faces}
    (ordered : LineCuts.Ordered leftFace leftCut leftWork rightFace rightCut rightWork work) :
    ordered.rightEntry.index = ordered.rightIndex := by
  induction ordered with
  | here => rfl
  | later _ _ _ ih => exact congrArg Nat.succ ih

/-- Recover the original occurrence order from two retained indexed entry paths.

The strict index comparison excludes a repeated selection of the same
occurrence. Both paths and their original cached work remain unchanged.
-/
@[expose] def LineCuts.Ordered.ofEntries {lineFirst lineLast : Canonical}
    {leftFace rightFace : CoordinateTriangle}
    {leftCut : AffineCut.Cut lineFirst lineLast leftFace}
    {leftWork : {value : Σ leaves, Refinement leftFace leaves // value = cutFace leftCut}}
    {rightCut : AffineCut.Cut lineFirst lineLast rightFace}
    {rightWork : {value : Σ leaves, Refinement rightFace leaves // value = cutFace rightCut}}
    {faces : List CoordinateTriangle} (work : LineCuts lineFirst lineLast faces)
    (left : LineCuts.Entry leftFace leftCut leftWork work)
    (right : LineCuts.Entry rightFace rightCut rightWork work) (earlier : left.index < right.index) :
    LineCuts.Ordered leftFace leftCut leftWork rightFace rightCut rightWork work :=
  match (generalizing := true) left with
  | .here tail =>
    match (generalizing := true) right with
    | .here _ => (Nat.lt_irrefl 0 earlier).elim
    | .later _ _ right => .here tail right
  | .later otherCut otherWork left =>
    match (generalizing := true) right with
    | .here _ => (Nat.not_lt_zero _ earlier).elim
    | .later _ _ right =>
        .later otherCut otherWork (LineCuts.Ordered.ofEntries _ left right (Nat.lt_of_succ_lt_succ earlier))
termination_by structural left

/-- The recovered order retains both original entry positions. -/
theorem LineCuts.Ordered.ofEntries_indices {lineFirst lineLast : Canonical}
    {leftFace rightFace : CoordinateTriangle}
    {leftCut : AffineCut.Cut lineFirst lineLast leftFace}
    {leftWork : {value : Σ leaves, Refinement leftFace leaves // value = cutFace leftCut}}
    {rightCut : AffineCut.Cut lineFirst lineLast rightFace}
    {rightWork : {value : Σ leaves, Refinement rightFace leaves // value = cutFace rightCut}}
    {faces : List CoordinateTriangle} {work : LineCuts lineFirst lineLast faces}
    (left : LineCuts.Entry leftFace leftCut leftWork work) :
    ∀ (right : LineCuts.Entry rightFace rightCut rightWork work) (earlier : left.index < right.index),
      (LineCuts.Ordered.ofEntries work left right earlier).leftIndex = left.index ∧
        (LineCuts.Ordered.ofEntries work left right earlier).rightIndex = right.index := by
  induction left with
  | here tail =>
      intro right earlier
      cases right with
      | here => exact (Nat.lt_irrefl 0 earlier).elim
      | later _ _ right => exact ⟨rfl, rfl⟩
  | later otherCut otherWork left ih =>
      intro right earlier
      cases right with
      | here => exact (Nat.not_lt_zero _ earlier).elim
      | later _ _ right =>
          have retained := ih right (Nat.lt_of_succ_lt_succ earlier)
          exact ⟨congrArg Nat.succ retained.1, congrArg Nat.succ retained.2⟩

/-- Select the retained cut at an explicit original prefix and face occurrence.

The recursion follows the same input traversal and preserves the cached cut
and local work for the literal occurrence after the supplied prefix.
-/
@[expose] def LineCuts.selectSplit {first last : Canonical} (before : List CoordinateTriangle)
    (face : CoordinateTriangle) (after : List CoordinateTriangle)
    (work : LineCuts first last (before ++ face :: after)) :
    Σ (cut : AffineCut.Cut first last face)
      (localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}),
      LineCuts.Entry face cut localWork work :=
  match before, work with
  | [], .cons cut localWork tail => ⟨cut, localWork, .here tail⟩
  | _ :: before, .cons cut localWork tail =>
      let selected := LineCuts.selectSplit before face after tail
      ⟨selected.1, selected.2.1, .later cut localWork selected.2.2⟩
termination_by structural before

/-- The selected cut entry retains the literal original prefix length as its index. -/
theorem LineCuts.selectSplit_index {first last : Canonical} (before : List CoordinateTriangle)
    (face : CoordinateTriangle) (after : List CoordinateTriangle)
    (work : LineCuts first last (before ++ face :: after)) :
    (LineCuts.selectSplit before face after work).2.2.index = before.length := by
  induction before with
  | nil =>
      cases work with
      | cons cut localWork tail => rfl
  | cons head before ih =>
      cases work with
      | cons cut localWork tail =>
          change Nat.succ (LineCuts.selectSplit before face after tail).2.2.index = Nat.succ before.length
          exact congrArg Nat.succ (ih tail)

/-- Select the actual stored cut of a displayed original directed-edge occurrence.

The source edge retains its face, prefix and suffix. Selection follows that
same occurrence and does not search for an equal coordinate face.
-/
@[expose] def LineCuts.selectEdge {lineFirst lineLast first last : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts lineFirst lineLast faces) (edge : EdgeLocation first last faces) :
    Σ (cut : AffineCut.Cut lineFirst lineLast edge.face)
      (localWork : {value : Σ leaves, Refinement edge.face leaves // value = cutFace cut}),
      LineCuts.Entry edge.face cut localWork work := by
  cases edge with
  | mk before face after split opposite cycle =>
      cases split
      exact LineCuts.selectSplit before face after work

/-- The selected cut retains the source directed edge's exact face occurrence index. -/
theorem LineCuts.selectEdge_index {lineFirst lineLast first last : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts lineFirst lineLast faces) (edge : EdgeLocation first last faces) :
    (work.selectEdge edge).2.2.index = edge.before.length := by
  cases edge with
  | mk before face after split opposite cycle =>
      cases split
      exact LineCuts.selectSplit_index before face after work

/-- Select the whole output of a trace whose directed endpoints coincide. -/
@[expose] def CutEdgeTrace.loopEdge {lineFirst lineLast vertex : Canonical} {faces : List CoordinateTriangle}
    (trace : CutEdgeTrace lineFirst lineLast vertex vertex faces) : EdgeLocation vertex vertex faces := by
  cases trace with
  | whole edge _ _ _ => exact edge
  | split _ _ _ distinct _ _ => exact (distinct rfl).elim

/-- A coincident-endpoint trace has exactly its retained whole face occurrence. -/
theorem CutEdgeTrace.loopEdge_faceIndices {lineFirst lineLast vertex : Canonical}
    {faces : List CoordinateTriangle} (trace : CutEdgeTrace lineFirst lineLast vertex vertex faces) :
    trace.faceIndices = [trace.loopEdge.faceIndex] := by
  cases trace with
  | whole => rfl
  | split _ _ _ distinct _ _ => exact (distinct rfl).elim

/-- A coincident-endpoint trace has exactly one whole directed endpoint reading. -/
theorem CutEdgeTrace.loopEdge_coordinates {lineFirst lineLast vertex : Canonical}
    {faces : List CoordinateTriangle} (trace : CutEdgeTrace lineFirst lineLast vertex vertex faces) :
    trace.coordinates = [(vertex, vertex)] := by
  cases trace with
  | whole => rfl
  | split _ _ _ distinct _ _ => exact (distinct rfl).elim

set_option genInjectivity false in
/-- A retained cut and resulting whole loop for one original coincident-endpoint edge. -/
structure LineCuts.LoopStep {lineFirst lineLast vertex : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts lineFirst lineLast faces) (loop : EdgeLocation vertex vertex faces) where
  /-- The cached affine cut for the loop's face. -/
  cut : AffineCut.Cut lineFirst lineLast loop.face
  /-- The local refinement work for that cached cut. -/
  localWork : {value : Σ leaves, Refinement loop.face leaves // value = cutFace cut}
  /-- The retained line-cut entry selecting the loop's face occurrence. -/
  entry : LineCuts.Entry loop.face cut localWork work
  /-- The resulting whole coincident-endpoint edge occurrence after the cut. -/
  result : EdgeLocation vertex vertex work.leaves

/-- Carry an actual coincident-endpoint edge through the same retained line cut.

The selected original cut and its local work are retained. An impossible split
branch would require different line readings at the identical endpoint, so
the returned edge is the original trace's actual whole child occurrence.
-/
@[expose] def LineCuts.transportLoop {lineFirst lineLast vertex : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts lineFirst lineLast faces) (loop : EdgeLocation vertex vertex faces) :
    work.LoopStep loop := by
  let selected := work.selectEdge loop
  let trace := selected.2.2.traceEdge loop.cycle
  exact ⟨selected.1, selected.2.1, selected.2.2, trace.loopEdge⟩

/-- Loop transport selects the literal original face occurrence, even when face values repeat. -/
theorem LineCuts.transportLoop_index {lineFirst lineLast vertex : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts lineFirst lineLast faces) (loop : EdgeLocation vertex vertex faces) :
    (work.transportLoop loop).entry.index = loop.before.length :=
  work.selectEdge_index loop

set_option genInjectivity false in
/-- The cached occurrence-by-occurrence transport of one loop through a line sequence.

Each stage keeps its original loop, the exact selected cut and local work,
and the produced loop passed to the next retained line-cut stage.
-/
inductive LineSequence.LoopTransport (vertex : Canonical) :
    {lines : List (Canonical × Canonical)} → {faces : List CoordinateTriangle} →
      (work : LineSequence lines faces) → EdgeLocation vertex vertex faces → Type where
  /-- No remaining line retains the same original loop occurrence. -/
  | nil {faces : List CoordinateTriangle} (loop : EdgeLocation vertex vertex faces) :
      LoopTransport vertex .nil loop
  /-- Use the retained loop step before continuing through the same remaining sequence. -/
  | cons {first last : Canonical} {lines : List (Canonical × Canonical)} {faces : List CoordinateTriangle}
      (work : LineCuts first last faces) {tail : LineSequence lines work.leaves}
      (loop : EdgeLocation vertex vertex faces)
      (step : {value : work.LoopStep loop // value = work.transportLoop loop})
      (remaining : LoopTransport vertex tail step.val.result) :
      LoopTransport vertex (.cons work tail) loop

constructive_injectivity LineSequence.LoopTransport

/-- Execute and retain every original loop transport along a finite cut sequence. -/
def LineSequence.transportLoop {vertex : Canonical} {lines : List (Canonical × Canonical)}
    {faces : List CoordinateTriangle} (work : LineSequence lines faces) (loop : EdgeLocation vertex vertex faces) :
    LineSequence.LoopTransport vertex work loop :=
  match work with
  | .nil => .nil loop
  | .cons cut tail =>
      let step := cut.transportLoop loop
      .cons cut loop ⟨step, rfl⟩ (tail.transportLoop step.result)
termination_by structural work

/-- Read the final loop occurrence from the same retained transport sequence. -/
def LineSequence.LoopTransport.result {vertex : Canonical} {lines : List (Canonical × Canonical)}
    {faces : List CoordinateTriangle} {work : LineSequence lines faces} {loop : EdgeLocation vertex vertex faces}
    (transport : LineSequence.LoopTransport vertex work loop) : EdgeLocation vertex vertex work.leaves :=
  match transport with
  | .nil loop => loop
  | .cons _ _ _ remaining => remaining.result

/-- Select two explicitly decomposed original occurrences from the same cut traversal.

Both cached cuts are selected in their literal input order, including when
face coordinates or intervening face values coincide.
-/
@[expose] def LineCuts.selectPairSplit {first last : Canonical} (before between after : List CoordinateTriangle)
    (leftFace rightFace : CoordinateTriangle)
    (work : LineCuts first last (before ++ leftFace :: (between ++ rightFace :: after))) :
    Σ (leftCut : AffineCut.Cut first last leftFace)
      (leftWork : {value : Σ leaves, Refinement leftFace leaves // value = cutFace leftCut})
      (rightCut : AffineCut.Cut first last rightFace)
      (rightWork : {value : Σ leaves, Refinement rightFace leaves // value = cutFace rightCut}),
      LineCuts.Ordered leftFace leftCut leftWork rightFace rightCut rightWork work :=
  match before, work with
  | [], .cons leftCut leftWork tail =>
      let right := LineCuts.selectSplit between rightFace after tail
      ⟨leftCut, leftWork, right.1, right.2.1, .here tail right.2.2⟩
  | _ :: before, .cons cut localWork tail =>
      let selected := LineCuts.selectPairSplit before between after leftFace rightFace tail
      ⟨selected.1, selected.2.1, selected.2.2.1, selected.2.2.2.1,
        .later cut localWork selected.2.2.2.2⟩
termination_by structural before

/-- Both selected entries retain their literal original prefix and intervening positions. -/
theorem LineCuts.selectPairSplit_indices {first last : Canonical} (before between after : List CoordinateTriangle)
    (leftFace rightFace : CoordinateTriangle)
    (work : LineCuts first last (before ++ leftFace :: (between ++ rightFace :: after))) :
    let selected := LineCuts.selectPairSplit before between after leftFace rightFace work
    selected.2.2.2.2.leftIndex = before.length ∧
      selected.2.2.2.2.rightIndex = before.length + (between.length + 1) := by
  induction before with
  | nil =>
      cases work with
      | cons cut localWork tail =>
          change 0 = 0 ∧ Nat.succ (LineCuts.selectSplit between rightFace after tail).2.2.index =
            0 + (between.length + 1)
          rw [Nat.zero_add, Nat.add_comm between.length 1, Nat.one_add]
          exact ⟨rfl, congrArg Nat.succ (LineCuts.selectSplit_index between rightFace after tail)⟩
  | cons head before ih =>
      cases work with
      | cons cut localWork tail =>
          change Nat.succ (LineCuts.selectPairSplit before between after leftFace rightFace tail).2.2.2.2.leftIndex =
              Nat.succ before.length ∧
            Nat.succ (LineCuts.selectPairSplit before between after leftFace rightFace tail).2.2.2.2.rightIndex =
              Nat.succ before.length + (between.length + 1)
          rw [Nat.succ_add]
          have retained := ih tail
          exact ⟨congrArg Nat.succ retained.1, congrArg Nat.succ retained.2⟩

/-- Locate the two retained cut entries of an actual ordered opposite-edge pair.

The original pair supplies its own prefix, intervening list and suffix. Both
selected entries use the same source face occurrences and the same stored cuts.
-/
@[expose] def LineCuts.selectEdgePair {lineFirst lineLast first last : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts lineFirst lineLast faces) (pair : EdgePair first last faces) :
    Σ (leftCut : AffineCut.Cut lineFirst lineLast pair.left.face)
      (leftWork : {value : Σ leaves, Refinement pair.left.face leaves // value = cutFace leftCut})
      (rightCut : AffineCut.Cut lineFirst lineLast pair.right.face)
      (rightWork : {value : Σ leaves, Refinement pair.right.face leaves // value = cutFace rightCut}),
      LineCuts.Ordered pair.left.face leftCut leftWork pair.right.face rightCut rightWork work := by
  cases pair with
  | mk left right =>
    cases left with
    | mk before leftFace leftAfter leftSplit leftOpposite leftCycle =>
      cases right with
      | mk between rightFace after rightSplit rightOpposite rightCycle =>
        cases leftSplit
        cases rightSplit
        exact LineCuts.selectPairSplit before between after leftFace rightFace work

/-- Selecting an original pair retains the exact two positions of its displayed occurrences. -/
theorem LineCuts.selectEdgePair_indices {lineFirst lineLast first last : Canonical}
    {faces : List CoordinateTriangle} (work : LineCuts lineFirst lineLast faces)
    (pair : EdgePair first last faces) :
    let selected := work.selectEdgePair pair
    selected.2.2.2.2.leftIndex = pair.left.before.length ∧
      selected.2.2.2.2.rightIndex = pair.left.before.length + (pair.right.before.length + 1) := by
  cases pair with
  | mk left right =>
    cases left with
    | mk before leftFace leftAfter leftSplit leftOpposite leftCycle =>
      cases right with
      | mk between rightFace after rightSplit rightOpposite rightCycle =>
        cases leftSplit
        cases rightSplit
        exact LineCuts.selectPairSplit_indices before between after leftFace rightFace work

/-- Recover two ordered cached entries at the supplied distinct original indices.

Both entries are selected from the same retained traversal; their original
face, cut, local work and position remain those of the corresponding selection.
-/
@[expose] def LineCuts.selectOrdered {first last : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts first last faces) (leftIndex rightIndex : Fin faces.length)
    (earlier : leftIndex.val < rightIndex.val) :
    let left := work.select leftIndex
    let right := work.select rightIndex
    LineCuts.Ordered left.face left.cut left.localWork right.face right.cut right.localWork work := by
  let left := work.select leftIndex
  let right := work.select rightIndex
  have order : left.entry.index < right.entry.index := by
    rw [left.index_eq, right.index_eq]
    exact earlier
  exact LineCuts.Ordered.ofEntries work left.entry right.entry order

/-- The selected ordered pair retains the two supplied original index values. -/
theorem LineCuts.selectOrdered_indices {first last : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts first last faces) (leftIndex rightIndex : Fin faces.length)
    (earlier : leftIndex.val < rightIndex.val) :
    (work.selectOrdered leftIndex rightIndex earlier).leftIndex = leftIndex.val ∧
      (work.selectOrdered leftIndex rightIndex earlier).rightIndex = rightIndex.val := by
  let left := work.select leftIndex
  let right := work.select rightIndex
  have order : left.entry.index < right.entry.index := by
    rw [left.index_eq, right.index_eq]
    exact earlier
  have retained := LineCuts.Ordered.ofEntries_indices left.entry right.entry order
  exact ⟨retained.1.trans left.index_eq, retained.2.trans right.index_eq⟩

/-- Lift opposite edges from two selected cached entries to the whole ordered cut output.

The result keeps the earlier and later original occurrences distinct, along
with every preceding, intervening and following cached leaf occurrence.
-/
@[expose] def LineCuts.Ordered.liftPair {lineFirst lineLast first last : Canonical}
    {leftFace rightFace : CoordinateTriangle}
    {leftCut : AffineCut.Cut lineFirst lineLast leftFace}
    {leftWork : {value : Σ leaves, Refinement leftFace leaves // value = cutFace leftCut}}
    {rightCut : AffineCut.Cut lineFirst lineLast rightFace}
    {rightWork : {value : Σ leaves, Refinement rightFace leaves // value = cutFace rightCut}}
    {faces : List CoordinateTriangle} {work : LineCuts lineFirst lineLast faces}
    (ordered : LineCuts.Ordered leftFace leftCut leftWork rightFace rightCut rightWork work)
    (left : EdgeLocation last first leftWork.val.1) (right : EdgeLocation first last rightWork.val.1) :
    EdgePair first last work.leaves :=
  match ordered with
  | .here _ entry => left.pairAfter (entry.liftEdge right)
  | .later _ otherWork tail => (tail.liftPair left right).prepend otherWork.val.1

/-- The lifted pair retains both selected local faces and both original opposite coordinates. -/
theorem LineCuts.Ordered.liftPair_same {lineFirst lineLast first last : Canonical}
    {leftFace rightFace : CoordinateTriangle}
    {leftCut : AffineCut.Cut lineFirst lineLast leftFace}
    {leftWork : {value : Σ leaves, Refinement leftFace leaves // value = cutFace leftCut}}
    {rightCut : AffineCut.Cut lineFirst lineLast rightFace}
    {rightWork : {value : Σ leaves, Refinement rightFace leaves // value = cutFace rightCut}}
    {faces : List CoordinateTriangle} {work : LineCuts lineFirst lineLast faces}
    (ordered : LineCuts.Ordered leftFace leftCut leftWork rightFace rightCut rightWork work)
    (left : EdgeLocation last first leftWork.val.1) (right : EdgeLocation first last rightWork.val.1) :
    (ordered.liftPair left right).left.face = left.face ∧
      (ordered.liftPair left right).left.opposite = left.opposite ∧
      (ordered.liftPair left right).right.face = right.face ∧
      (ordered.liftPair left right).right.opposite = right.opposite := by
  induction ordered with
  | here _ entry => exact ⟨rfl, rfl, (entry.liftEdge_same right).1, (entry.liftEdge_same right).2⟩
  | later _ _ _ ih => exact ih

/-- Both occurrences in an ordered two-entry pair retain their exact lifted face positions. -/
theorem LineCuts.Ordered.liftPair_faceIndices {lineFirst lineLast first last : Canonical}
    {leftFace rightFace : CoordinateTriangle}
    {leftCut : AffineCut.Cut lineFirst lineLast leftFace}
    {leftWork : {value : Σ leaves, Refinement leftFace leaves // value = cutFace leftCut}}
    {rightCut : AffineCut.Cut lineFirst lineLast rightFace}
    {rightWork : {value : Σ leaves, Refinement rightFace leaves // value = cutFace rightCut}}
    {faces : List CoordinateTriangle} {work : LineCuts lineFirst lineLast faces}
    (ordered : LineCuts.Ordered leftFace leftCut leftWork rightFace rightCut rightWork work)
    (left : EdgeLocation last first leftWork.val.1) (right : EdgeLocation first last rightWork.val.1) :
    (ordered.liftPair left right).left.faceIndex = (ordered.leftEntry.liftEdge left).faceIndex ∧
      (ordered.liftPair left right).rightFaceIndex = (ordered.rightEntry.liftEdge right).faceIndex := by
  induction ordered with
  | here tail rightEntry =>
      constructor
      · rfl
      · apply Fin.ext
        have lengths : leftWork.val.1.length = left.before.length + (left.after.length + 1) := by
          calc
            _ = (left.before ++ left.face :: left.after).length := congrArg List.length left.split_eq
            _ = _ := by rw [Append.length_append]; rfl
        change left.before.length + ((left.after ++ (rightEntry.liftEdge right).before).length + 1) =
          (leftWork.val.1 ++ (rightEntry.liftEdge right).before).length
        rw [Append.length_append, Append.length_append, lengths]
        calc
          left.before.length + ((left.after.length + (rightEntry.liftEdge right).before.length) + 1) =
              left.before.length + (left.after.length + ((rightEntry.liftEdge right).before.length + 1)) :=
            congrArg (fun value => left.before.length + value)
              (Nat.add_assoc left.after.length (rightEntry.liftEdge right).before.length 1)
          _ = left.before.length + (left.after.length + (1 + (rightEntry.liftEdge right).before.length)) :=
            congrArg (fun value => left.before.length + (left.after.length + value))
              (Nat.add_comm (rightEntry.liftEdge right).before.length 1)
          _ = left.before.length + ((left.after.length + 1) + (rightEntry.liftEdge right).before.length) :=
            congrArg (fun value => left.before.length + value)
              (Nat.add_assoc left.after.length 1 (rightEntry.liftEdge right).before.length).symm
          _ = (left.before.length + (left.after.length + 1)) + (rightEntry.liftEdge right).before.length :=
            (Nat.add_assoc left.before.length (left.after.length + 1) (rightEntry.liftEdge right).before.length).symm
  | later _ otherWork earlier ih =>
      constructor
      · apply Fin.ext
        change (otherWork.val.1 ++ (earlier.liftPair left right).left.before).length =
          (otherWork.val.1 ++ (earlier.leftEntry.liftEdge left).before).length
        rw [Append.length_append, Append.length_append]
        exact congrArg (fun index => otherWork.val.1.length + index) (congrArg Fin.val ih.1)
      · apply Fin.ext
        change (otherWork.val.1 ++ (earlier.liftPair left right).left.before).length +
            ((earlier.liftPair left right).right.before.length + 1) =
          (otherWork.val.1 ++ (earlier.rightEntry.liftEdge right).before).length
        rw [Append.length_append, Append.length_append, Nat.add_assoc]
        exact congrArg (fun index => otherWork.val.1.length + index) (congrArg Fin.val ih.2)

/-- Whole-cut sides and the actual ordered pair lift retain the same indexed occurrences.

The two input sides have opposite coordinate readings. The result identifies
both face positions of the ordered pair used by pair transport with the
corresponding indexed side descendants, without distinguishing equal faces
or discarding coincident endpoints.
-/
theorem LineCuts.Ordered.wholeSides_liftPair {lineFirst lineLast a b leftOpposite rightOpposite : Canonical}
    {leftFace rightFace : CoordinateTriangle}
    {leftCut : AffineCut.Cut lineFirst lineLast leftFace}
    {leftWork : {value : Σ leaves, Refinement leftFace leaves // value = cutFace leftCut}}
    {rightCut : AffineCut.Cut lineFirst lineLast rightFace}
    {rightWork : {value : Σ leaves, Refinement rightFace leaves // value = cutFace rightCut}}
    {faces : List CoordinateTriangle} {work : LineCuts lineFirst lineLast faces}
    (ordered : LineCuts.Ordered leftFace leftCut leftWork rightFace rightCut rightWork work)
    (leftWhole : (cutFace leftCut).1 = [leftFace]) (rightWhole : (cutFace rightCut).1 = [rightFace])
    (leftSide rightSide : Fin 3) (leftCycle : CyclicFace leftFace a b leftOpposite)
    (rightCycle : CyclicFace rightFace b a rightOpposite)
    (leftCoordinates : coordinateSide leftFace leftSide = (a, b))
    (rightCoordinates : coordinateSide rightFace rightSide = (b, a)) :
    let pair := ordered.liftPair (cutWholeEdge (localWork := leftWork) leftWhole leftCycle)
      (cutWholeEdge (localWork := rightWork) rightWhole rightCycle)
    let leftSource := ordered.leftEntry.wholeSideSource leftWhole leftSide
    let rightSource := ordered.rightEntry.wholeSideSource rightWhole rightSide
    pair.left.faceIndex = leftSource.source ∧ pair.rightFaceIndex = rightSource.source ∧
      sourceCoordinates work.leaves leftSource = (a, b) ∧ sourceCoordinates work.leaves rightSource = (b, a) := by
  let leftEdge := cutWholeEdge (localWork := leftWork) leftWhole leftCycle
  let rightEdge := cutWholeEdge (localWork := rightWork) rightWhole rightCycle
  have indices := ordered.liftPair_faceIndices leftEdge rightEdge
  exact ⟨indices.1.trans (ordered.leftEntry.wholeSideSource_faceIndex leftWhole leftSide leftCycle).symm,
    indices.2.trans (ordered.rightEntry.wholeSideSource_faceIndex rightWhole rightSide rightCycle).symm,
    (ordered.leftEntry.wholeSideSource_coordinates leftWhole leftSide).trans leftCoordinates,
    (ordered.rightEntry.wholeSideSource_coordinates rightWhole rightSide).trans rightCoordinates⟩

/-- Classify a directed edge in the local leaves using the retained indexed side branch.

The supplied side trace uses its original cut, cached local work and branch;
it does not select a new cut.
-/
@[expose] def LineCuts.Entry.SideTrace.localTrace {lineFirst lineLast a b opposite : Canonical}
    {face : CoordinateTriangle}
    {cut : AffineCut.Cut lineFirst lineLast face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts lineFirst lineLast faces}
    {entry : LineCuts.Entry face cut localWork work} {side : Fin 3} (trace : entry.SideTrace side)
    (cycle : CyclicFace face a b opposite) : CutEdgeTrace lineFirst lineLast a b localWork.val.1 :=
  trace.traceLocal cycle

/-- Classify an original edge in the actual local cut leaves. -/
@[expose] def LineCuts.Entry.localTrace {lineFirst lineLast a b opposite : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut lineFirst lineLast face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts lineFirst lineLast faces}
    (entry : LineCuts.Entry face cut localWork work) (cycle : CyclicFace face a b opposite) :
    CutEdgeTrace lineFirst lineLast a b localWork.val.1 :=
  (entry.sideTrace 0).localTrace cycle

/-- Reindexing equal endpoints commutes with the same retained local edge trace. -/
theorem LineCuts.Entry.localTrace_reindex {lineFirst lineLast opposite : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut lineFirst lineLast face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts lineFirst lineLast faces}
    (entry : LineCuts.Entry face cut localWork work) {old new : Canonical × Canonical}
    (same : old = new) (cycle : CyclicFace face old.1 old.2 opposite) :
    Eq.mp (congrArg (fun ends : Canonical × Canonical =>
      CutEdgeTrace lineFirst lineLast ends.1 ends.2 localWork.val.1) same) (entry.localTrace cycle) =
      entry.localTrace (Eq.mp (congrArg (fun ends : Canonical × Canonical =>
        CyclicFace face ends.1 ends.2 opposite) same) cycle) := by
  cases same
  rfl

/-- All indexed sides of the selected entry reuse its same coordinate branch work. -/
theorem LineCuts.Entry.sideTrace_localTrace {lineFirst lineLast a b opposite : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut lineFirst lineLast face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts lineFirst lineLast faces}
    (entry : LineCuts.Entry face cut localWork work) (side : Fin 3) (cycle : CyclicFace face a b opposite) :
    (entry.sideTrace side).localTrace cycle = entry.localTrace cycle := by
  unfold LineCuts.Entry.localTrace LineCuts.Entry.sideTrace
  generalize branch : entry.sideBranch = retained
  cases retained <;> rfl

/-- The actual local trace used by pair transport retains the indexed side descendants.

The selected entry lifts each local edge position through the original cut
traversal. The resulting ordered positions are those of the same indexed
side descendants, including both children at a coincident endpoint.
-/
theorem LineCuts.Entry.localTrace_sideSources {lineFirst lineLast : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut lineFirst lineLast face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts lineFirst lineLast faces}
    (entry : LineCuts.Entry face cut localWork work) (side : Fin 3) :
    (entry.localTrace (CyclicFace.coordinateSide face side)).faceIndices.map
        (fun index => (entry.liftLeaf index).val) =
      (entry.sideSources side).map (fun item => item.val.source) := by
  have positions := entry.liftTrace_faceIndices (entry.localTrace (CyclicFace.coordinateSide face side))
  exact positions.symm.trans (entry.traceEdge_sideSources side)

/-- An actual cyclic edge trace retains the descendants of its matching indexed original side.

The endpoint equality identifies the given side of the same original face;
the cyclic witness determines its opposite coordinate, including repeated
coordinates. No search for a matching side or neighboring face is used.
-/
theorem LineCuts.Entry.localTrace_sideSources_of_cycle {lineFirst lineLast a b opposite : Canonical}
    {face : CoordinateTriangle} {cut : AffineCut.Cut lineFirst lineLast face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts lineFirst lineLast faces}
    (entry : LineCuts.Entry face cut localWork work) (side : Fin 3) (cycle : CyclicFace face a b opposite)
    (coordinates : coordinateSide face side = (a, b)) :
    (entry.localTrace cycle).faceIndices.map (fun index => (entry.liftLeaf index).val) =
      (entry.sideSources side).map (fun item => item.val.source) := by
  let canonical := CyclicFace.coordinateSide face side
  let transported : CyclicFace face a b (coordinateOpposite face side) :=
    Eq.mp (congrArg (fun ends : Canonical × Canonical =>
      CyclicFace face ends.1 ends.2 (coordinateOpposite face side)) coordinates) canonical
  have sameOpposite := cycle.opposite_unique transported
  have transport := entry.localTrace_reindex coordinates canonical
  have indices := (congrArg CutEdgeTrace.faceIndices transport).symm.trans
    (CutEdgeTrace.faceIndices_reindex coordinates (entry.localTrace canonical))
  have sameTrace : (entry.localTrace cycle).faceIndices = (entry.localTrace transported).faceIndices := by
    cases sameOpposite
    rfl
  exact (congrArg (fun values => values.map (fun index => (entry.liftLeaf index).val))
    (sameTrace.trans indices)).trans (entry.localTrace_sideSources side)

/-- The local trace follows the indexed side selected at the same original entry. -/
theorem LineCuts.Entry.localTrace_indexedSide {lineFirst lineLast a b opposite : Canonical}
    {face : CoordinateTriangle} {cut : AffineCut.Cut lineFirst lineLast face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts lineFirst lineLast faces}
    (entry : LineCuts.Entry face cut localWork work) (side : IndexedSide faces)
    (same : entry.index = side.val.source.val) (cycle : CyclicFace face a b opposite)
    (reading : sourceCoordinates faces side.val = (a, b)) :
    (entry.localTrace cycle).faceIndices.map (fun index => (entry.liftLeaf index).val) =
      (entry.sideSources side.val.first).map (fun item => item.val.source) :=
  entry.localTrace_sideSources_of_cycle side.val.first cycle ((entry.indexedSide_coordinates side same).trans reading)

/-- The actual local trace reads the original directed coordinates of its indexed side descendants. -/
theorem LineCuts.Entry.localTrace_sideCoordinates {lineFirst lineLast : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut lineFirst lineLast face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts lineFirst lineLast faces}
    (entry : LineCuts.Entry face cut localWork work) (side : Fin 3) :
    (entry.localTrace (CyclicFace.coordinateSide face side)).coordinates =
      (entry.sideSources side).map (fun item => sourceCoordinates work.leaves item.val) := by
  have coordinates := entry.liftTrace_coordinates (entry.localTrace (CyclicFace.coordinateSide face side))
  exact coordinates.symm.trans (entry.traceEdge_sideCoordinates side)

/-- A cyclic local edge trace reads the coordinates of its matching original indexed side descendants. -/
theorem LineCuts.Entry.localTrace_sideCoordinates_of_cycle {lineFirst lineLast a b opposite : Canonical}
    {face : CoordinateTriangle} {cut : AffineCut.Cut lineFirst lineLast face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts lineFirst lineLast faces}
    (entry : LineCuts.Entry face cut localWork work) (side : Fin 3) (cycle : CyclicFace face a b opposite)
    (coordinates : coordinateSide face side = (a, b)) :
    (entry.localTrace cycle).coordinates =
      (entry.sideSources side).map (fun item => sourceCoordinates work.leaves item.val) := by
  let canonical := CyclicFace.coordinateSide face side
  let transported : CyclicFace face a b (coordinateOpposite face side) :=
    Eq.mp (congrArg (fun ends : Canonical × Canonical =>
      CyclicFace face ends.1 ends.2 (coordinateOpposite face side)) coordinates) canonical
  have sameOpposite := cycle.opposite_unique transported
  have transport := entry.localTrace_reindex coordinates canonical
  have readings := (congrArg CutEdgeTrace.coordinates transport).symm.trans
    (CutEdgeTrace.coordinates_reindex coordinates (entry.localTrace canonical))
  have sameTrace : (entry.localTrace cycle).coordinates = (entry.localTrace transported).coordinates := by
    cases sameOpposite
    rfl
  exact (sameTrace.trans readings).trans (entry.localTrace_sideCoordinates side)

/-- A selected indexed original side and its cyclic local trace retain the same child coordinates. -/
theorem LineCuts.Entry.localTrace_indexedSide_coordinates {lineFirst lineLast a b opposite : Canonical}
    {face : CoordinateTriangle} {cut : AffineCut.Cut lineFirst lineLast face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts lineFirst lineLast faces}
    (entry : LineCuts.Entry face cut localWork work) (side : IndexedSide faces)
    (same : entry.index = side.val.source.val) (cycle : CyclicFace face a b opposite)
    (reading : sourceCoordinates faces side.val = (a, b)) :
    (entry.localTrace cycle).coordinates =
      (entry.sideSources side.val.first).map (fun item => sourceCoordinates work.leaves item.val) :=
  entry.localTrace_sideCoordinates_of_cycle side.val.first cycle
    ((entry.indexedSide_coordinates side same).trans reading)

set_option genInjectivity false in
/-- The actual result of pairing two oppositely directed original cut-edge traces.

Both split and whole results retain the selected ordered leaf occurrences.
Mixed cases keep both complete local traces as unresolved work; no impossibility
or endpoint condition is asserted merely from their classifications.
-/
inductive CutEdgePairing (lineFirst lineLast a b : Canonical)
    (leftFaces rightFaces leaves : List CoordinateTriangle) where
  /-- Both original edges remain whole and have actual opposite occurrences. -/
  | whole (pair : EdgePair b a leaves)
  /-- Both original edges split at the same line point and retain both opposite pairs. -/
  | split (middle : Canonical)
      (leftPosition : DiagonalCrossing.SegmentPosition middle a b)
      (rightPosition : DiagonalCrossing.SegmentPosition middle b a)
      (onLine : AffineCut.level lineFirst lineLast middle = 0)
      (distinct : AffineCut.level lineFirst lineLast a ≠ AffineCut.level lineFirst lineLast b)
      (firstPair : EdgePair middle a leaves) (lastPair : EdgePair b middle leaves)
  /-- The earlier edge is split while the later edge remains whole. -/
  | leftSplit (middle : Canonical) (position : DiagonalCrossing.SegmentPosition middle a b)
      (onLine : AffineCut.level lineFirst lineLast middle = 0)
      (distinct : AffineCut.level lineFirst lineLast a ≠ AffineCut.level lineFirst lineLast b)
      (firstEdge : EdgeLocation a middle leftFaces) (lastEdge : EdgeLocation middle b leftFaces)
      (rightEdge : EdgeLocation b a rightFaces) (side : Bool)
      (rightFirstHalf : 0 ≤ AffineCut.reading side lineFirst lineLast b)
      (rightLastHalf : 0 ≤ AffineCut.reading side lineFirst lineLast a)
  /-- The earlier edge remains whole while the later edge is split. -/
  | rightSplit (leftEdge : EdgeLocation a b leftFaces) (side : Bool)
      (leftFirstHalf : 0 ≤ AffineCut.reading side lineFirst lineLast a)
      (leftLastHalf : 0 ≤ AffineCut.reading side lineFirst lineLast b) (middle : Canonical)
      (position : DiagonalCrossing.SegmentPosition middle b a)
      (onLine : AffineCut.level lineFirst lineLast middle = 0)
      (distinct : AffineCut.level lineFirst lineLast b ≠ AffineCut.level lineFirst lineLast a)
      (firstEdge : EdgeLocation b middle rightFaces) (lastEdge : EdgeLocation middle a rightFaces)

constructive_injectivity CutEdgePairing

/-- Pair two supplied local traces from the same ordered pair of retained cut entries.

Whole and split cases retain their actual local edges, and mixed cases retain
both traces for endpoint completion. The original ordered entries supply every
lift and no face or cut is searched again.
-/
@[expose] def LineCuts.Ordered.pairLocalTraces {lineFirst lineLast a b : Canonical}
    {leftFace rightFace : CoordinateTriangle}
    {leftCut : AffineCut.Cut lineFirst lineLast leftFace}
    {leftWork : {value : Σ leaves, Refinement leftFace leaves // value = cutFace leftCut}}
    {rightCut : AffineCut.Cut lineFirst lineLast rightFace}
    {rightWork : {value : Σ leaves, Refinement rightFace leaves // value = cutFace rightCut}}
    {faces : List CoordinateTriangle} {work : LineCuts lineFirst lineLast faces}
    (ordered : LineCuts.Ordered leftFace leftCut leftWork rightFace rightCut rightWork work)
    (left : CutEdgeTrace lineFirst lineLast a b leftWork.val.1)
    (right : CutEdgeTrace lineFirst lineLast b a rightWork.val.1) :
    CutEdgePairing lineFirst lineLast a b leftWork.val.1 rightWork.val.1 work.leaves := by
  cases left with
  | whole leftEdge leftSide leftFirstHalf leftLastHalf =>
      cases right with
      | whole rightEdge _ _ _ => exact .whole (ordered.liftPair leftEdge rightEdge)
      | split middle position onLine distinct firstEdge lastEdge =>
          exact .rightSplit leftEdge leftSide leftFirstHalf leftLastHalf middle position onLine distinct
            firstEdge lastEdge
  | split leftMiddle leftPosition leftLine leftDistinct leftFirst leftLast =>
      cases right with
      | whole rightEdge rightSide rightFirstHalf rightLastHalf =>
          exact .leftSplit leftMiddle leftPosition leftLine leftDistinct leftFirst leftLast rightEdge
            rightSide rightFirstHalf rightLastHalf
      | split rightMiddle rightPosition rightLine rightDistinct rightFirst rightLast =>
          have same := leftPosition.unique_on_line_reverse rightPosition leftDistinct leftLine rightLine
          cases same
          exact .split leftMiddle leftPosition rightPosition leftLine leftDistinct
            (ordered.liftPair leftFirst rightLast)
            (ordered.liftPair leftLast rightFirst)

/-- The completed whole or double-split pairs cover two ordered lists of side face positions.

The reverse side is read in its original direction, so the two split pairs
occur in reverse order there. Mixed cases are left for endpoint-loop handling.
-/
@[expose] def CutEdgePairing.PairedSidePositions {lineFirst lineLast a b : Canonical}
    {leftFaces rightFaces leaves : List CoordinateTriangle}
    (pairing : CutEdgePairing lineFirst lineLast a b leftFaces rightFaces leaves)
    (left right : List (Fin leaves.length)) : Prop :=
  match pairing with
  | .whole pair => left = [pair.left.faceIndex] ∧ right = [pair.rightFaceIndex]
  | .split _ _ _ _ _ firstPair lastPair =>
      left = [firstPair.left.faceIndex, lastPair.left.faceIndex] ∧
        right = [lastPair.rightFaceIndex, firstPair.rightFaceIndex]
  | .leftSplit _ _ _ _ _ _ _ _ _ _ => True
  | .rightSplit _ _ _ _ _ _ _ _ _ _ => True

/-- Whole and double-split pairing preserves both local side traces' lifted face positions.

This is a property of the actual ordered pair-lift operation. The two mixed
cases remain explicitly unclassified because they retain an additional loop.
-/
theorem LineCuts.Ordered.pairLocalTraces_sidePositions {lineFirst lineLast a b : Canonical}
    {leftFace rightFace : CoordinateTriangle}
    {leftCut : AffineCut.Cut lineFirst lineLast leftFace}
    {leftWork : {value : Σ leaves, Refinement leftFace leaves // value = cutFace leftCut}}
    {rightCut : AffineCut.Cut lineFirst lineLast rightFace}
    {rightWork : {value : Σ leaves, Refinement rightFace leaves // value = cutFace rightCut}}
    {faces : List CoordinateTriangle} {work : LineCuts lineFirst lineLast faces}
    (ordered : LineCuts.Ordered leftFace leftCut leftWork rightFace rightCut rightWork work)
    (left : CutEdgeTrace lineFirst lineLast a b leftWork.val.1)
    (right : CutEdgeTrace lineFirst lineLast b a rightWork.val.1) :
    (ordered.pairLocalTraces left right).PairedSidePositions
      (left.faceIndices.map (fun index => (ordered.leftEntry.liftLeaf index).val))
      (right.faceIndices.map (fun index => (ordered.rightEntry.liftLeaf index).val)) := by
  cases left with
  | whole leftEdge leftSign leftFirst leftLast =>
      cases right with
      | whole rightEdge rightSign rightFirst rightLast =>
          have indices := ordered.liftPair_faceIndices leftEdge rightEdge
          have leftIndex := indices.1.trans (ordered.leftEntry.liftEdge_faceIndex leftEdge)
          have rightIndex := indices.2.trans (ordered.rightEntry.liftEdge_faceIndex rightEdge)
          exact ⟨congrArg (fun index => [index]) leftIndex.symm,
            congrArg (fun index => [index]) rightIndex.symm⟩
      | split middle position onLine distinct firstEdge lastEdge => exact True.intro
  | split leftMiddle leftPosition leftLine leftDistinct leftFirst leftLast =>
      cases right with
      | whole rightEdge rightSign rightFirst rightLast => exact True.intro
      | split rightMiddle rightPosition rightLine rightDistinct rightFirst rightLast =>
          have same := leftPosition.unique_on_line_reverse rightPosition leftDistinct leftLine rightLine
          cases same
          have firstIndices := ordered.liftPair_faceIndices leftFirst rightLast
          have lastIndices := ordered.liftPair_faceIndices leftLast rightFirst
          have leftFirstIndex := firstIndices.1.trans (ordered.leftEntry.liftEdge_faceIndex leftFirst)
          have leftLastIndex := lastIndices.1.trans (ordered.leftEntry.liftEdge_faceIndex leftLast)
          have rightFirstIndex := lastIndices.2.trans (ordered.rightEntry.liftEdge_faceIndex rightFirst)
          have rightLastIndex := firstIndices.2.trans (ordered.rightEntry.liftEdge_faceIndex rightLast)
          exact ⟨congrArg₂ List.cons leftFirstIndex.symm (congrArg₂ List.cons leftLastIndex.symm rfl),
            congrArg₂ List.cons rightFirstIndex.symm (congrArg₂ List.cons rightLastIndex.symm rfl)⟩

/-- The local trace coordinate lists associated with an actual cut-edge pairing. -/
@[expose] def CutEdgePairing.SideCoordinates {lineFirst lineLast a b : Canonical}
    {leftFaces rightFaces leaves : List CoordinateTriangle}
    (pairing : CutEdgePairing lineFirst lineLast a b leftFaces rightFaces leaves)
    (left right : List (Canonical × Canonical)) : Prop :=
  match pairing with
  | .whole _ => left = [(a, b)] ∧ right = [(b, a)]
  | .split middle _ _ _ _ _ _ =>
      left = [(a, middle), (middle, b)] ∧ right = [(b, middle), (middle, a)]
  | .leftSplit middle _ _ _ _ _ _ _ _ _ =>
      left = [(a, middle), (middle, b)] ∧ right = [(b, a)]
  | .rightSplit _ _ _ _ middle _ _ _ _ _ =>
      left = [(a, b)] ∧ right = [(b, middle), (middle, a)]

/-- Pairing two local traces preserves both ordered child-coordinate lists. -/
theorem LineCuts.Ordered.pairLocalTraces_sideCoordinates {lineFirst lineLast a b : Canonical}
    {leftFace rightFace : CoordinateTriangle}
    {leftCut : AffineCut.Cut lineFirst lineLast leftFace}
    {leftWork : {value : Σ leaves, Refinement leftFace leaves // value = cutFace leftCut}}
    {rightCut : AffineCut.Cut lineFirst lineLast rightFace}
    {rightWork : {value : Σ leaves, Refinement rightFace leaves // value = cutFace rightCut}}
    {faces : List CoordinateTriangle} {work : LineCuts lineFirst lineLast faces}
    (ordered : LineCuts.Ordered leftFace leftCut leftWork rightFace rightCut rightWork work)
    (left : CutEdgeTrace lineFirst lineLast a b leftWork.val.1)
    (right : CutEdgeTrace lineFirst lineLast b a rightWork.val.1) :
    (ordered.pairLocalTraces left right).SideCoordinates left.coordinates right.coordinates := by
  cases left with
  | whole leftEdge leftSign leftFirst leftLast => cases right <;> exact ⟨rfl, rfl⟩
  | split middle position onLine distinct firstEdge lastEdge =>
      cases right with
      | whole rightEdge rightSign rightFirst rightLast => exact ⟨rfl, rfl⟩
      | split rightMiddle rightPosition rightLine rightDistinct rightFirst rightLast =>
          have same := position.unique_on_line_reverse rightPosition distinct onLine rightLine
          cases same
          exact ⟨rfl, rfl⟩

/-- Pair the actual cached local traces of two ordered retained cut entries.

Whole, split and endpoint cases use the same shared local-trace pairing,
which retains original occurrence order and the original cut caches.
-/
@[expose] def LineCuts.Ordered.pairTraces {lineFirst lineLast a b leftOpposite rightOpposite : Canonical}
    {leftFace rightFace : CoordinateTriangle}
    {leftCut : AffineCut.Cut lineFirst lineLast leftFace}
    {leftWork : {value : Σ leaves, Refinement leftFace leaves // value = cutFace leftCut}}
    {rightCut : AffineCut.Cut lineFirst lineLast rightFace}
    {rightWork : {value : Σ leaves, Refinement rightFace leaves // value = cutFace rightCut}}
    {faces : List CoordinateTriangle} {work : LineCuts lineFirst lineLast faces}
    (ordered : LineCuts.Ordered leftFace leftCut leftWork rightFace rightCut rightWork work)
    (leftCycle : CyclicFace leftFace a b leftOpposite) (rightCycle : CyclicFace rightFace b a rightOpposite) :
    CutEdgePairing lineFirst lineLast a b leftWork.val.1 rightWork.val.1 work.leaves :=
  ordered.pairLocalTraces (ordered.leftEntry.localTrace leftCycle) (ordered.rightEntry.localTrace rightCycle)

/-- The actual pair transport uses coordinate traces from the two retained indexed side branches.

The side indices remain available in the original side traces. This identifies
only the shared branch work; it does not infer an indexed child side from
coordinate equality when different sides coincide.
-/
theorem LineCuts.Ordered.pairTraces_indexedBranches {lineFirst lineLast a b leftOpposite rightOpposite : Canonical}
    {leftFace rightFace : CoordinateTriangle}
    {leftCut : AffineCut.Cut lineFirst lineLast leftFace}
    {leftWork : {value : Σ leaves, Refinement leftFace leaves // value = cutFace leftCut}}
    {rightCut : AffineCut.Cut lineFirst lineLast rightFace}
    {rightWork : {value : Σ leaves, Refinement rightFace leaves // value = cutFace rightCut}}
    {faces : List CoordinateTriangle} {work : LineCuts lineFirst lineLast faces}
    (ordered : LineCuts.Ordered leftFace leftCut leftWork rightFace rightCut rightWork work)
    (leftSide rightSide : Fin 3) (leftCycle : CyclicFace leftFace a b leftOpposite)
    (rightCycle : CyclicFace rightFace b a rightOpposite) :
    ordered.pairTraces leftCycle rightCycle =
      ordered.pairLocalTraces ((ordered.leftEntry.sideTrace leftSide).localTrace leftCycle)
        ((ordered.rightEntry.sideTrace rightSide).localTrace rightCycle) := by
  rw [ordered.leftEntry.sideTrace_localTrace leftSide leftCycle,
    ordered.rightEntry.sideTrace_localTrace rightSide rightCycle]
  rfl

/-- Actual whole local traces yield the pair constructed from those same local edges. -/
theorem LineCuts.Ordered.pairTraces_whole {lineFirst lineLast a b leftOpposite rightOpposite : Canonical}
    {leftFace rightFace : CoordinateTriangle}
    {leftCut : AffineCut.Cut lineFirst lineLast leftFace}
    {leftWork : {value : Σ leaves, Refinement leftFace leaves // value = cutFace leftCut}}
    {rightCut : AffineCut.Cut lineFirst lineLast rightFace}
    {rightWork : {value : Σ leaves, Refinement rightFace leaves // value = cutFace rightCut}}
    {faces : List CoordinateTriangle} {work : LineCuts lineFirst lineLast faces}
    (ordered : LineCuts.Ordered leftFace leftCut leftWork rightFace rightCut rightWork work)
    (leftCycle : CyclicFace leftFace a b leftOpposite) (rightCycle : CyclicFace rightFace b a rightOpposite)
    (leftEdge : EdgeLocation a b leftWork.val.1) (rightEdge : EdgeLocation b a rightWork.val.1)
    (leftSign rightSign : Bool)
    (leftFirst : 0 ≤ AffineCut.reading leftSign lineFirst lineLast a)
    (leftLast : 0 ≤ AffineCut.reading leftSign lineFirst lineLast b)
    (rightFirst : 0 ≤ AffineCut.reading rightSign lineFirst lineLast b)
    (rightLast : 0 ≤ AffineCut.reading rightSign lineFirst lineLast a)
    (leftTrace : ordered.leftEntry.localTrace leftCycle = .whole leftEdge leftSign leftFirst leftLast)
    (rightTrace : ordered.rightEntry.localTrace rightCycle = .whole rightEdge rightSign rightFirst rightLast) :
    ordered.pairTraces leftCycle rightCycle = .whole (ordered.liftPair leftEdge rightEdge) := by
  change ordered.pairLocalTraces (ordered.leftEntry.localTrace leftCycle)
    (ordered.rightEntry.localTrace rightCycle) = _
  rw [leftTrace, rightTrace]
  rfl

/-- Two actual split traces produce the two ordered lifted pairs from their stored local edges.

The endpoints and crossing point are retained even when the point is an
endpoint. The supplied equalities identify the actual traces for this cut.
-/
theorem LineCuts.Ordered.pairTraces_split {lineFirst lineLast a b middle leftOpposite rightOpposite : Canonical}
    {leftFace rightFace : CoordinateTriangle}
    {leftCut : AffineCut.Cut lineFirst lineLast leftFace}
    {leftWork : {value : Σ leaves, Refinement leftFace leaves // value = cutFace leftCut}}
    {rightCut : AffineCut.Cut lineFirst lineLast rightFace}
    {rightWork : {value : Σ leaves, Refinement rightFace leaves // value = cutFace rightCut}}
    {faces : List CoordinateTriangle} {work : LineCuts lineFirst lineLast faces}
    (ordered : LineCuts.Ordered leftFace leftCut leftWork rightFace rightCut rightWork work)
    (leftCycle : CyclicFace leftFace a b leftOpposite) (rightCycle : CyclicFace rightFace b a rightOpposite)
    (leftPosition : DiagonalCrossing.SegmentPosition middle a b)
    (rightPosition : DiagonalCrossing.SegmentPosition middle b a)
    (onLine : AffineCut.level lineFirst lineLast middle = 0)
    (leftDistinct : AffineCut.level lineFirst lineLast a ≠ AffineCut.level lineFirst lineLast b)
    (rightDistinct : AffineCut.level lineFirst lineLast b ≠ AffineCut.level lineFirst lineLast a)
    (leftFirst : EdgeLocation a middle leftWork.val.1) (leftLast : EdgeLocation middle b leftWork.val.1)
    (rightFirst : EdgeLocation b middle rightWork.val.1) (rightLast : EdgeLocation middle a rightWork.val.1)
    (leftTrace : ordered.leftEntry.localTrace leftCycle =
      .split middle leftPosition onLine leftDistinct leftFirst leftLast)
    (rightTrace : ordered.rightEntry.localTrace rightCycle =
      .split middle rightPosition onLine rightDistinct rightFirst rightLast) :
    ordered.pairTraces leftCycle rightCycle = .split middle leftPosition rightPosition onLine leftDistinct
      (ordered.liftPair leftFirst rightLast) (ordered.liftPair leftLast rightFirst) := by
  change ordered.pairLocalTraces (ordered.leftEntry.localTrace leftCycle)
    (ordered.rightEntry.localTrace rightCycle) = _
  rw [leftTrace, rightTrace]
  rfl

/-- The actual mixed left-split pairing retains the supplied split and whole local traces. -/
theorem LineCuts.Ordered.pairTraces_leftSplit {lineFirst lineLast a b middle leftOpposite rightOpposite : Canonical}
    {leftFace rightFace : CoordinateTriangle}
    {leftCut : AffineCut.Cut lineFirst lineLast leftFace}
    {leftWork : {value : Σ leaves, Refinement leftFace leaves // value = cutFace leftCut}}
    {rightCut : AffineCut.Cut lineFirst lineLast rightFace}
    {rightWork : {value : Σ leaves, Refinement rightFace leaves // value = cutFace rightCut}}
    {faces : List CoordinateTriangle} {work : LineCuts lineFirst lineLast faces}
    (ordered : LineCuts.Ordered leftFace leftCut leftWork rightFace rightCut rightWork work)
    (leftCycle : CyclicFace leftFace a b leftOpposite) (rightCycle : CyclicFace rightFace b a rightOpposite)
    (position : DiagonalCrossing.SegmentPosition middle a b)
    (onLine : AffineCut.level lineFirst lineLast middle = 0)
    (distinct : AffineCut.level lineFirst lineLast a ≠ AffineCut.level lineFirst lineLast b)
    (firstEdge : EdgeLocation a middle leftWork.val.1) (lastEdge : EdgeLocation middle b leftWork.val.1)
    (rightEdge : EdgeLocation b a rightWork.val.1) (sign : Bool)
    (rightFirst : 0 ≤ AffineCut.reading sign lineFirst lineLast b)
    (rightLast : 0 ≤ AffineCut.reading sign lineFirst lineLast a)
    (leftTrace : ordered.leftEntry.localTrace leftCycle = .split middle position onLine distinct firstEdge lastEdge)
    (rightTrace : ordered.rightEntry.localTrace rightCycle = .whole rightEdge sign rightFirst rightLast) :
    ordered.pairTraces leftCycle rightCycle =
      .leftSplit middle position onLine distinct firstEdge lastEdge rightEdge sign rightFirst rightLast := by
  change ordered.pairLocalTraces (ordered.leftEntry.localTrace leftCycle)
    (ordered.rightEntry.localTrace rightCycle) = _
  rw [leftTrace, rightTrace]
  rfl

/-- The actual mixed right-split pairing retains the supplied whole and split local traces. -/
theorem LineCuts.Ordered.pairTraces_rightSplit {lineFirst lineLast a b middle leftOpposite rightOpposite : Canonical}
    {leftFace rightFace : CoordinateTriangle}
    {leftCut : AffineCut.Cut lineFirst lineLast leftFace}
    {leftWork : {value : Σ leaves, Refinement leftFace leaves // value = cutFace leftCut}}
    {rightCut : AffineCut.Cut lineFirst lineLast rightFace}
    {rightWork : {value : Σ leaves, Refinement rightFace leaves // value = cutFace rightCut}}
    {faces : List CoordinateTriangle} {work : LineCuts lineFirst lineLast faces}
    (ordered : LineCuts.Ordered leftFace leftCut leftWork rightFace rightCut rightWork work)
    (leftCycle : CyclicFace leftFace a b leftOpposite) (rightCycle : CyclicFace rightFace b a rightOpposite)
    (leftEdge : EdgeLocation a b leftWork.val.1) (sign : Bool)
    (leftFirst : 0 ≤ AffineCut.reading sign lineFirst lineLast a)
    (leftLast : 0 ≤ AffineCut.reading sign lineFirst lineLast b)
    (position : DiagonalCrossing.SegmentPosition middle b a)
    (onLine : AffineCut.level lineFirst lineLast middle = 0)
    (distinct : AffineCut.level lineFirst lineLast b ≠ AffineCut.level lineFirst lineLast a)
    (firstEdge : EdgeLocation b middle rightWork.val.1) (lastEdge : EdgeLocation middle a rightWork.val.1)
    (leftTrace : ordered.leftEntry.localTrace leftCycle = .whole leftEdge sign leftFirst leftLast)
    (rightTrace : ordered.rightEntry.localTrace rightCycle =
      .split middle position onLine distinct firstEdge lastEdge) :
    ordered.pairTraces leftCycle rightCycle =
      .rightSplit leftEdge sign leftFirst leftLast middle position onLine distinct firstEdge lastEdge := by
  change ordered.pairLocalTraces (ordered.leftEntry.localTrace leftCycle)
    (ordered.rightEntry.localTrace rightCycle) = _
  rw [leftTrace, rightTrace]
  rfl

/-- Whole local pair traces agree with both indexed whole-side descendants.

The two actual trace equalities select the retained whole branches. Their
paired result uses the same face occurrences and coordinate readings as the
two indexed side sources, including coincident endpoints.
-/
theorem LineCuts.Ordered.pairTraces_wholeSides {lineFirst lineLast a b leftOpposite rightOpposite : Canonical}
    {leftFace rightFace : CoordinateTriangle}
    {leftCut : AffineCut.Cut lineFirst lineLast leftFace}
    {leftWork : {value : Σ leaves, Refinement leftFace leaves // value = cutFace leftCut}}
    {rightCut : AffineCut.Cut lineFirst lineLast rightFace}
    {rightWork : {value : Σ leaves, Refinement rightFace leaves // value = cutFace rightCut}}
    {faces : List CoordinateTriangle} {work : LineCuts lineFirst lineLast faces}
    (ordered : LineCuts.Ordered leftFace leftCut leftWork rightFace rightCut rightWork work)
    (leftWhole : (cutFace leftCut).1 = [leftFace]) (rightWhole : (cutFace rightCut).1 = [rightFace])
    (leftSide rightSide : Fin 3) (leftCycle : CyclicFace leftFace a b leftOpposite)
    (rightCycle : CyclicFace rightFace b a rightOpposite)
    (leftCoordinates : coordinateSide leftFace leftSide = (a, b))
    (rightCoordinates : coordinateSide rightFace rightSide = (b, a))
    (leftSign rightSign : Bool)
    (leftFirst : 0 ≤ AffineCut.reading leftSign lineFirst lineLast a)
    (leftLast : 0 ≤ AffineCut.reading leftSign lineFirst lineLast b)
    (rightFirst : 0 ≤ AffineCut.reading rightSign lineFirst lineLast b)
    (rightLast : 0 ≤ AffineCut.reading rightSign lineFirst lineLast a)
    (leftTrace : ordered.leftEntry.localTrace leftCycle =
      .whole (cutWholeEdge (localWork := leftWork) leftWhole leftCycle) leftSign leftFirst leftLast)
    (rightTrace : ordered.rightEntry.localTrace rightCycle =
      .whole (cutWholeEdge (localWork := rightWork) rightWhole rightCycle) rightSign rightFirst rightLast) :
    let pair := ordered.liftPair (cutWholeEdge (localWork := leftWork) leftWhole leftCycle)
      (cutWholeEdge (localWork := rightWork) rightWhole rightCycle)
    let leftSource := ordered.leftEntry.wholeSideSource leftWhole leftSide
    let rightSource := ordered.rightEntry.wholeSideSource rightWhole rightSide
    ordered.pairTraces leftCycle rightCycle = .whole pair ∧
      pair.left.faceIndex = leftSource.source ∧ pair.rightFaceIndex = rightSource.source ∧
      sourceCoordinates work.leaves leftSource = (a, b) ∧ sourceCoordinates work.leaves rightSource = (b, a) :=
  ⟨ordered.pairTraces_whole leftCycle rightCycle _ _ leftSign rightSign leftFirst leftLast rightFirst rightLast
      leftTrace rightTrace,
    ordered.wholeSides_liftPair leftWhole rightWhole leftSide rightSide leftCycle rightCycle
      leftCoordinates rightCoordinates⟩

/-- Pair both split sides of two actual crossing entries in the same line-cut traversal.

The earlier cached first side and later cached last side share their original
apex and endpoint. The two original crossing caches supply the shared point;
the resulting occurrences include all intervening actual cut leaves.
-/
def LineCuts.Ordered.crossingSharedEdges {lineFirst lineLast : Canonical}
    {leftFace rightFace : CoordinateTriangle}
    {leftCut : AffineCut.Cut lineFirst lineLast leftFace}
    {leftWork : {value : Σ leaves, Refinement leftFace leaves // value = cutFace leftCut}}
    {rightCut : AffineCut.Cut lineFirst lineLast rightFace}
    {rightWork : {value : Σ leaves, Refinement rightFace leaves // value = cutFace rightCut}}
    {faces : List CoordinateTriangle} {work : LineCuts lineFirst lineLast faces}
    (ordered : LineCuts.Ordered leftFace leftCut leftWork rightFace rightCut rightWork work)
    (leftApex : AffineCut.Apex lineFirst lineLast leftCut.original)
    (leftBranch : leftCut.classification = .inr (.inr leftApex))
    (rightApex : AffineCut.Apex lineFirst lineLast rightCut.original)
    (rightBranch : rightCut.classification = .inr (.inr rightApex)) :
    let left := cutCrossingCache leftCut leftApex leftBranch
    let right := cutCrossingCache rightCut rightApex rightBranch
    (left.original.first = right.original.first ∧ left.original.second = right.original.third) →
      EdgePair (left.point 0) left.original.first work.leaves ×
        EdgePair left.original.second (left.point 0) work.leaves := by
  dsimp only
  intro same
  let left := cutCrossingCache leftCut leftApex leftBranch
  let right := cutCrossingCache rightCut rightApex rightBranch
  have samePoint : left.point 0 = right.point 1 := left.point_same right 0 1 same
  let leftEdges := cutCrossingEdges (localWork := leftWork) leftApex leftBranch
  let rightEdges := cutCrossingEdges (localWork := rightWork) rightApex rightBranch
  let firstCast : (right.point 1, right.original.first) = (left.point 0, left.original.first) :=
    Prod.ext samePoint.symm same.1.symm
  let lastCast : (right.original.third, right.point 1) = (left.original.second, left.point 0) :=
    Prod.ext same.2.symm samePoint.symm
  let oppositeFirst : EdgeLocation (left.point 0) left.original.first rightWork.val.1 :=
    EdgeLocation.reendpoint firstCast rightEdges.2.1.2
  let oppositeLast : EdgeLocation left.original.second (left.point 0) rightWork.val.1 :=
    EdgeLocation.reendpoint lastCast rightEdges.2.1.1
  exact ⟨ordered.liftPair leftEdges.1.1 oppositeFirst, ordered.liftPair leftEdges.1.2 oppositeLast⟩

/-- The two crossing pairs retain the exact four indexed perimeter occurrences.

The result relates actual ordered pair lifts to the original crossing child
and side tags in both selected caches, including coincident split endpoints.
-/
theorem LineCuts.Ordered.crossingSharedEdges_sourceIndices {lineFirst lineLast : Canonical}
    {leftFace rightFace : CoordinateTriangle}
    {leftCut : AffineCut.Cut lineFirst lineLast leftFace}
    {leftWork : {value : Σ leaves, Refinement leftFace leaves // value = cutFace leftCut}}
    {rightCut : AffineCut.Cut lineFirst lineLast rightFace}
    {rightWork : {value : Σ leaves, Refinement rightFace leaves // value = cutFace rightCut}}
    {faces : List CoordinateTriangle} {work : LineCuts lineFirst lineLast faces}
    (ordered : LineCuts.Ordered leftFace leftCut leftWork rightFace rightCut rightWork work)
    (leftApex : AffineCut.Apex lineFirst lineLast leftCut.original)
    (leftBranch : leftCut.classification = .inr (.inr leftApex))
    (rightApex : AffineCut.Apex lineFirst lineLast rightCut.original)
    (rightBranch : rightCut.classification = .inr (.inr rightApex))
    (same : (cutCrossingCache leftCut leftApex leftBranch).original.first =
        (cutCrossingCache rightCut rightApex rightBranch).original.first ∧
      (cutCrossingCache leftCut leftApex leftBranch).original.second =
        (cutCrossingCache rightCut rightApex rightBranch).original.third) :
    let pairs := ordered.crossingSharedEdges leftApex leftBranch rightApex rightBranch same
    pairs.1.left.faceIndex = (ordered.leftEntry.crossingOutputSource leftApex leftBranch 0 0).source ∧
    pairs.1.rightFaceIndex = (ordered.rightEntry.crossingOutputSource rightApex rightBranch 0 2).source ∧
    pairs.2.left.faceIndex = (ordered.leftEntry.crossingOutputSource leftApex leftBranch 1 0).source ∧
    pairs.2.rightFaceIndex = (ordered.rightEntry.crossingOutputSource rightApex rightBranch 2 1).source := by
  let left := cutCrossingCache leftCut leftApex leftBranch
  let right := cutCrossingCache rightCut rightApex rightBranch
  have samePoint : left.point 0 = right.point 1 := left.point_same right 0 1 same
  let leftEdges := cutCrossingEdges (localWork := leftWork) leftApex leftBranch
  let rightEdges := cutCrossingEdges (localWork := rightWork) rightApex rightBranch
  let firstCast : (right.point 1, right.original.first) = (left.point 0, left.original.first) :=
    Prod.ext samePoint.symm same.1.symm
  let lastCast : (right.original.third, right.point 1) = (left.original.second, left.point 0) :=
    Prod.ext same.2.symm samePoint.symm
  let oppositeFirst := EdgeLocation.reendpoint firstCast rightEdges.2.1.2
  let oppositeLast := EdgeLocation.reendpoint lastCast rightEdges.2.1.1
  have firstPair := ordered.liftPair_faceIndices leftEdges.1.1 oppositeFirst
  have lastPair := ordered.liftPair_faceIndices leftEdges.1.2 oppositeLast
  have leftIndices := ordered.leftEntry.crossingEdges_sourceIndices leftApex leftBranch
  have rightIndices := ordered.rightEntry.crossingEdges_sourceIndices rightApex rightBranch
  have firstPosition := ordered.rightEntry.liftEdge_reendpoint_faceIndex firstCast rightEdges.2.1.2
  have lastPosition := ordered.rightEntry.liftEdge_reendpoint_faceIndex lastCast rightEdges.2.1.1
  exact ⟨firstPair.1.trans leftIndices.1,
    firstPair.2.trans (firstPosition.trans rightIndices.2.2.2.2),
    lastPair.1.trans leftIndices.2.1,
    lastPair.2.trans (lastPosition.trans rightIndices.2.2.2.1)⟩

/-- Pair the actual cached crossing edges when the earlier last side and later first side share an apex and endpoint.

Both pairs retain the input occurrence order and the two original crossing caches.
-/
def LineCuts.Ordered.crossingSharedLastEdges {lineFirst lineLast : Canonical}
    {leftFace rightFace : CoordinateTriangle}
    {leftCut : AffineCut.Cut lineFirst lineLast leftFace}
    {leftWork : {value : Σ leaves, Refinement leftFace leaves // value = cutFace leftCut}}
    {rightCut : AffineCut.Cut lineFirst lineLast rightFace}
    {rightWork : {value : Σ leaves, Refinement rightFace leaves // value = cutFace rightCut}}
    {faces : List CoordinateTriangle} {work : LineCuts lineFirst lineLast faces}
    (ordered : LineCuts.Ordered leftFace leftCut leftWork rightFace rightCut rightWork work)
    (leftApex : AffineCut.Apex lineFirst lineLast leftCut.original)
    (leftBranch : leftCut.classification = .inr (.inr leftApex))
    (rightApex : AffineCut.Apex lineFirst lineLast rightCut.original)
    (rightBranch : rightCut.classification = .inr (.inr rightApex)) :
    let left := cutCrossingCache leftCut leftApex leftBranch
    let right := cutCrossingCache rightCut rightApex rightBranch
    (left.original.first = right.original.first ∧ left.original.third = right.original.second) →
      EdgePair (left.point 1) left.original.third work.leaves ×
        EdgePair left.original.first (left.point 1) work.leaves := by
  dsimp only
  intro same
  let left := cutCrossingCache leftCut leftApex leftBranch
  let right := cutCrossingCache rightCut rightApex rightBranch
  have samePoint : left.point 1 = right.point 0 := left.point_same right 1 0 same
  let leftEdges := cutCrossingEdges (localWork := leftWork) leftApex leftBranch
  let rightEdges := cutCrossingEdges (localWork := rightWork) rightApex rightBranch
  have oppositeFirst : EdgeLocation (left.point 1) left.original.third rightWork.val.1 := by
    rw [samePoint, same.2]
    exact rightEdges.1.2
  have oppositeLast : EdgeLocation left.original.first (left.point 1) rightWork.val.1 := by
    rw [same.1, samePoint]
    exact rightEdges.1.1
  exact ⟨ordered.liftPair leftEdges.2.1.1 oppositeFirst, ordered.liftPair leftEdges.2.1.2 oppositeLast⟩

/-- Pair the actual cached crossing edges when the first sides have reversed endpoints.

Both pairs retain the input occurrence order and the two original crossing caches.
-/
def LineCuts.Ordered.crossingReverseEdges {lineFirst lineLast : Canonical}
    {leftFace rightFace : CoordinateTriangle}
    {leftCut : AffineCut.Cut lineFirst lineLast leftFace}
    {leftWork : {value : Σ leaves, Refinement leftFace leaves // value = cutFace leftCut}}
    {rightCut : AffineCut.Cut lineFirst lineLast rightFace}
    {rightWork : {value : Σ leaves, Refinement rightFace leaves // value = cutFace rightCut}}
    {faces : List CoordinateTriangle} {work : LineCuts lineFirst lineLast faces}
    (ordered : LineCuts.Ordered leftFace leftCut leftWork rightFace rightCut rightWork work)
    (leftApex : AffineCut.Apex lineFirst lineLast leftCut.original)
    (leftBranch : leftCut.classification = .inr (.inr leftApex))
    (rightApex : AffineCut.Apex lineFirst lineLast rightCut.original)
    (rightBranch : rightCut.classification = .inr (.inr rightApex)) :
    let left := cutCrossingCache leftCut leftApex leftBranch
    let right := cutCrossingCache rightCut rightApex rightBranch
    (left.original.first = right.original.second ∧ left.original.second = right.original.first) →
      EdgePair (left.point 0) left.original.first work.leaves ×
        EdgePair left.original.second (left.point 0) work.leaves := by
  dsimp only
  intro same
  let left := cutCrossingCache leftCut leftApex leftBranch
  let right := cutCrossingCache rightCut rightApex rightBranch
  have samePoint : left.point 0 = right.point 0 := left.point_reverse right 0 0 same
  let leftEdges := cutCrossingEdges (localWork := leftWork) leftApex leftBranch
  let rightEdges := cutCrossingEdges (localWork := rightWork) rightApex rightBranch
  have oppositeFirst : EdgeLocation (left.point 0) left.original.first rightWork.val.1 := by
    rw [samePoint, same.1]
    exact rightEdges.1.2
  have oppositeLast : EdgeLocation left.original.second (left.point 0) rightWork.val.1 := by
    rw [same.2, samePoint]
    exact rightEdges.1.1
  exact ⟨ordered.liftPair leftEdges.1.1 oppositeFirst, ordered.liftPair leftEdges.1.2 oppositeLast⟩

/-- Pair the actual cached crossing edges when the last sides have reversed endpoints.

Both pairs retain the input occurrence order and the two original crossing caches.
-/
def LineCuts.Ordered.crossingReverseLastEdges {lineFirst lineLast : Canonical}
    {leftFace rightFace : CoordinateTriangle}
    {leftCut : AffineCut.Cut lineFirst lineLast leftFace}
    {leftWork : {value : Σ leaves, Refinement leftFace leaves // value = cutFace leftCut}}
    {rightCut : AffineCut.Cut lineFirst lineLast rightFace}
    {rightWork : {value : Σ leaves, Refinement rightFace leaves // value = cutFace rightCut}}
    {faces : List CoordinateTriangle} {work : LineCuts lineFirst lineLast faces}
    (ordered : LineCuts.Ordered leftFace leftCut leftWork rightFace rightCut rightWork work)
    (leftApex : AffineCut.Apex lineFirst lineLast leftCut.original)
    (leftBranch : leftCut.classification = .inr (.inr leftApex))
    (rightApex : AffineCut.Apex lineFirst lineLast rightCut.original)
    (rightBranch : rightCut.classification = .inr (.inr rightApex)) :
    let left := cutCrossingCache leftCut leftApex leftBranch
    let right := cutCrossingCache rightCut rightApex rightBranch
    (left.original.first = right.original.third ∧ left.original.third = right.original.first) →
      EdgePair (left.point 1) left.original.third work.leaves ×
        EdgePair left.original.first (left.point 1) work.leaves := by
  dsimp only
  intro same
  let left := cutCrossingCache leftCut leftApex leftBranch
  let right := cutCrossingCache rightCut rightApex rightBranch
  have samePoint : left.point 1 = right.point 1 := left.point_reverse right 1 1 same
  let leftEdges := cutCrossingEdges (localWork := leftWork) leftApex leftBranch
  let rightEdges := cutCrossingEdges (localWork := rightWork) rightApex rightBranch
  have oppositeFirst : EdgeLocation (left.point 1) left.original.third rightWork.val.1 := by
    rw [samePoint, same.2]
    exact rightEdges.2.1.2
  have oppositeLast : EdgeLocation left.original.first (left.point 1) rightWork.val.1 := by
    rw [same.1, samePoint]
    exact rightEdges.2.1.1
  exact ⟨ordered.liftPair leftEdges.2.1.1 oppositeFirst, ordered.liftPair leftEdges.2.1.2 oppositeLast⟩

/-- Pair an actual endpoint crossing with a later actual uncut opposite occurrence.

The uncut condition follows from its on-line or one-sided classification.
The returned loop retains the coincident child edge at the same endpoint.
-/
def LineCuts.Ordered.crossingEndpointEdge {lineFirst lineLast : Canonical}
    {leftFace rightFace : CoordinateTriangle}
    {leftCut : AffineCut.Cut lineFirst lineLast leftFace}
    {leftWork : {value : Σ leaves, Refinement leftFace leaves // value = cutFace leftCut}}
    {rightCut : AffineCut.Cut lineFirst lineLast rightFace}
    {rightWork : {value : Σ leaves, Refinement rightFace leaves // value = cutFace rightCut}}
    {faces : List CoordinateTriangle} {work : LineCuts lineFirst lineLast faces}
    (ordered : LineCuts.Ordered leftFace leftCut leftWork rightFace rightCut rightWork work)
    (apex : AffineCut.Apex lineFirst lineLast leftCut.original)
    (branch : leftCut.classification = .inr (.inr apex)) :
    let cached := cutCrossingCache leftCut apex branch
    (endpoint : cached.time 0 = 1) → (whole : (cutFace rightCut).1 = [rightFace]) →
    (opposite : Canonical) → CyclicFace rightFace cached.original.second cached.original.first opposite →
    EdgePair cached.original.second cached.original.first work.leaves ×
      EdgeLocation cached.original.second cached.original.second work.leaves := by
  dsimp only
  intro endpoint whole opposite cycle
  let cached := cutCrossingCache leftCut apex branch
  have same : cached.point 0 = cached.original.second := cached.endpoint 0 endpoint
  let edges := cutCrossingEdges (localWork := leftWork) apex branch
  have leftWhole : EdgeLocation cached.original.first cached.original.second leftWork.val.1 := by
    have retained := edges.1.1
    rw [same] at retained
    exact retained
  have loop : EdgeLocation cached.original.second cached.original.second leftWork.val.1 := by
    have retained := edges.1.2
    rw [same] at retained
    exact retained
  let right := cutWholeEdge (localWork := rightWork) whole cycle
  exact ⟨ordered.liftPair leftWhole right, ordered.leftEntry.liftEdge loop⟩

/-- Two cached cuts sharing an apex-to-endpoint side retain both opposite split edges.

The first cache uses its first cyclic side, and the second uses its last
cyclic side in reverse. The two independently retained crossing points agree
by the original affine-line uniqueness law, including a cut at the endpoint.
-/
def crossingSharedEdges {first last : Canonical} {triangle otherTriangle : CoordinateTriangle}
    {apex : AffineCut.Apex first last triangle} {otherApex : AffineCut.Apex first last otherTriangle}
    (cached : AffineCut.CrossingCache first last triangle apex)
    (other : AffineCut.CrossingCache first last otherTriangle otherApex)
    (same : cached.original.first = other.original.first ∧ cached.original.second = other.original.third) :
    let faces := [cached.children.2.2, cached.children.1, cached.children.2.1] ++
      [other.children.2.2, other.children.1, other.children.2.1]
    EdgePair (cached.point 0) cached.original.first faces ×
      EdgePair cached.original.second (cached.point 0) faces := by
  have samePoint : cached.point 0 = other.point 1 := cached.point_same other 0 1 same
  have oppositeFirst : EdgeLocation (cached.point 0) cached.original.first
      [other.children.2.2, other.children.1, other.children.2.1] := by
    rw [samePoint, same.1]
    exact (crossingLastEdges other).2
  have oppositeLast : EdgeLocation cached.original.second (cached.point 0)
      [other.children.2.2, other.children.1, other.children.2.1] := by
    rw [same.2, samePoint]
    exact (crossingLastEdges other).1
  exact ⟨(crossingFirstEdges cached).1.pairAfter oppositeFirst,
    (crossingFirstEdges cached).2.pairAfter oppositeLast⟩

/-- Pair the same cached side when its first occurrence is the third-to-apex side.

The second occurrence uses its apex-to-second side. Both original child
lists retain their order and the shared crossing point remains cached.
-/
def crossingSharedLastEdges {first last : Canonical} {triangle otherTriangle : CoordinateTriangle}
    {apex : AffineCut.Apex first last triangle} {otherApex : AffineCut.Apex first last otherTriangle}
    (cached : AffineCut.CrossingCache first last triangle apex)
    (other : AffineCut.CrossingCache first last otherTriangle otherApex)
    (same : cached.original.first = other.original.first ∧ cached.original.third = other.original.second) :
    let faces := [cached.children.2.2, cached.children.1, cached.children.2.1] ++
      [other.children.2.2, other.children.1, other.children.2.1]
    EdgePair (cached.point 1) cached.original.third faces ×
      EdgePair cached.original.first (cached.point 1) faces := by
  have samePoint : cached.point 1 = other.point 0 := cached.point_same other 1 0 same
  have oppositeFirst : EdgeLocation (cached.point 1) cached.original.third
      [other.children.2.2, other.children.1, other.children.2.1] := by
    rw [samePoint, same.2]
    exact (crossingFirstEdges other).2
  have oppositeLast : EdgeLocation cached.original.first (cached.point 1)
      [other.children.2.2, other.children.1, other.children.2.1] := by
    rw [same.1, samePoint]
    exact (crossingFirstEdges other).1
  exact ⟨(crossingLastEdges cached).1.pairAfter oppositeFirst,
    (crossingLastEdges cached).2.pairAfter oppositeLast⟩

/-- Two cached cuts with reversed first-side endpoints retain both opposite split edges.

Each cache starts from its own strict apex, and their original side endpoints
are reversed. The existing crossing uniqueness law identifies the two stored
points without replacing either cache or changing the ordered child lists.
-/
def crossingReverseEdges {first last : Canonical} {triangle otherTriangle : CoordinateTriangle}
    {apex : AffineCut.Apex first last triangle} {otherApex : AffineCut.Apex first last otherTriangle}
    (cached : AffineCut.CrossingCache first last triangle apex)
    (other : AffineCut.CrossingCache first last otherTriangle otherApex)
    (opposite : cached.original.first = other.original.second ∧ cached.original.second = other.original.first) :
    let faces := [cached.children.2.2, cached.children.1, cached.children.2.1] ++
      [other.children.2.2, other.children.1, other.children.2.1]
    EdgePair (cached.point 0) cached.original.first faces ×
      EdgePair cached.original.second (cached.point 0) faces := by
  have samePoint : cached.point 0 = other.point 0 := cached.point_reverse other 0 0 opposite
  have oppositeFirst : EdgeLocation (cached.point 0) cached.original.first
      [other.children.2.2, other.children.1, other.children.2.1] := by
    rw [samePoint, opposite.1]
    exact (crossingFirstEdges other).2
  have oppositeLast : EdgeLocation cached.original.second (cached.point 0)
      [other.children.2.2, other.children.1, other.children.2.1] := by
    rw [opposite.2, samePoint]
    exact (crossingFirstEdges other).1
  exact ⟨(crossingFirstEdges cached).1.pairAfter oppositeFirst,
    (crossingFirstEdges cached).2.pairAfter oppositeLast⟩

/-- Two cached cuts with reversed third-side endpoints retain both opposite split edges.

Both occurrences use the cyclic third-to-apex side, and the existing
reversed-side crossing law identifies their original stored points.
-/
def crossingReverseLastEdges {first last : Canonical} {triangle otherTriangle : CoordinateTriangle}
    {apex : AffineCut.Apex first last triangle} {otherApex : AffineCut.Apex first last otherTriangle}
    (cached : AffineCut.CrossingCache first last triangle apex)
    (other : AffineCut.CrossingCache first last otherTriangle otherApex)
    (opposite : cached.original.first = other.original.third ∧ cached.original.third = other.original.first) :
    let faces := [cached.children.2.2, cached.children.1, cached.children.2.1] ++
      [other.children.2.2, other.children.1, other.children.2.1]
    EdgePair (cached.point 1) cached.original.third faces ×
      EdgePair cached.original.first (cached.point 1) faces := by
  have samePoint : cached.point 1 = other.point 1 := cached.point_reverse other 1 1 opposite
  have oppositeFirst : EdgeLocation (cached.point 1) cached.original.third
      [other.children.2.2, other.children.1, other.children.2.1] := by
    rw [samePoint, opposite.2]
    exact (crossingLastEdges other).2
  have oppositeLast : EdgeLocation cached.original.first (cached.point 1)
      [other.children.2.2, other.children.1, other.children.2.1] := by
    rw [opposite.1, samePoint]
    exact (crossingLastEdges other).1
  exact ⟨(crossingLastEdges cached).1.pairAfter oppositeFirst,
    (crossingLastEdges cached).2.pairAfter oppositeLast⟩

/-- Pair an endpoint cut with the opposite unsplit edge while retaining the degenerate child edge.

The supplied opposite occurrence belongs to the actual following list. A
unit cached fraction makes the first child edge the entire original side;
the second child retains the coincident endpoint as a directed loop.
-/
def crossingEndpointEdge {first last : Canonical} {triangle : CoordinateTriangle}
    {apex : AffineCut.Apex first last triangle} (cached : AffineCut.CrossingCache first last triangle apex)
    {following : List CoordinateTriangle}
    (other : EdgeLocation cached.original.second cached.original.first following)
    (endpoint : cached.time 0 = 1) :
    EdgePair cached.original.second cached.original.first
      ([cached.children.2.2, cached.children.1, cached.children.2.1] ++ following) ×
    EdgeLocation cached.original.second cached.original.second
      [cached.children.2.2, cached.children.1, cached.children.2.1] := by
  have same : cached.point 0 = cached.original.second := cached.endpoint 0 endpoint
  have whole : EdgeLocation cached.original.first cached.original.second
      [cached.children.2.2, cached.children.1, cached.children.2.1] := by
    rw [← same]
    exact (crossingFirstEdges cached).1
  have loop : EdgeLocation cached.original.second cached.original.second
      [cached.children.2.2, cached.children.1, cached.children.2.1] := by
    have retained := (crossingFirstEdges cached).2
    rw [same] at retained
    exact retained
  exact ⟨whole.pairAfter other, loop⟩

/-- Pair a third-side endpoint cut with the opposite unsplit edge and retain its degenerate child edge.

The old cyclic side runs from the third vertex to the apex. The unit
fraction retains that whole side and the endpoint loop in the cached leaves.
-/
def crossingLastEndpointEdge {first last : Canonical} {triangle : CoordinateTriangle}
    {apex : AffineCut.Apex first last triangle} (cached : AffineCut.CrossingCache first last triangle apex)
    {following : List CoordinateTriangle}
    (other : EdgeLocation cached.original.first cached.original.third following)
    (endpoint : cached.time 1 = 1) :
    EdgePair cached.original.first cached.original.third
      ([cached.children.2.2, cached.children.1, cached.children.2.1] ++ following) ×
    EdgeLocation cached.original.third cached.original.third
      [cached.children.2.2, cached.children.1, cached.children.2.1] := by
  have same : cached.point 1 = cached.original.third := cached.endpoint 1 endpoint
  have whole : EdgeLocation cached.original.third cached.original.first
      [cached.children.2.2, cached.children.1, cached.children.2.1] := by
    have retained := (crossingLastEdges cached).2
    rw [same] at retained
    exact retained
  have loop : EdgeLocation cached.original.third cached.original.third
      [cached.children.2.2, cached.children.1, cached.children.2.1] := by
    have retained := (crossingLastEdges cached).1
    rw [same] at retained
    exact retained
  exact ⟨whole.pairAfter other, loop⟩

/-- Two oppositely directed edge occurrences in the original list order. -/
inductive OrderedEdgePair (first last : Canonical) : List CoordinateTriangle → Prop where
  /-- The head occurrence is reverse directed and some later occurrence is forward directed. -/
  | here {face : CoordinateTriangle} {rest : List CoordinateTriangle} (opposite : Canonical)
      (cycle : CyclicFace face last first opposite)
      (later : ∃ other ∈ rest, ∃ opposite, CyclicFace other first last opposite) :
      OrderedEdgePair first last (face :: rest)
  /-- The ordered pair occurs later in the same list. -/
  | later {face : CoordinateTriangle} {rest : List CoordinateTriangle}
      (pair : OrderedEdgePair first last rest) : OrderedEdgePair first last (face :: rest)

/-- An ordered opposite-edge pair contains a forward directed occurrence. -/
theorem OrderedEdgePair.has_forward {first last : Canonical} {faces : List CoordinateTriangle}
    (pair : OrderedEdgePair first last faces) :
    ∃ face ∈ faces, ∃ opposite, CyclicFace face first last opposite := by
  induction pair with
  | @here face rest opposite cycle later =>
      obtain ⟨other, member, opposite, edge⟩ := later
      exact ⟨other, List.Mem.tail _ member, opposite, edge⟩
  | @later face rest pair ih =>
      obtain ⟨other, member, opposite, edge⟩ := ih
      exact ⟨other, List.Mem.tail _ member, opposite, edge⟩

/-- Every selected edge pair witnesses the corresponding ordered occurrence predicate. -/
theorem EdgePair.ordered {first last : Canonical} {faces : List CoordinateTriangle}
    (pair : EdgePair first last faces) : OrderedEdgePair first last faces := by
  have later : ∃ other ∈ pair.left.after, ∃ opposite, CyclicFace other first last opposite := by
    refine ⟨pair.right.face, ?_, pair.right.opposite, pair.right.cycle⟩
    exact Eq.mpr (congrArg (fun list => pair.right.face ∈ list) pair.right.split_eq)
      (Membership.mem_append.mpr (.inr (List.Mem.head _)))
  have after : OrderedEdgePair first last (pair.left.face :: pair.left.after) :=
    .here pair.left.opposite pair.left.cycle later
  have prepend : ∀ (front : List CoordinateTriangle) {tail : List CoordinateTriangle},
      OrderedEdgePair first last tail → OrderedEdgePair first last (front ++ tail) := by
    intro front tail value
    induction front with
    | nil => exact value
    | cons head rest ih => exact .later ih
  exact Eq.mpr (congrArg (OrderedEdgePair first last) pair.left.split_eq) (prepend pair.left.before after)

set_option genInjectivity false in
/-- A complete finite search for an ordered opposite-edge pair in the supplied occurrence list. -/
inductive EdgePairSearch (first last : Canonical) (faces : List CoordinateTriangle) where
  /-- Both original face occurrences were selected. -/
  | found (pair : EdgePair first last faces)
  /-- No oppositely directed pair exists in the supplied order. -/
  | absent (reject : ¬ OrderedEdgePair first last faces)

constructive_injectivity EdgePairSearch

/-- Search the ordered list for a reverse edge followed by a forward edge.

Each directed edge test uses the actual face coordinates. Absence excludes
all ordered pairs in this list, but says nothing about the reverse list order
or about any geometric crossing of the selected pair's other diagonal.
-/
def locateEdgePair (first last : Canonical) : (faces : List CoordinateTriangle) → EdgePairSearch first last faces
  | [] => .absent (by intro pair; cases pair)
  | face :: rest =>
      match edgeDecision last first face with
      | .found opposite cycle =>
          match locateEdge first last rest with
          | .found right => .found ⟨⟨[], face, rest, rfl, opposite, cycle⟩, right⟩
          | .absent reject => .absent (by
              intro pair
              cases pair with
              | here other edge later =>
                  obtain ⟨target, member, other, forward⟩ := later
                  exact reject target member other forward
              | later pair =>
                  obtain ⟨target, member, other, forward⟩ := pair.has_forward
                  exact reject target member other forward)
      | .absent reject =>
          match locateEdgePair first last rest with
          | .found pair =>
              let selected := pair.left
              let shifted : EdgeLocation last first (face :: rest) :=
                ⟨face :: selected.before, selected.face, selected.after,
                  congrArg (List.cons face) selected.split_eq, selected.opposite, selected.cycle⟩
              .found ⟨shifted, pair.right⟩
          | .absent rejectTail => .absent (by
              intro pair
              cases pair with
              | here opposite cycle later => exact reject opposite cycle
              | later pair => exact rejectTail pair)
/-- Split both selected opposite occurrences at the same bounded shared-edge point.

The two original face positions and all surrounding occurrences remain in
order. Both sides use the same retained point; the reverse side consumes the
complementary bounded parameter. Endpoints and degenerate children are kept.
-/
def EdgePair.split {first last middle : Canonical} {faces : List CoordinateTriangle}
    (pair : EdgePair first last faces) (position : DiagonalCrossing.SegmentPosition middle first last)
    {original : CoordinateTriangle} (previous : Refinement original faces) :
    Refinement original (pair.left.before ++
      ((⟨last, middle, pair.left.opposite⟩ : CoordinateTriangle) ::
        (⟨middle, first, pair.left.opposite⟩ : CoordinateTriangle) ::
        (pair.right.before ++ (⟨first, middle, pair.right.opposite⟩ : CoordinateTriangle) ::
          (⟨middle, last, pair.right.opposite⟩ : CoordinateTriangle) :: pair.right.after))) := by
  have split : faces = pair.left.before ++
      (pair.left.face :: (pair.right.before ++ pair.right.face :: pair.right.after)) :=
    pair.left.split_eq.trans (congrArg (fun tail => pair.left.before ++ pair.left.face :: tail) pair.right.split_eq)
  have old : Refinement original (pair.left.before ++
      (pair.left.face :: (pair.right.before ++ pair.right.face :: pair.right.after))) := split ▸ previous
  have rotatedLeft : Refinement original (pair.left.before ++
      ((⟨first, pair.left.opposite, last⟩ : CoordinateTriangle) ::
        (pair.right.before ++ pair.right.face :: pair.right.after))) :=
    .cyclic pair.left.before (pair.right.before ++ pair.right.face :: pair.right.after)
      first pair.left.opposite last pair.left.face ⟨first, pair.left.opposite, last⟩
      pair.left.cycle.rotate (.inl rfl) old
  have reversed := reverse_bounds position.time position.lower position.upper
  have reverseReading : Affine.affineCombination (1 - (1 - position.time)) (point last)
      (1 - position.time) (point first) = point middle :=
    (reverse_point (point first) (point last) position.time).symm.trans position.reading
  have leftSplit : Refinement original (pair.left.before ++
      ((⟨last, middle, pair.left.opposite⟩ : CoordinateTriangle) ::
        (⟨middle, first, pair.left.opposite⟩ : CoordinateTriangle) ::
        (pair.right.before ++ pair.right.face :: pair.right.after))) :=
    .insert pair.left.before (pair.right.before ++ pair.right.face :: pair.right.after)
      ⟨first, pair.left.opposite, last⟩ middle
      (.thirdFirst (1 - position.time) reversed.1 reversed.2 reverseReading) rotatedLeft
  let front := pair.left.before ++
    [(⟨last, middle, pair.left.opposite⟩ : CoordinateTriangle), ⟨middle, first, pair.left.opposite⟩] ++
      pair.right.before
  have selectedRight : Refinement original (front ++ pair.right.face :: pair.right.after) := by
    simpa only [front, List.append_assoc, List.cons_append, List.nil_append] using leftSplit
  have rotatedRight : Refinement original (front ++
      ((⟨first, last, pair.right.opposite⟩ : CoordinateTriangle) :: pair.right.after)) :=
    .cyclic front pair.right.after first last pair.right.opposite pair.right.face ⟨first, last, pair.right.opposite⟩
      pair.right.cycle (.inl rfl) selectedRight
  have rightSplit : Refinement original (front ++
      ((⟨first, middle, pair.right.opposite⟩ : CoordinateTriangle) ::
        (⟨middle, last, pair.right.opposite⟩ : CoordinateTriangle) :: pair.right.after)) :=
    .insert front pair.right.after ⟨first, last, pair.right.opposite⟩ middle
      (.firstSecond position.time position.lower position.upper position.reading) rotatedRight
  simpa only [front, List.append_assoc, List.cons_append, List.nil_append] using rightSplit

/-- Replay one selected opposite-edge pair through a supplied actual diagonal crossing. -/
def EdgePair.flip {first last : Canonical} {faces : List CoordinateTriangle}
    (pair : EdgePair first last faces) {original : CoordinateTriangle}
    (previous : Refinement original faces)
    (crossing : DiagonalCrossing first pair.left.opposite last pair.right.opposite) :
    Refinement original (pair.left.before ++
      ((⟨first, pair.left.opposite, pair.right.opposite⟩ : CoordinateTriangle) ::
        (pair.right.before ++ (⟨pair.left.opposite, last, pair.right.opposite⟩ : CoordinateTriangle) ::
          pair.right.after))) :=
  pair.left.flip pair.right crossing previous

/-- The intersection result retained an actual bounded crossing. -/
@[expose] def DiagonalCrossing.Intersection.Accepted {a b c d : Canonical} {work : DiagonalCrossing.Attempt a b c d} :
    DiagonalCrossing.Intersection work → Prop
  | .computed _ => True
  | .endpoint _ _ _ _ => True
  | .disjoint _ => False
  | .unresolved _ _ _ _ _ _ _ => False

/-- Decide whether the same retained intersection result contains a crossing. -/
@[expose] def DiagonalCrossing.Intersection.acceptedDecision {a b c d : Canonical}
    {work : DiagonalCrossing.Attempt a b c d} (result : DiagonalCrossing.Intersection work) :
    Decidable result.Accepted := by
  cases result <;> dsimp only [Accepted] <;> infer_instance

/-- Read the actual computed or endpoint crossing from an accepted intersection result. -/
@[expose] def DiagonalCrossing.Intersection.value {a b c d : Canonical}
    {work : DiagonalCrossing.Attempt a b c d} (result : DiagonalCrossing.Intersection work)
    (accepted : result.Accepted) : DiagonalCrossing a b c d :=
  match result with
  | .computed value => value.val
  | .endpoint _ _ value _ => value
  | .disjoint _ => accepted.elim
  | .unresolved _ _ _ _ _ _ _ => accepted.elim

set_option genInjectivity false in
/-- A selected edge pair with its once-computed bounded crossing attempt and decision.

The original two face occurrences remain the parents of both cached objects.
A rejected result retains either a disjointness proof or an unresolved
parallel/collinear attempt; no global pair-search conclusion is asserted.
-/
structure EdgePair.FlipPreparation {first last : Canonical} {faces : List CoordinateTriangle}
    (pair : EdgePair first last faces) where
  /-- The determinant and proposed parameters from the selected original pair. -/
  attempt : DiagonalCrossing.Attempt first pair.left.opposite last pair.right.opposite
  /-- The retained attempt is the computation on the same selected pair. -/
  attempt_eq : attempt = DiagonalCrossing.attempt first pair.left.opposite last pair.right.opposite
  /-- The actual computed, endpoint, disjoint or unresolved result of that attempt. -/
  result : DiagonalCrossing.Intersection attempt
  /-- The stored result is the decision on the same stored attempt. -/
  result_eq : result = attempt.intersection

constructive_injectivity EdgePair.FlipPreparation

/-- Compute each crossing attempt and its decision once for the same selected pair. -/
@[expose] def EdgePair.prepareFlip {first last : Canonical} {faces : List CoordinateTriangle}
    (pair : EdgePair first last faces) : pair.FlipPreparation :=
  let attempt := DiagonalCrossing.attempt first pair.left.opposite last pair.right.opposite
  let result := attempt.intersection
  ⟨attempt, rfl, result, rfl⟩

/-- Replay the selected pair using the crossing from its same accepted preparation.

Both face positions, the previous refinement and the accepted crossing
are retained; the determinant calculation and intersection decision are
not repeated when constructing the local flip.
-/
def EdgePair.FlipPreparation.refine {first last : Canonical} {faces : List CoordinateTriangle}
    {pair : EdgePair first last faces} (prepared : pair.FlipPreparation)
    {original : CoordinateTriangle} (previous : Refinement original faces) (accepted : prepared.result.Accepted) :
    Refinement original (pair.left.before ++
      ((⟨first, pair.left.opposite, pair.right.opposite⟩ : CoordinateTriangle) ::
        (pair.right.before ++ (⟨pair.left.opposite, last, pair.right.opposite⟩ : CoordinateTriangle) ::
          pair.right.after))) :=
  pair.flip previous (prepared.result.value accepted)

/-- Both retained parameters of a bounded crossing are strictly interior. -/
abbrev DiagonalCrossing.Strict {a b c d : Canonical} (crossing : DiagonalCrossing a b c d) : Prop :=
  0 < crossing.firstTime ∧ crossing.firstTime < 1 ∧
    0 < crossing.secondTime ∧ crossing.secondTime < 1

set_option genInjectivity false in
/-- The actual target-segment test and flip preparation for the same selected edge pair.

The target segment and selected old edge retain their original coordinates.
Both intersection attempts and decisions are cached independently, since
one checks the target against the old edge and the other checks the old
and replacement diagonals.
-/
structure EdgePair.RecoveryPreparation {first last : Canonical} {faces : List CoordinateTriangle}
    (pair : EdgePair first last faces) (targetFirst targetLast : Canonical) where
  /-- The retained local flip attempt of the selected old diagonal. -/
  flip : pair.FlipPreparation
  /-- The flip attempt uses the actual selected pair. -/
  flip_eq : flip = pair.prepareFlip
  /-- The original target segment against the actual selected old diagonal. -/
  targetAttempt : DiagonalCrossing.Attempt targetFirst first targetLast last
  /-- The retained target attempt is computed from those same original coordinates. -/
  targetAttempt_eq : targetAttempt = DiagonalCrossing.attempt targetFirst first targetLast last
  /-- The actual bounded target/old-edge intersection decision. -/
  targetResult : DiagonalCrossing.Intersection targetAttempt
  /-- The target decision consumes the same cached target attempt. -/
  targetResult_eq : targetResult = targetAttempt.intersection

constructive_injectivity EdgePair.RecoveryPreparation

/-- Prepare the target/edge test and the local flip once for the selected occurrences. -/
@[expose] def EdgePair.prepareRecovery {first last : Canonical} {faces : List CoordinateTriangle}
    (pair : EdgePair first last faces) (targetFirst targetLast : Canonical) :
    pair.RecoveryPreparation targetFirst targetLast :=
  let flip := pair.prepareFlip
  let targetAttempt := DiagonalCrossing.attempt targetFirst first targetLast last
  let targetResult := targetAttempt.intersection
  ⟨flip, rfl, targetAttempt, rfl, targetResult, rfl⟩

set_option genInjectivity false in
/-- A finite check of the target crossing and the same selected pair's possible flip.

Each inconclusive branch retains the whole indexed preparation and proves the
particular acceptance or strictness test that failed. The underlying cached
intersection results retain their disjointness or unresolved evidence; no
branch excludes other edge pairs or other crossings of collinear segments.
-/
inductive EdgePair.RecoveryCheck {first last targetFirst targetLast : Canonical}
    {faces : List CoordinateTriangle} {pair : EdgePair first last faces}
    (prepared : pair.RecoveryPreparation targetFirst targetLast) where
  /-- The target attempt did not retain an accepted bounded crossing. -/
  | targetIncomplete (reject : ¬ prepared.targetResult.Accepted)
  /-- The retained target crossing fails at least one of the four strict parameter bounds. -/
  | targetBoundary (accepted : prepared.targetResult.Accepted)
      (reject : ¬ (prepared.targetResult.value accepted).Strict)
  /-- The target crosses strictly, but this pair's flip attempt did not retain a crossing. -/
  | flipIncomplete (accepted : prepared.targetResult.Accepted)
      (strict : (prepared.targetResult.value accepted).Strict) (reject : ¬ prepared.flip.result.Accepted)
  /-- Both the strict target crossing and the actual bounded flip crossing are retained. -/
  | ready (accepted : prepared.targetResult.Accepted)
      (strict : (prepared.targetResult.value accepted).Strict) (flipAccepted : prepared.flip.result.Accepted)

constructive_injectivity EdgePair.RecoveryCheck

/-- Check the two retained decisions and the actual target-crossing parameters once. -/
@[expose] def EdgePair.RecoveryPreparation.check {first last targetFirst targetLast : Canonical}
    {faces : List CoordinateTriangle} {pair : EdgePair first last faces}
    (prepared : pair.RecoveryPreparation targetFirst targetLast) : pair.RecoveryCheck prepared := by
  letI := prepared.targetResult.acceptedDecision
  if accepted : prepared.targetResult.Accepted then
    if strict : (prepared.targetResult.value accepted).Strict then
      letI := prepared.flip.result.acceptedDecision
      if flipAccepted : prepared.flip.result.Accepted then
        exact .ready accepted strict flipAccepted
      else exact .flipIncomplete accepted strict flipAccepted
    else exact .targetBoundary accepted strict
  else exact .targetIncomplete accepted

/-- The checked selected pair is ready for its retained bounded flip. -/
@[expose] def EdgePair.RecoveryCheck.Ready {first last targetFirst targetLast : Canonical}
    {faces : List CoordinateTriangle} {pair : EdgePair first last faces}
    {prepared : pair.RecoveryPreparation targetFirst targetLast} : pair.RecoveryCheck prepared → Prop
  | .ready _ _ _ => True
  | _ => False

/-- Decide readiness using the retained finite check. -/
@[expose] def EdgePair.RecoveryCheck.readyDecision {first last targetFirst targetLast : Canonical}
    {faces : List CoordinateTriangle} {pair : EdgePair first last faces}
    {prepared : pair.RecoveryPreparation targetFirst targetLast} (checked : pair.RecoveryCheck prepared) :
    Decidable checked.Ready := by
  cases checked <;> dsimp only [Ready] <;> infer_instance

/-- Replay a ready target-crossing step using the same cached flip preparation.

The supplied prior refinement has the exact selected occurrence list. The
result preserves its ordered surrounding occurrences and records the actual
bounded diagonal flip; strict target crossing alone asserts no termination.
-/
def EdgePair.RecoveryCheck.refine {first last targetFirst targetLast : Canonical}
    {faces : List CoordinateTriangle} {pair : EdgePair first last faces}
    {prepared : pair.RecoveryPreparation targetFirst targetLast} (checked : pair.RecoveryCheck prepared)
    (ready : checked.Ready) {original : CoordinateTriangle} (previous : Refinement original faces) :
    Refinement original (pair.left.before ++
      ((⟨first, pair.left.opposite, pair.right.opposite⟩ : CoordinateTriangle) ::
        (pair.right.before ++ (⟨pair.left.opposite, last, pair.right.opposite⟩ : CoordinateTriangle) ::
          pair.right.after))) :=
  match checked with
  | .ready _ _ flipAccepted => prepared.flip.refine previous flipAccepted
  | .targetIncomplete _ => ready.elim
  | .targetBoundary _ _ => ready.elim
  | .flipIncomplete _ _ _ => ready.elim

set_option genInjectivity false in
/-- Ordered opposite-edge pairs retain the actual endpoint coordinates and both occurrences. -/
structure EdgeCandidate (faces : List CoordinateTriangle) where
  /-- The first endpoint coordinate of the ordered opposite-edge pair. -/
  first : Canonical
  /-- The last endpoint coordinate of the ordered opposite-edge pair. -/
  last : Canonical
  /-- Both ordered opposite-edge face occurrences with those endpoints. -/
  pair : EdgePair first last faces

set_option genInjectivity false in
/-- An indexed seam and the same ordered coordinate pair used for pair transport.

The indexed sources retain the side occurrences. Their face indices identify
the two positions of the ordered pair, and the first source reads its forward
endpoints. Thus the pair and indexed view share their actual occurrences.
-/
structure IndexedSeamPair (faces : List CoordinateTriangle) where
  /-- Both distinct original side occurrences and their opposite readings. -/
  seam : IndexedSeam faces
  /-- The first endpoint of the transported pair. -/
  first : Canonical
  /-- The last endpoint of the transported pair. -/
  last : Canonical
  /-- The original ordered pair consumed by the pair transport. -/
  pair : EdgePair first last faces
  /-- The earlier pair occurrence is the indexed seam's second source. -/
  leftIndex : pair.left.faceIndex = seam.val.2.source
  /-- The later pair occurrence is the indexed seam's first source. -/
  rightIndex : pair.rightFaceIndex = seam.val.1.source
  /-- The first indexed source reads the forward endpoints. -/
  coordinates : sourceCoordinates faces seam.val.1 = (first, last)
  /-- The first source is an original oriented side of its indexed face. -/
  firstCyclic : seam.val.1.last = (crossingChildSource 0 seam.val.1.first).last
  /-- The second source is an original oriented side of its indexed face. -/
  secondCyclic : seam.val.2.last = (crossingChildSource 0 seam.val.2.first).last

constructive_injectivity IndexedSeamPair

/-- Read the indexed forward side from the same coordinate pair. -/
@[expose] def IndexedSeamPair.forwardSide {faces : List CoordinateTriangle} (pair : IndexedSeamPair faces) :
    IndexedSide faces :=
  ⟨pair.seam.val.1, pair.firstCyclic⟩

/-- Read the indexed reverse side from the same coordinate pair. -/
@[expose] def IndexedSeamPair.reverseSide {faces : List CoordinateTriangle} (pair : IndexedSeamPair faces) :
    IndexedSide faces :=
  ⟨pair.seam.val.2, pair.secondCyclic⟩

/-- The retained reverse occurrence reads the forward occurrence's endpoints in reverse order. -/
theorem IndexedSeamPair.reverseSide_coordinates {faces : List CoordinateTriangle}
    (pair : IndexedSeamPair faces) :
    sourceCoordinates faces pair.reverseSide.val =
      (sourceCoordinates faces pair.forwardSide.val).swap :=
  pair.seam.property.1

/-- Select one of the two original side occurrences of an indexed seam. -/
@[expose] def IndexedSeamPair.side {faces : List CoordinateTriangle} (pair : IndexedSeamPair faces) (reverse : Bool) :
    IndexedSide faces :=
  if reverse then pair.reverseSide else pair.forwardSide

/-- Read the opposite side occurrence of an indexed seam selection. -/
@[expose] def IndexedSeamPair.oppositeSide {faces : List CoordinateTriangle} (pair : IndexedSeamPair faces)
    (reverse : Bool) :
    IndexedSide faces :=
  pair.side (!reverse)

/-- A seam's opposite side has reversed endpoints and a distinct original occurrence index. -/
theorem IndexedSeamPair.oppositeSide_spec {faces : List CoordinateTriangle}
    (pair : IndexedSeamPair faces) (reverse : Bool) :
    sourceCoordinates faces (pair.oppositeSide reverse).val =
        (sourceCoordinates faces (pair.side reverse).val).swap ∧
      (pair.side reverse).val ≠ (pair.oppositeSide reverse).val := by
  cases reverse with
  | false => exact pair.seam.property
  | true =>
      exact ⟨(congrArg Prod.swap pair.seam.property.1).symm, Ne.symm pair.seam.property.2⟩

/-- Build an indexed seam pair from the exact two original side occurrences of a coordinate pair.

The supplied sides retain their cyclic corner indices and their face positions
match the pair. Opposite coordinate readings and the strict face ordering
establish a distinct indexed seam without a coordinate-based search.
-/
@[expose] def IndexedSeamPair.ofSides {faces : List CoordinateTriangle} {first last : Canonical}
    (pair : EdgePair first last faces) (forward reverse : IndexedSide faces)
    (leftIndex : pair.left.faceIndex = reverse.val.source)
    (rightIndex : pair.rightFaceIndex = forward.val.source)
    (forwardCoordinates : sourceCoordinates faces forward.val = (first, last))
    (reverseCoordinates : sourceCoordinates faces reverse.val = (last, first)) : IndexedSeamPair faces := by
  have opposite : sourceCoordinates faces reverse.val = (sourceCoordinates faces forward.val).swap :=
    reverseCoordinates.trans (congrArg Prod.swap forwardCoordinates).symm
  have distinct : forward.val ≠ reverse.val := by
    intro same
    have sourceSame := congrArg SewnPrimitiveContacts.SourceEdge.source same
    have positions : pair.rightFaceIndex = pair.left.faceIndex :=
      rightIndex.trans (sourceSame.trans leftIndex.symm)
    exact (Nat.ne_of_lt pair.faceIndices_lt) (congrArg Fin.val positions.symm)
  exact ⟨⟨(forward.val, reverse.val), opposite, distinct⟩, first, last, pair,
    leftIndex, rightIndex, forwardCoordinates, forward.property, reverse.property⟩

/-- The indexed seam constructor reads both supplied occurrences in their original directions. -/
theorem IndexedSeamPair.ofSides_readback {faces : List CoordinateTriangle} {first last : Canonical}
    (pair : EdgePair first last faces) (forward reverse : IndexedSide faces)
    (leftIndex : pair.left.faceIndex = reverse.val.source)
    (rightIndex : pair.rightFaceIndex = forward.val.source)
    (forwardCoordinates : sourceCoordinates faces forward.val = (first, last))
    (reverseCoordinates : sourceCoordinates faces reverse.val = (last, first)) :
    let seam := IndexedSeamPair.ofSides pair forward reverse leftIndex rightIndex forwardCoordinates reverseCoordinates
    seam.forwardSide = forward ∧ seam.reverseSide = reverse := ⟨rfl, rfl⟩

/-- Select the sole original indexed side certified by its face and endpoint readings.

The list is executable data; its two equalities rule out an empty or longer
list. The returned side retains its original corner indices.
-/
@[expose] def IndexedSide.single {faces : List CoordinateTriangle} (sides : List (IndexedSide faces))
    (faceIndex : Fin faces.length) (ends : Canonical × Canonical)
    (positions : sides.map (fun side => side.val.source) = [faceIndex])
    (coordinates : sides.map (fun side => sourceCoordinates faces side.val) = [ends]) :
    {side : IndexedSide faces // side.val.source = faceIndex ∧ sourceCoordinates faces side.val = ends} := by
  cases sides with
  | nil => cases positions
  | cons side rest =>
      cases rest with
      | nil => exact ⟨side, (List.cons.inj positions).1, (List.cons.inj coordinates).1⟩
      | cons next rest => cases (List.cons.inj positions).2

/-- Select both original indexed sides from a certified two-element descendant list.

The selected values retain the list order, their exact face positions and
their original directed endpoint coordinates.
-/
@[expose] def IndexedSide.two {faces : List CoordinateTriangle} (sides : List (IndexedSide faces))
    (firstIndex lastIndex : Fin faces.length) (firstEnds lastEnds : Canonical × Canonical)
    (positions : sides.map (fun side => side.val.source) = [firstIndex, lastIndex])
    (coordinates : sides.map (fun side => sourceCoordinates faces side.val) = [firstEnds, lastEnds]) :
    {selected : IndexedSide faces × IndexedSide faces //
      sides = [selected.1, selected.2] ∧ selected.1.val.source = firstIndex ∧
        selected.2.val.source = lastIndex ∧ sourceCoordinates faces selected.1.val = firstEnds ∧
          sourceCoordinates faces selected.2.val = lastEnds} := by
  cases sides with
  | nil => cases positions
  | cons first rest =>
      cases rest with
      | nil => cases (List.cons.inj positions).2
      | cons last rest =>
          cases rest with
          | nil =>
              exact ⟨(first, last), rfl, (List.cons.inj positions).1,
                (List.cons.inj (List.cons.inj positions).2).1, (List.cons.inj coordinates).1,
                (List.cons.inj (List.cons.inj coordinates).2).1⟩
          | cons next rest => cases (List.cons.inj (List.cons.inj positions).2).2

/-- Both selected sides occur in the supplied original two-element list. -/
theorem IndexedSide.two_mem {faces : List CoordinateTriangle} (sides : List (IndexedSide faces))
    (firstIndex lastIndex : Fin faces.length) (firstEnds lastEnds : Canonical × Canonical)
    (positions : sides.map (fun side => side.val.source) = [firstIndex, lastIndex])
    (coordinates : sides.map (fun side => sourceCoordinates faces side.val) = [firstEnds, lastEnds]) :
    let selected := IndexedSide.two sides firstIndex lastIndex firstEnds lastEnds positions coordinates
    selected.val.1 ∈ sides ∧ selected.val.2 ∈ sides := by
  let selected := IndexedSide.two sides firstIndex lastIndex firstEnds lastEnds positions coordinates
  exact ⟨Eq.mpr (congrArg (fun values => selected.val.1 ∈ values) selected.property.1) (List.Mem.head _),
    Eq.mpr (congrArg (fun values => selected.val.2 ∈ values) selected.property.1)
      (List.Mem.tail _ (List.Mem.head _))⟩

/-- The selected singleton side is an occurrence of the supplied original list. -/
theorem IndexedSide.single_mem {faces : List CoordinateTriangle} (sides : List (IndexedSide faces))
    (faceIndex : Fin faces.length) (ends : Canonical × Canonical)
    (positions : sides.map (fun side => side.val.source) = [faceIndex])
    (coordinates : sides.map (fun side => sourceCoordinates faces side.val) = [ends]) :
    (IndexedSide.single sides faceIndex ends positions coordinates).val ∈ sides := by
  cases sides with
  | nil => cases positions
  | cons side rest =>
      cases rest with
      | nil => exact List.Mem.head _
      | cons next rest => cases (List.cons.inj positions).2

/-- A singleton selection exhausts the original indexed side list. -/
theorem IndexedSide.single_sources {faces : List CoordinateTriangle} (sides : List (IndexedSide faces))
    (faceIndex : Fin faces.length) (ends : Canonical × Canonical)
    (positions : sides.map (fun side => side.val.source) = [faceIndex])
    (coordinates : sides.map (fun side => sourceCoordinates faces side.val) = [ends]) :
    sides = [(IndexedSide.single sides faceIndex ends positions coordinates).val] := by
  cases sides with
  | nil => cases positions
  | cons side rest =>
      cases rest with
      | nil => rfl
      | cons next rest => cases (List.cons.inj positions).2

/-- Construct an indexed pair from the actual singleton reverse and forward side lists. -/
@[expose] def IndexedSeamPair.ofSingletonSides {faces : List CoordinateTriangle} {first last : Canonical}
    (pair : EdgePair first last faces) (reverse forward : List (IndexedSide faces))
    (reversePositions : reverse.map (fun side => side.val.source) = [pair.left.faceIndex])
    (forwardPositions : forward.map (fun side => side.val.source) = [pair.rightFaceIndex])
    (reverseCoordinates : reverse.map (fun side => sourceCoordinates faces side.val) = [(last, first)])
    (forwardCoordinates : forward.map (fun side => sourceCoordinates faces side.val) = [(first, last)]) :
    IndexedSeamPair faces := by
  let reverseSide := IndexedSide.single reverse pair.left.faceIndex (last, first) reversePositions reverseCoordinates
  let forwardSide := IndexedSide.single forward pair.rightFaceIndex (first, last) forwardPositions forwardCoordinates
  exact IndexedSeamPair.ofSides pair forwardSide.val reverseSide.val reverseSide.property.1.symm
    forwardSide.property.1.symm forwardSide.property.2 reverseSide.property.2

/-- The singleton-side constructor keeps the supplied actual coordinate pair. -/
theorem IndexedSeamPair.ofSingletonSides_pair {faces : List CoordinateTriangle} {first last : Canonical}
    (pair : EdgePair first last faces) (reverse forward : List (IndexedSide faces))
    (reversePositions : reverse.map (fun side => side.val.source) = [pair.left.faceIndex])
    (forwardPositions : forward.map (fun side => side.val.source) = [pair.rightFaceIndex])
    (reverseCoordinates : reverse.map (fun side => sourceCoordinates faces side.val) = [(last, first)])
    (forwardCoordinates : forward.map (fun side => sourceCoordinates faces side.val) = [(first, last)]) :
    let retained := IndexedSeamPair.ofSingletonSides pair reverse forward reversePositions forwardPositions
      reverseCoordinates forwardCoordinates
    (⟨retained.first, retained.last, retained.pair⟩ : EdgeCandidate faces) = ⟨first, last, pair⟩ := by
  unfold IndexedSeamPair.ofSingletonSides IndexedSeamPair.ofSides
  rfl

/-- The singleton-side constructor takes its reverse side from the supplied list. -/
theorem IndexedSeamPair.ofSingletonSides_reverse_mem {faces : List CoordinateTriangle} {first last : Canonical}
    (pair : EdgePair first last faces) (reverse forward : List (IndexedSide faces))
    (reversePositions : reverse.map (fun side => side.val.source) = [pair.left.faceIndex])
    (forwardPositions : forward.map (fun side => side.val.source) = [pair.rightFaceIndex])
    (reverseCoordinates : reverse.map (fun side => sourceCoordinates faces side.val) = [(last, first)])
    (forwardCoordinates : forward.map (fun side => sourceCoordinates faces side.val) = [(first, last)]) :
    (IndexedSeamPair.ofSingletonSides pair reverse forward reversePositions forwardPositions
      reverseCoordinates forwardCoordinates).reverseSide ∈ reverse := by
  unfold IndexedSeamPair.ofSingletonSides IndexedSeamPair.ofSides IndexedSeamPair.reverseSide
  exact IndexedSide.single_mem reverse pair.left.faceIndex (last, first) reversePositions reverseCoordinates

/-- The singleton-side constructor takes its forward side from the supplied list. -/
theorem IndexedSeamPair.ofSingletonSides_forward_mem {faces : List CoordinateTriangle} {first last : Canonical}
    (pair : EdgePair first last faces) (reverse forward : List (IndexedSide faces))
    (reversePositions : reverse.map (fun side => side.val.source) = [pair.left.faceIndex])
    (forwardPositions : forward.map (fun side => side.val.source) = [pair.rightFaceIndex])
    (reverseCoordinates : reverse.map (fun side => sourceCoordinates faces side.val) = [(last, first)])
    (forwardCoordinates : forward.map (fun side => sourceCoordinates faces side.val) = [(first, last)]) :
    (IndexedSeamPair.ofSingletonSides pair reverse forward reversePositions forwardPositions
      reverseCoordinates forwardCoordinates).forwardSide ∈ forward := by
  unfold IndexedSeamPair.ofSingletonSides IndexedSeamPair.ofSides IndexedSeamPair.forwardSide
  exact IndexedSide.single_mem forward pair.rightFaceIndex (first, last) forwardPositions forwardCoordinates

/-- The singleton pairing exhausts both supplied indexed side lists. -/
theorem IndexedSeamPair.ofSingletonSides_sources_eq {faces : List CoordinateTriangle} {first last : Canonical}
    (pair : EdgePair first last faces) (reverse forward : List (IndexedSide faces))
    (reversePositions : reverse.map (fun side => side.val.source) = [pair.left.faceIndex])
    (forwardPositions : forward.map (fun side => side.val.source) = [pair.rightFaceIndex])
    (reverseCoordinates : reverse.map (fun side => sourceCoordinates faces side.val) = [(last, first)])
    (forwardCoordinates : forward.map (fun side => sourceCoordinates faces side.val) = [(first, last)]) :
    let retained := IndexedSeamPair.ofSingletonSides pair reverse forward reversePositions forwardPositions
      reverseCoordinates forwardCoordinates
    reverse = [retained.reverseSide] ∧ forward = [retained.forwardSide] := by
  exact ⟨IndexedSide.single_sources reverse pair.left.faceIndex (last, first) reversePositions reverseCoordinates,
    IndexedSide.single_sources forward pair.rightFaceIndex (first, last) forwardPositions forwardCoordinates⟩

/-- Build both indexed output pairs from the two original ordered descendant-side lists.

The second side is traversed in reverse pair order. The returned pairs retain
the supplied coordinate pairs and all four original indexed child sides.
-/
@[expose] def IndexedSeamPair.ofSplitSides {faces : List CoordinateTriangle} {a b middle : Canonical}
    (firstPair : EdgePair middle a faces) (lastPair : EdgePair b middle faces)
    (left right : List (IndexedSide faces))
    (leftPositions : left.map (fun side => side.val.source) = [firstPair.left.faceIndex, lastPair.left.faceIndex])
    (rightPositions : right.map (fun side => side.val.source) = [lastPair.rightFaceIndex, firstPair.rightFaceIndex])
    (leftCoordinates : left.map (fun side => sourceCoordinates faces side.val) = [(a, middle), (middle, b)])
    (rightCoordinates : right.map (fun side => sourceCoordinates faces side.val) = [(b, middle), (middle, a)]) :
    IndexedSeamPair faces × IndexedSeamPair faces := by
  let leftSides := IndexedSide.two left firstPair.left.faceIndex lastPair.left.faceIndex
    (a, middle) (middle, b) leftPositions leftCoordinates
  let rightSides := IndexedSide.two right lastPair.rightFaceIndex firstPair.rightFaceIndex
    (b, middle) (middle, a) rightPositions rightCoordinates
  exact ⟨IndexedSeamPair.ofSides firstPair rightSides.val.2 leftSides.val.1
      leftSides.property.2.1.symm rightSides.property.2.2.1.symm
      rightSides.property.2.2.2.2 leftSides.property.2.2.2.1,
    IndexedSeamPair.ofSides lastPair rightSides.val.1 leftSides.val.2
      leftSides.property.2.2.1.symm rightSides.property.2.1.symm
      rightSides.property.2.2.2.1 leftSides.property.2.2.2.2⟩

/-- The indexed split constructor retains both actual coordinate pairs in their original order. -/
theorem IndexedSeamPair.ofSplitSides_pairs {faces : List CoordinateTriangle} {a b middle : Canonical}
    (firstPair : EdgePair middle a faces) (lastPair : EdgePair b middle faces)
    (left right : List (IndexedSide faces))
    (leftPositions : left.map (fun side => side.val.source) = [firstPair.left.faceIndex, lastPair.left.faceIndex])
    (rightPositions : right.map (fun side => side.val.source) = [lastPair.rightFaceIndex, firstPair.rightFaceIndex])
    (leftCoordinates : left.map (fun side => sourceCoordinates faces side.val) = [(a, middle), (middle, b)])
    (rightCoordinates : right.map (fun side => sourceCoordinates faces side.val) = [(b, middle), (middle, a)]) :
    let result := IndexedSeamPair.ofSplitSides firstPair lastPair left right leftPositions rightPositions
      leftCoordinates rightCoordinates
    ([⟨result.1.first, result.1.last, result.1.pair⟩, ⟨result.2.first, result.2.last, result.2.pair⟩] :
      List (EdgeCandidate faces)) = [⟨middle, a, firstPair⟩, ⟨b, middle, lastPair⟩] := by
  unfold IndexedSeamPair.ofSplitSides IndexedSeamPair.ofSides
  rfl

/-- Each indexed split output takes its original side objects from the supplied lists. -/
theorem IndexedSeamPair.ofSplitSides_sources {faces : List CoordinateTriangle} {a b middle : Canonical}
    (firstPair : EdgePair middle a faces) (lastPair : EdgePair b middle faces)
    (left right : List (IndexedSide faces))
    (leftPositions : left.map (fun side => side.val.source) = [firstPair.left.faceIndex, lastPair.left.faceIndex])
    (rightPositions : right.map (fun side => side.val.source) = [lastPair.rightFaceIndex, firstPair.rightFaceIndex])
    (leftCoordinates : left.map (fun side => sourceCoordinates faces side.val) = [(a, middle), (middle, b)])
    (rightCoordinates : right.map (fun side => sourceCoordinates faces side.val) = [(b, middle), (middle, a)]) :
    let result := IndexedSeamPair.ofSplitSides firstPair lastPair left right leftPositions rightPositions
      leftCoordinates rightCoordinates
    result.1.reverseSide ∈ left ∧ result.2.reverseSide ∈ left ∧
      result.1.forwardSide ∈ right ∧ result.2.forwardSide ∈ right := by
  have leftMem := IndexedSide.two_mem left firstPair.left.faceIndex lastPair.left.faceIndex
    (a, middle) (middle, b) leftPositions leftCoordinates
  have rightMem := IndexedSide.two_mem right lastPair.rightFaceIndex firstPair.rightFaceIndex
    (b, middle) (middle, a) rightPositions rightCoordinates
  unfold IndexedSeamPair.ofSplitSides IndexedSeamPair.ofSides IndexedSeamPair.reverseSide IndexedSeamPair.forwardSide
  exact ⟨leftMem.1, leftMem.2, rightMem.2, rightMem.1⟩

/-- Both split pair outputs exhaust the supplied ordered indexed side lists. -/
theorem IndexedSeamPair.ofSplitSides_sources_eq {faces : List CoordinateTriangle} {a b middle : Canonical}
    (firstPair : EdgePair middle a faces) (lastPair : EdgePair b middle faces)
    (left right : List (IndexedSide faces))
    (leftPositions : left.map (fun side => side.val.source) = [firstPair.left.faceIndex, lastPair.left.faceIndex])
    (rightPositions : right.map (fun side => side.val.source) = [lastPair.rightFaceIndex, firstPair.rightFaceIndex])
    (leftCoordinates : left.map (fun side => sourceCoordinates faces side.val) = [(a, middle), (middle, b)])
    (rightCoordinates : right.map (fun side => sourceCoordinates faces side.val) = [(b, middle), (middle, a)]) :
    let result := IndexedSeamPair.ofSplitSides firstPair lastPair left right leftPositions rightPositions
      leftCoordinates rightCoordinates
    left = [result.1.reverseSide, result.2.reverseSide] ∧
      right = [result.2.forwardSide, result.1.forwardSide] := by
  exact ⟨(IndexedSide.two left firstPair.left.faceIndex lastPair.left.faceIndex
      (a, middle) (middle, b) leftPositions leftCoordinates).property.1,
    (IndexedSide.two right lastPair.rightFaceIndex firstPair.rightFaceIndex
      (b, middle) (middle, a) rightPositions rightCoordinates).property.1⟩

/-- Equal coordinate pairs can carry different original side occurrences.

On two all-coincident face occurrences, the same ordered `EdgePair` admits
two certified indexed seam views with different starting-side indices. Thus
the coordinate pair alone cannot identify which side view was retained.
-/
theorem IndexedSeamPair.forgetful_side_ambiguity (vertex : Canonical) :
    let face : CoordinateTriangle := ⟨vertex, vertex, vertex⟩
    let faces := [face, face]
    ∃ first second : IndexedSeamPair faces,
      (⟨first.first, first.last, first.pair⟩ : EdgeCandidate faces) =
          ⟨second.first, second.last, second.pair⟩ ∧
        first.seam.val.1.first ≠ second.seam.val.1.first := by
  let face : CoordinateTriangle := ⟨vertex, vertex, vertex⟩
  let faces := [face, face]
  let pair : EdgePair vertex vertex faces :=
    ⟨⟨[], face, [face], rfl, vertex, .inl rfl⟩, ⟨[], face, [], rfl, vertex, .inl rfl⟩⟩
  let firstSeam : IndexedSeam faces := by
    refine ⟨(⟨1, 0, 1⟩, ⟨0, 0, 1⟩), rfl, ?_⟩
    intro same
    have impossible : (1 : Fin 2) = 0 := congrArg SewnPrimitiveContacts.SourceEdge.source same
    exact (by decide +kernel : (1 : Fin 2) ≠ 0) impossible
  let secondSeam : IndexedSeam faces := by
    refine ⟨(⟨1, 1, 2⟩, ⟨0, 1, 2⟩), rfl, ?_⟩
    intro same
    have impossible : (1 : Fin 2) = 0 := congrArg SewnPrimitiveContacts.SourceEdge.source same
    exact (by decide +kernel : (1 : Fin 2) ≠ 0) impossible
  let first : IndexedSeamPair faces := ⟨firstSeam, vertex, vertex, pair, rfl, rfl, rfl, rfl, rfl⟩
  let second : IndexedSeamPair faces := ⟨secondSeam, vertex, vertex, pair, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨first, second, rfl, ?_⟩
  change (0 : Fin 3) ≠ 1
  decide +kernel

/-- There is no decoder that recovers every indexed seam side from its coordinate-only pair. -/
theorem IndexedSeamPair.no_forgetful_side_decoder (vertex : Canonical) :
    let face : CoordinateTriangle := ⟨vertex, vertex, vertex⟩
    let faces := [face, face]
    ¬ ∃ decode : EdgeCandidate faces → Fin 3, ∀ seam : IndexedSeamPair faces,
      decode ⟨seam.first, seam.last, seam.pair⟩ = seam.seam.val.1.first := by
  dsimp only
  intro ⟨decode, reads⟩
  obtain ⟨first, second, same, different⟩ := IndexedSeamPair.forgetful_side_ambiguity vertex
  exact different ((reads first).symm.trans ((congrArg decode same).trans (reads second)))

/-- Build both indexed seam pairs from the same selected crossing cache and pair construction. -/
@[expose] def LineCuts.Entry.indexedCrossingSeamPairs {first last : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work) (apex : AffineCut.Apex first last cut.original)
    (branch : cut.classification = .inr (.inr apex)) : IndexedSeamPair work.leaves × IndexedSeamPair work.leaves := by
  let cached := cutCrossingCache cut apex branch
  let pairs := entry.crossingInternalPairs apex branch
  have indices := entry.crossingInternalPairs_sourceIndices apex branch
  have firstCoordinates :
      sourceCoordinates work.leaves (entry.crossingOutputSeam apex branch 0).1 =
        (cached.point 0, cached.point 1) := by
    change sourceCoordinates work.leaves (entry.crossingOutputSource apex branch 0 1) = _
    rw [entry.crossingOutputSource_read apex branch 0 1, cached.point_zero, cached.point_one]
    rfl
  have secondCoordinates :
      sourceCoordinates work.leaves (entry.crossingOutputSeam apex branch 1).1 =
        (cached.original.third, cached.point 0) := by
    change sourceCoordinates work.leaves (entry.crossingOutputSource apex branch 1 2) = _
    rw [entry.crossingOutputSource_read apex branch 1 2, cached.point_zero]
    rfl
  exact ⟨⟨entry.indexedCrossingSeam apex branch 0, cached.point 0, cached.point 1,
      pairs.1, indices.1, indices.2.1, firstCoordinates, rfl, rfl⟩,
    ⟨entry.indexedCrossingSeam apex branch 1, cached.original.third, cached.point 0,
      pairs.2, indices.2.2.1, indices.2.2.2, secondCoordinates, rfl, rfl⟩⟩

/-- Every actual crossing-child side is inherited or belongs to an actual fresh indexed pair.

The inherited side is selected from the original, unrotated parent side trace.
The paired alternative retains the very same cached pair construction used by
`freshIndexedSeamPairs`. No coordinate-based lookup or uniqueness premise is used.
-/
theorem LineCuts.Entry.crossingOutputSide_indexedOrigin {first last : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work) (apex : AffineCut.Apex first last cut.original)
    (branch : cut.classification = .inr (.inr apex)) (child side : Fin 3) :
    let pairs := entry.indexedCrossingSeamPairs apex branch
    (∃ parent : Fin 3, entry.crossingOutputSide apex branch child side ∈ entry.sideSources parent) ∨
      ∃ pair ∈ [pairs.1, pairs.2],
        (entry.crossingOutputSide apex branch child side).val = pair.forwardSide.val ∨
          (entry.crossingOutputSide apex branch child side).val = pair.reverseSide.val := by
  let pairs := entry.indexedCrossingSeamPairs apex branch
  cases entry.crossingOutputSide_origin apex branch child side with
  | inl inherited => exact Or.inl inherited
  | inr fresh =>
      rcases fresh with ⟨seam, same⟩
      revert same
      refine Fin.cases ?_ (Fin.cases ?_ (fun empty => Fin.elim0 empty)) seam
      · intro same
        cases same with
        | inl same => exact Or.inr ⟨pairs.1, List.Mem.head _, Or.inl same⟩
        | inr same => exact Or.inr ⟨pairs.1, List.Mem.head _, Or.inr same⟩
      · intro same
        cases same with
        | inl same => exact Or.inr ⟨pairs.2, List.Mem.tail _ (List.Mem.head _), Or.inl same⟩
        | inr same => exact Or.inr ⟨pairs.2, List.Mem.tail _ (List.Mem.head _), Or.inr same⟩

/-- Classify every output side of one actual line-cut traversal by its selected entry.

An output side is either a descendant of an original indexed side of its
selected entry or one of that entry's two retained fresh crossing pairs. The
selection uses the exact output face position and preserves the side's corner
slot, including repeated coordinates and endpoint cases.
-/
theorem LineCuts.outputSide_indexedOrigin {first last : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts first last faces) (side : IndexedSide work.leaves) :
    let selected := work.selectOutput side.val.source
    let entry := selected.2.2.2.1
    (∃ parent : Fin 3, side ∈ entry.sideSources parent) ∨
      ∃ (apex : AffineCut.Apex first last selected.2.1.original)
        (branch : selected.2.1.classification = .inr (.inr apex)),
        let pairs := entry.indexedCrossingSeamPairs apex branch
        ∃ pair ∈ [pairs.1, pairs.2], side.val = pair.forwardSide.val ∨ side.val = pair.reverseSide.val := by
  let selected := work.selectOutput side.val.source
  let entry := selected.2.2.2.1
  let index := selected.2.2.2.2.val
  have sameFace : side.val.source = (entry.liftLeaf index).val := selected.2.2.2.2.property.symm
  cases branch : selected.2.1.classification with
  | inl onLine =>
      let whole := cutFace_onLine_leaves selected.2.1 onLine branch
      exact Or.inl ⟨side.val.first,
        entry.wholeOutputSide_origin whole side (sameFace.trans (entry.wholeLeaf_faceIndex whole index))⟩
  | inr other =>
      cases other with
      | inl oneSide =>
          let whole := cutFace_oneSide_leaves selected.2.1 oneSide branch
          exact Or.inl ⟨side.val.first,
            entry.wholeOutputSide_origin whole side (sameFace.trans (entry.wholeLeaf_faceIndex whole index))⟩
      | inr apex =>
          let cached := cutCrossingCache selected.2.1 apex branch
          have leaves : selected.2.2.1.val.1 = [cached.children.2.2, cached.children.1, cached.children.2.1] :=
            (congrArg (fun value : Σ leaves, Refinement selected.1 leaves => value.1)
              selected.2.2.1.property).trans (cutFace_crossing_leaves selected.2.1 apex branch)
          let child := crossingOutputChildIndex (index.cast (congrArg List.length leaves))
          have sameSide : side = entry.crossingOutputSide apex branch child side.val.first :=
            entry.crossingOutputSide_of_lift apex branch index side sameFace
          cases entry.crossingOutputSide_indexedOrigin apex branch child side.val.first with
          | inl inherited =>
              rcases inherited with ⟨parent, member⟩
              have retained : side ∈ entry.sideSources parent :=
                Eq.mpr (congrArg (fun occurrence : IndexedSide work.leaves =>
                  occurrence ∈ entry.sideSources parent) sameSide) member
              exact Or.inl ⟨parent, retained⟩
          | inr fresh =>
              rcases fresh with ⟨pair, member, forward | reverse⟩
              · exact Or.inr ⟨apex, branch, pair, member, Or.inl ((congrArg Subtype.val sameSide).trans forward)⟩
              · exact Or.inr ⟨apex, branch, pair, member, Or.inr ((congrArg Subtype.val sameSide).trans reverse)⟩

/-- Each actual output side descends from an input side or is a fresh indexed seam.

The inherited side is the original selected entry's bounded face and corner
occurrence, and its descendants use the ordinary retained side traversal.
Fresh sides are identified against the selected entry's stored crossing pairs.
-/
theorem LineCuts.outputSide_descendant_or_fresh {first last : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts first last faces) (side : IndexedSide work.leaves) :
    (∃ parent : IndexedSide faces, side ∈ work.sideDescendants parent) ∨
      let selected := work.selectOutput side.val.source
      let entry := selected.2.2.2.1
      ∃ (apex : AffineCut.Apex first last selected.2.1.original)
        (branch : selected.2.1.classification = .inr (.inr apex)),
        let pairs := entry.indexedCrossingSeamPairs apex branch
        ∃ pair ∈ [pairs.1, pairs.2], side.val = pair.forwardSide.val ∨ side.val = pair.reverseSide.val := by
  cases work.outputSide_indexedOrigin side with
  | inl inherited =>
      rcases inherited with ⟨parent, member⟩
      let entry := (work.selectOutput side.val.source).2.2.2.1
      refine Or.inl ⟨entry.parentSide parent, ?_⟩
      rw [entry.parentSide_descendants]
      exact member
  | inr fresh => exact Or.inr fresh

/-- A cut-output side with no inherited parent is paired by its actual fresh seam.

The opposite is a distinct indexed occurrence with reversed coordinates. The
non-inheritance condition concerns the selected entry's actual side traces;
it is not a classification of the original triangle's outer boundary.
-/
theorem LineCuts.outputSide_freshNeighbor {first last : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts first last faces) (side : IndexedSide work.leaves)
    (notInherited : ∀ parent : Fin 3,
      side ∉ (work.selectOutput side.val.source).2.2.2.1.sideSources parent) :
    let selected := work.selectOutput side.val.source
    let entry := selected.2.2.2.1
    ∃ (apex : AffineCut.Apex first last selected.2.1.original)
      (branch : selected.2.1.classification = .inr (.inr apex)),
      let pairs := entry.indexedCrossingSeamPairs apex branch
      ∃ pair ∈ [pairs.1, pairs.2], ∃ reverse : Bool,
        side.val = (pair.side reverse).val ∧
          sourceCoordinates work.leaves (pair.oppositeSide reverse).val =
            (sourceCoordinates work.leaves side.val).swap ∧
          side.val ≠ (pair.oppositeSide reverse).val := by
  cases work.outputSide_indexedOrigin side with
  | inl inherited =>
      rcases inherited with ⟨parent, member⟩
      exact (notInherited parent member).elim
  | inr fresh =>
      rcases fresh with ⟨apex, branch, pair, member, forward | reverse⟩
      · refine ⟨apex, branch, pair, member, false, forward, ?_⟩
        rw [forward]
        exact pair.oppositeSide_spec false
      · refine ⟨apex, branch, pair, member, true, reverse, ?_⟩
        rw [reverse]
        exact pair.oppositeSide_spec true

/-- A crossing-child side outside every inherited parent trace has an actual fresh opposite side.

The selected pair is one of the two retained crossing pairs. Its opposite is
the distinct original side occurrence of that same pair, even for coincident
coordinates. This is a local cut result, not global boundary classification.
-/
theorem LineCuts.Entry.crossingOutputSide_freshNeighbor {first last : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work) (apex : AffineCut.Apex first last cut.original)
    (branch : cut.classification = .inr (.inr apex)) (child side : Fin 3)
    (notInherited : ∀ parent : Fin 3,
      entry.crossingOutputSide apex branch child side ∉ entry.sideSources parent) :
    let pairs := entry.indexedCrossingSeamPairs apex branch
    ∃ pair ∈ [pairs.1, pairs.2], ∃ reverse : Bool,
      (entry.crossingOutputSide apex branch child side).val = (pair.side reverse).val ∧
        sourceCoordinates work.leaves (pair.oppositeSide reverse).val =
          (sourceCoordinates work.leaves (entry.crossingOutputSide apex branch child side).val).swap ∧
        (entry.crossingOutputSide apex branch child side).val ≠ (pair.oppositeSide reverse).val := by
  cases entry.crossingOutputSide_indexedOrigin apex branch child side with
  | inl inherited =>
      rcases inherited with ⟨parent, member⟩
      exact (notInherited parent member).elim
  | inr fresh =>
      rcases fresh with ⟨pair, member, same | same⟩
      · refine ⟨pair, member, false, same, ?_⟩
        rw [same]
        exact pair.oppositeSide_spec false
      · refine ⟨pair, member, true, same, ?_⟩
        rw [same]
        exact pair.oppositeSide_spec true

/-- Build a fresh entry block for a retained classification and its original equation. -/
@[expose] def LineCuts.Entry.freshIndexedSeamBlockFor {first last : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work)
    (status : AffineCut.Classification first last cut.original) : status = cut.classification →
    {values : List (IndexedSeamPair work.leaves) //
      (∀ pair ∈ values,
        ∃ (apex : AffineCut.Apex first last cut.original)
          (branch : cut.classification = .inr (.inr apex)) (seam : Fin 2),
          let pairs := entry.indexedCrossingSeamPairs apex branch
          pair = (Fin.cases pairs.1 (Fin.cases pairs.2 Fin.elim0) seam : IndexedSeamPair work.leaves)) ∧
      values.Nodup} := by
  let property (values : List (IndexedSeamPair work.leaves)) : Prop :=
    (∀ pair ∈ values,
      ∃ (apex : AffineCut.Apex first last cut.original)
        (branch : cut.classification = .inr (.inr apex)) (seam : Fin 2),
        let pairs := entry.indexedCrossingSeamPairs apex branch
        pair = (Fin.cases pairs.1 (Fin.cases pairs.2 Fin.elim0) seam : IndexedSeamPair work.leaves)) ∧
      values.Nodup
  exact match (motive := ∀ value : AffineCut.Classification first last cut.original,
        value = cut.classification →
        {values : List (IndexedSeamPair work.leaves) // property values}) status with
    | .inr (.inr apex) => fun same =>
        let branch : cut.classification = .inr (.inr apex) := same.symm
        let pairs := entry.indexedCrossingSeamPairs apex branch
        ⟨[pairs.1, pairs.2], by
          constructor
          · intro pair member
            cases Membership.mem_cons.mp member with
            | inl first => exact ⟨apex, branch, 0, first⟩
            | inr last => exact ⟨apex, branch, 1, Membership.mem_singleton.mp last⟩
          · apply List.Pairwise.cons
            · intro pair member equal
              have samePair : pairs.1 = pairs.2 := equal.trans (Membership.mem_singleton.mp member)
              have sameSide := congrArg (fun value : IndexedSeamPair work.leaves => (value.side false).val) samePair
              have unique := entry.crossingOutputSeam_unique apex branch 0 1 false false sameSide
              exact (by decide +kernel : (0 : Fin 2) ≠ 1) unique.1
            · exact List.Pairwise.cons (fun _ impossible => nomatch impossible) List.Pairwise.nil⟩
    | _ => fun _ => ⟨[], by
          constructor
          · intro _ member; cases member
          · exact List.Pairwise.nil⟩

/-- Retain one fresh entry block with the original crossing selection of each member. -/
@[expose] def LineCuts.Entry.freshIndexedSeamBlockWork {first last : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work) :=
  entry.freshIndexedSeamBlockFor cut.classification rfl

/-- The crossing branch reads the original entry's two fresh pairs in order. -/
private theorem LineCuts.Entry.freshIndexedSeamBlockFor_crossing {first last : Canonical}
    {face : CoordinateTriangle} {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work)
    (status : AffineCut.Classification first last cut.original) (same : status = cut.classification)
    (apex : AffineCut.Apex first last cut.original) (branch : cut.classification = .inr (.inr apex))
    (selected : status = .inr (.inr apex)) :
    (entry.freshIndexedSeamBlockFor status same).val =
      [(entry.indexedCrossingSeamPairs apex branch).1, (entry.indexedCrossingSeamPairs apex branch).2] := by
  cases selected
  rfl

/-- A non-crossing classification contributes no fresh entry pairs. -/
private theorem LineCuts.Entry.freshIndexedSeamBlockFor_noncrossing {first last : Canonical}
    {face : CoordinateTriangle} {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work)
    (status : AffineCut.Classification first last cut.original) (same : status = cut.classification)
    (absent : ∀ apex, status ≠ .inr (.inr apex)) : (entry.freshIndexedSeamBlockFor status same).val = [] := by
  cases status with
  | inl onLine => rfl
  | inr other =>
      cases other with
      | inl oneSide => rfl
      | inr apex => exact (absent apex rfl).elim

/-- Read the fresh indexed pairs retained at one original cut entry. -/
@[expose] def LineCuts.freshIndexedSeamBlock {first last : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts first last faces) (index : Fin faces.length) : List (IndexedSeamPair work.leaves) :=
  (work.select index).entry.freshIndexedSeamBlockWork.val

/-- Enumerate each fresh indexed seam together with its actual coordinate pair work.

The original finite entries and their stored classifications select each
crossing cache once per entry; the two seam views share its computed pairs.
No claim is made about inherited pairs or exterior occurrences.
-/
@[expose] def LineCuts.freshIndexedSeamPairs {first last : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts first last faces) : List (IndexedSeamPair work.leaves) :=
  (List.ofFn work.freshIndexedSeamBlock).flatten

/-- Read the original entry's fresh pairs from its stored classification. -/
private theorem LineCuts.freshIndexedSeamBlock_read {first last : Canonical}
    {faces : List CoordinateTriangle} (work : LineCuts first last faces) (index : Fin faces.length) :
    work.freshIndexedSeamBlock index =
      (let selected := work.select index
       let cut := selected.cut
       let entry := selected.entry
       match branch : cut.classification with
       | .inr (.inr apex) =>
           let pairs := entry.indexedCrossingSeamPairs apex branch
           [pairs.1, pairs.2]
       | _ => []) := by
  dsimp only
  split
  · rename_i apex branch
    exact (work.select index).entry.freshIndexedSeamBlockFor_crossing
      (work.select index).cut.classification rfl apex branch branch
  · rename_i absent
    exact (work.select index).entry.freshIndexedSeamBlockFor_noncrossing
      (work.select index).cut.classification rfl absent

/-- The certified fresh enumeration reads the original ordered classification blocks. -/
theorem LineCuts.freshIndexedSeamPairs_read {first last : Canonical}
    {faces : List CoordinateTriangle} (work : LineCuts first last faces) :
    work.freshIndexedSeamPairs =
      (List.ofFn fun index : Fin faces.length =>
        let selected := work.select index
        let cut := selected.cut
        let entry := selected.entry
        match branch : cut.classification with
        | .inr (.inr apex) =>
            let pairs := entry.indexedCrossingSeamPairs apex branch
            [pairs.1, pairs.2]
        | _ => []).flatten :=
  congrArg List.flatten (OfFn.Basic.ofFn_congr work.freshIndexedSeamBlock_read)

/-- A selected entry's fresh pair is present in the traversal's retained fresh-pair list. -/
theorem LineCuts.Entry.indexedCrossingSeamPairs_mem {first last : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work) (apex : AffineCut.Apex first last cut.original)
    (branch : cut.classification = .inr (.inr apex)) (pair : IndexedSeamPair work.leaves)
    (member : pair ∈ [(entry.indexedCrossingSeamPairs apex branch).1,
      (entry.indexedCrossingSeamPairs apex branch).2]) : pair ∈ work.freshIndexedSeamPairs := by
  unfold LineCuts.freshIndexedSeamPairs
  apply mem_flatten_of_mem ?_ member
  apply OfFn.Basic.mem_ofFn.mpr
  refine ⟨⟨entry.index, entry.index_lt⟩, ?_⟩
  unfold LineCuts.freshIndexedSeamBlock
  rw [entry.select_index]
  exact entry.freshIndexedSeamBlockFor_crossing cut.classification rfl apex branch branch

/-- Each enumerated fresh pair comes from an actual indexed crossing entry of this traversal. -/
theorem LineCuts.freshIndexedSeamPairs_origin {first last : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts first last faces) (pair : IndexedSeamPair work.leaves)
    (member : pair ∈ work.freshIndexedSeamPairs) :
    ∃ index : Fin faces.length,
      let selected := work.select index
      let entry := selected.entry
      ∃ (apex : AffineCut.Apex first last selected.cut.original)
        (branch : selected.cut.classification = .inr (.inr apex)),
        pair = (entry.indexedCrossingSeamPairs apex branch).1 ∨
          pair = (entry.indexedCrossingSeamPairs apex branch).2 := by
  unfold LineCuts.freshIndexedSeamPairs at member
  obtain ⟨block, blockMember, pairMember⟩ := Flatten.block_of_member _ member
  obtain ⟨index, blockEqual⟩ := OfFn.Basic.mem_ofFn.mp blockMember
  rw [← blockEqual] at pairMember
  obtain ⟨apex, branch, seam, selected⟩ :=
    (work.select index).entry.freshIndexedSeamBlockWork.property.1 pair pairMember
  let pairs := (work.select index).entry.indexedCrossingSeamPairs apex branch
  have choices : ∀ seam : Fin 2,
      pair = (Fin.cases pairs.1 (Fin.cases pairs.2 Fin.elim0) seam : IndexedSeamPair work.leaves) →
        pair = pairs.1 ∨ pair = pairs.2 :=
    Fin.cases (fun same => Or.inl same) (Fin.cases (fun same => Or.inr same) (fun empty => Fin.elim0 empty))
  exact ⟨index, apex, branch, choices seam selected⟩

/-- A fresh pair side retains its exact lifted crossing-child face position. -/
theorem LineCuts.Entry.indexedCrossingSeamPair_side_liftedFace {first last : Canonical}
    {face : CoordinateTriangle} {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work) (apex : AffineCut.Apex first last cut.original)
    (branch : cut.classification = .inr (.inr apex)) (seam : Fin 2) (reverse : Bool) :
    let pairs := entry.indexedCrossingSeamPairs apex branch
    let pair : IndexedSeamPair work.leaves := Fin.cases pairs.1 (Fin.cases pairs.2 Fin.elim0) seam
    ∃ index : Fin localWork.val.1.length, (pair.side reverse).val.source = (entry.liftLeaf index).val := by
  let cached := cutCrossingCache cut apex branch
  have leaves : localWork.val.1 = [cached.children.2.2, cached.children.1, cached.children.2.1] :=
    (congrArg (fun value : Σ leaves, Refinement face leaves => value.1) localWork.property).trans
      (cutFace_crossing_leaves cut apex branch)
  refine Fin.cases ?_ (Fin.cases ?_ (fun empty => Fin.elim0 empty)) seam
  · cases reverse with
    | false => exact ⟨(crossingChildOutputIndex (crossingFreshIndex 0 false).1).cast
        (congrArg List.length leaves).symm, rfl⟩
    | true => exact ⟨(crossingChildOutputIndex (crossingFreshIndex 0 true).1).cast
        (congrArg List.length leaves).symm, rfl⟩
  · cases reverse with
    | false => exact ⟨(crossingChildOutputIndex (crossingFreshIndex 1 false).1).cast
        (congrArg List.length leaves).symm, rfl⟩
    | true => exact ⟨(crossingChildOutputIndex (crossingFreshIndex 1 true).1).cast
        (congrArg List.length leaves).symm, rfl⟩

/-- A crossing entry's indexed fresh side identifies its seam and direction. -/
theorem LineCuts.Entry.indexedCrossingSeamPair_side_unique {first last : Canonical}
    {face : CoordinateTriangle} {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work) (apex : AffineCut.Apex first last cut.original)
    (branch : cut.classification = .inr (.inr apex)) (firstSeam lastSeam : Fin 2)
    (firstReverse lastReverse : Bool)
    (same : let pairs := entry.indexedCrossingSeamPairs apex branch
      let firstPair : IndexedSeamPair work.leaves := Fin.cases pairs.1 (Fin.cases pairs.2 Fin.elim0) firstSeam
      let lastPair : IndexedSeamPair work.leaves := Fin.cases pairs.1 (Fin.cases pairs.2 Fin.elim0) lastSeam
      firstPair.side firstReverse = lastPair.side lastReverse) :
    firstSeam = lastSeam ∧ firstReverse = lastReverse := by
  let pairs := entry.indexedCrossingSeamPairs apex branch
  have read (index : Fin 2) (direction : Bool) :
      (((Fin.cases pairs.1 (Fin.cases pairs.2 Fin.elim0) index : IndexedSeamPair work.leaves).side direction)).val =
        (if direction then (entry.crossingOutputSeam apex branch index).2
          else (entry.crossingOutputSeam apex branch index).1) := by
    refine Fin.cases ?_ (Fin.cases ?_ (fun empty => Fin.elim0 empty)) index <;> cases direction <;> rfl
  apply entry.crossingOutputSeam_unique apex branch firstSeam lastSeam firstReverse lastReverse
  exact (read firstSeam firstReverse).symm.trans
    ((congrArg Subtype.val same).trans (read lastSeam lastReverse))

/-- Fresh side selections identify their original input entry, seam and direction.

The entry indices refer to the actual cut traversal, including equal-valued
input faces. The argument uses lifted face positions and crossing child slots,
not coordinate equality.
-/
theorem LineCuts.freshIndexedSelection_unique {first last : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts first last faces) (firstIndex lastIndex : Fin faces.length)
    (firstApex : AffineCut.Apex first last (work.select firstIndex).cut.original)
    (firstBranch : (work.select firstIndex).cut.classification = .inr (.inr firstApex))
    (lastApex : AffineCut.Apex first last (work.select lastIndex).cut.original)
    (lastBranch : (work.select lastIndex).cut.classification = .inr (.inr lastApex))
    (firstSeam lastSeam : Fin 2) (firstReverse lastReverse : Bool)
    (same :
      let firstPairs := (work.select firstIndex).entry.indexedCrossingSeamPairs firstApex firstBranch
      let lastPairs := (work.select lastIndex).entry.indexedCrossingSeamPairs lastApex lastBranch
      let firstPair : IndexedSeamPair work.leaves :=
        Fin.cases firstPairs.1 (Fin.cases firstPairs.2 Fin.elim0) firstSeam
      let lastPair : IndexedSeamPair work.leaves :=
        Fin.cases lastPairs.1 (Fin.cases lastPairs.2 Fin.elim0) lastSeam
      firstPair.side firstReverse = lastPair.side lastReverse) :
    firstIndex = lastIndex ∧ firstSeam = lastSeam ∧ firstReverse = lastReverse := by
  let firstSelected := work.select firstIndex
  let lastSelected := work.select lastIndex
  let firstEntry := firstSelected.entry
  let lastEntry := lastSelected.entry
  obtain ⟨firstChild, firstFace⟩ :=
    firstEntry.indexedCrossingSeamPair_side_liftedFace firstApex firstBranch firstSeam firstReverse
  obtain ⟨lastChild, lastFace⟩ :=
    lastEntry.indexedCrossingSeamPair_side_liftedFace lastApex lastBranch lastSeam lastReverse
  have sameFace := firstFace.symm.trans ((congrArg (fun side : IndexedSide work.leaves => side.val.source) same).trans
    lastFace)
  have sameEntry := firstEntry.liftLeaf_sameEntry lastEntry firstChild lastChild sameFace
  have sameIndex : firstIndex = lastIndex := Fin.ext
    (firstSelected.index_eq.symm.trans (sameEntry.trans lastSelected.index_eq))
  cases sameIndex
  have sameApex : firstApex = lastApex := Sum.inr.inj (Sum.inr.inj (firstBranch.symm.trans lastBranch))
  cases sameApex
  exact ⟨rfl, (work.select firstIndex).entry.indexedCrossingSeamPair_side_unique
    firstApex firstBranch firstSeam lastSeam firstReverse lastReverse same⟩

/-- A fresh entry block retains its original crossing and local seam index. -/
private theorem LineCuts.freshIndexedSeamBlock_origin {first last : Canonical}
    {faces : List CoordinateTriangle} (work : LineCuts first last faces) (index : Fin faces.length)
    (pair : IndexedSeamPair work.leaves) (member : pair ∈ work.freshIndexedSeamBlock index) :
    ∃ (apex : AffineCut.Apex first last (work.select index).cut.original)
      (branch : (work.select index).cut.classification = .inr (.inr apex)) (seam : Fin 2),
      let pairs := (work.select index).entry.indexedCrossingSeamPairs apex branch
      pair = (Fin.cases pairs.1 (Fin.cases pairs.2 Fin.elim0) seam : IndexedSeamPair work.leaves) := by
  exact (work.select index).entry.freshIndexedSeamBlockWork.property.1 pair member

/-- Each entry's fresh block has distinct pair values. -/
private theorem LineCuts.freshIndexedSeamBlock_nodup {first last : Canonical}
    {faces : List CoordinateTriangle} (work : LineCuts first last faces) (index : Fin faces.length) :
    (work.freshIndexedSeamBlock index).Nodup :=
  (work.select index).entry.freshIndexedSeamBlockWork.property.2

/-- Different original cut-entry blocks have disjoint fresh pair values. -/
private theorem LineCuts.freshIndexedSeamBlock_disjoint {first last : Canonical}
    {faces : List CoordinateTriangle} (work : LineCuts first last faces)
    (firstIndex lastIndex : Fin faces.length) (different : firstIndex ≠ lastIndex)
    (pair : IndexedSeamPair work.leaves) (firstMember : pair ∈ work.freshIndexedSeamBlock firstIndex)
    (lastMember : pair ∈ work.freshIndexedSeamBlock lastIndex) : False := by
  obtain ⟨firstApex, firstBranch, firstSeam, firstRead⟩ :=
    work.freshIndexedSeamBlock_origin firstIndex pair firstMember
  obtain ⟨lastApex, lastBranch, lastSeam, lastRead⟩ :=
    work.freshIndexedSeamBlock_origin lastIndex pair lastMember
  have sameSide := (congrArg (fun value : IndexedSeamPair work.leaves => value.side false) firstRead).symm.trans
    (congrArg (fun value : IndexedSeamPair work.leaves => value.side false) lastRead)
  have unique := work.freshIndexedSelection_unique firstIndex lastIndex firstApex firstBranch lastApex lastBranch
    firstSeam lastSeam false false sameSide
  exact different unique.1

/-- Equal sides of enumerated fresh pairs select the same pair and direction.

Both pair witnesses come from the actual traversal's fresh enumeration. This
compares their original entry, local seam and direction; it does not claim
that an arbitrary supplied pair bank has unique list positions.
-/
theorem LineCuts.freshIndexedSeamPairs_side_unique {first last : Canonical}
    {faces : List CoordinateTriangle} (work : LineCuts first last faces)
    (firstPair lastPair : IndexedSeamPair work.leaves)
    (firstMember : firstPair ∈ work.freshIndexedSeamPairs)
    (lastMember : lastPair ∈ work.freshIndexedSeamPairs)
    (firstReverse lastReverse : Bool) (same : firstPair.side firstReverse = lastPair.side lastReverse) :
    firstPair = lastPair ∧ firstReverse = lastReverse := by
  obtain ⟨firstIndex, firstApex, firstBranch, firstChoice⟩ :=
    work.freshIndexedSeamPairs_origin firstPair firstMember
  obtain ⟨lastIndex, lastApex, lastBranch, lastChoice⟩ :=
    work.freshIndexedSeamPairs_origin lastPair lastMember
  let firstPairs := (work.select firstIndex).entry.indexedCrossingSeamPairs firstApex firstBranch
  let lastPairs := (work.select lastIndex).entry.indexedCrossingSeamPairs lastApex lastBranch
  have firstSelection : ∃ seam : Fin 2,
      firstPair = (Fin.cases firstPairs.1 (Fin.cases firstPairs.2 Fin.elim0) seam : IndexedSeamPair work.leaves) := by
    cases firstChoice with
    | inl first => exact ⟨0, first⟩
    | inr last => exact ⟨1, last⟩
  have lastSelection : ∃ seam : Fin 2,
      lastPair = (Fin.cases lastPairs.1 (Fin.cases lastPairs.2 Fin.elim0) seam : IndexedSeamPair work.leaves) := by
    cases lastChoice with
    | inl first => exact ⟨0, first⟩
    | inr last => exact ⟨1, last⟩
  obtain ⟨firstSeam, firstRead⟩ := firstSelection
  obtain ⟨lastSeam, lastRead⟩ := lastSelection
  have sameSelection := (congrArg (fun pair => pair.side firstReverse) firstRead).symm.trans
    (same.trans (congrArg (fun pair => pair.side lastReverse) lastRead))
  obtain ⟨sameIndex, sameSeam, sameDirection⟩ :=
    work.freshIndexedSelection_unique firstIndex lastIndex firstApex firstBranch lastApex lastBranch
      firstSeam lastSeam firstReverse lastReverse sameSelection
  cases sameIndex
  have sameApex : firstApex = lastApex := Sum.inr.inj (Sum.inr.inj (firstBranch.symm.trans lastBranch))
  cases sameApex
  cases sameSeam
  exact ⟨firstRead.trans lastRead.symm, sameDirection⟩

/-- The original fresh-pair list has distinct retained pair occurrences. -/
theorem LineCuts.freshIndexedSeamPairs_nodup {first last : Canonical}
    {faces : List CoordinateTriangle} (work : LineCuts first last faces) :
    work.freshIndexedSeamPairs.Nodup := by
  have tableUnique : (List.ofFn fun index : Fin faces.length => index).Nodup :=
    OfFn.Nodup.nodup_ofFn_of_injective (fun _ _ same => same)
  have flattened := Nodup.flatMap work.freshIndexedSeamBlock tableUnique
    (fun index _ => work.freshIndexedSeamBlock_nodup index)
    (fun firstIndex _ lastIndex _ different pair firstMember lastMember =>
      work.freshIndexedSeamBlock_disjoint firstIndex lastIndex different pair firstMember lastMember)
  have tableRead : (List.ofFn fun index : Fin faces.length => index).map work.freshIndexedSeamBlock =
      List.ofFn work.freshIndexedSeamBlock := OfFn.Basic.map_ofFn
  have flattenedRead : (List.ofFn fun index : Fin faces.length => index).flatMap work.freshIndexedSeamBlock =
      (List.ofFn work.freshIndexedSeamBlock).flatten :=
    (Flatten.flatMap_eq _ work.freshIndexedSeamBlock).trans (congrArg List.flatten tableRead)
  exact Eq.mp (congrArg List.Nodup flattenedRead) flattened

/-- Equal fresh sides identify the exact original pair-list position and direction. -/
theorem LineCuts.freshIndexedSeamPairs_position_unique {first last : Canonical}
    {faces : List CoordinateTriangle} (work : LineCuts first last faces)
    (firstIndex lastIndex : Fin work.freshIndexedSeamPairs.length) (firstReverse lastReverse : Bool)
    (same : (work.freshIndexedSeamPairs[firstIndex.val]'firstIndex.isLt).side firstReverse =
      (work.freshIndexedSeamPairs[lastIndex.val]'lastIndex.isLt).side lastReverse) :
    firstIndex = lastIndex ∧ firstReverse = lastReverse := by
  have unique := work.freshIndexedSeamPairs_side_unique
    (work.freshIndexedSeamPairs[firstIndex.val]'firstIndex.isLt)
    (work.freshIndexedSeamPairs[lastIndex.val]'lastIndex.isLt)
    (List.getElem_mem firstIndex.isLt) (List.getElem_mem lastIndex.isLt) firstReverse lastReverse same
  exact ⟨Fin.ext (Nodup.getElem_index_injective work.freshIndexedSeamPairs_nodup
    firstIndex.isLt lastIndex.isLt unique.1), unique.2⟩

/-- A fresh pair side is disjoint from every inherited side of the same cut entry. -/
theorem LineCuts.Entry.indexedCrossingSeamPair_not_inherited {first last : Canonical}
    {face : CoordinateTriangle} {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work) (apex : AffineCut.Apex first last cut.original)
    (branch : cut.classification = .inr (.inr apex)) (seam : Fin 2) (reverse : Bool) (parent : Fin 3) :
    let pairs := entry.indexedCrossingSeamPairs apex branch
    let pair : IndexedSeamPair work.leaves := Fin.cases pairs.1 (Fin.cases pairs.2 Fin.elim0) seam
    pair.side reverse ∉ entry.sideSources parent := by
  dsimp only
  intro member
  let pairs := entry.indexedCrossingSeamPairs apex branch
  let pair : IndexedSeamPair work.leaves := Fin.cases pairs.1 (Fin.cases pairs.2 Fin.elim0) seam
  have apart := entry.sideSources_disjointCrossingSeam apex branch parent (pair.side reverse) member seam
  have read : ∀ (index : Fin 2) (direction : Bool),
      (((Fin.cases pairs.1 (Fin.cases pairs.2 Fin.elim0) index : IndexedSeamPair work.leaves).side direction)).val =
        (if direction then (entry.crossingOutputSeam apex branch index).2
          else (entry.crossingOutputSeam apex branch index).1) := by
    intro index direction
    refine Fin.cases ?_ (Fin.cases ?_ (fun empty => Fin.elim0 empty)) index <;> cases direction <;> rfl
  have same := read seam reverse
  cases reverse with
  | false => exact apart.1 same
  | true => exact apart.2 same

/-- An actual fresh seam side cannot also descend from an input side of the same cut.

The proof recovers the fresh pair's selected entry from the executable
enumeration, compares original lifted face indices, then uses the local
crossing-side separation for that same entry. No coordinates are compared.
-/
theorem LineCuts.freshIndexedSeamPair_not_descendant {first last : Canonical}
    {faces : List CoordinateTriangle} (work : LineCuts first last faces)
    (pair : IndexedSeamPair work.leaves) (pairMember : pair ∈ work.freshIndexedSeamPairs)
    (reverse : Bool) (parent : IndexedSide faces) : pair.side reverse ∉ work.sideDescendants parent := by
  intro descendant
  obtain ⟨index, apex, branch, choice⟩ := work.freshIndexedSeamPairs_origin pair pairMember
  let selected := work.select index
  let entry := selected.entry
  let pairs := entry.indexedCrossingSeamPairs apex branch
  have selectedPair : ∃ seam : Fin 2,
      pair = (Fin.cases pairs.1 (Fin.cases pairs.2 Fin.elim0) seam : IndexedSeamPair work.leaves) := by
    cases choice with
    | inl first => exact ⟨0, first⟩
    | inr last => exact ⟨1, last⟩
  obtain ⟨seam, samePair⟩ := selectedPair
  let fresh : IndexedSeamPair work.leaves := Fin.cases pairs.1 (Fin.cases pairs.2 Fin.elim0) seam
  have sideEqual : pair.side reverse = fresh.side reverse := congrArg (fun item => item.side reverse) samePair
  rw [sideEqual] at descendant
  let parentSelected := work.select parent.val.source
  let parentEntry := parentSelected.entry
  have inherited : fresh.side reverse ∈ parentEntry.sideSources parent.val.first := descendant
  obtain ⟨parentIndex, parentFace⟩ :=
    parentEntry.sideSources_liftedFace parent.val.first (fresh.side reverse) inherited
  obtain ⟨freshIndex, freshFace⟩ := entry.indexedCrossingSeamPair_side_liftedFace apex branch seam reverse
  have sameEntry := parentEntry.liftLeaf_sameEntry entry parentIndex freshIndex (parentFace.symm.trans freshFace)
  have sameInput : parent.val.source = index := Fin.ext
    (parentSelected.index_eq.symm.trans (sameEntry.trans selected.index_eq))
  have sameTrace : parentEntry.sideSources parent.val.first = entry.sideSources parent.val.first :=
    congrArg (fun position => (work.select position).entry.sideSources parent.val.first) sameInput
  have inheritedHere : fresh.side reverse ∈ entry.sideSources parent.val.first :=
    Eq.mp (congrArg (fun sides => fresh.side reverse ∈ sides) sameTrace) inherited
  exact entry.indexedCrossingSeamPair_not_inherited apex branch seam reverse parent.val.first inheritedHere

/-- Each cut-output side descends from an input side or an enumerated fresh seam pair.

Both alternatives use the original traversal's actual caches: the first uses
its retained side selection and the second its executable fresh-pair list.
No completeness of any supplied input pair bank is assumed.
-/
theorem LineCuts.outputSide_descendant_or_freshPair {first last : Canonical}
    {faces : List CoordinateTriangle} (work : LineCuts first last faces) (side : IndexedSide work.leaves) :
    (∃ parent : IndexedSide faces, side ∈ work.sideDescendants parent) ∨
      ∃ pair ∈ work.freshIndexedSeamPairs, side.val = pair.forwardSide.val ∨ side.val = pair.reverseSide.val := by
  cases work.outputSide_descendant_or_fresh side with
  | inl inherited => exact Or.inl inherited
  | inr fresh =>
      rcases fresh with ⟨apex, branch, pair, member, same⟩
      let entry := (work.selectOutput side.val.source).2.2.2.1
      exact Or.inr ⟨pair, entry.indexedCrossingSeamPairs_mem apex branch pair member, same⟩

/-- Read the indexed seam occurrences from the retained fresh-seam pair work. -/
@[expose] def LineCuts.freshIndexedSeams {first last : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts first last faces) : List (IndexedSeam work.leaves) :=
  work.freshIndexedSeamPairs.map (fun pair => pair.seam)

/-- Read the actual ordered pairs from the same fresh-seam work for pair transport. -/
@[expose] def LineCuts.freshPairCandidates {first last : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts first last faces) : List (EdgeCandidate work.leaves) :=
  work.freshIndexedSeamPairs.map (fun pair => ⟨pair.first, pair.last, pair.pair⟩)

/-- Traverse the original suffix after one selected directed edge occurrence.

Each match uses the original later face and retains its actual list prefix
and suffix. The traversal preserves repeated occurrences separately; an
edge decision is made once per later occurrence.
-/
@[expose] def EdgeLocation.pairsAfter {first last : Canonical} {faces : List CoordinateTriangle}
    (left : EdgeLocation last first faces) (between : List CoordinateTriangle) :
    (remaining : List CoordinateTriangle) → left.after = between ++ remaining → List (EdgePair first last faces)
  | [], _ => []
  | face :: rest, split =>
      let nextSplit : left.after = (between ++ [face]) ++ rest := by
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using split
      let later := left.pairsAfter (between ++ [face]) rest nextSplit
      match edgeDecision first last face with
      | .absent _ => later
      | .found opposite cycle =>
          let right : EdgeLocation first last left.after := ⟨between, face, rest, split, opposite, cycle⟩
          ⟨left, right⟩ :: later

/-- Every returned suffix pair retains the same original left occurrence. -/
theorem EdgeLocation.pairsAfter_left {first last : Canonical} {faces : List CoordinateTriangle}
    (left : EdgeLocation last first faces) (between remaining : List CoordinateTriangle)
    (split : left.after = between ++ remaining) :
    ∀ pair ∈ left.pairsAfter between remaining split, pair.left = left := by
  induction remaining generalizing between with
  | nil =>
      intro pair member
      change pair ∈ [] at member
      nomatch member
  | cons face rest ih =>
      intro pair member
      have nextSplit : left.after = (between ++ [face]) ++ rest := by
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using split
      cases decision : edgeDecision first last face with
      | absent reject =>
          have later : pair ∈ left.pairsAfter (between ++ [face]) rest nextSplit := by
            simpa only [EdgeLocation.pairsAfter, decision] using member
          exact ih (between ++ [face]) nextSplit pair later
      | found opposite cycle =>
          simp only [EdgeLocation.pairsAfter, decision] at member
          cases member with
          | head => rfl
          | tail _ later => exact ih (between ++ [face]) nextSplit pair later

/-- A displayed later opposite edge occurs in the same suffix traversal at its original position.

The supplied intervening list identifies the literal occurrence, even if
other faces have equal coordinates. The returned opposite coordinate is
the unique third coordinate of that directed cyclic face.
-/
theorem EdgeLocation.pairsAfter_complete {first last : Canonical} {faces : List CoordinateTriangle}
    (left : EdgeLocation last first faces) (between prior : List CoordinateTriangle)
    (face : CoordinateTriangle) (after : List CoordinateTriangle) (opposite : Canonical)
    (cycle : CyclicFace face first last opposite)
    (split : left.after = between ++ (prior ++ face :: after)) :
    ∃ pair ∈ left.pairsAfter between (prior ++ face :: after) split,
      pair.right.before = between ++ prior ∧ pair.right.face = face ∧ pair.right.after = after ∧
        pair.right.opposite = opposite := by
  induction prior generalizing between with
  | nil =>
      have atFace : left.after = between ++ face :: after := by
        simpa only [List.nil_append] using split
      cases decision : edgeDecision first last face with
      | absent reject => exact (reject opposite cycle).elim
      | found actual actualCycle =>
          have same := actualCycle.opposite_unique cycle
          let right : EdgeLocation first last left.after := ⟨between, face, after, atFace, actual, actualCycle⟩
          refine ⟨⟨left, right⟩, ?_, ?_⟩
          · simp only [List.nil_append, EdgeLocation.pairsAfter, decision]
            exact List.Mem.head _
          · exact ⟨(List.append_nil _).symm, rfl, rfl, same⟩
  | cons head rest ih =>
      have nextSplit : left.after = (between ++ [head]) ++ (rest ++ face :: after) := by
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using split
      obtain ⟨pair, member, beforeEq, faceEq, afterEq, oppositeEq⟩ := ih (between ++ [head]) nextSplit
      refine ⟨pair, ?_, ?_, faceEq, afterEq, oppositeEq⟩
      · cases decision : edgeDecision first last head with
        | absent reject =>
            simpa only [List.cons_append, EdgeLocation.pairsAfter, decision] using member
        | found actual actualCycle =>
            simp only [List.cons_append, EdgeLocation.pairsAfter, decision]
            exact List.Mem.tail _ member
      · simpa only [List.append_assoc, List.cons_append, List.nil_append] using beforeEq

/-- Traverse original face occurrences and their three cyclic edges in order.

Each selected left face searches its actual remaining suffix. Every returned
pair retains both original positions in the same whole list, including
repeated or degenerate occurrences. This construction alone does not prove
a conforming mesh or the existence of a flippable target-crossing pair.
-/
@[expose] def edgeCandidatesFrom (faces before : List CoordinateTriangle) :
    (remaining : List CoordinateTriangle) → faces = before ++ remaining → List (EdgeCandidate faces)
  | [], _ => []
  | face :: rest, split =>
      let cycle : CyclicFace face face.first face.second face.third := .inl (by cases face; rfl)
      let firstLeft : EdgeLocation face.first face.second faces :=
        ⟨before, face, rest, split, face.third, cycle⟩
      let secondLeft : EdgeLocation face.second face.third faces :=
        ⟨before, face, rest, split, face.first, cycle.rotate⟩
      let thirdLeft : EdgeLocation face.third face.first faces :=
        ⟨before, face, rest, split, face.second, cycle.rotate.rotate⟩
      let firstPairs := firstLeft.pairsAfter [] rest (by rfl)
      let secondPairs := secondLeft.pairsAfter [] rest (by rfl)
      let thirdPairs := thirdLeft.pairsAfter [] rest (by rfl)
      let nextSplit : faces = (before ++ [face]) ++ rest := by
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using split
      let later := edgeCandidatesFrom faces (before ++ [face]) rest nextSplit
      firstPairs.map (fun pair => ⟨face.second, face.first, pair⟩) ++
        secondPairs.map (fun pair => ⟨face.third, face.second, pair⟩) ++
        thirdPairs.map (fun pair => ⟨face.first, face.third, pair⟩) ++ later

/-- The first cyclic edge of a displayed head face retains each matching later occurrence.

The candidate keeps the original left prefix and the matching right face's
intervening prefix and suffix. Coincident coordinates do not merge list occurrences.
-/
theorem edgeCandidatesFrom_first (faces before : List CoordinateTriangle) (head : CoordinateTriangle)
    (between : List CoordinateTriangle) (rightFace : CoordinateTriangle) (after : List CoordinateTriangle)
    (opposite : Canonical) (rightCycle : CyclicFace rightFace head.second head.first opposite)
    (split : faces = before ++ head :: (between ++ rightFace :: after)) :
    ∃ pair : EdgePair head.second head.first faces,
      (⟨head.second, head.first, pair⟩ : EdgeCandidate faces) ∈
        edgeCandidatesFrom faces before (head :: (between ++ rightFace :: after)) split ∧
      pair.left.before = before ∧ pair.left.face = head ∧ pair.left.after = between ++ rightFace :: after ∧
      pair.left.opposite = head.third ∧ pair.right.before = between ∧ pair.right.face = rightFace ∧
      pair.right.after = after ∧ pair.right.opposite = opposite := by
  let cycle : CyclicFace head head.first head.second head.third := .inl (by cases head; rfl)
  let left : EdgeLocation head.first head.second faces :=
    ⟨before, head, between ++ rightFace :: after, split, head.third, cycle⟩
  obtain ⟨pair, member, rightBefore, rightFaceEq, rightAfter, rightOpposite⟩ :=
    left.pairsAfter_complete [] between rightFace after opposite rightCycle (by rfl)
  have leftEq : pair.left = left := left.pairsAfter_left [] _ (by rfl) pair member
  have mapped : (⟨head.second, head.first, pair⟩ : EdgeCandidate faces) ∈
      (left.pairsAfter [] (between ++ rightFace :: after) (by rfl)).map
        (fun item => ⟨head.second, head.first, item⟩) := Map.mem_map_of_mem member
  refine ⟨pair, ?_, ?_, ?_, ?_, ?_, ?_, rightFaceEq, rightAfter, rightOpposite⟩
  · simp only [edgeCandidatesFrom]
    apply Membership.mem_append.mpr
    left
    apply Membership.mem_append.mpr
    left
    exact Membership.mem_append.mpr (.inl mapped)
  · exact congrArg EdgeLocation.before leftEq
  · exact congrArg EdgeLocation.face leftEq
  · exact congrArg EdgeLocation.after leftEq
  · exact congrArg EdgeLocation.opposite leftEq
  · simpa only [List.nil_append] using rightBefore

/-- The second cyclic edge of a displayed head face retains each matching later occurrence. -/
theorem edgeCandidatesFrom_second (faces before : List CoordinateTriangle) (head : CoordinateTriangle)
    (between : List CoordinateTriangle) (rightFace : CoordinateTriangle) (after : List CoordinateTriangle)
    (opposite : Canonical) (rightCycle : CyclicFace rightFace head.third head.second opposite)
    (split : faces = before ++ head :: (between ++ rightFace :: after)) :
    ∃ pair : EdgePair head.third head.second faces,
      (⟨head.third, head.second, pair⟩ : EdgeCandidate faces) ∈
        edgeCandidatesFrom faces before (head :: (between ++ rightFace :: after)) split ∧
      pair.left.before = before ∧ pair.left.face = head ∧ pair.left.after = between ++ rightFace :: after ∧
      pair.left.opposite = head.first ∧ pair.right.before = between ∧ pair.right.face = rightFace ∧
      pair.right.after = after ∧ pair.right.opposite = opposite := by
  let cycle : CyclicFace head head.first head.second head.third := .inl (by cases head; rfl)
  let left : EdgeLocation head.second head.third faces :=
    ⟨before, head, between ++ rightFace :: after, split, head.first, cycle.rotate⟩
  obtain ⟨pair, member, rightBefore, rightFaceEq, rightAfter, rightOpposite⟩ :=
    left.pairsAfter_complete [] between rightFace after opposite rightCycle (by rfl)
  have leftEq : pair.left = left := left.pairsAfter_left [] _ (by rfl) pair member
  have mapped : (⟨head.third, head.second, pair⟩ : EdgeCandidate faces) ∈
      (left.pairsAfter [] (between ++ rightFace :: after) (by rfl)).map
        (fun item => ⟨head.third, head.second, item⟩) := Map.mem_map_of_mem member
  refine ⟨pair, ?_, ?_, ?_, ?_, ?_, ?_, rightFaceEq, rightAfter, rightOpposite⟩
  · simp only [edgeCandidatesFrom]
    apply Membership.mem_append.mpr
    left
    apply Membership.mem_append.mpr
    left
    exact Membership.mem_append.mpr (.inr mapped)
  · exact congrArg EdgeLocation.before leftEq
  · exact congrArg EdgeLocation.face leftEq
  · exact congrArg EdgeLocation.after leftEq
  · exact congrArg EdgeLocation.opposite leftEq
  · simpa only [List.nil_append] using rightBefore

/-- The third cyclic edge of a displayed head face retains each matching later occurrence. -/
theorem edgeCandidatesFrom_third (faces before : List CoordinateTriangle) (head : CoordinateTriangle)
    (between : List CoordinateTriangle) (rightFace : CoordinateTriangle) (after : List CoordinateTriangle)
    (opposite : Canonical) (rightCycle : CyclicFace rightFace head.first head.third opposite)
    (split : faces = before ++ head :: (between ++ rightFace :: after)) :
    ∃ pair : EdgePair head.first head.third faces,
      (⟨head.first, head.third, pair⟩ : EdgeCandidate faces) ∈
        edgeCandidatesFrom faces before (head :: (between ++ rightFace :: after)) split ∧
      pair.left.before = before ∧ pair.left.face = head ∧ pair.left.after = between ++ rightFace :: after ∧
      pair.left.opposite = head.second ∧ pair.right.before = between ∧ pair.right.face = rightFace ∧
      pair.right.after = after ∧ pair.right.opposite = opposite := by
  let cycle : CyclicFace head head.first head.second head.third := .inl (by cases head; rfl)
  let left : EdgeLocation head.third head.first faces :=
    ⟨before, head, between ++ rightFace :: after, split, head.second, cycle.rotate.rotate⟩
  obtain ⟨pair, member, rightBefore, rightFaceEq, rightAfter, rightOpposite⟩ :=
    left.pairsAfter_complete [] between rightFace after opposite rightCycle (by rfl)
  have leftEq : pair.left = left := left.pairsAfter_left [] _ (by rfl) pair member
  have mapped : (⟨head.first, head.third, pair⟩ : EdgeCandidate faces) ∈
      (left.pairsAfter [] (between ++ rightFace :: after) (by rfl)).map
        (fun item => ⟨head.first, head.third, item⟩) := Map.mem_map_of_mem member
  refine ⟨pair, ?_, ?_, ?_, ?_, ?_, ?_, rightFaceEq, rightAfter, rightOpposite⟩
  · simp only [edgeCandidatesFrom]
    apply Membership.mem_append.mpr
    left
    exact Membership.mem_append.mpr (.inr mapped)
  · exact congrArg EdgeLocation.before leftEq
  · exact congrArg EdgeLocation.face leftEq
  · exact congrArg EdgeLocation.after leftEq
  · exact congrArg EdgeLocation.opposite leftEq
  · simpa only [List.nil_append] using rightBefore

/-- Every candidate in the tail traversal remains in the complete head-and-tail traversal. -/
theorem edgeCandidatesFrom_later (faces before : List CoordinateTriangle) (head : CoordinateTriangle)
    (rest : List CoordinateTriangle) (split : faces = before ++ head :: rest)
    (nextSplit : faces = (before ++ [head]) ++ rest) (candidate : EdgeCandidate faces)
    (member : candidate ∈ edgeCandidatesFrom faces (before ++ [head]) rest nextSplit) :
    candidate ∈ edgeCandidatesFrom faces before (head :: rest) split := by
  simp only [edgeCandidatesFrom]
  exact Membership.mem_append.mpr (.inr member)

/-- Every directed cyclic edge of a displayed head face retains each matching later occurrence. -/
theorem edgeCandidatesFrom_head (faces before : List CoordinateTriangle) (head : CoordinateTriangle)
    (between : List CoordinateTriangle) (rightFace : CoordinateTriangle) (after : List CoordinateTriangle)
    (first last leftOpposite rightOpposite : Canonical)
    (leftCycle : CyclicFace head last first leftOpposite)
    (rightCycle : CyclicFace rightFace first last rightOpposite)
    (split : faces = before ++ head :: (between ++ rightFace :: after)) :
    ∃ pair : EdgePair first last faces,
      (⟨first, last, pair⟩ : EdgeCandidate faces) ∈
        edgeCandidatesFrom faces before (head :: (between ++ rightFace :: after)) split ∧
      pair.left.before = before ∧ pair.left.face = head ∧ pair.left.after = between ++ rightFace :: after ∧
      pair.left.opposite = leftOpposite ∧ pair.right.before = between ∧ pair.right.face = rightFace ∧
      pair.right.after = after ∧ pair.right.opposite = rightOpposite := by
  rcases leftCycle with same | same | same
  · cases same
    exact edgeCandidatesFrom_first faces before _ between rightFace after rightOpposite rightCycle split
  · cases same
    exact edgeCandidatesFrom_third faces before _ between rightFace after rightOpposite rightCycle split
  · cases same
    exact edgeCandidatesFrom_second faces before _ between rightFace after rightOpposite rightCycle split

/-- The outer traversal retains a displayed opposite-edge pair at both original list positions.

The leading and intervening lists identify occurrences even when faces or
coordinates coincide. Both cyclic edge presentations and opposite coordinates
are retained; no nondegeneracy or mesh-conformity assumption is needed.
-/
theorem edgeCandidatesFrom_complete (faces before prior : List CoordinateTriangle) (leftFace : CoordinateTriangle)
    (between : List CoordinateTriangle) (rightFace : CoordinateTriangle) (after : List CoordinateTriangle)
    (first last leftOpposite rightOpposite : Canonical)
    (leftCycle : CyclicFace leftFace last first leftOpposite)
    (rightCycle : CyclicFace rightFace first last rightOpposite)
    (split : faces = before ++ (prior ++ leftFace :: (between ++ rightFace :: after))) :
    ∃ pair : EdgePair first last faces,
      (⟨first, last, pair⟩ : EdgeCandidate faces) ∈
        edgeCandidatesFrom faces before (prior ++ leftFace :: (between ++ rightFace :: after)) split ∧
      pair.left.before = before ++ prior ∧ pair.left.face = leftFace ∧
      pair.left.after = between ++ rightFace :: after ∧ pair.left.opposite = leftOpposite ∧
      pair.right.before = between ∧ pair.right.face = rightFace ∧ pair.right.after = after ∧
      pair.right.opposite = rightOpposite := by
  induction prior generalizing before with
  | nil =>
      have headSplit : faces = before ++ leftFace :: (between ++ rightFace :: after) := by
        simpa only [List.nil_append] using split
      obtain ⟨pair, member, leftBefore, leftFaceEq, leftAfter, leftOpp, rightBefore, rightFaceEq,
          rightAfter, rightOpp⟩ := edgeCandidatesFrom_head faces before leftFace between rightFace after
            first last leftOpposite rightOpposite leftCycle rightCycle headSplit
      refine ⟨pair, ?_, ?_, leftFaceEq, leftAfter, leftOpp, rightBefore, rightFaceEq, rightAfter, rightOpp⟩
      · simpa only [List.nil_append] using member
      · simpa only [List.append_nil] using leftBefore
  | cons head rest ih =>
      have nextSplit : faces = (before ++ [head]) ++ (rest ++ leftFace :: (between ++ rightFace :: after)) := by
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using split
      obtain ⟨pair, member, leftBefore, leftFaceEq, leftAfter, leftOpp, rightBefore, rightFaceEq,
          rightAfter, rightOpp⟩ := ih (before ++ [head]) nextSplit
      refine ⟨pair, ?_, ?_, leftFaceEq, leftAfter, leftOpp, rightBefore, rightFaceEq, rightAfter, rightOpp⟩
      · have retained := edgeCandidatesFrom_later faces before head (rest ++ leftFace ::
          (between ++ rightFace :: after)) split nextSplit (⟨first, last, pair⟩ : EdgeCandidate faces) member
        simpa only [List.cons_append] using retained
      · simpa only [List.append_assoc, List.cons_append, List.nil_append] using leftBefore

/-- Enumerate the actual ordered candidate occurrences of a finite face list. -/
@[expose] def edgeCandidates (faces : List CoordinateTriangle) : List (EdgeCandidate faces) :=
  edgeCandidatesFrom faces [] faces (by rfl)

/-- The candidate list covers any displayed ordered pair of opposite directed edge occurrences.

The input split fixes both original positions. The result retains the exact
leading, intervening and trailing lists and both original opposite coordinates,
including equal or degenerate faces.
-/
theorem edgeCandidates_complete (before : List CoordinateTriangle) (leftFace : CoordinateTriangle)
    (between : List CoordinateTriangle) (rightFace : CoordinateTriangle) (after : List CoordinateTriangle)
    (first last leftOpposite rightOpposite : Canonical)
    (leftCycle : CyclicFace leftFace last first leftOpposite)
    (rightCycle : CyclicFace rightFace first last rightOpposite) :
    ∃ pair : EdgePair first last (before ++ leftFace :: (between ++ rightFace :: after)),
      (⟨first, last, pair⟩ : EdgeCandidate (before ++ leftFace :: (between ++ rightFace :: after))) ∈
        edgeCandidates (before ++ leftFace :: (between ++ rightFace :: after)) ∧
      pair.left.before = before ∧ pair.left.face = leftFace ∧
      pair.left.after = between ++ rightFace :: after ∧ pair.left.opposite = leftOpposite ∧
      pair.right.before = between ∧ pair.right.face = rightFace ∧ pair.right.after = after ∧
      pair.right.opposite = rightOpposite := by
  obtain ⟨pair, member, leftBefore, leftFaceEq, leftAfter, leftOpp, rightBefore, rightFaceEq,
      rightAfter, rightOpp⟩ := edgeCandidatesFrom_complete (before ++ leftFace :: (between ++ rightFace :: after))
        [] before leftFace between rightFace after first last leftOpposite rightOpposite leftCycle rightCycle (by rfl)
  refine ⟨pair, ?_, ?_, leftFaceEq, leftAfter, leftOpp, rightBefore, rightFaceEq, rightAfter, rightOpp⟩
  · exact member
  · simpa only [List.nil_append] using leftBefore

end Purelib.Geometry.Triangles.BoxRefinement
