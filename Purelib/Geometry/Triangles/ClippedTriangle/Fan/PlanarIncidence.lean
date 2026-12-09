module

public import Purelib.Geometry.Triangles.ClippedTriangle.Planar.ZeroFaceBoundary
import Purelib.Geometry.Triangles.ClippedTriangle.Planar.ExposedSupport
public import Purelib.Geometry.Triangles.BoxRefinement.IncidenceBoundary
import Purelib.Geometry.Triangles.BoxRefinement.RecoveryBoundaryExclusion
import Purelib.Data.List.Filter
import Purelib.Data.List.Flatten
import Purelib.Data.List.Fold
import Purelib.Data.List.Map
import Purelib.Data.List.OfFn.Basic
import Purelib.Tactic.Ring
import Purelib.Geometry.Triangles.SignedArea

/-! Signed readbacks of the selected leaves of an original planar incidence bank. -/

namespace Purelib.Geometry.Triangles.ClippedTriangle.Fan.PlanarIncidence

open Purelib.Geometry.Triangles.ClippedTriangle.Planar
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Geometry.Triangles.BoxRefinement.IncidenceBoundary
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Topology.Mesh
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)

/-- Read the original endpoints of each indexed side in order. -/
@[expose] public def occurrencePairs {faces : List CoordinateTriangle} (sides : List (IndexedSide faces)) :
    List (Canonical × Canonical) :=
  sides.map fun side => sourceCoordinates faces side.val

/-- A triangle contributes the three directed coordinate pairs of its original cyclic sides. -/
private def cyclicPairs (face : CoordinateTriangle) : List (Canonical × Canonical) :=
  [(face.first, face.second), (face.second, face.third), (face.third, face.first)]

/-- Preserve the original face blocks while filtering and reading their coordinate pairs. -/
private theorem selected_blocks {Index Side : Type} (indices : List Index) (block : Index → List Side)
    (kept : Index → Bool) (test : Side → Bool) (read : Side → Canonical × Canonical)
    (reading : Index → List (Canonical × Canonical))
    (coherent : ∀ index, ∀ side ∈ block index, test side = kept index)
    (pairsRead : ∀ index, (block index).map read = reading index) :
    ((indices.flatMap block).filter test).map read = (indices.filter kept).flatMap reading := by
  induction indices with
  | nil => rfl
  | cons index rest ih =>
      rw [Flatten.flatMap_cons, Filter.filter_append, Map.map_append, ih, Filter.filter_cons]
      have filtered (sides : List Side) (agrees : ∀ side ∈ sides, test side = kept index) :
          sides.filter test = if kept index then sides else [] := by
        induction sides with
        | nil => cases kept index <;> rfl
        | cons head tail remaining =>
            rw [Filter.filter_cons, agrees head (List.Mem.head _),
              remaining (fun side member => agrees side (List.Mem.tail head member))]
            cases kept index <;> rfl
      rw [filtered (block index) (coherent index)]
      cases status : kept index with
      | false => rfl
      | true =>
          change (block index).map read ++ _ = reading index ++ _
          rw [pairsRead]
          rfl

/-- The selected index fold retains the same coordinate occurrences as the vertexwise selected face list. -/
private theorem selected_face_pairs (box : Box) (leaves : List CoordinateTriangle)
    (selected : List (CoordinateTriangle × Nat))
    (readback : ∀ index : Fin leaves.length, selectedIndex selected index.val = true ↔
      VertexwiseContained box (leaves.get index)) :
    occurrencePairs ((faceSides leaves).filter (selectedSide selected)) =
      (leaves.filter fun face => decide (VertexwiseContained box face)).flatMap cyclicPairs := by
  let entries := List.ofFn (fun index : Fin leaves.length => index)
  let block := fun index : Fin leaves.length => List.ofFn (faceSide (faces := leaves) index)
  let read := fun side : IndexedSide leaves => sourceCoordinates leaves side.val
  let keep := fun index : Fin leaves.length => decide (VertexwiseContained box (leaves.get index))
  let pairs := fun index : Fin leaves.length => cyclicPairs (leaves.get index)
  have selection (index : Fin leaves.length) : selectedIndex selected index.val = keep index := by
    cases status : selectedIndex selected index.val with
    | false => exact (decide_eq_false (fun contained => Bool.noConfusion (status.symm.trans
        ((readback index).mpr contained)))).symm
    | true => exact (decide_eq_true ((readback index).mp status)).symm
  have ordered := selected_blocks entries block keep (selectedSide selected) read pairs
    (by
      intro index side member
      obtain ⟨corner, rfl⟩ := OfFn.Basic.mem_ofFn.mp member
      exact selection index)
    (by
      intro index
      change (List.ofFn (faceSide (faces := leaves) index)).map read = _
      rw [OfFn.Basic.map_ofFn]
      have coordinates (corner : Fin 3) :
          read (faceSide (faces := leaves) index corner) = coordinateSide (leaves.get index) corner :=
        (faceSide (faces := leaves) index corner).coordinates
      change List.ofFn (fun corner => read (faceSide (faces := leaves) index corner)) = _
      rw [OfFn.Basic.ofFn_congr coordinates, OfFn.Basic.ofFn_succ, OfFn.Basic.ofFn_succ,
        OfFn.Basic.ofFn_succ, List.ofFn_zero]
      rfl)
  change occurrencePairs ((faceSides leaves).filter (selectedSide selected)) =
    (leaves.filter fun face => decide (VertexwiseContained box face)).flatMap cyclicPairs
  refine ordered.trans ?_
  let getFace := fun index : Fin leaves.length => leaves.get index
  have ordered_faces : entries.map getFace = leaves := by
    unfold entries
    rw [OfFn.Basic.map_ofFn]
    exact OfFn.Basic.ofFn_getElem leaves
  have side_blocks : (entries.filter keep).flatMap pairs =
      ((entries.map getFace).filter fun face => decide (VertexwiseContained box face)).flatMap cyclicPairs := by
    induction entries with
    | nil => rfl
    | cons index rest ih =>
        rw [List.map_cons, Filter.filter_cons, Filter.filter_cons]
        change (if keep index = true then index :: rest.filter keep else rest.filter keep).flatMap pairs =
          (if keep index = true then
            getFace index :: (rest.map getFace).filter (fun face => decide (VertexwiseContained box face))
          else (rest.map getFace).filter (fun face => decide (VertexwiseContained box face))).flatMap cyclicPairs
        by_cases h : keep index = true
        · rw [ite_eq_left h, ite_eq_left h, Flatten.flatMap_cons, Flatten.flatMap_cons, ih]
        · rw [ite_eq_right h, ite_eq_right h]
          exact ih
  exact side_blocks.trans (congrArg (fun faces =>
    (faces.filter fun face => decide (VertexwiseContained box face)).flatMap cyclicPairs) ordered_faces)

/-- Sum a scalar reading of the actual directed side coordinates. -/
private def readSum {faces : List CoordinateTriangle} (read : Canonical × Canonical → Rational)
    (sides : List (IndexedSide faces)) : Rational :=
  (sides.map fun side => read (sourceCoordinates faces side.val)).sum

/-- The indexed reading agrees with the same reading of its ordered coordinate pairs. -/
private theorem readSum_eq_pairFold {faces : List CoordinateTriangle} (read : Canonical × Canonical → Rational)
    (sides : List (IndexedSide faces)) :
    readSum read sides = ((occurrencePairs sides).map read).sum := by
  unfold readSum occurrencePairs
  rw [Map.map_map]
  rfl

/-- The scalar reading of concatenated sides is the sum of their original folds. -/
private theorem readSum_append {faces : List CoordinateTriangle} (read : Canonical × Canonical → Rational)
    (left right : List (IndexedSide faces)) :
    readSum read (left ++ right) = readSum read left + readSum read right := by
  unfold readSum
  rw [Map.map_append, Fold.sum_append (by intro; ring1) (by intros; ring1)]

/-- Selecting from a side permutation preserves the exact sum of its coordinate contributions. -/
private theorem readSum_perm {faces : List CoordinateTriangle} (read : Canonical × Canonical → Rational)
    (keep : IndexedSide faces → Bool) {left right : List (IndexedSide faces)}
    (permutation : List.Perm left right) :
    readSum read (left.filter keep) = readSum read (right.filter keep) := by
  induction permutation with
  | nil => rfl
  | cons side rest ih =>
      rw [Filter.filter_cons, Filter.filter_cons]
      by_cases kept : keep side = true
      · rw [ite_eq_left kept, ite_eq_left kept]
        exact congrArg (fun tail => read (sourceCoordinates faces side.val) + tail) ih
      · rw [ite_eq_right kept, ite_eq_right kept]
        exact ih
  | swap a b rest =>
      rw [Filter.filter_cons, Filter.filter_cons, Filter.filter_cons, Filter.filter_cons]
      by_cases ha : keep a = true <;> by_cases hb : keep b = true
      · rw [ite_eq_left ha, ite_eq_left hb, ite_eq_left hb, ite_eq_left ha]
        change read (sourceCoordinates faces b.val) + (read (sourceCoordinates faces a.val) + _) =
          read (sourceCoordinates faces a.val) + (read (sourceCoordinates faces b.val) + _)
        ring1
      · repeat first | rw [ite_eq_left ha] | rw [ite_eq_right hb]
      · rw [ite_eq_right ha, ite_eq_left hb, ite_eq_right ha]
      · rw [ite_eq_right ha, ite_eq_right hb, ite_eq_right ha]
  | trans _ _ first second => exact first.trans second

/-- Selected loop occurrences vanish for a reading that vanishes at equal endpoints. -/
private theorem readSum_loops {faces : List CoordinateTriangle} (read : Canonical × Canonical → Rational)
    (loops : List (IndexedLoop faces)) (keep : IndexedSide faces → Bool)
    (collapsed : ∀ p : Canonical, read (p, p) = 0) :
    readSum read ((loops.map IndexedLoop.side).filter keep) = 0 := by
  induction loops with
  | nil => rfl
  | cons loop rest ih =>
      change readSum read ((loop.side :: rest.map IndexedLoop.side).filter keep) = 0
      rw [Filter.filter_cons]
      by_cases selected : keep loop.side = true
      · rw [ite_eq_left selected]
        change read (sourceCoordinates faces loop.side.val) + readSum read ((rest.map IndexedLoop.side).filter keep) = 0
        rw [loop.coordinates, collapsed, ih]
        ring1
      · rw [ite_eq_right selected]
        exact ih

/-- Retain only singly selected sides when summing an antisymmetric coordinate reading over indexed seams. -/
private theorem readSum_exposed {faces : List CoordinateTriangle} (read : Canonical × Canonical → Rational)
    (seams : List (IndexedSeamPair faces)) (selected : List (CoordinateTriangle × Nat))
    (opposite : ∀ ends : Canonical × Canonical, read ends.swap + read ends = 0) :
    readSum read ((seams.flatMap (fun seam => [seam.reverseSide, seam.forwardSide])).filter
      (selectedSide selected)) = readSum read (seams.flatMap (exposedSeamSides selected)) := by
  induction seams with
  | nil => rfl
  | cons seam rest ih =>
      rw [Flatten.flatMap_cons, Filter.filter_append, Flatten.flatMap_cons,
        readSum_append, readSum_append, ih, ← selectedSeamSides_eq_filter]
      cases state : seamDisposition selected seam with
      | both =>
          rw [selectedSeamSides, exposedSeamSides, state]
          change (read (sourceCoordinates faces seam.reverseSide.val) +
            (read (sourceCoordinates faces seam.forwardSide.val) + 0)) + _ = 0 + _
          rw [seam.reverseSide_coordinates]
          have zero := opposite (sourceCoordinates faces seam.forwardSide.val)
          calc
            _ = (read (sourceCoordinates faces seam.forwardSide.val).swap +
              read (sourceCoordinates faces seam.forwardSide.val)) +
                readSum read (rest.flatMap (exposedSeamSides selected)) := by ring1
            _ = _ := by rw [zero]
      | forwardOnly => rw [selectedSeamSides, exposedSeamSides, state]
      | reverseOnly => rw [selectedSeamSides, exposedSeamSides, state]
      | neither => rw [selectedSeamSides, exposedSeamSides, state]

/-- Read the surviving sides of the actual transported boundary, seam and loop banks.

The exterior side descendants retain their selected indices. The original
transported indexed seam pairs contribute only their singly selected
occurrence, and collapsed loops do not contribute.
-/
public def survivingSides {faces : List CoordinateTriangle} (boundary : List (IndexedSide faces))
    (seams : List (IndexedSeamPair faces)) (selected : List (CoordinateTriangle × Nat)) :
    List (IndexedSide faces) :=
  boundary.filter (selectedSide selected) ++ seams.flatMap (exposedSeamSides selected)

/-- Any antisymmetric side reading with vanishing loops is computed by the original surviving sides.

The permutation names each original final side occurrence exactly once;
the equality follows from retained reversal and loop geometry.
-/
private theorem readSum_surviving {faces : List CoordinateTriangle} (read : Canonical × Canonical → Rational)
    (boundary : List (IndexedSide faces)) (seams : List (IndexedSeamPair faces)) (loops : List (IndexedLoop faces))
    (selected : List (CoordinateTriangle × Nat))
    (ordering : List.Perm (faceSides faces) (boundary ++ IndexedSeamPair.sideBank seams loops))
    (opposite : ∀ ends : Canonical × Canonical, read ends.swap + read ends = 0)
    (collapsed : ∀ p : Canonical, read (p, p) = 0) :
    readSum read ((faceSides faces).filter (selectedSide selected)) =
      readSum read (survivingSides boundary seams selected) := by
  rw [readSum_perm read (selectedSide selected) ordering, IndexedSeamPair.sideBank_eq,
    Filter.filter_append, Filter.filter_append, readSum_append, readSum_append,
    readSum_exposed read seams selected opposite, readSum_loops read loops (selectedSide selected) collapsed]
  unfold survivingSides
  rw [readSum_append]
  ring1

/-- The signed contribution of one original directed coordinate pair. -/
private def pairArea (ends : Canonical × Canonical) : Rational :=
  CoordinateBoundary.edgeArea ends.1 ends.2

/-- The original cyclic edge fold is the signed area of its vertexwise selected face list. -/
private theorem cyclic_area (leaves : List CoordinateTriangle) :
    ((leaves.flatMap cyclicPairs).map pairArea).sum = CoordinateFan.areaSum leaves := by
  induction leaves with
  | nil => rfl
  | cons head rest ih =>
      rw [Flatten.flatMap_cons, Map.map_append, Fold.sum_append (by intro; ring1) (by intros; ring1), ih]
      have headArea := CoordinateBoundary.triangle_area head.first head.second head.third
      change pairArea (head.first, head.second) + (pairArea (head.second, head.third) +
        (pairArea (head.third, head.first) + 0)) + CoordinateFan.areaSum rest =
          coordinateTriangleArea head.first head.second head.third + CoordinateFan.areaSum rest
      rw [headArea]
      unfold pairArea
      ring1

/-- The signed area of the global vertexwise selection is its actual surviving incidence area.

The exterior side list, original and fresh seam pairs, and loops are the
original leaves' indexed occurrence banks, ordered by the given permutation.
-/
public theorem contained_area_eq_surviving {leaves : List CoordinateTriangle}
    (box : Box) (boundary : List (IndexedSide leaves)) (seams : List (IndexedSeamPair leaves))
    (loops : List (IndexedLoop leaves))
    (ordering : List.Perm (faceSides leaves) (boundary ++ IndexedSeamPair.sideBank seams loops)) :
    let selected := containedOccurrences box leaves
    CoordinateFan.areaSum (selected.map Prod.fst) =
      ((occurrencePairs (survivingSides boundary seams selected)).map
        (fun ends => CoordinateBoundary.edgeArea ends.1 ends.2)).sum := by
  let selected := containedOccurrences box leaves
  have faces := selected_face_pairs box leaves selected (selectedIndex_containedOccurrences box leaves)
  have chosen : selected.map Prod.fst = leaves.filter (fun face => decide (VertexwiseContained box face)) := by
    unfold selected containedOccurrences
    apply containedOccurrences_faces
  have reading := readSum_surviving pairArea boundary seams loops selected ordering
    (by
      intro ends
      unfold pairArea CoordinateBoundary.edgeArea
      dsimp only [Prod.swap]
      simp only [Purelib.Data.Rat.Fraction.Field.div_eq_mul_inv_direct]
      ring1)
    (by
      intro p
      unfold pairArea CoordinateBoundary.edgeArea
      simp only [Purelib.Data.Rat.Fraction.Field.div_eq_mul_inv_direct]
      ring1)
  have before : readSum pairArea ((faceSides leaves).filter (selectedSide selected)) =
      CoordinateFan.areaSum (selected.map Prod.fst) := by
    rw [readSum_eq_pairFold, faces, cyclic_area, chosen]
  exact before.symm.trans (reading.trans (readSum_eq_pairFold pairArea _))

/-- The original selected leaf pairs, ordered first by face and then by cyclic slot. -/
@[expose] public def containedPairs (box : Box) (leaves : List CoordinateTriangle) :
    List (Canonical × Canonical) :=
  occurrencePairs ((faceSides leaves).filter (selectedSide (containedOccurrences box leaves)))

/-- Concatenation preserves the full ordered selection and cyclic readings. -/
public theorem containedPairs_append (box : Box) (first last : List CoordinateTriangle) :
    containedPairs box (first ++ last) = containedPairs box first ++ containedPairs box last := by
  unfold containedPairs
  rw [selected_face_pairs box (first ++ last) _ (selectedIndex_containedOccurrences box (first ++ last)),
    selected_face_pairs box first _ (selectedIndex_containedOccurrences box first),
    selected_face_pairs box last _ (selectedIndex_containedOccurrences box last), Filter.filter_append,
    Flatten.flatMap_append]

/-- A directed pair gives its signed cut contribution when both endpoints lie on the chosen side. -/
@[expose] public def pairCut (box : Box) (side : Fin 4) (cut : Rational) (ends : Canonical × Canonical) : Rational :=
  if sideDistance box side ends.1 = 0 ∧ sideDistance box side ends.2 = 0 then
    (if sideScalar side ends.1 ≤ cut then 1 else 0) -
      (if sideScalar side ends.2 ≤ cut then 1 else 0)
  else 0

/-- The supported-cut side fold reads the exact same coordinate pairs. -/
public theorem supportedScalarCutSum_eq_pairCut {faces : List CoordinateTriangle}
    (box : Box) (side : Fin 4) (cut : Rational) (sides : List (IndexedSide faces)) :
    supportedScalarCutSum box side cut sides = ((occurrencePairs sides).map (pairCut box side cut)).sum := by
  rw [← readSum_eq_pairFold]
  induction sides with
  | nil => rfl
  | cons head tail ih =>
      change supportedScalarCut box side cut head + supportedScalarCutSum box side cut tail =
        pairCut box side cut (sourceCoordinates faces head.val) + readSum (pairCut box side cut) tail
      rw [ih, supportedScalarCut]
      rfl

/-- The supported cut of the global vertexwise selection is its original surviving incidence cut.

Both selected occurrences of each retained seam cancel. The original
surviving indexed side of a one-selected seam is kept in the cut sum.
-/
public theorem contained_cut_eq_surviving {leaves : List CoordinateTriangle}
    (box : Box) (side : Fin 4) (cut : Rational)
    (boundary : List (IndexedSide leaves)) (seams : List (IndexedSeamPair leaves))
    (loops : List (IndexedLoop leaves))
    (ordering : List.Perm (faceSides leaves) (boundary ++ IndexedSeamPair.sideBank seams loops)) :
    let selected := containedOccurrences box leaves
    ((containedPairs box leaves).map (pairCut box side cut)).sum =
      ((occurrencePairs (survivingSides boundary seams selected)).map (pairCut box side cut)).sum := by
  have reversed (ends : Canonical × Canonical) :
      pairCut box side cut ends.swap + pairCut box side cut ends = 0 := by
    unfold pairCut
    dsimp only [Prod.swap]
    by_cases on : sideDistance box side ends.1 = 0 ∧ sideDistance box side ends.2 = 0
    · rw [ite_eq_left on, ite_eq_left ⟨on.2, on.1⟩]
      by_cases first : sideScalar side ends.1 ≤ cut <;> by_cases last : sideScalar side ends.2 ≤ cut
      · rw (config := {transparency := .default})
          [ite_eq_left first, ite_eq_left last]
        ring1
      · rw (config := {transparency := .default})
          [ite_eq_left first, ite_eq_right last]
        ring1
      · rw (config := {transparency := .default})
          [ite_eq_right first, ite_eq_left last]
        ring1
      · rw (config := {transparency := .default})
          [ite_eq_right first, ite_eq_right last]
        ring1
    · have off : ¬ (sideDistance box side ends.2 = 0 ∧ sideDistance box side ends.1 = 0) :=
        fun same => on ⟨same.2, same.1⟩
      rw [ite_eq_right on, ite_eq_right off]
      ring1
  have collapsed (p : Canonical) : pairCut box side cut (p, p) = 0 := by
    unfold pairCut
    dsimp only
    split <;> ring1
  dsimp only
  unfold containedPairs
  rw [← readSum_eq_pairFold, ← readSum_eq_pairFold]
  exact readSum_surviving (pairCut box side cut) boundary seams loops
    (containedOccurrences box leaves) ordering reversed collapsed

/-- A selected original occurrence has both its original endpoints in the closed target box. -/
public theorem selected_contained_endpoints {leaves : List CoordinateTriangle}
    (box : Box) (side : IndexedSide leaves)
    (selected : selectedSide (containedOccurrences box leaves) side = true) :
    box.Contains (sourceCoordinates leaves side.val).1 ∧
      box.Contains (sourceCoordinates leaves side.val).2 := by
  have contained := (selectedIndex_containedOccurrences box leaves side.val.source).mp selected
  rw [side.coordinates]
  revert contained
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun empty => Fin.elim0 empty))) side.val.first
  · exact fun h => ⟨h.1, h.2.1⟩
  · exact fun h => ⟨h.2.1, h.2.2⟩
  · exact fun h => ⟨h.2.2, h.1⟩

/-- The surviving occurrence of a one-selected original seam retains the selected index and side support. -/
private theorem exposed_contained_support {faces : List CoordinateTriangle}
    (box : Box) (proper : box.Proper) (work : LineSequence (boxLines box) faces)
    (seam : IndexedSeamPair work.leaves) (side : IndexedSide work.leaves)
    (exposed : side ∈ exposedSeamSides (containedOccurrences box work.leaves) seam) :
    selectedSide (containedOccurrences box work.leaves) side = true ∧
      ∃ boundary : Fin 4, sideDistance box boundary (sourceCoordinates work.leaves side.val).1 = 0 ∧
        sideDistance box boundary (sourceCoordinates work.leaves side.val).2 = 0 := by
  let selected := containedOccurrences box work.leaves
  have selection := seamDisposition_spec selected seam
  change side ∈ exposedSeamSides selected seam at exposed
  unfold exposedSeamSides at exposed
  cases state : seamDisposition selected seam with
  | both =>
      rw [state] at exposed
      cases exposed
  | neither =>
      rw [state] at exposed
      cases exposed
  | forwardOnly =>
      rw [state] at exposed selection
      have same : side = seam.forwardSide := Membership.mem_singleton.mp exposed
      have inside := (selectedIndex_containedOccurrences box work.leaves seam.forwardSide.val.source).mp selection.1
      have outside (contained : VertexwiseContained box (work.leaves.get seam.reverseSide.val.source)) : False :=
        Bool.noConfusion (selection.2.symm.trans
          ((selectedIndex_containedOccurrences box work.leaves seam.reverseSide.val.source).mpr contained))
      rw [same]
      exact ⟨selection.1, one_selected_seam_support proper work seam (.inl ⟨inside, outside⟩)⟩
  | reverseOnly =>
      rw [state] at exposed selection
      have same : side = seam.reverseSide := Membership.mem_singleton.mp exposed
      have inside := (selectedIndex_containedOccurrences box work.leaves seam.reverseSide.val.source).mp selection.2
      have outside (contained : VertexwiseContained box (work.leaves.get seam.forwardSide.val.source)) : False :=
        Bool.noConfusion (selection.1.symm.trans
          ((selectedIndex_containedOccurrences box work.leaves seam.forwardSide.val.source).mpr contained))
      obtain ⟨boundary, closed⟩ := one_selected_seam_support proper work seam (.inr ⟨inside, outside⟩)
      rw [same, seam.reverseSide_coordinates]
      exact ⟨selection.2, boundary, closed.2, closed.1⟩

/-- Every surviving occurrence of a globally cut interior box lies on an original target side.

The untouched domain-boundary segments must avoid the closed target box.
Each selected boundary descendant would put an endpoint on one such segment.
All other surviving occurrences come from the actual one-selected leaf pairs.
-/
public theorem survivingSides_support {box : Box} {faces : List CoordinateTriangle}
    (proper : box.Proper) (work : LineSequence (boxLines box) faces)
    (outer : List (IndexedSide faces)) (seams : List (IndexedSeamPair work.leaves))
    (distant : ∀ parent ∈ outer, ∀ p : Canonical,
      DiagonalCrossing.SegmentPosition p (sourceCoordinates faces parent.val).1
        (sourceCoordinates faces parent.val).2 → ¬ box.Contains p)
    (side : IndexedSide work.leaves)
    (member : side ∈ survivingSides (work.sideDescendants outer) seams (containedOccurrences box work.leaves)) :
    let ends := sourceCoordinates work.leaves side.val
    (box.Contains ends.1 ∧ box.Contains ends.2) ∧
      ∃ boundary : Fin 4, sideDistance box boundary ends.1 = 0 ∧ sideDistance box boundary ends.2 = 0 := by
  have present := Membership.mem_append.mp member
  rcases present with external | exposed
  · have retained := Filter.mem_filter.mp external
    have inside := selected_contained_endpoints box side retained.2
    have fromOuter := retained.1
    rw [work.sideDescendants_flatMap] at fromOuter
    obtain ⟨parent, inOuter, child⟩ := Flatten.mem_flatMap.mp fromOuter
    obtain ⟨⟨first⟩, _⟩ := work.sideDescendants_positions parent side child
    exact (distant parent inOuter _ first inside.1).elim
  · obtain ⟨seam, _, one⟩ := Flatten.mem_flatMap.mp exposed
    have read := exposed_contained_support box proper work seam side one
    exact ⟨selected_contained_endpoints box side read.1, read.2⟩

end Purelib.Geometry.Triangles.ClippedTriangle.Fan.PlanarIncidence
