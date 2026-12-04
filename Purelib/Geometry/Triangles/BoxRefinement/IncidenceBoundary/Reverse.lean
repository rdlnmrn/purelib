module

public import Purelib.Geometry.Triangles.BoxRefinement.IncidenceBoundary
public import Purelib.Geometry.Triangles.BoxRefinement.EdgePairing.Indexed
import Purelib.Data.List.Append
import Purelib.Data.List.Flatten
import Purelib.Data.List.Map
import Purelib.Data.List.Nodup
import Purelib.Data.List.OfFn.Basic
import Purelib.Geometry.Triangles.BoxRefinement.RecoveryBoundaryExclusion
import Purelib.Geometry.Triangles.BoxRefinement.FlipIndexed

/-! # Reverse the same original indexed planar incidence -/

namespace Purelib.Geometry.Triangles.BoxRefinement.IncidenceBoundary

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Geometry.Rational (Box)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

variable {count : Nat} {faces : Fin count → CoordinateTriangle}

/-- Reverse a coordinate triangle while keeping its original first vertex. -/
@[expose] public def reverseFace (face : CoordinateTriangle) : CoordinateTriangle :=
  ⟨face.first, face.third, face.second⟩

/-- Reverse vertices at each of the same original face occurrences. -/
@[expose] public def reverseFaces (faces : Fin count → CoordinateTriangle) (face : Fin count) : CoordinateTriangle :=
  reverseFace (faces face)

/-- Reversal swaps the first and third cyclic side slots and preserves the second. -/
private def reverseSlot (slot : Fin 3) : Fin 3 :=
  Fin.cases 2 (Fin.cases 1 (Fin.cases 0 Fin.elim0)) slot

/-- Reversing the original side slot twice restores that same slot. -/
private theorem reverseSlot_twice (slot : Fin 3) : reverseSlot (reverseSlot slot) = slot := by
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun impossible => Fin.elim0 impossible))) slot <;> rfl

/-- Same-face reversal reads the original side's endpoints in the opposite order. -/
private theorem coordinateSide_reverse (face : CoordinateTriangle) (slot : Fin 3) :
    coordinateSide (reverseFace face) (reverseSlot slot) = (coordinateSide face slot).swap := by
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun impossible => Fin.elim0 impossible))) slot <;> rfl

/-- Reverse one indexed side without changing its original face occurrence. -/
public def reverseSide (faces : Fin count → CoordinateTriangle) (side : IndexedSide (List.ofFn faces)) :
    IndexedSide (List.ofFn (reverseFaces faces)) :=
  let bounded : side.val.source.val < count := Nat.lt_of_lt_of_eq side.val.source.isLt OfFn.Basic.length_ofFn
  faceSide ⟨side.val.source.val, Nat.lt_of_lt_of_eq bounded OfFn.Basic.length_ofFn.symm⟩ (reverseSlot side.val.first)

/-- The reversed side carries the same original face index. -/
public theorem reverseSide_index (side : IndexedSide (List.ofFn faces)) :
    (reverseSide faces side).val.source.val = side.val.source.val := by
  unfold reverseSide
  rfl

/-- The reversed bank reads exactly the reversed original coordinates from that same occurrence. -/
public theorem reverseSide_coordinates (side : IndexedSide (List.ofFn faces)) :
    sourceCoordinates (List.ofFn (reverseFaces faces)) (reverseSide faces side).val =
      (sourceCoordinates (List.ofFn faces) side.val).swap := by
  let index : Fin count := ⟨side.val.source.val, Nat.lt_of_lt_of_eq side.val.source.isLt OfFn.Basic.length_ofFn⟩
  rw [(reverseSide faces side).coordinates, side.coordinates]
  have original := OfFn.Basic.getElem_ofFn faces index side.val.source.isLt
  have reversed := OfFn.Basic.getElem_ofFn (reverseFaces faces) index (reverseSide faces side).val.source.isLt
  change coordinateSide ((List.ofFn (reverseFaces faces))[index.val]'_) (reverseSlot side.val.first) =
    (coordinateSide ((List.ofFn faces)[index.val]'_) side.val.first).swap
  rw [original, reversed]
  exact coordinateSide_reverse (faces index) side.val.first

/-- Distinct original occurrences remain distinct after changing vertex order. -/
public theorem reverseSide_injective (faces : Fin count → CoordinateTriangle) :
    Function.Injective (reverseSide faces) := by
  intro left right equal
  apply Subtype.ext
  apply indexedSide_eq_of_indices
  · apply Fin.ext
    exact congrArg (fun entry : IndexedSide (List.ofFn (reverseFaces faces)) => entry.val.source.val) equal
  · have slots := congrArg (fun entry : IndexedSide (List.ofFn (reverseFaces faces)) =>
      reverseSlot entry.val.first) equal
    exact (reverseSlot_twice left.val.first).symm.trans (slots.trans (reverseSlot_twice right.val.first))

/-- Every reversed side is the opposite reading of a definite original indexed side. -/
public theorem reverseSide_surjective (faces : Fin count → CoordinateTriangle) :
    Function.Surjective (reverseSide faces) := by
  intro side
  have bounded : side.val.source.val < count := Nat.lt_of_lt_of_eq side.val.source.isLt OfFn.Basic.length_ofFn
  let original : IndexedSide (List.ofFn faces) :=
    faceSide ⟨side.val.source.val, Nat.lt_of_lt_of_eq bounded OfFn.Basic.length_ofFn.symm⟩ (reverseSlot side.val.first)
  refine ⟨original, Subtype.ext (indexedSide_eq_of_indices _ _ (Fin.ext rfl) ?_)⟩
  exact reverseSlot_twice side.val.first

/-- Reversing an original seam keeps its earlier and later positions and both exact edge occurrences. -/
private theorem reverseSeam_inputs (pair : IndexedSeamPair (List.ofFn faces)) :
    let earlier := reverseSide faces pair.reverseSide
    let later := reverseSide faces pair.forwardSide
    earlier.val.source.val < later.val.source.val ∧
      sourceCoordinates (List.ofFn (reverseFaces faces)) earlier.val =
        (sourceCoordinates (List.ofFn (reverseFaces faces)) later.val).swap := by
  refine ⟨?_, ?_⟩
  · rw [reverseSide_index, reverseSide_index, pair.reverseSide_source, pair.forwardSide_source,
      ← pair.leftIndex, ← pair.rightIndex]
    exact pair.pair.faceIndices_lt
  · rw [reverseSide_coordinates, reverseSide_coordinates, pair.reverseSide_coordinates]

/-- Reverse both original indexed occurrences of one already paired edge. -/
public def reverseSeam (faces : Fin count → CoordinateTriangle) (pair : IndexedSeamPair (List.ofFn faces)) :
    IndexedSeamPair (List.ofFn (reverseFaces faces)) :=
  let inputs := reverseSeam_inputs pair
  IndexedSeamPair.ofOrderedSides (reverseSide faces pair.reverseSide) (reverseSide faces pair.forwardSide)
    inputs.1 inputs.2

/-- The reversed seam's two reads identify the exact original opposite sides. -/
public theorem reverseSeam_sides (pair : IndexedSeamPair (List.ofFn faces)) :
    (reverseSeam faces pair).reverseSide = reverseSide faces pair.reverseSide ∧
      (reverseSeam faces pair).forwardSide = reverseSide faces pair.forwardSide :=
  let inputs := reverseSeam_inputs pair
  IndexedSeamPair.ofOrderedSides_readback (reverseSide faces pair.reverseSide) (reverseSide faces pair.forwardSide)
    inputs.1 inputs.2

/-- Reversing every pair without collapsed loops preserves the same ordered side-bank identities. -/
public theorem reverseSeam_sideBank (seams : List (IndexedSeamPair (List.ofFn faces))) :
    IndexedSeamPair.sideBank (seams.map (reverseSeam faces)) [] =
      (IndexedSeamPair.sideBank seams []).map (reverseSide faces) := by
  rw [IndexedSeamPair.sideBank_eq, IndexedSeamPair.sideBank_eq]
  change (seams.map (reverseSeam faces)).flatMap
    (fun pair : IndexedSeamPair (List.ofFn (reverseFaces faces)) => [pair.reverseSide, pair.forwardSide]) ++ [] =
    (seams.flatMap (fun pair : IndexedSeamPair (List.ofFn faces) =>
      [pair.reverseSide, pair.forwardSide]) ++ []).map (reverseSide faces)
  rw [Append.append_nil, Append.append_nil]
  induction seams with
  | nil => rfl
  | cons pair later ih =>
    change ((reverseSeam faces pair) :: later.map (reverseSeam faces)).flatMap _ = _
    rw [Flatten.flatMap_cons, Flatten.flatMap_cons, Map.map_append, ih]
    rw [(reverseSeam_sides pair).1, (reverseSeam_sides pair).2]
    rfl

/-- Transport the complete loop-free planar incidence to the reversed original faces.

The reversal maps both original boundary and original seam occurrences
in order. Distinct addresses stay distinct, and every reversed side has
an original occurrence in the supplied complete bank.
-/
public theorem reverseIncidence (outer : List (IndexedSide (List.ofFn faces)))
    (seams : List (IndexedSeamPair (List.ofFn faces)))
    (outerDistinct : outer.Nodup) (pairedDistinct : (IndexedSeamPair.sideBank seams []).Nodup)
    (separate : ∀ side ∈ outer, side ∉ IndexedSeamPair.sideBank seams [])
    (complete : ∀ side : IndexedSide (List.ofFn faces), side.CoveredBy outer seams []) :
    let reversedOuter := outer.map (reverseSide faces)
    let reversedSeams := seams.map (reverseSeam faces)
    reversedOuter.Nodup ∧ (IndexedSeamPair.sideBank reversedSeams []).Nodup ∧
      (∀ side ∈ reversedOuter, side ∉ IndexedSeamPair.sideBank reversedSeams []) ∧
      (∀ side : IndexedSide (List.ofFn (reverseFaces faces)), side.CoveredBy reversedOuter reversedSeams []) := by
  have injective := reverseSide_injective faces
  have bankEq := reverseSeam_sideBank seams
  refine ⟨Nodup.nodup_map_of_injective injective outerDistinct, ?_, ?_, ?_⟩
  · rw [bankEq]
    exact Nodup.nodup_map_of_injective injective pairedDistinct
  · intro side member paired
    rw [bankEq] at paired
    obtain ⟨original, inOuter, reading⟩ := Map.mem_map.mp member
    obtain ⟨other, inSeams, otherReading⟩ := Map.mem_map.mp paired
    have same := injective (otherReading.trans reading.symm)
    exact separate original inOuter (same ▸ inSeams)
  · intro side
    obtain ⟨original, reading⟩ := reverseSide_surjective faces side
    have covered := (IndexedSide.coveredBy_iff _ _ _ _).mp (complete original)
    apply (IndexedSide.coveredBy_iff _ _ _ _).mpr
    cases covered with
    | inl member => exact Or.inl (Map.mem_map.mpr ⟨original, member, reading⟩)
    | inr internal =>
      have originalMember := IndexedSeamPair.sideBank_mem seams [] original internal
      have transported : side ∈ IndexedSeamPair.sideBank (seams.map (reverseSeam faces)) [] := by
        rw [bankEq]
        exact Map.mem_map.mpr ⟨original, originalMember, reading⟩
      exact Or.inr (IndexedSeamPair.sideBank_origin _ [] side transported)

/-- Reversal of the same original outer segments preserves their exclusion from the closed target. -/
public theorem reverseOuter_distant (outer : List (IndexedSide (List.ofFn faces))) (target : Box)
    (distant : ∀ edge ∈ outer, ∀ p : Canonical,
      DiagonalCrossing.SegmentPosition p (sourceCoordinates (List.ofFn faces) edge.val).1
        (sourceCoordinates (List.ofFn faces) edge.val).2 → ¬ target.Contains p) :
    ∀ edge ∈ outer.map (reverseSide faces), ∀ p : Canonical,
      DiagonalCrossing.SegmentPosition p (sourceCoordinates (List.ofFn (reverseFaces faces)) edge.val).1
        (sourceCoordinates (List.ofFn (reverseFaces faces)) edge.val).2 → ¬ target.Contains p := by
  intro edge member point read
  obtain ⟨original, originalMember, rfl⟩ := Map.mem_map.mp member
  rw [reverseSide_coordinates] at read
  exact distant original originalMember point read.reverse

end Purelib.Geometry.Triangles.BoxRefinement.IncidenceBoundary
