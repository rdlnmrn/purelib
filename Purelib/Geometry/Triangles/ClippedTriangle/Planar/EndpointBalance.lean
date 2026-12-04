module

public import Purelib.Geometry.Triangles.ClippedTriangle.Planar.SelectedBoundary
-- The retained seam and loop bank bodies are private to SelectedBoundary; the
-- endpoint proof must inspect those actual occurrence lists for cancellation.
import Purelib.Data.List.Map
import Purelib.Data.List.Filter
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Permutation
import Purelib.Topology.Polygon.Stokes.Relabeling
import Purelib.Tactic.Ring

/-! # Endpoint conservation for selected original occurrences

The sum reads each actual side occurrence at its coherent original corner
labels. It does not identify or reorder sides by their coordinates.
-/

public section

namespace Purelib.Geometry.Triangles.ClippedTriangle.Planar

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Geometry.Triangles.BoxRefinement.IncidenceBoundary
open Purelib.Topology.Mesh (CoordinateTriangulation)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Topology.Polygon

/-- Sum the directed endpoint differences in the supplied occurrence order. -/
@[expose] def endpointSum {n : Nat} (reading : Fin n → Rational) :
    List (Stokes.OrientedEdge n) → Rational
  | [] => 0
  | side :: rest => reading side.finish - reading side.start + endpointSum reading rest

/-- Endpoint sums split over concatenated occurrence banks. -/
theorem endpointSum_append {n : Nat} (reading : Fin n → Rational)
    (first last : List (Stokes.OrientedEdge n)) :
    endpointSum reading (first ++ last) = endpointSum reading first + endpointSum reading last := by
  induction first with
  | nil => change endpointSum reading last = 0 + endpointSum reading last; ring1
  | cons side rest ih =>
    change reading side.finish - reading side.start + endpointSum reading (rest ++ last) = _
    rw [ih]
    change _ = (reading side.finish - reading side.start + endpointSum reading rest) + endpointSum reading last
    ring1

/-- Reordering side occurrences preserves their endpoint sum. -/
theorem endpointSum_perm {n : Nat} (reading : Fin n → Rational) {first last}
    (perm : Stokes.EdgeReordering first last) : endpointSum reading first = endpointSum reading last := by
  induction perm with
  | nil => rfl
  | cons side rest ih => exact congrArg (fun tail => reading side.finish - reading side.start + tail) ih
  | swap first last rest =>
    change reading first.finish - reading first.start + (reading last.finish - reading last.start +
      endpointSum reading rest) = reading last.finish - reading last.start +
      (reading first.finish - reading first.start + endpointSum reading rest)
    ring1
  | trans first last ihFirst ihLast => exact ihFirst.trans ihLast

private theorem endpointSum_triangles {n count : Nat} (reading : Fin n → Rational)
    (faces : Fin count → Stokes.OrientedTriangle n) :
    endpointSum reading (Stokes.triangleEdgeOccurrences faces) = 0 := by
  induction count with
  | zero => rfl
  | succ count ih =>
    rw [show Stokes.triangleEdgeOccurrences faces = (faces 0).boundary ++
        Stokes.triangleEdgeOccurrences (fun index : Fin count => faces index.succ) by
      unfold Stokes.triangleEdgeOccurrences
      rw [OfFn.Basic.ofFn_succ]
      rfl]
    rw [endpointSum_append, ih]
    change (reading (faces 0).second - reading (faces 0).first +
      (reading (faces 0).third - reading (faces 0).second +
      (reading (faces 0).first - reading (faces 0).third + 0))) + 0 = 0
    ring1

private theorem seam_endpoint {faces : List CoordinateTriangle}
    (reading : Fin (CoordinateTriangulation.triangleVertices faces).length → Rational)
    (selected : List (CoordinateTriangle × Nat)) (seam : IndexedSeamPair faces) :
    endpointSum reading ((selectedSeamSides selected seam).map (edge cornerIndex)) =
      endpointSum reading ((exposedSeamSides selected seam).map (edge cornerIndex)) := by
  cases disposition : seamDisposition selected seam with
  | both =>
    rw [selectedSeamSides, exposedSeamSides, disposition]
    have reversed := cornerIndex_seam_edges seam
    change reading (edge cornerIndex seam.reverseSide).finish -
      reading (edge cornerIndex seam.reverseSide).start +
      (reading (edge cornerIndex seam.forwardSide).finish -
      reading (edge cornerIndex seam.forwardSide).start + 0) = 0
    rw [reversed]
    change reading (edge cornerIndex seam.forwardSide).start -
      reading (edge cornerIndex seam.forwardSide).finish +
      (reading (edge cornerIndex seam.forwardSide).finish -
      reading (edge cornerIndex seam.forwardSide).start + 0) = 0
    ring1
  | forwardOnly => rw [selectedSeamSides, exposedSeamSides, disposition]
  | reverseOnly => rw [selectedSeamSides, exposedSeamSides, disposition]
  | neither => rw [selectedSeamSides, exposedSeamSides, disposition]

private theorem seamBank_endpoint {faces : List CoordinateTriangle}
    (reading : Fin (CoordinateTriangulation.triangleVertices faces).length → Rational)
    (selected : List (CoordinateTriangle × Nat)) (pairs : List (IndexedSeamPair faces)) :
    endpointSum reading ((pairs.flatMap (selectedSeamSides selected)).map (edge cornerIndex)) =
      endpointSum reading ((pairs.flatMap (exposedSeamSides selected)).map (edge cornerIndex)) := by
  induction pairs with
  | nil => rfl
  | cons pair rest ih =>
    change endpointSum reading ((selectedSeamSides selected pair ++
      rest.flatMap (selectedSeamSides selected)).map (edge cornerIndex)) =
      endpointSum reading ((exposedSeamSides selected pair ++
      rest.flatMap (exposedSeamSides selected)).map (edge cornerIndex))
    rw [Map.map_append, Map.map_append, endpointSum_append, endpointSum_append,
      seam_endpoint, ih]

private theorem loopBank_endpoint {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original)
    (reading : Fin (CoordinateTriangulation.triangleVertices (boxLineSequence box original).leaves).length → Rational) :
    endpointSum reading (work.loopSides.map (edge cornerIndex)) = 0 := by
  have loops : ∀ item ∈ work.loopSides.map (edge cornerIndex), item.start = item.finish := by
    intro item member
    obtain ⟨side, sideMember, equal⟩ := Map.mem_map.mp member
    unfold FilteredIncidence.loopSides at sideMember
    have source := (Filter.mem_filter.mp sideMember).1
    obtain ⟨loop, _, same⟩ := Map.mem_map.mp source
    cases same
    cases equal
    have coords := loop_coordinates cornerIndex _ cornerIndex_coordinates loop
    exact cornerIndex_coherent loop.side.val.source loop.side.val.source
      loop.side.val.first loop.side.val.last coords
  generalize h : work.loopSides.map (edge cornerIndex) = sides at loops ⊢
  clear h
  induction sides with
  | nil => rfl
  | cons side rest ih =>
    have same := loops side (List.Mem.head rest)
    have tail := ih (fun item member => loops item (List.Mem.tail side member))
    change reading side.finish - reading side.start + endpointSum reading rest = 0
    rw [same, tail]
    ring1

/-- The selected original face sides have zero endpoint coboundary for every vertex reading.

The proof enumerates each selected face's three cyclic slots and then applies
the occurrence-preserving permutation to the original face-side bank.
-/
theorem FilteredIncidence.faceSides_endpoint_zero {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original)
    (reading : Fin (CoordinateTriangulation.triangleVertices (boxLineSequence box original).leaves).length → Rational) :
    endpointSum reading (work.faceSides.map (edge cornerIndex)) = 0 := by
  have reorder := Stokes.EdgeReordering.ofPermutation
    (Permutation.map (edge cornerIndex) work.enumeratedSides_perm_faceSides)
  have zero := endpointSum_triangles reading work.indexedSelectedFace
  rw [← work.enumeratedSides_edges] at zero
  exact (endpointSum_perm reading reorder).symm.trans zero

/-- The original boundary and exposed side occurrences have zero endpoint coboundary.

Both-selected original seam pairs cancel by retained reversal, and retained
loops cancel by their equal endpoint labels. One-sided seams keep their original
direction and multiplicity.
-/
theorem FilteredIncidence.boundary_exposed_endpoint_zero {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original)
    (reading : Fin (CoordinateTriangulation.triangleVertices (boxLineSequence box original).leaves).length → Rational) :
    endpointSum reading ((work.boundarySides ++ work.exposedSides).map (edge cornerIndex)) = 0 := by
  have zero := work.faceSides_endpoint_zero reading
  have reorder := Stokes.EdgeReordering.ofPermutation
    (Permutation.map (edge cornerIndex) work.faceSides_perm_incidenceSides)
  rw [endpointSum_perm reading reorder, work.incidenceSides_eq, work.internalSides_eq,
    Map.map_append, Map.map_append, endpointSum_append, endpointSum_append,
    loopBank_endpoint] at zero
  change endpointSum reading (work.boundarySides.map (edge cornerIndex)) +
    (endpointSum reading ((work.indexed.val.1.flatMap (selectedSeamSides work.selected.val)).map
      (edge cornerIndex)) + 0) = 0 at zero
  rw [seamBank_endpoint] at zero
  change endpointSum reading (work.boundarySides.map (edge cornerIndex)) +
    (endpointSum reading (work.exposedSides.map (edge cornerIndex)) + 0) = 0 at zero
  rw [Map.map_append, endpointSum_append]
  calc
    _ = endpointSum reading (work.boundarySides.map (edge cornerIndex)) +
      (endpointSum reading (work.exposedSides.map (edge cornerIndex)) + 0) := by ring1
    _ = 0 := zero

/-- With no selected original boundary, the actual exposed occurrence bank is balanced.

Every rational vertex reading has vanishing signed endpoint coboundary. The
hypothesis concerns the retained boundary block, not an assumed closed chain.
-/
theorem FilteredIncidence.exposed_endpoint_zero {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) (boundaryEmpty : work.boundarySides = [])
    (reading : Fin (CoordinateTriangulation.triangleVertices (boxLineSequence box original).leaves).length → Rational) :
    endpointSum reading (work.exposedSides.map (edge cornerIndex)) = 0 := by
  have zero := work.boundary_exposed_endpoint_zero reading
  rw [boundaryEmpty, List.nil_append] at zero
  exact zero

end Purelib.Geometry.Triangles.ClippedTriangle.Planar

end
