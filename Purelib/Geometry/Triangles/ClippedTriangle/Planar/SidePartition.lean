module

public import Purelib.Geometry.Triangles.ClippedTriangle.Planar.ExposedSupport
import Purelib.Data.List.Filter
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Nodup

/-! # Partition of exposed original occurrences by box side

Positions in the original exposed bank are filtered in order. A fixed first
supported side resolves ties without identifying coincident occurrences.
-/

public section

namespace Purelib.Geometry.Triangles.ClippedTriangle.Planar

open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Data.List

/-- Both original endpoints of an occurrence have zero distance from a box side. -/
@[expose] def sideSupport {box : Box} {original : CoordinateTriangle}
    (side : IndexedSide (boxLineSequence box original).leaves) (boundary : Fin 4) : Prop :=
  sideDistance box boundary (sourceCoordinates (boxLineSequence box original).leaves side.val).1 = 0 ∧
    sideDistance box boundary (sourceCoordinates (boxLineSequence box original).leaves side.val).2 = 0

private instance {box : Box} {original : CoordinateTriangle}
    (side : IndexedSide (boxLineSequence box original).leaves) (boundary : Fin 4) :
    Decidable (sideSupport side boundary) := by
  unfold sideSupport
  infer_instance

/-- Select the first supporting side in the order bottom, right, top, left.

The last side is the fallback; for an exposed occurrence in a proper box,
the support theorem shows that this fallback is itself supported.
-/
def supportingSide {box : Box} {original : CoordinateTriangle}
    (side : IndexedSide (boxLineSequence box original).leaves) : Fin 4 :=
  if sideSupport side 0 then 0 else if sideSupport side 1 then 1 else
    if sideSupport side 2 then 2 else 3

/-- The first supported side is selected, including at a corner or collapsed edge. -/
theorem supportingSide_first {box : Box} {original : CoordinateTriangle}
    (side : IndexedSide (boxLineSequence box original).leaves) (boundary : Fin 4)
    (supported : sideSupport side boundary)
    (earlier : ∀ candidate : Fin 4, candidate.val < boundary.val → ¬ sideSupport side candidate) :
    supportingSide side = boundary := by
  revert supported earlier
  refine Fin.cases ?_ (fun s => Fin.cases ?_ (fun s => Fin.cases ?_
    (fun s => Fin.cases ?_ (fun empty => Fin.elim0 empty) s) s) s) boundary
  · intro supported earlier
    exact ite_eq_left supported
  · intro supported earlier
    have h0 := earlier 0 (by decide)
    change sideSupport side 1 at supported
    change supportingSide side = 1
    rw [supportingSide, ite_eq_right h0, ite_eq_left supported]
  · intro supported earlier
    have h0 := earlier 0 (by decide)
    have h1 := earlier 1 (by decide)
    change sideSupport side 2 at supported
    change supportingSide side = 2
    rw [supportingSide, ite_eq_right h0, ite_eq_right h1, ite_eq_left supported]
  · intro supported earlier
    have h0 := earlier 0 (by decide)
    have h1 := earlier 1 (by decide)
    have h2 := earlier 2 (by decide)
    change supportingSide side = 3
    rw [supportingSide, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2]

/-- The deterministic side of an exposed occurrence supports both original endpoints. -/
theorem FilteredIncidence.supportingSide_support {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) (proper : box.Proper)
    (side : IndexedSide (boxLineSequence box original).leaves) (member : side ∈ work.exposedSides) :
    sideSupport side (supportingSide side) := by
  have existsSupport : ∃ boundary, sideSupport side boundary :=
    work.exposedSide_same_support proper side member
  by_cases h0 : sideSupport side 0
  · simpa only [supportingSide, ite_eq_left h0] using h0
  · by_cases h1 : sideSupport side 1
    · simpa only [supportingSide, ite_eq_right h0, ite_eq_left h1] using h1
    · by_cases h2 : sideSupport side 2
      · simpa only [supportingSide, ite_eq_right h0, ite_eq_right h1, ite_eq_left h2] using h2
      · have h3 : sideSupport side 3 := by
          obtain ⟨boundary, supported⟩ := existsSupport
          revert supported
          refine Fin.cases ?_ (fun s => Fin.cases ?_ (fun s => Fin.cases ?_
            (fun s => Fin.cases ?_ (fun empty => Fin.elim0 empty) s) s) s) boundary
          · intro supported; exact False.elim (h0 supported)
          · intro supported; exact False.elim (h1 supported)
          · intro supported; exact False.elim (h2 supported)
          · intro supported; exact supported
        simpa only [supportingSide, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2] using h3

/-- The original occurrence at a position in the exposed bank. -/
def FilteredIncidence.exposedAt {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) (index : Fin work.exposedSides.length) :=
  work.exposedSides[index.val]'index.isLt

/-- Reading every original position reconstructs the exposed bank in order. -/
theorem FilteredIncidence.exposedAt_readback {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) :
    (List.ofFn fun index : Fin work.exposedSides.length => work.exposedAt index) = work.exposedSides :=
  OfFn.Basic.ofFn_getElem work.exposedSides

/-- Positions assigned to one box side, in original bank order.

Each position remains an index into the actual original exposed bank, so equal
coordinates and even repeated side values do not merge distinct occurrences.
-/
def FilteredIncidence.sidePositions {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) (boundary : Fin 4) :
    List (Fin work.exposedSides.length) :=
  (List.ofFn fun index : Fin work.exposedSides.length => index).filter
    (fun index => decide (supportingSide (work.exposedAt index) = boundary))

private theorem filter_sublist_direct {α : Type} (predicate : α → Bool) :
    ∀ values : List α, (values.filter predicate).Sublist values
  | [] => .slnil
  | head :: tail => by
      rw [Filter.filter_cons]
      cases predicate head with
      | false => exact .cons head (filter_sublist_direct predicate tail)
      | true => exact .cons_cons head (filter_sublist_direct predicate tail)

/-- A side bank preserves the original order of its retained positions. -/
theorem FilteredIncidence.sidePositions_order {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) (boundary : Fin 4) :
    (work.sidePositions boundary).Sublist (List.ofFn fun index : Fin work.exposedSides.length => index) :=
  filter_sublist_direct _ _

/-- A position belongs to exactly the bank named by its deterministic side. -/
theorem FilteredIncidence.mem_sidePositions {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) (boundary : Fin 4)
    (index : Fin work.exposedSides.length) :
    index ∈ work.sidePositions boundary ↔ supportingSide (work.exposedAt index) = boundary := by
  constructor
  · intro member
    exact of_decide_eq_true (Filter.mem_filter.mp member).2
  · intro equal
    apply Filter.mem_filter.mpr
    exact ⟨OfFn.Basic.mem_ofFn.mpr ⟨index, rfl⟩, decide_eq_true equal⟩

/-- Every original position belongs to one and only one side bank. -/
theorem FilteredIncidence.sidePositions_unique {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) (index : Fin work.exposedSides.length) :
    ∃ boundary : Fin 4, index ∈ work.sidePositions boundary ∧
      ∀ other : Fin 4, index ∈ work.sidePositions other → other = boundary := by
  refine ⟨supportingSide (work.exposedAt index), (work.mem_sidePositions _ _).mpr rfl, ?_⟩
  intro other member
  exact ((work.mem_sidePositions other index).mp member).symm

/-- No original position occurs twice within a side bank. -/
theorem FilteredIncidence.sidePositions_nodup {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) (boundary : Fin 4) :
    (work.sidePositions boundary).Nodup := by
  apply Filter.pairwise_filter
  exact OfFn.Nodup.nodup_ofFn_of_injective (fun _ _ equal => equal)

/-- Each retained position reads the original occurrence with both endpoints supported. -/
theorem FilteredIncidence.sidePositions_support {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) (proper : box.Proper) (boundary : Fin 4)
    (index : Fin work.exposedSides.length) (member : index ∈ work.sidePositions boundary) :
    sideDistance box boundary
      (sourceCoordinates (boxLineSequence box original).leaves (work.exposedAt index).val).1 = 0 ∧
    sideDistance box boundary
      (sourceCoordinates (boxLineSequence box original).leaves (work.exposedAt index).val).2 = 0 := by
  change sideSupport (work.exposedAt index) boundary
  have supported := work.supportingSide_support proper (work.exposedAt index) (List.getElem_mem index.isLt)
  rw [(work.mem_sidePositions boundary index).mp member] at supported
  exact supported

end Purelib.Geometry.Triangles.ClippedTriangle.Planar
