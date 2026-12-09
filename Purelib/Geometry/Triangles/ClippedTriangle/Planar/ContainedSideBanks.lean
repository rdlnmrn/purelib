module

public import Purelib.Geometry.Triangles.ClippedTriangle.Planar.ContainedBoundaryArea
import Purelib.Geometry.Triangles.ClippedTriangle.Planar.ContainedFlux
import Purelib.Algebra.Group.Basic
import Purelib.Data.List.Filter
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Permutation
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Geometry.Triangles.SignedArea

/-! # Side banks of a contained original triangle

The ordered positions in the combined original boundary and exposed banks are
assigned to the first supporting box side. -/

public section

namespace Purelib.Geometry.Triangles.ClippedTriangle.Planar

open Purelib.Data.List
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Geometry.Triangles
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Geometry.Triangles.BoxRefinement.IncidenceBoundary
open Purelib.Geometry.Triangles.Crossing (side)
open Purelib.Geometry.Triangles.Crossing.Chain (point)
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- The original boundary and exposed occurrences, in their original combined order. -/
abbrev FilteredIncidence.combinedSides {box : Box} {face : CoordinateTriangle}
    (work : FilteredIncidence box face) := work.boundarySides ++ work.exposedSides

/-- Read the original occurrence at a position in the combined bank. -/
def FilteredIncidence.combinedAt {box : Box} {face : CoordinateTriangle}
    (work : FilteredIncidence box face) (index : Fin work.combinedSides.length) :=
  work.combinedSides[index.val]'index.isLt

/-- Reading the original positions recovers the combined bank in order. -/
theorem FilteredIncidence.combinedAt_readback {box : Box} {face : CoordinateTriangle}
    (work : FilteredIncidence box face) :
    (List.ofFn fun index : Fin work.combinedSides.length => work.combinedAt index) =
      work.combinedSides :=
  OfFn.Basic.ofFn_getElem work.combinedSides

/-- Positions selected for a box side, retaining their original order and identity. -/
def FilteredIncidence.combinedPositions {box : Box} {face : CoordinateTriangle}
    (work : FilteredIncidence box face) (boundary : Fin 4) :
    List (Fin work.combinedSides.length) :=
  (List.ofFn fun index : Fin work.combinedSides.length => index).filter
    (fun index => decide (supportingSide (work.combinedAt index) = boundary))

/-- The bank selected from the actual combined positions for one box side. -/
def FilteredIncidence.combinedBank {box : Box} {face : CoordinateTriangle}
    (work : FilteredIncidence box face) (boundary : Fin 4) :=
  (work.combinedPositions boundary).map work.combinedAt

/-- A position belongs exactly to its selected side's bank. -/
theorem FilteredIncidence.mem_combinedPositions {box : Box} {face : CoordinateTriangle}
    (work : FilteredIncidence box face) (boundary : Fin 4)
    (index : Fin work.combinedSides.length) :
    index ∈ work.combinedPositions boundary ↔ supportingSide (work.combinedAt index) = boundary := by
  constructor
  · intro member
    exact of_decide_eq_true (Filter.mem_filter.mp member).2
  · intro equal
    exact Filter.mem_filter.mpr ⟨OfFn.Basic.mem_ofFn.mpr ⟨index, rfl⟩, decide_eq_true equal⟩

private theorem filter_sublist_direct {α : Type} (predicate : α → Bool) :
    ∀ values : List α, (values.filter predicate).Sublist values
  | [] => .slnil
  | head :: tail => by
      rw [Filter.filter_cons]
      cases predicate head with
      | false => exact .cons head (filter_sublist_direct predicate tail)
      | true => exact .cons_cons head (filter_sublist_direct predicate tail)

/-- Filtering positions retains their original combined-list order. -/
theorem FilteredIncidence.combinedPositions_order {box : Box} {face : CoordinateTriangle}
    (work : FilteredIncidence box face) (boundary : Fin 4) :
    (work.combinedPositions boundary).Sublist
      (List.ofFn fun index : Fin work.combinedSides.length => index) :=
  filter_sublist_direct _ _

/-- Each original position belongs to precisely its one selected side bank. -/
theorem FilteredIncidence.combinedPositions_unique {box : Box} {face : CoordinateTriangle}
    (work : FilteredIncidence box face) (index : Fin work.combinedSides.length) :
    ∃ boundary : Fin 4, index ∈ work.combinedPositions boundary ∧
      ∀ other : Fin 4, index ∈ work.combinedPositions other → other = boundary := by
  refine ⟨supportingSide (work.combinedAt index), (work.mem_combinedPositions _ _).mpr rfl, ?_⟩
  intro other member
  exact ((work.mem_combinedPositions other index).mp member).symm

/-- Every combined occurrence has a supporting side under the original containment witnesses. -/
theorem FilteredIncidence.combined_same_support {box : Box} {face : CoordinateTriangle}
    (work : FilteredIncidence box face) (proper : box.Proper)
    (corners : ∀ i : Fin 4, FaceContains face (point (Corners.sideStart box i)))
    (nonzero : coordinateTriangleArea face.first face.second face.third ≠ 0)
    (item : IndexedSide (boxLineSequence box face).leaves) (member : item ∈ work.combinedSides) :
    ∃ boundary : Fin 4, sideSupport item boundary := by
  have cases := Membership.mem_append.mp member
  cases cases with
  | inl boundary => exact work.contained_boundary_same_support proper corners nonzero item boundary
  | inr exposed =>
      exact ⟨supportingSide item, work.supportingSide_support proper item exposed⟩

/-- The first selected side supports each occurrence of the combined original bank. -/
theorem FilteredIncidence.combined_selected_support {box : Box} {face : CoordinateTriangle}
    (work : FilteredIncidence box face) (proper : box.Proper)
    (corners : ∀ i : Fin 4, FaceContains face (point (Corners.sideStart box i)))
    (nonzero : coordinateTriangleArea face.first face.second face.third ≠ 0)
    (item : IndexedSide (boxLineSequence box face).leaves) (member : item ∈ work.combinedSides) :
    sideSupport item (supportingSide item) := by
  have cases := Membership.mem_append.mp member
  cases cases with
  | inr exposed => exact work.supportingSide_support proper item exposed
  | inl boundary =>
      have existsSupport := work.contained_boundary_same_support proper corners nonzero item boundary
      let _ : (i : Fin 4) → Decidable (sideSupport item i) := fun i => by unfold sideSupport; infer_instance
      by_cases h0 : sideSupport item 0
      · have selected := supportingSide_first item 0 h0 (by
          intro i less
          omega0)
        rw [selected]
        exact h0
      · by_cases h1 : sideSupport item 1
        · have selected := supportingSide_first item 1 h1 (by
            intro i less
            have equal : i = 0 := Fin.ext (by omega0)
            cases equal
            exact h0)
          rw [selected]
          exact h1
        · by_cases h2 : sideSupport item 2
          · have selected := supportingSide_first item 2 h2 (by
              intro i less
              by_cases zero : i.val = 0
              · have equal : i = 0 := Fin.ext zero
                cases equal
                exact h0
              · have equal : i = 1 := Fin.ext (by omega0)
                cases equal
                exact h1)
            rw [selected]
            exact h2
          · have h3 : sideSupport item 3 := by
              obtain ⟨i, supported⟩ := existsSupport
              revert supported
              refine Fin.cases ?_ (fun s => Fin.cases ?_ (fun s => Fin.cases ?_
                (fun s => Fin.cases ?_ (fun empty => Fin.elim0 empty) s) s) s) i
              · exact fun h => False.elim (h0 h)
              · exact fun h => False.elim (h1 h)
              · exact fun h => False.elim (h2 h)
              · exact fun h => h
            have selected := supportingSide_first item 3 h3 (by
              intro i less
              by_cases zero : i.val = 0
              · have equal : i = 0 := Fin.ext zero
                cases equal
                exact h0
              · by_cases one : i.val = 1
                · have equal : i = 1 := Fin.ext one
                  cases equal
                  exact h1
                · have equal : i = 2 := Fin.ext (by omega0)
                  cases equal
                  exact h2)
            rw [selected]
            exact h3

private theorem groupFour {α : Type} (key : α → Fin 4) : ∀ entries : List α,
    List.Perm entries
      (entries.filter (fun x => decide (key x = 0)) ++
       entries.filter (fun x => decide (key x = 1)) ++
       entries.filter (fun x => decide (key x = 2)) ++
       entries.filter (fun x => decide (key x = 3)))
  | [] => .nil
  | head :: tail => by
      have ih := groupFour key tail
      have branch : ∀ i : Fin 4, key head = i →
          List.Perm (head :: tail)
            ((head :: tail).filter (fun x => decide (key x = 0)) ++
             (head :: tail).filter (fun x => decide (key x = 1)) ++
             (head :: tail).filter (fun x => decide (key x = 2)) ++
             (head :: tail).filter (fun x => decide (key x = 3))) := by
        intro i
        refine Fin.cases ?_ (fun a => Fin.cases ?_ (fun b => Fin.cases ?_
          (fun c => Fin.cases ?_ (fun empty => Fin.elim0 empty) c) b) a) i
        · intro equal
          simp only [Filter.filter_cons, equal, -eq_self]
          change List.Perm (head :: tail) ((head :: tail.filter (fun x => decide (key x = 0))) ++
            tail.filter (fun x => decide (key x = 1)) ++
            tail.filter (fun x => decide (key x = 2)) ++
            tail.filter (fun x => decide (key x = 3)))
          exact .cons head ih
        · intro equal
          simp only [Filter.filter_cons, equal, -eq_self]
          change List.Perm (head :: tail) ((tail.filter (fun x => decide (key x = 0))) ++
            (head :: tail.filter (fun x => decide (key x = 1))) ++
            (tail.filter (fun x => decide (key x = 2))) ++
            (tail.filter (fun x => decide (key x = 3))))
          exact (List.Perm.cons head ih).trans (by
            simpa only [Append.append_assoc, List.cons_append] using
              Permutation.move_head head
                (tail.filter (fun x => decide (key x = 0)))
                (tail.filter (fun x => decide (key x = 1)) ++
                 tail.filter (fun x => decide (key x = 2)) ++
                 tail.filter (fun x => decide (key x = 3))))
        · intro equal
          simp only [Filter.filter_cons, equal, -eq_self]
          change List.Perm (head :: tail) ((tail.filter (fun x => decide (key x = 0))) ++
            (tail.filter (fun x => decide (key x = 1))) ++
            (head :: tail.filter (fun x => decide (key x = 2))) ++
            (tail.filter (fun x => decide (key x = 3))))
          exact (List.Perm.cons head ih).trans (by
            simpa only [Append.append_assoc, List.cons_append] using
              Permutation.move_head head
                (tail.filter (fun x => decide (key x = 0)) ++
                 tail.filter (fun x => decide (key x = 1)))
                (tail.filter (fun x => decide (key x = 2)) ++
                 tail.filter (fun x => decide (key x = 3))))
        · intro equal
          simp only [Filter.filter_cons, equal, -eq_self]
          change List.Perm (head :: tail) ((tail.filter (fun x => decide (key x = 0))) ++
            (tail.filter (fun x => decide (key x = 1))) ++
            (tail.filter (fun x => decide (key x = 2))) ++
            (head :: tail.filter (fun x => decide (key x = 3))))
          exact (List.Perm.cons head ih).trans (by
            simpa only [Append.append_assoc, List.cons_append] using
              Permutation.move_head head
                (tail.filter (fun x => decide (key x = 0)) ++
                 tail.filter (fun x => decide (key x = 1)) ++
                 tail.filter (fun x => decide (key x = 2)))
                (tail.filter (fun x => decide (key x = 3))))
      exact branch (key head) rfl

/-- The four ordered banks preserve every combined original occurrence and multiplicity. -/
theorem FilteredIncidence.combinedBank_partition {box : Box} {face : CoordinateTriangle}
    (work : FilteredIncidence box face) :
    List.Perm work.combinedSides
      (work.combinedBank 0 ++ work.combinedBank 1 ++ work.combinedBank 2 ++ work.combinedBank 3) := by
  have grouped := groupFour (fun index : Fin work.combinedSides.length =>
    supportingSide (work.combinedAt index)) (List.ofFn fun index : Fin work.combinedSides.length => index)
  have mapped := Permutation.map work.combinedAt grouped
  rw [OfFn.Basic.map_ofFn] at mapped
  change List.Perm (List.ofFn fun index : Fin work.combinedSides.length => work.combinedAt index) _ at mapped
  rw [work.combinedAt_readback, Map.map_append, Map.map_append, Map.map_append] at mapped
  exact mapped

/-- Each occurrence in a combined bank is supported by that bank's box side. -/
theorem FilteredIncidence.combinedBank_support {box : Box} {face : CoordinateTriangle}
    (work : FilteredIncidence box face) (proper : box.Proper)
    (corners : ∀ i : Fin 4, FaceContains face (point (Corners.sideStart box i)))
    (nonzero : coordinateTriangleArea face.first face.second face.third ≠ 0)
    (boundary : Fin 4) (item : IndexedSide (boxLineSequence box face).leaves)
    (member : item ∈ work.combinedBank boundary) : sideSupport item boundary := by
  obtain ⟨index, selected, rfl⟩ := Map.mem_map.mp member
  have support := work.combined_selected_support proper corners nonzero (work.combinedAt index)
    (List.getElem_mem index.isLt)
  rw [(work.mem_combinedPositions boundary index).mp selected] at support
  exact support

private theorem bank_edge_support {box : Box} {face : CoordinateTriangle}
    (work : FilteredIncidence box face) (proper : box.Proper)
    (corners : ∀ i : Fin 4, FaceContains face (point (Corners.sideStart box i)))
    (nonzero : coordinateTriangleArea face.first face.second face.third ≠ 0)
    (boundary : Fin 4) (item : IndexedSide (boxLineSequence box face).leaves)
    (member : item ∈ work.combinedBank boundary) :
    sideDistance box boundary (boundaryCoordinates box face (edge cornerIndex item).start) = 0 ∧
    sideDistance box boundary (boundaryCoordinates box face (edge cornerIndex item).finish) = 0 := by
  have support := work.combinedBank_support proper corners nonzero boundary item member
  have reading := edge_coordinates cornerIndex (boundaryCoordinates box face) cornerIndex_coordinates item
  have first := congrArg Prod.fst reading
  have last := congrArg Prod.snd reading
  change sideDistance box boundary (sourceCoordinates _ item.val).1 = 0 ∧
    sideDistance box boundary (sourceCoordinates _ item.val).2 = 0 at support
  rw [← first, ← last] at support
  exact support

/-- Construct the four actual original-occurrence banks for a contained triangle.

The original positions are filtered by their first supporting side and mapped
back to the same indexed occurrences. The permutation preserves all repeated
occurrences, including zero-length edges and corner ties.
-/
def FilteredIncidence.containedBoundaryBanks {box : Box} {face : CoordinateTriangle}
    (work : FilteredIncidence box face) (proper : box.Proper)
    (corners : ∀ i : Fin 4, FaceContains face (point (Corners.sideStart box i)))
    (nonzero : coordinateTriangleArea face.first face.second face.third ≠ 0) : BoundaryBanks work where
  bottom := work.combinedBank 0
  right := work.combinedBank 1
  top := work.combinedBank 2
  left := work.combinedBank 3
  partition := work.combinedBank_partition
  bottom_on := by
    intro e member
    obtain ⟨item, inBank, rfl⟩ := Map.mem_map.mp member
    have support := bank_edge_support work proper corners nonzero 0 item inBank
    rw [sideDistance_bottom, sideDistance_bottom] at support
    exact ⟨Purelib.Algebra.Group.eq_of_sub_eq_zero support.1,
      Purelib.Algebra.Group.eq_of_sub_eq_zero support.2⟩
  right_on := by
    intro e member
    obtain ⟨item, inBank, rfl⟩ := Map.mem_map.mp member
    have support := bank_edge_support work proper corners nonzero 1 item inBank
    rw [sideDistance_right, sideDistance_right] at support
    exact ⟨(Purelib.Algebra.Group.eq_of_sub_eq_zero support.1).symm,
      (Purelib.Algebra.Group.eq_of_sub_eq_zero support.2).symm⟩
  top_on := by
    intro e member
    obtain ⟨item, inBank, rfl⟩ := Map.mem_map.mp member
    have support := bank_edge_support work proper corners nonzero 2 item inBank
    rw [sideDistance_top, sideDistance_top] at support
    exact ⟨(Purelib.Algebra.Group.eq_of_sub_eq_zero support.1).symm,
      (Purelib.Algebra.Group.eq_of_sub_eq_zero support.2).symm⟩
  left_on := by
    intro e member
    obtain ⟨item, inBank, rfl⟩ := Map.mem_map.mp member
    have support := bank_edge_support work proper corners nonzero 3 item inBank
    rw [sideDistance_left, sideDistance_left] at support
    exact ⟨Purelib.Algebra.Group.eq_of_sub_eq_zero support.1,
      Purelib.Algebra.Group.eq_of_sub_eq_zero support.2⟩

/-- Each constructed field is the ordered bank selected from the original positions. -/
theorem FilteredIncidence.containedBoundaryBanks_readback {box : Box} {face : CoordinateTriangle}
    (work : FilteredIncidence box face) (proper : box.Proper)
    (corners : ∀ i : Fin 4, FaceContains face (point (Corners.sideStart box i)))
    (nonzero : coordinateTriangleArea face.first face.second face.third ≠ 0) :
    (work.containedBoundaryBanks proper corners nonzero).bottom = work.combinedBank 0 ∧
    (work.containedBoundaryBanks proper corners nonzero).right = work.combinedBank 1 ∧
    (work.containedBoundaryBanks proper corners nonzero).top = work.combinedBank 2 ∧
    (work.containedBoundaryBanks proper corners nonzero).left = work.combinedBank 3 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Each bank reads exactly the filtered positions of the original combined list. -/
theorem FilteredIncidence.combinedBank_readback {box : Box} {face : CoordinateTriangle}
    (work : FilteredIncidence box face) (boundary : Fin 4) :
    work.combinedBank boundary = (work.combinedPositions boundary).map work.combinedAt := (rfl)

end Purelib.Geometry.Triangles.ClippedTriangle.Planar

end
