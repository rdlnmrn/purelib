module

public import Purelib.Geometry.Triangles.ClippedTriangle.Planar.SidePartition
public import Purelib.Geometry.Triangles.ClippedTriangle.Planar.EndpointBalance
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Nodup
import Purelib.Tactic.Ring

/-! # Interior endpoint divergence of the original exposed bank

The side banks retain the positions and multiplicities of the exposed original
occurrences. Interior endpoint contributions stay on the one supporting side.
-/

public section

namespace Purelib.Geometry.Triangles.ClippedTriangle.Planar

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.List
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Geometry.Triangles.BoxRefinement.IncidenceBoundary
open Purelib.Topology.Mesh (CoordinateTriangulation)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Topology.Polygon

/-- A point lies strictly between the endpoints of one original box side. -/
@[expose] def SideInterior (box : Box) (boundary : Fin 4) (point : Canonical) : Prop :=
  sideDistance box boundary point = 0 ∧
    if boundary.val = 0 then box.xLower < point.re ∧ point.re < box.xUpper
    else if boundary.val = 1 then box.yLower < point.im ∧ point.im < box.yUpper
    else if boundary.val = 2 then box.xLower < point.re ∧ point.re < box.xUpper
    else box.yLower < point.im ∧ point.im < box.yUpper

private theorem eq_of_sub_zero (a b : Rational) (zero : a - b = 0) : a = b := by
  calc
    a = (a - b) + b := by ring1
    _ = b := by rw [zero]; ring1

/-- Distinct sides of a proper box cannot contain the same strict side-interior point. -/
theorem SideInterior.unique_support {box : Box} (proper : box.Proper) {boundary : Fin 4}
    {point : Canonical} (inside : SideInterior box boundary point) :
    ∀ other : Fin 4, other ≠ boundary → sideDistance box other point ≠ 0 := by
  revert inside
  refine Fin.cases ?_ (fun b => Fin.cases ?_ (fun b => Fin.cases ?_
    (fun b => Fin.cases ?_ (fun empty => Fin.elim0 empty) b) b) b) boundary
  · intro inside other different
    have transverse : point.im = box.yLower := eq_of_sub_zero _ _ ((sideDistance_bottom box point).symm.trans inside.1)
    have bounds : box.xLower < point.re ∧ point.re < box.xUpper := inside.2
    revert different
    refine Fin.cases ?_ (fun b => Fin.cases ?_ (fun b => Fin.cases ?_
      (fun b => Fin.cases ?_ (fun empty => Fin.elim0 empty) b) b) b) other
    · intro different; exact False.elim (different rfl)
    · intro _; change sideDistance box (1 : Fin 4) point ≠ 0
      rw [sideDistance_right]; exact (Arithmetic.sub_pos_direct bounds.2).ne'
    · intro _; change sideDistance box (2 : Fin 4) point ≠ 0
      rw [sideDistance_top, transverse]; exact (Arithmetic.sub_pos_direct proper.2).ne'
    · intro _; change sideDistance box (3 : Fin 4) point ≠ 0
      rw [sideDistance_left]; exact (Arithmetic.sub_pos_direct bounds.1).ne'
  · intro inside other different
    have transverse : box.xUpper = point.re := eq_of_sub_zero _ _ ((sideDistance_right box point).symm.trans inside.1)
    have bounds : box.yLower < point.im ∧ point.im < box.yUpper := inside.2
    revert different
    refine Fin.cases ?_ (fun b => Fin.cases ?_ (fun b => Fin.cases ?_
      (fun b => Fin.cases ?_ (fun empty => Fin.elim0 empty) b) b) b) other
    · intro _; rw [sideDistance_bottom]; exact (Arithmetic.sub_pos_direct bounds.1).ne'
    · intro different; exact False.elim (different rfl)
    · intro _; change sideDistance box (2 : Fin 4) point ≠ 0
      rw [sideDistance_top]; exact (Arithmetic.sub_pos_direct bounds.2).ne'
    · intro _; change sideDistance box (3 : Fin 4) point ≠ 0
      rw [sideDistance_left, ← transverse]; exact (Arithmetic.sub_pos_direct proper.1).ne'
  · intro inside other different
    have transverse : box.yUpper = point.im := eq_of_sub_zero _ _ ((sideDistance_top box point).symm.trans inside.1)
    have bounds : box.xLower < point.re ∧ point.re < box.xUpper := inside.2
    revert different
    refine Fin.cases ?_ (fun b => Fin.cases ?_ (fun b => Fin.cases ?_
      (fun b => Fin.cases ?_ (fun empty => Fin.elim0 empty) b) b) b) other
    · intro _; rw [sideDistance_bottom, ← transverse]; exact (Arithmetic.sub_pos_direct proper.2).ne'
    · intro _; change sideDistance box (1 : Fin 4) point ≠ 0
      rw [sideDistance_right]; exact (Arithmetic.sub_pos_direct bounds.2).ne'
    · intro different; exact False.elim (different rfl)
    · intro _; change sideDistance box (3 : Fin 4) point ≠ 0
      rw [sideDistance_left]; exact (Arithmetic.sub_pos_direct bounds.1).ne'
  · intro inside other different
    have transverse : point.re = box.xLower := eq_of_sub_zero _ _ ((sideDistance_left box point).symm.trans inside.1)
    have bounds : box.yLower < point.im ∧ point.im < box.yUpper := inside.2
    revert different
    refine Fin.cases ?_ (fun b => Fin.cases ?_ (fun b => Fin.cases ?_
      (fun b => Fin.cases ?_ (fun empty => Fin.elim0 empty) b) b) b) other
    · intro _; rw [sideDistance_bottom]; exact (Arithmetic.sub_pos_direct bounds.1).ne'
    · intro _; change sideDistance box (1 : Fin 4) point ≠ 0
      rw [sideDistance_right, transverse]; exact (Arithmetic.sub_pos_direct proper.1).ne'
    · intro _; change sideDistance box (2 : Fin 4) point ≠ 0
      rw [sideDistance_top]; exact (Arithmetic.sub_pos_direct bounds.2).ne'
    · intro different; exact False.elim (different rfl)

/-- An exposed occurrence meeting a point with a unique supporting side is assigned to that side.

The endpoint may be either original endpoint, including for a collapsed
occurrence. The position remains the original position in the exposed bank.
-/
theorem FilteredIncidence.sidePositions_of_endpoint {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) (proper : box.Proper) (boundary : Fin 4)
    (point : Canonical) (unique : ∀ other : Fin 4, other ≠ boundary → sideDistance box other point ≠ 0)
    (index : Fin work.exposedSides.length)
    (endpoint : (sourceCoordinates (boxLineSequence box original).leaves (work.exposedAt index).val).1 = point ∨
      (sourceCoordinates (boxLineSequence box original).leaves (work.exposedAt index).val).2 = point) :
    index ∈ work.sidePositions boundary := by
  apply (work.mem_sidePositions boundary index).mpr
  let selected := supportingSide (work.exposedAt index)
  have member : work.exposedAt index ∈ work.exposedSides := by
    rw [← work.exposedAt_readback]
    exact OfFn.Basic.mem_ofFn.mpr ⟨index, rfl⟩
  have supported := work.supportingSide_support proper (work.exposedAt index) member
  have onSelected : sideDistance box selected point = 0 := by
    cases endpoint with
    | inl first => exact first ▸ supported.1
    | inr last => exact last ▸ supported.2
  by_cases equal : selected = boundary
  · exact equal
  · exact False.elim (unique selected equal onSelected)

/-- An exposed occurrence meeting a strict side-interior point is assigned to that side. -/
theorem FilteredIncidence.sidePositions_of_interior_endpoint {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) (proper : box.Proper) (boundary : Fin 4)
    (point : Canonical) (inside : SideInterior box boundary point)
    (index : Fin work.exposedSides.length)
    (endpoint : (sourceCoordinates (boxLineSequence box original).leaves (work.exposedAt index).val).1 = point ∨
      (sourceCoordinates (boxLineSequence box original).leaves (work.exposedAt index).val).2 = point) :
    index ∈ work.sidePositions boundary :=
  work.sidePositions_of_endpoint proper boundary point (inside.unique_support proper) index endpoint

/-- The indicator reads the actual coordinate at an original corner index. -/
@[expose] def coordinateIndicator (faces : List CoordinateTriangle) (point : Canonical)
    (vertex : Fin (CoordinateTriangulation.triangleVertices faces).length) : Rational :=
  if CoordinateTriangulation.vertexAt (CoordinateTriangulation.triangleVertices faces) vertex = point then 1 else 0

private theorem endpointSum_sublist {α : Type} {n : Nat}
    (reading : Fin n → Rational) (edgeOf : α → Stokes.OrientedEdge n)
    {chosen all : List α} (ordered : chosen.Sublist all) :
    all.Nodup → (∀ value ∈ all, value ∉ chosen →
      reading (edgeOf value).finish = 0 ∧ reading (edgeOf value).start = 0) →
      endpointSum reading (chosen.map edgeOf) = endpointSum reading (all.map edgeOf) := by
  induction ordered with
  | slnil => intro _ _; rfl
  | @cons chosen all head ordered ih =>
      intro nodup zero
      have headAbsent : head ∉ chosen := by
        intro member
        have inTail := ordered.subset member
        exact (List.pairwise_cons.mp nodup).1 head inTail rfl
      have first := zero head List.mem_cons_self headAbsent
      have remaining := ih (List.pairwise_cons.mp nodup).2
        (fun value member absent => zero value (List.mem_cons_of_mem head member) absent)
      change endpointSum reading (chosen.map edgeOf) =
        reading (edgeOf head).finish - reading (edgeOf head).start + endpointSum reading (all.map edgeOf)
      rw [remaining, first.1, first.2]
      ring1
  | @cons_cons chosen all head ordered ih =>
      intro nodup zero
      have remaining := ih (List.pairwise_cons.mp nodup).2 (by
        intro value member absent
        apply zero value (List.mem_cons_of_mem head member)
        intro selected
        cases selected with
        | head => exact (List.pairwise_cons.mp nodup).1 head member rfl
        | tail _ selected => exact absent selected)
      change reading (edgeOf head).finish - reading (edgeOf head).start + endpointSum reading (chosen.map edgeOf) =
        reading (edgeOf head).finish - reading (edgeOf head).start + endpointSum reading (all.map edgeOf)
      rw [remaining]

/-- Endpoint conservation localizes to the actual side positions at a uniquely supported point.

Every rejected occurrence has zero indicator at both original corner labels.
No occurrence is discarded because of its area or because its endpoints agree.
-/
theorem FilteredIncidence.side_endpoint_zero_of_unique {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) (proper : box.Proper) (boundary : Fin 4)
    (point : Canonical) (unique : ∀ other : Fin 4, other ≠ boundary → sideDistance box other point ≠ 0)
    (globalZero : endpointSum (coordinateIndicator (boxLineSequence box original).leaves point)
      (work.exposedSides.map (edge cornerIndex)) = 0) :
    endpointSum (coordinateIndicator (boxLineSequence box original).leaves point)
      ((work.sidePositions boundary).map (fun index => edge cornerIndex (work.exposedAt index))) = 0 := by
  let reading := coordinateIndicator (boxLineSequence box original).leaves point
  let edgeOf := fun index : Fin work.exposedSides.length => edge cornerIndex (work.exposedAt index)
  have localized := endpointSum_sublist reading edgeOf (work.sidePositions_order boundary)
    (OfFn.Nodup.nodup_ofFn_of_injective (fun _ _ equal => equal)) (by
      intro index _ notMember
      have coords := edge_coordinates cornerIndex _ cornerIndex_coordinates (work.exposedAt index)
      have first : CoordinateTriangulation.vertexAt
          (CoordinateTriangulation.triangleVertices (boxLineSequence box original).leaves)
          (edgeOf index).start ≠ point := by
        intro equal
        apply notMember
        apply work.sidePositions_of_endpoint proper boundary point unique index
        exact Or.inl ((congrArg Prod.fst coords).symm.trans equal)
      have last : CoordinateTriangulation.vertexAt
          (CoordinateTriangulation.triangleVertices (boxLineSequence box original).leaves)
          (edgeOf index).finish ≠ point := by
        intro equal
        apply notMember
        apply work.sidePositions_of_endpoint proper boundary point unique index
        exact Or.inr ((congrArg Prod.snd coords).symm.trans equal)
      exact ⟨ite_eq_right last, ite_eq_right first⟩)
  rw [OfFn.Basic.map_ofFn] at localized
  have mapped : List.ofFn (fun index : Fin work.exposedSides.length => edgeOf index) =
      work.exposedSides.map (edge cornerIndex) := by
    calc
      _ = (List.ofFn fun index : Fin work.exposedSides.length => work.exposedAt index).map
          (edge cornerIndex) := (OfFn.Basic.map_ofFn (transform := edge cornerIndex)).symm
      _ = _ := congrArg (List.map (edge cornerIndex)) work.exposedAt_readback
  change endpointSum reading ((work.sidePositions boundary).map edgeOf) =
    endpointSum reading (List.ofFn fun index => edgeOf index) at localized
  rw [mapped] at localized
  exact localized.trans globalZero

/-- An empty original boundary gives zero side endpoint sum at a uniquely supported point.

The global endpoint balance and the original side-position partition refer to
the same retained incidence, including all occurrence multiplicities.
-/
theorem FilteredIncidence.side_endpoint_zero_of_boundary_empty_of_unique
    {box : Box} {original : CoordinateTriangle} (work : FilteredIncidence box original)
    (proper : box.Proper) (boundaryEmpty : work.boundarySides = [])
    (boundary : Fin 4) (point : Canonical)
    (unique : ∀ other : Fin 4, other ≠ boundary → sideDistance box other point ≠ 0) :
    endpointSum (coordinateIndicator (boxLineSequence box original).leaves point)
      ((work.sidePositions boundary).map (fun position => edge cornerIndex (work.exposedAt position))) = 0 :=
  work.side_endpoint_zero_of_unique proper boundary point unique
    (work.exposed_endpoint_zero boundaryEmpty (coordinateIndicator (boxLineSequence box original).leaves point))

/-- An empty original boundary gives zero endpoint sum at each strict side-interior point. -/
theorem FilteredIncidence.side_endpoint_zero_of_boundary_empty
    {box : Box} {original : CoordinateTriangle} (work : FilteredIncidence box original)
    (proper : box.Proper) (boundaryEmpty : work.boundarySides = [])
    (boundary : Fin 4) (point : Canonical) (inside : SideInterior box boundary point) :
    endpointSum (coordinateIndicator (boxLineSequence box original).leaves point)
      ((work.sidePositions boundary).map (fun position => edge cornerIndex (work.exposedAt position))) = 0 :=
  work.side_endpoint_zero_of_boundary_empty_of_unique proper boundaryEmpty boundary point
    (inside.unique_support proper)

end Purelib.Geometry.Triangles.ClippedTriangle.Planar
