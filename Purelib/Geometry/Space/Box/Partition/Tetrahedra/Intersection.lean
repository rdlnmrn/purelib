module

public import Purelib.Geometry.Space.Box.Partition.Tetrahedra
import Purelib.Geometry.Space.Box.Partition.Interior
-- The fixed six-order kernel decision reduces the original private staircase coordinates.
import Purelib.Geometry.Space.Box.Tetrahedra
import Purelib.Data.Rat.Interval.Bisection

/-! # Proper intersections between distinct original partition tetrahedra -/

namespace Purelib.Geometry.Space.Box.Partition.Tetrahedra

open Purelib.Data.Fin (Check divNat modNat mkDivMod_divNat_modNat)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Interval.Bisection (midpoint lower_lt_midpoint midpoint_lt_upper)
open Purelib.Geometry.Space.Tetrahedron (CommonFace)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

variable {box : Box} {partition : Partition box}

/-- Spatial equality of original vertices identifies every original box coordinate. -/
private theorem coordinate_eq_of_vertex_eq {firstBox lastBox : Box} {first last : Fin 6} {a b : Fin 4}
    (same : firstBox.tetrahedronVertices first a = lastBox.tetrahedronVertices last b) (axis : Fin 3) :
    firstBox.tetrahedronCoordinate first axis a = lastBox.tetrahedronCoordinate last axis b := by
  have cases : ∀ axis : Fin 3, axis = 0 ∨ axis = 1 ∨ axis = 2 := by decide +kernel
  rcases cases axis with equal | equal | equal <;> subst axis
  · exact congrArg Vector3.t same
  · exact congrArg Vector3.r same
  · exact congrArg Vector3.s same

/-- The unit coordinate box used to read the finite staircase orders. -/
private def unitBox : Box := ⟨fun _ => ⟨0, 1, by decide +kernel⟩⟩

/-- The two middle vertices determine the finite staircase order on the unit box. -/
private theorem middle_order (first last : Fin 6) (a b : Fin 4)
    (firstVertex : ∀ axis, unitBox.tetrahedronCoordinate first axis 1 = unitBox.tetrahedronCoordinate last axis a)
    (lastVertex : ∀ axis, unitBox.tetrahedronCoordinate first axis 2 = unitBox.tetrahedronCoordinate last axis b) :
    first = last :=
  (by decide +kernel : ∀ (first last : Fin 6) (a b : Fin 4),
    (∀ axis, unitBox.tetrahedronCoordinate first axis 1 = unitBox.tetrahedronCoordinate last axis a) →
    (∀ axis, unitBox.tetrahedronCoordinate first axis 2 = unitBox.tetrahedronCoordinate last axis b) →
    first = last) first last a b firstVertex lastVertex

/-- Two matched middle vertices in one proper box identify the original staircase tetrahedron. -/
private theorem index_eq_of_middle_vertices {child : Box} (proper : child.Proper) {first last : Fin 6} {a b : Fin 4}
    (firstVertex : child.tetrahedronVertices first 1 = child.tetrahedronVertices last a)
    (lastVertex : child.tetrahedronVertices first 2 = child.tetrahedronVertices last b) :
    first = last := by
  let normalize (axis : Fin 3) (value : Rational) : Rational :=
    if value = (child.axis axis).lower then 0 else 1
  have endpoints (axis : Fin 3) (upper : Bool) :
      unitBox.endpoint axis upper = normalize axis (child.endpoint axis upper) := by
    cases upper
    · rw [child.endpoint_lower, unitBox.endpoint_lower]
      exact (ite_eq_left rfl).symm
    · rw [child.endpoint_upper, unitBox.endpoint_upper]
      exact (ite_eq_right (proper axis).ne').symm
  have matched {p q : Fin 4}
      (same : child.tetrahedronVertices first p = child.tetrahedronVertices last q) (axis : Fin 3) :
      unitBox.tetrahedronCoordinate first axis p = unitBox.tetrahedronCoordinate last axis q := by
    rw [tetrahedronCoordinate_transport normalize endpoints, tetrahedronCoordinate_transport normalize endpoints]
    exact congrArg (normalize axis) (coordinate_eq_of_vertex_eq same axis)
  exact middle_order first last a b (matched firstVertex) (matched lastVertex)

/-- Sharing all four original vertices forces the same packed tetrahedron occurrence.

The diagonal endpoints place the first leaf midpoint inside both
original leaves. The remaining middle vertices identify the staircase
order within their common leaf.
-/
private theorem index_eq_of_all_shared (proper : box.Proper) {first last : Index partition}
    (common : CommonFace (vertices partition first) (vertices partition last))
    (shared : ∀ slot, common.shared slot = true) : first = last := by
  let firstLeaf := partition.leaves.get (divNat first)
  let lastLeaf := partition.leaves.get (divNat last)
  let firstCell := modNat first
  let lastCell := modNat last
  have firstProper := partition.leaf_proper proper (List.getElem_mem (divNat first).isLt)
  have vertex (slot : Fin 4) :
      firstLeaf.tetrahedronVertices firstCell slot =
        lastLeaf.tetrahedronVertices lastCell (common.order.forward slot) := by
    have read {cell : Index partition} :
        vertices partition cell = (partition.leaves.get (divNat cell)).tetrahedronVertices (modNat cell) :=
      (congrArg (vertices partition) (mkDivMod_divNat_modNat cell)).symm.trans
        (vertices_mkDivMod partition (divNat cell) (modNat cell))
    exact ((congrFun (read (cell := first)) slot).symm.trans (common.vertex_eq slot (shared slot))).trans
      (congrFun (read (cell := last)) (common.order.forward slot))
  let center (axis : Fin 3) := midpoint (firstLeaf.axis axis)
  have inside : firstLeaf.StrictContains center := fun axis =>
    ⟨lower_lt_midpoint _ (firstProper axis), midpoint_lt_upper _ (firstProper axis)⟩
  have lastInside : lastLeaf.Contains center := by
    intro axis
    have lower : (lastLeaf.axis axis).lower ≤ (firstLeaf.axis axis).lower := by
      have endpoint := (firstLeaf.tetrahedronCoordinate_endpoint firstCell axis false).trans
        (firstLeaf.endpoint_lower axis)
      exact (lastLeaf.tetrahedronCoordinate_contains lastCell axis (common.order.forward 0)).1.trans
        ((coordinate_eq_of_vertex_eq (vertex 0) axis).symm.trans endpoint).le
    have upper : (firstLeaf.axis axis).upper ≤ (lastLeaf.axis axis).upper := by
      have endpoint := (firstLeaf.tetrahedronCoordinate_endpoint firstCell axis true).trans
        (firstLeaf.endpoint_upper axis)
      exact (endpoint.symm.trans (coordinate_eq_of_vertex_eq (vertex 3) axis)).le.trans
        (lastLeaf.tetrahedronCoordinate_contains lastCell axis (common.order.forward 3)).2
    exact ⟨lower.trans (inside axis).1.le, (inside axis).2.le.trans upper⟩
  have leaf : divNat first = divNat last := partition.index_eq_of_strict_and_closed inside lastInside
  have leafBox : firstLeaf = lastLeaf := congrArg partition.leaves.get leaf
  have aligned (slot : Fin 4) :
      firstLeaf.tetrahedronVertices firstCell slot =
        firstLeaf.tetrahedronVertices lastCell (common.order.forward slot) :=
    (vertex slot).trans (congrArg (fun child => child.tetrahedronVertices lastCell (common.order.forward slot))
      leafBox.symm)
  have cell : firstCell = lastCell := index_eq_of_middle_vertices firstProper (aligned 1) (aligned 2)
  exact (mkDivMod_divNat_modNat first).symm.trans
    ((congrArg₂ Fin.mkDivMod leaf cell).trans (mkDivMod_divNat_modNat last))

/-- A checked common face of distinct original tetrahedra omits a first original vertex. -/
public theorem exists_unshared (proper : box.Proper) {first last : Index partition}
    (different : first ≠ last) (common : CommonFace (vertices partition first) (vertices partition last)) :
    ∃ original, common.shared original = false := by
  match Check.check (fun slot => common.shared slot = true) with
  | .valid all => exact (different (index_eq_of_all_shared proper common all)).elim
  | .invalid slot missing =>
    cases shared : common.shared slot with
    | false => exact ⟨slot, shared⟩
    | true => exact (missing shared).elim

end Purelib.Geometry.Space.Box.Partition.Tetrahedra
