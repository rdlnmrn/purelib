module

public import Purelib.Geometry.Space.Box.Partition.Tetrahedra.Intersection
import Purelib.Geometry.Space.Tetrahedron.Fiber.Edge
import Purelib.Geometry.Space.Tetrahedron.Fiber.Tangent.Frame
import Purelib.Geometry.Space.Tetrahedron.Orientation.Reindex
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Two-sided original triangular facets of a tetrahedral partition -/

namespace Purelib.Geometry.Space.Box.Partition.Tetrahedra

open Purelib.Data.Fin (Bijection divNat modNat mkDivMod_divNat_modNat)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Space.Metric (Plane3)
open Purelib.Geometry.Space.Tetrahedron
  (Barycentric CommonFace orientationDeterminant orientationDeterminant_reindex_ne_zero
    referenceDeterminant)
open Purelib.Geometry.Space.Tetrahedron.Barycentric (determinant_mul_covector)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

variable {box : Box} {partition : Partition box}

/-- A shared spatial vertex must be selected by the checked common face. -/
private theorem selects_of_vertex_eq {first last : Fin 4 → Vector3 Rational}
    (intersection : CommonFace first last) (a b : Fin 4) (same : first a = last b) :
    intersection.shared a = true := by
  cases selected : intersection.shared a with
  | true => rfl
  | false =>
    have position := (Barycentric.vertex_position a first).trans
      (same.trans (Barycentric.vertex_position b last).symm)
    have zero := intersection.firstWeight_eq_zero position a selected
    rw [Barycentric.vertex_weight, ite_eq_left rfl] at zero
    exact ((by decide : (1 : Rational) ≠ 0) zero).elim

/-- The actual packed tetrahedron has a nonzero orientation determinant. -/
private theorem determinant_ne_zero (proper : box.Proper) (cell : Index partition) :
    orientationDeterminant (vertices partition cell) ≠ 0 := by
  let leaf := divNat cell
  let index := modNat cell
  have leafProper := partition.leaf_proper proper (List.getElem_mem leaf.isLt)
  have read := (congrArg (vertices partition) (mkDivMod_divNat_modNat cell)).symm.trans
    (vertices_mkDivMod partition leaf index)
  rw [read]
  exact (partition.leaves.get leaf).tetrahedron_orientationDeterminant_ne_zero leafProper index

/-- The plane difference reads the normal against the exact spatial displacement. -/
private theorem plane_displacement (plane : Plane3 Rational) (start finish : Vector3 Rational) :
    (start.displacement finish).dot plane.normal =
      (plane.normal.dot finish + plane.constant) - (plane.normal.dot start + plane.constant) := by
  unfold Vector3.dot Vector3.displacement
  ring1

/-- Two vertices displaced from the same zero level have the same determinant-to-level ratio.

The two original directions in the shared facet annihilate the
separator normal. The exact identity avoids dividing by either height.
-/
private theorem determinant_mul_level (plane : Plane3 Rational) (origin a b first last : Vector3 Rational)
    (zeroOrigin : plane.normal.dot origin + plane.constant = 0)
    (zeroA : plane.normal.dot a + plane.constant = 0)
    (zeroB : plane.normal.dot b + plane.constant = 0) :
    referenceDeterminant origin a b last * (plane.normal.dot first + plane.constant) =
      referenceDeterminant origin a b first * (plane.normal.dot last + plane.constant) := by
  let u := origin.displacement a
  let v := origin.displacement b
  let w := origin.displacement first
  let z := origin.displacement last
  have zeroU : u.dot plane.normal = 0 := by
    change (origin.displacement a).dot plane.normal = 0
    rw [plane_displacement, zeroOrigin, zeroA]
    decide
  have zeroV : v.dot plane.normal = 0 := by
    change (origin.displacement b).dot plane.normal = 0
    rw [plane_displacement, zeroOrigin, zeroB]
    decide
  have scalar := congrArg (fun vector : Vector3 Rational => vector.dot z)
    (determinant_mul_covector u v w plane.normal zeroU zeroV)
  change ((u.cross v).scale (w.dot plane.normal)).dot z =
    (plane.normal.scale (Vector3.determinant u v w)).dot z at scalar
  rw [Vector3.dot_scale_left, Vector3.dot_scale_left, Vector3.dot_comm plane.normal z,
    Vector3.scalar_triple_product] at scalar
  change (origin.displacement first).dot plane.normal * referenceDeterminant origin a b last =
    referenceDeterminant origin a b first * (origin.displacement last).dot plane.normal at scalar
  have minus_zero (value : Rational) : value - 0 = value := by ring1
  rw [plane_displacement, plane_displacement, zeroOrigin, minus_zero, minus_zero, mul_comm
    (plane.normal.dot first + plane.constant)] at scalar
  exact scalar

/-- Distinct original tetrahedra with one ordered facet have opposite orientations from that facet.

The first three slots of each original order name the same three spatial
vertices. The last slots therefore lie on opposite sides of the common
facet, as witnessed by the strictly negative product of the two
tetrahedron determinants in those orders.
-/
public theorem facet_orientation_mul_neg (proper : box.Proper) {first last : Index partition}
    (different : first ≠ last) (intersection : CommonFace (vertices partition first) (vertices partition last))
    (firstOrder lastOrder : Bijection 4 4)
    (same : ∀ slot : Fin 3, vertices partition first (firstOrder.forward slot.castSucc) =
      vertices partition last (lastOrder.forward slot.castSucc)) :
    orientationDeterminant (fun slot => vertices partition first (firstOrder.forward slot)) *
      orientationDeterminant (fun slot => vertices partition last (lastOrder.forward slot)) < 0 := by
  let left := fun slot => vertices partition first (firstOrder.forward slot)
  let right := fun slot => vertices partition last (lastOrder.forward slot)
  have original (slot : Fin 3) : intersection.shared (firstOrder.forward slot.castSucc) = true :=
    selects_of_vertex_eq intersection _ _ (same slot)
  obtain ⟨missing, outside⟩ := exists_unshared proper different intersection
  let omitted := firstOrder.backward missing
  have read : firstOrder.forward omitted = missing := firstOrder.forward_backward missing
  have isLast : omitted = 3 := by
    have possible : ∀ slot : Fin 4, slot = 3 ∨ slot = 0 ∨ slot = 1 ∨ slot = 2 := by decide +kernel
    have included (slot : Fin 3) (equal : omitted = slot.castSucc) : False := by
      have selected := (congrArg intersection.shared ((congrArg firstOrder.forward equal).symm.trans read)).symm.trans
        (original slot)
      exact Bool.false_ne_true (outside.symm.trans selected)
    rcases possible omitted with endSlot | firstSlot | secondSlot | thirdSlot
    · exact endSlot
    · exact (included 0 firstSlot).elim
    · exact (included 1 secondSlot).elim
    · exact (included 2 thirdSlot).elim
  have lastOutside : intersection.shared (firstOrder.forward 3) = false :=
    (congrArg intersection.shared ((congrArg firstOrder.forward isLast).symm.trans read)).trans outside
  obtain ⟨separator, strictlyBelow⟩ := intersection.firstOutside _ lastOutside
  let plane := separator.plane
  let level (point : Vector3 Rational) := plane.normal.dot point + plane.constant
  have levelZero (slot : Fin 3) : level (left slot.castSucc) = 0 := by
    have nonpositive := separator.below (firstOrder.forward slot.castSucc)
    have nonnegative := (separator.above (lastOrder.forward slot.castSucc)).trans_eq
      (congrArg level (same slot).symm)
    exact Basic.le_antisymm _ _ nonpositive nonnegative
  have rightWeak : 0 ≤ level (right 3) := separator.above (lastOrder.forward 3)
  have ratio : orientationDeterminant right * level (left 3) = orientationDeterminant left * level (right 3) := by
    have equal := determinant_mul_level plane (left 0) (left 1) (left 2) (left 3) (right 3)
      (levelZero 0) (levelZero 1) (levelZero 2)
    have matched : referenceDeterminant (right 0) (right 1) (right 2) (right 3) =
        referenceDeterminant (left 0) (left 1) (left 2) (right 3) := by
      rw [show left 0 = right 0 from same 0, show left 1 = right 1 from same 1, show left 2 = right 2 from same 2]
    change referenceDeterminant (right 0) (right 1) (right 2) (right 3) * level (left 3) = _
    rw [matched]
    exact equal
  have nonzeroRight := orientationDeterminant_reindex_ne_zero (vertices partition last) lastOrder
    (determinant_ne_zero proper last)
  have nonzeroLeft := orientationDeterminant_reindex_ne_zero (vertices partition first) firstOrder
    (determinant_ne_zero proper first)
  have strictRight : 0 < level (right 3) := by
    refine ⟨rightWeak, fun reverse => ?_⟩
    have zero := Basic.le_antisymm _ _ reverse rightWeak
    rw [zero, mul_zero] at ratio
    exact nonzeroRight (Purelib.Data.Rat.Fraction.Field.mul_right_cancel_of_ne strictlyBelow.ne
      (ratio.trans (zero_mul _).symm))
  have firstSide := Basic.le_total (orientationDeterminant left) 0
  rcases firstSide with weak | weak
  · have negative : orientationDeterminant left < 0 :=
      ⟨weak, fun reverse => nonzeroLeft (Basic.le_antisymm _ _ weak reverse)⟩
    have rightPositive : 0 < orientationDeterminant right := by
      refine Arithmetic.lt_of_not_ge_direct ?_
      intro rightNonpositive
      have rightNegative : orientationDeterminant right < 0 := ⟨rightNonpositive,
        fun reverse => nonzeroRight (Basic.le_antisymm _ _ rightNonpositive reverse)⟩
      have positiveProduct := Arithmetic.mul_pos_of_neg_of_neg_direct rightNegative strictlyBelow
      have negativeProduct := Arithmetic.mul_neg_of_neg_of_pos_direct negative strictRight
      exact negativeProduct.2 (positiveProduct.le.trans_eq ratio)
    exact Arithmetic.mul_neg_of_neg_of_pos_direct negative rightPositive
  · have positive : 0 < orientationDeterminant left :=
      ⟨weak, fun reverse => nonzeroLeft (Basic.le_antisymm _ _ reverse weak)⟩
    have rightNegative : orientationDeterminant right < 0 := by
      refine Arithmetic.lt_of_not_ge_direct ?_
      intro rightNonnegative
      have rightPositive : 0 < orientationDeterminant right := ⟨rightNonnegative,
        fun reverse => nonzeroRight (Basic.le_antisymm _ _ reverse rightNonnegative)⟩
      have negativeProduct := Arithmetic.mul_neg_of_pos_of_neg_direct rightPositive strictlyBelow
      have positiveProduct := Arithmetic.mul_pos_direct positive strictRight
      exact positiveProduct.2 (ratio.symm.trans_le negativeProduct.le)
    exact Arithmetic.mul_neg_of_pos_of_neg_direct positive rightNegative

/-- At most two original packed tetrahedra contain one ordered triangular facet.

The first three slots in each order name the same facet. The three
pairwise checked intersections would otherwise force three pairwise
opposite nonzero determinant signs.
-/
public theorem facet_cell_eq (proper : box.Proper) (faces : CheckedFaces partition)
    {first second third : Index partition} (firstOrder secondOrder thirdOrder : Bijection 4 4)
    (secondMatches : ∀ slot : Fin 3, vertices partition first (firstOrder.forward slot.castSucc) =
      vertices partition second (secondOrder.forward slot.castSucc))
    (thirdMatches : ∀ slot : Fin 3, vertices partition first (firstOrder.forward slot.castSucc) =
      vertices partition third (thirdOrder.forward slot.castSucc)) (different : first ≠ second) :
    third = first ∨ third = second := by
  by_cases sameFirst : third = first
  · exact .inl sameFirst
  by_cases sameSecond : third = second
  · exact .inr sameSecond
  have firstSecond := facet_orientation_mul_neg proper different (faces first second)
    firstOrder secondOrder secondMatches
  have firstThird := facet_orientation_mul_neg proper (fun same => sameFirst same.symm) (faces first third)
    firstOrder thirdOrder thirdMatches
  have secondThird := facet_orientation_mul_neg proper (fun same => sameSecond same.symm) (faces second third)
    secondOrder thirdOrder (fun slot => (secondMatches slot).symm.trans (thirdMatches slot))
  let firstDet := orientationDeterminant (fun slot => vertices partition first (firstOrder.forward slot))
  let secondDet := orientationDeterminant (fun slot => vertices partition second (secondOrder.forward slot))
  let thirdDet := orientationDeterminant (fun slot => vertices partition third (thirdOrder.forward slot))
  have left : 0 < (firstDet * secondDet) * (firstDet * thirdDet) :=
    Arithmetic.mul_pos_of_neg_of_neg_direct firstSecond firstThird
  have firstPositive : 0 < firstDet ^ 2 := Arithmetic.exact_rational_sq_pos
    (orientationDeterminant_reindex_ne_zero (vertices partition first) firstOrder (determinant_ne_zero proper first))
  have right : firstDet ^ 2 * (secondDet * thirdDet) < 0 :=
    Arithmetic.mul_neg_of_pos_of_neg_direct firstPositive secondThird
  have balance : (firstDet * secondDet) * (firstDet * thirdDet) = firstDet ^ 2 * (secondDet * thirdDet) := by
    ring1
  exact (right.2 (left.le.trans_eq balance)).elim

end Purelib.Geometry.Space.Box.Partition.Tetrahedra
