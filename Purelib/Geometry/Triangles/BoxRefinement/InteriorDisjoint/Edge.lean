module

public import Purelib.Geometry.Triangles.BoxRefinement.InteriorDisjoint
import Purelib.Geometry.Triangles.BoxRefinement.InteriorDisjoint.Insertion
import Purelib.Geometry.Triangles.InteriorPoint.Edge
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Triangles.SignedArea

/-! # Strict interiors of bounded edge children

The two ordered occurrences retain their literal inserted point, including
the degenerate occurrence produced at either endpoint.
-/

public section

namespace Purelib.Geometry.Triangles.BoxRefinement

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Plane.Point.Vector (displacement)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Triangles (InteriorPoint)
open Purelib.Geometry.Triangles.Crossing.Chain (point)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)

/-- The two literal ordered children of a bounded edge split. -/
@[expose] def edgeFaces (a b c middle : Canonical) : List CoordinateTriangle :=
  [⟨a, middle, c⟩, ⟨middle, b, c⟩]

/-- Strict coordinates at one literal edge-child occurrence. -/
abbrev edgeChildInterior (a b c middle : Canonical) (index : Fin 2) :=
  FaceInterior ((edgeFaces a b c middle).get ⟨index.val, index.isLt⟩)

/-- A nonzero edge child retains its strict point in the cyclic parent.

The nonzero signed area supplies the needed positive split fraction and
nonzero parent determinant, even when the other child is collapsed.
-/
theorem edge_child_strictInterior (a b c middle : Canonical) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1)
    (reading : Affine.affineCombination (1 - time) (point a) time (point b) = point middle)
    (index : Fin 2) (child : edgeChildInterior a b c middle index)
    (nonzero : coordinateTriangleArea ((edgeFaces a b c middle).get index).first
      ((edgeFaces a b c middle).get index).second ((edgeFaces a b c middle).get index).third ≠ 0) :
    ∃ parent : InteriorPoint (point a) (point b) (point c),
      parent.point = child.point ∧
      positionDeterminant (displacement (point a) (point b)) (displacement (point a) (point c)) ≠ 0 := by
  have factors := edge_area_factors (c := point c) time reading.symm
  refine Fin.cases ?_ (fun rest => Fin.cases ?_ (fun empty => Fin.elim0 empty) rest) index child nonzero
  · intro child nonzero
    have detNonzero : positionDeterminant (displacement (point a) (point b))
        (displacement (point a) (point c)) ≠ 0 := by
      intro zero
      apply nonzero
      change coordinateTriangleArea a middle c = 0
      rw [signed_determinant, factors.1, zero, Fraction.Field.mul_zero_direct,
        Fraction.Field.zero_div_direct]
    have positive : 0 < time := lt_of_le_of_ne lower (Ne.symm (by
      intro zero
      apply nonzero
      change coordinateTriangleArea a middle c = 0
      rw [signed_determinant, factors.1, zero, Fraction.Field.zero_mul_direct,
        Fraction.Field.zero_div_direct]))
    exact ⟨InteriorPoint.edgeFirstParent time upper positive reading.symm child,
      (InteriorPoint.edgeFirstParent_readback time upper positive reading.symm child).1, detNonzero⟩
  · intro child nonzero
    have detNonzero : positionDeterminant (displacement (point a) (point b))
        (displacement (point a) (point c)) ≠ 0 := by
      intro zero
      apply nonzero
      change coordinateTriangleArea middle b c = 0
      rw [signed_determinant, factors.2, zero, Fraction.Field.mul_zero_direct,
        Fraction.Field.zero_div_direct]
    have positive : 0 < 1 - time := lt_of_le_of_ne (Arithmetic.sub_nonneg_direct upper) (Ne.symm (by
      intro zero
      apply nonzero
      change coordinateTriangleArea middle b c = 0
      rw [signed_determinant, factors.2, zero, Fraction.Field.zero_mul_direct,
        Fraction.Field.zero_div_direct]))
    exact ⟨InteriorPoint.edgeSecondParent time lower positive reading.symm child,
      (InteriorPoint.edgeSecondParent_readback time lower positive reading.symm child).1, detNonzero⟩

/-- Distinct ordered edge children have no common strict point in a nondegenerate parent. -/
theorem edge_children_disjoint (a b c middle : Canonical) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1)
    (reading : Affine.affineCombination (1 - time) (point a) time (point b) = point middle)
    (first : edgeChildInterior a b c middle 0) (second : edgeChildInterior a b c middle 1)
    (nonzero : coordinateTriangleArea a middle c ≠ 0) : first.point ≠ second.point := by
  obtain ⟨_, _, determinant⟩ := edge_child_strictInterior a b c middle time lower upper reading 0 first nonzero
  exact InteriorPoint.edgeChildren_disjoint time lower upper reading.symm first second determinant

/-- Equal strict points of nonzero edge children select the same ordered occurrence. -/
theorem edge_children_unique (a b c middle : Canonical) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1)
    (reading : Affine.affineCombination (1 - time) (point a) time (point b) = point middle)
    (firstIndex lastIndex : Fin 2) (first : edgeChildInterior a b c middle firstIndex)
    (last : edgeChildInterior a b c middle lastIndex)
    (firstNonzero : coordinateTriangleArea ((edgeFaces a b c middle).get firstIndex).first
      ((edgeFaces a b c middle).get firstIndex).second ((edgeFaces a b c middle).get firstIndex).third ≠ 0)
    (lastNonzero : coordinateTriangleArea ((edgeFaces a b c middle).get lastIndex).first
      ((edgeFaces a b c middle).get lastIndex).second ((edgeFaces a b c middle).get lastIndex).third ≠ 0)
    (same : first.point = last.point) : firstIndex = lastIndex := by
  rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) firstIndex with rfl | rfl <;>
    rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) lastIndex with rfl | rfl
  · rfl
  · exact False.elim (edge_children_disjoint a b c middle time lower upper reading first last firstNonzero same)
  · exact False.elim (edge_children_disjoint a b c middle time lower upper reading last first lastNonzero same.symm)
  · rfl

/-- A nonzero child of a first-to-second insertion retains its strict parent point. -/
theorem firstSecond_child_strictInterior (parent : CoordinateTriangle) (inserted : Canonical)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1)
    (reading : Affine.affineCombination (1 - time) (point parent.first) time (point parent.second) = point inserted)
    (index : Fin 2) (child : edgeChildInterior parent.first parent.second parent.third inserted index)
    (nonzero : coordinateTriangleArea ((edgeFaces parent.first parent.second parent.third inserted).get index).first
      ((edgeFaces parent.first parent.second parent.third inserted).get index).second
      ((edgeFaces parent.first parent.second parent.third inserted).get index).third ≠ 0) :
    ∃ result : FaceInterior parent, result.point = child.point := by
  obtain ⟨result, same, _⟩ := edge_child_strictInterior parent.first parent.second parent.third inserted
    time lower upper reading index child nonzero
  exact ⟨result, same⟩

/-- A nonzero child of a second-to-third insertion retains its strict parent point. -/
theorem secondThird_child_strictInterior (parent : CoordinateTriangle) (inserted : Canonical)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1)
    (reading : Affine.affineCombination (1 - time) (point parent.second) time (point parent.third) = point inserted)
    (index : Fin 2) (child : edgeChildInterior parent.second parent.third parent.first inserted index)
    (nonzero : coordinateTriangleArea ((edgeFaces parent.second parent.third parent.first inserted).get index).first
      ((edgeFaces parent.second parent.third parent.first inserted).get index).second
      ((edgeFaces parent.second parent.third parent.first inserted).get index).third ≠ 0) :
    ∃ result : FaceInterior parent, result.point = child.point := by
  obtain ⟨result, same, _⟩ := edge_child_strictInterior parent.second parent.third parent.first inserted
    time lower upper reading index child nonzero
  exact ⟨result.rotate.rotate, same⟩

/-- A nonzero child of a third-to-first insertion retains its strict parent point. -/
theorem thirdFirst_child_strictInterior (parent : CoordinateTriangle) (inserted : Canonical)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1)
    (reading : Affine.affineCombination (1 - time) (point parent.third) time (point parent.first) = point inserted)
    (index : Fin 2) (child : edgeChildInterior parent.third parent.first parent.second inserted index)
    (nonzero : coordinateTriangleArea ((edgeFaces parent.third parent.first parent.second inserted).get index).first
      ((edgeFaces parent.third parent.first parent.second inserted).get index).second
      ((edgeFaces parent.third parent.first parent.second inserted).get index).third ≠ 0) :
    ∃ result : FaceInterior parent, result.point = child.point := by
  obtain ⟨result, same, _⟩ := edge_child_strictInterior parent.third parent.first parent.second inserted
    time lower upper reading index child nonzero
  exact ⟨result.rotate, same⟩

/-- Signed area of an occurrence. -/
private abbrev edgeFaceArea (face : CoordinateTriangle) :=
  coordinateTriangleArea face.first face.second face.third

/-- Transport a strict witness without changing its point. -/
private def edgeInteriorCast {first last : CoordinateTriangle} (same : first = last)
    (witness : FaceInterior first) : FaceInterior last := same ▸ witness

/-- The transported witness reads the original point. -/
private theorem edgeInteriorCast_point {first last : CoordinateTriangle} (same : first = last)
    (witness : FaceInterior first) : (edgeInteriorCast same witness).point = witness.point := by
  cases same
  rfl

/-- Map an output occurrence to its exact previous occurrence or the selected parent. -/
private theorem edge_occurrence_previous {original : CoordinateTriangle}
    (before after : List CoordinateTriangle) (parent : CoordinateTriangle) (inserted : Canonical)
    (position : Insertion (point inserted) (point parent.first) (point parent.second) (point parent.third))
    (previous : Refinement original (before ++ parent :: after))
    (lengthTwo : (children parent inserted position).length = 2)
    (transport : ∀ (child : Fin (children parent inserted position).length)
      (witness : FaceInterior ((children parent inserted position).get child)),
      edgeFaceArea ((children parent inserted position).get child) ≠ 0 →
      ∃ result : FaceInterior parent, result.point = witness.point)
    (index : Fin (before ++ (children parent inserted position ++ after)).length)
    (witness : FaceInterior ((before ++ (children parent inserted position ++ after)).get index))
    (nonzero : edgeFaceArea ((before ++ (children parent inserted position ++ after)).get index) ≠ 0) :
    ∃ old : Fin (before ++ parent :: after).length,
      ∃ retained : FaceInterior ((before ++ parent :: after).get old),
        retained.point = witness.point ∧ edgeFaceArea ((before ++ parent :: after).get old) ≠ 0 ∧
        ((old.val < before.length ∧ index.val = old.val) ∨
          (old.val = before.length ∧ ∃ child : Fin (children parent inserted position).length,
            index.val = before.length + child.val ∧
            ∃ childPoint : FaceInterior ((children parent inserted position).get child),
              childPoint.point = witness.point ∧
              edgeFaceArea ((children parent inserted position).get child) ≠ 0) ∨
          (before.length < old.val ∧ index.val = old.val + 1)) := by
  rcases Refinement.insert_occurrence_cases before after parent inserted position previous index with
    ⟨localIndex, offset, faceReading⟩ | ⟨localIndex, offset, faceReading⟩ | ⟨localIndex, offset, faceReading⟩
  · obtain ⟨old, oldOffset, oldReading⟩ := previous_prefix_occurrence before after parent localIndex
    have faceEq := faceReading.trans oldReading.symm
    have oldNonzero : edgeFaceArea ((before ++ parent :: after).get old) ≠ 0 :=
      fun zero => nonzero ((congrArg edgeFaceArea faceEq).trans zero)
    refine ⟨old, edgeInteriorCast faceEq witness, edgeInteriorCast_point faceEq witness, oldNonzero, Or.inl ?_⟩
    constructor
    · have bound := localIndex.isLt
      omega0
    · omega0
  · let child := edgeInteriorCast faceReading witness
    have childPoint : child.point = witness.point := edgeInteriorCast_point faceReading witness
    have childNonzero : edgeFaceArea ((children parent inserted position).get localIndex) ≠ 0 :=
      fun zero => nonzero ((congrArg edgeFaceArea faceReading).trans zero)
    obtain ⟨parentPoint, parentReading⟩ := transport localIndex child childNonzero
    have parentNonzero := child_parent_nonzero parent inserted position
      ((children parent inserted position).get localIndex) (List.getElem_mem localIndex.isLt) childNonzero
    let old : Fin (before ++ parent :: after).length := ⟨before.length, parentIndex_bound before after parent⟩
    have oldReading : (before ++ parent :: after).get old = parent := parentIndex_read before after parent
    have oldNonzero : edgeFaceArea ((before ++ parent :: after).get old) ≠ 0 :=
      fun zero => parentNonzero ((congrArg edgeFaceArea oldReading).symm.trans zero)
    refine ⟨old, edgeInteriorCast oldReading.symm parentPoint, ?_, oldNonzero, Or.inr (Or.inl ?_)⟩
    · exact (edgeInteriorCast_point oldReading.symm parentPoint).trans (parentReading.trans childPoint)
    · exact ⟨rfl, localIndex, offset, child, childPoint, childNonzero⟩
  · obtain ⟨old, oldOffset, oldReading⟩ := previous_suffix_occurrence before after parent localIndex
    have faceEq := faceReading.trans oldReading.symm
    have oldNonzero : edgeFaceArea ((before ++ parent :: after).get old) ≠ 0 :=
      fun zero => nonzero ((congrArg edgeFaceArea faceEq).trans zero)
    refine ⟨old, edgeInteriorCast faceEq witness, edgeInteriorCast_point faceEq witness,
      oldNonzero, Or.inr (Or.inr ?_)⟩
    constructor <;> omega0

/-- Combine original occurrence uniqueness with disjoint edge children. -/
private theorem insert_edge_unique {original : CoordinateTriangle}
    (before after : List CoordinateTriangle) (parent : CoordinateTriangle) (inserted : Canonical)
    (position : Insertion (point inserted) (point parent.first) (point parent.second) (point parent.third))
    (previous : Refinement original (before ++ parent :: after))
    (unique : previous.StrictInteriorUnique)
    (lengthTwo : (children parent inserted position).length = 2)
    (transport : ∀ (child : Fin (children parent inserted position).length)
      (witness : FaceInterior ((children parent inserted position).get child)),
      edgeFaceArea ((children parent inserted position).get child) ≠ 0 →
      ∃ result : FaceInterior parent, result.point = witness.point)
    (childUnique : ∀ (i j : Fin (children parent inserted position).length)
      (first : FaceInterior ((children parent inserted position).get i))
      (last : FaceInterior ((children parent inserted position).get j)),
      edgeFaceArea ((children parent inserted position).get i) ≠ 0 →
      edgeFaceArea ((children parent inserted position).get j) ≠ 0 → first.point = last.point → i = j) :
    (Refinement.insert before after parent inserted position previous).StrictInteriorUnique := by
  intro firstIndex lastIndex first last firstNonzero lastNonzero same
  obtain ⟨firstOld, firstRetained, firstReading, firstOldNonzero, firstPosition⟩ :=
    edge_occurrence_previous before after parent inserted position previous lengthTwo transport
      firstIndex first firstNonzero
  obtain ⟨lastOld, lastRetained, lastReading, lastOldNonzero, lastPosition⟩ :=
    edge_occurrence_previous before after parent inserted position previous lengthTwo transport
      lastIndex last lastNonzero
  have oldEqual := unique firstOld lastOld firstRetained lastRetained firstOldNonzero lastOldNonzero
    (firstReading.trans (same.trans lastReading.symm))
  have oldValues := congrArg Fin.val oldEqual
  rcases firstPosition with ⟨firstSide, firstOffset⟩ |
    ⟨firstSide, firstChild, firstOffset, firstPoint, firstPointReading, firstArea⟩ |
    ⟨firstSide, firstOffset⟩
  all_goals rcases lastPosition with ⟨lastSide, lastOffset⟩ |
    ⟨lastSide, lastChild, lastOffset, lastPoint, lastPointReading, lastArea⟩ |
    ⟨lastSide, lastOffset⟩
  all_goals try (apply Fin.ext; omega0)
  have childrenEqual := childUnique firstChild lastChild firstPoint lastPoint firstArea lastArea
    (firstPointReading.trans (same.trans lastPointReading.symm))
  have childValues := congrArg Fin.val childrenEqual
  apply Fin.ext
  omega0

/-- A bounded firstSecond insertion preserves uniqueness at actual face occurrences.

The original occurrence indices and both nonzero child areas are retained,
including the collapsed child at either endpoint.
-/
theorem Refinement.insert_firstSecond_strictInteriorUnique {original : CoordinateTriangle}
    (before after : List CoordinateTriangle) (parent : CoordinateTriangle) (inserted : Canonical)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1)
    (reading : Affine.affineCombination (1 - time) (point parent.first) time (point parent.second) = point inserted)
    (previous : Refinement original (before ++ parent :: after))
    (unique : previous.StrictInteriorUnique) :
    (Refinement.insert before after parent inserted
      (.firstSecond time lower upper reading) previous).StrictInteriorUnique := by
  apply insert_edge_unique before after parent inserted (.firstSecond time lower upper reading) previous unique rfl
  · exact firstSecond_child_strictInterior parent inserted time lower upper reading
  · exact edge_children_unique parent.first parent.second parent.third inserted time lower upper reading

/-- A bounded secondThird insertion preserves uniqueness at actual face occurrences.

The original occurrence indices and both nonzero child areas are retained,
including the collapsed child at either endpoint.
-/
theorem Refinement.insert_secondThird_strictInteriorUnique {original : CoordinateTriangle}
    (before after : List CoordinateTriangle) (parent : CoordinateTriangle) (inserted : Canonical)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1)
    (reading : Affine.affineCombination (1 - time) (point parent.second) time (point parent.third) = point inserted)
    (previous : Refinement original (before ++ parent :: after))
    (unique : previous.StrictInteriorUnique) :
    (Refinement.insert before after parent inserted
      (.secondThird time lower upper reading) previous).StrictInteriorUnique := by
  apply insert_edge_unique before after parent inserted (.secondThird time lower upper reading) previous unique rfl
  · exact secondThird_child_strictInterior parent inserted time lower upper reading
  · exact edge_children_unique parent.second parent.third parent.first inserted time lower upper reading

/-- A bounded thirdFirst insertion preserves uniqueness at actual face occurrences.

The original occurrence indices and both nonzero child areas are retained,
including the collapsed child at either endpoint.
-/
theorem Refinement.insert_thirdFirst_strictInteriorUnique {original : CoordinateTriangle}
    (before after : List CoordinateTriangle) (parent : CoordinateTriangle) (inserted : Canonical)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1)
    (reading : Affine.affineCombination (1 - time) (point parent.third) time (point parent.first) = point inserted)
    (previous : Refinement original (before ++ parent :: after))
    (unique : previous.StrictInteriorUnique) :
    (Refinement.insert before after parent inserted
      (.thirdFirst time lower upper reading) previous).StrictInteriorUnique := by
  apply insert_edge_unique before after parent inserted (.thirdFirst time lower upper reading) previous unique rfl
  · exact thirdFirst_child_strictInterior parent inserted time lower upper reading
  · exact edge_children_unique parent.third parent.first parent.second inserted time lower upper reading

end Purelib.Geometry.Triangles.BoxRefinement
