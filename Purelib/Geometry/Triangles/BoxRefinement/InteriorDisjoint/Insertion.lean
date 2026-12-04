module

public import Purelib.Geometry.Triangles.BoxRefinement.InteriorDisjoint
import Purelib.Data.List.Append
import Purelib.Tactic.QuotientFreeOmega

/-! # Strict interiors of an inserted star

The three literal children inherit their strict interior points from the
original parent, retaining their ordered child indices.
-/

public section

namespace Purelib.Geometry.Triangles.BoxRefinement

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Geometry.Triangles (InteriorPoint)
open Purelib.Geometry.Triangles.Crossing.Chain (point)
open Purelib.Geometry.Plane.Point.Vector (displacement)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Integration.Energy.AffineTriangle (coordinateTriangleArea)

/-- A nonzero insertion child has a nonzero parent signed area.

The child is an occurrence of the actual insertion output. Its retained area
factor makes a zero parent area imply a zero child area, even for an edge or
vertex insertion.
-/
theorem child_parent_nonzero (parent : CoordinateTriangle) (inserted : Canonical)
    (position : Insertion (point inserted) (point parent.first) (point parent.second) (point parent.third))
    (child : CoordinateTriangle) (member : child ∈ children parent inserted position)
    (nonzero : coordinateTriangleArea child.first child.second child.third ≠ 0) :
    coordinateTriangleArea parent.first parent.second parent.third ≠ 0 := by
  intro zero
  obtain ⟨factor, _, area⟩ := children_factor parent inserted position child member
  apply nonzero
  rw [area, zero]
  exact Purelib.Data.Rat.Fraction.Field.mul_zero_direct factor

/-- A strict point of an ordered star child is a strict point of its actual parent.

The parent witness is obtained by substituting the insertion's positive
barycentric coordinates into the child witness and retains the same point.
-/
theorem star_child_strictInterior (parent : CoordinateTriangle) (inserted : Canonical)
    (value : InteriorPoint (point parent.first) (point parent.second) (point parent.third))
    (reading : value.point = point inserted) (index : Fin 3)
    (witness : starChildInterior parent inserted index) :
    ∃ result : FaceInterior parent, result.point = witness.point := by
  have child : ∃ result : value.ChildInterior index, result.point = witness.point := by
    rcases (by decide : ∀ index : Fin 3, index = 0 ∨ index = 1 ∨ index = 2) index with
      rfl | rfl | rfl <;>
      refine ⟨⟨witness.firstWeight, witness.secondWeight, witness.thirdWeight,
        witness.firstPositive, witness.secondPositive, witness.thirdPositive,
        witness.normalized, witness.point, ?_⟩, rfl⟩ <;>
      rw [reading] <;> exact witness.point_eq
  obtain ⟨child, same⟩ := child
  obtain ⟨result, parentPoint⟩ := value.strict_child_contains index child
  exact ⟨result, parentPoint.trans same⟩

/-- A nonzero actual star child certifies the parent's nonzero determinant.

The child's signed-area factor first certifies the parent area, and the
parent's signed-area identity then rules out a zero determinant.
-/
theorem star_child_parent_determinant_nonzero (parent : CoordinateTriangle) (inserted : Canonical)
    (value : InteriorPoint (point parent.first) (point parent.second) (point parent.third))
    (reading : value.point = point inserted) (index : Fin 3)
    (nonzero : coordinateTriangleArea ((starFaces parent inserted).get ⟨index.val, index.isLt⟩).first
      ((starFaces parent inserted).get ⟨index.val, index.isLt⟩).second
      ((starFaces parent inserted).get ⟨index.val, index.isLt⟩).third ≠ 0) :
    positionDeterminant (displacement (point parent.first) (point parent.second))
      (displacement (point parent.first) (point parent.third)) ≠ 0 := by
  have parentNonzero := child_parent_nonzero parent inserted (.interior value reading)
    ((starFaces parent inserted).get ⟨index.val, index.isLt⟩)
    (by exact List.getElem_mem index.isLt) nonzero
  intro zero
  apply parentNonzero
  rw [signed_determinant, zero, Purelib.Data.Rat.Fraction.Field.zero_div_direct]

/-- Equal strict points in two star occurrences have equal indices when one child is nonzero.

The required parent nondegeneracy is derived from that actual child's area;
no separate parent determinant hypothesis is needed.
-/
theorem star_children_unique_of_nonzero (parent : CoordinateTriangle) (inserted : Canonical)
    (value : InteriorPoint (point parent.first) (point parent.second) (point parent.third))
    (reading : value.point = point inserted) (firstIndex lastIndex : Fin 3)
    (first : starChildInterior parent inserted firstIndex) (last : starChildInterior parent inserted lastIndex)
    (nonzero : coordinateTriangleArea ((starFaces parent inserted).get ⟨firstIndex.val, firstIndex.isLt⟩).first
      ((starFaces parent inserted).get ⟨firstIndex.val, firstIndex.isLt⟩).second
      ((starFaces parent inserted).get ⟨firstIndex.val, firstIndex.isLt⟩).third ≠ 0)
    (same : first.point = last.point) : firstIndex = lastIndex :=
  star_children_unique parent inserted value reading
    (star_child_parent_determinant_nonzero parent inserted value reading firstIndex nonzero)
    firstIndex lastIndex first last same

/-- The selected parent retains its original index after any preceding occurrences. -/
theorem parentIndex_bound (before after : List CoordinateTriangle) (parent : CoordinateTriangle) :
    before.length < (before ++ parent :: after).length := by
  induction before with
  | nil => exact Nat.zero_lt_succ _
  | cons head tail ih => exact Nat.succ_lt_succ ih

/-- Reading the selected original position yields the parent occurrence. -/
theorem parentIndex_read (before after : List CoordinateTriangle) (parent : CoordinateTriangle) :
    (before ++ parent :: after).get ⟨before.length, parentIndex_bound before after parent⟩ = parent := by
  induction before with
  | nil => rfl
  | cons head tail ih => exact ih

/-- A star child cannot share a strict point with another original nonzero occurrence.

The selected parent and the other face retain their original positions in the
previous refinement, even when their face values are repeated. The child is
transported to its parent using its actual barycentric and signed-area evidence.
-/
theorem Refinement.star_child_disjoint_previous {original : CoordinateTriangle}
    (before after : List CoordinateTriangle) (parent : CoordinateTriangle) (inserted : Canonical)
    (value : InteriorPoint (point parent.first) (point parent.second) (point parent.third))
    (reading : value.point = point inserted)
    (previous : Refinement original (before ++ parent :: after))
    (unique : previous.StrictInteriorUnique)
    (childIndex : Fin 3) (child : starChildInterior parent inserted childIndex)
    (childNonzero : coordinateTriangleArea ((starFaces parent inserted).get ⟨childIndex.val, childIndex.isLt⟩).first
      ((starFaces parent inserted).get ⟨childIndex.val, childIndex.isLt⟩).second
      ((starFaces parent inserted).get ⟨childIndex.val, childIndex.isLt⟩).third ≠ 0)
    (otherIndex : Fin (before ++ parent :: after).length)
    (other : FaceInterior ((before ++ parent :: after).get otherIndex))
    (otherNonzero : coordinateTriangleArea ((before ++ parent :: after).get otherIndex).first
      ((before ++ parent :: after).get otherIndex).second
      ((before ++ parent :: after).get otherIndex).third ≠ 0)
    (distinct : otherIndex.val ≠ before.length) : child.point ≠ other.point := by
  obtain ⟨parentPoint, parentReading⟩ := star_child_strictInterior parent inserted value reading childIndex child
  have parentNonzero := child_parent_nonzero parent inserted (.interior value reading)
    ((starFaces parent inserted).get ⟨childIndex.val, childIndex.isLt⟩)
    (List.getElem_mem childIndex.isLt) childNonzero
  have uniqueAt := unique ⟨before.length, parentIndex_bound before after parent⟩ otherIndex
  rw [parentIndex_read] at uniqueAt
  intro same
  have indices := uniqueAt parentPoint other parentNonzero otherNonzero (parentReading.trans same)
  exact distinct (congrArg Fin.val indices).symm

/-- Each output position lies in the retained prefix, inserted faces, or retained suffix. -/
private theorem insertion_occurrence_cases (before inserted after : List CoordinateTriangle)
    (index : Fin (before ++ (inserted ++ after)).length) :
    (∃ localIndex : Fin before.length, index.val = localIndex.val ∧
      (before ++ (inserted ++ after)).get index = before.get localIndex) ∨
    (∃ localIndex : Fin inserted.length, index.val = before.length + localIndex.val ∧
      (before ++ (inserted ++ after)).get index = inserted.get localIndex) ∨
    (∃ localIndex : Fin after.length, index.val = before.length + inserted.length + localIndex.val ∧
      (before ++ (inserted ++ after)).get index = after.get localIndex) := by
  have total : index.val < before.length + (inserted.length + after.length) := by
    have lengths := (Append.length_append before (inserted ++ after)).trans
      (congrArg (Nat.add before.length) (Append.length_append inserted after))
    exact Nat.lt_of_lt_of_eq index.isLt lengths
  by_cases prefixBound : index.val < before.length
  · left
    refine ⟨⟨index.val, prefixBound⟩, rfl, ?_⟩
    exact Append.getElem_append_left before (inserted ++ after)
      index.val prefixBound index.isLt
  · by_cases inside : index.val < before.length + inserted.length
    · right; left
      have bound : index.val - before.length < inserted.length := by omega0
      have offset : before.length + (index.val - before.length) = index.val := by omega0
      have tailBound : index.val - before.length < (inserted ++ after).length := by
        have arithmetic : index.val - before.length < inserted.length + after.length := by omega0
        exact Nat.lt_of_lt_of_eq arithmetic (Append.length_append inserted after).symm
      refine ⟨⟨index.val - before.length, bound⟩, offset.symm, ?_⟩
      have outer := Append.getElem_append_right before (inserted ++ after)
        (index.val - before.length) tailBound (offset.symm ▸ index.isLt)
      have inner := Append.getElem_append_left inserted after
        (index.val - before.length) bound tailBound
      exact (getElem_congr rfl offset (offset.symm ▸ index.isLt)).symm.trans (outer.trans inner)
    · right; right
      have bound : index.val - (before.length + inserted.length) < after.length := by omega0
      have offset : before.length + inserted.length + (index.val - (before.length + inserted.length)) =
          index.val := by omega0
      have tailBound : inserted.length + (index.val - (before.length + inserted.length)) <
          (inserted ++ after).length := by
        have arithmetic : inserted.length + (index.val - (before.length + inserted.length)) <
            inserted.length + after.length := by omega0
        exact Nat.lt_of_lt_of_eq arithmetic (Append.length_append inserted after).symm
      have outerBound : before.length + (inserted.length + (index.val - (before.length + inserted.length))) <
          (before ++ (inserted ++ after)).length := by
        have shifted : before.length + (inserted.length + (index.val - (before.length + inserted.length))) =
            index.val := by omega0
        exact shifted.symm ▸ index.isLt
      refine ⟨⟨index.val - (before.length + inserted.length), bound⟩, offset.symm, ?_⟩
      have outer := Append.getElem_append_right before (inserted ++ after)
        (inserted.length + (index.val - (before.length + inserted.length))) tailBound outerBound
      have inner := Append.getElem_append_right inserted after
        (index.val - (before.length + inserted.length)) bound tailBound
      have shifted : before.length + (inserted.length + (index.val - (before.length + inserted.length))) =
          index.val := by omega0
      exact (getElem_congr rfl shifted outerBound).symm.trans (outer.trans inner)

/-- Classify a face occurrence of an actual insertion by its original list segment.

The selected output position reads either the retained prefix, an actual
child, or the retained suffix. Its original natural index is kept as an
explicit offset, including when face values coincide.
-/
theorem Refinement.insert_occurrence_cases {original : CoordinateTriangle}
    (before after : List CoordinateTriangle) (parent : CoordinateTriangle) (inserted : Canonical)
    (position : Insertion (point inserted) (point parent.first) (point parent.second) (point parent.third))
    (_previous : Refinement original (before ++ parent :: after))
    (index : Fin (before ++ (children parent inserted position ++ after)).length) :
    (∃ localIndex : Fin before.length, index.val = localIndex.val ∧
      (before ++ (children parent inserted position ++ after)).get index = before.get localIndex) ∨
    (∃ localIndex : Fin (children parent inserted position).length,
      index.val = before.length + localIndex.val ∧
      (before ++ (children parent inserted position ++ after)).get index =
        (children parent inserted position).get localIndex) ∨
    (∃ localIndex : Fin after.length,
      index.val = before.length + (children parent inserted position).length + localIndex.val ∧
      (before ++ (children parent inserted position ++ after)).get index = after.get localIndex) :=
  insertion_occurrence_cases before (children parent inserted position) after index

/-- A prefix index embeds in the previous list without changing its face. -/
theorem previous_prefix_occurrence (before after : List CoordinateTriangle) (parent : CoordinateTriangle)
    (index : Fin before.length) :
    ∃ old : Fin (before ++ parent :: after).length, old.val = index.val ∧
      (before ++ parent :: after).get old = before.get index := by
  have lengths := Append.length_append before (parent :: after)
  have bound : index.val < (before ++ parent :: after).length := by
    have arithmetic : index.val < before.length + (parent :: after).length := by omega0
    exact Nat.lt_of_lt_of_eq arithmetic lengths.symm
  exact ⟨⟨index.val, bound⟩, rfl,
    Append.getElem_append_left before (parent :: after) index.val index.isLt bound⟩

/-- A suffix index embeds after the selected parent in the previous list. -/
theorem previous_suffix_occurrence (before after : List CoordinateTriangle) (parent : CoordinateTriangle)
    (index : Fin after.length) :
    ∃ old : Fin (before ++ parent :: after).length, old.val = before.length + 1 + index.val ∧
      (before ++ parent :: after).get old = after.get index := by
  have tailBound : index.val + 1 < (parent :: after).length := Nat.succ_lt_succ index.isLt
  have offset : before.length + (index.val + 1) = before.length + 1 + index.val := by omega0
  have lengths := Append.length_append before (parent :: after)
  have bound : before.length + (index.val + 1) < (before ++ parent :: after).length := by
    have arithmetic : before.length + (index.val + 1) < before.length + (parent :: after).length := by omega0
    exact Nat.lt_of_lt_of_eq arithmetic lengths.symm
  refine ⟨⟨before.length + (index.val + 1), bound⟩, offset, ?_⟩
  exact Append.getElem_append_right before (parent :: after) (index.val + 1) tailBound bound

/-- Signed coordinate area read from one face. -/
private abbrev insertionFaceArea (face : CoordinateTriangle) :=
  coordinateTriangleArea face.first face.second face.third

/-- Transport a strict face witness along equal face values. -/
private def strictInterior_cast {first last : CoordinateTriangle} (same : first = last)
    (witness : FaceInterior first) : FaceInterior last := same ▸ witness

/-- Transporting a strict face witness along equal face values retains its point. -/
private theorem strictInterior_cast_point {first last : CoordinateTriangle} (same : first = last)
    (witness : FaceInterior first) : (strictInterior_cast same witness).point = witness.point := by
  cases same
  rfl

/-- An output witness has a previous witness at its exact parent or retained occurrence. -/
private theorem star_occurrence_previous (before after : List CoordinateTriangle)
    (parent : CoordinateTriangle) (inserted : Canonical)
    (value : InteriorPoint (point parent.first) (point parent.second) (point parent.third))
    (reading : value.point = point inserted)
    (index : Fin (before ++ (starFaces parent inserted ++ after)).length)
    (witness : FaceInterior ((before ++ (starFaces parent inserted ++ after)).get index))
    (nonzero : insertionFaceArea ((before ++ (starFaces parent inserted ++ after)).get index) ≠ 0) :
    ∃ old : Fin (before ++ parent :: after).length,
      ∃ retained : FaceInterior ((before ++ parent :: after).get old),
        retained.point = witness.point ∧ insertionFaceArea ((before ++ parent :: after).get old) ≠ 0 ∧
        ((old.val < before.length ∧ index.val = old.val) ∨
          (old.val = before.length ∧ ∃ child : Fin 3,
            index.val = before.length + child.val ∧ ∃ childPoint : starChildInterior parent inserted child,
              childPoint.point = witness.point ∧
              insertionFaceArea ((starFaces parent inserted).get ⟨child.val, child.isLt⟩) ≠ 0) ∨
          (before.length < old.val ∧ index.val = old.val + 2)) := by
  rcases insertion_occurrence_cases before (starFaces parent inserted) after index with
    ⟨localIndex, offset, faceReading⟩ | ⟨localIndex, offset, faceReading⟩ | ⟨localIndex, offset, faceReading⟩
  · obtain ⟨old, oldOffset, oldReading⟩ := previous_prefix_occurrence before after parent localIndex
    have faceEq := faceReading.trans oldReading.symm
    have oldNonzero : insertionFaceArea ((before ++ parent :: after).get old) ≠ 0 :=
      fun zero => nonzero ((congrArg insertionFaceArea faceEq).trans zero)
    refine ⟨old, strictInterior_cast faceEq witness, strictInterior_cast_point faceEq witness, oldNonzero, Or.inl ?_⟩
    constructor
    · have bound := localIndex.isLt
      omega0
    · omega0
  · change Fin 3 at localIndex
    have faceEq : (before ++ (starFaces parent inserted ++ after)).get index =
        (starFaces parent inserted).get ⟨localIndex.val, localIndex.isLt⟩ := faceReading
    let child : FaceInterior ((starFaces parent inserted).get ⟨localIndex.val, localIndex.isLt⟩) :=
      strictInterior_cast faceEq witness
    have childPoint : child.point = witness.point := strictInterior_cast_point faceEq witness
    have childNonzero : insertionFaceArea ((starFaces parent inserted).get ⟨localIndex.val, localIndex.isLt⟩) ≠ 0 :=
      fun zero => nonzero ((congrArg insertionFaceArea faceEq).trans zero)
    obtain ⟨parentPoint, parentReading⟩ := star_child_strictInterior parent inserted value reading localIndex child
    have parentNonzero := child_parent_nonzero parent inserted (.interior value reading)
      ((starFaces parent inserted).get ⟨localIndex.val, localIndex.isLt⟩)
      (List.getElem_mem localIndex.isLt) childNonzero
    let old : Fin (before ++ parent :: after).length := ⟨before.length, parentIndex_bound before after parent⟩
    have oldReading : (before ++ parent :: after).get old = parent := parentIndex_read before after parent
    have oldNonzero : insertionFaceArea ((before ++ parent :: after).get old) ≠ 0 :=
      fun zero => parentNonzero ((congrArg insertionFaceArea oldReading).symm.trans zero)
    refine ⟨old, strictInterior_cast oldReading.symm parentPoint, ?_, oldNonzero, Or.inr (Or.inl ?_)⟩
    · exact (strictInterior_cast_point oldReading.symm parentPoint).trans (parentReading.trans childPoint)
    · exact ⟨rfl, localIndex, offset, child, childPoint, childNonzero⟩
  · obtain ⟨old, oldOffset, oldReading⟩ := previous_suffix_occurrence before after parent localIndex
    change index.val = before.length + 3 + localIndex.val at offset
    have faceEq := faceReading.trans oldReading.symm
    have oldNonzero : insertionFaceArea ((before ++ parent :: after).get old) ≠ 0 :=
      fun zero => nonzero ((congrArg insertionFaceArea faceEq).trans zero)
    refine ⟨old, strictInterior_cast faceEq witness, strictInterior_cast_point faceEq witness,
      oldNonzero, Or.inr (Or.inr ?_)⟩
    constructor <;> omega0

/-- An interior insertion preserves strict-interior uniqueness of its actual refinement.

Every nonzero output occurrence transports its strict point to the selected
parent or its original retained occurrence. Previous uniqueness identifies
those original indices; when both outputs lie in the star, the actual child
nonzero area supplies the parent determinant needed for star uniqueness.
-/
theorem Refinement.insert_interior_strictInteriorUnique {original : CoordinateTriangle}
    (before after : List CoordinateTriangle) (parent : CoordinateTriangle) (inserted : Canonical)
    (value : InteriorPoint (point parent.first) (point parent.second) (point parent.third))
    (reading : value.point = point inserted)
    (previous : Refinement original (before ++ parent :: after))
    (unique : previous.StrictInteriorUnique) :
    (Refinement.insert before after parent inserted (.interior value reading) previous).StrictInteriorUnique := by
  intro firstIndex lastIndex first last firstNonzero lastNonzero same
  obtain ⟨firstOld, firstRetained, firstReading, firstOldNonzero, firstPosition⟩ :=
    star_occurrence_previous before after parent inserted value reading firstIndex first firstNonzero
  obtain ⟨lastOld, lastRetained, lastReading, lastOldNonzero, lastPosition⟩ :=
    star_occurrence_previous before after parent inserted value reading lastIndex last lastNonzero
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
  have childrenEqual := star_children_unique_of_nonzero parent inserted value reading
    firstChild lastChild firstPoint lastPoint firstArea
    (firstPointReading.trans (same.trans lastPointReading.symm))
  have childValues := congrArg Fin.val childrenEqual
  apply Fin.ext
  omega0

end Purelib.Geometry.Triangles.BoxRefinement
