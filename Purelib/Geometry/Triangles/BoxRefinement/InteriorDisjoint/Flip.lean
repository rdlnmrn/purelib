module

public import Purelib.Geometry.Triangles.BoxRefinement.InteriorDisjoint.Boundary
public import Purelib.Geometry.Triangles.BoxRefinement.FlipBoundary
import Purelib.Geometry.Triangles.BoxRefinement.InteriorDisjoint.FlipLocal
import Purelib.Geometry.Triangles.BoxRefinement.InteriorDisjoint.Insertion
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring
import Purelib.Geometry.Triangles.SignedArea

/-! # Occurrence uniqueness for diagonal flips -/

public section

namespace Purelib.Geometry.Triangles.BoxRefinement

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Triangles (LiesOnTriangle)
open Purelib.Geometry.Triangles.Crossing.Chain (point)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)

attribute [local instance high] Purelib.Algebra.Group.Negation.subNegZeroMonoid

/-- A nonzero replacement has at least one nonzero original face.

The alternatives refer to the two original ordered faces. The conclusion uses
only the retained bounded crossing and includes endpoint crossings.
-/
theorem DiagonalCrossing.old_area_nonzero_of_new {a b c d : Canonical}
    (crossing : DiagonalCrossing a b c d)
    (newNonzero : coordinateTriangleArea a b d ≠ 0 ∨ coordinateTriangleArea b c d ≠ 0) :
    coordinateTriangleArea a b c ≠ 0 ∨ coordinateTriangleArea a c d ≠ 0 := by
  by_cases firstZero : coordinateTriangleArea a b c = 0
  · right
    intro secondZero
    have factors := crossing.new_factors
    rw [firstZero, secondZero] at factors
    rcases newNonzero with first | second
    · apply first
      calc
        _ = crossing.firstTime * (0 + 0) := factors.1
        _ = 0 := by ring1
    · apply second
      calc
        _ = (1 - crossing.firstTime) * (0 + 0) := factors.2
        _ = 0 := by ring1
  · exact Or.inl firstZero

/-- A bounded point of the old diagonal belongs to both actual old faces.

The presentations may be cyclic and the point may be either endpoint. No
nondegeneracy or separation assumption is required.
-/
theorem diagonal_mem_old_faces {a b c d : Canonical} (first second : CoordinateTriangle)
    (firstCycle : CyclicFace first a b c) (secondCycle : CyclicFace second a c d)
    (query : Point Rational) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1)
    (reading : Affine.affineCombination (1 - time) (point a) time (point c) = query) :
    LiesOnTriangle query (point first.first) (point first.second) (point first.third) ∧
    LiesOnTriangle query (point second.first) (point second.second) (point second.third) := by
  have firstMember : LiesOnTriangle query (point a) (point b) (point c) := by
    apply LiesOnTriangle.ofWeights _ _ _ _ (1 - time) 0 time
      (Arithmetic.sub_nonneg_direct upper) (by decide) lower (by ring1)
    rw [← reading]
    apply Point.ext <;> dsimp only [Affine.affineCombinationThree, Affine.affineCombination] <;> ring1
  have secondMember : LiesOnTriangle query (point a) (point c) (point d) := by
    apply LiesOnTriangle.ofWeights _ _ _ _ (1 - time) time 0
      (Arithmetic.sub_nonneg_direct upper) lower (by decide) (by ring1)
    rw [← reading]
    apply Point.ext <;> dsimp only [Affine.affineCombinationThree, Affine.affineCombination] <;> ring1
  constructor
  · rcases firstCycle with same | same | same
    · cases same; exact firstMember
    · cases same; exact firstMember.rotate
    · cases same; exact firstMember.rotate.rotate
  · rcases secondCycle with same | same | same
    · cases same; exact secondMember
    · cases same; exact secondMember.rotate
    · cases same; exact secondMember.rotate.rotate

/-- A classified new-face point cannot be strict in an untouched old occurrence.

The two selected old indices and the other index belong to the original list,
even when their face values repeat. The diagonal alternative uses closed
membership in a nonzero old face; its parameter may be an endpoint.
-/
theorem Refinement.classified_flip_excludes_other {original : CoordinateTriangle}
    {faces : List CoordinateTriangle} (previous : Refinement original faces)
    (unique : previous.StrictInteriorUnique) {a b c d : Canonical}
    (crossing : DiagonalCrossing a b c d) (first second : CoordinateTriangle)
    (firstCycle : CyclicFace first a b c) (secondCycle : CyclicFace second a c d)
    (firstIndex secondIndex otherIndex : Fin faces.length)
    (firstReading : faces.get firstIndex = first) (secondReading : faces.get secondIndex = second)
    (firstDistinct : otherIndex ≠ firstIndex) (secondDistinct : otherIndex ≠ secondIndex)
    (query : Point Rational) (inside : FaceInterior (faces.get otherIndex))
    (otherNonzero : coordinateTriangleArea (faces.get otherIndex).first (faces.get otherIndex).second
      (faces.get otherIndex).third ≠ 0) (same : inside.point = query)
    (newNonzero : coordinateTriangleArea a b d ≠ 0 ∨ coordinateTriangleArea b c d ≠ 0)
    (location : OldFaceLocation first second a c query) (area : location.Nonzero) : False := by
  cases location with
  | inl old =>
    have indices := unique firstIndex otherIndex
    rw [firstReading] at indices
    exact firstDistinct (indices old.val inside area otherNonzero (old.property.trans same.symm)).symm
  | inr rest =>
    cases rest with
    | inl old =>
      have indices := unique secondIndex otherIndex
      rw [secondReading] at indices
      exact secondDistinct (indices old.val inside area otherNonzero (old.property.trans same.symm)).symm
    | inr segment =>
      obtain ⟨firstMember, secondMember⟩ := diagonal_mem_old_faces first second firstCycle secondCycle
        query segment.val segment.property.1 segment.property.2.1 segment.property.2.2
      rcases crossing.old_area_nonzero_of_new newNonzero with firstNonzero | secondNonzero
      · have indices := previous.closed_strict_unique unique firstIndex otherIndex query
        rw [firstReading] at indices
        have actualNonzero : coordinateTriangleArea first.first first.second first.third ≠ 0 :=
          fun zero => firstNonzero (firstCycle.area.symm.trans zero)
        exact firstDistinct (indices firstMember inside same actualNonzero otherNonzero).symm
      · have indices := previous.closed_strict_unique unique secondIndex otherIndex query
        rw [secondReading] at indices
        have actualNonzero : coordinateTriangleArea second.first second.second second.third ≠ 0 :=
          fun zero => secondNonzero (secondCycle.area.symm.trans zero)
        exact secondDistinct (indices secondMember inside same actualNonzero otherNonzero).symm

/-- Replacing one occurrence leaves every other natural index unchanged. -/
private theorem replace_read (before after : List CoordinateTriangle) (old new : CoordinateTriangle) :
    ∀ (index : Nat) (newBound : index < (before ++ new :: after).length)
      (oldBound : index < (before ++ old :: after).length), index ≠ before.length →
      (before ++ new :: after)[index]'newBound = (before ++ old :: after)[index]'oldBound := by
  induction before with
  | nil =>
    intro index newBound oldBound different
    cases index with
    | zero => exact (different rfl).elim
    | succ index => rfl
  | cons head tail ih =>
    intro index newBound oldBound different
    cases index with
    | zero => rfl
    | succ index =>
      apply ih index (Nat.lt_of_succ_lt_succ newBound) (Nat.lt_of_succ_lt_succ oldBound)
      intro equal
      exact different (congrArg Nat.succ equal)

/-- A flip keeps the face value at every untouched original natural index. -/
private theorem flip_read (before between after : List CoordinateTriangle)
    (left right newLeft newRight : CoordinateTriangle) :
    ∀ (index : Nat) (newBound : index < (before ++ newLeft :: (between ++ newRight :: after)).length)
      (oldBound : index < (before ++ left :: (between ++ right :: after)).length),
      index ≠ before.length → index ≠ before.length + 1 + between.length →
      (before ++ newLeft :: (between ++ newRight :: after))[index]'newBound =
        (before ++ left :: (between ++ right :: after))[index]'oldBound := by
  induction before with
  | nil =>
    intro index newBound oldBound firstDifferent secondDifferent
    cases index with
    | zero => exact (firstDifferent rfl).elim
    | succ index =>
      apply replace_read between after right newRight index
        (Nat.lt_of_succ_lt_succ newBound) (Nat.lt_of_succ_lt_succ oldBound)
      intro equal
      apply secondDifferent
      simp only [List.length_nil, Nat.zero_add]
      omega0
  | cons head tail ih =>
    intro index newBound oldBound firstDifferent secondDifferent
    cases index with
    | zero => rfl
    | succ index =>
      apply ih index (Nat.lt_of_succ_lt_succ newBound) (Nat.lt_of_succ_lt_succ oldBound)
      · intro equal
        exact firstDifferent (congrArg Nat.succ equal)
      · intro equal
        apply secondDifferent
        simp only [List.length_cons]
        omega0

/-- A flip preserves the number of ordered face occurrences. -/
private theorem flip_length (before between after : List CoordinateTriangle)
    (left right newLeft newRight : CoordinateTriangle) :
    (before ++ left :: (between ++ right :: after)).length =
      (before ++ newLeft :: (between ++ newRight :: after)).length := by
  have middle : (between ++ right :: after).length = (between ++ newRight :: after).length := by
    induction between with
    | nil => rfl
    | cons head tail ih => exact congrArg Nat.succ ih
  induction before with
  | nil => exact congrArg Nat.succ middle
  | cons head tail ih => exact congrArg Nat.succ ih

/-- The right selected occurrence keeps its exact prefix and middle offset. -/
private theorem right_occurrence (before between after : List CoordinateTriangle)
    (left right : CoordinateTriangle) :
    ∃ index : Fin (before ++ left :: (between ++ right :: after)).length,
      index.val = before.length + 1 + between.length ∧
      (before ++ left :: (between ++ right :: after)).get index = right := by
  have presentation : before ++ left :: (between ++ right :: after) =
      (before ++ left :: between) ++ right :: after := by
    rw [List.append_assoc]
    rfl
  have offset : (before ++ left :: between).length = before.length + 1 + between.length := by
    simp only [List.length_append, List.length_cons]
    omega0
  have bound : before.length + 1 + between.length <
      (before ++ left :: (between ++ right :: after)).length := by
    rw [presentation, ← offset]
    exact parentIndex_bound (before ++ left :: between) after right
  refine ⟨⟨_, bound⟩, rfl, ?_⟩
  exact (getElem_congr presentation offset.symm bound).trans
    (parentIndex_read (before ++ left :: between) after right)

/-- Transport a strict witness to an equal face without changing its point. -/
private def flipInteriorCast {first second : CoordinateTriangle} (equal : first = second)
    (inside : FaceInterior first) : FaceInterior second := equal ▸ inside

/-- The transported strict witness retains its original point. -/
private theorem flipInteriorCast_point {first second : CoordinateTriangle} (equal : first = second)
    (inside : FaceInterior first) : (flipInteriorCast equal inside).point = inside.point := by
  cases equal
  rfl

/-- Read signed coordinate area from a single face. -/
private abbrev flipArea (face : CoordinateTriangle) :=
  coordinateTriangleArea face.first face.second face.third

/-- Transport nonzero area along equal face values. -/
private theorem flipArea_cast {first second : CoordinateTriangle} (equal : first = second)
    (nonzero : flipArea first ≠ 0) : flipArea second ≠ 0 :=
  fun zero => nonzero ((congrArg flipArea equal).trans zero)

/-- The actual two selected replacement faces preserve original occurrence uniqueness.

The unchanged occurrences keep their original natural indices, including when
coordinate face values repeat. The retained bounded crossing and the actual
cyclic presentations supply all geometry, including endpoint crossings.
-/
theorem Refinement.flip_strictInteriorUnique {original : CoordinateTriangle}
    (before between after : List CoordinateTriangle) (a b c d : Canonical)
    (left right newLeft newRight : CoordinateTriangle)
    (first : CyclicFace left a b c) (second : CyclicFace right a c d)
    (newFirst : CyclicFace newLeft a b d) (newSecond : CyclicFace newRight b c d)
    (crossing : DiagonalCrossing a b c d)
    (previous : Refinement original (before ++ left :: (between ++ right :: after)))
    (unique : previous.StrictInteriorUnique) :
    (Refinement.flip before between after left right newLeft newRight
      ⟨a, b, c, d, first, second, newFirst, newSecond, crossing⟩ previous).StrictInteriorUnique := by
  let oldFaces := before ++ left :: (between ++ right :: after)
  let newFaces := before ++ newLeft :: (between ++ newRight :: after)
  have lengths : oldFaces.length = newFaces.length :=
    flip_length before between after left right newLeft newRight
  let oldIndex (index : Fin newFaces.length) : Fin oldFaces.length :=
    ⟨index.val, lengths.symm ▸ index.isLt⟩
  let oldLeft : Fin oldFaces.length :=
    ⟨before.length, parentIndex_bound before (between ++ right :: after) left⟩
  have oldLeftRead : oldFaces.get oldLeft = left :=
    parentIndex_read before (between ++ right :: after) left
  obtain ⟨oldRight, oldRightOffset, oldRightRead⟩ := right_occurrence before between after left right
  obtain ⟨newRightIndex, newRightOffset, newRightRead⟩ :=
    right_occurrence before between after newLeft newRight
  have firstRead (index : Fin newFaces.length) (position : index.val = before.length) :
      newFaces.get index = newLeft := by
    have equal : index = ⟨before.length, parentIndex_bound before (between ++ newRight :: after) newLeft⟩ :=
      Fin.ext position
    rw [equal]
    exact parentIndex_read before (between ++ newRight :: after) newLeft
  have secondRead (index : Fin newFaces.length)
      (position : index.val = before.length + 1 + between.length) :
      newFaces.get index = newRight := by
    have equal : index = newRightIndex := Fin.ext (position.trans newRightOffset.symm)
    rw [equal]
    exact newRightRead
  have unchangedRead (index : Fin newFaces.length) (leftDifferent : index.val ≠ before.length)
      (rightDifferent : index.val ≠ before.length + 1 + between.length) :
      newFaces.get index = oldFaces.get (oldIndex index) :=
    flip_read before between after left right newLeft newRight index.val index.isLt
      (oldIndex index).isLt leftDifferent rightDifferent
  have excludes (index : Fin newFaces.length) (leftDifferent : index.val ≠ before.length)
      (rightDifferent : index.val ≠ before.length + 1 + between.length)
      (inside : FaceInterior (newFaces.get index)) (nonzero : flipArea (newFaces.get index) ≠ 0)
      (query : Point Rational) (same : inside.point = query)
      (newNonzero : coordinateTriangleArea a b d ≠ 0 ∨ coordinateTriangleArea b c d ≠ 0)
      (location : OldFaceLocation left right a c query) (area : location.Nonzero) : False := by
    have reading := unchangedRead index leftDifferent rightDifferent
    let oldPoint := flipInteriorCast reading inside
    have oldPointReading : oldPoint.point = query := (flipInteriorCast_point reading inside).trans same
    have oldNonzero := flipArea_cast reading nonzero
    have firstDifferent : oldIndex index ≠ oldLeft := by
      intro equal
      exact leftDifferent (congrArg Fin.val equal)
    have secondDifferent : oldIndex index ≠ oldRight := by
      intro equal
      exact rightDifferent ((congrArg Fin.val equal).trans oldRightOffset)
    exact previous.classified_flip_excludes_other unique crossing left right first second oldLeft oldRight
      (oldIndex index) oldLeftRead oldRightRead firstDifferent secondDifferent query oldPoint oldNonzero
      oldPointReading newNonzero location area
  have leftExcludes (inside : FaceInterior newLeft) (nonzero : flipArea newLeft ≠ 0)
      (index : Fin newFaces.length) (leftDifferent : index.val ≠ before.length)
      (rightDifferent : index.val ≠ before.length + 1 + between.length)
      (other : FaceInterior (newFaces.get index)) (otherNonzero : flipArea (newFaces.get index) ≠ 0)
      (same : other.point = inside.point) : False := by
    let location := crossing.classifyFirstFlipWithArea left right newLeft first second newFirst nonzero inside
    have canonicalNonzero : coordinateTriangleArea a b d ≠ 0 :=
      fun zero => nonzero (newFirst.area.trans zero)
    exact excludes index leftDifferent rightDifferent other otherNonzero inside.point same
      (.inl canonicalNonzero) location.val location.property
  have rightExcludes (inside : FaceInterior newRight) (nonzero : flipArea newRight ≠ 0)
      (index : Fin newFaces.length) (leftDifferent : index.val ≠ before.length)
      (rightDifferent : index.val ≠ before.length + 1 + between.length)
      (other : FaceInterior (newFaces.get index)) (otherNonzero : flipArea (newFaces.get index) ≠ 0)
      (same : other.point = inside.point) : False := by
    let location := crossing.classifySecondFlipWithArea left right newRight first second newSecond nonzero inside
    have canonicalNonzero : coordinateTriangleArea b c d ≠ 0 :=
      fun zero => nonzero (newSecond.area.trans zero)
    exact excludes index leftDifferent rightDifferent other otherNonzero inside.point same
      (.inr canonicalNonzero) location.val location.property
  intro firstIndex lastIndex firstPoint lastPoint firstNonzero lastNonzero same
  change Fin newFaces.length at firstIndex lastIndex
  change FaceInterior (newFaces.get firstIndex) at firstPoint
  change FaceInterior (newFaces.get lastIndex) at lastPoint
  change flipArea (newFaces.get firstIndex) ≠ 0 at firstNonzero
  change flipArea (newFaces.get lastIndex) ≠ 0 at lastNonzero
  by_cases firstLeft : firstIndex.val = before.length
  · let firstReading := firstRead firstIndex firstLeft
    let firstInside := flipInteriorCast firstReading firstPoint
    have firstArea := flipArea_cast firstReading firstNonzero
    by_cases lastLeft : lastIndex.val = before.length
    · apply Fin.ext
      exact firstLeft.trans lastLeft.symm
    · by_cases lastRight : lastIndex.val = before.length + 1 + between.length
      · let lastReading := secondRead lastIndex lastRight
        let lastInside := flipInteriorCast lastReading lastPoint
        have lastArea := flipArea_cast lastReading lastNonzero
        exact False.elim (crossing.cyclic_newFaces_disjoint newFirst newSecond firstInside lastInside
          firstArea lastArea ((flipInteriorCast_point firstReading firstPoint).trans
            (same.trans (flipInteriorCast_point lastReading lastPoint).symm)))
      · exact False.elim (leftExcludes firstInside firstArea lastIndex lastLeft lastRight lastPoint lastNonzero
          (same.symm.trans (flipInteriorCast_point firstReading firstPoint).symm))
  · by_cases firstRight : firstIndex.val = before.length + 1 + between.length
    · let firstReading := secondRead firstIndex firstRight
      let firstInside := flipInteriorCast firstReading firstPoint
      have firstArea := flipArea_cast firstReading firstNonzero
      by_cases lastLeft : lastIndex.val = before.length
      · let lastReading := firstRead lastIndex lastLeft
        let lastInside := flipInteriorCast lastReading lastPoint
        have lastArea := flipArea_cast lastReading lastNonzero
        exact False.elim (crossing.cyclic_newFaces_disjoint newFirst newSecond lastInside firstInside
          lastArea firstArea ((flipInteriorCast_point lastReading lastPoint).trans
            (same.symm.trans (flipInteriorCast_point firstReading firstPoint).symm)))
      · by_cases lastRight : lastIndex.val = before.length + 1 + between.length
        · apply Fin.ext
          exact firstRight.trans lastRight.symm
        · exact False.elim (rightExcludes firstInside firstArea lastIndex lastLeft lastRight lastPoint lastNonzero
            (same.symm.trans (flipInteriorCast_point firstReading firstPoint).symm))
    · by_cases lastLeft : lastIndex.val = before.length
      · let lastReading := firstRead lastIndex lastLeft
        let lastInside := flipInteriorCast lastReading lastPoint
        have lastArea := flipArea_cast lastReading lastNonzero
        exact False.elim (leftExcludes lastInside lastArea firstIndex firstLeft firstRight firstPoint firstNonzero
          (same.trans (flipInteriorCast_point lastReading lastPoint).symm))
      · by_cases lastRight : lastIndex.val = before.length + 1 + between.length
        · let lastReading := secondRead lastIndex lastRight
          let lastInside := flipInteriorCast lastReading lastPoint
          have lastArea := flipArea_cast lastReading lastNonzero
          exact False.elim (rightExcludes lastInside lastArea firstIndex firstLeft firstRight firstPoint firstNonzero
            (same.trans (flipInteriorCast_point lastReading lastPoint).symm))
        · have firstReading := unchangedRead firstIndex firstLeft firstRight
          have lastReading := unchangedRead lastIndex lastLeft lastRight
          let firstOld := flipInteriorCast firstReading firstPoint
          let lastOld := flipInteriorCast lastReading lastPoint
          have equal := unique (oldIndex firstIndex) (oldIndex lastIndex) firstOld lastOld
            (flipArea_cast firstReading firstNonzero) (flipArea_cast lastReading lastNonzero)
            ((flipInteriorCast_point firstReading firstPoint).trans
              (same.trans (flipInteriorCast_point lastReading lastPoint).symm))
          exact Fin.ext (congrArg (fun index : Fin oldFaces.length => index.val) equal)

end Purelib.Geometry.Triangles.BoxRefinement
