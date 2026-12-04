module

public import Purelib.Geometry.Triangles.BoxRefinement

/-! # Strict interiors of actual refinement faces

The original interior-star insertion gives three ordered occurrences. Their
strict interiors are disjoint when the original coordinate determinant is
nonzero. Edge insertions and flips require separate geometric arguments.
-/

public section

namespace Purelib.Geometry.Triangles.BoxRefinement

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane.Point.Vector (displacement)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Triangles (InteriorPoint)
open Purelib.Geometry.Triangles.Crossing.Chain (point)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Integration.Energy.AffineTriangle (coordinateTriangleArea)

/-- Strict barycentric coordinates at a face's actual ordered vertices. -/
abbrev FaceInterior (face : CoordinateTriangle) :=
  InteriorPoint (point face.first) (point face.second) (point face.third)

/-- The occurrence-indexed strict-interior uniqueness property of an actual refinement.

Both indices select faces from the same ordered output list. Each selected
face must have nonzero signed coordinate area, and both positive-coordinate
witnesses retain the same rational point. This proposition does not assert
that an arbitrary refinement satisfies it.
-/
abbrev Refinement.StrictInteriorUnique {original : CoordinateTriangle} {faces : List CoordinateTriangle}
    (_work : Refinement original faces) : Prop :=
  ∀ (firstIndex lastIndex : Fin faces.length)
    (first : FaceInterior (faces.get firstIndex)) (last : FaceInterior (faces.get lastIndex)),
    coordinateTriangleArea (faces.get firstIndex).first (faces.get firstIndex).second
      (faces.get firstIndex).third ≠ 0 →
    coordinateTriangleArea (faces.get lastIndex).first (faces.get lastIndex).second
      (faces.get lastIndex).third ≠ 0 →
    first.point = last.point → firstIndex = lastIndex

/-- The original refinement has only one occurrence. -/
theorem Refinement.original_strictInteriorUnique (original : CoordinateTriangle) :
    (Refinement.original : Refinement original [original]).StrictInteriorUnique := by
  intro first last _ _ _ _ _
  exact Fin.cases (Fin.cases rfl (fun empty => Fin.elim0 empty) last)
    (fun empty => Fin.elim0 empty) first

/-- A cyclic presentation converts strict coordinates without changing their point. -/
private theorem CyclicFace.strictInterior {face : CoordinateTriangle} {a b c : Canonical}
    (cycle : CyclicFace face a b c) (witness : FaceInterior face) :
    ∃ standard : InteriorPoint (point a) (point b) (point c), standard.point = witness.point := by
  rcases cycle with same | same | same
  · cases same
    exact ⟨witness, rfl⟩
  · cases same
    exact ⟨witness.rotate.rotate, rfl⟩
  · cases same
    exact ⟨witness.rotate, rfl⟩

/-- A strict witness transfers to the same cyclic face and point.

The supplied cyclic presentation preserves the original coordinates and the
point witnessed by the strictly positive barycentric weights.
-/
theorem CyclicFace.fromStrictInterior {face : CoordinateTriangle} {a b c : Canonical}
    (cycle : CyclicFace face a b c) (witness : InteriorPoint (point a) (point b) (point c)) :
    ∃ result : FaceInterior face, result.point = witness.point := by
  rcases cycle with same | same | same
  · cases same
    exact ⟨witness, rfl⟩
  · cases same
    exact ⟨witness.rotate, rfl⟩
  · cases same
    exact ⟨witness.rotate.rotate, rfl⟩

/-- Replacing one cyclic occurrence preserves every original index and strict point. -/
private theorem cyclicReplacement_at (before after : List CoordinateTriangle)
    {a b c : Canonical} (old new : CoordinateTriangle)
    (first : CyclicFace old a b c) (second : CyclicFace new a b c) :
    ∀ (index : Nat) (newBound : index < (before ++ new :: after).length)
      (oldBound : index < (before ++ old :: after).length)
      (witness : FaceInterior ((before ++ new :: after)[index]'newBound)),
      ∃ retained : FaceInterior ((before ++ old :: after)[index]'oldBound),
        retained.point = witness.point ∧
        coordinateTriangleArea ((before ++ old :: after)[index]'oldBound).first
          ((before ++ old :: after)[index]'oldBound).second
          ((before ++ old :: after)[index]'oldBound).third =
        coordinateTriangleArea ((before ++ new :: after)[index]'newBound).first
          ((before ++ new :: after)[index]'newBound).second
          ((before ++ new :: after)[index]'newBound).third := by
  induction before with
  | nil =>
    intro index newBound oldBound witness
    cases index with
    | zero =>
      obtain ⟨standard, standardPoint⟩ := second.strictInterior witness
      obtain ⟨retained, retainedPoint⟩ := first.fromStrictInterior standard
      exact ⟨retained, retainedPoint.trans standardPoint, first.area.trans second.area.symm⟩
    | succ index => exact ⟨witness, rfl, rfl⟩
  | cons head tail ih =>
    intro index newBound oldBound witness
    cases index with
    | zero => exact ⟨witness, rfl, rfl⟩
    | succ index =>
      exact ih index (Nat.lt_of_succ_lt_succ newBound) (Nat.lt_of_succ_lt_succ oldBound) witness

/-- A cyclic presentation step preserves strict-interior uniqueness at the original list positions.

The unchanged prefix and suffix keep their original positions even when face
values repeat. The selected face keeps the same signed area and strict point,
including when coordinates coincide or the selected area vanishes.
-/
theorem Refinement.cyclic_strictInteriorUnique {original : CoordinateTriangle}
    (before after : List CoordinateTriangle) (a b c : Canonical) (old new : CoordinateTriangle)
    (first : CyclicFace old a b c) (second : CyclicFace new a b c)
    (previous : Refinement original (before ++ old :: after))
    (unique : previous.StrictInteriorUnique) :
    (Refinement.cyclic before after a b c old new first second previous).StrictInteriorUnique := by
  have lengths : (before ++ old :: after).length = (before ++ new :: after).length := by
    clear previous unique
    induction before with
    | nil => rfl
    | cons head tail ih => exact congrArg Nat.succ ih
  intro firstIndex lastIndex firstPoint lastPoint firstNonzero lastNonzero same
  have firstBound : firstIndex.val < (before ++ old :: after).length := by
    rw [lengths]
    exact firstIndex.isLt
  have lastBound : lastIndex.val < (before ++ old :: after).length := by
    rw [lengths]
    exact lastIndex.isLt
  obtain ⟨oldFirst, oldFirstPoint, firstArea⟩ :=
    cyclicReplacement_at before after old new first second firstIndex.val firstIndex.isLt firstBound firstPoint
  obtain ⟨oldLast, oldLastPoint, lastArea⟩ :=
    cyclicReplacement_at before after old new first second lastIndex.val lastIndex.isLt lastBound lastPoint
  have equal := unique ⟨firstIndex.val, firstBound⟩ ⟨lastIndex.val, lastBound⟩ oldFirst oldLast
    (fun zero => firstNonzero (firstArea.symm.trans zero))
    (fun zero => lastNonzero (lastArea.symm.trans zero))
    (oldFirstPoint.trans (same.trans oldLastPoint.symm))
  exact Fin.ext (congrArg (fun index : Fin (before ++ old :: after).length => index.val) equal)

/-- The three literal ordered faces produced by an interior insertion. -/
@[expose] def starFaces (parent : CoordinateTriangle) (inserted : Canonical) : List CoordinateTriangle :=
  [⟨parent.first, parent.second, inserted⟩, ⟨parent.second, parent.third, inserted⟩,
    ⟨parent.third, parent.first, inserted⟩]

/-- The ordered star is precisely the actual insertion output. -/
theorem children_interior (parent : CoordinateTriangle) (inserted : Canonical)
    (value : InteriorPoint (point parent.first) (point parent.second) (point parent.third))
    (reading : value.point = point inserted) :
    children parent inserted (.interior value reading) = starFaces parent inserted := rfl

/-- A strict witness at an original star occurrence uses its retained child index. -/
abbrev starChildInterior (parent : CoordinateTriangle) (inserted : Canonical) (index : Fin 3) :=
  FaceInterior ((starFaces parent inserted).get ⟨index.val, by exact index.isLt⟩)

/-- Equal strict points of two actual ordered star faces have equal occurrence indices.

The determinant assumption belongs to the original parent, and the two
witnesses retain their actual face vertices and the inserted coordinate.
This theorem makes no claim about an edge insertion or a subsequent flip.
-/
theorem star_children_unique (parent : CoordinateTriangle) (inserted : Canonical)
    (value : InteriorPoint (point parent.first) (point parent.second) (point parent.third))
    (reading : value.point = point inserted)
    (nonzero : positionDeterminant (displacement (point parent.first) (point parent.second))
      (displacement (point parent.first) (point parent.third)) ≠ 0)
    (firstIndex lastIndex : Fin 3) (first : starChildInterior parent inserted firstIndex)
    (last : starChildInterior parent inserted lastIndex) (same : first.point = last.point) :
    firstIndex = lastIndex := by
  have child (index : Fin 3) (witness : starChildInterior parent inserted index) :
      ∃ result : value.ChildInterior index, result.point = witness.point := by
    rcases (by decide : ∀ index : Fin 3, index = 0 ∨ index = 1 ∨ index = 2) index with
      rfl | rfl | rfl <;>
      refine ⟨⟨witness.firstWeight, witness.secondWeight, witness.thirdWeight,
        witness.firstPositive, witness.secondPositive, witness.thirdPositive,
        witness.normalized, witness.point, ?_⟩, rfl⟩ <;>
      rw [reading] <;> exact witness.point_eq
  obtain ⟨firstChild, firstPoint⟩ := child firstIndex first
  obtain ⟨lastChild, lastPoint⟩ := child lastIndex last
  apply value.strict_children_unique firstIndex lastIndex firstChild lastChild nonzero
  exact firstPoint.trans (same.trans lastPoint.symm)

/-- The actual one-step interior insertion satisfies occurrence uniqueness.

The conclusion refers to the ordered list produced by the real refinement
constructor; the hypothesis is nondegeneracy of its original parent. It does
not establish preservation through subsequent edge insertions or flips.
-/
theorem Refinement.interior_strictInteriorUnique (parent : CoordinateTriangle) (inserted : Canonical)
    (value : InteriorPoint (point parent.first) (point parent.second) (point parent.third))
    (reading : value.point = point inserted)
    (nonzero : positionDeterminant (displacement (point parent.first) (point parent.second))
      (displacement (point parent.first) (point parent.third)) ≠ 0) :
    (Refinement.insert [] [] parent inserted (.interior value reading) .original).StrictInteriorUnique := by
  intro first last firstPoint lastPoint _ _ same
  exact star_children_unique parent inserted value reading nonzero first last firstPoint lastPoint same

end Purelib.Geometry.Triangles.BoxRefinement
