module

public import Purelib.Geometry.Space.Sphere.Stereographic.Cells.Dissection.Partition
public import Purelib.Geometry.Space.Sphere.Stereographic.Cells.Dissection.CrossFace
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Map.Differential

/-! # Global multiplicity of the original sphere cells

The strict original triangle and cap images are separated on and across
faces. Boundary images, including collapsed edges, remain explicit.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Cells.Dissection

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Space.Sphere.Stereographic.Sector (Boundaries)
open Purelib.Geometry.Surfaces.Atlas (CellBoundary CellPreimage)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.RationalFunctions.Curve.RationalCurve

variable {boundaries : Boundaries} (prepared : ∀ face : Fin 8,
  Turning.Prepared (boundaries.curve (quadrant face) 1) 0 1)
variable (triangles caps : Fin 8 → RationalMap)
variable (triangleOriginal : ∀ face, triangles face = Sector.Triangle.Radial.Map.ofQuadrant (quadrant face))
variable (capOriginal : ∀ face, caps face = Sector.Cap.Map.ofPrepared (prepared face))
variable (word : List (Fin 8 × Fin 2))

include prepared triangleOriginal capOriginal

/-- The original cells on different faces have disjoint strict physical images. -/
theorem cells_faces_disjoint : Surfaces.Atlas.CellFacesDisjoint position
    (fun cell : Fin 8 × Fin 2 => cell.1) (fun _ => Box.unit) (cellMaps triangles caps) word := by
  apply cellFacesDisjoint boundaries (fun face => (face, 0)) (fun face => (face, 1))
    (fun cell => cell.1) (fun _ => Box.unit) (cellMaps triangles caps) word
    (fun _ => rfl) (fun _ => rfl) prepared
  · intro face
    exact triangleOriginal face
  · intro face
    exact capOriginal face
  · intro cell _
    rcases cell with ⟨face, index⟩
    rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) index with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- The original determinant at any strict cell parameter is positive.

The supplied expression belongs to the same map occurrence. Its scale
is positive for a triangle, and both scale and time are positive for a cap.
-/
theorem cell_determinant_positive (expressions : ∀ cell, RationalMap.Expressions (cellMaps triangles caps cell))
    (cell : Fin 8 × Fin 2) (point : Point Rational) (inside : Box.unit.StrictContains ⟨point.x, point.y⟩) :
    0 < (expressions cell).determinant.eval (Point.environment point) := by
  rcases cell with ⟨face, index⟩
  rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) index with rfl | rfl
  · have original : cellMaps triangles caps (face, 0) = Sector.Triangle.Radial.Map.ofQuadrant (quadrant face) :=
      triangleOriginal face
    have determinant := Sector.Triangle.Radial.Map.determinant_eval (quadrant face)
      ((expressions (face, 0)).cast original) point
    rewrite [RationalMap.Expressions.cast_determinant] at determinant
    exact determinant.symm ▸ inside.1
  · have original : cellMaps triangles caps (face, 1) = Sector.Cap.Map.ofPrepared (prepared face) :=
      capOriginal face
    have positive := Sector.Cap.Map.determinant_positive (prepared face)
      ((expressions (face, 1)).cast original) point inside.1 inside.2.2.1
    rewrite [RationalMap.Expressions.cast_determinant] at positive
    exact positive

/-- The original saved preimage identifies the global strict fiber with signed multiplicity one.

The word and expression bank are retained. The regularity hypothesis excludes
all actual boundary images at the queried point, and the word must have no
repeated occurrences. Neither condition asserts a physical integral law.
-/
theorem global_multiplicity_one (expressions : ∀ cell, RationalMap.Expressions (cellMaps triangles caps cell))
    {face : Fin 8} {ambient : Vector3 Rational}
    (saved : CellPreimage position (fun cell : Fin 8 × Fin 2 => cell.1)
      (fun _ => Box.unit) (cellMaps triangles caps) word face ambient)
    (regular : ∀ index, ¬ CellBoundary position (fun cell : Fin 8 × Fin 2 => cell.1)
      (fun _ => Box.unit) (cellMaps triangles caps) word index ambient) (unique : word.Nodup) :
    (∀ otherFace (other : CellPreimage position (fun cell : Fin 8 × Fin 2 => cell.1)
      (fun _ => Box.unit) (cellMaps triangles caps) word otherFace ambient),
      other.1 = saved.1 ∧ other.2.val = saved.2.val) ∧
    (∀ cell, cell ∈ word → ((∃ point : Point Rational,
      Box.unit.StrictContains ⟨point.x, point.y⟩ ∧ (cellMaps triangles caps cell).Defined point ∧
        position cell.1 ((cellMaps triangles caps cell).eval point) = ambient) ↔ cell = saved.1)) ∧
    saved.signedOccurrenceCount expressions = 1 := by
  apply saved.global_multiplicity_one expressions
    (cells_disjoint prepared triangles caps triangleOriginal capOriginal word)
    (cells_faces_disjoint prepared triangles caps triangleOriginal capOriginal word)
    (cells_injective prepared triangles caps triangleOriginal capOriginal word) regular unique
  exact cell_determinant_positive prepared triangles caps triangleOriginal capOriginal expressions
    saved.1 saved.2.val (saved.strict_of_not_boundary (regular face))

end Purelib.Geometry.Space.Sphere.Stereographic.Cells.Dissection

end
