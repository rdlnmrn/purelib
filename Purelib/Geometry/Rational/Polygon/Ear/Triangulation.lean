module

public import Purelib.Geometry.Rational.Polygon.Ear
public import Purelib.Topology.Polygon.Stokes.VertexWord
import Purelib.Geometry.Rational.Affine.Triangle
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Vector.Basic
import Purelib.Data.Vector.Remove

/-!
# Positive triangulations from retained original corners

Clipping and reconstruction retain the same original vertex labels. The
inserted face is a cyclic rotation of its selected corner's cached triangle,
so its signed area reads that same cache. Old successor faces retain their
original positivity certificates without a new orientation assumption.
-/

public section

namespace Purelib.Geometry.Rational.Polygon.Ear

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational.Affine
open Purelib.Topology.Polygon

variable {vertexCount size faceCount : Nat}

namespace Corner

/-- The inserted first face reads the exact signed area cached by its original selected corner.

The computed clipping chord has the original predecessor and successor
labels. Their coordinate readbacks identify the same three retained
vertices, with only a cyclic rotation of their original orientation.
-/
theorem reinsert_area {coordinates : Fin vertexCount → Canonical}
    {vertices : Data.Vector (Fin vertexCount) (size + 2)} {position : Fin (size + 2)}
    (corner : Corner coordinates vertices position) (mesh : Stokes.Triangulation vertexCount faceCount)
    (boundary_eq : mesh.boundary = Stokes.VertexWord.boundary (Data.Vector.Remove.erase vertices position)) :
    Triangle.determinant
      (coordinates ((Stokes.VertexWord.reinsert vertices position mesh boundary_eq).faces 0).first)
      (coordinates ((Stokes.VertexWord.reinsert vertices position mesh boundary_eq).faces 0).second)
      (coordinates ((Stokes.VertexWord.reinsert vertices position mesh boundary_eq).faces 0).third) = corner.area := by
  rewrite [Stokes.VertexWord.reinsert_zero]
  have endpoints := Stokes.VertexWord.eraseSplit_edge vertices position
    (Nat.lt_of_le_of_lt (Nat.zero_le position.val) position.isLt)
  rewrite [endpoints]
  rewrite [← corner.third_eq, ← corner.first_eq, ← corner.second_eq]
  exact (Triangle.determinant_rotate _ _ _).trans corner.area_eq.symm

/-- The canonical three-label face reads the same area cached at any original corner of that triangle.

All three original corner positions differ only by cyclic rotation. The
coordinate readbacks compare their scalar determinants without rebuilding
or reducing a complete retained corner certificate.
-/
theorem triangle_area {coordinates : Fin vertexCount → Canonical}
    {vertices : Data.Vector (Fin vertexCount) 3} {position : Fin 3}
    (corner : Corner coordinates vertices position) :
    Triangle.determinant (coordinates (vertices 0)) (coordinates (vertices 1)) (coordinates (vertices 2)) =
      corner.area := by
  have first := corner.first_eq
  have second := corner.second_eq
  have third := corner.third_eq
  have area := corner.area_eq
  have cases : ∀ position : Fin 3, position = 0 ∨ position = 1 ∨ position = 2 := by decide
  rcases cases position with rfl | rfl | rfl
  · change corner.triangle.first = coordinates (vertices 2) at first
    change corner.triangle.second = coordinates (vertices 0) at second
    change corner.triangle.third = coordinates (vertices 1) at third
    rewrite [first, second, third] at area
    exact (area.trans (Triangle.determinant_rotate _ _ _)).symm
  · change corner.triangle.first = coordinates (vertices 0) at first
    change corner.triangle.second = coordinates (vertices 1) at second
    change corner.triangle.third = coordinates (vertices 2) at third
    rewrite [first, second, third] at area
    exact area.symm
  · change corner.triangle.first = coordinates (vertices 1) at first
    change corner.triangle.second = coordinates (vertices 2) at second
    change corner.triangle.third = coordinates (vertices 0) at third
    rewrite [first, second, third] at area
    exact (Triangle.determinant_rotate _ _ _).trans area.symm

end Corner

namespace Candidate

/-- Reinserting the selected original positive corner preserves positivity of every retained triangle face.

The new face consumes the candidate's cached area law. Each successor face
uses the exact original child mesh and its supplied pointwise induction
hypothesis; no new geometric or numerical orientation certificate is needed.
-/
theorem reinsert_positive {coordinates : Fin vertexCount → Canonical}
    {vertices : Data.Vector (Fin vertexCount) (size + 2)} {position : Fin (size + 2)}
    (candidate : Candidate coordinates vertices position) (mesh : Stokes.Triangulation vertexCount faceCount)
    (boundary_eq : mesh.boundary = Stokes.VertexWord.boundary (Data.Vector.Remove.erase vertices position))
    (positive : ∀ index, 0 < Triangle.determinant (coordinates (mesh.faces index).first)
      (coordinates (mesh.faces index).second) (coordinates (mesh.faces index).third)) (index : Fin (faceCount + 1)) :
    0 < Triangle.determinant
      (coordinates ((Stokes.VertexWord.reinsert vertices position mesh boundary_eq).faces index).first)
      (coordinates ((Stokes.VertexWord.reinsert vertices position mesh boundary_eq).faces index).second)
      (coordinates ((Stokes.VertexWord.reinsert vertices position mesh boundary_eq).faces index).third) := by
  refine Fin.cases ?_ (fun index => ?_) index
  · exact Eq.mp (congrArg (fun area => 0 < area) (candidate.corner.reinsert_area mesh boundary_eq).symm)
      candidate.positive
  · rewrite [Stokes.VertexWord.reinsert_succ]
    exact positive index

/-- A selected original corner of a three-label word certifies its canonical terminal triangle's positive area. -/
theorem triangle_positive {coordinates : Fin vertexCount → Canonical}
    {vertices : Data.Vector (Fin vertexCount) 3} {position : Fin 3}
    (candidate : Candidate coordinates vertices position) (index : Fin 1) :
    0 < Triangle.determinant
      (coordinates ((Stokes.Triangulation.triangle ⟨vertices 0, vertices 1, vertices 2⟩).faces index).first)
      (coordinates ((Stokes.Triangulation.triangle ⟨vertices 0, vertices 1, vertices 2⟩).faces index).second)
      (coordinates ((Stokes.Triangulation.triangle ⟨vertices 0, vertices 1, vertices 2⟩).faces index).third) := by
  rewrite [Stokes.Triangulation.triangle_faces]
  exact Eq.mp (congrArg (fun area => 0 < area) candidate.corner.triangle_area.symm) candidate.positive

end Candidate

end Purelib.Geometry.Rational.Polygon.Ear
