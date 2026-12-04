module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Transition.TargetFace.Clip.Bank
public import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Point.Affine
import Purelib.Geometry.Triangles.Containment
import Purelib.Geometry.Triangles.BoxRefinement.LineCuts
import Purelib.Tactic.Ring

/-! # Read the actual arrangement triangles of a source face cover in both original section meshes -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.AxisFaceCover

open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data renaming Vector → FiniteEntries
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Triangles (LiesOnTriangle)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Geometry.Triangles.BoxRefinement.RectangleCover (VerticesIn)
open Purelib.Geometry.Triangles.Crossing.Chain (point)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

variable {box : Box} {leftInput rightInput : SectionInput box} {equation : Sparse Rational 3}
  {left : Prepared leftInput equation} {right : Prepared rightInput equation}
  {count : Nat} {source : Fin left.flat.faceCount} {axis : Fin 3}
  {candidate : Fin count → Fin right.flat.faceCount}

/-- Every original coordinate triangle contains its three own ordered corners. -/
private theorem self_vertices (triangle : CoordinateTriangle) : VerticesIn triangle triangle := by
  refine ⟨?_, ?_, ?_⟩
  · refine LiesOnTriangle.ofWeights _ _ _ _ 1 0 0 (by decide) (by decide) (by decide) (by decide) ?_
    apply Point.ext <;> dsimp only [Affine.affineCombinationThree] <;> ring1
  · refine LiesOnTriangle.ofWeights _ _ _ _ 0 1 0 (by decide) (by decide) (by decide) (by decide) ?_
    apply Point.ext <;> dsimp only [Affine.affineCombinationThree] <;> ring1
  · refine LiesOnTriangle.ofWeights _ _ _ _ 0 0 1 (by decide) (by decide) (by decide) (by decide) ?_
    apply Point.ext <;> dsimp only [Affine.affineCombinationThree] <;> ring1

/-- Read the original cyclic corner of an actual arrangement triangle. -/
private def triangleCorner (triangle : CoordinateTriangle) (slot : Fin 3) : Canonical :=
  Fin.cases triangle.first (Fin.cases triangle.second (fun _ => triangle.third)) slot

/-- Each exact arrangement triangle has all three corners within the original projected source face. -/
private theorem sourceVertices (ready : AxisFaceCover left source right axis candidate)
    (child : Fin ready.scan.work.leaves.length) :
    VerticesIn (ready.scan.work.leaves.get child) (left.axisFaceChart axis source) := by
  let original := left.axisFaceChart axis source
  have closed : TriangleClosed (FaceContains original) :=
    fun _ _ _ _ first second third inside => LiesOnTriangle.trans inside first second third
  have initial (triangle) (member : triangle ∈ [original]) : VerticesIn triangle original := by
    cases member with
    | head => exact self_vertices original
    | tail _ absent => nomatch absent
  exact ready.scan.work.preserves (FaceContains original) closed initial
    (ready.scan.work.leaves.get child) (List.get_mem ready.scan.work.leaves child)

/-- Each retained corner belongs to the same original triangle as the three-vertex placement. -/
private theorem contains_corner {child parent : CoordinateTriangle} (vertices : VerticesIn child parent)
    (slot : Fin 3) : FaceContains parent (point (triangleCorner child slot)) := by
  rcases (by decide +kernel : ∀ index : Fin 3, index = 0 ∨ index = 1 ∨ index = 2) slot with rfl | rfl | rfl
  · exact vertices.1
  · exact vertices.2.1
  · exact vertices.2.2

/-- The actual planar corner of an original retained cut occurrence. -/
public def childCorner (ready : AxisFaceCover left source right axis candidate)
    (child : Fin ready.scan.work.leaves.length) (slot : Fin 3) : Canonical :=
  triangleCorner (ready.scan.work.leaves.get child) slot

set_option genInjectivity false in
/-- A retained arrangement triangle with convex rows in its original source face and assigned target face.

The original arrangement occurrence fixes all three projected corners.
Both physical triangles read the same corners in the common chart.
-/
public structure Piece (ready : AxisFaceCover left source right axis candidate)
    (child : Fin ready.scan.work.leaves.length) where
  /-- The exact original candidate occurrence selected by the arrangement check. -/
  target : { occurrence : Fin count //
    VerticesIn (ready.scan.work.leaves.get child) (right.axisFaceChart axis (candidate occurrence)) }
  /-- Convex source rows for the actual three arrangement corners in order. -/
  sourceRows : FiniteEntries { weight : Fin 3 → Rational // (∀ k, 0 ≤ weight k) ∧ sumFin weight = 1 } 3
  /-- Convex target rows of the same arrangement corners in the one retained target face. -/
  targetRows : FiniteEntries { weight : Fin 3 → Rational // (∀ k, 0 ≤ weight k) ∧ sumFin weight = 1 } 3
  /-- Each original source row reads the exact retained cut corner. -/
  source_read : ∀ slot,
    axisTag axis (left.linearPosition source (sourceRows.get slot).val) = ready.childCorner child slot
  /-- Each original target row reads the same exact retained cut corner. -/
  target_read : ∀ slot,
    axisTag axis (right.linearPosition (candidate target.val) (targetRows.get slot).val) = ready.childCorner child slot

/-- Build both actual spatial coordinate banks of one original retained arrangement triangle. -/
public def readPiece (ready : AxisFaceCover left source right axis candidate)
    (child : Fin ready.scan.work.leaves.length) : Piece ready child := by
  let target := (ready.scan.placements.get child).sourceIndex (ready.covered child)
  let sourceRow := fun slot => left.axisFaceWeights axis source (ready.childCorner child slot)
    (contains_corner (ready.sourceVertices child) slot)
  let targetRow := fun slot => right.axisFaceWeights axis (candidate target.val) (ready.childCorner child slot)
    (contains_corner target.property slot)
  refine ⟨target, vectorOfFn (fun slot => (sourceRow slot).val), vectorOfFn (fun slot => (targetRow slot).val),
    fun slot => ?_, fun slot => ?_⟩
  · rw [vectorOfFn_apply]
    exact (sourceRow slot).property
  · rw [vectorOfFn_apply]
    exact (targetRow slot).property

namespace Piece

variable {ready : AxisFaceCover left source right axis candidate} {child : Fin ready.scan.work.leaves.length}

/-- Read one corner of the retained target triangle as a hit on its actual source corner ray. -/
public def hit (piece : Piece ready child) (slot : Fin 3) :
    Hit (left.linearPosition source (piece.sourceRows.get slot).val) right axis candidate :=
  ⟨piece.target.val, piece.targetRows.get slot, (piece.target_read slot).trans (piece.source_read slot).symm⟩

end Piece

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.AxisFaceCover
