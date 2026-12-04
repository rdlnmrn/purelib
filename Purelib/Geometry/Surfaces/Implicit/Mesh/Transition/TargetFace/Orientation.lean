module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Transition.TargetFace.Coverage
public import Purelib.Geometry.Surfaces.Triangulation.AffineCut.Triangle
import Purelib.Data.Fin.Check
import Purelib.Data.Rat.Fraction.ExplicitOrder.Sign
import Purelib.Geometry.Space.Face.Chart
import Purelib.Geometry.Triangles.SignedArea
import Purelib.LinearAlgebra.Coordinates3.Ray
import Purelib.Tactic.Ring

/-! # Orientation of actual children in the original target face -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.TargetFaceRows

open Purelib.Data.Fin (Check)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Face (Chart)
open Purelib.Geometry.Surfaces.Triangulation
open Purelib.Geometry.Triangles.Crossing.Chain (point)
open Purelib.Geometry.Triangles.SignedArea (triangleDoubleSignedArea)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open AffineCut (Coordinates areaVector triangleEdge trianglePosition trianglePosition_displacement
  trianglePosition_weight_eq)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {right : Prepared input equation} {index : Fin right.flat.faceCount} {corners : Fin 3 → Vector3 Rational}

/-- Twice the signed parameter area of the actual child in the original right face's cyclic chart. -/
@[expose] public def determinant (rows : TargetFaceRows right index corners) : Rational :=
  let chartCorner := fun slot => point (parameter (rows slot).val.val)
  triangleDoubleSignedArea (chartCorner 0) (chartCorner 1) (chartCorner 2)

/-- Transporting a row across an exact equality of its original spatial corner preserves its parameter. -/
private theorem parameter_transport {a b : Vector3 Rational}
    (row : Coordinates (rightFaceCorners right index) a) (same : a = b) :
    parameter ((same ▸ row : Coordinates (rightFaceCorners right index) b).val.val) = parameter row.val.val := by
  cases same
  rfl

/-- Moving each cached coordinate row to the same spatial corner preserves its signed determinant exactly. -/
public theorem determinant_transport {target : Fin 3 → Vector3 Rational}
    (rows : TargetFaceRows right index corners) (same : ∀ slot, corners slot = target slot) :
    determinant (fun slot => same slot ▸ rows slot) = determinant rows := by
  have read (slot : Fin 3) :
      parameter ((same slot ▸ rows slot : Coordinates (rightFaceCorners right index) (target slot)).val.val) =
        parameter (rows slot).val.val :=
    parameter_transport (rows slot) (same slot)
  unfold determinant
  dsimp only
  rw [read 0, read 1, read 2]

/-- The actual child area vector is the original right-face area vector times its signed parameter area.

A positive parameter determinant preserves the right face's orientation. A negative
determinant reverses it, and a zero determinant collapses the child area.
-/
public theorem areaVector_eq (rows : TargetFaceRows right index corners) :
    areaVector (corners 0) (corners 1) (corners 2) =
      Vector3.scale (determinant rows)
        (areaVector (rightFaceCorners right index 0) (rightFaceCorners right index 1)
          (rightFaceCorners right index 2)) := by
  let parent := rightFaceCorners right index
  let weights := fun slot => (rows slot).val.val
  have edge (slot : Fin 3) :
      Vector3.displacement (corners 0) (corners slot) =
        Chart.coordinates (triangleEdge parent 1) (triangleEdge parent 2)
          ⟨weights slot 1 - weights 0 1, weights slot 2 - weights 0 2⟩ := by
    calc
      _ = Vector3.displacement (trianglePosition parent (weights 0))
          (trianglePosition parent (weights slot)) := by
        exact congrArg₂ Vector3.displacement (rows 0).property.symm (rows slot).property.symm
      _ = _ := trianglePosition_displacement parent (weights 0) (weights slot)
        (rows 0).val.property.2 (rows slot).val.property.2
  unfold areaVector
  rw [edge 1, edge 2]
  let first := triangleEdge parent 1
  let last := triangleEdge parent 2
  change Vector3.cross (Chart.coordinates first last _) (Chart.coordinates first last _) =
    Vector3.scale (determinant rows) (Vector3.cross first last)
  apply Vector3.ext <;>
    dsimp only [Chart.coordinates, Vector3.cross, Vector3.scale, Vector3.add, determinant,
      triangleDoubleSignedArea, Purelib.Geometry.Plane.Point.Determinant.positionDeterminant, point, parameter,
      weights] <;> ring1

/-- Positive parameter orientation and a nonzero parent area give a nonzero area for the actual child. -/
public theorem areaVector_ne_zero (rows : TargetFaceRows right index corners)
    (proper : 0 < determinant rows)
    (parent : areaVector (rightFaceCorners right index 0) (rightFaceCorners right index 1)
      (rightFaceCorners right index 2) ≠ ⟨0, 0, 0⟩) :
    areaVector (corners 0) (corners 1) (corners 2) ≠ ⟨0, 0, 0⟩ := by
  rw [areaVector_eq rows]
  exact Vector3.scale_nonzero (K := Rational) (factor := determinant rows) proper.ne' parent

/-- Every child point on a positively oriented, nondegenerate image has unique original child weights. -/
public theorem weights_eq (rows : TargetFaceRows right index corners) (proper : 0 < determinant rows)
    (parent : areaVector (rightFaceCorners right index 0) (rightFaceCorners right index 1)
      (rightFaceCorners right index 2) ≠ ⟨0, 0, 0⟩)
    {query : Vector3 Rational} (first last : Coordinates corners query) (slot : Fin 3) :
    first.val.val slot = last.val.val slot :=
  trianglePosition_weight_eq
    (Chart.ofEdges (triangleEdge corners 1) (triangleEdge corners 2) (areaVector_ne_zero rows proper parent))
    first.val.property.2 last.val.property.2 (first.property.trans last.property.symm) slot

set_option genInjectivity false in
/-- Checked positive orientation together with exact pointwise coverage and strict-interior separation. -/
public structure OrientedCoverage {count : Nat} {children : Fin count → Fin 3 → Vector3 Rational}
    (rows : ∀ child, TargetFaceRows right index (children child)) where
  /-- Every target image has strictly positive orientation in the same original face chart. -/
  oriented : ∀ child, 0 < determinant (rows child)
  /-- The exact original children cover the original face with disjoint strict interiors. -/
  coverage : Coverage rows

set_option genInjectivity false in
/-- Checking a target-face subdivision keeps the original geometric failure or its exact coverage. -/
public inductive OrientedOutcome {count : Nat} {children : Fin count → Fin 3 → Vector3 Rational}
    (rows : ∀ child, TargetFaceRows right index (children child)) where
  /-- The named original child has a zero-area or oppositely oriented target image. -/
  | nonpositive (child : Fin count) (failure : ¬ 0 < determinant (rows child))
  /-- Every child is oriented but an original coverage or ordered-pair test failed. -/
  | coverage (oriented : ∀ child, 0 < determinant (rows child))
      (attempt : Outcome rows) (uncovered : match attempt with | .covered _ => False | _ => True)
  /-- The actual children have positive orientation, cover the target, and have separated interiors. -/
  | accepted (saved : OrientedCoverage rows)

/-- Check original orientation before sweeping the retained child sides of one target face. -/
public def inspectOriented {count : Nat} {children : Fin count → Fin 3 → Vector3 Rational}
    (rows : ∀ child, TargetFaceRows right index (children child)) : OrientedOutcome rows :=
  match Check.check (fun child => 0 < determinant (rows child)) with
  | .invalid child failure => .nonpositive child failure
  | .valid oriented =>
    match inspect rows with
    | .covered saved => .accepted ⟨oriented, saved⟩
    | .placement cover atom missing => .coverage oriented (.placement cover atom missing) True.intro
    | .separation cover covered pairs first last missing =>
      .coverage oriented (.separation cover covered pairs first last missing) True.intro

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.TargetFaceRows
