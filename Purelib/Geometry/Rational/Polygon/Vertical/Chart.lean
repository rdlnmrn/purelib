module

public import Purelib.Geometry.Rational.Polygon.Vertical.Triangulation
public import Purelib.Geometry.Surfaces.Atlas
public import Purelib.Geometry.Plane.Point.RationalMap.Affine
import Purelib.LinearAlgebra.Coordinates2.Invertible
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.Ring

/-! # Original regular affine charts of generated rational polygon faces -/

public section

namespace Purelib.Geometry.Rational.Polygon.Vertical

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.Geometry.Plane.Point.Vector (displacement opposite transform)
open Purelib.Geometry.Surfaces.Atlas (Chart Transition)
open Purelib.Geometry.Triangles (LiesOnTriangle)
open Purelib.Geometry.Triangles.Crossing
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

variable {loops : List (List (Point Rational))} {saved : Prepared loops} {triangles : Triangles saved}

/-- The original first vertex is the translation of the oriented affine triangle. -/
private def origin (face : CoordinateTriangle) : Point Rational := Chain.point face.first

/-- The matrix columns are the original two directed displacements from the first vertex. -/
private def linear (face : CoordinateTriangle) : Matrix2 Rational :=
  let first := displacement (origin face) (Chain.point face.second)
  let last := displacement (origin face) (Chain.point face.third)
  ⟨first.x, last.x, first.y, last.y⟩

/-- The original affine determinant is the retained positive signed double area. -/
private theorem linear_det (face : CoordinateTriangle) : (linear face).determinant = signedArea face := by
  rewrite [signedArea_eq]
  unfold linear origin Matrix2.determinant side displacement Point.Determinant.positionDeterminant
  ring1

/-- The closed standard rational triangular parameter domain. -/
abbrev UnitTriangle (point : Point Rational) : Prop :=
  LiesOnTriangle point ⟨0, 0⟩ ⟨1, 0⟩ ⟨0, 1⟩

/-- The original retained chart matrix is invertible at every point by positive affine determinant. -/
def Triangles.Surface.faceMatrix (surface : triangles.Surface)
    (index : Fin triangles.faces.length) : Matrix2.Invertible Rational :=
  let original := triangles.faces[index.val]'index.isLt
  have positive : 0 < signedArea original := surface.positive index
  ⟨linear original, (linear_det original).symm ▸ positive.ne'⟩

/-- The exact affine coordinate map of the same original oriented face. -/
def Triangles.Surface.facePosition (surface : triangles.Surface)
    (index : Fin triangles.faces.length) : RationalMap :=
  RationalMap.Affine.ofMatrix (surface.faceMatrix index).matrix (origin (triangles.faces[index.val]'index.isLt))

/-- Each actual affine face coordinate keeps its original unit denominator. -/
theorem Triangles.Surface.facePosition_denominator (surface : triangles.Surface)
    (index : Fin triangles.faces.length) (coordinate : Fin 2) :
    (environment (surface.facePosition index) coordinate).denominator = Sparse.constant 1 :=
  RationalMap.Affine.coordinate_denominator _ _ _

/-- The original face map is the literal affine position of its same signed coordinate triangle. -/
theorem Triangles.Surface.facePosition_affine (surface : triangles.Surface)
    (index : Fin triangles.faces.length) :
    ∃ matrix : Matrix2 Rational, ∃ offset : Point Rational,
      surface.facePosition index = RationalMap.Affine.ofMatrix matrix offset :=
  ⟨(surface.faceMatrix index).matrix, origin (triangles.faces[index.val]'index.isLt), rfl⟩

/-- The exact inverse map of that same original affine face. -/
def Triangles.Surface.faceCoordinates (surface : triangles.Surface)
    (index : Fin triangles.faces.length) : RationalMap :=
  let inverse := (surface.faceMatrix index).inverse.matrix
  RationalMap.Affine.ofMatrix inverse (transform inverse (opposite (origin (triangles.faces[index.val]'index.isLt))))

/-- The original affine chart has its signed double area as its actual constant Jacobian determinant. -/
theorem Triangles.Surface.face_determinant (surface : triangles.Surface)
    (index : Fin triangles.faces.length) (expressions : RationalMap.Expressions (surface.facePosition index))
    (point : Point Rational) :
    expressions.determinant.eval (environment point) = signedArea (triangles.faces[index.val]'index.isLt) :=
  (RationalMap.Affine.determinant _ _ rfl expressions point).trans (linear_det _)

/-- The original affine chart retains the exact three barycentric weights of its parameter. -/
theorem Triangles.Surface.face_position_weights (surface : triangles.Surface)
    (index : Fin triangles.faces.length) (point : Point Rational) :
    let face := triangles.faces[index.val]'index.isLt
    (surface.facePosition index).eval point =
      Point.Affine.affineCombinationThree (1 - (point.x + point.y)) (Chain.point face.first)
        point.x (Chain.point face.second) point.y (Chain.point face.third) := by
  intro face
  unfold Triangles.Surface.facePosition Triangles.Surface.faceMatrix
  rewrite [RationalMap.Affine.eval]
  apply Point.ext <;>
    dsimp only [linear, origin, displacement, transform, Point.Affine.translationPoint,
      Point.Affine.affineCombinationThree] <;> ring1

/-- The two original affine maps are defined on the entire rational plane. -/
theorem Triangles.Surface.face_maps_defined (surface : triangles.Surface)
    (index : Fin triangles.faces.length) (point : Point Rational) :
    (surface.facePosition index).Defined point ∧ (surface.faceCoordinates index).Defined point :=
  ⟨RationalMap.Affine.defined _ _ _, RationalMap.Affine.defined _ _ _⟩

/-- Normalize the original coordinate triangle with its same ordered three vertices. -/
theorem Triangles.Surface.face_vertices (surface : triangles.Surface)
    (index : Fin triangles.faces.length) :
    let face := triangles.faces[index.val]'index.isLt
    (surface.facePosition index).eval ⟨0, 0⟩ = Chain.point face.first ∧
      (surface.facePosition index).eval ⟨1, 0⟩ = Chain.point face.second ∧
      (surface.facePosition index).eval ⟨0, 1⟩ = Chain.point face.third := by
  intro face
  unfold Triangles.Surface.facePosition Triangles.Surface.faceMatrix
  constructor
  · rewrite [RationalMap.Affine.eval]
    apply Point.ext
    all_goals dsimp only [linear, origin, transform, Point.Affine.translationPoint, displacement]
    all_goals ring1
  constructor
  · rewrite [RationalMap.Affine.eval]
    apply Point.ext
    all_goals dsimp only [linear, origin, transform, Point.Affine.translationPoint, displacement]
    all_goals ring1
  · rewrite [RationalMap.Affine.eval]
    apply Point.ext
    all_goals dsimp only [linear, origin, transform, Point.Affine.translationPoint, displacement]
    all_goals ring1

/-- The actual original affine chart covers its closed physical face and recovers its original rational coordinates.

The positively oriented forward matrix gives a genuine affine
inverse. The standard triangular domain retains all three physical edges.
-/
theorem Triangles.Surface.faceChart (surface : triangles.Surface)
    (index : Fin triangles.faces.length) :
    Chart (surface.facePosition index).eval (surface.faceCoordinates index).eval
      UnitTriangle (faceContains (triangles.faces[index.val]'index.isLt)) := by
  let face := triangles.faces[index.val]'index.isLt
  let forward := surface.facePosition index
  let backward := surface.faceCoordinates index
  let matrix := surface.faceMatrix index
  have coordinates_position (point : Point Rational) : backward.eval (forward.eval point) = point :=
    RationalMap.Affine.inverse_after matrix (origin face) point
  have position_coordinates (point : Point Rational) : forward.eval (backward.eval point) = point :=
    RationalMap.Affine.after_inverse matrix (origin face) point
  have vertices := surface.face_vertices index
  change forward.eval ⟨0, 0⟩ = Chain.point face.first ∧
    forward.eval ⟨1, 0⟩ = Chain.point face.second ∧ forward.eval ⟨0, 1⟩ = Chain.point face.third at vertices
  refine ⟨?_, ?_, fun point _ => coordinates_position point, fun point _ => position_coordinates point⟩
  · intro point inside
    have image := RationalMap.Affine.contains_image matrix.matrix (origin face) inside
    change LiesOnTriangle (forward.eval point) (forward.eval ⟨0, 0⟩)
      (forward.eval ⟨1, 0⟩) (forward.eval ⟨0, 1⟩) at image
    rewrite [vertices.1, vertices.2.1, vertices.2.2] at image
    exact image
  · intro point member
    change LiesOnTriangle point (Chain.point face.first) (Chain.point face.second) (Chain.point face.third) at member
    rewrite [← vertices.1, ← vertices.2.1, ← vertices.2.2] at member
    let inverse := matrix.inverse.matrix
    have image := RationalMap.Affine.contains_image inverse (transform inverse (opposite (origin face))) member
    change LiesOnTriangle (backward.eval point) (backward.eval (forward.eval ⟨0, 0⟩))
      (backward.eval (forward.eval ⟨1, 0⟩)) (backward.eval (forward.eval ⟨0, 1⟩)) at image
    rewrite [coordinates_position, coordinates_position, coordinates_position] at image
    exact image

/-- The retained overlap map composes the actual source affine chart with the target's actual inverse. -/
def Triangles.Surface.transition (surface : triangles.Surface)
    (source target : Fin triangles.faces.length) : RationalMap :=
  (surface.faceCoordinates target).compose (surface.facePosition source)

/-- The exact original affine overlap, including any matched seam, has the required atlas transition law. -/
theorem Triangles.Surface.transition_chart (surface : triangles.Surface)
    (source target : Fin triangles.faces.length) :
    Transition (surface.facePosition source).eval (surface.faceCoordinates target).eval UnitTriangle
      (faceContains (triangles.faces[target.val]'target.isLt)) (surface.transition source target) := by
  intro point _ _
  have sourceDefined := (surface.face_maps_defined source point).1
  have targetDefined := (surface.face_maps_defined target ((surface.facePosition source).eval point)).2
  exact ⟨RationalMap.compose_defined _ _ _ sourceDefined targetDefined,
    RationalMap.compose_eval _ _ _ sourceDefined targetDefined⟩

end Purelib.Geometry.Rational.Polygon.Vertical

end
