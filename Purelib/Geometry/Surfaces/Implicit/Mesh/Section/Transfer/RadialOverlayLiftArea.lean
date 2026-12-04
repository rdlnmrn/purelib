module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RadialOverlayLiftCells
public import Purelib.Geometry.Triangles.SignedArea
import Purelib.Geometry.Surfaces.Triangulation.AffineCut
import Purelib.Geometry.Surfaces.Triangulation.AffineCut.Central
import Purelib.Geometry.Triangles.Crossing.Chain
import Purelib.LinearAlgebra.Coordinates3.Matrix
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Exact signed areas transported by the original positive overlay charts -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.Overlay.Projection.Placed

open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Surfaces.Triangulation.AffineCut (centralSlope sum_cyclic)
open Purelib.Geometry.Triangles.BoxRefinement (HalfspaceClip coordinateCorner)
open Purelib.Geometry.Triangles.Crossing.Chain (point)
open Purelib.Geometry.Triangles.SignedArea (triangleDoubleSignedArea)
open Purelib.LinearAlgebra.Coordinates3 (Matrix3)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open FaceLift (ConvexWeights)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {mesh : Prepared input equation} {center : Vector3 Rational} {points : Fin 3 → Vector3 Rational}
  {target : OverlapBoundary.Face mesh center} {index : Fin mesh.flat.faceCount}

/-- Place the three scaled plane points in the columns of their homogeneous coordinate matrix. -/
private def homogeneous (positions : Fin 3 → Point Rational) (factor : Fin 3 → Rational) : Matrix3 Rational :=
  ⟨factor 0, factor 1, factor 2,
    (positions 0).x * factor 0, (positions 1).x * factor 1, (positions 2).x * factor 2,
    (positions 0).y * factor 0, (positions 1).y * factor 1, (positions 2).y * factor 2⟩

/-- The determinant retains the original signed plane area and all three column factors. -/
private theorem homogeneous_det (positions : Fin 3 → Point Rational) (factor : Fin 3 → Rational) :
    (homogeneous positions factor).determinant =
      triangleDoubleSignedArea (positions 0) (positions 1) (positions 2) * (factor 0 * factor 1 * factor 2) := by
  dsimp only [homogeneous, Matrix3.determinant, triangleDoubleSignedArea, positionDeterminant]
  ring1

/-- The common triangle of supplied tags retains each of its original barycentric weights as a column. -/
private def columns (tags : Fin 3 → ConvexWeights) : Matrix3 Rational :=
  ⟨(tags 0).val 0, (tags 1).val 0, (tags 2).val 0,
    (tags 0).val 1, (tags 1).val 1, (tags 2).val 1,
    (tags 0).val 2, (tags 1).val 2, (tags 2).val 2⟩

/-- The normalized column determinant reads the signed area in the original common triangle coordinates. -/
private theorem columns_det (tags : Fin 3 → ConvexWeights) :
    (columns tags).determinant = triangleDoubleSignedArea
      ⟨(tags 0).val 1, (tags 0).val 2⟩ ⟨(tags 1).val 1, (tags 1).val 2⟩ ⟨(tags 2).val 1, (tags 2).val 2⟩ := by
  have first (tag : ConvexWeights) : tag.val 0 = 1 - tag.val 1 - tag.val 2 := by
    have total := tag.property.2
    rw [sum_cyclic _ 0] at total
    change tag.val 0 + tag.val 1 + tag.val 2 = 1 at total
    calc
      _ = (tag.val 0 + tag.val 1 + tag.val 2) - tag.val 1 - tag.val 2 := by ring1
      _ = _ := congrArg (fun sum => sum - tag.val 1 - tag.val 2) total
  dsimp only [columns, Matrix3.determinant, triangleDoubleSignedArea, positionDeterminant]
  rw [first (tags 0), first (tags 1), first (tags 2)]
  ring1

/-- The native triangle area is the common signed area scaled by the exact projective vertex factors.

The three image vertices come from the actual original target face. The
denominator uses the original positive mass at each common vertex, so a
reversed or collapsed common triangle retains its original signed area.
-/
public theorem nativeDoubleArea (placed : Placed target points)
    (rows : TargetFaceRows mesh index placed.2.targetImage.corner) (tags : Fin 3 → ConvexWeights) :
    let common := fun slot : Fin 3 => (⟨(tags slot).val 1, (tags slot).val 2⟩ : Point Rational)
    let native := fun slot => (placed.2.coordinateMap rows).eval (common slot)
    let slopes := fun slot => centralSlope placed.1.original.plane center (points slot)
    let mass := fun vertex : Fin 3 => sumFin (fun slot => (tags vertex).val slot * slopes slot)
    triangleDoubleSignedArea (native 0) (native 1) (native 2) =
      (rows.determinant * (slopes 0 * slopes 1 * slopes 2) / (mass 0 * mass 1 * mass 2)) *
        triangleDoubleSignedArea (common 0) (common 1) (common 2) := by
  intro common native slopes mass
  let original := fun slot : Fin 3 => (⟨(rows slot).val.val 1, (rows slot).val.val 2⟩ : Point Rational)
  let outer := homogeneous original slopes
  let inner := columns tags
  have massRead (vertex : Fin 3) :
      mass vertex = slopes 0 * (tags vertex).val 0 + slopes 1 * (tags vertex).val 1 +
        slopes 2 * (tags vertex).val 2 := by
    dsimp only [mass]
    rw [sum_cyclic _ 0]
    change (tags vertex).val 0 * slopes 0 + (tags vertex).val 1 * slopes 1 + (tags vertex).val 2 * slopes 2 = _
    ring1
  have xRead (vertex : Fin 3) :
      (native vertex).x * mass vertex =
        ((original 0).x * slopes 0) * (tags vertex).val 0 + ((original 1).x * slopes 1) * (tags vertex).val 1 +
          ((original 2).x * slopes 2) * (tags vertex).val 2 := by
    let tag := tags vertex
    have nativeEq := placed.2.coordinateMap_eval rows tag.val tag.property.1 tag.property.2
    have read := (congrArg (fun value : Point Rational => value.x * mass vertex) nativeEq).trans
      (placed.nativeCoordinate_mul_mass rows tag 1)
    rw [read, sum_cyclic _ 0]
    change (tags vertex).val 0 * slopes 0 * (original 0).x +
      (tags vertex).val 1 * slopes 1 * (original 1).x + (tags vertex).val 2 * slopes 2 * (original 2).x = _
    ring1
  have yRead (vertex : Fin 3) :
      (native vertex).y * mass vertex =
        ((original 0).y * slopes 0) * (tags vertex).val 0 + ((original 1).y * slopes 1) * (tags vertex).val 1 +
          ((original 2).y * slopes 2) * (tags vertex).val 2 := by
    let tag := tags vertex
    have nativeEq := placed.2.coordinateMap_eval rows tag.val tag.property.1 tag.property.2
    have read := (congrArg (fun value : Point Rational => value.y * mass vertex) nativeEq).trans
      (placed.nativeCoordinate_mul_mass rows tag 2)
    rw [read, sum_cyclic _ 0]
    change (tags vertex).val 0 * slopes 0 * (original 0).y +
      (tags vertex).val 1 * slopes 1 * (original 1).y + (tags vertex).val 2 * slopes 2 * (original 2).y = _
    ring1
  have matrix : homogeneous native mass = outer.mul inner := by
    apply Matrix3.ext
    all_goals
      dsimp only [outer, inner, homogeneous, columns, Matrix3.mul]
      first | exact massRead _ | exact xRead _ | exact yRead _
  let denominator := mass 0 * mass 1 * mass 2
  let numerator := rows.determinant * (slopes 0 * slopes 1 * slopes 2)
  have determinantRead : outer.determinant = numerator := by
    exact homogeneous_det original slopes
  have multiplied :
      triangleDoubleSignedArea (native 0) (native 1) (native 2) * denominator =
        numerator * triangleDoubleSignedArea (common 0) (common 1) (common 2) := by
    calc
      _ = (homogeneous native mass).determinant := (homogeneous_det native mass).symm
      _ = outer.determinant * inner.determinant := matrix ▸ Matrix3.determinant_mul outer inner
      _ = _ := by rw [determinantRead, columns_det]
  have positive : 0 < denominator := Arithmetic.mul_pos_direct
    (Arithmetic.mul_pos_direct (placed.coordinateMass_pos (tags 0)) (placed.coordinateMass_pos (tags 1)))
    (placed.coordinateMass_pos (tags 2))
  apply Fraction.Field.mul_right_cancel_of_ne positive.ne'
  calc
    _ = numerator * triangleDoubleSignedArea (common 0) (common 1) (common 2) := multiplied
    _ = (numerator / denominator * denominator) * triangleDoubleSignedArea (common 0) (common 1) (common 2) :=
      congrArg (fun value => value * triangleDoubleSignedArea (common 0) (common 1) (common 2))
        (Fraction.Field.div_mul_cancel_of_ne numerator denominator positive.ne').symm
    _ = _ := by ring1

/-- The exact native image area is read at the retained clip leaf's three original vertices.

This specializes the projective signed area law to the actual common
cut indices. Both original placements can consume the same leaf while
using their own original slopes, corner rows and positive masses.
-/
public theorem nativeClipDoubleArea (placed : Placed target points)
    (rows : TargetFaceRows mesh index placed.2.targetImage.corner)
    {lines : List (Canonical × Canonical)} (clip : HalfspaceClip lines referenceTriangle)
    (child : Fin clip.work.leaves.length) :
    let corner := fun slot => point (coordinateCorner (clip.work.leaves.get child) slot)
    let native := (placed.2.coordinateMap rows).eval
    let slopes := fun slot => centralSlope placed.1.original.plane center (points slot)
    let mass := fun vertex : Fin 3 => sumFin (fun slot => (clipCornerTag clip child vertex).val slot * slopes slot)
    triangleDoubleSignedArea (native (corner 0)) (native (corner 1)) (native (corner 2)) =
      (rows.determinant * (slopes 0 * slopes 1 * slopes 2) / (mass 0 * mass 1 * mass 2)) *
        triangleDoubleSignedArea (corner 0) (corner 1) (corner 2) := by
  have area := placed.nativeDoubleArea rows (clipCornerTag clip child)
  dsimp only at area
  simpa only [-eq_self, -iff_self, clipCornerTag_read] using area

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.Overlay.Projection.Placed
