module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RadialFace
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Transition.TargetFace.Orientation
public import Purelib.Geometry.Surfaces.Triangulation.AffineCut.Central.Differential
import Purelib.Geometry.Plane.Point.RationalMap.Affine
import Purelib.Geometry.Triangles.SignedArea
import Purelib.Geometry.Surfaces.Triangulation.AffineCut
import Purelib.Tactic.Ring

/-! # The exact local coordinate change of an original centered projection -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.TargetCone.Projected

open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Surfaces.Triangulation.AffineCut
  (centralSlope centralSlope_trianglePosition centralSlope_trianglePosition_pos scaledWeightMass scaledWeightMass_eq
    scaledWeightMap scaledWeightMap_defined scaledWeightMap_determinant scaledWeightMap_eval
    scaleWeights scaleWeights_read sum_cyclic trianglePosition)
open Purelib.Geometry.Triangles.SignedArea (triangleDoubleSignedArea)
open Purelib.Geometry.Triangles.Crossing.Chain (point)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {right : Prepared input equation} {center : Vector3 Rational} {points : Fin 3 → Vector3 Rational}
  {target : TargetCone right center} {cached : Cell target} {face : Fin right.flat.faceCount}

/-- The linear part of the exact affine map from retained image coordinates to the original face. -/
private def parentMatrix {corners : Fin 3 → Vector3 Rational} (rows : TargetFaceRows right face corners) :
    Matrix2 Rational :=
  let read := fun slot coordinate => (rows slot).val.val coordinate
  ⟨read 1 1 - read 0 1, read 2 1 - read 0 1, read 1 2 - read 0 2, read 2 2 - read 0 2⟩

/-- The affine map consumes the three checked image rows in their exact original face. -/
private def parentMap {corners : Fin 3 → Vector3 Rational} (rows : TargetFaceRows right face corners) : RationalMap :=
  RationalMap.Affine.ofMatrix (parentMatrix rows) ⟨(rows 0).val.val 1, (rows 0).val.val 2⟩

/-- The map sends a barycentric tag of the submitted triangle into this exact original face chart. -/
public def coordinateMap (saved : Projected target cached points)
    (rows : TargetFaceRows right face saved.targetImage.corner) : RationalMap :=
  (parentMap rows).compose (scaledWeightMap (fun slot => centralSlope cached.original.plane center (points slot)))

/-- Each normalized barycentric family inside the original overlap has a positive normalizing mass. -/
private theorem sourceMass_pos (saved : Projected target cached points) (weights : Fin 3 → Rational)
    (nonnegative : ∀ slot, 0 ≤ weights slot) (total : sumFin weights = 1) :
    0 < scaledWeightMass (fun slot => centralSlope cached.original.plane center (points slot))
      ⟨weights 1, weights 2⟩ := by
  rw [scaledWeightMass_eq weights _ total,
    ← centralSlope_trianglePosition cached.original.plane center points weights total]
  exact centralSlope_trianglePosition_pos _ _ _ _ nonnegative total saved.raySlope_pos

/-- The two chart quotients are defined on all original convex overlay tags. -/
public theorem coordinateMap_defined (saved : Projected target cached points)
    (rows : TargetFaceRows right face saved.targetImage.corner) (weights : Fin 3 → Rational)
    (nonnegative : ∀ slot, 0 ≤ weights slot) (total : sumFin weights = 1) :
    (saved.coordinateMap rows).Defined ⟨weights 1, weights 2⟩ :=
  RationalMap.compose_defined _ _ _ (scaledWeightMap_defined _ _ (saved.sourceMass_pos weights nonnegative total).ne')
    (RationalMap.Affine.defined _ _ _)

/-- The local signed coordinate Jacobian belongs to the actual saved original face rows.

The determinant of the affine image triangle multiplies the product of
the three positive original ray slopes divided by their cubed mass.
-/
public theorem coordinateMap_determinant (saved : Projected target cached points)
    (rows : TargetFaceRows right face saved.targetImage.corner)
    (expressions : RationalMap.Expressions (saved.coordinateMap rows)) (weights : Fin 3 → Rational)
    (nonnegative : ∀ slot, 0 ≤ weights slot) (total : sumFin weights = 1) :
    let slopes := fun slot => centralSlope cached.original.plane center (points slot)
    expressions.determinant.eval (environment (⟨weights 1, weights 2⟩ : Point Rational)) =
      rows.determinant * (slopes 0 * slopes 1 * slopes 2 /
        (scaledWeightMass slopes ⟨weights 1, weights 2⟩) ^ 3) := by
  intro slopes
  let source : Point Rational := ⟨weights 1, weights 2⟩
  let inner := scaledWeightMap slopes
  let outer := parentMap rows
  let image := inner.eval source
  have inward : inner.Defined source := scaledWeightMap_defined _ _ (saved.sourceMass_pos weights nonnegative total).ne'
  have outward : outer.Defined image := RationalMap.Affine.defined _ _ _
  have linear : Matrix2.determinant (parentMatrix rows) = rows.determinant := by
    dsimp only [parentMatrix, Matrix2.determinant, TargetFaceRows.determinant, TargetFaceRows.parameter,
      triangleDoubleSignedArea, point, positionDeterminant]
    ring1
  have chain := RationalMap.Expressions.determinant_compose (RationalMap.Expressions.ofMap outer)
    (RationalMap.Expressions.ofMap inner) expressions source inward outward
  have upper := RationalMap.Affine.determinant (map := outer) (parentMatrix rows) _ rfl
    (RationalMap.Expressions.ofMap outer) image
  have lower := scaledWeightMap_determinant slopes (RationalMap.Expressions.ofMap inner) source
    (saved.sourceMass_pos weights nonnegative total).ne'
  exact chain.trans (congrArg₂ (· * ·) (upper.trans linear) lower)

/-- Evaluation of the coordinate map reads the same exact parameters as the original retained reweighting. -/
public theorem coordinateMap_eval (saved : Projected target cached points)
    (rows : TargetFaceRows right face saved.targetImage.corner) (weights : Fin 3 → Rational)
    (nonnegative : ∀ slot, 0 ≤ weights slot) (total : sumFin weights = 1) :
    let original := saved.faceCoordinates rows weights nonnegative total
    (saved.coordinateMap rows).eval ⟨weights 1, weights 2⟩ = ⟨original.val.val 1, original.val.val 2⟩ := by
  intro original
  let slopes := fun slot => centralSlope cached.original.plane center (points slot)
  let middle := saved.coordinates weights nonnegative total
  let image : Point Rational := ⟨middle.val.val 1, middle.val.val 2⟩
  have read (slot : Fin 3) :
      (scaleWeights weights slopes nonnegative total saved.raySlope_pos).val slot = middle.val.val slot :=
    (scaleWeights_read weights slopes nonnegative total saved.raySlope_pos slot).trans
      (saved.coordinates_weight weights nonnegative total slot).symm
  have middleEq : (scaledWeightMap slopes).eval ⟨weights 1, weights 2⟩ = image :=
    (scaledWeightMap_eval weights slopes nonnegative total saved.raySlope_pos).trans (Point.ext (read 1) (read 2))
  have normalized := middle.val.property.2
  rw [sum_cyclic _ 0] at normalized
  change middle.val.val 0 + middle.val.val 1 + middle.val.val 2 = 1 at normalized
  have weightZero : middle.val.val 0 = 1 - middle.val.val 1 - middle.val.val 2 := by
    calc
      _ = (middle.val.val 0 + middle.val.val 1 + middle.val.val 2) - middle.val.val 1 - middle.val.val 2 := by ring1
      _ = _ := by rw [normalized]
  have pair (coordinate : Fin 3) :
      (rows 0).val.val coordinate +
        ((rows 1).val.val coordinate - (rows 0).val.val coordinate) * image.x +
        ((rows 2).val.val coordinate - (rows 0).val.val coordinate) * image.y = original.val.val coordinate := by
    rw [saved.faceCoordinates_weight rows weights nonnegative total coordinate, sum_cyclic _ 0]
    change _ = middle.val.val 0 * (rows 0).val.val coordinate + middle.val.val 1 * (rows 1).val.val coordinate +
      middle.val.val 2 * (rows 2).val.val coordinate
    rw [weightZero]
    unfold image
    ring1
  let source : Point Rational := ⟨weights 1, weights 2⟩
  have inner := scaledWeightMap_defined slopes source (saved.sourceMass_pos weights nonnegative total).ne'
  have outer : (parentMap rows).Defined ((scaledWeightMap slopes).eval source) :=
    RationalMap.Affine.defined _ _ _
  refine (RationalMap.compose_eval (parentMap rows) (scaledWeightMap slopes) source inner outer).trans ?_
  rw [middleEq]
  unfold parentMap
  rw [RationalMap.Affine.eval]
  apply Point.ext
  · exact (show _ = _ by
      dsimp only [Point.Affine.translationPoint, Point.Vector.transform, parentMatrix]
      calc
        _ = (rows 0).val.val 1 + ((rows 1).val.val 1 - (rows 0).val.val 1) * image.x +
            ((rows 2).val.val 1 - (rows 0).val.val 1) * image.y := by ring1
        _ = _ := pair 1)
  · exact (show _ = _ by
      dsimp only [Point.Affine.translationPoint, Point.Vector.transform, parentMatrix]
      calc
        _ = (rows 0).val.val 2 + ((rows 1).val.val 2 - (rows 0).val.val 2) * image.x +
            ((rows 2).val.val 2 - (rows 0).val.val 2) * image.y := by ring1
        _ = _ := pair 2)

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.TargetCone.Projected
