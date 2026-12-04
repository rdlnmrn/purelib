module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RadialOverlayLift
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RadialFaceDifferential
public import Purelib.Geometry.Surfaces.Implicit.Curvature.Period.GaussMap.Projective.Transversal
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions

/-! # The pulled-back original Gauss-map area reading at an overlay tag -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.Overlay.Projection.Placed

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction renaming abs → ratAbs
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Surfaces.Triangulation.AffineCut (centralSlope scaledWeightMass)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open FaceLift (ConvexWeights)
open GaussMap (targetAreaReading targetAreaReading_frame)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {mesh : Prepared input equation} {center : Vector3 Rational} {points : Fin 3 → Vector3 Rational}
  {target : OverlapBoundary.Face mesh center} {index : Fin mesh.flat.faceCount}

/-- The original lifted face's Gauss-map quarter density pulls back by the actual overlay Jacobian.

The native crossing, gradient and Hessian are read at the mapped tag
from the exact retained original face. Combining its native tangents
with the original coordinate Jacobian scales the projective quarter
sum by the determinant of that chart transition. The transfer uses
the same auxiliary tags and all three original positive ray slopes.
-/
public theorem targetAreaReading_pullback (placed : Placed target points)
    (rows : TargetFaceRows mesh index placed.2.targetImage.corner)
    (expressions : RationalMap.Expressions (placed.2.coordinateMap rows)) {spatial extra : Nat}
    {quarter : QuarterPeriod.Quadrature} (original : CurvatureReading mesh spatial extra quarter)
    (tag : ConvexWeights) :
    let native := original.faceJet index
    let lift := placed.liftAt rows native.1 tag
    let crossing := lift.crossingSample (lift.interiorDepth + extra)
    let first := lift.chartTangent 0 crossing.bracket.interval.lower
    let second := lift.chartTangent 1 crossing.bracket.interval.lower
    let gradient := PolynomialJet.gradient native.2.1 2 crossing.point
    let hessian := native.2.2.hessian 2 crossing.point
    let matrix := Matrix2.RationalFunctions.eval (environment (⟨tag.val 1, tag.val 2⟩ : Point Rational))
      expressions.jacobian
    let slopes := fun slot => centralSlope placed.1.original.plane center (points slot)
    let mass := scaledWeightMass slopes ⟨tag.val 1, tag.val 2⟩
    targetAreaReading quarter gradient lift.clockDirection
      ((first.scale matrix.a).add (second.scale matrix.c))
      ((first.scale matrix.b).add (second.scale matrix.d)) hessian =
      ratAbs (rows.determinant * (slopes 0 * slopes 1 * slopes 2 / mass ^ 3)) *
        targetAreaReading quarter gradient lift.clockDirection first second hessian := by
  intro native lift crossing first second gradient hessian matrix slopes mass
  have domain := placed.2.coordinateMap_defined rows tag.val tag.property.1 tag.property.2
  have determinant := (expressions.determinant_eval _ domain).symm.trans
    (placed.2.coordinateMap_determinant rows expressions tag.val tag.property.1 tag.property.2)
  exact (targetAreaReading_frame quarter gradient lift.clockDirection first second hessian matrix).trans
    (congrArg (fun value : Rational => ratAbs value *
      targetAreaReading quarter gradient lift.clockDirection first second hessian) determinant)

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.Overlay.Projection.Placed
