module

import Purelib.Geometry.Surfaces.Triangulation.Face.Radial

/-! Ordinary-import checks for strict original radial images and their boundary exclusions. -/

namespace TestPurelib.Geometry.RectangleRadialInterior

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Surfaces.Triangulation (FaceData)
open Purelib.Geometry.Surfaces.Triangulation.FaceData.Radial
open Purelib.LinearAlgebra.Coordinates2 (Matrix)

private def sample : Point Rational := ⟨1 / 2, 1 / 3⟩

example (data : FaceData) {nonzero : data.area ≠ 0} {originalMatrix : Matrix.Invertible Rational}
    (matrixOriginal : originalMatrix = matrix data nonzero) {linear map : RationalMap}
    (linearOriginal : linear = RationalMap.Affine.ofMatrix originalMatrix.matrix (data.points 0))
    (mapOriginal : map = Purelib.Geometry.Triangles.Radial.ofAffine linear) :
    let interior := interiorAt data matrixOriginal linearOriginal mapOriginal sample
      (by decide) (by decide) (by decide) (by decide)
    interior.firstWeight = 1 - sample.x ∧ interior.secondWeight = sample.x * (1 - sample.y) ∧
      interior.thirdWeight = sample.x * sample.y ∧ interior.point = map.eval sample :=
  interiorAt_readback data matrixOriginal linearOriginal mapOriginal sample
    (by decide) (by decide) (by decide) (by decide)

example (time : Rational) : ¬ 0 < (weightsAt ⟨0, time⟩ 0).2.2 := by
  rewrite [weightsAt_factory, Purelib.Geometry.Triangles.Radial.weights_factory]
  change ¬ (0 : Rational) < 0 * time
  rewrite [Purelib.Data.Rat.Fraction.Field.zero_mul_direct]
  exact (by decide : ¬ (0 : Rational) < 0)

example (time : Rational) : ¬ 0 < (weightsAt ⟨1, time⟩ 0).1 := by
  rewrite [weightsAt_factory, Purelib.Geometry.Triangles.Radial.weights_factory]
  change ¬ (0 : Rational) < 1 - 1
  exact (by decide)

example (scale : Rational) : ¬ 0 < (weightsAt ⟨scale, 0⟩ 0).2.2 := by
  rewrite [weightsAt_factory, Purelib.Geometry.Triangles.Radial.weights_factory]
  change ¬ (0 : Rational) < scale * 0
  rewrite [Purelib.Data.Rat.Fraction.Field.mul_zero_direct]
  exact (by decide : ¬ (0 : Rational) < 0)

example (scale : Rational) : ¬ 0 < (weightsAt ⟨scale, 1⟩ 0).2.1 := by
  rewrite [weightsAt_factory, Purelib.Geometry.Triangles.Radial.weights_factory]
  change ¬ (0 : Rational) < scale * (1 - 1)
  have zero : (1 : Rational) - 1 = 0 := by decide
  rewrite [zero, Purelib.Data.Rat.Fraction.Field.mul_zero_direct]
  exact (by decide : ¬ (0 : Rational) < 0)

end TestPurelib.Geometry.RectangleRadialInterior
