module

public import Purelib.Geometry.Rational.Polygon.Vertical.Chart.Square.Side.Curve
public import Purelib.Geometry.Plane.Point.RationalMap.Affine
import Purelib.Geometry.Plane.Point.Vector
import Purelib.Geometry.Triangles.Crossing.Chain
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Tactic.Ring

/-! # The original rational two-coordinate position map of a directed polygon side -/

public section

namespace Purelib.Geometry.Rational.Polygon.Vertical.Triangles.Surface.SquareSide

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.Geometry.Plane.Point.Vector (displacement transform)
open Purelib.Geometry.Triangles.Crossing
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

variable {loops : List (List (Point Rational))} {saved : Prepared loops} {triangles : Triangles saved}

/-- The coordinate matrix of the original affine native side clock. -/
private def clockMatrix (side : SquareSide triangles) : Matrix Rational :=
  let direction := displacement side.nativeStart side.nativeFinish
  ⟨direction.x, 0, direction.y, 0⟩

/-- The lift of the original directed unit clock to the original native square. -/
private def nativeClock (side : SquareSide triangles) : RationalMap :=
  RationalMap.Affine.ofMatrix (clockMatrix side) side.nativeStart

/-- The lifted clock reads the same native affine interpolation at its physical parameter. -/
private theorem nativeClock_eval (side : SquareSide triangles) (time : Rational) :
    (nativeClock side).eval ⟨time, 0⟩ = side.nativePoint time := by
  unfold nativeClock
  rw [RationalMap.Affine.eval]
  apply Point.ext <;> dsimp only [clockMatrix, nativePoint, Point.Affine.translationPoint,
    Point.Affine.affineCombination, displacement, transform] <;> ring1

/-- Compose the actual original square chart with this directed unit clock. -/
def positionMap (surface : triangles.Surface) (side : SquareSide triangles) : RationalMap :=
  (surface.squareMap side.1).compose (nativeClock side)

/-- The original clock and original square charts are both defined at every unit parameter. -/
theorem positionMap_defined (surface : triangles.Surface) (side : SquareSide triangles)
    (time : Rational) (low : 0 ≤ time) (high : time ≤ 1) : (side.positionMap surface).Defined ⟨time, 0⟩ := by
  let square := surface.squareMap side.1
  let clock := nativeClock side
  have clockDefined : clock.Defined ⟨time, 0⟩ := RationalMap.Affine.defined _ _ _
  have squareDefined : square.Defined (clock.eval ⟨time, 0⟩) :=
    (side.nativeClock_eval time).symm ▸ surface.squareMap_defined side.1 _ (side.nativePoint_mem time low high)
  exact RationalMap.compose_defined square clock _ clockDefined squareDefined

/-- The lifted position map uses exactly the retained original projective curve point at each actual tag. -/
theorem positionMap_eval (surface : triangles.Surface) (side : SquareSide triangles) (jets : side.Jets surface)
    (time : Rational) (low : 0 ≤ time) (high : time ≤ 1) :
    (side.positionMap surface).eval ⟨time, 0⟩ = Chain.point (jets.curve.point time) := by
  let square := surface.squareMap side.1
  let clock := nativeClock side
  have clockDefined : clock.Defined ⟨time, 0⟩ := RationalMap.Affine.defined _ _ _
  have clockPoint : clock.eval ⟨time, 0⟩ = side.nativePoint time := side.nativeClock_eval time
  have squareDefined : square.Defined (clock.eval ⟨time, 0⟩) :=
    clockPoint.symm ▸ surface.squareMap_defined side.1 _ (side.nativePoint_mem time low high)
  have position := RationalMap.compose_eval square clock _ clockDefined squareDefined
  unfold positionMap
  rw [position, clockPoint]
  exact ((side.physicalPoint_eq surface time low high).symm.trans (jets.point time low high).symm)

/-- The literal position map keeps its original square denominator lower bound along the actual lifted side clock. -/
theorem positionMap_denominator (surface : triangles.Surface) (side : SquareSide triangles)
    (time : Rational) (low : 0 ≤ time) (high : time ≤ 1) (axis : Fin 2) :
    let map := side.positionMap surface
    let parameter : Point Rational := ⟨time, 0⟩
    1 ≤ (environment map axis).denominator.eval (environment parameter) := by
  let original := surface.squareMap side.1
  let clock := nativeClock side
  let parameter : Point Rational := ⟨time, 0⟩
  have unit (coordinate : Fin 2) :
      (environment clock coordinate).denominator.eval (environment parameter) = 1 := by
    have literal := RationalMap.Affine.coordinate_denominator (clockMatrix side) side.nativeStart coordinate
    change (environment clock coordinate).denominator = Sparse.constant 1 at literal
    rw [literal, Sparse.eval_constant]
  dsimp only [positionMap]
  rw [RationalMap.coordinate_compose, RationalFunction.compose_denominator_of_unit_coordinates _ _ _ unit]
  have originalClock := side.nativeClock_eval time
  have same := Sparse.eval_congr (environment original axis).denominator _ _
    (fun coordinate => (clock.coordinate_eval parameter coordinate).symm.trans
      (congrArg (fun point : Point Rational => environment point coordinate) originalClock))
  rw [same]
  exact surface.squareMap_coordinate_denominator side.1 _ (side.nativePoint_mem time low high) axis

/-- The derivative of the original lifted physical clock is its retained original projective side velocity. -/
theorem positionMap_velocity (surface : triangles.Surface) (side : SquareSide triangles)
    (jets : side.Jets surface) (time : Rational) (low : 0 ≤ time) (high : time ≤ 1) :
    let argument : Point Rational := ⟨time, 0⟩
    let map := side.positionMap surface
    (⟨(map.x.derivative 0).eval (environment argument), (map.y.derivative 0).eval (environment argument)⟩ :
      Point Rational) = Chain.point (jets.first.tangent time) := by
  let square := surface.squareMap side.1
  let clock := nativeClock side
  let argument : Point Rational := ⟨time, 0⟩
  let squareExpr := RationalMap.Expressions.ofMap square
  let clockExpr := RationalMap.Expressions.ofMap clock
  let composed := RationalMap.Expressions.ofMap (side.positionMap surface)
  have clockDefined : clock.Defined argument := RationalMap.Affine.defined _ _ _
  have clockPoint : clock.eval argument = side.nativePoint time := side.nativeClock_eval time
  have squareDefined : square.Defined (clock.eval argument) :=
    clockPoint.symm ▸ surface.squareMap_defined side.1 _ (side.nativePoint_mem time low high)
  have jacobian := squareExpr.jacobian_compose clockExpr composed argument clockDefined squareDefined
  have clockDerivative := RationalMap.Affine.jacobian (clockMatrix side) side.nativeStart rfl clockExpr argument
  rw [clockPoint, clockDerivative, composed.jacobian_eq, composed.first_eq 0 0, composed.first_eq 0 1] at jacobian
  apply Eq.trans _ ((side.physicalVelocity_eq surface squareExpr time low high).symm.trans
    (jets.tangent time low high).symm)
  exact Point.ext (congrArg Matrix.a jacobian) (congrArg Matrix.c jacobian)

end Purelib.Geometry.Rational.Polygon.Vertical.Triangles.Surface.SquareSide

end
