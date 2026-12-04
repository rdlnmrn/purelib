module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Overlap.Differential
import Purelib.Data.Fin.Cases
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-! # Signed projection of an original implicit transversal frame -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction renaming abs → ratAbs
open Purelib.LinearAlgebra.Coordinates3 (Matrix3)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

/-- The selected coordinate minor of the original corrected frame, oriented by its ambient gradient. -/
public def projectedFrameJacobian (gradient transversal first last : Vector3 Rational) (axis : Fin 3) : Rational :=
  spatialCoordinate gradient axis * Transversal.frameAreaScale gradient transversal first last

/-- It is the actual native projected tangent minor multiplied by the original frame's orientation sign. -/
public theorem projectedFrameJacobian_eq (gradient transversal first last : Vector3 Rational) (axis : Fin 3)
    (regular : gradient.dot transversal ≠ 0) (frame : Vector3.determinant first last transversal ≠ 0) :
    let ratio := Vector3.determinant first last transversal / gradient.dot transversal
    projectedFrameJacobian gradient transversal first last axis =
      (ratAbs ratio / ratio) *
        spatialCoordinate ((Transversal.tangent gradient transversal first).cross
          (Transversal.tangent gradient transversal last)) axis := by
  intro ratio
  have nonzero : ratio ≠ 0 := by
    intro zero
    apply frame
    unfold ratio at zero
    have clear := Fraction.Field.div_mul_cancel_of_ne
      (Vector3.determinant first last transversal) (gradient.dot transversal) regular
    rw [zero, Fraction.Field.zero_mul_direct] at clear
    exact clear.symm
  have coordinate : spatialCoordinate (gradient.scale ratio) axis =
      ratio * spatialCoordinate gradient axis := by
    rcases Purelib.Data.Fin.Cases.three axis with rfl | rfl | rfl <;> rfl
  have cross := Transversal.cross_tangents gradient transversal first last regular
  rw [Vector3.dot_comm transversal, Vector3.scalar_triple_product] at cross
  change _ = (ratAbs ratio / ratio) *
    spatialCoordinate ((Transversal.tangent gradient transversal first).cross
      (Transversal.tangent gradient transversal last)) axis
  rw [cross, coordinate, projectedFrameJacobian, Transversal.frameAreaScale_eq_ratio]
  change spatialCoordinate gradient axis * ratAbs ratio =
    (ratAbs ratio / ratio) * (ratio * spatialCoordinate gradient axis)
  rw [← Fraction.Field.mul_assoc,
    Fraction.Field.div_mul_cancel_of_ne _ _ nonzero]
  exact Fraction.Field.mul_comm _ _

/-- The actual native projected minor pulls the signed graph quarter back to the calibrated native quarter. -/
public theorem projectedFrameJacobian_quarter_eq (grid : QuarterPeriod.Quadrature)
    (gradient transversal first last : Vector3 Rational) (hessian : Matrix3 Rational) (axis : Fin 3)
    (regular : spatialCoordinate gradient axis ≠ 0) :
    projectedFrameJacobian gradient transversal first last axis *
      orientedNormalQuarter grid gradient hessian axis =
        Transversal.frameAreaScale gradient transversal first last *
          Transversal.normalQuarter grid gradient hessian := by
  let pivot := spatialCoordinate gradient axis
  let area := Transversal.frameAreaScale gradient transversal first last
  let value := Transversal.normalQuarter grid gradient hessian
  rw [projectedFrameJacobian, orientedNormalQuarter_eq_div]
  change (pivot * area) * (value / pivot) = area * value
  calc
    _ = area * ((value / pivot) * pivot) := by ring1
    _ = _ := by rw [Fraction.Field.div_mul_cancel_of_ne _ _ regular]

end Purelib.Geometry.Surfaces.Implicit.Graph
