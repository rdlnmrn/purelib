module

public import Purelib.Geometry.Space.Sphere.Implicit
public import Purelib.Polynomial.Multivariate.Rational.CoordinateDerivative
import Purelib.Geometry.Surfaces.Implicit.Curvature
import Purelib.Data.Fin.Cases
import Purelib.Tactic.Ring

/-! # Gaussian curvature read from the original sparse sphere equation -/

namespace Purelib.Geometry.Space.Sphere

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Fin
open Purelib.Geometry.Surfaces
open Purelib.LinearAlgebra.Coordinates3 (Matrix3)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)

/-- The original canonical derivative table contains twice the selected coordinate. -/
private theorem derivative_terms (direction : Fin 3) :
    (equation.coordinateDerivative direction).terms =
      ((Sparse.constant (2 : Rational)).mul (Sparse.atom direction)).terms := by
  rcases Cases.three direction with rfl | rfl | rfl <;> decide +kernel

/-- The differentiated original coefficient table has entries two on its diagonal. -/
private theorem second_terms (first last : Fin 3) :
    ((equation.coordinateDerivative first).coordinateDerivative last).terms =
      (Sparse.constant (if first = last then (2 : Rational) else 0)).terms := by
  rcases Cases.three first with rfl | rfl | rfl <;>
    rcases Cases.three last with rfl | rfl | rfl <;> decide +kernel

/-- Read the actual derivative of the original equation in one ambient coordinate. -/
private def firstAt (point : Fin 3 → Rational) (direction : Fin 3) : Rational :=
  (equation.coordinateDerivative direction).eval point

/-- Read one original ordered second derivative of the original equation. -/
private def secondAt (point : Fin 3 → Rational) (first last : Fin 3) : Rational :=
  ((equation.coordinateDerivative first).coordinateDerivative last).eval point

/-- The original derivative reads twice the selected coordinate. -/
public theorem coordinateDerivative_eval (point : Fin 3 → Rational) (direction : Fin 3) :
    (equation.coordinateDerivative direction).eval point = 2 * point direction := by
  unfold Sparse.eval
  rw [derivative_terms]
  change ((Sparse.constant (2 : Rational)).mul (Sparse.atom direction)).eval point = _
  rw [Sparse.eval_mul, Sparse.eval_constant, Sparse.eval_atom]

/-- The original second derivative reads two for the same direction and zero otherwise. -/
private theorem secondAt_eq (point : Fin 3 → Rational) (first last : Fin 3) :
    secondAt point first last = if first = last then 2 else 0 := by
  unfold secondAt Sparse.eval
  rw [second_terms]
  change (Sparse.constant (if first = last then (2 : Rational) else 0)).eval point = _
  exact Sparse.eval_constant _ _

/-- Read the Gaussian curvature from the original sphere polynomial's actual first and second partials. -/
public def gaussian (point : Fin 3 → Rational) : Rational :=
  let first := firstAt point
  let second := secondAt point
  Implicit.gaussian ⟨first 0, first 1, first 2⟩
    ⟨second 0 0, second 0 1, second 0 2,
      second 1 0, second 1 1, second 1 2,
      second 2 0, second 2 1, second 2 2⟩

/-- Direct differentiation of the unit equation gives Gaussian curvature one at each rational zero.

The original sparse derivative tables give twice the ambient position
and twice the identity. The level equation reduces the same adjugate
contraction and squared normal quadrance to their equal constant values.
-/
public theorem gaussian_one (point : Fin 3 → Rational) (zero : equation.eval point = 0) : gaussian point = 1 := by
  let ambient : Vector3 Rational := ⟨point 0, point 1, point 2⟩
  have unit : ambient.quadrance = 1 := (equation_zero_iff point).mp zero
  let normal := Vector3.scale 2 ambient
  let hessian : Matrix3 Rational := ⟨2, 0, 0, 0, 2, 0, 0, 0, 2⟩
  have normalEq : (⟨firstAt point 0, firstAt point 1, firstAt point 2⟩ : Vector3 Rational) = normal := by
    apply Vector3.ext <;> exact coordinateDerivative_eval _ _
  have hessianEq : (⟨secondAt point 0 0, secondAt point 0 1, secondAt point 0 2,
      secondAt point 1 0, secondAt point 1 1, secondAt point 1 2,
      secondAt point 2 0, secondAt point 2 1, secondAt point 2 2⟩ : Matrix3 Rational) = hessian := by
    apply Matrix3.ext <;> dsimp only [hessian] <;> rw [secondAt_eq] <;> decide +kernel
  have quadrance : normal.quadrance = 4 := by
    unfold normal
    rewrite [Vector3.quadrance_scale, unit]
    decide +kernel
  have numerator : Implicit.Graph.pairing hessian.adjugate normal normal = 16 * ambient.quadrance := by
    dsimp only [Implicit.Graph.pairing, Matrix3.adjugate, Matrix3.rowMul, hessian, normal, Vector3.scale,
      Vector3.quadrance, Vector3.dot]
    ring1
  dsimp only [gaussian]
  rewrite [normalEq, hessianEq, Implicit.gaussian_eq_adjugate, numerator, quadrance, unit]
  decide +kernel

end Purelib.Geometry.Space.Sphere
