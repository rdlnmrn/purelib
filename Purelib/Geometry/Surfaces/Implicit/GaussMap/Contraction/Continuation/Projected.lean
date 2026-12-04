module

public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Contraction.Continuation
public import Purelib.Geometry.Surfaces.Implicit.Curvature.Period.GaussMap.Projective
import Purelib.Data.Fin.Cases
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Tactic.Ring

/-! # Match an original finite lift to the retained inverse at its exact projected ray -/

namespace Purelib.Geometry.Surfaces.Implicit.GaussMap

open Purelib.Data.Fin.Cases (three)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction renaming abs → ratAbs
open Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open PolynomialSystem (evaluate)

variable {equation : Sparse Rational 3} {box : Box} {first : DerivativeRanges equation box}

/-- At its own original projected ray, a finite lifted point has only the original level residual.

The two cleared normal equations vanish by the actual nonzero third
partial. This applies to finite bracket samples with nonzero level
residual as well as exact original rational zeros.
-/
public theorem NormalEquations.residualWithin_projected
    (first : DerivativeRanges equation box) (point : Vector3 Rational)
    (regular : (PolynomialJet.gradient first 2 (spatialCoordinate point)).s ≠ 0)
    (system : NormalEquations equation (projectiveCoordinates (PolynomialJet.gradient first 2
      (spatialCoordinate point)))) :
    system.ResidualWithin point (ratAbs (equation.eval (spatialCoordinate point))) := by
  let env := spatialCoordinate point
  let normal := PolynomialJet.gradient first 2 env
  let ray := projectiveCoordinates normal
  have pivot : normal.s = system.pivot.eval env := by
    rw [PolynomialJet.gradient_pivot, system.pivot_eq]
  have x : normal.t = (equation.coordinateDerivative 0).eval env := by
    dsimp only [normal]
    rw [PolynomialJet.gradient_original]
    rfl
  have y : normal.r = (equation.coordinateDerivative 1).eval env := by
    dsimp only [normal]
    rw [PolynomialJet.gradient_original]
    rfl
  have horizontal : ray.x * system.pivot.eval env = (equation.coordinateDerivative 0).eval env := by
    rw [← pivot, ← x]
    change (projectiveCoordinates normal).x * normal.s = normal.t
    rw [projectiveCoordinates_eq]
    exact Fraction.Field.div_mul_cancel_of_ne _ _ regular
  have vertical : ray.y * system.pivot.eval env = (equation.coordinateDerivative 1).eval env := by
    rw [← pivot, ← y]
    change (projectiveCoordinates normal).y * normal.s = normal.r
    rw [projectiveCoordinates_eq]
    exact Fraction.Field.div_mul_cancel_of_ne _ _ regular
  intro axis
  rw [PolynomialSystem.evaluate_eq]
  rcases three axis with rfl | rfl | rfl
  · change ratAbs (system.rows.t.eval env) ≤ ratAbs (equation.eval env)
    rw [system.surface_eq]
  · change ratAbs (system.rows.r.eval env) ≤ ratAbs (equation.eval env)
    rw [system.first_eq, Sparse.eval_sub, Sparse.eval_mul, Sparse.eval_constant]
    change ratAbs ((equation.coordinateDerivative 0).eval env - ray.x * system.pivot.eval env) ≤ _
    rw [horizontal, sub_self, Bounds.Abs.abs_of_nonnegative (le_rfl : (0 : Rational) ≤ 0)]
    exact Arithmetic.abs_nonneg_direct _
  · change ratAbs (system.rows.s.eval env) ≤ ratAbs (equation.eval env)
    rw [system.second_eq, Sparse.eval_sub, Sparse.eval_mul, Sparse.eval_constant]
    change ratAbs ((equation.coordinateDerivative 1).eval env - ray.y * system.pivot.eval env) ≤ _
    rw [vertical, sub_self, Bounds.Abs.abs_of_nonnegative (le_rfl : (0 : Rational) ≤ 0)]
    exact Arithmetic.abs_nonneg_direct _

namespace NamedPreimage.Continuation

open Purelib.Geometry.Plane (Point)

variable {ray : Point Rational} {system : NormalEquations equation ray} {name : NamedPreimage system box}

/-- The original source reading and the actual inverse read of its projected ray differ by their two residuals.

Both sides belong to the same retained original physical box. The
inverse is the original contraction program, at exactly the rational
normal ratios computed from the original finite source point.
-/
public theorem abs_read_sub_projected_le (continuation : Continuation name)
    (first : DerivativeRanges equation box) {source : Vector3 Rational}
    (inside : box.Contains (spatialCoordinate source))
    (regular : (PolynomialJet.gradient first 2 (spatialCoordinate source)).s ≠ 0)
    (member :
      let projected := projectiveCoordinates (PolynomialJet.gradient first 2 (spatialCoordinate source))
      continuation.target.Contains ⟨projected.x, projected.y⟩)
    {request : Rational} (positive : 0 < request) (axis : Fin 3) :
    let inverse := continuation.read member request
    ratAbs (spatialCoordinate inverse.val axis - spatialCoordinate source axis) ≤
      (continuation.certify member).correctionMagnitude *
        (ratAbs (equation.eval (spatialCoordinate source)) + request) / (1 - continuation.rate) := by
  let projected := projectiveCoordinates (PolynomialJet.gradient first 2 (spatialCoordinate source))
  let inverse := continuation.read member request
  let budget := ratAbs (equation.eval (spatialCoordinate source))
  have level := NormalEquations.residualWithin_projected first source regular (continuation.equations projected)
  have zero (value : Rational) : ratAbs (value - value) ≤ 0 := by
    rw [sub_self, Bounds.Abs.abs_of_nonnegative (le_rfl : (0 : Rational) ≤ 0)]
  have paid := continuation.abs_sub_le_of_residuals (first := projected) (last := projected) member
    inside inverse.property (Arithmetic.abs_nonneg_direct _) positive.le
    (le_rfl : (0 : Rational) ≤ 0) (zero projected.x) (zero projected.y) level
    (continuation.read_residual member positive) axis
  exact paid.trans_eq (by
    change (continuation.certify member).correctionMagnitude * (budget + request + name.pivot.range.magnitude * 0) /
      (1 - continuation.rate) = _
    rw [Fraction.Field.mul_zero_direct, add_zero])

end NamedPreimage.Continuation
end Purelib.Geometry.Surfaces.Implicit.GaussMap
