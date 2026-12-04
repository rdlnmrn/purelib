module

public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Preimages
public import Purelib.Geometry.Surfaces.Implicit.Curvature.Period.GaussMap.Projective
-- Read the actual retained original cofactor, which has no ambient-jet readback in the preimage owner.
import Purelib.Tactic.Ring

/-! # The original cleared-system Jacobian at a signed projective preimage -/

namespace Purelib.Geometry.Surfaces.Implicit.GaussMap.SignedPreimage

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)

variable {equation : Sparse Rational 3} {ray : Point Rational} {box : Box}
variable {system : NormalEquations equation ray}

/-- At the original preimage, the quotient Jacobian times the pivot cube is the cleared-system determinant.

The calculation uses the signed witness's original gradient and Hessian
at its same ambient point. This is the Jacobian of the chart whose two
ratios are the original preimage test equations.
-/
public theorem projectiveJacobian_mul_pivotCube (saved : SignedPreimage system box) :
    let point := spatialCoordinate saved.point
    let g := PolynomialJet.gradient saved.first 2 point
    projectiveGraphJacobian g (saved.jet.hessian 2 point) * (system.pivot.eval point) ^ 3 =
      (PolynomialSystem.jacobian system.rows saved.point).determinant := by
  let point := spatialCoordinate saved.point
  let g := PolynomialJet.gradient saved.first 2 point
  let h := saved.jet.hessian 2 point
  let pivot := system.pivot.eval point
  let determinant := (PolynomialSystem.jacobian system.rows saved.point).determinant
  have pivot_eq : g.s = pivot := by
    unfold g pivot
    rw [PolynomialJet.gradient_pivot, system.pivot_eq]
  have nonzero : pivot ≠ 0 := saved.side.ne_zero ⟨le_rfl, le_rfl⟩
  have regular : g.s ≠ 0 := pivot_eq.trans_ne nonzero
  have cofactor := projectiveGraphJacobian_mul_four g h regular
  rw [pivot_eq] at cofactor
  have ambient := system.cofactor_eq_pivot_mul_jacobian saved.jet saved.zero
  change Graph.pairing h.adjugate g g = pivot * determinant at ambient
  change projectiveGraphJacobian g h * pivot ^ 3 = determinant
  apply Purelib.Data.Rat.Fraction.Field.mul_right_cancel_of_ne nonzero
  calc
    _ = projectiveGraphJacobian g h * pivot ^ 4 := by ring1
    _ = Graph.pairing h.adjugate g g := cofactor
    _ = pivot * determinant := ambient
    _ = _ := by ring1

end Purelib.Geometry.Surfaces.Implicit.GaussMap.SignedPreimage
