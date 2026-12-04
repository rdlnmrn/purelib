module

public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Preimages
public import Purelib.Geometry.Surfaces.Implicit.Curvature.Hessian
public import Purelib.Geometry.Plane.Metric.DiagonalBasis
-- Read the cofactor from the same original preimage jet and point.
import Purelib.Geometry.Surfaces.Implicit.Jet.Polynomial.Symmetry
import Purelib.Tactic.Ring

/-! # Rational tangent Hessian and ray signs of the same original Gauss preimage -/

namespace Purelib.Geometry.Surfaces.Implicit.GaussMap.SignedPreimage

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Sign.Basic (sign sign_eq_one_iff sign_eq_neg_one_iff sign_of_pos sign_of_neg)
open Interval.Arithmetic (constant)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Space
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)

variable {equation : Sparse Rational 3} {ray : Point Rational} {box : Box}
  {system : NormalEquations equation ray}

/-- The original first chart axis. -/
private abbrev firstAxis : Vector3 Rational := ⟨1, 0, 0⟩

/-- The original second chart axis. -/
private abbrev secondAxis : Vector3 Rational := ⟨0, 1, 0⟩

/-- The original transverse axis used by the cleared normal equations. -/
private abbrev normalAxis : Vector3 Rational := ⟨0, 0, 1⟩

/-- The pivot of the actual tangent elimination reads the retained original third derivative. -/
private theorem pivot_eq (saved : SignedPreimage system box) :
    (PolynomialJet.gradient saved.first 2 (spatialCoordinate saved.point)).dot normalAxis =
      system.pivot.eval (spatialCoordinate saved.point) := by
  let gradient := PolynomialJet.gradient saved.first 2 (spatialCoordinate saved.point)
  have signed : gradient.dot normalAxis = gradient.s := by
    dsimp only [Vector3.dot]
    ring1
  change gradient.dot normalAxis = _
  rw [signed, PolynomialJet.gradient_pivot, system.pivot_eq]

/-- The retained signed hemisphere gives a nonzero pivot for the actual tangent elimination. -/
private theorem pivot_ne_zero (saved : SignedPreimage system box) :
    (PolynomialJet.gradient saved.first 2 (spatialCoordinate saved.point)).dot normalAxis ≠ 0 := by
  rw [pivot_eq saved]
  exact saved.side.ne_zero ⟨le_rfl, le_rfl⟩

/-- Lift a rational coordinate direction through the original signed preimage's tangent plane. -/
public def tangentDirection (saved : SignedPreimage system box) (direction : Point Rational) : Vector3 Rational :=
  let gradient := PolynomialJet.gradient saved.first 2 (spatialCoordinate saved.point)
  Face.Chart.coordinates (Transversal.tangent gradient normalAxis firstAxis)
    (Transversal.tangent gradient normalAxis secondAxis) direction

/-- The actual lifted direction annihilates the retained gradient. -/
public theorem tangentDirection_tangent (saved : SignedPreimage system box) (direction : Point Rational) :
    (PolynomialJet.gradient saved.first 2 (spatialCoordinate saved.point)).dot (saved.tangentDirection direction) =
      0 := by
  let gradient := PolynomialJet.gradient saved.first 2 (spatialCoordinate saved.point)
  let first := Transversal.tangent gradient normalAxis firstAxis
  let second := Transversal.tangent gradient normalAxis secondAxis
  change gradient.dot (saved.tangentDirection direction) = _
  rw [tangentDirection]
  change gradient.dot (Face.Chart.coordinates first second direction) = _
  have distributed : gradient.dot (Face.Chart.coordinates first second direction) =
      direction.x * gradient.dot first + direction.y * gradient.dot second := by
    dsimp only [Face.Chart.coordinates, Vector3.add, Vector3.scale, Vector3.dot]
    ring1
  rw [distributed, Transversal.dot_tangent _ _ _ saved.pivot_ne_zero,
    Transversal.dot_tangent _ _ _ saved.pivot_ne_zero]
  ring1

/-- Restrict the original polynomial Hessian at the retained preimage to its same two tangent coordinates. -/
public def hessianForm (saved : SignedPreimage system box) : Gram Rational :=
  let point := spatialCoordinate saved.point
  Transversal.hessianForm (PolynomialJet.gradient saved.first 2 point) normalAxis firstAxis secondAxis
    (saved.jet.hessian 2 point)

/-- The retained form reads the actual ambient Hessian along its original tangent lift. -/
public theorem hessianForm_quadrance (saved : SignedPreimage system box) (direction : Point Rational) :
    saved.hessianForm.quadrance direction =
      Graph.pairing (saved.jet.hessian 2 (spatialCoordinate saved.point))
        (saved.tangentDirection direction) (saved.tangentDirection direction) :=
  Transversal.hessianForm_quadrance _ _ _ _ _ (saved.jet.hessian_symmetric 2 _) direction

/-- The original pivot squared converts the tangent determinant to the exact normal cofactor. -/
public theorem hessianForm_determinant_mul (saved : SignedPreimage system box) :
    saved.hessianForm.determinant * system.pivot.eval (spatialCoordinate saved.point) ^ 2 =
      NormalEquations.cofactor saved.jet saved.point := by
  let point := spatialCoordinate saved.point
  let gradient := PolynomialJet.gradient saved.first 2 point
  let ambient := saved.jet.hessian 2 point
  let pivotValue := system.pivot.eval point
  let cofactor := Graph.pairing ambient.adjugate gradient gradient
  have volume : Vector3.determinant firstAxis secondAxis normalAxis = (1 : Rational) := by decide +kernel
  have source := Transversal.hessianForm_determinant gradient normalAxis firstAxis secondAxis ambient
    (saved.jet.hessian_symmetric 2 point) saved.pivot_ne_zero
  rw [volume, pivot_eq saved] at source
  have nonzero : pivotValue ≠ 0 := saved.side.ne_zero ⟨le_rfl, le_rfl⟩
  change saved.hessianForm.determinant * pivotValue ^ 2 = cofactor
  change saved.hessianForm.determinant = cofactor * (1 / pivotValue) ^ 2 at source
  rw [source]
  calc
    _ = cofactor * (((1 : Rational) / pivotValue) * pivotValue) ^ 2 := by ring1
    _ = _ := by rw [Fraction.Field.div_mul_cancel_of_ne _ _ nonzero]; ring1

/-- The tangent Hessian determinant and original Gauss cofactor have the same sign at this preimage. -/
public theorem hessianForm_sign (saved : SignedPreimage system box) :
    sign saved.hessianForm.determinant = sign (NormalEquations.cofactor saved.jet saved.point) :=
  Transversal.hessianForm_sign _ _ _ _ _ (saved.jet.hessian_symmetric 2 _) saved.pivot_ne_zero
    (by decide +kernel)

/-- Read the original preimage orientation as a strict sign of its own tangent Hessian determinant. -/
public def hessianOrientation (saved : SignedPreimage system box) :
    StrictSign (constant saved.hessianForm.determinant) :=
  match saved.orientation with
  | .positive before => .positive (sign_eq_one_iff.mp (saved.hessianForm_sign.trans (sign_of_pos before)))
  | .negative before => .negative (sign_eq_neg_one_iff.mp (saved.hessianForm_sign.trans (sign_of_neg before)))

/-- Generate an oriented rational diagonal basis of the exact retained preimage Hessian. -/
public def hessianBasis (saved : SignedPreimage system box) : saved.hessianForm.DiagonalBasis :=
  saved.hessianForm.diagonalBasis (saved.hessianOrientation.ne_zero ⟨le_rfl, le_rfl⟩)

/-- Prepare the positively ordered saddle rays of the retained preimage with a negative Gauss cofactor. -/
@[expose] public def saddleRays (saved : SignedPreimage system box)
    (negative : NormalEquations.cofactor saved.jet saved.point < 0) :
    {basis : saved.hessianForm.DiagonalBasis //
      0 < saved.hessianForm.quadrance basis.first ∧ saved.hessianForm.quadrance basis.second < 0} :=
  saved.hessianForm.saddleBasis (sign_eq_neg_one_iff.mp (saved.hessianForm_sign.trans (sign_of_neg negative)))

/-- Every nonzero tangent coordinate of a positive-cofactor preimage has the same strict Hessian sign. -/
public theorem definiteQuadrance (saved : SignedPreimage system box)
    (positive : 0 < NormalEquations.cofactor saved.jet saved.point) :
    (∀ direction : Point Rational, direction ≠ ⟨0, 0⟩ → 0 < saved.hessianForm.quadrance direction) ∨
    (∀ direction : Point Rational, direction ≠ ⟨0, 0⟩ → saved.hessianForm.quadrance direction < 0) :=
  saved.hessianForm.quadrance_definite (sign_eq_one_iff.mp (saved.hessianForm_sign.trans (sign_of_pos positive)))

end Purelib.Geometry.Surfaces.Implicit.GaussMap.SignedPreimage
