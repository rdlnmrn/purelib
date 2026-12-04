module

public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Boundary
public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Boundary.Polynomial
public import Purelib.RationalFunctions.Curve.Canonical.Circle.Parameter
import Purelib.RationalFunctions.Curve.Canonical.Circle.Parameter.Primitive
import Purelib.Polynomial.Ascending.Gaussian.Evaluation
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Actual angular source errors of the original cap boundary models

The supplied original boundary cache retains its original outward source
table. Its doubled-depth angular factor has a genuine whole-interval
error against the original circle kernel, separately from the cap density
and internal chord-source identities.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Boundary

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Geometry.Plane (Point)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Polynomial.Ascending.Gaussian
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Approximation.Rational

/-- The same actual outward source coefficient pays its original doubled-depth angular error against the circle kernel.

Every original unit parameter is compared with that same source table.
The finite reciprocal remainder supplies the scale-one geometric bound;
no boundary period, region moment or logarithm increment is an input.
-/
theorem right_error_le (stage : Nat) (boundary : Model stage) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    Norm.Basic.normSq (Evaluation.eval boundary.rightSource.polynomial (⟨time, 0⟩ : Canonical) -
      Circle.kernel.eval (Cast.Path.ofCoordinate time)) ≤ quarterRadius 1 stage := by
  have original := angular_error_le (2 * stage) time lower upper
  rewrite [Circle.kernel_eval] at original
  rewrite [right_eval, Circle.kernel_eval]
  change ((_ - 2 / (1 + time ^ 2)) ^ 2 + (0 - 0 : Rational) ^ 2) ≤ _
  calc
    _ = ((Sparse.Geometric.sum Polynomial.angularParameter (2 * stage)).eval
        (Point.environment (⟨1, time⟩ : Point Rational)) - 2 / (1 + time ^ 2)) ^ 2 := by ring1
    _ ≤ quarterRadius 1 (2 * stage) := original
    _ ≤ _ := quarterRadius_antitone (by decide) (by omega0)

/-- The original kernel pullback includes the same actual restoring derivative and original source span exactly once. -/
private theorem restored_kernel (change : RationalPolynomial) {anchor stop parameter : Rational}
    (same : change = Circle.Parameter.restore anchor) (guard : 1 - anchor * (stop * parameter) ≠ 0) :
    Circle.kernel.eval (change.eval (Cast.Path.ofCoordinate (stop * parameter))) *
        (change.derivativeEval (Cast.Path.ofCoordinate (stop * parameter)) * (⟨stop, 0⟩ : Canonical)) =
      Circle.kernel.eval (Cast.Path.ofCoordinate (stop * parameter)) * (⟨stop, 0⟩ : Canonical) := by
  cases same
  have mapped := Circle.Parameter.restore_eval anchor (stop * parameter) guard
  have mappedDefined : Circle.kernel.Defined
      ((Circle.Parameter.restore anchor).eval (Cast.Path.ofCoordinate (stop * parameter))) := by
    rewrite [mapped]
    exact Circle.kernel_defined _
  have actual := Circle.Parameter.restore_pullback anchor (stop * parameter) guard
  rewrite [RationalPolynomial.pullback_eval _ _ _
    (Circle.Parameter.restore_defined anchor (stop * parameter) guard) mappedDefined] at actual
  calc
    _ = ((Circle.Parameter.restore anchor).derivativeEval (Cast.Path.ofCoordinate (stop * parameter)) *
      Circle.kernel.eval ((Circle.Parameter.restore anchor).eval (Cast.Path.ofCoordinate (stop * parameter)))) *
        (⟨stop, 0⟩ : Canonical) := by ring1
    _ = _ := by rewrite [actual]; rfl

/-- The same original outward source coefficient pays its true nonlinear restoring pullback error.

The original fractional map, quotient derivative and source span remain
the actual arguments. The map's proved range and tangent ceiling transport
the finite angular error to every point of its guarded source cell.
-/
theorem restored_right_error_le (stage : Nat) (boundary : Model stage) (change : RationalPolynomial)
    {anchor stop parameter : Rational} (same : change = Circle.Parameter.restore anchor)
    (anchorLower : 0 ≤ anchor) (anchorUpper : anchor ≤ 1) (stopLower : 0 ≤ stop) (stopUpper : stop ≤ 1 / 3)
    (endpoint : (anchor + stop) / (1 - anchor * stop) ≤ 1)
    (lower : 0 ≤ parameter) (upper : parameter ≤ 1) :
    Norm.Basic.normSq
      (Evaluation.eval boundary.rightSource.polynomial
          (change.eval (Cast.Path.ofCoordinate (stop * parameter))) *
        (change.derivativeEval (Cast.Path.ofCoordinate (stop * parameter)) * (⟨stop, 0⟩ : Canonical)) -
        Circle.kernel.eval (Cast.Path.ofCoordinate (stop * parameter)) * (⟨stop, 0⟩ : Canonical)) ≤
      quarterRadius 64 stage := by
  have floor := Circle.Parameter.restore_unit_denominator anchorLower anchorUpper stopLower stopUpper lower upper
  have positive := (show (0 : Rational) < 1 / 2 by decide).trans_le floor
  have mapped : change.eval (Cast.Path.ofCoordinate (stop * parameter)) =
      (⟨(anchor + stop * parameter) / (1 - anchor * (stop * parameter)), 0⟩ : Canonical) := by
    rewrite [same]
    exact Circle.Parameter.restore_eval anchor (stop * parameter) positive.ne'
  have inside := Circle.Parameter.restore_unit_inside change same anchorLower anchorUpper stopLower stopUpper
    endpoint lower upper
  rewrite [mapped] at inside
  have original := right_error_le stage boundary _ inside.1 inside.2.1
  change Norm.Basic.normSq
    (Evaluation.eval boundary.rightSource.polynomial
      (⟨(anchor + stop * parameter) / (1 - anchor * (stop * parameter)), 0⟩ : Canonical) -
      Circle.kernel.eval (⟨(anchor + stop * parameter) / (1 - anchor * (stop * parameter)), 0⟩ : Canonical)) ≤ _
    at original
  rewrite [← mapped] at original
  have tangent := Circle.Parameter.restore_unit_tangent change same anchorLower anchorUpper
    stopLower stopUpper lower upper
  have identity :
      Evaluation.eval boundary.rightSource.polynomial (change.eval (Cast.Path.ofCoordinate (stop * parameter))) *
          (change.derivativeEval (Cast.Path.ofCoordinate (stop * parameter)) * (⟨stop, 0⟩ : Canonical)) -
        Circle.kernel.eval (Cast.Path.ofCoordinate (stop * parameter)) * (⟨stop, 0⟩ : Canonical) =
      (Evaluation.eval boundary.rightSource.polynomial (change.eval (Cast.Path.ofCoordinate (stop * parameter))) -
        Circle.kernel.eval (change.eval (Cast.Path.ofCoordinate (stop * parameter)))) *
          (change.derivativeEval (Cast.Path.ofCoordinate (stop * parameter)) * (⟨stop, 0⟩ : Canonical)) := by
    rewrite [← restored_kernel change same positive.ne']
    ring1
  rewrite [identity, Norm.Basic.normSq_mul]
  calc
    _ ≤ quarterRadius 1 stage *
        Norm.Basic.normSq
          (change.derivativeEval (Cast.Path.ofCoordinate (stop * parameter)) * (⟨stop, 0⟩ : Canonical)) :=
      Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_right_direct original (Norm.Basic.normSq_nonneg _)
    _ ≤ quarterRadius 1 stage * 64 :=
      Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct tangent
        (quarterRadius_nonneg (by decide) stage)
    _ = _ := by
      rewrite [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
      ring1

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Boundary
