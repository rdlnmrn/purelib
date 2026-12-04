module

public import Purelib.Geometry.Surfaces.Implicit.Jet.Transversal.Graph
public import Purelib.Geometry.Surfaces.Implicit.Curvature
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Observation.Scale
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Shared rational curvature-period weights in a transversal and its axis graph -/

namespace Purelib.Geometry.Surfaces.Implicit.Transversal

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.LinearAlgebra.Coordinates3 (Matrix3)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod

/-- Compare the original induced metric densities on one finite rational period grid.

The positive interval contains the two actual determinants and the common
Euclidean reference. The absolute Jacobian determinant is the factor for
area, allowing either orientation of the original parameter pair.
-/
public theorem density_graph_error (gradient transversal first second : Vector3 Rational)
    (regular : gradient.dot transversal ≠ 0) (axisRegular : gradient.s ≠ 0)
    (grid : Quadrature) (domain : Interval.Bounds)
    (positive : 0 < domain.lower) (unit : domain.Contains 1)
    (axisInside : domain.Contains (Graph.gram (Graph.slope gradient)).determinant)
    (chartInside : domain.Contains (gram gradient transversal first second).determinant) :
    Fraction.abs (grid.density (gram gradient transversal first second).determinant -
      Fraction.abs (graphJacobian gradient transversal first second).determinant *
        grid.density (Graph.gram (Graph.slope gradient)).determinant) ≤
      2 * (1 + domain.upper) * ((1 / 2 : Rational) ^ grid.depth * Quadrature.squareScale domain domain.lower) := by
  let factor := (graphJacobian gradient transversal first second).determinant
  have signedScale := gram_graph_determinant gradient transversal first second regular axisRegular
  have chartPositive := positive.trans_le chartInside.1
  have factorNonzero : factor ≠ 0 := by
    intro zero
    have vanishes : (gram gradient transversal first second).determinant = 0 := by
      change (graphJacobian gradient transversal first second).determinant = 0 at zero
      rw [signedScale, zero]
      ring1
    exact chartPositive.ne' vanishes
  have scale :
      (gram gradient transversal first second).determinant =
        Fraction.abs factor ^ 2 * (Graph.gram (Graph.slope gradient)).determinant := by
    rw [Bounds.Abs.abs_sq_direct]
    exact signedScale
  exact grid.density_scale_error domain positive unit axisInside chartInside
    (Bounds.Abs.abs_pos_direct factorNonzero) scale

/-- The same finite-grid error pays the signed Gaussian-weighted densities.

The two charts read the same original gradient and Hessian. The magnitude
of their common Gaussian scalar multiplies the density error.
-/
public theorem gaussianDensity_graph_error (gradient transversal first second : Vector3 Rational)
    (ambient : Matrix3 Rational) (regular : gradient.dot transversal ≠ 0) (axisRegular : gradient.s ≠ 0)
    (grid : Quadrature) (domain : Interval.Bounds)
    (positive : 0 < domain.lower) (unit : domain.Contains 1)
    (axisInside : domain.Contains (Graph.gram (Graph.slope gradient)).determinant)
    (chartInside : domain.Contains (gram gradient transversal first second).determinant) :
    Fraction.abs (gaussian gradient ambient * grid.density (gram gradient transversal first second).determinant -
      Fraction.abs (graphJacobian gradient transversal first second).determinant *
        (gaussian gradient ambient * grid.density (Graph.gram (Graph.slope gradient)).determinant)) ≤
      Fraction.abs (gaussian gradient ambient) *
        (2 * (1 + domain.upper) * ((1 / 2 : Rational) ^ grid.depth * Quadrature.squareScale domain domain.lower)) := by
  let curvature := gaussian gradient ambient
  let original := grid.density (gram gradient transversal first second).determinant
  let graph := grid.density (Graph.gram (Graph.slope gradient)).determinant
  let factor := Fraction.abs (graphJacobian gradient transversal first second).determinant
  change Fraction.abs (curvature * original - factor * (curvature * graph)) ≤ _
  rw [show curvature * original - factor * (curvature * graph) =
    curvature * (original - factor * graph) by ring1, Bounds.Abs.abs_mul_direct]
  exact Arithmetic.mul_le_mul_of_nonneg_left_direct
    (density_graph_error gradient transversal first second regular axisRegular grid domain
      positive unit axisInside chartInside)
    (Arithmetic.abs_nonneg_direct _)

end Purelib.Geometry.Surfaces.Implicit.Transversal
