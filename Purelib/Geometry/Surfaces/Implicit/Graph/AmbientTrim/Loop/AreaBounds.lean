module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.Area
-- Read the original area source's finite rational factors and sparse enclosure.
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip
import Purelib.Data.Rat.Interval.Arithmetic.Width
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Tactic.Ring

/-! # Computed rational magnitude of the original graph's normalized Gaussian density -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_mul_direct abs_of_nonnegative)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

/-- The original sparse numerator of Gaussian curvature on this polynomial graph. -/
private def hessianDeterminant (height : Sparse Rational 2) : Sparse Rational 2 :=
  (((height.derivative 0).derivative 0).mul ((height.derivative 1).derivative 1)).sub
    (((height.derivative 0).derivative 1).mul ((height.derivative 1).derivative 0))

/-- Half the coefficient-range magnitude of the actual Hessian determinant pays the normalized original source. -/
public def graphGaussianCeiling (height : Sparse Rational 2) (box : Box) : Rational :=
  (clipRange (hessianDeterminant height) box).magnitude * (1 / 2)

/-- The computed original Gaussian ceiling is nonnegative on every rational ribbon. -/
public theorem graphGaussianCeiling_nonneg (height : Sparse Rational 2) (box : Box) :
    0 ≤ graphGaussianCeiling height box :=
  Arithmetic.mul_nonneg_direct (Interval.Bounds.magnitude_nonneg _) (by decide +kernel)

/-- The actual normalized rational period factor is nonnegative and at most one half at determinant floor one. -/
private theorem normalizedDensity_bounds (grid : Quadrature) (det : Rational) (floor : 1 ≤ det) :
    0 ≤ (grid.density det / det ^ 2) / grid.fullTurnDenominator ∧
      (grid.density det / det ^ 2) / grid.fullTurnDenominator ≤ 1 / 2 := by
  have positive : 0 < det := (by decide +kernel : (0 : Rational) < 1).trans_le floor
  have square : 0 < det ^ 2 := Arithmetic.pow_pos_direct positive 2
  have period : 0 < grid.fullTurnDenominator :=
    (by decide +kernel : (0 : Rational) < 4).trans_le grid.four_le_fullTurnDenominator
  have density := grid.density_bounds (by decide +kernel : (0 : Rational) < 1) le_rfl floor
    (upper := det) le_rfl
  rw [show (((1 : Rational) / 2)⁻¹) = 2 by decide +kernel] at density
  have grown : det ≤ det ^ 2 := by
    exact ((Fraction.Field.one_mul det).symm.trans_le
      (Arithmetic.mul_le_mul_of_nonneg_right_direct floor positive.le)).trans_eq (by ring1)
  have firstBound : grid.density det / det ^ 2 ≤ 2 :=
    (Field.div_le_iff_pos square).mpr (density.2.trans
      ((Arithmetic.mul_le_mul_of_nonneg_right_direct grown (by decide +kernel)).trans_eq (by ring1)))
  have half : (grid.density det / det ^ 2) / grid.fullTurnDenominator ≤ 1 / 2 :=
    (Field.div_le_iff_pos period).mpr (firstBound.trans
      ((by decide +kernel : (2 : Rational) = (1 / 2) * 4).trans_le
        (Arithmetic.mul_le_mul_of_nonneg_left_direct grid.four_le_fullTurnDenominator (by decide +kernel))))
  have ratio : 0 ≤ (grid.density det / det ^ 2) / grid.fullTurnDenominator :=
    Field.div_nonneg_direct (Field.div_nonneg_direct density.1 square.le) period.le
  exact ⟨ratio, half⟩

/-- The original Hessian determinant's exact sparse interval pays its absolute value on the whole ribbon. -/
private theorem hessian_bound (height : Sparse Rational 2) (box : Box) {tag : Canonical}
    (inside : box.Contains tag) :
    Fraction.abs (polynomialHessian height ⟨tag.re, tag.im⟩).determinant ≤
      (clipRange (hessianDeterminant height) box).magnitude := by
  let point : Point Rational := ⟨tag.re, tag.im⟩
  have model : (polynomialHessian height point).determinant = clipValue (hessianDeterminant height) tag := by
    unfold polynomialHessian Matrix.determinant clipValue hessianDeterminant
    rw [Sparse.eval_sub, Sparse.eval_mul, Sparse.eval_mul]
  have measured : (clipRange (hessianDeterminant height) box).Contains
      (clipValue (hessianDeterminant height) tag) :=
    (hessianDeterminant height).eval_mem_enclose _ (Point.environment point) (clipCoordinates_mem inside)
  have magnitude : Fraction.abs (polynomialHessian height point).determinant ≤
      (clipRange (hessianDeterminant height) box).magnitude := by
    rw [model]
    exact Interval.Bounds.abs_le_magnitude measured
  exact magnitude

/-- Reassociate the existing rational Gaussian density with its same original scalar factors. -/
private theorem density_factor (hessian determinant density period : Rational) :
    hessian / determinant ^ 2 * density / period = hessian * ((density / determinant ^ 2) / period) := by
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- The original signed rational Gaussian density stays within the same computed ceiling on the whole box. -/
public theorem graphGaussianPeriodSource_abs_le (height : Sparse Rational 2) (grid : Quadrature)
    (box : Box) {tag : Canonical} (inside : box.Contains tag) :
    Fraction.abs (graphGaussianPeriodSource height grid tag) ≤ graphGaussianCeiling height box := by
  let point : Point Rational := ⟨tag.re, tag.im⟩
  let det := ((polynomialMetric height).formAt point).determinant
  let hessian := (polynomialHessian height point).determinant
  have floor : 1 ≤ det := by
    unfold det
    rw [polynomialMetric_formAt]
    exact gram_determinant_floor _
  have bounds := normalizedDensity_bounds grid det floor
  let rate := (grid.density det / det ^ 2) / grid.fullTurnDenominator
  let magnitude := (clipRange (hessianDeterminant height) box).magnitude
  have hessianPaid : Fraction.abs hessian ≤ magnitude := hessian_bound height box inside
  have fact : graphGaussianPeriodSource height grid tag = hessian * rate := by
    unfold graphGaussianPeriodSource
    dsimp only
    exact density_factor hessian det (grid.density det) grid.fullTurnDenominator
  have sign : Fraction.abs (hessian * rate) = Fraction.abs hessian * rate :=
    (abs_mul_direct hessian rate).trans (congrArg (fun reading => Fraction.abs hessian * reading)
      (abs_of_nonnegative bounds.1))
  have paid : Fraction.abs hessian * rate ≤ magnitude * (1 / 2) :=
    (Arithmetic.mul_le_mul_of_nonneg_right_direct hessianPaid bounds.1).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct bounds.2 (Interval.Bounds.magnitude_nonneg _))
  exact (congrArg Fraction.abs fact).trans_le (sign.trans_le paid)

end Purelib.Geometry.Surfaces.Implicit.Graph
