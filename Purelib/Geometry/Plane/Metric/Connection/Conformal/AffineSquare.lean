module

public import Purelib.Geometry.Plane.Metric.Field.Conformal.AffineSquare
public import Purelib.Geometry.Plane.Metric.Connection.Conformal
public import Purelib.RationalFunctions.Curve.Differential.Equation
public import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.Data.Gaussian.Constants
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.LinearAlgebra.Coordinates2.Matrix
import Purelib.Tactic.Ring

/-!
# Exact connection and rational transport obstruction for affine square metrics

The actual scalar partials determine the original connection along the second
coordinate axis. Its parallel equation is a nonzero constant-multiple Gaussian
equation when the affine rate is nonzero. A finite interval counterexample
therefore proves failure for each supplied nonzero rational coordinate curve.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Conformal.AffineSquare

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical
open Field.Conformal.AffineSquare (metric coefficient coefficient_derivative coefficient_eval)

/-- The actual conformal slope on the second axis reads the original affine rate divided by its offset. -/
theorem axis_slope (offset rate parameter : Rational) (positive : 0 < offset) (direction : Fin 2) :
    slope (coefficient offset rate) ⟨0, parameter⟩ direction =
      (rate * offset⁻¹) * (if (0 : Fin 2) = direction then 1 else 0) := by
  have cancel := Rat.Fraction.Field.mul_inv_cancel offset positive.ne'
  have affineValue : offset + rate * 0 = offset := by ring1
  dsimp only [slope]
  rewrite [coefficient_derivative, coefficient_eval]
  dsimp only
  rewrite [affineValue, Rat.Fraction.Field.inv_mul_direct, Rat.Fraction.Field.div_eq_mul_inv_direct]
  calc
    _ = ((rate * offset⁻¹) * (if (0 : Fin 2) = direction then 1 else 0)) *
        (offset * offset⁻¹) * ((2 : Rational) * (2 : Rational)⁻¹) := by ring1
    _ = _ := by
      rewrite [cancel, show (2 : Rational) * (2 : Rational)⁻¹ = 1 by decide]
      ring1

/-- The original retained connection contracted with the second-axis velocity is its actual rotation matrix. -/
theorem along_axis (offset rate parameter : Rational) (positive : 0 < offset)
    {admitted : (metric offset rate).Admitted ⟨0, parameter⟩}
    {data : Field.Differential (metric offset rate) ⟨0, parameter⟩ admitted}
    (connection : Connection data) :
    connection.along ⟨0, 1⟩ = ⟨0, -(rate * offset⁻¹), rate * offset⁻¹, 0⟩ := by
  rewrite [Connection.along, coefficients connection 0, coefficients connection 1,
    axis_slope offset rate parameter positive 0, axis_slope offset rate parameter positive 1]
  simp only [-eq_self, -iff_self, Connection.formMatrix,
    ite_eq_left (show (0 : Fin 2).val = 0 from rfl), ite_eq_right (by decide : (1 : Fin 2).val ≠ 0),
    ite_eq_left (show (0 : Fin 2) = 0 from rfl), ite_eq_right (by decide : (0 : Fin 2) ≠ 1)]
  apply Matrix.ext <;> dsimp only [Connection.formMatrix, Matrix.add, Matrix.scalarScale]
  all_goals ring1

/-- The exact Gaussian coefficient of the original second-axis parallel equation. -/
@[expose] def parallelCoefficient (offset rate : Rational) : Canonical := ⟨0, -(rate * offset⁻¹)⟩

/-- A positive offset and nonzero affine rate give a nonzero original parallel-equation coefficient. -/
theorem parallelCoefficient_nonzero (offset rate : Rational) (positive : 0 < offset) (nonzero : rate ≠ 0) :
    parallelCoefficient offset rate ≠ 0 := by
  have scalarNonzero := Rat.Fraction.Field.mul_ne_zero_direct nonzero
    (Rat.Fraction.Field.inv_ne_zero_direct positive.ne')
  intro zero
  have imaginary := congrArg Canonical.im zero
  change -(rate * offset⁻¹) = 0 at imaginary
  apply scalarNonzero
  calc
    _ = -(-(rate * offset⁻¹)) := by ring1
    _ = 0 := by rewrite [imaginary]; ring1

/-- The actual original covariant derivative is the Gaussian constant-multiple tangent error on the second axis. -/
theorem covariantDerivative_axis (offset rate parameter : Rational) (positive : 0 < offset)
    {admitted : (metric offset rate).Admitted ⟨0, parameter⟩}
    {data : Field.Differential (metric offset rate) ⟨0, parameter⟩ admitted}
    (connection : Connection data) (value derivative : Canonical) :
    connection.covariantDerivative ⟨0, 1⟩ ⟨value.re, value.im⟩ ⟨derivative.re, derivative.im⟩ =
      ⟨(derivative - parallelCoefficient offset rate * value).re,
        (derivative - parallelCoefficient offset rate * value).im⟩ := by
  rewrite [Connection.covariantDerivative, along_axis offset rate parameter positive connection]
  apply Point.ext <;> dsimp only [parallelCoefficient]
  all_goals simp only [Gaussian.Basic.sub_re, Gaussian.Basic.sub_im,
    Gaussian.Basic.mul_re, Gaussian.Basic.mul_im]
  all_goals ring1

/-- A computed original quotient-equation failure is a genuine nonzero original covariant derivative.

The supplied metric differential and connection retain their original
owners. The counterexample retains the actual coordinate-curve point and
the same supplied derivative reading at its computed interval parameter.
-/
theorem parallel_failure (offset rate : Rational) (positive : 0 < offset)
    {curve : RationalCurve} (field : RationalCurve.Differential curve) {a b : Rational}
    (witness : RationalCurve.Differential.Counterexample field (parallelCoefficient offset rate) a b)
    {admitted : (metric offset rate).Admitted ⟨0, witness.parameter⟩}
    {data : Field.Differential (metric offset rate) ⟨0, witness.parameter⟩ admitted}
    (connection : Connection data) :
    connection.covariantDerivative ⟨0, 1⟩ ⟨witness.value.re, witness.value.im⟩
      ⟨witness.tangent.re, witness.tangent.im⟩ ≠ ⟨0, 0⟩ := by
  intro zero
  rewrite [covariantDerivative_axis offset rate witness.parameter positive connection] at zero
  have real := congrArg Point.x zero
  have imaginary := congrArg Point.y zero
  apply witness.failure
  apply Gaussian.Basic.gaussian_eq_of_sub_eq_zero
  exact Gaussian.Basic.ext real imaginary

/-- The same failure consumes the actual original affine source curve's supplied derivative cache. -/
theorem source_parallel_failure (offset rate : Rational) (positive : 0 < offset)
    (source : RationalCurve.Differential (Line.segment 0 Gaussian.Constants.imaginaryUnit))
    {curve : RationalCurve} (field : RationalCurve.Differential curve) {a b : Rational}
    (witness : RationalCurve.Differential.Counterexample field (parallelCoefficient offset rate) a b)
    {admitted : (metric offset rate).Admitted ⟨0, witness.parameter⟩}
    {data : Field.Differential (metric offset rate) ⟨0, witness.parameter⟩ admitted}
    (connection : Connection data) :
    connection.covariantDerivative ⟨(source.tangent witness.parameter).re, (source.tangent witness.parameter).im⟩
      ⟨witness.value.re, witness.value.im⟩ ⟨witness.tangent.re, witness.tangent.im⟩ ≠ ⟨0, 0⟩ := by
  rewrite [Line.segment_tangent, Gaussian.Basic.sub_zero]
  exact parallel_failure offset rate positive field witness connection

end Purelib.Geometry.Plane.Metric.Connection.Conformal.AffineSquare
