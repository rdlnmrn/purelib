module

public import Purelib.Geometry.Surfaces.Implicit.Jet.Transversal
public import Purelib.Geometry.Surfaces.Implicit.Curvature
import Purelib.Geometry.Surfaces.Implicit.Jet
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # The rational curvature density of an implicit transversal -/

namespace Purelib.Geometry.Surfaces.Implicit.Transversal

open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.LinearAlgebra.Coordinates3 (Matrix3)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

/-- The root-free quarter-period slice uses the induced metric of the corrected spatial directions.

The Gaussian scalar reads the gradient and Hessian of the original implicit
equation. The area weight reads the determinant of the same tangent chart.
-/
public def periodDensity (gradient transversal first second : Vector3 Rational)
    (ambient : Matrix3 Rational) (time : Rational) : Rational :=
  gaussian gradient ambient *
    QuarterPeriod.densityKernel (gram gradient transversal first second).determinant time

/-- The area kernel reads the exact positive Gram form of the same corrected tangents. -/
public theorem periodDensity_chart (gradient transversal first second : Vector3 Rational)
    (ambient : Matrix3 Rational) (time : Rational) (frame : Vector3.determinant first second transversal ≠ 0) :
    periodDensity gradient transversal first second ambient time =
      gaussian gradient ambient *
        QuarterPeriod.densityKernel (chart gradient transversal first second frame).form.determinant time := by
  unfold periodDensity
  rw [chart_form]

/-- Clearing the transversal square in the Gram determinant leaves the frame square and gradient quadrance. -/
private theorem gram_determinant_mul (gradient transversal first second : Vector3 Rational)
    (regular : gradient.dot transversal ≠ 0) :
    (gram gradient transversal first second).determinant * (gradient.dot transversal) ^ 2 =
      (Vector3.determinant first second transversal) ^ 2 * gradient.quadrance := by
  rw [gram_determinant _ _ _ _ regular]
  let pivot := gradient.dot transversal
  let volume := Vector3.determinant first second transversal
  change (volume / pivot) ^ 2 * gradient.quadrance * pivot ^ 2 = _
  calc
    _ = ((volume / pivot) * pivot) ^ 2 * gradient.quadrance := by ring1
    _ = _ := by rw [Fraction.Field.div_mul_cancel_of_ne _ _ regular]

/-- The denominator obtained by clearing the original transversal's squared derivative. -/
public def periodDenominator (gradient transversal first second : Vector3 Rational)
    (time : Rational) : Rational :=
  gradient.quadrance * ((gradient.dot transversal) ^ 2 * (1 - time) ^ 2 +
    (Vector3.determinant first second transversal) ^ 2 * gradient.quadrance * time ^ 2)

/-- The compact denominator reads the same gradient quadrance, pivot and frame factors. -/
public theorem periodDenominator_def (gradient transversal first second : Vector3 Rational)
    (time : Rational) :
    periodDenominator gradient transversal first second time =
      gradient.quadrance * ((gradient.dot transversal) ^ 2 * (1 - time) ^ 2 +
        (Vector3.determinant first second transversal) ^ 2 * gradient.quadrance * time ^ 2) :=
  (rfl)

/-- The compact denominator uses the same quarter-period norm as the induced tangent chart. -/
private theorem denominator_factor (gradient transversal first second : Vector3 Rational)
    (time : Rational) (regular : gradient.dot transversal ≠ 0) :
    periodDenominator gradient transversal first second time =
      gradient.quadrance * ((gradient.dot transversal) ^ 2 *
        QuarterPeriod.norm (gram gradient transversal first second).determinant time) := by
  unfold periodDenominator QuarterPeriod.norm
  rw [← gram_determinant_mul _ _ _ _ regular]
  ring1

/-- The original gradient has positive quadrance when its transversal derivative is nonzero. -/
private theorem quadrance_pos (gradient transversal : Vector3 Rational)
    (regular : gradient.dot transversal ≠ 0) : 0 < gradient.quadrance :=
  Vector3.Rational.quadrance_pos gradient (fun zero =>
    regular (by rw [zero]; exact Vector3.dot_zero_left transversal))

/-- The arbitrary-frame period denominator is strictly positive at every rational auxiliary time. -/
public theorem periodDenominator_pos (gradient transversal first second : Vector3 Rational)
    (time : Rational) (regular : gradient.dot transversal ≠ 0)
    (frame : Vector3.determinant first second transversal ≠ 0) :
    0 < periodDenominator gradient transversal first second time := by
  have area := (gram_positive gradient transversal first second frame).2
  rw [denominator_factor _ _ _ _ _ regular]
  exact Fraction.Order.Arithmetic.mul_pos_direct (quadrance_pos gradient transversal regular)
    (Fraction.Order.Arithmetic.mul_pos_direct (Fraction.Order.Arithmetic.exact_rational_sq_pos regular)
      (QuarterPeriod.norm_pos area time))

/-- The root-free density is a single rational quotient formed from the original jet and frame.

The numerator uses the original Hessian adjugate paired with the gradient
and the squared frame volume. The denominator uses the original squared
transversal derivative, gradient quadrance and quarter-period time.
-/
public theorem periodDensity_eq_quotient (gradient transversal first second : Vector3 Rational)
    (ambient : Matrix3 Rational) (time : Rational)
    (regular : gradient.dot transversal ≠ 0) (frame : Vector3.determinant first second transversal ≠ 0) :
    periodDensity gradient transversal first second ambient time =
      (Graph.pairing ambient.adjugate gradient gradient *
        (Vector3.determinant first second transversal) ^ 2) /
          periodDenominator gradient transversal first second time := by
  let pivot := gradient.dot transversal
  let volume := Vector3.determinant first second transversal
  let quadrance := gradient.quadrance
  let area := (gram gradient transversal first second).determinant
  let norm := QuarterPeriod.norm area time
  let cofactor := Graph.pairing ambient.adjugate gradient gradient
  have areaPos := (gram_positive gradient transversal first second frame).2
  have normPos : 0 < norm := QuarterPeriod.norm_pos areaPos time
  have quadrancePos := quadrance_pos gradient transversal regular
  have denominatorPos := periodDenominator_pos gradient transversal first second time regular frame
  unfold periodDensity
  rw [gaussian_eq_adjugate]
  change cofactor / quadrance ^ 2 * (area * norm⁻¹) =
    cofactor * volume ^ 2 / periodDenominator gradient transversal first second time
  rw [← Fraction.Field.div_eq_mul_inv_direct area norm, Fraction.Field.div_mul_div_direct]
  apply Fraction.Field.div_eq_div_of_cross_mul
    (Fraction.Field.mul_ne_zero_direct (Fraction.Field.pow_ne_zero_direct _ quadrancePos.ne' 2) normPos.ne')
    denominatorPos.ne'
  rw [denominator_factor _ _ _ _ _ regular]
  calc
    _ = cofactor * quadrance * norm * (area * pivot ^ 2) := by
      change cofactor * area * (quadrance * (pivot ^ 2 * norm)) = _
      ring1
    _ = _ := by
      change cofactor * quadrance * norm * (area * pivot ^ 2) =
        cofactor * volume ^ 2 * (quadrance ^ 2 * norm)
      rw [gram_determinant_mul _ _ _ _ regular]
      ring1

/-- Retain the original cofactor and frame factors before reading several auxiliary times. -/
public def preparePeriodDensity (gradient transversal first second : Vector3 Rational) (ambient : Matrix3 Rational)
    (regular : gradient.dot transversal ≠ 0) (frame : Vector3.determinant first second transversal ≠ 0) :
    { reading : Rational → Rational // ∀ time, reading time = periodDensity gradient transversal first second
        ambient time } :=
  let quadrance := gradient.quadrance
  let pivotSq := (gradient.dot transversal) ^ 2
  let volumeSq := (Vector3.determinant first second transversal) ^ 2
  let numerator := Graph.pairing ambient.adjugate gradient gradient * volumeSq
  let areaFactor := volumeSq * quadrance
  ⟨(fun time => numerator / (quadrance * (pivotSq * (1 - time) ^ 2 + areaFactor * time ^ 2))),
    fun time => by rw [periodDensity_eq_quotient _ _ _ _ _ _ regular frame]; rfl⟩

end Purelib.Geometry.Surfaces.Implicit.Transversal
