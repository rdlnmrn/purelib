module

public import Purelib.Curves.Superelliptic.Differentials.BranchCharts
public import Purelib.Geometry.Rational.Affine.Segment.Directions
import Purelib.Curves.Superelliptic.Differentials.Polynomial.Ceiling
import Purelib.Data.Gaussian.Norm.Reciprocal
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Polynomial.Dense.Gaussian.Derivative.Bounds

/-! # Stage-uniform primitive increments in an original higher-degree branch chart -/

namespace Purelib.Curves.Superelliptic.Curve.RowPolynomials.BranchPolynomial

open Purelib.Data
open Gaussian.Basic (Canonical)
open Gaussian.Norm.Basic (normSq normSq_mul normSq_nonneg)
open Rat.Fraction (Rational)
open Rat.Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Affine.Segment.ForwardDirection
  (coordinateLength coordinateLength_le_of_normSq_le)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial
open Dense.Gaussian
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Primitive.Certificate (DensePrimitive)
open Purelib.RootIsolation.Track
open Branches.Neighborhoods

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {coefficients : GaussianVector curve.differentialDimension}
  {neighborhoods : Branches.Neighborhoods curve} {index : Fin curve.polynomial.natDegree}
  {center : neighborhoods.Coordinate index 0 (neighborhoods.zero_inside index)}
  {rows : curve.RowPolynomials coefficients} {stage : Nat}

/-- Bound every center density using the original ambient, derivative margin and parameter box.

The same finite Horner coefficient ceiling works for every paid center
reading. Only the original higher-degree separation supplies the positive
denominator floor.
-/
public def valueCeiling (rows : curve.RowPolynomials coefficients) (neighborhoods : Branches.Neighborhoods curve)
    (higher : 1 < curve.polynomial.natDegree) (region : Box) : Rational :=
  normSq (sheets : Canonical) *
    (max 1 (rows.clearedHornerCeiling (neighborhoods.ambient higher) region).value *
      ((neighborhoods.separation higher).margin)⁻¹)

/-- The saved center reading obeys the original higher-degree ambient and derivative margin. -/
public theorem center_bounds (model : rows.BranchPolynomial center stage) (higher : 1 < curve.polynomial.natDegree) :
    (neighborhoods.ambient higher).Contains model.centerReading ∧
      (neighborhoods.separation higher).margin ≤ normSq model.denominator := by
  rw [neighborhoods.ambient_eq higher, model.denominator_eq, model.derivative_eq, model.centerReading_eq]
  cases neighborhoods with
  | mk positive roots preparation realization =>
    cases roots with
    | terminal _ degree => exact (Nat.ne_of_gt higher degree).elim
    | higher _ _ =>
      let inverse := realization.get index
      let targetInside := inverse.fibre.power_inside ⟨sheets, positive⟩ 0 inverse.fibre.powerBox_zero_inside
      let sample := Inverse.Neighborhood.Sample.ofCoordinate
        (neighborhood := inverse) (inside := targetInside) center.original stage
      exact ⟨inverse.state.refinesAmbient.contains sample.reading_inside, sample.reading_derivative_lower⟩

/-- The retained density polynomial's value is below the same stage-independent ceiling. -/
public theorem value_le (model : rows.BranchPolynomial center stage) (higher : 1 < curve.polynomial.natDegree)
    {region : Box} {point : Canonical} (inside : region.Contains point) :
    normSq (model.polynomial.eval point) ≤ valueCeiling rows neighborhoods higher region := by
  have fixed := center_bounds model higher
  have numerator : normSq (model.numerator.eval point) ≤
      max 1 (rows.clearedHornerCeiling (neighborhoods.ambient higher) region).value := by
    rw [model.numerator_eq]
    exact (Bounds.Box.normSq_eval_le_denseEvalNormMajorant _ inside).trans
      (rows.clearedNormMajorant_le (neighborhoods.ambient higher) region fixed.1 (Basic.le_refl _))
  have reciprocal := Gaussian.Norm.Reciprocal.normSq_le (neighborhoods.separation higher).margin_pos fixed.2
  rw [model.eval, normSq_mul, Algebra.Field.ExplicitField.div_eq_mul_inv, normSq_mul]
  exact Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.mul_le_mul_direct numerator reciprocal (normSq_nonneg _) ((normSq_nonneg _).trans numerator))
    (normSq_nonneg _)

/-- A fixed cap support pays the coordinate length of the original primitive chord at every center stage. -/
public def primitiveSpanCeiling (rows : curve.RowPolynomials coefficients)
    (neighborhoods : Branches.Neighborhoods curve) (higher : 1 < curve.polynomial.natDegree) (support : Box) :
    Rational :=
  1 + 2 * (2 * valueCeiling rows neighborhoods higher support * support.diagonalSq)

set_option cleanup.letToHave false in
/-- The original primitive chord on the support is uniformly bounded over all paid center stages.

The derivative identity of the supplied primitive retains its exact
center model, while the two endpoint memberships keep the segment
in the original support used for the coefficient bound.
-/
public theorem primitive_increment_length_le (model : rows.BranchPolynomial center stage)
    (higher : 1 < curve.polynomial.natDegree) {region support : Box}
    (primitive : DensePrimitive model.polynomial region) {first last : Canonical}
    (firstInside : support.Contains first) (lastInside : support.Contains last) :
    coordinateLength (primitive.value.eval last - primitive.value.eval first) ≤
      primitiveSpanCeiling rows neighborhoods higher support := by
  let ceiling := valueCeiling rows neighborhoods higher support
  have increment := Derivative.Bounds.eval_sub_eval_le_of_derivative_bound primitive.value
    firstInside lastInside ceiling (fun point inside => (congrArg normSq (primitive.derivative_eq point)).trans_le
      (model.value_le higher inside))
  have nonnegative : 0 ≤ ceiling := (normSq_nonneg _).trans (model.value_le higher firstInside)
  have scale := Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) nonnegative
  exact coordinateLength_le_of_normSq_le _
    (increment.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct
      (support.normSq_sub_le_diagonalSq lastInside firstInside) scale))

end Purelib.Curves.Superelliptic.Curve.RowPolynomials.BranchPolynomial
