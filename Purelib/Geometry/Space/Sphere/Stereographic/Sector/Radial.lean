module

import Purelib.Polynomial.Ascending.Rational.Integral.Bounds
import Purelib.Data.Rat.Bounds.Square

public import Purelib.Polynomial.Multivariate.Rational.Integral.Iteration

public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Boundaries.Preparation
public import Purelib.Geometry.Space.Sphere.Stereographic.Primitive.Homotopy
public import Purelib.RationalFunctions.Curve.Scale
public import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
public import Purelib.LinearAlgebra.Coordinates2.Matrix
import Purelib.RationalFunctions.Ascending.Rational.Derivative
import Purelib.Geometry.Plane.Point.Determinant
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-!
# Actual radial-sector partials and density pullback

The same supplied original arc preparation supplies its point and retained
quotient-rule tangent. The affine radial curve and scaled original arc prove
both genuine partial readbacks. Their ordered Jacobian pulls the original
sphere density back to the actual homotopy-primitive derivative times the
original turning kernel. The original sector domain remains independent of
any boundary-radius inverse.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.Radial

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Rational.Plane
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.RationalFunctions.Curve.RationalCurve
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)

variable {boundaries : Boundaries} {index : Quadrant}

/-- Read the actual original arc point from the same supplied preparation at its original parameter. -/
@[expose] def arcPoint (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (time : Rational) : Point Rational :=
  let original := prepared.position 1 time
  ⟨original.re, original.im⟩

/-- Read the actual original arc tangent from the same preparation's retained differential cache. -/
@[expose] def arcTangent (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (time : Rational) : Point Rational :=
  let original := prepared.tangent 1 time
  ⟨original.re, original.im⟩

/-- The original prepared point is precisely the same stored boundary coefficient-bank point. -/
theorem arcPoint_eq (prepared : Turning.Prepared (boundaries.curve index 1) 0 1) (time : Rational) :
    arcPoint prepared time = boundaries.point index 1 time := rfl

/-- Contract the same original arc point through the actual original affine homotopy. -/
@[expose] def parameterize (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (scale time : Rational) : Point Rational := Primitive.Homotopy.contract (arcPoint prepared time) scale

/-- The actual radial parameterization reads scale times the same original arc coordinates. -/
theorem parameterize_readback (prepared : Turning.Prepared (boundaries.curve index 1) 0 1) (scale time : Rational) :
    parameterize prepared scale time = Point.Vector.scale scale (arcPoint prepared time) :=
  Primitive.Homotopy.contract_scale _ _

/-- The original radial parameterization stays in its closed sector on the unit parameter square. -/
theorem parameterize_contains (prepared : Turning.Prepared (boundaries.curve index 1) 0 1) (scale time : Rational)
    (scaleLower : 0 ≤ scale) (scaleUpper : scale ≤ 1) (timeLower : 0 ≤ time) (timeUpper : time ≤ 1) :
    Contains index (parameterize prepared scale time) := by
  apply Primitive.Homotopy.contract_in_sector index _ _ scale scaleLower scaleUpper
  rewrite [arcPoint_eq]
  exact boundaries.arc_contains index time timeLower timeUpper

/-- The actual radial coordinate curve retains its original arc point as its endpoint. -/
@[expose] def radialCurve (prepared : Turning.Prepared (boundaries.curve index 1) 0 1) (time : Rational) :
    Purelib.RationalFunctions.Curve.RationalCurve :=
  let original := prepared.position 1 time
  Line.segment 0 ⟨original.re, original.im⟩

/-- The actual angular coordinate curve scales the same original stored arc numerator and retains its denominator. -/
@[expose] def angularCurve (_prepared : Turning.Prepared (boundaries.curve index 1) 0 1) (scale : Rational) :
    Purelib.RationalFunctions.Curve.RationalCurve :=
  (boundaries.curve index 1).scale (Gaussian.Cast.Path.ofCoordinate scale)

/-- The actual radial curve reads the same original two-parameter contraction. -/
theorem radialCurve_point (prepared : Turning.Prepared (boundaries.curve index 1) 0 1) (scale time : Rational) :
    (⟨((radialCurve prepared time).point scale).re,
      ((radialCurve prepared time).point scale).im⟩ : Point Rational) = parameterize prepared scale time := by
  dsimp only [radialCurve, parameterize]
  rewrite [Line.segment_point, Primitive.Homotopy.contract_readback]
  apply Point.ext <;> dsimp only [arcPoint] <;>
    simp only [Gaussian.Basic.zero_re, Gaussian.Basic.zero_im] <;> ring1

/-- The actual constant-scaled original arc reads that same original two-parameter contraction. -/
theorem angularCurve_point (prepared : Turning.Prepared (boundaries.curve index 1) 0 1) (scale time : Rational) :
    (⟨((angularCurve prepared scale).point time).re,
      ((angularCurve prepared scale).point time).im⟩ : Point Rational) = parameterize prepared scale time := by
  dsimp only [angularCurve, parameterize]
  rewrite [scale_point, Primitive.Homotopy.contract_readback]
  apply Point.ext <;> dsimp only [arcPoint, Turning.Prepared.position] <;>
    simp only [Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Cast.Path.ofCoordinate] <;> ring1

/-- The radial partial reads the same original arc point. -/
@[expose] def scalePartial (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (time : Rational) : Point Rational := arcPoint prepared time

/-- The angular partial reads scale times the same original retained arc tangent. -/
@[expose] def timePartial (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (scale time : Rational) : Point Rational := Point.Vector.scale scale (arcTangent prepared time)

/-- The original affine-curve derivative cache proves the actual radial partial readback. -/
theorem scalePartial_readback (prepared : Turning.Prepared (boundaries.curve index 1) 0 1) (time scale : Rational)
    (radial : Differential (radialCurve prepared time)) :
    (⟨(radial.tangent scale).re, (radial.tangent scale).im⟩ : Point Rational) = scalePartial prepared time := by
  have tangent := Line.segment_tangent 0
    ⟨(prepared.position 1 time).re, (prepared.position 1 time).im⟩ radial scale
  apply Eq.trans (congrArg (fun value : Canonical =>
    (⟨value.re, value.im⟩ : Point Rational)) tangent)
  dsimp only [scalePartial, arcPoint]
  rewrite [Gaussian.Basic.sub_zero]
  rfl

/-- The original scaled-curve derivative cache proves the actual angular partial from the same supplied arc tangent. -/
theorem timePartial_readback (prepared : Turning.Prepared (boundaries.curve index 1) 0 1) (scale time : Rational)
    (angular : Differential (angularCurve prepared scale)) :
    (⟨(angular.tangent time).re, (angular.tangent time).im⟩ : Point Rational) = timePartial prepared scale time := by
  have tangent := prepared.differential.tangent_scale
    (Gaussian.Cast.Path.ofCoordinate scale) angular time
  apply Eq.trans (congrArg (fun value : Canonical =>
    (⟨value.re, value.im⟩ : Point Rational)) tangent)
  apply Point.ext <;> dsimp only [timePartial, Point.Vector.scale, arcTangent, Turning.Prepared.tangent] <;>
    simp only [Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Cast.Path.ofCoordinate] <;> ring1

/-- Read the actual ordered Jacobian columns from the same original point and retained arc tangent. -/
@[expose] def jacobian (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (scale time : Rational) : Matrix Rational :=
  let point := scalePartial prepared time
  let tangent := timePartial prepared scale time
  ⟨point.x, tangent.x, point.y, tangent.y⟩

/-- Both actual curve-family derivative caches read the same ordered original radial-sector Jacobian. -/
theorem jacobian_readback (prepared : Turning.Prepared (boundaries.curve index 1) 0 1) (scale time : Rational)
    (radial : Differential (radialCurve prepared time)) (angular : Differential (angularCurve prepared scale)) :
    jacobian prepared scale time =
      ⟨(radial.tangent scale).re, (angular.tangent time).re,
        (radial.tangent scale).im, (angular.tangent time).im⟩ := by
  have first := scalePartial_readback prepared time scale radial
  have second := timePartial_readback prepared scale time angular
  dsimp only [jacobian]
  rewrite [← first, ← second]
  rfl

/-- The actual ordered Jacobian determinant retains scale times the same original arc tangent determinant. -/
theorem jacobian_determinant (prepared : Turning.Prepared (boundaries.curve index 1) 0 1) (scale time : Rational) :
    (jacobian prepared scale time).determinant =
      scale * Determinant.positionDeterminant (arcPoint prepared time) (arcTangent prepared time) := by
  dsimp only [jacobian, Matrix.determinant, scalePartial, timePartial, Point.Vector.scale,
    Determinant.positionDeterminant]
  ring1

/-- The original arc point has unit radius at every actual rational parameter. -/
theorem arc_radius (prepared : Turning.Prepared (boundaries.curve index 1) 0 1) (time : Rational) :
    (arcPoint prepared time).x * (arcPoint prepared time).x +
      (arcPoint prepared time).y * (arcPoint prepared time).y = 1 := by
  rewrite [arcPoint_eq]
  have actual := boundaries.arc_radius index time
  rewrite [radiusSquared_eval] at actual
  exact actual

/-- The original unit-arc determinant is its genuine turning differential. -/
theorem arc_determinant (prepared : Turning.Prepared (boundaries.curve index 1) 0 1) (time : Rational) :
    Determinant.positionDeterminant (arcPoint prepared time) (arcTangent prepared time) =
      Turn.Differential.eta (prepared.position 1 time) (prepared.tangent 1 time) := by
  have radius := arc_radius prepared time
  have norm : (prepared.position 1 time).norm = 1 := by
    change (arcPoint prepared time).x * (arcPoint prepared time).x +
      1 * (arcPoint prepared time).y * (arcPoint prepared time).y = 1
    rewrite [Fraction.Field.one_mul]
    exact radius
  dsimp only [Turn.Differential.eta]
  rewrite [norm, Fraction.Field.div_eq_mul_inv_direct]
  have inverseOne : (1 : Rational)⁻¹ = 1 := by decide
  rewrite [inverseOne, Fraction.Field.mul_one_direct]
  dsimp only [Determinant.positionDeterminant, arcPoint, arcTangent]
  ring1

/-- The same supplied original arc differential reads the actual circle kernel at its same parameter. -/
theorem arc_eta (prepared : Turning.Prepared (boundaries.curve index 1) 0 1) (time : Rational) :
    Turn.Differential.eta (prepared.position 1 time) (prepared.tangent 1 time) = 2 / (1 + time ^ 2) := by
  have fromEquation (curve : Purelib.RationalFunctions.Curve.RationalCurve)
      (same : curve = Circle.circle (base index))
      (original : Turning.Prepared curve 0 1) :
      Turn.Differential.eta (original.position 1 time) (original.tangent 1 time) = 2 / (1 + time ^ 2) := by
    cases same
    exact Circle.turning_pullback _ (Boundaries.base_nonzero index) original.differential time
  exact fromEquation _ (boundaries.arc_curve index) prepared

/-- The genuine ordered Jacobian is scale times the same original circle-kernel reading. -/
theorem jacobian_kernel (prepared : Turning.Prepared (boundaries.curve index 1) 0 1) (scale time : Rational) :
    (jacobian prepared scale time).determinant = scale * (2 / (1 + time ^ 2)) := by
  rewrite [jacobian_determinant, arc_determinant, arc_eta]
  rfl

/-- The genuine radial Jacobian is positive away from the contracted center in its original scale direction. -/
theorem jacobian_positive (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (scale time : Rational) (positive : 0 < scale) : 0 < (jacobian prepared scale time).determinant := by
  rewrite [jacobian_kernel]
  apply Fraction.Order.Arithmetic.mul_pos_direct positive
  apply Fraction.Order.Field.div_pos_direct (by decide)
  exact Fraction.Order.Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide)
    (Fraction.Order.Arithmetic.sq_nonneg_direct time)

/-- At the actual contracted center the genuine radial Jacobian vanishes. -/
theorem jacobian_zero (prepared : Turning.Prepared (boundaries.curve index 1) 0 1) (time : Rational) :
    (jacobian prepared 0 time).determinant = 0 := by
  rewrite [jacobian_kernel, Fraction.Field.zero_mul_direct]
  rfl

/-- The actual retained density varies with scale and reads the same unit-arc radial expression. -/
theorem density_readback (prepared : Turning.Prepared (boundaries.curve index 1) 0 1) (scale time : Rational) :
    density.eval (Point.environment (parameterize prepared scale time)) =
      4 / ((1 + scale * scale) * (1 + scale * scale)) := by
  have radius := arc_radius prepared time
  have reading := Primitive.Homotopy.denominator_contract (arcPoint prepared time) scale
  rewrite [radiusSquared_eval, radius] at reading
  rewrite [Fraction.Field.mul_one_direct] at reading
  have denominatorReading := denominator_eval (parameterize prepared scale time)
  change denominator.eval (Point.environment (parameterize prepared scale time)) = _ at reading
  rewrite [density_eval, ← denominatorReading, reading]
  rfl

/-- The original homotopy primitive at the same retained original arc point. -/
@[expose] def candidate (prepared : Turning.Prepared (boundaries.curve index 1) 0 1) (time : Rational) :
    RationalPolynomial := Primitive.Homotopy.candidate (arcPoint prepared time)

/-- Adopt an original primitive certificate for this exact candidate and its supplied original integrand. -/
abbrev Reduction (prepared : Turning.Prepared (boundaries.curve index 1) 0 1) (time : Rational)
    (integrand : RationalPolynomial) := RationalPolynomial.Primitive.Certificate integrand (candidate prepared time)

namespace Reduction

/-- Construct the original derivative certificate once at the same retained original arc point. -/
@[expose] def ofHomotopy (prepared : Turning.Prepared (boundaries.curve index 1) 0 1) (time : Rational) :
    Reduction prepared time (candidate prepared time).derivative :=
  Primitive.Homotopy.certificate (arcPoint prepared time)

/-- The supplied original certificate identifies its actual integrand with the original density/Jacobian pullback.

Both actual curve-family derivative readbacks determine the ordered Jacobian.
The supplied primitive certificate supplies the scale derivative on its
original denominator domain, without an integration interpretation.
-/
theorem density_pullback {prepared : Turning.Prepared (boundaries.curve index 1) 0 1} {time : Rational}
    {integrand : RationalPolynomial} (reduction : Reduction prepared time integrand) (scale : Rational)
    (defined : integrand.Defined (Gaussian.Cast.Path.ofCoordinate scale)) :
    density.eval (Point.environment (parameterize prepared scale time)) *
        (jacobian prepared scale time).determinant =
      (integrand.eval (Gaussian.Cast.Path.ofCoordinate scale)).re *
        Determinant.positionDeterminant (arcPoint prepared time) (arcTangent prepared time) := by
  have actual := Primitive.Homotopy.derivative_pullback (arcPoint prepared time) (arcTangent prepared time) scale
  have sound := reduction.sound (Gaussian.Cast.Path.ofCoordinate scale) defined
    (Primitive.Homotopy.candidate_defined (arcPoint prepared time) scale)
  have derivative := (candidate prepared time).derivative_eval (Gaussian.Cast.Path.ofCoordinate scale)
  have reading := congrArg Gaussian.Basic.re (derivative.trans sound)
  change ((Primitive.Homotopy.candidate (arcPoint prepared time)).derivative.eval
    (Gaussian.Cast.Path.ofCoordinate scale)).re = _ at reading
  rewrite [reading] at actual
  rewrite [Primitive.Homotopy.determinant_contract] at actual
  rewrite [jacobian_determinant]
  exact actual.symm

/-- The supplied original certificate's checked secant diagonal is the same scale integrand on its domain. -/
theorem kernel_diagonal {prepared : Turning.Prepared (boundaries.curve index 1) 0 1} {time : Rational}
    {integrand : RationalPolynomial} (reduction : Reduction prepared time integrand) (scale : Rational)
    (defined : integrand.Defined (Gaussian.Cast.Path.ofCoordinate scale)) :
    (candidate prepared time).kernel (Gaussian.Cast.Path.ofCoordinate scale) (Gaussian.Cast.Path.ofCoordinate scale) =
      integrand.eval (Gaussian.Cast.Path.ofCoordinate scale) :=
  RationalPolynomial.Primitive.Certificate.kernel_diagonal reduction _ defined
    (Primitive.Homotopy.candidate_defined (arcPoint prepared time) scale)

end Reduction

/-- The actual homotopy primitive satisfies the finite secant identity at both supplied scale endpoints. -/
theorem increment_factor (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (start finish time : Rational) :
    (candidate prepared time).increment (Gaussian.Cast.Path.ofCoordinate start)
      (Gaussian.Cast.Path.ofCoordinate finish) =
      (Gaussian.Cast.Path.ofCoordinate finish - Gaussian.Cast.Path.ofCoordinate start) *
        (candidate prepared time).kernel (Gaussian.Cast.Path.ofCoordinate finish)
          (Gaussian.Cast.Path.ofCoordinate start) :=
  Primitive.Homotopy.increment_factor (arcPoint prepared time) start finish

/-- The original scale primitive's exact center-to-unit-arc endpoint increment is one. -/
theorem increment (prepared : Turning.Prepared (boundaries.curve index 1) 0 1) (time : Rational) :
    (candidate prepared time).increment 0 1 = 1 :=
  Primitive.Homotopy.increment_unit _ (arc_radius prepared time)

/-- The exact scale transgression recovers the actual retained outer turning differential. -/
theorem outer_transgression (prepared : Turning.Prepared (boundaries.curve index 1) 0 1) (time : Rational) :
    ((candidate prepared time).increment 0 1).re *
        Determinant.positionDeterminant (arcPoint prepared time) (arcTangent prepared time) =
      Turn.Differential.eta (prepared.position 1 time) (prepared.tangent 1 time) := by
  rewrite [increment]
  change (1 : Rational) * _ = _
  rewrite [Fraction.Field.one_mul]
  exact arc_determinant prepared time

/-- The actual outer sphere primitive reads the same original circle-kernel expression. -/
theorem outer_kernel (prepared : Turning.Prepared (boundaries.curve index 1) 0 1) (time : Rational) :
    Primitive.value (arcPoint prepared time) (arcTangent prepared time) =
      (Circle.kernel.eval (Gaussian.Cast.Path.ofCoordinate time)).re := by
  rewrite [Primitive.value_unit _ _ (arc_radius prepared time)]
  have determinant := (arc_determinant prepared time).trans (arc_eta prepared time)
  rewrite [Circle.kernel_eval]
  change (arcPoint prepared time).x * (arcTangent prepared time).y -
    (arcPoint prepared time).y * (arcTangent prepared time).x = 2 / (1 + time ^ 2)
  dsimp only [Determinant.positionDeterminant] at determinant
  calc
    _ = _ := by ring1
    _ = _ := determinant

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.Radial

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.Radial.Reduction

open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Quadrant Point)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Plane
open Purelib.RationalFunctions.Curve.RationalCurve
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Bounds
open Purelib.Polynomial.Ascending.Rational
open Purelib.Polynomial.Ascending.Rational.Basic (CoefficientPolynomial)
open Purelib.Polynomial.Multivariate (Sparse)

/-- The true radial density controls the original horizontal polynomial integral against the circle kernel.

The supplied certificate and quotient/Taylor tables retain the same radial
primitive at the actual prepared arc point. Its denominator is genuinely at
least one, and its endpoint increment and signed determinant determine the
target internally. The residual concerns the true density and formal ordered
Jacobian on the unit square. This is a fibre FTC estimate, not a two-dimensional
integral or a whole-surface Stokes interpretation.
-/
theorem compare_horizontal_integral {boundaries : Boundaries} {index : Quadrant}
    (prepared : Turning.Prepared (boundaries.curve index 1) 0 1) (time : Rational)
    (timeLower : 0 ≤ time) (timeUpper : time ≤ 1)
    (reduction : Reduction prepared time (candidate prepared time).derivative)
    (numeratorTable denominatorTable numeratorDerivative denominatorDerivative : DensePolynomial Rational)
    (numeratorOriginal : numeratorTable = Dense.toDense (candidate prepared time).numerator)
    (denominatorOriginal : denominatorTable = Dense.toDense (candidate prepared time).denominator)
    (numeratorDerivativeOriginal : numeratorDerivative = Dense.Derivative.derivative numeratorTable)
    (denominatorDerivativeOriginal : denominatorDerivative = Dense.Derivative.derivative denominatorTable)
    (interval : Rat.Interval.Bounds) (lowerOriginal : interval.lower = 0) (upperOriginal : interval.upper = 1)
    (values : Quotient.Values numeratorTable denominatorTable numeratorDerivative denominatorDerivative interval)
    (polynomial : Sparse Rational 2) (bound : Rational)
    (coefficientBound : ∀ scale ordinate, 0 ≤ scale → scale ≤ 1 → 0 ≤ ordinate → ordinate ≤ 1 →
      (density.eval (Point.environment (parameterize prepared scale ordinate)) *
          (jacobian prepared scale ordinate).determinant - polynomial.eval (Point.environment ⟨scale, ordinate⟩)) ^ 2 ≤
        bound) :
    (Evaluation.scalarEval time (Sparse.integrateHorizontal 0 1 polynomial) -
      (Circle.kernel.eval (Gaussian.Cast.Path.ofCoordinate time)).re) ^ 2 ≤ 2 * bound := by
  have denominatorReading (scale : Rational) : denominatorTable.eval scale = 1 + scale * scale := by
    have original := Primitive.Homotopy.candidate_denominator (arcPoint prepared time) scale
    have scalar := congrArg Gaussian.Basic.Canonical.re original
    change (GaussianEvaluation.eval (candidate prepared time).denominator
      (Gaussian.RationalEmbedding.ComplexLog.scalar scale)).re = _ at scalar
    rewrite [GaussianEvaluation.eval_scalar] at scalar
    change Evaluation.scalarEval scale (candidate prepared time).denominator = _ at scalar
    rewrite [denominatorOriginal, Dense.eval, scalar, Primitive.Homotopy.denominator_contract,
      radiusSquared_eval, arc_radius, Fraction.Field.mul_one_direct]
    rfl
  have lower (scale : Rational) (_inside : interval.Contains scale) :
      (1 : Rational) ≤ denominatorTable.eval scale ^ 2 := by
    rewrite [denominatorReading]
    have one : (1 : Rational) ≤ 1 + scale * scale :=
      (show (1 : Rational) = 1 + 0 by ring1).trans_le
        (Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl 1)
          ((Arithmetic.sq_nonneg_direct scale).trans_eq (by ring1)))
    exact (show (1 : Rational) = 1 * 1 by ring1).trans_le
      ((Arithmetic.mul_le_mul_direct one one (by decide : (0 : Rational) ≤ 1)
        ((by decide : (0 : Rational) ≤ 1).trans one)).trans_eq (by ring1))
  have candidateDefined (scale : Rational) (_inside : interval.Contains scale) :
      (candidate prepared time).Defined (Gaussian.Cast.Path.ofCoordinate scale) :=
    Primitive.Homotopy.candidate_defined (arcPoint prepared time) scale
  have integrandDefined (scale : Rational) (inside : interval.Contains scale) :
      (candidate prepared time).derivative.Defined (Gaussian.Cast.Path.ofCoordinate scale) :=
    (candidate prepared time).derivative_defined _ (candidateDefined scale inside)
  have sourceBound (scale : Rational) (inside : interval.Contains scale) :
      (Determinant.positionDeterminant (arcPoint prepared time) (arcTangent prepared time) *
          ((candidate prepared time).derivative.eval (Gaussian.Cast.Path.ofCoordinate scale)).re -
        Evaluation.scalarEval scale (Sparse.horizontal time polynomial)) ^ 2 ≤ bound := by
    have scalar := congrArg Gaussian.Basic.Canonical.re (Sparse.horizontal_eval time scale polynomial)
    change (GaussianEvaluation.eval (Sparse.horizontal time polynomial)
      (Gaussian.RationalEmbedding.ComplexLog.scalar scale)).re = _ at scalar
    rewrite [GaussianEvaluation.eval_scalar] at scalar
    change Evaluation.scalarEval scale (Sparse.horizontal time polynomial) =
      polynomial.eval (Point.environment ⟨scale, time⟩) at scalar
    have scaleLower : 0 ≤ scale := lowerOriginal ▸ inside.1
    have scaleUpper : scale ≤ 1 := upperOriginal ▸ inside.2
    have actual := reduction.density_pullback scale (integrandDefined scale inside)
    have same : Determinant.positionDeterminant (arcPoint prepared time) (arcTangent prepared time) *
        ((candidate prepared time).derivative.eval (Gaussian.Cast.Path.ofCoordinate scale)).re =
      density.eval (Point.environment (parameterize prepared scale time)) *
        (jacobian prepared scale time).determinant :=
      (Fraction.mul_comm _ _).trans actual.symm
    rewrite [scalar, same]
    exact coefficientBound scale time scaleLower scaleUpper timeLower timeUpper
  have firstInside : interval.Contains 0 := by
    constructor
    · exact lowerOriginal ▸ Fraction.Order.Basic.le_refl (0 : Rational)
    · exact upperOriginal.symm ▸ (by decide : (0 : Rational) ≤ 1)
  have lastInside : interval.Contains 1 := by
    constructor
    · exact lowerOriginal.symm ▸ (by decide : (0 : Rational) ≤ 1)
    · exact upperOriginal ▸ Fraction.Order.Basic.le_refl (1 : Rational)
  have estimate := reduction.compare_polynomial_integral
    numeratorTable denominatorTable numeratorDerivative denominatorDerivative
    numeratorOriginal denominatorOriginal numeratorDerivativeOriginal denominatorDerivativeOriginal
    interval values 1 (by decide) lower candidateDefined integrandDefined
    (Sparse.horizontal time polynomial)
    (Determinant.positionDeterminant (arcPoint prepared time) (arcTangent prepared time)) bound
    sourceBound firstInside lastInside
  have target : Determinant.positionDeterminant (arcPoint prepared time) (arcTangent prepared time) *
      ((candidate prepared time).increment (Gaussian.Cast.Path.ofCoordinate 0)
        (Gaussian.Cast.Path.ofCoordinate 1)).re =
      (Circle.kernel.eval (Gaussian.Cast.Path.ofCoordinate time)).re := by
    change Determinant.positionDeterminant _ _ * ((candidate prepared time).increment 0 1).re = _
    rewrite [increment, Circle.kernel_eval]
    change Determinant.positionDeterminant _ _ * 1 = 2 / (1 + time ^ 2)
    rewrite [Fraction.Field.mul_one_direct]
    exact (arc_determinant prepared time).trans (arc_eta prepared time)
  have horizontal := congrArg Gaussian.Basic.Canonical.re
    (Sparse.integrateHorizontal_eval_integral 0 1 time polynomial)
  change (GaussianEvaluation.eval (Sparse.integrateHorizontal 0 1 polynomial)
    (Gaussian.RationalEmbedding.ComplexLog.scalar time)).re = _ at horizontal
  rewrite [GaussianEvaluation.eval_scalar] at horizontal
  change Evaluation.scalarEval time (Sparse.integrateHorizontal 0 1 polynomial) = _ at horizontal
  change Evaluation.scalarEval time (Sparse.integrateHorizontal 0 1 polynomial) =
    (Integral.definiteIntegral (Sparse.horizontal time polynomial) (Gaussian.Cast.Path.ofCoordinate 0)
      (Gaussian.Cast.Path.ofCoordinate 1)).re at horizontal
  rewrite [target, ← horizontal] at estimate
  exact (show (Evaluation.scalarEval time (Sparse.integrateHorizontal 0 1 polynomial) -
      (Circle.kernel.eval (Gaussian.Cast.Path.ofCoordinate time)).re) ^ 2 =
    ((Circle.kernel.eval (Gaussian.Cast.Path.ofCoordinate time)).re -
      Evaluation.scalarEval time (Sparse.integrateHorizontal 0 1 polynomial)) ^ 2 by ring1).trans_le
    (estimate.trans_eq (by ring1))

/-- True radial and outer coefficient residuals control the original double polynomial moment.

The same supplied primitive certificates and quotient/Taylor families give
the actual horizontal fibre estimate. The original exact iterated-moment
identity then turns the original double moment into the integral of that
horizontal table. The bound is eight times the density residual plus four
times the outer coefficient residual. No Stokes, period or Euler relation
is supplied, and neither finite polynomial integral is defined from a turn.
-/
theorem compare_rectangle_integral {boundaries : Boundaries} {index : Quadrant}
    (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (reductions : ∀ time, Reduction prepared time (candidate prepared time).derivative)
    (numeratorTable denominatorTable numeratorDerivative denominatorDerivative : Rational → DensePolynomial Rational)
    (numeratorOriginal : ∀ time, numeratorTable time = Dense.toDense (candidate prepared time).numerator)
    (denominatorOriginal : ∀ time, denominatorTable time = Dense.toDense (candidate prepared time).denominator)
    (numeratorDerivativeOriginal : ∀ time,
      numeratorDerivative time = Dense.Derivative.derivative (numeratorTable time))
    (denominatorDerivativeOriginal : ∀ time,
      denominatorDerivative time = Dense.Derivative.derivative (denominatorTable time))
    (interval : Rat.Interval.Bounds) (lowerOriginal : interval.lower = 0) (upperOriginal : interval.upper = 1)
    (values : ∀ time, Quotient.Values (numeratorTable time) (denominatorTable time)
      (numeratorDerivative time) (denominatorDerivative time) interval)
    (polynomial : Sparse Rational 2) (outer : CoefficientPolynomial) (densityError outerError : Rational)
    (densityResidual : ∀ scale time, 0 ≤ scale → scale ≤ 1 → 0 ≤ time → time ≤ 1 →
      (density.eval (Point.environment (parameterize prepared scale time)) *
          (jacobian prepared scale time).determinant - polynomial.eval (Point.environment ⟨scale, time⟩)) ^ 2 ≤
        densityError)
    (outerResidual : ∀ time, 0 ≤ time → time ≤ 1 →
      ((Circle.kernel.eval (Gaussian.Cast.Path.ofCoordinate time)).re - Evaluation.scalarEval time outer) ^ 2 ≤
        outerError) :
    (Sparse.rectangleIntegral Box.unit polynomial -
      (Integral.definiteIntegral outer (Gaussian.Cast.Path.ofCoordinate 0)
        (Gaussian.Cast.Path.ofCoordinate 1)).re) ^ 2 ≤ 8 * densityError + 4 * outerError := by
  let horizontal := Sparse.integrateHorizontal 0 1 polynomial
  have rowBound (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      (Evaluation.scalarEval time horizontal - Evaluation.scalarEval time outer) ^ 2 ≤
        4 * densityError + 2 * outerError := by
    have fibre := compare_horizontal_integral prepared time lower upper (reductions time)
      (numeratorTable time) (denominatorTable time) (numeratorDerivative time) (denominatorDerivative time)
      (numeratorOriginal time) (denominatorOriginal time) (numeratorDerivativeOriginal time)
      (denominatorDerivativeOriginal time) interval lowerOriginal upperOriginal (values time)
      polynomial densityError densityResidual
    let kernel := (Circle.kernel.eval (Gaussian.Cast.Path.ofCoordinate time)).re
    have first : (Evaluation.scalarEval time horizontal - kernel) ^ 2 ≤ 2 * densityError := fibre
    have last : (kernel - Evaluation.scalarEval time outer) ^ 2 ≤ outerError := outerResidual time lower upper
    have pair := Rat.Bounds.Square.add_sq_le_two
      (Evaluation.scalarEval time horizontal - kernel) (kernel - Evaluation.scalarEval time outer)
    have combined := pair.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_direct first last) (by decide : (0 : Rational) ≤ 2))
    exact (show (Evaluation.scalarEval time horizontal - Evaluation.scalarEval time outer) ^ 2 =
      ((Evaluation.scalarEval time horizontal - kernel) +
        (kernel - Evaluation.scalarEval time outer)) ^ 2 by ring1).trans_le (combined.trans_eq (by ring1))
  have estimate := Integral.difference_definiteIntegral_sq_le horizontal outer 0 1 (by decide)
    (4 * densityError + 2 * outerError) rowBound
  have iteration := Sparse.integrateHorizontal_integral Box.unit polynomial
  change Integral.definiteIntegral horizontal (Gaussian.Cast.Path.ofCoordinate 0)
      (Gaussian.Cast.Path.ofCoordinate 1) =
    (⟨Sparse.rectangleIntegral Box.unit polynomial, 0⟩ : Gaussian.Basic.Canonical) at iteration
  have actualMoment := congrArg Gaussian.Basic.Canonical.re iteration
  change (Integral.definiteIntegral horizontal ⟨0, 0⟩ ⟨1, 0⟩).re =
    Sparse.rectangleIntegral Box.unit polynomial at actualMoment
  rewrite [actualMoment] at estimate
  exact estimate.trans_eq (by ring1)

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.Radial.Reduction

end
