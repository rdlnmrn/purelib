module

public import Purelib.Geometry.Space.Sphere.Stereographic.Primitive
public import Purelib.Geometry.Space.Sphere.Stereographic.Sector
public import Purelib.RationalFunctions.Ascending.Rational.Primitive
public import Purelib.Geometry.Plane.Point.Affine
import Purelib.RationalFunctions.Ascending.Rational.Derivative
import Purelib.Geometry.Plane.Point.Determinant
import Purelib.Geometry.Plane.Point.Vector
import Purelib.Polynomial.Ascending.Rational.Evaluation
import Purelib.Polynomial.Ascending.Rational.GaussianEvaluation
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Gaussian.Field
import Purelib.Tactic.Ring

/-!
# Exact nonsingular straight-homotopy transgression

For each original chart point, the actual straight contraction and the original
sphere density give a rational scale derivative. The retained original rational
primitive and its actual derivative certificate recover beta from their exact
endpoint increment. This is finite scalar and differential evidence, with the
original domains and secant identity. It is not a curved-region Stokes theorem
or an analytic integration interpretation.

The existing rational primitive certificate already retains every derivative
and coefficient-reading cache needed here. No second primitive or curved-cell
record is introduced. Actual disk/sector owners can supply their star-domain
law for the same contraction without a boundary-radius surjectivity premise.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Primitive.Homotopy

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point
open Purelib.Polynomial.Ascending.Rational
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Data.Gaussian.RationalEmbedding
open Purelib.RationalFunctions.Curve.RationalCurve
open Purelib.RationalFunctions.Curve.Canonical

/-- The original affine straight contraction from the chart center to the supplied original chart point. -/
@[expose] def contract (point : Point Rational) (scale : Rational) : Point Rational :=
  Affine.affineCombination (1 - scale) ⟨0, 0⟩ scale point

/-- The same affine contraction reads the supplied scale times each original coordinate. -/
theorem contract_readback (point : Point Rational) (scale : Rational) :
    contract point scale = ⟨scale * point.x, scale * point.y⟩ := by
  apply Point.ext <;> dsimp only [contract, Affine.affineCombination] <;> ring1

/-- The original affine contraction has the same point as the existing scalar action on that original vector.

This identifies their mathematical coordinate values. The affine operation
remains the actual contraction constructor; the equality is no claim of
execution reuse between the two different original operations.
-/
theorem contract_scale (point : Point Rational) (scale : Rational) :
    contract point scale = Point.Vector.scale scale point := contract_readback point scale

/-- The actual original closed sector retains every point of the same affine contraction on its supplied scale interval.

The original region index, point and membership witness are retained. Its
same original scalar-action law is transported through the exact affine
point equality, including the chart center and terminal point.
-/
theorem contract_in_sector (index : Quadrant) (point : Point Rational) (contains : Sector.Contains index point)
    (scale : Rational) (lower : 0 ≤ scale) (upper : scale ≤ 1) :
    Sector.Contains index (contract point scale) :=
  (contract_scale point scale).symm ▸ Sector.contains_scale index point contains scale lower upper

/-- The contraction begins at the actual nonsingular chart center. -/
theorem contract_zero (point : Point Rational) : contract point 0 = ⟨0, 0⟩ := by
  rewrite [contract_readback]
  apply Point.ext <;> ring1

/-- The contraction ends at every supplied original point without choosing a radius or a boundary preimage. -/
theorem contract_one (point : Point Rational) : contract point 1 = point := by
  rewrite [contract_readback]
  apply Point.ext <;> ring1

/-- Successive actual straight contractions multiply their same supplied rational scale parameters. -/
theorem contract_compose (point : Point Rational) (first second : Rational) :
    contract (contract point first) second = contract point (second * first) := by
  rewrite [contract_readback, contract_readback, contract_readback]
  apply Point.ext <;> ring1

/-- Scaling the same actual variation in the contraction scales its original oriented tangent determinant. -/
theorem determinant_contract (point variation : Point Rational) (scale : Rational) :
    Determinant.positionDeterminant point (contract variation scale) =
      scale * Determinant.positionDeterminant point variation := by
  rewrite [contract_readback variation scale]
  dsimp only [Determinant.positionDeterminant]
  ring1

/-- The retained original sphere denominator along the contraction uses the same original squared-radius reading. -/
theorem denominator_contract (point : Point Rational) (scale : Rational) :
    denominator.eval (Point.environment (contract point scale)) =
      1 + scale * scale * radiusSquared.eval (Point.environment point) := by
  rewrite [denominator_eval, contract_readback, radiusSquared_eval]
  ring1

/-- Construct the original rational primitive of scale times the same original sphere density.

The original squared-radius expression is read once before constructing the
actual numerator and denominator tables. Its denominator has constant term
one, so the chart center requires no zero-excluding winding path.
-/
@[expose] def candidate (point : Point Rational) : RationalPolynomial :=
  let radius := radiusSquared.eval (Point.environment point)
  ⟨⟨[0, 0, 2]⟩, ⟨[1, 0, radius]⟩⟩

/-- Read the original homotopy primitive numerator at the same supplied rational scale. -/
theorem candidate_numerator (point : Point Rational) (scale : Rational) :
    GaussianEvaluation.eval (candidate point).numerator (Gaussian.Cast.Path.ofCoordinate scale) =
      PolynomialEmbedding.coordinate (2 * scale * scale) := by
  change GaussianEvaluation.eval (⟨[0, 0, 2]⟩ : Basic.CoefficientPolynomial)
    (ComplexLog.scalar scale) = _
  rewrite [GaussianEvaluation.eval_scalar]
  apply Gaussian.Basic.ext
  · change 0 + scale * (0 + scale * (2 + scale * 0)) = 2 * scale * scale
    ring1
  · rfl

/-- The primitive's original denominator is the same original sphere denominator at the actual contracted point. -/
theorem candidate_denominator (point : Point Rational) (scale : Rational) :
    GaussianEvaluation.eval (candidate point).denominator (Gaussian.Cast.Path.ofCoordinate scale) =
      PolynomialEmbedding.coordinate (denominator.eval (Point.environment (contract point scale))) := by
  change GaussianEvaluation.eval (⟨[1, 0, radiusSquared.eval (Point.environment point)]⟩ : Basic.CoefficientPolynomial)
    (ComplexLog.scalar scale) = _
  rewrite [GaussianEvaluation.eval_scalar, denominator_contract]
  apply Gaussian.Basic.ext
  · change 1 + scale * (0 + scale * (radiusSquared.eval (Point.environment point) + scale * 0)) =
      1 + scale * scale * radiusSquared.eval (Point.environment point)
    ring1
  · rfl

/-- The actual homotopy primitive preserves its original nonzero denominator at every supplied rational scale. -/
theorem candidate_defined (point : Point Rational) (scale : Rational) :
    (candidate point).Defined (Gaussian.Cast.Path.ofCoordinate scale) := by
  dsimp only [RationalPolynomial.Defined]
  rewrite [candidate_denominator]
  intro zero
  have reading := congrArg Gaussian.Basic.re zero
  change denominator.eval (Point.environment (contract point scale)) = (0 : Rational) at reading
  exact (denominator_positive (contract point scale)).ne' reading

/-- The same original primitive reads its exact rational nonsingular value along the actual contraction. -/
theorem candidate_eval (point : Point Rational) (scale : Rational) :
    (candidate point).eval (Gaussian.Cast.Path.ofCoordinate scale) =
      PolynomialEmbedding.coordinate
        (2 * scale * scale / denominator.eval (Point.environment (contract point scale))) := by
  dsimp only [RationalPolynomial.eval]
  rewrite [candidate_numerator, candidate_denominator]
  exact (Gaussian.RationalEmbedding.coordinate_div _ _ (denominator_positive (contract point scale)).ne').symm

/-- The actual original numerator derivative reads four times the same retained scale. -/
theorem candidate_numerator_derivative (point : Point Rational) (scale : Rational) :
    GaussianEvaluation.eval (Derivative.derivative (candidate point).numerator)
      (Gaussian.Cast.Path.ofCoordinate scale) = PolynomialEmbedding.coordinate (4 * scale) := by
  have table : Derivative.derivative (⟨[0, 0, 2]⟩ : Basic.CoefficientPolynomial) = ⟨[0, 4]⟩ := by decide
  change GaussianEvaluation.eval (Derivative.derivative (⟨[0, 0, 2]⟩ : Basic.CoefficientPolynomial))
    (ComplexLog.scalar scale) = _
  rewrite [table, GaussianEvaluation.eval_scalar]
  apply Gaussian.Basic.ext
  · change 0 + scale * (4 + scale * 0) = 4 * scale
    ring1
  · rfl

/-- The original denominator derivative reads twice the scale times the same original squared-radius value. -/
theorem candidate_denominator_derivative (point : Point Rational) (scale : Rational) :
    GaussianEvaluation.eval (Derivative.derivative (candidate point).denominator)
      (Gaussian.Cast.Path.ofCoordinate scale) =
      PolynomialEmbedding.coordinate (2 * scale * radiusSquared.eval (Point.environment point)) := by
  change GaussianEvaluation.eval
    (Derivative.derivative (⟨[1, 0, radiusSquared.eval (Point.environment point)]⟩ : Basic.CoefficientPolynomial))
      (ComplexLog.scalar scale) = _
  rewrite [GaussianEvaluation.eval_scalar]
  apply Gaussian.Basic.ext
  · change (1 * 0) + scale * ((2 * radiusSquared.eval (Point.environment point)) + scale * 0) =
      2 * scale * radiusSquared.eval (Point.environment point)
    ring1
  · rfl

/-- The actual original quotient-rule derivative reads scale times the same original sphere density.

This relation is proved from the original coefficient derivatives and both
retained denominator readings. It does not define density from a primitive
or assign a curvature integral from a boundary winding.
-/
theorem candidate_derivative_eval (point : Point Rational) (scale : Rational) :
    (candidate point).derivative.eval (Gaussian.Cast.Path.ofCoordinate scale) =
      PolynomialEmbedding.coordinate (scale * density.eval (Point.environment (contract point scale))) := by
  rewrite [RationalPolynomial.derivative_eval]
  dsimp only [RationalPolynomial.derivativeEval]
  rewrite [candidate_numerator, candidate_denominator, candidate_numerator_derivative,
    candidate_denominator_derivative]
  have numerator :
      PolynomialEmbedding.coordinate (4 * scale) *
          PolynomialEmbedding.coordinate (denominator.eval (Point.environment (contract point scale))) -
        PolynomialEmbedding.coordinate (2 * scale * scale) *
          PolynomialEmbedding.coordinate (2 * scale * radiusSquared.eval (Point.environment point)) =
      PolynomialEmbedding.coordinate (4 * scale) := by
    apply Gaussian.Basic.ext
    · simp only [Gaussian.Basic.sub_re, Gaussian.Basic.mul_re, PolynomialEmbedding.coordinate]
      rewrite [denominator_contract]
      ring1
    · simp only [Gaussian.Basic.sub_im, Gaussian.Basic.mul_im, PolynomialEmbedding.coordinate]
      ring1
  rewrite [numerator, ← Gaussian.RationalEmbedding.coordinate_mul]
  have nonzero := Fraction.Field.mul_ne_zero_direct (denominator_positive (contract point scale)).ne'
    (denominator_positive (contract point scale)).ne'
  rewrite [← Gaussian.RationalEmbedding.coordinate_div _ _ nonzero]
  apply congrArg PolynomialEmbedding.coordinate
  have reading : density.eval (Point.environment (contract point scale)) =
      4 / (denominator.eval (Point.environment (contract point scale)) *
        denominator.eval (Point.environment (contract point scale))) := by
    rewrite [density_eval, denominator_eval]
    rfl
  rewrite [reading, Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- The actual homotopy coefficient differentiates to the original density times its ordered tangent determinant. -/
theorem derivative_pullback (point variation : Point Rational) (scale : Rational) :
    ((candidate point).derivative.eval (Gaussian.Cast.Path.ofCoordinate scale)).re *
        Determinant.positionDeterminant point variation =
      density.eval (Point.environment (contract point scale)) *
        Determinant.positionDeterminant point (contract variation scale) := by
  have actual := congrArg Gaussian.Basic.re (candidate_derivative_eval point scale)
  change ((candidate point).derivative.eval (Gaussian.Cast.Path.ofCoordinate scale)).re =
    scale * density.eval (Point.environment (contract point scale)) at actual
  calc
    _ = (scale * density.eval (Point.environment (contract point scale))) *
        Determinant.positionDeterminant point variation :=
      congrArg (fun value => value * Determinant.positionDeterminant point variation) actual
    _ = _ := by
      rewrite [determinant_contract point variation scale]
      ring1

/-- Cache the actual original rational derivative once and certify it using the existing primitive owner. -/
@[expose] def certificate (point : Point Rational) :
    RationalPolynomial.Primitive.Certificate (candidate point).derivative (candidate point) :=
  let original := candidate point
  let differentiated := original.derivative
  RationalPolynomial.Primitive.Certificate.ofDerivative original differentiated rfl

/-- The same original certificate's retained derivative cache reads the actual contracted density. -/
theorem certificate_derivative_eval (point : Point Rational) (scale : Rational) :
    (certificate point).computation.differentiated.eval (Gaussian.Cast.Path.ofCoordinate scale) =
      PolynomialEmbedding.coordinate (scale * density.eval (Point.environment (contract point scale))) := by
  rewrite [(certificate point).computation.differentiated_eq]
  exact candidate_derivative_eval point scale

/-- The checked original secant diagonal has the same actual contracted-density reading on its original domain. -/
theorem kernel_diagonal (point : Point Rational) (scale : Rational) :
    (candidate point).kernel (Gaussian.Cast.Path.ofCoordinate scale) (Gaussian.Cast.Path.ofCoordinate scale) =
      PolynomialEmbedding.coordinate (scale * density.eval (Point.environment (contract point scale))) :=
  ((certificate point).kernel_diagonal _
    ((candidate point).derivative_defined _ (candidate_defined point scale)) (candidate_defined point scale)).trans
      (candidate_derivative_eval point scale)

/-- Both original ordered scale endpoints satisfy the actual finite secant increment identity. -/
theorem increment_factor (point : Point Rational) (start finish : Rational) :
    (candidate point).increment (Gaussian.Cast.Path.ofCoordinate start) (Gaussian.Cast.Path.ofCoordinate finish) =
      (Gaussian.Cast.Path.ofCoordinate finish - Gaussian.Cast.Path.ofCoordinate start) *
        (candidate point).kernel (Gaussian.Cast.Path.ofCoordinate finish) (Gaussian.Cast.Path.ofCoordinate start) :=
  (candidate point).increment_factor _ _ (candidate_defined point start) (candidate_defined point finish)

/-- The actual primitive vanishes at the contracted center. -/
theorem candidate_eval_zero (point : Point Rational) : (candidate point).eval 0 = 0 := by
  have reading := candidate_eval point 0
  change (candidate point).eval 0 = _ at reading
  rewrite [Fraction.Field.mul_zero_direct, Fraction.Field.zero_div_direct] at reading
  exact reading

/-- The actual primitive's outer endpoint retains the original chart denominator at that same original point. -/
theorem candidate_eval_one (point : Point Rational) :
    (candidate point).eval 1 = PolynomialEmbedding.coordinate (2 / denominator.eval (Point.environment point)) := by
  have reading := candidate_eval point 1
  change (candidate point).eval 1 = _ at reading
  rewrite [contract_one, Fraction.Field.mul_one_direct, Fraction.Field.mul_one_direct] at reading
  exact reading

/-- The original rational primitive's exact center-to-point increment is the original nonsingular beta coefficient. -/
theorem increment (point : Point Rational) :
    (candidate point).increment 0 1 =
      PolynomialEmbedding.coordinate (2 / denominator.eval (Point.environment point)) := by
  dsimp only [RationalPolynomial.increment]
  rewrite [candidate_eval_zero, candidate_eval_one, Gaussian.Basic.sub_zero]
  rfl

/-- On the actual unit circle the same original homotopy increment is exactly one. -/
theorem increment_unit (point : Point Rational) (unit : point.x * point.x + point.y * point.y = 1) :
    (candidate point).increment 0 1 = 1 := by
  have reading : denominator.eval (Point.environment point) = (2 : Rational) := by
    rewrite [denominator_eval]
    calc
      _ = 1 + (point.x * point.x + point.y * point.y) := by ring1
      _ = 2 := by rewrite [unit]; decide
  rewrite [increment, reading]
  decide

/-- Supplied original unit-base circle preparations have that same exact increment at every actual curve point. -/
theorem increment_circle {base : Gaussian.Basic.Canonical} {start stop : Rational}
    (prepared : Turning.Prepared (Circle.circle base) start stop)
    (unit : base.normSq = 1) (time : Rational) :
    (candidate ⟨(prepared.position 1 time).re, (prepared.position 1 time).im⟩).increment 0 1 = 1 :=
  increment_unit _ ((Circle.normSq_circle_point base time).trans unit)

/-- The retained original beta reading is the actual homotopy increment times the original directed determinant. -/
theorem value_transgression (point tangent : Point Rational) : Primitive.value point tangent =
    ((candidate point).increment 0 1).re * (point.x * tangent.y - point.y * tangent.x) := by
  rewrite [Primitive.value_readback, increment, denominator_eval]
  change -(2 * point.y / (1 + point.x * point.x + point.y * point.y)) * tangent.x +
    (2 * point.x / (1 + point.x * point.x + point.y * point.y)) * tangent.y =
    (2 / (1 + point.x * point.x + point.y * point.y)) * (point.x * tangent.y - point.y * tangent.x)
  rewrite [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
    Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- The original beta contracts to zero on every actual radial tangent, including the nonsingular center. -/
theorem value_radial (point : Point Rational) (scale : Rational) :
    Primitive.value (contract point scale) point = 0 := by
  rewrite [Primitive.value_readback, contract_readback]
  rewrite [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
  ring1

end Purelib.Geometry.Space.Sphere.Stereographic.Primitive.Homotopy
