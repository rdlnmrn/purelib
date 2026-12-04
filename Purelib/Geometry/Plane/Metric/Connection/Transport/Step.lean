module
public import Purelib.Geometry.Plane.Metric.Connection.Frame
public import Purelib.RationalFunctions.Multivariate.SquareRoot
public import Purelib.Geometry.Plane.Metric.Connection.Scaled
public import Purelib.Geometry.Plane.Point.RationalMap.OneForm
import Purelib.RationalFunctions.Multivariate.Composition
import Purelib.RationalFunctions.Multivariate.Restriction
import Purelib.Data.Gaussian.Cast

public import Purelib.Geometry.Plane.Metric.Connection.Conformal.Square
public import Purelib.Geometry.Plane.Point.RationalMap.Curve
public import Purelib.Geometry.Plane.Point.RationalMap.Curve.Composition
public import Purelib.RationalFunctions.Curve.Canonical.Circle.Differential
public import Purelib.RationalFunctions.Curve.Canonical.Circle.Quadratic
public import Purelib.RationalFunctions.Curve.Turning.Map
import Purelib.RationalFunctions.Curve.Turning.Map.Differential
public import Purelib.RationalFunctions.Curve.Product
import Purelib.RationalFunctions.Ascending.Rational.Basic
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.Polynomial.Multivariate.Evaluation
public import Purelib.Polynomial.Dense.Gaussian.Linear.Affine
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Bounds.Square
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Rational frozen-connection rotation steps

The original unit-circle curve is precomposed with the actual frozen angular
coefficient and time displacement. Its supplied quotient differential gives
the genuine connection defect. A rational metric-scale normalizer and the
original curve product recover physical square-conformal metric vectors.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Transport.Step

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian.Linear
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Point.RationalMap.Horizontal (ExpressionTables)
open Conformal
open Purelib.Algebra.Quadratic (Pair)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Geometry.Plane.Metric renaming Gram → GramForm

/-- The frozen connection's actual polynomial half-angle parameter about the supplied initial time. -/
@[expose] def parameter (frozen start : Rational) : DensePolynomial Canonical :=
  Affine.affineCoordinate ⟨-frozen / 2, 0⟩ ⟨start, 0⟩

/-- The original parameter polynomial reads its same rational frozen coefficient and time displacement. -/
theorem parameter_eval (frozen start time : Rational) :
    (parameter frozen start).eval (Gaussian.Cast.Path.ofCoordinate time) =
      Gaussian.Cast.Path.ofCoordinate (-frozen * (time - start) / 2) := by
  rewrite [parameter, Affine.affineCoordinate_eval]
  apply Gaussian.Basic.ext <;>
    simp only [Gaussian.Cast.Path.ofCoordinate, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im,
      Gaussian.Basic.sub_re, Gaussian.Basic.sub_im] <;>
    simp only [Fraction.Field.div_eq_mul_inv_direct] <;> ring1

/-- The formal derivative of the original parameter polynomial is its same frozen half-slope. -/
theorem parameter_derivative (frozen start time : Rational) :
    (Gaussian.Derivative.derivative (parameter frozen start)).eval (Gaussian.Cast.Path.ofCoordinate time) =
      (⟨-frozen / 2, 0⟩ : Canonical) := by
  change (Derivative.derivative (Affine.affineCoordinate _ _)).eval _ = _
  dsimp only [Affine.affineCoordinate, Gaussian.Constants.gaussianConstant]
  have constant : (Derivative.derivative (DensePolynomial.constant (⟨-frozen / 2, 0⟩ : Canonical))).eval
      (Gaussian.Cast.Path.ofCoordinate time) = 0 := by
    rewrite [Derivative.eval_derivative]
    change 0 * _ + 0 = 0
    ring1
  rewrite [Derivative.eval_derivative_mul, constant, DensePolynomial.eval_constant]
  have translated : (Derivative.derivative
      (Gaussian.Linear.Translated.translatedCoordinate (⟨start, 0⟩ : Canonical))).eval
        (Gaussian.Cast.Path.ofCoordinate time) = 1 := by
    rewrite [Derivative.eval_derivative]
    dsimp only [Gaussian.Linear.Translated.translatedCoordinate, Derivative.evalDerivativeCoeffs,
      List.foldl, Derivative.evalDerivativeStep]
    ring1
  rewrite [translated]
  ring1

/-- Construct the original rational rotation curve by genuine polynomial precomposition of the same circle. -/
@[expose] def rotation (frozen start : Rational) : RationalCurve :=
  (Circle.circle 1).precompose (parameter frozen start)

/-- Every frozen rotation retains the actual nonzero circle denominator at every rational time. -/
theorem rotation_defined (frozen start time : Rational) : (rotation frozen start).denominatorAt time ≠ 0 :=
  (Circle.circle 1).denominatorAt_precompose_ne _ _ _ (parameter_eval frozen start time)
    (Circle.circle_denominator_ne _ _)

/-- The original Gaussian rotation retains its exact real half-angle denominator at every rational time. -/
theorem rotation_denominator (frozen start time : Rational) :
    (rotation frozen start).denominatorAt time =
      (⟨(-frozen * (time - start) / 2) ^ 2 + 1, 0⟩ : Canonical) :=
  ((Circle.circle 1).denominatorAt_precompose (parameter frozen start) time _
    (parameter_eval frozen start time)).trans (Circle.circle_denominatorAt 1 _)

/-- The actual frozen rotation point reads that same original unit-circle point. -/
theorem rotation_point (frozen start time : Rational) :
    (rotation frozen start).point time = (Circle.circle 1).point (-frozen * (time - start) / 2) :=
  (Circle.circle 1).point_precompose _ _ _ (parameter_eval frozen start time)

/-- The constructed rotation has its exact initial identity value. -/
theorem rotation_initial (frozen start : Rational) : (rotation frozen start).point start = 1 := by
  rewrite [rotation_point, show -frozen * (start - start) / 2 = 0 by
    simp only [Fraction.Field.div_eq_mul_inv_direct]; ring1]
  rewrite [RationalCurve.point, Circle.circle_numeratorAt, Circle.circle_denominatorAt]
  decide

/-- The same frozen rotation preserves the exact Gaussian quadrance at every original time. -/
theorem rotation_normSq (frozen start time : Rational) : ((rotation frozen start).point time).normSq = 1 := by
  rewrite [rotation_point, Circle.normSq_circle_point, Canonical.normSq_one]
  rfl

/-- The actual retained frozen-rotation quotient differential has its genuine rational angular generator. -/
theorem rotation_tangent (circleDifferential : (Circle.circle 1).Differential) (frozen start : Rational)
    (differential : (rotation frozen start).Differential) (time : Rational) :
    differential.tangent time =
      (⟨0, -frozen / ((-frozen * (time - start) / 2) ^ 2 + 1)⟩ : Canonical) *
        (rotation frozen start).point time := by
  have reading := circleDifferential.tangent_precompose (parameter frozen start) differential time _
    (parameter_eval frozen start time) (Circle.circle_denominator_ne _ _)
  calc differential.tangent time = _ := reading
       _ = _ := ?_
  rewrite [Circle.tangent_generator, parameter_derivative, rotation_point]
  generalize point_eq : (Circle.circle 1).point (-frozen * (time - start) / 2) = position
  have half : 2 * (2 : Rational)⁻¹ = 1 := by decide
  apply Gaussian.Basic.ext <;>
    simp only [Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Fraction.Field.div_eq_mul_inv_direct]
  · calc
      _ = frozen * (((-frozen * (time - start) * (2 : Rational)⁻¹) ^ 2 + 1)⁻¹) *
          position.im * (2 * (2 : Rational)⁻¹) := by ring1
      _ = _ := by rewrite [half]; ring1
  · calc
      _ = -frozen * (((-frozen * (time - start) * (2 : Rational)⁻¹) ^ 2 + 1)⁻¹) *
          position.re * (2 * (2 : Rational)⁻¹) := by ring1
      _ = _ := by rewrite [half]; ring1

/-- The actual normalized connection defect is the difference between the varying and frozen rational generators. -/
theorem rotation_defect (circleDifferential : (Circle.circle 1).Differential) (frozen start : Rational)
    (differential : (rotation frozen start).Differential) (time coefficient : Rational) :
    differential.tangent time + (⟨0, coefficient⟩ : Canonical) * (rotation frozen start).point time =
      (⟨0, coefficient - frozen / ((-frozen * (time - start) / 2) ^ 2 + 1)⟩ : Canonical) *
        (rotation frozen start).point time := by
  rewrite [rotation_tangent circleDifferential]
  apply Gaussian.Basic.ext <;>
    simp only [Gaussian.Basic.add_re, Gaussian.Basic.add_im,
      Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Fraction.Field.div_eq_mul_inv_direct] <;> ring1

/-- The actual scalar defect is controlled by variation and the explicit rational-circle freezing error. -/
theorem generator_error_le (frozen coefficient halfAngle bound : Rational)
    (variationBound : (coefficient - frozen) ^ 2 ≤ bound) :
    (coefficient - frozen / (halfAngle ^ 2 + 1)) ^ 2 ≤
      2 * (bound + frozen ^ 2 * halfAngle ^ 4) := by
  have denominatorPositive : 0 < halfAngle ^ 2 + 1 :=
    Arithmetic.add_pos_of_nonneg_of_pos_direct
      (Arithmetic.sq_nonneg_direct _) (by decide)
  have oneLe : 1 ≤ halfAngle ^ 2 + 1 := by
    have order := Arithmetic.add_le_add_direct
      (Arithmetic.sq_nonneg_direct halfAngle)
      (show (1 : Rational) ≤ 1 from Fraction.Order.Basic.le_refl _)
    exact order
  have denominatorSquare : 1 ≤ (halfAngle ^ 2 + 1) * (halfAngle ^ 2 + 1) := by
    have order := Arithmetic.mul_le_mul_direct oneLe oneLe (by decide : (0 : Rational) ≤ 1)
      denominatorPositive.le
    simpa only [Fraction.Field.one_mul] using order
  have positiveSquare := Arithmetic.mul_pos_direct denominatorPositive denominatorPositive
  have errorNonnegative : 0 ≤ frozen ^ 2 * halfAngle ^ 4 :=
    Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct _)
      ((Arithmetic.pow_nonneg_direct
        (Arithmetic.sq_nonneg_direct halfAngle) 2).trans_eq (by ring1))
  have quotientBound := Fraction.Order.Field.divide_le_self errorNonnegative denominatorSquare
  have decomposition : coefficient - frozen / (halfAngle ^ 2 + 1) =
      (coefficient - frozen) + frozen * halfAngle ^ 2 / (halfAngle ^ 2 + 1) := by
    apply Fraction.Field.mul_right_cancel_of_ne denominatorPositive.ne'
    calc
      _ = coefficient * (halfAngle ^ 2 + 1) - frozen := by
        rewrite [_root_.sub_mul, Fraction.Field.div_mul_cancel_of_ne _ _ denominatorPositive.ne']
        rfl
      _ = (coefficient - frozen) * (halfAngle ^ 2 + 1) + frozen * halfAngle ^ 2 := by ring1
      _ = _ := by
        rewrite [_root_.add_mul, Fraction.Field.div_mul_cancel_of_ne _ _ denominatorPositive.ne']
        rfl
  rewrite [decomposition]
  apply (Bounds.Square.sq_add_le_two _ _).trans
  apply Arithmetic.mul_le_mul_of_nonneg_left_direct _ (by decide : (0 : Rational) ≤ 2)
  apply Arithmetic.add_le_add_direct variationBound
  calc
    _ = (frozen ^ 2 * halfAngle ^ 4) / ((halfAngle ^ 2 + 1) * (halfAngle ^ 2 + 1)) := by
      simp only [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_mul_direct]
      ring1
    _ ≤ _ := quotientBound

/-- The original rational metric normalizer is restricted only after composing with the retained physical path. -/
@[expose] def normalizerMap (scale : RationalFunction 2) (map : RationalMap) (initial : Rational) : RationalMap :=
  ⟨(RationalFunction.div (RationalFunction.constant initial) scale).compose (Point.environment map),
    RationalFunction.constant 0⟩

/-- Original image-coordinate readbacks transport the same retained outer denominator witness. -/
private theorem composition_domain (coefficient : RationalFunction 2) (map : RationalMap) (point : Point Rational)
    (defined : coefficient.Defined (Point.environment (map.eval point))) :
    coefficient.Defined (fun index => (Point.environment map index).eval (Point.environment point)) :=
  RationalFunction.defined_congr coefficient _ _ (map.coordinate_eval point) defined

/-- The original scalar composition reads its outer coefficient at the same actual map image. -/
private theorem composition_reading (coefficient : RationalFunction 2) (map : RationalMap) (point : Point Rational)
    (mapDefined : map.Defined point) (defined : coefficient.Defined (Point.environment (map.eval point))) :
    (coefficient.compose (Point.environment map)).eval (Point.environment point) =
      coefficient.eval (Point.environment (map.eval point)) := by
  rewrite [RationalFunction.eval_compose _ _ _ (map.coordinate_defined point mapDefined)
    (composition_domain coefficient map point defined)]
  exact RationalFunction.eval_congr coefficient _ _ (fun index => (map.coordinate_eval point index).symm)

/-- The genuine scalar quotient chain rule contracts the two original map-coordinate derivatives. -/
private theorem composition_partial (coefficient : RationalFunction 2) (map : RationalMap) (point : Point Rational)
    (mapDefined : map.Defined point) (defined : coefficient.Defined (Point.environment (map.eval point))) :
    ((coefficient.compose (Point.environment map)).derivative 0).eval (Point.environment point) =
      (coefficient.derivative 0).eval (Point.environment (map.eval point)) *
        (map.x.derivative 0).eval (Point.environment point) +
      (coefficient.derivative 1).eval (Point.environment (map.eval point)) *
        (map.y.derivative 0).eval (Point.environment point) := by
  rewrite [RationalFunction.derivative_eval_compose _ _ _ (map.coordinate_defined point mapDefined)
    (composition_domain coefficient map point defined) 0]
  rewrite [RationalFunction.eval_congr (coefficient.derivative 0) _ _
      (fun index => (map.coordinate_eval point index).symm),
    RationalFunction.eval_congr (coefficient.derivative 1) _ _
      (fun index => (map.coordinate_eval point index).symm)]
  rfl

/-- The original path and positive metric-scale domains certify the actual retained normalizer map. -/
theorem normalizer_defined (scale : RationalFunction 2) (map : RationalMap) (initial : Rational)
    (point : Point Rational) (mapDefined : map.Defined point)
    (_defined : scale.Defined (Point.environment (map.eval point)))
    (nonzero : scale.eval (Point.environment (map.eval point)) ≠ 0) :
    (normalizerMap scale map initial).Defined point := by
  constructor
  · exact RationalFunction.defined_compose _ _ _ (map.coordinate_defined point mapDefined)
      (composition_domain _ map point (RationalFunction.defined_div _ _ _
        (RationalFunction.defined_constant _ _) nonzero))
  · exact RationalFunction.defined_constant _ _

/-- The same original normalizer map reads the actual initial-to-current metric-scale ratio. -/
theorem normalizer_eval (scale : RationalFunction 2) (map : RationalMap) (initial : Rational)
    (point : Point Rational) (mapDefined : map.Defined point)
    (defined : scale.Defined (Point.environment (map.eval point)))
    (nonzero : scale.eval (Point.environment (map.eval point)) ≠ 0) :
    (normalizerMap scale map initial).eval point =
      ⟨initial / scale.eval (Point.environment (map.eval point)), 0⟩ := by
  apply Point.ext
  · change ((RationalFunction.div (RationalFunction.constant initial) scale).compose _).eval _ = _
    rewrite [composition_reading _ map point mapDefined (RationalFunction.defined_div _ _ _
      (RationalFunction.defined_constant _ _) nonzero), RationalFunction.eval_div _ _ _
      defined nonzero, RationalFunction.eval_constant]
    rfl
  · exact RationalFunction.eval_constant _ _

/-- The supplied original horizontal quotient tangent reads its actual two coordinate derivatives. -/
private theorem horizontal_tangent {map : RationalMap} (path : RationalMap.Horizontal map 0)
    (differential : path.curve.Differential) (time : Rational) (defined : map.Defined ⟨time, 0⟩) :
    differential.tangent time =
      ⟨(map.x.derivative 0).eval (Point.environment (⟨time, 0⟩ : Point Rational)),
        (map.y.derivative 0).eval (Point.environment (⟨time, 0⟩ : Point Rational))⟩ := by
  have reading := path.tangent_of_partials differential (RationalMap.FirstDerivatives.ofMap map)
    (RationalMap.FirstDerivatives.ofMap_equations map) time defined
  rewrite [RationalMap.FirstDerivatives.ofMap_get, RationalMap.FirstDerivatives.ofMap_get] at reading
  exact reading

/-- The actual normalizer quotient tangent is derived from the retained physical path tangent and metric partials.

Both horizontal banks and both original differentials remain inputs. The
quotient and composition rules produce the scale derivative; no derivative
of a pointwise identity or prescribed connection equation is assumed.
-/
theorem normalizer_tangent {scale : RationalFunction 2} {map : RationalMap}
    (path : RationalMap.Horizontal map 0) (source : path.curve.Differential) (initial : Rational)
    (normalizer : RationalMap.Horizontal (normalizerMap scale map initial) 0)
    (differential : normalizer.curve.Differential) (time : Rational) (mapDefined : map.Defined ⟨time, 0⟩)
    (defined : scale.Defined (Point.environment (map.eval ⟨time, 0⟩)))
    (nonzero : scale.eval (Point.environment (map.eval ⟨time, 0⟩)) ≠ 0) :
    differential.tangent time =
      ⟨-(initial * Square.variation scale (map.eval ⟨time, 0⟩)
          ⟨(source.tangent time).re, (source.tangent time).im⟩) /
        (scale.eval (Point.environment (map.eval ⟨time, 0⟩)) *
          scale.eval (Point.environment (map.eval ⟨time, 0⟩))), 0⟩ := by
  rewrite [horizontal_tangent normalizer differential time
    (normalizer_defined scale map initial _ mapDefined defined nonzero)]
  apply Gaussian.Basic.ext
  · change (((RationalFunction.div (RationalFunction.constant initial) scale).compose _).derivative 0).eval _ = _
    rewrite [composition_partial _ map _ mapDefined (RationalFunction.defined_div _ _ _
      (RationalFunction.defined_constant _ _) nonzero),
      RationalFunction.derivative_eval_div _ _ _ _ (RationalFunction.defined_constant _ _) defined nonzero,
      RationalFunction.derivative_eval_div _ _ _ _ (RationalFunction.defined_constant _ _) defined nonzero,
      RationalFunction.derivative_eval_constant, RationalFunction.derivative_eval_constant,
      RationalFunction.eval_constant, horizontal_tangent path source time mapDefined]
    dsimp only [Square.variation]
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  · exact RationalFunction.derivative_eval_constant _ _ _

/-- The actual normalized connection coefficient pulled through the same original rational path map. -/
@[expose] def angularMap (scale : RationalFunction 2) (map : RationalMap) : RationalFunction 2 :=
  let first := (scale.derivative 0).compose (Point.environment map)
  let second := (scale.derivative 1).compose (Point.environment map)
  let numerator := RationalFunction.sub (RationalFunction.mul first (map.y.derivative 0))
    (RationalFunction.mul second (map.x.derivative 0))
  RationalFunction.div numerator (scale.compose (Point.environment map))

/-- Original source and image domains certify the same constructed scalar composition. -/
private theorem composed_defined (coefficient : RationalFunction 2) (map : RationalMap) (point : Point Rational)
    (mapDefined : map.Defined point) (defined : coefficient.Defined (Point.environment (map.eval point))) :
    (coefficient.compose (Point.environment map)).Defined (Point.environment point) :=
  RationalFunction.defined_compose _ _ _ (map.coordinate_defined point mapDefined)
    (composition_domain coefficient map point defined)

/-- Actual original map and metric domains certify the normalized connection coefficient's retained quotient. -/
theorem angularMap_defined (scale : RationalFunction 2) (map : RationalMap) (point : Point Rational)
    (mapDefined : map.Defined point) (defined : scale.Defined (Point.environment (map.eval point)))
    (nonzero : scale.eval (Point.environment (map.eval point)) ≠ 0) :
    (angularMap scale map).Defined (Point.environment point) := by
  apply RationalFunction.defined_div
  · apply RationalFunction.defined_sub
    · exact RationalFunction.defined_mul _ _ _
        (composed_defined _ map point mapDefined (RationalFunction.defined_derivative _ _ _ defined))
        (RationalFunction.defined_derivative _ _ _ mapDefined.2)
    · exact RationalFunction.defined_mul _ _ _
        (composed_defined _ map point mapDefined (RationalFunction.defined_derivative _ _ _ defined))
        (RationalFunction.defined_derivative _ _ _ mapDefined.1)
  · rewrite [composition_reading scale map point mapDefined defined]
    exact nonzero

/-- The same original rational coefficient reads the actual normalized connection on the supplied physical tangent. -/
theorem angularMap_eval (scale : RationalFunction 2) {map : RationalMap}
    (path : RationalMap.Horizontal map 0) (source : path.curve.Differential) (time : Rational)
    (mapDefined : map.Defined ⟨time, 0⟩)
    (defined : scale.Defined (Point.environment (map.eval ⟨time, 0⟩)))
    (nonzero : scale.eval (Point.environment (map.eval ⟨time, 0⟩)) ≠ 0) :
    (angularMap scale map).eval (Point.environment (⟨time, 0⟩ : Point Rational)) =
      Square.curveAngular scale source time := by
  have leftDefined := RationalFunction.defined_mul _ _ _
    (composed_defined (scale.derivative 0) map ⟨time, 0⟩ mapDefined
      (RationalFunction.defined_derivative _ _ _ defined))
    (RationalFunction.defined_derivative 0 _ _ mapDefined.2)
  have rightDefined := RationalFunction.defined_mul _ _ _
    (composed_defined (scale.derivative 1) map ⟨time, 0⟩ mapDefined
      (RationalFunction.defined_derivative _ _ _ defined))
    (RationalFunction.defined_derivative 0 _ _ mapDefined.1)
  rewrite [angularMap, RationalFunction.eval_div _ _ _
    (composed_defined scale map _ mapDefined defined)
    (by rewrite [composition_reading scale map _ mapDefined defined]; exact nonzero)]
  rewrite [RationalFunction.eval_sub _ _ _ leftDefined rightDefined,
    RationalFunction.eval_mul, RationalFunction.eval_mul,
    composition_reading _ map _ mapDefined (RationalFunction.defined_derivative 0 _ _ defined),
    composition_reading _ map _ mapDefined (RationalFunction.defined_derivative 1 _ _ defined),
    composition_reading scale map _ mapDefined defined]
  dsimp only [Square.curveAngular, Square.angular]
  rewrite [path.point time mapDefined, horizontal_tangent path source time mapDefined]
  rfl

/-- Restrict the original normalized connection quotient to its same actual time-coordinate line. -/
@[expose] def angularExpression (scale : RationalFunction 2) (map : RationalMap) :
    Purelib.RationalFunctions.Ascending.Rational.Basic.RationalPolynomial :=
  (angularMap scale map).horizontal 0

/-- The original restricted expression is defined on the same actual path and metric domains. -/
theorem angularExpression_defined (scale : RationalFunction 2) (map : RationalMap) (time : Rational)
    (mapDefined : map.Defined ⟨time, 0⟩)
    (defined : scale.Defined (Point.environment (map.eval ⟨time, 0⟩)))
    (nonzero : scale.eval (Point.environment (map.eval ⟨time, 0⟩)) ≠ 0) :
    (angularExpression scale map).Defined (Gaussian.Cast.Path.ofCoordinate time) :=
  ((angularMap scale map).horizontal_defined 0 time).mpr
    (angularMap_defined scale map _ mapDefined defined nonzero)

/-- An adopted original quotient cache reads the actual physical curve's derived angular coefficient. -/
theorem angularExpression_eval (scale : RationalFunction 2) {map : RationalMap}
    (path : RationalMap.Horizontal map 0) (source : path.curve.Differential) (time : Rational)
    (mapDefined : map.Defined ⟨time, 0⟩)
    (defined : scale.Defined (Point.environment (map.eval ⟨time, 0⟩)))
    (nonzero : scale.eval (Point.environment (map.eval ⟨time, 0⟩)) ≠ 0) :
    (angularExpression scale map).eval (Gaussian.Cast.Path.ofCoordinate time) =
      (⟨Square.curveAngular scale source time, 0⟩ : Canonical) := by
  dsimp only [Gaussian.Cast.Path.ofCoordinate]
  rewrite [angularExpression, RationalFunction.horizontal_eval (angularMap scale map) 0 time
    (angularMap_defined scale map _ mapDefined defined nonzero)]
  change (⟨(angularMap scale map).eval (Point.environment (⟨time, 0⟩ : Point Rational)), 0⟩ : Canonical) = _
  rewrite [angularMap_eval scale path source time mapDefined defined nonzero]
  rfl

/-- The actual retained normalizer map keeps its exact original source index. -/
abbrev NormalizerMap (source : RationalMap) := {value : RationalMap // value = source}

set_option genInjectivity false in
/-- Original normalizer, rotation and product curves with their same retained quotient differential caches.

This cache boundary refines the horizontal restriction and individual curve
differential owners: it retains their actual composed/product curve objects
once, so later point and tangent readers need not reconstruct those parents.
The rotation factory is an exact index with the original circle factory
as default. For another quadratic factory the product retains normalized
coordinates; the same Gram realization supplies physical vectors separately.
The original source map is retained as data with its exact source equation,
so later refinement readers need not execute its producer again.
-/
structure Values (scale : RationalFunction 2) (map : RationalMap) (initial frozen start : Rational)
    (rotationFactory : Rational → Rational → RationalCurve := Step.rotation)
    (normalizerSource : RationalMap := normalizerMap scale map initial) where
  /-- The same supplied normalizer map's original horizontal restriction. -/
  normalizer : RationalMap.Horizontal normalizerSource 0
  /-- The retained quotient derivative of that same normalizer curve. -/
  normalizerDifferential : normalizer.curve.Differential
  /-- The retained original circle precomposition. -/
  rotation : RationalCurve
  /-- This curve uses the actual frozen coefficient and original initial time. -/
  rotation_eq : rotation = rotationFactory frozen start
  /-- The original quotient differential of that retained rotation curve. -/
  rotationDifferential : rotation.Differential
  /-- The retained original product of the normalizer and rotation. -/
  curve : RationalCurve
  /-- Both factors are the same original retained curves. -/
  curve_eq : curve = normalizer.curve.mul rotation
  /-- The genuine original quotient differential of that physical product. -/
  differential : curve.Differential
  /-- The same original normalizer map is materialized once, alongside its horizontal and derivative caches. -/
  normalizerMap : NormalizerMap normalizerSource

constructive_injectivity Values

namespace Values

/-- The original scalar normalizer has a zero second-coordinate numerator. -/
theorem normalizer_secondNumerator (values : Values scale map initial frozen start rotationFactory normalizerSource)
    (zero : normalizerSource.y = RationalFunction.constant 0) :
    values.normalizer.secondNumerator = 0 := by
  rw [values.normalizer.secondNumerator_eq, values.normalizer.second_eq, zero]
  rfl

/-- The original scalar normalizer has a unit second-coordinate denominator. -/
theorem normalizer_secondDenominator (values : Values scale map initial frozen start rotationFactory normalizerSource)
    (zero : normalizerSource.y = RationalFunction.constant 0) :
    values.normalizer.secondDenominator = DensePolynomial.constant 1 := by
  rw [values.normalizer.secondDenominator_eq, values.normalizer.second_eq, zero]
  rfl

/-- Extract the normalizer's coordinate tables from its retained curve differential.

The original scalar map has zero second coordinate. Its first-coordinate
tables retain the supplied quotient numerator and denominator derivatives.
-/
@[expose] def normalizerTables (values : Values scale map initial frozen start rotationFactory normalizerSource)
    (zero : normalizerSource.y = RationalFunction.constant 0) :
    ExpressionTables 0 normalizerSource.x :=
  (RationalMap.Horizontal.coordinateTables values.normalizer
    (RationalMap.Horizontal.Differential.ofCurve values.normalizer values.normalizerDifferential
      (values.normalizer_secondNumerator zero) (values.normalizer_secondDenominator zero))).1

/-- The scalar numerator derivative is the original saved quotient derivative. -/
theorem normalizerTables_numerator (values : Values scale map initial frozen start rotationFactory normalizerSource)
    (zero : normalizerSource.y = RationalFunction.constant 0) :
    (values.normalizerTables zero).numerator.derivative = values.normalizerDifferential.numeratorDerivative := (rfl)

/-- The scalar denominator derivative is the original saved quotient derivative. -/
theorem normalizerTables_denominator (values : Values scale map initial frozen start rotationFactory normalizerSource)
    (zero : normalizerSource.y = RationalFunction.constant 0) :
    (values.normalizerTables zero).denominator.derivative = values.normalizerDifferential.denominatorDerivative := (rfl)

/-- Adopt supplied original factor curves and all three quotient differentials without reconstructing their caches. -/
@[expose] def ofCurves (scale : RationalFunction 2) (map : RationalMap) (initial frozen start : Rational)
    {rotationFactory : Rational → Rational → RationalCurve} {normalizerSource : RationalMap}
    (normalizer : RationalMap.Horizontal normalizerSource 0)
    (normalizerDifferential : normalizer.curve.Differential)
    (rotation : RationalCurve) (rotation_eq : rotation = rotationFactory frozen start)
    (rotationDifferential : rotation.Differential) (curve : RationalCurve)
    (curve_eq : curve = normalizer.curve.mul rotation) (differential : curve.Differential)
    (normalizerMap : NormalizerMap normalizerSource) :
    Values scale map initial frozen start rotationFactory normalizerSource :=
  ⟨normalizer, normalizerDifferential, rotation, rotation_eq, rotationDifferential, curve, curve_eq, differential,
    normalizerMap⟩

/-- Compute each original normalizer, rotation, physical product and quotient differential once. -/
@[expose] def ofMap (scale : RationalFunction 2) (map : RationalMap) (initial frozen start : Rational)
    (rotationFactory : Rational → Rational → RationalCurve := Step.rotation)
    (normalizerSource : RationalMap := Step.normalizerMap scale map initial) :
    Values scale map initial frozen start rotationFactory normalizerSource :=
  let normalizer := RationalMap.Horizontal.ofMap normalizerSource 0
  let normalizerDifferential := RationalCurve.Differential.ofCurve normalizer.curve
  let rotation := rotationFactory frozen start
  let rotationDifferential := RationalCurve.Differential.ofCurve rotation
  let curve := normalizer.curve.mul rotation
  let differential := RationalCurve.Differential.ofCurve curve
  ofCurves scale map initial frozen start normalizer normalizerDifferential rotation rfl
    rotationDifferential curve rfl differential ⟨normalizerSource, rfl⟩

/-- Freeze the actual original connection coefficient and metric scale from the supplied retained path at its start. -/
@[expose] def ofPath (scale : RationalFunction 2) {map : RationalMap}
    (path : RationalMap.Horizontal map 0) (source : path.curve.Differential) (start : Rational)
    (coefficient : Rational → Rational := Square.curveAngular scale source)
    (rotationFactory : Rational → Rational → RationalCurve := Step.rotation)
    (normalizerSource : RationalMap := Step.normalizerMap scale map
      (scale.eval (Point.environment (map.eval ⟨start, 0⟩)))) :
    Values scale map (scale.eval (Point.environment (map.eval ⟨start, 0⟩)))
      (coefficient start) start rotationFactory normalizerSource :=
  let initial := scale.eval (Point.environment (map.eval ⟨start, 0⟩))
  let frozen := coefficient start
  ofMap scale map initial frozen start rotationFactory normalizerSource

/-- Supplied factor adoption preserves the same complete original cache tuple and factory indices. -/
theorem ofCurves_original (scale : RationalFunction 2) (map : RationalMap) (initial frozen start : Rational)
    {rotationFactory : Rational → Rational → RationalCurve}
    (normalizer : RationalMap.Horizontal (Step.normalizerMap scale map initial) 0)
    (normalizerDifferential : normalizer.curve.Differential)
    (rotation : RationalCurve) (rotation_eq : rotation = rotationFactory frozen start)
    (rotationDifferential : rotation.Differential) (curve : RationalCurve)
    (curve_eq : curve = normalizer.curve.mul rotation) (differential : curve.Differential)
    (normalizerMap : NormalizerMap (Step.normalizerMap scale map initial)) :
    ofCurves scale map initial frozen start normalizer normalizerDifferential rotation rotation_eq
      rotationDifferential curve curve_eq differential normalizerMap =
        (⟨normalizer, normalizerDifferential, rotation, rotation_eq, rotationDifferential, curve,
          curve_eq, differential, normalizerMap⟩ : Values scale map initial frozen start rotationFactory) := rfl

/-- The indexed builder preserves the complete original normalizer/rotation/product construction branch.

Specializing the factory to its default gives exactly the original D1
expression, including every retained curve and quotient Differential.
Other supplied factories use the same one-time construction branch.
-/
theorem ofMap_original (scale : RationalFunction 2) (map : RationalMap) (initial frozen start : Rational)
    (rotationFactory : Rational → Rational → RationalCurve := Step.rotation) :
    ofMap scale map initial frozen start rotationFactory =
      let source := Step.normalizerMap scale map initial
      let normalizer := RationalMap.Horizontal.ofMap source 0
      let normalizerDifferential := RationalCurve.Differential.ofCurve normalizer.curve
      let rotation := rotationFactory frozen start
      let rotationDifferential := RationalCurve.Differential.ofCurve rotation
      let curve := normalizer.curve.mul rotation
      let differential := RationalCurve.Differential.ofCurve curve
      (⟨normalizer, normalizerDifferential, rotation, rfl, rotationDifferential, curve, rfl, differential,
        ⟨source, rfl⟩⟩ : Values scale map initial frozen start rotationFactory) := rfl

/-- The same path builder freezes only its supplied coefficient and retains the exact original factory value.

Both optional defaults recover the previous complete D1 construction.
The original source Differential remains the default coefficient owner;
no curve, normalizer or step is reconstructed by this equality law.
-/
theorem ofPath_original (scale : RationalFunction 2) {map : RationalMap}
    (path : RationalMap.Horizontal map 0) (source : path.curve.Differential) (start : Rational)
    (coefficient : Rational → Rational := Square.curveAngular scale source)
    (rotationFactory : Rational → Rational → RationalCurve := Step.rotation) :
    ofPath scale path source start coefficient rotationFactory =
      let initial := scale.eval (Point.environment (map.eval ⟨start, 0⟩))
      let frozen := coefficient start
      ofMap scale map initial frozen start rotationFactory := rfl

/-- The arbitrary-normalizer factory retains the complete original once-computed cache tuple. -/
theorem ofMap_normalizer_original (scale : RationalFunction 2) (map : RationalMap)
    (initial frozen start : Rational) (rotationFactory : Rational → Rational → RationalCurve)
    (normalizerSource : RationalMap) :
    ofMap scale map initial frozen start rotationFactory normalizerSource =
      let normalizer := RationalMap.Horizontal.ofMap normalizerSource 0
      let normalizerDifferential := RationalCurve.Differential.ofCurve normalizer.curve
      let rotation := rotationFactory frozen start
      let rotationDifferential := RationalCurve.Differential.ofCurve rotation
      let curve := normalizer.curve.mul rotation
      let differential := RationalCurve.Differential.ofCurve curve
      (⟨normalizer, normalizerDifferential, rotation, rfl, rotationDifferential, curve, rfl, differential,
        ⟨normalizerSource, rfl⟩⟩ : Values scale map initial frozen start rotationFactory normalizerSource) := by rfl

/-- Supplying the original factor curves adopts the same complete materialized normalizer map. -/
theorem ofCurves_normalizerMap (scale : RationalFunction 2) (map : RationalMap) (initial frozen start : Rational)
    {rotationFactory : Rational → Rational → RationalCurve} {normalizerSource : RationalMap}
    (normalizer : RationalMap.Horizontal normalizerSource 0)
    (normalizerDifferential : normalizer.curve.Differential)
    (rotation : RationalCurve) (rotation_eq : rotation = rotationFactory frozen start)
    (rotationDifferential : rotation.Differential) (curve : RationalCurve)
    (curve_eq : curve = normalizer.curve.mul rotation) (differential : curve.Differential)
    (retained : NormalizerMap normalizerSource) :
    (ofCurves scale map initial frozen start normalizer normalizerDifferential rotation rotation_eq
      rotationDifferential curve curve_eq differential retained).normalizerMap = retained := by rfl

/-- The map factory keeps its same once-evaluated original source argument as complete runtime data. -/
theorem ofMap_normalizerMap (scale : RationalFunction 2) (map : RationalMap) (initial frozen start : Rational)
    (rotationFactory : Rational → Rational → RationalCurve) (normalizerSource : RationalMap) :
    (ofMap scale map initial frozen start rotationFactory normalizerSource).normalizerMap =
      (⟨normalizerSource, rfl⟩ : NormalizerMap normalizerSource) := by rfl

/-- Freezing the path keeps the supplied normalizer map without another call to its producer. -/
theorem ofPath_normalizerMap (scale : RationalFunction 2) {map : RationalMap}
    (path : RationalMap.Horizontal map 0) (source : path.curve.Differential) (start : Rational)
    (coefficient : Rational → Rational) (rotationFactory : Rational → Rational → RationalCurve)
    (normalizerSource : RationalMap) :
    (ofPath scale path source start coefficient rotationFactory normalizerSource).normalizerMap =
      (⟨normalizerSource, rfl⟩ : NormalizerMap normalizerSource) := by rfl

/-- The retained factor curve reads its same supplied normalizer and rotation on their actual domains. -/
theorem point_of_normalizer {scale : RationalFunction 2} {map normalizerSource : RationalMap}
    {initial frozen start : Rational} {rotationFactory : Rational → Rational → RationalCurve}
    (values : Values scale map initial frozen start rotationFactory normalizerSource) (time : Rational)
    (normalizerDefined : normalizerSource.Defined ⟨time, 0⟩)
    (rotationDefined : values.rotation.denominatorAt time ≠ 0) :
    values.curve.denominatorAt time ≠ 0 ∧
      values.curve.point time = values.normalizer.curve.point time * values.rotation.point time := by
  have domain := values.normalizer.defined time normalizerDefined
  rewrite [values.curve_eq]
  exact ⟨RationalCurve.denominatorAt_mul_ne _ _ time domain rotationDefined,
    RationalCurve.point_mul _ _ time domain rotationDefined⟩

/-- The same original scalar normalizer map reads its retained coefficient in every genuine factor curve.

The supplied map equation keeps the actual rational coefficient owner.
Its horizontal realization and original product Differential are unchanged;
no scale-ratio interpretation is assigned to this coefficient.
-/
theorem point_of_scalar {scale : RationalFunction 2} {map normalizerSource : RationalMap}
    {initial frozen start : Rational} {rotationFactory : Rational → Rational → RationalCurve}
    (values : Values scale map initial frozen start rotationFactory normalizerSource)
    (normalizer : RationalFunction 2)
    (original : normalizerSource = ⟨normalizer, RationalFunction.constant 0⟩) (time : Rational)
    (normalizerDefined : normalizer.Defined (Point.environment (⟨time, 0⟩ : Point Rational)))
    (rotationDefined : values.rotation.denominatorAt time ≠ 0) :
    values.curve.denominatorAt time ≠ 0 ∧ values.curve.point time =
      (⟨normalizer.eval (Point.environment (⟨time, 0⟩ : Point Rational)), 0⟩ : Canonical) *
        values.rotation.point time := by
  have domain : normalizerSource.Defined ⟨time, 0⟩ := by
    rewrite [original]
    exact ⟨normalizerDefined, RationalFunction.defined_constant _ _⟩
  have point := values.normalizer.point time domain
  have pointOriginal := congrArg (fun actual : RationalMap =>
    (⟨(actual.eval ⟨time, 0⟩).x, (actual.eval ⟨time, 0⟩).y⟩ : Canonical)) original
  have scalarPoint := point.trans pointOriginal
  change values.normalizer.curve.point time =
    (⟨normalizer.eval (Point.environment (⟨time, 0⟩ : Point Rational)),
      (RationalFunction.constant 0).eval (Point.environment (⟨time, 0⟩ : Point Rational))⟩ : Canonical) at scalarPoint
  rewrite [RationalFunction.eval_constant] at scalarPoint
  have product := values.point_of_normalizer time domain rotationDefined
  exact ⟨product.1, product.2.trans
    (congrArg (fun value : Canonical => value * values.rotation.point time) scalarPoint)⟩

variable {scale : RationalFunction 2} {map : RationalMap} {initial frozen start : Rational}

/-- The retained physical product uses its same original normalizer and circle denominator domains. -/
theorem defined (values : Values scale map initial frozen start) (time : Rational)
    (mapDefined : map.Defined ⟨time, 0⟩)
    (scaleDefined : scale.Defined (Point.environment (map.eval ⟨time, 0⟩)))
    (nonzero : scale.eval (Point.environment (map.eval ⟨time, 0⟩)) ≠ 0) :
    values.curve.denominatorAt time ≠ 0 := by
  rewrite [values.curve_eq]
  apply RationalCurve.denominatorAt_mul_ne
  · exact values.normalizer.defined time (normalizer_defined _ _ _ _ mapDefined scaleDefined nonzero)
  · rewrite [values.rotation_eq]
    exact rotation_defined _ _ _

/-- The actual cached physical step reads the original metric ratio times the same frozen rotation point. -/
theorem point (values : Values scale map initial frozen start) (time : Rational)
    (mapDefined : map.Defined ⟨time, 0⟩)
    (scaleDefined : scale.Defined (Point.environment (map.eval ⟨time, 0⟩)))
    (nonzero : scale.eval (Point.environment (map.eval ⟨time, 0⟩)) ≠ 0) :
    values.curve.point time =
      (⟨initial / scale.eval (Point.environment (map.eval ⟨time, 0⟩)), 0⟩ : Canonical) *
        (Step.rotation frozen start).point time := by
  have normalizerDefined := normalizer_defined scale map initial _ mapDefined scaleDefined nonzero
  have rotationDefined : values.rotation.denominatorAt time ≠ 0 := by
    rewrite [values.rotation_eq]
    exact rotation_defined _ _ _
  rewrite [values.curve_eq, RationalCurve.point_mul _ _ _
    (values.normalizer.defined time normalizerDefined) rotationDefined,
    values.normalizer.point time normalizerDefined, normalizer_eval _ _ _ _ mapDefined scaleDefined nonzero,
    values.rotation_eq]
  rfl

/-- The same cached physical step has its true product-rule tangent from the two original differential banks. -/
theorem tangent (values : Values scale map initial frozen start) (circleDifferential : (Circle.circle 1).Differential)
    (path : RationalMap.Horizontal map 0) (source : path.curve.Differential) (time : Rational)
    (mapDefined : map.Defined ⟨time, 0⟩)
    (scaleDefined : scale.Defined (Point.environment (map.eval ⟨time, 0⟩)))
    (nonzero : scale.eval (Point.environment (map.eval ⟨time, 0⟩)) ≠ 0) :
    values.differential.tangent time =
      (⟨-(initial * Square.variation scale (map.eval ⟨time, 0⟩)
          ⟨(source.tangent time).re, (source.tangent time).im⟩) /
        (scale.eval (Point.environment (map.eval ⟨time, 0⟩)) *
          scale.eval (Point.environment (map.eval ⟨time, 0⟩))), 0⟩ : Canonical) *
        (Step.rotation frozen start).point time +
      (⟨initial / scale.eval (Point.environment (map.eval ⟨time, 0⟩)), 0⟩ : Canonical) *
        ((⟨0, -frozen / ((-frozen * (time - start) / 2) ^ 2 + 1)⟩ : Canonical) *
          (Step.rotation frozen start).point time) := by
  have normalizerDefined := normalizer_defined scale map initial _ mapDefined scaleDefined nonzero
  have rotationDefined : values.rotation.denominatorAt time ≠ 0 := by
    rewrite [values.rotation_eq]
    exact rotation_defined _ _ _
  have product := values.normalizerDifferential.tangent_mul values.rotationDifferential
    (values.differential.cast values.curve_eq) time
    (values.normalizer.defined time normalizerDefined) rotationDefined
  have rotated := rotation_tangent circleDifferential frozen start
    (values.rotationDifferential.cast values.rotation_eq) time
  rewrite [RationalCurve.Differential.cast_tangent] at rotated
  rewrite [RationalCurve.Differential.cast_tangent,
    normalizer_tangent (scale := scale) (map := map) path source initial
      values.normalizer values.normalizerDifferential time mapDefined scaleDefined nonzero,
    values.normalizer.point time normalizerDefined, normalizer_eval _ _ _ _ mapDefined scaleDefined nonzero,
    rotated, values.rotation_eq] at product
  exact product

/-- Initial metric-scale adoption gives the exact original identity vector at the original initial time. -/
theorem initial_point (values : Values scale map initial frozen start)
    (mapDefined : map.Defined ⟨start, 0⟩)
    (scaleDefined : scale.Defined (Point.environment (map.eval ⟨start, 0⟩)))
    (nonzero : scale.eval (Point.environment (map.eval ⟨start, 0⟩)) ≠ 0)
    (initial_eq : initial = scale.eval (Point.environment (map.eval ⟨start, 0⟩))) :
    values.curve.point start = 1 := by
  rewrite [values.point start mapDefined scaleDefined nonzero, rotation_initial, Gaussian.Basic.mul_one, initial_eq,
    Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.mul_inv_cancel _ nonzero]
  rfl

/-- The same retained physical step preserves the exact square-conformal metric quadrance.

The coefficient is the original metric scale squared. Rotation quadrance is
one, and the genuine nonzero scale domain cancels the original normalizer.
-/
theorem quadrance (values : Values scale map initial frozen start) (time : Rational)
    (mapDefined : map.Defined ⟨time, 0⟩)
    (scaleDefined : scale.Defined (Point.environment (map.eval ⟨time, 0⟩)))
    (nonzero : scale.eval (Point.environment (map.eval ⟨time, 0⟩)) ≠ 0) :
    (scale.eval (Point.environment (map.eval ⟨time, 0⟩))) ^ 2 * (values.curve.point time).normSq = initial ^ 2 := by
  rewrite [values.point time mapDefined scaleDefined nonzero, Canonical.normSq_mul, rotation_normSq]
  change _ * (((initial / _) * (initial / _) + 0 * 0) * 1) = _
  have cancel := Fraction.Field.mul_inv_cancel _ nonzero
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  calc
    _ = initial ^ 2 * ((scale.eval (Point.environment (map.eval ⟨time, 0⟩)) *
        (scale.eval (Point.environment (map.eval ⟨time, 0⟩)))⁻¹) *
      (scale.eval (Point.environment (map.eval ⟨time, 0⟩)) *
        (scale.eval (Point.environment (map.eval ⟨time, 0⟩)))⁻¹)) := by ring1
    _ = _ := by rewrite [cancel]; ring1

/-- The actual square-conformal form pairs two transported original vectors by their original initial pairing. -/
theorem pairing (values : Values scale map initial frozen start) (time : Rational) (first second : Canonical)
    (mapDefined : map.Defined ⟨time, 0⟩)
    (scaleDefined : scale.Defined (Point.environment (map.eval ⟨time, 0⟩)))
    (nonzero : scale.eval (Point.environment (map.eval ⟨time, 0⟩)) ≠ 0) :
    ((Field.conformal (RationalFunction.mul scale scale)).formAt (map.eval ⟨time, 0⟩)).pairing
      ⟨(values.curve.point time * first).re, (values.curve.point time * first).im⟩
      ⟨(values.curve.point time * second).re, (values.curve.point time * second).im⟩ =
        initial ^ 2 * (first.re * second.re + first.im * second.im) := by
  rewrite [Field.Conformal.formAt, RationalFunction.eval_mul]
  dsimp only [Gram.pairing, Gram.ofCoefficients, Gram.ofMatrix]
  simp only [Gaussian.Basic.mul_re, Gaussian.Basic.mul_im]
  calc
    _ = ((scale.eval (Point.environment (map.eval ⟨time, 0⟩))) ^ 2 *
        (values.curve.point time).normSq) * (first.re * second.re + first.im * second.im) := by
      dsimp only [Canonical.normSq]
      ring1
    _ = _ := congrArg (fun value : Rational => value * (first.re * second.re + first.im * second.im))
      (values.quadrance time mapDefined scaleDefined nonzero)

/-- Contract the actual retained physical product derivative with the original connection along the supplied path. -/
@[expose] def defect (values : Values scale map initial frozen start)
    {path : RationalMap.Horizontal map 0} (source : path.curve.Differential) (time : Rational)
    {admitted : (Field.conformal (RationalFunction.mul scale scale)).Admitted (map.eval ⟨time, 0⟩)}
    {data : Field.Differential (Field.conformal (RationalFunction.mul scale scale)) (map.eval ⟨time, 0⟩) admitted}
    (connection : Connection data) : Point Rational :=
  let velocity := source.tangent time
  let position := values.curve.point time
  let derivative := values.differential.tangent time
  connection.covariantDerivative ⟨velocity.re, velocity.im⟩
    ⟨position.re, position.im⟩ ⟨derivative.re, derivative.im⟩

/-- The actual physical connection defect normalizes to the genuine varying-minus-frozen rotation generator.

The normalizer and product tangents are their original formal quotient
derivatives. The connection reads the original metric inverse and partial
banks. Thus this is a derived differential identity, not an ODE premise.
-/
theorem normalized_defect (values : Values scale map initial frozen start)
    (circleDifferential : (Circle.circle 1).Differential)
    (path : RationalMap.Horizontal map 0) (source : path.curve.Differential) (time : Rational)
    {admitted : (Field.conformal (RationalFunction.mul scale scale)).Admitted (map.eval ⟨time, 0⟩)}
    {data : Field.Differential (Field.conformal (RationalFunction.mul scale scale)) (map.eval ⟨time, 0⟩) admitted}
    (connection : Connection data) (mapDefined : map.Defined ⟨time, 0⟩)
    (scaleDefined : scale.Defined (Point.environment (map.eval ⟨time, 0⟩)))
    (nonzero : scale.eval (Point.environment (map.eval ⟨time, 0⟩)) ≠ 0) :
    let factor := scale.eval (Point.environment (map.eval ⟨time, 0⟩))
    let actual := values.defect source time connection
    (⟨factor * actual.x, factor * actual.y⟩ : Canonical) =
      (⟨0, initial * (Square.curveAngular scale source time -
        frozen / ((-frozen * (time - start) / 2) ^ 2 + 1))⟩ : Canonical) *
          (Step.rotation frozen start).point time := by
  dsimp only [defect, Connection.covariantDerivative]
  rewrite [Square.along connection _ scaleDefined nonzero,
    values.point time mapDefined scaleDefined nonzero,
    values.tangent circleDifferential path source time mapDefined scaleDefined nonzero]
  dsimp only [Square.curveAngular]
  rewrite [path.point time mapDefined]
  have eta : (⟨(map.eval ⟨time, 0⟩).x, (map.eval ⟨time, 0⟩).y⟩ : Point Rational) = map.eval ⟨time, 0⟩ := rfl
  rewrite [eta]
  generalize point_eq : (Step.rotation frozen start).point time = position
  generalize factor_eq : scale.eval (Point.environment (map.eval ⟨time, 0⟩)) = factor at nonzero ⊢
  have cancel := Fraction.Field.mul_inv_cancel _ nonzero
  simp only [Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Basic.add_re, Gaussian.Basic.add_im,
    Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_mul_direct]
  apply Gaussian.Basic.ext
  · calc
      _ = (factor * factor⁻¹) * initial *
        (frozen * (((-frozen * (time - start) * (2 : Rational)⁻¹) ^ 2 + 1)⁻¹) -
          Square.angular scale (map.eval ⟨time, 0⟩) ⟨(source.tangent time).re, (source.tangent time).im⟩) *
            position.im := by ring1
      _ = _ := by
        rewrite [cancel]
        simp only [Gaussian.Basic.mul_re]
        ring1
  · calc
      _ = (factor * factor⁻¹) * initial *
        (Square.angular scale (map.eval ⟨time, 0⟩) ⟨(source.tangent time).re, (source.tangent time).im⟩ -
          frozen * (((-frozen * (time - start) * (2 : Rational)⁻¹) ^ 2 + 1)⁻¹)) * position.re := by ring1
      _ = _ := by
        rewrite [cancel]
        simp only [Gaussian.Basic.mul_im]
        ring1

/-- The actual original square-conformal form measures the physical defect by the derived scalar rotation error. -/
theorem defect_quadrance (values : Values scale map initial frozen start)
    (circleDifferential : (Circle.circle 1).Differential)
    (path : RationalMap.Horizontal map 0) (source : path.curve.Differential) (time : Rational)
    {admitted : (Field.conformal (RationalFunction.mul scale scale)).Admitted (map.eval ⟨time, 0⟩)}
    {data : Field.Differential (Field.conformal (RationalFunction.mul scale scale)) (map.eval ⟨time, 0⟩) admitted}
    (connection : Connection data) (mapDefined : map.Defined ⟨time, 0⟩)
    (scaleDefined : scale.Defined (Point.environment (map.eval ⟨time, 0⟩)))
    (nonzero : scale.eval (Point.environment (map.eval ⟨time, 0⟩)) ≠ 0) :
    ((Field.conformal (RationalFunction.mul scale scale)).formAt (map.eval ⟨time, 0⟩)).quadrance
      (values.defect source time connection) =
        initial ^ 2 * (Square.curveAngular scale source time -
          frozen / ((-frozen * (time - start) / 2) ^ 2 + 1)) ^ 2 := by
  have identity := congrArg Canonical.normSq
    (values.normalized_defect circleDifferential path source time connection mapDefined scaleDefined nonzero)
  rewrite [Canonical.normSq_mul, rotation_normSq] at identity
  dsimp only [Canonical.normSq] at identity
  rewrite [Gram.quadrance, Field.Conformal.formAt, RationalFunction.eval_mul]
  dsimp only [Gram.pairing, Gram.ofCoefficients, Gram.ofMatrix]
  calc
    _ = (scale.eval (Point.environment (map.eval ⟨time, 0⟩)) * (values.defect source time connection).x) *
          (scale.eval (Point.environment (map.eval ⟨time, 0⟩)) * (values.defect source time connection).x) +
        (scale.eval (Point.environment (map.eval ⟨time, 0⟩)) * (values.defect source time connection).y) *
          (scale.eval (Point.environment (map.eval ⟨time, 0⟩)) * (values.defect source time connection).y) := by ring1
    _ = _ := identity.trans (by ring1)

end Values

namespace Gram

/-- Freeze the same retained half-angle parameter on the original quadratic circle for the supplied determinant.

This constructs an original rational curve, not a new transport bank. The
parameter and quadratic-circle owner remain explicit, including nonsquare
positive determinants. Its quotient differential is supplied independently.
-/
@[expose] def rotation (determinant frozen start : Rational) : RationalCurve :=
  (Circle.quadratic determinant).precompose (Step.parameter frozen start)

/-- The actual frozen quadratic rotation reads its same retained original circle point. -/
theorem rotation_point (determinant frozen start time : Rational) :
    (rotation determinant frozen start).point time =
      (Circle.quadratic determinant).point (-frozen * (time - start) / 2) :=
  (Circle.quadratic determinant).point_precompose _ _ _ (Step.parameter_eval frozen start time)

/-- Positive determinant gives the original quadratic step's actual denominator domain at every rational time. -/
theorem rotation_defined {determinant : Rational} (positive : 0 < determinant) (frozen start time : Rational) :
    (rotation determinant frozen start).denominatorAt time ≠ 0 :=
  (Circle.quadratic determinant).denominatorAt_precompose_ne _ _ _ (Step.parameter_eval frozen start time)
    (Circle.quadratic_defined positive _)

/-- The original retained quadratic step starts at its actual multiplicative identity. -/
theorem rotation_initial (determinant frozen start : Rational) :
    (rotation determinant frozen start).point start = 1 := by
  rewrite [rotation_point, show -frozen * (start - start) / 2 = 0 by
    simp only [Fraction.Field.div_eq_mul_inv_direct]; ring1]
  dsimp only [RationalCurve.point]
  rewrite [Circle.quadratic_numeratorAt, Circle.quadratic_denominatorAt]
  rewrite [show 1 - determinant * (0 : Rational) ^ 2 = 1 by ring1,
    show 1 + determinant * (0 : Rational) ^ 2 = 1 by ring1]
  decide

/-- The actual retained quadratic rotation has unit norm in its same determinant parameter. -/
theorem rotation_norm {determinant : Rational} (positive : 0 < determinant) (frozen start time : Rational) :
    (⟨((rotation determinant frozen start).point time).re,
      ((rotation determinant frozen start).point time).im⟩ : Pair Rational determinant).norm = 1 := by
  rewrite [rotation_point]
  exact Circle.quadratic_point_norm positive _

/-- The supplied quotient differentials derive the original quadratic step's full frozen generator. -/
theorem rotation_tangent {determinant : Rational} (positive : 0 < determinant)
    (circle : (Circle.quadratic determinant).Differential) (frozen start : Rational)
    (differential : (rotation determinant frozen start).Differential) (time : Rational) :
    (⟨(differential.tangent time).re, (differential.tangent time).im⟩ : Pair Rational determinant) =
      (⟨0, -frozen / (1 + determinant * (-frozen * (time - start) / 2) ^ 2)⟩ : Pair Rational determinant) *
        ⟨((rotation determinant frozen start).point time).re,
          ((rotation determinant frozen start).point time).im⟩ := by
  have original := circle.tangent_precompose (Step.parameter frozen start) differential time _
    (Step.parameter_eval frozen start time) (Circle.quadratic_defined positive _)
  rewrite [Step.parameter_derivative] at original
  have originalPair := congrArg (fun value : Canonical =>
    (⟨value.re, value.im⟩ : Pair Rational determinant)) original
  have actual := Circle.quadratic_tangent_generator positive circle (-frozen * (time - start) / 2)
  have scalar : (⟨(circle.tangent (-frozen * (time - start) / 2) *
      (⟨-frozen / 2, 0⟩ : Canonical)).re,
    (circle.tangent (-frozen * (time - start) / 2) * (⟨-frozen / 2, 0⟩ : Canonical)).im⟩ :
      Pair Rational determinant) = Pair.scale (-frozen / 2)
        ⟨(circle.tangent (-frozen * (time - start) / 2)).re,
          (circle.tangent (-frozen * (time - start) / 2)).im⟩ := by
    apply Pair.ext <;> dsimp only [Pair.scale, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im] <;> ring1
  apply (originalPair.trans scalar).trans
  rewrite [actual, rotation_point]
  generalize point_eq : (Circle.quadratic determinant).point (-frozen * (time - start) / 2) = position
  have half : (2 : Rational) * (2 : Rational)⁻¹ = 1 := by decide
  apply Pair.ext <;> simp only [Pair.scale, Pair.mul_re, Pair.mul_im]
  all_goals simp only [Fraction.Field.div_eq_mul_inv_direct]
  · calc
      _ = determinant * frozen *
        ((1 + determinant * (-frozen * (time - start) * (2 : Rational)⁻¹) ^ 2)⁻¹) *
          position.im *
            (2 * (2 : Rational)⁻¹) := by ring1
      _ = _ := by rewrite [half]; ring1
  · calc
      _ = -frozen * ((1 + determinant * (-frozen * (time - start) * (2 : Rational)⁻¹) ^ 2)⁻¹) *
          position.re *
            (2 * (2 : Rational)⁻¹) := by ring1
      _ = _ := by rewrite [half]; ring1

/-- The actual normalized quadratic-step defect is its varying-minus-frozen determinant-valued generator. -/
theorem rotation_defect {determinant : Rational} (positive : 0 < determinant)
    (circle : (Circle.quadratic determinant).Differential) (frozen start : Rational)
    (differential : (rotation determinant frozen start).Differential) (time coefficient : Rational) :
    (⟨(differential.tangent time).re, (differential.tangent time).im⟩ : Pair Rational determinant) +
        (⟨0, coefficient⟩ : Pair Rational determinant) *
          ⟨((rotation determinant frozen start).point time).re,
            ((rotation determinant frozen start).point time).im⟩ =
      (⟨0, coefficient - frozen / (1 + determinant * (-frozen * (time - start) / 2) ^ 2)⟩ :
        Pair Rational determinant) *
          ⟨((rotation determinant frozen start).point time).re,
            ((rotation determinant frozen start).point time).im⟩ := by
  rewrite [rotation_tangent positive circle]
  apply Pair.ext <;>
    simp only [Pair.add_re, Pair.add_im, Pair.mul_re, Pair.mul_im, Fraction.Field.div_eq_mul_inv_direct] <;> ring1

/-- The original Gram-axis coordinate inverse acts on an actual retained quadratic rotation and scale ratio.

The original Gram form remains a constructor argument. Its first principal
minor is the sole inverse denominator; no square root or substitute metric
is chosen. The result is an actual physical coordinate vector.
-/
@[expose] def action (form : GramForm Rational) (rotation : Pair Rational form.determinant)
    (ratio : Rational) (vector : Point Rational) : Point Rational :=
  let coordinates := rotation * form.turn ⟨1, 0⟩ vector
  ⟨ratio * ((coordinates.re - form.matrix.b * coordinates.im) / form.matrix.a), ratio * coordinates.im⟩

/-- The first-axis Gram turn reads the actual two original coordinate entries. -/
private theorem first_coordinates (form : GramForm Rational) (vector : Point Rational) :
    form.turn ⟨1, 0⟩ vector = ⟨form.matrix.a * vector.x + form.matrix.b * vector.y, vector.y⟩ := by
  apply Pair.ext <;>
    dsimp only [GramForm.turn, GramForm.pairing, Point.Determinant.positionDeterminant] <;> ring1

/-- The original Gram turn reads the same physical action through its actual quadratic rotation and scalar ratio. -/
theorem action_coordinates (form : GramForm Rational) (positive : form.Positive)
    (rotation : Pair Rational form.determinant) (ratio : Rational) (vector : Point Rational) :
    form.turn ⟨1, 0⟩ (action form rotation ratio vector) =
      Pair.scale ratio (rotation * form.turn ⟨1, 0⟩ vector) := by
  let rotated := rotation * form.turn ⟨1, 0⟩ vector
  have cancel := Fraction.Field.div_mul_cancel_of_ne
    (rotated.re - form.matrix.b * rotated.im) form.matrix.a positive.1.ne'
  change form.turn ⟨1, 0⟩
    ⟨ratio * ((rotated.re - form.matrix.b * rotated.im) / form.matrix.a), ratio * rotated.im⟩ =
      Pair.scale ratio rotated
  rewrite [first_coordinates]
  apply Pair.ext
  · change form.matrix.a * (ratio * ((rotated.re - form.matrix.b * rotated.im) / form.matrix.a)) +
      form.matrix.b * (ratio * rotated.im) = ratio * rotated.re
    calc
      _ = ratio * (((rotated.re - form.matrix.b * rotated.im) / form.matrix.a) * form.matrix.a) +
        ratio * form.matrix.b * rotated.im := by ring1
      _ = _ := by rewrite [cancel]; ring1
  · rfl

/-- The same physical Gram action reads exactly its original ratio and quadratic norm in metric quadrance. -/
theorem action_quadrance (form : GramForm Rational) (positive : form.Positive)
    (rotation : Pair Rational form.determinant) (ratio : Rational) (vector : Point Rational) :
    form.quadrance (action form rotation ratio vector) =
      ratio * ratio * rotation.norm * form.quadrance vector := by
  have norm := congrArg Pair.norm (action_coordinates form positive rotation ratio vector)
  rewrite [Pair.norm_scale, Pair.norm_mul, form.turn_norm, form.turn_norm] at norm
  have axis : form.quadrance (⟨1, 0⟩ : Point Rational) = form.matrix.a := by
    dsimp only [GramForm.quadrance, GramForm.pairing]; ring1
  rewrite [axis] at norm
  apply Fraction.Field.mul_right_cancel_of_ne positive.1.ne'
  calc
    _ = form.matrix.a * form.quadrance (action form rotation ratio vector) := by ring1
    _ = _ := norm
    _ = _ := by ring1

/-- The exact identity rotation and scale ratio preserve every original physical vector, including zero. -/
theorem action_initial (form : GramForm Rational) (positive : form.Positive) (vector : Point Rational) :
    action form 1 1 vector = vector := by
  have unit : (1 : Pair Rational form.determinant) * form.turn ⟨1, 0⟩ vector =
      form.turn ⟨1, 0⟩ vector := one_mul _
  dsimp only [action]
  rewrite [unit, first_coordinates]
  apply Point.ext
  · change 1 * ((form.matrix.a * vector.x + form.matrix.b * vector.y - form.matrix.b * vector.y) /
      form.matrix.a) = vector.x
    rewrite [show form.matrix.a * vector.x + form.matrix.b * vector.y - form.matrix.b * vector.y =
      form.matrix.a * vector.x by ring1, Fraction.Field.one_mul]
    apply Fraction.Field.mul_right_cancel_of_ne positive.1.ne'
    rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ positive.1.ne']
    ring1
  · change 1 * vector.y = vector.y
    exact Fraction.Field.one_mul _

/-- The supplied connection acts on original Gram-normalized physical values and their actual coordinate variations.

Both physical vectors are computed by the same constant Gram-coordinate
inverse. The original connection caches derive dilation and determinant-
valued rotation; this statement assumes no connection differential equation.
-/
theorem action_covariantDerivative {form : GramForm Rational} (positive : form.Positive)
    {scale : RationalFunction 2} {point : Point Rational}
    {admitted : (Field.conformalGram form (RationalFunction.mul scale scale)).Admitted point}
    {data : Field.Differential (Field.conformalGram form (RationalFunction.mul scale scale)) point admitted}
    (connection : Connection data) (velocity vector : Point Rational)
    (rotation derivative : Pair Rational form.determinant)
    (defined : scale.Defined (Point.environment point)) (nonzero : scale.eval (Point.environment point) ≠ 0) :
    form.turn ⟨1, 0⟩ (connection.covariantDerivative velocity
      (action form rotation 1 vector) (action form derivative 1 vector)) =
        (derivative + (⟨Square.variation scale point velocity / scale.eval (Point.environment point),
          Square.Gram.angular form scale point velocity⟩ : Pair Rational form.determinant) * rotation) *
            form.turn ⟨1, 0⟩ vector := by
  let position := action form rotation 1 vector
  let tangent := action form derivative 1 vector
  let coordinates := form.turn ⟨1, 0⟩ vector
  let dilation := Square.variation scale point velocity / scale.eval (Point.environment point)
  let angular := Square.Gram.angular form scale point velocity
  have original := action_coordinates form positive rotation 1 vector
  have actual := action_coordinates form positive derivative 1 vector
  rewrite [first_coordinates] at original actual
  have real := congrArg Pair.re original
  have imaginary := congrArg Pair.im original
  have realTangent := congrArg Pair.re actual
  have imaginaryTangent := congrArg Pair.im actual
  change form.matrix.a * position.x + form.matrix.b * position.y = 1 * (rotation * coordinates).re at real
  change position.y = 1 * (rotation * coordinates).im at imaginary
  change form.matrix.a * tangent.x + form.matrix.b * tangent.y = 1 * (derivative * coordinates).re at realTangent
  change tangent.y = 1 * (derivative * coordinates).im at imaginaryTangent
  rewrite [Fraction.Field.one_mul] at real imaginary realTangent imaginaryTangent
  have distribute :
      (derivative + (⟨dilation, angular⟩ : Pair Rational form.determinant) * rotation) * coordinates =
        derivative * coordinates + (⟨dilation, angular⟩ : Pair Rational form.determinant) *
          (rotation * coordinates) := by
    apply Pair.ext <;> simp only [Pair.add_re, Pair.add_im, Pair.mul_re, Pair.mul_im] <;> ring1
  change form.turn ⟨1, 0⟩ (connection.covariantDerivative velocity position tangent) =
    (derivative + (⟨dilation, angular⟩ : Pair Rational form.determinant) * rotation) * coordinates
  rewrite [distribute, first_coordinates]
  dsimp only [Connection.covariantDerivative]
  rewrite [Square.Gram.along connection positive velocity defined nonzero]
  apply Pair.ext
  · change form.matrix.a *
        (tangent.x + (dilation - form.matrix.b * angular) * position.x + (-form.matrix.d * angular) * position.y) +
      form.matrix.b *
        (tangent.y + form.matrix.a * angular * position.x + (dilation + form.matrix.b * angular) * position.y) = _
    calc
      _ = (form.matrix.a * tangent.x + form.matrix.b * tangent.y) +
        dilation * (form.matrix.a * position.x + form.matrix.b * position.y) -
          (form.matrix.a * form.matrix.d - form.matrix.b * form.matrix.b) * angular * position.y := by ring1
      _ = _ := by
        rewrite [realTangent, real, imaginary, ← form.determinant_coordinate]
        simp only [Pair.add_re, Pair.mul_re]
        ring1
  · change tangent.y + form.matrix.a * angular * position.x +
      (dilation + form.matrix.b * angular) * position.y = _
    calc
      _ = tangent.y + angular * (form.matrix.a * position.x + form.matrix.b * position.y) +
        dilation * position.y := by ring1
      _ = _ := by
        rewrite [imaginaryTangent, real, imaginary]
        simp only [Pair.add_im, Pair.mul_im]
        ring1

/-- The actual supplied connection's physical Gram residual has the norm of its derived determinant-valued generator.

The same original Gram-coordinate action and actual pointwise connection
supply both operands. This reads a covariant residual, and does not assert
that the finite frozen step solves a smooth connection equation exactly.
-/
theorem action_covariant_quadrance {form : GramForm Rational} (positive : form.Positive)
    {scale : RationalFunction 2} {point : Point Rational}
    {admitted : (Field.conformalGram form (RationalFunction.mul scale scale)).Admitted point}
    {data : Field.Differential (Field.conformalGram form (RationalFunction.mul scale scale)) point admitted}
    (connection : Connection data) (velocity vector : Point Rational)
    (rotation derivative : Pair Rational form.determinant)
    (defined : scale.Defined (Point.environment point)) (nonzero : scale.eval (Point.environment point) ≠ 0) :
    form.quadrance (connection.covariantDerivative velocity
      (action form rotation 1 vector) (action form derivative 1 vector)) =
        (derivative + (⟨Square.variation scale point velocity / scale.eval (Point.environment point),
          Square.Gram.angular form scale point velocity⟩ : Pair Rational form.determinant) * rotation).norm *
            form.quadrance vector := by
  have norm := congrArg Pair.norm
    (action_covariantDerivative positive connection velocity vector rotation derivative defined nonzero)
  rewrite [form.turn_norm, Pair.norm_mul, form.turn_norm] at norm
  have axis : form.quadrance (⟨1, 0⟩ : Point Rational) = form.matrix.a := by
    dsimp only [GramForm.quadrance, GramForm.pairing]; ring1
  rewrite [axis] at norm
  apply Fraction.Field.mul_right_cancel_of_ne positive.1.ne'
  calc
    _ = form.matrix.a * form.quadrance (connection.covariantDerivative velocity
      (action form rotation 1 vector) (action form derivative 1 vector)) := by ring1
    _ = _ := norm
    _ = _ := by ring1

/-- The true metric-scale ratio cancels against the original scalar-Gram field's actual physical quadrance.

The source density is still the square of the supplied scale and the fixed
Gram determinant stays unchanged. The actual ratio uses only a nonzero
scale reading, with no physical-area or square-root identification.
-/
theorem action_metric (form : GramForm Rational) (positive : form.Positive)
    (scale : RationalFunction 2) (point : Point Rational) (initial : Rational)
    (rotation : Pair Rational form.determinant) (vector : Point Rational)
    (nonzero : scale.eval (Point.environment point) ≠ 0) :
    ((Field.conformalGram form (RationalFunction.mul scale scale)).formAt point).quadrance
      (action form rotation (initial / scale.eval (Point.environment point)) vector) =
        initial * initial * rotation.norm * form.quadrance vector := by
  let scalar := scale.eval (Point.environment point)
  let value := action form rotation (initial / scalar) vector
  have metric : ((Field.conformalGram form (RationalFunction.mul scale scale)).formAt point).quadrance value =
      scalar * scalar * form.quadrance value := by
    rewrite [Field.ConformalGram.formAt, RationalFunction.eval_mul]
    dsimp only [GramForm.quadrance, GramForm.pairing, GramForm.ofCoefficients, GramForm.ofMatrix]
    rewrite [form.symmetric]
    ring1
  change _ = initial * initial * rotation.norm * form.quadrance vector
  rewrite [metric, action_quadrance form positive rotation (initial / scalar) vector]
  have cancel := Fraction.Field.mul_inv_cancel scalar nonzero
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  calc
    _ = (scalar * scalar⁻¹) * (scalar * scalar⁻¹) *
      (initial * initial * rotation.norm * form.quadrance vector) := by ring1
    _ = _ := by rewrite [cancel]; ring1

/-- The same determinant-valued freezing error is bounded by genuine coefficient variation and half-angle size. -/
theorem generator_error_le {determinant : Rational} (positive : 0 < determinant)
    (frozen coefficient halfAngle bound : Rational)
    (variationBound : (coefficient - frozen) ^ 2 ≤ bound) :
    (coefficient - frozen / (determinant * halfAngle ^ 2 + 1)) ^ 2 ≤
      2 * (bound + determinant ^ 2 * frozen ^ 2 * halfAngle ^ 4) := by
  have denominatorPositive : 0 < determinant * halfAngle ^ 2 + 1 :=
    Arithmetic.add_pos_of_nonneg_of_pos_direct
      (Arithmetic.mul_nonneg_direct positive.le (Arithmetic.sq_nonneg_direct _)) (by decide)
  have oneLe : 1 ≤ determinant * halfAngle ^ 2 + 1 := by
    have order := Arithmetic.add_le_add_direct
      (Arithmetic.mul_nonneg_direct positive.le (Arithmetic.sq_nonneg_direct halfAngle))
      (show (1 : Rational) ≤ 1 from Fraction.Order.Basic.le_refl _)
    exact order
  have denominatorSquare : 1 ≤ (determinant * halfAngle ^ 2 + 1) * (determinant * halfAngle ^ 2 + 1) := by
    have order := Arithmetic.mul_le_mul_direct oneLe oneLe (by decide : (0 : Rational) ≤ 1)
      denominatorPositive.le
    simpa only [Fraction.Field.one_mul] using order
  have positiveSquare := Arithmetic.mul_pos_direct denominatorPositive denominatorPositive
  have errorNonnegative : 0 ≤ determinant ^ 2 * frozen ^ 2 * halfAngle ^ 4 :=
    Arithmetic.mul_nonneg_direct
      (Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct determinant) (Arithmetic.sq_nonneg_direct frozen))
      ((Arithmetic.pow_nonneg_direct
        (Arithmetic.sq_nonneg_direct halfAngle) 2).trans_eq (by ring1))
  have quotientBound := Fraction.Order.Field.divide_le_self errorNonnegative denominatorSquare
  have decomposition : coefficient - frozen / (determinant * halfAngle ^ 2 + 1) =
      (coefficient - frozen) + frozen * determinant * halfAngle ^ 2 / (determinant * halfAngle ^ 2 + 1) := by
    apply Fraction.Field.mul_right_cancel_of_ne denominatorPositive.ne'
    calc
      _ = coefficient * (determinant * halfAngle ^ 2 + 1) - frozen := by
        rewrite [_root_.sub_mul, Fraction.Field.div_mul_cancel_of_ne _ _ denominatorPositive.ne']
        rfl
      _ = (coefficient - frozen) * (determinant * halfAngle ^ 2 + 1) + frozen * determinant * halfAngle ^ 2 := by ring1
      _ = _ := by
        rewrite [_root_.add_mul, Fraction.Field.div_mul_cancel_of_ne _ _ denominatorPositive.ne']
        rfl
  rewrite [decomposition]
  apply (Bounds.Square.sq_add_le_two _ _).trans
  apply Arithmetic.mul_le_mul_of_nonneg_left_direct _ (by decide : (0 : Rational) ≤ 2)
  apply Arithmetic.add_le_add_direct variationBound
  calc
    _ = (determinant ^ 2 * frozen ^ 2 * halfAngle ^ 4) / ((determinant * halfAngle ^ 2 + 1) *
        (determinant * halfAngle ^ 2 + 1)) := by
      simp only [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_mul_direct]
      ring1
    _ ≤ _ := quotientBound

/-- The same actual quadratic rotation defect has the determinant-weighted square of its derived scalar generator.

The original retained quotient tangent and unit-norm point supply this exact
norm. The determinant parameter is retained without a square-root choice.
-/
theorem rotation_defect_norm {determinant : Rational} (positive : 0 < determinant)
    (circle : (Circle.quadratic determinant).Differential) (frozen start : Rational)
    (differential : (rotation determinant frozen start).Differential) (time coefficient : Rational) :
    ((⟨(differential.tangent time).re, (differential.tangent time).im⟩ : Pair Rational determinant) +
      (⟨0, coefficient⟩ : Pair Rational determinant) *
        ⟨((rotation determinant frozen start).point time).re,
          ((rotation determinant frozen start).point time).im⟩).norm =
      determinant * (coefficient - frozen / (1 + determinant * (-frozen * (time - start) / 2) ^ 2)) ^ 2 := by
  rewrite [rotation_defect positive circle, Pair.norm_mul, rotation_norm positive]
  dsimp only [Pair.norm]
  ring1

/-- Actual coefficient variation bounds the same retained quadratic-step defect in its original determinant norm. -/
theorem rotation_defect_le {determinant : Rational} (positive : 0 < determinant)
    (circle : (Circle.quadratic determinant).Differential) (frozen start : Rational)
    (differential : (rotation determinant frozen start).Differential) (time coefficient bound : Rational)
    (variationBound : (coefficient - frozen) ^ 2 ≤ bound) :
    ((⟨(differential.tangent time).re, (differential.tangent time).im⟩ : Pair Rational determinant) +
      (⟨0, coefficient⟩ : Pair Rational determinant) *
        ⟨((rotation determinant frozen start).point time).re,
          ((rotation determinant frozen start).point time).im⟩).norm ≤
      2 * determinant * (bound + determinant ^ 2 * frozen ^ 2 * (-frozen * (time - start) / 2) ^ 4) := by
  rewrite [rotation_defect_norm positive circle]
  have scalar := generator_error_le (determinant := determinant) positive frozen coefficient
    (-frozen * (time - start) / 2) bound variationBound
  rewrite [show determinant * (-frozen * (time - start) / 2) ^ 2 + 1 =
    1 + determinant * (-frozen * (time - start) / 2) ^ 2 by ring1] at scalar
  have order := Arithmetic.mul_le_mul_of_nonneg_left_direct scalar positive.le
  exact order.trans_eq (by ring1)

/-- The original determinant-valued multiplication and Gram-coordinate inverse give this real physical action matrix.

Its entries retain the same original Gram turn of the supplied vector.
The determinant enters the second first-row coefficient; this is an actual
real matrix realization, with no Gaussian parameter-one substitution.
-/
@[expose] def actionMatrix (form : GramForm Rational) (vector : Point Rational) : Matrix Rational :=
  let original := form.turn ⟨1, 0⟩ vector
  ⟨(original.re - form.matrix.b * original.im) / form.matrix.a,
    (-form.determinant * original.im - form.matrix.b * original.re) / form.matrix.a,
    original.im, original.re⟩

/-- The original matrix action is exactly the same determinant-valued physical coordinate action. -/
private theorem matrix_action (form : GramForm Rational) (vector position : Point Rational) (ratio : Rational) :
    action form ⟨position.x, position.y⟩ ratio vector =
      let value := Point.Vector.transform (actionMatrix form vector) position
      ⟨ratio * value.x, ratio * value.y⟩ := by
  dsimp only [action, actionMatrix, Point.Vector.transform]
  apply Point.ext <;> simp only [Pair.mul_re, Pair.mul_im, Fraction.Field.div_eq_mul_inv_direct] <;> ring1

/-- Form one original real linear combination of the supplied two map coordinates. -/
private def linear (first second : Rational) (map : RationalMap) : RationalFunction 2 :=
  RationalFunction.add (RationalFunction.mul (RationalFunction.constant first) map.x)
    (RationalFunction.mul (RationalFunction.constant second) map.y)

/-- The same original coordinate domains define their supplied linear combination. -/
private theorem linear_defined (first second : Rational) (map : RationalMap) (point : Point Rational)
    (defined : map.Defined point) : (linear first second map).Defined (Point.environment point) :=
  RationalFunction.defined_add _ _ _
    (RationalFunction.defined_mul _ _ _ (RationalFunction.defined_constant _ _) defined.1)
    (RationalFunction.defined_mul _ _ _ (RationalFunction.defined_constant _ _) defined.2)

/-- The retained linear combination's denominator is the product of its two supplied coordinate denominators. -/
private theorem linear_denominator (first second : Rational) (map : RationalMap) (point : Point Rational) :
    (linear first second map).denominator.eval (Point.environment point) =
      map.x.denominator.eval (Point.environment point) * map.y.denominator.eval (Point.environment point) := by
  dsimp only [linear, RationalFunction.add, RationalFunction.mul,
    RationalFunction.constant, RationalFunction.ofPolynomial]
  rewrite [Sparse.eval_mul, Sparse.eval_mul, Sparse.eval_mul,
    Sparse.eval_constant, Fraction.one_mul, Fraction.one_mul]
  rfl

/-- The original linear coordinate expression reads the actual supplied real matrix coefficients. -/
private theorem linear_eval (first second : Rational) (map : RationalMap) (point : Point Rational)
    (defined : map.Defined point) :
    (linear first second map).eval (Point.environment point) =
      first * map.x.eval (Point.environment point) + second * map.y.eval (Point.environment point) := by
  dsimp only [linear]
  rewrite [RationalFunction.eval_add _ _ _
    (RationalFunction.defined_mul _ _ _ (RationalFunction.defined_constant _ _) defined.1)
    (RationalFunction.defined_mul _ _ _ (RationalFunction.defined_constant _ _) defined.2),
    RationalFunction.eval_mul, RationalFunction.eval_mul,
    RationalFunction.eval_constant, RationalFunction.eval_constant]
  rfl

/-- The same original quotient partials derive the real linear coordinate's actual derivative. -/
private theorem linear_derivative (first second : Rational) (map : RationalMap) (point : Point Rational)
    (direction : Fin 2) (defined : map.Defined point) :
    ((linear first second map).derivative direction).eval (Point.environment point) =
      first * (map.x.derivative direction).eval (Point.environment point) +
        second * (map.y.derivative direction).eval (Point.environment point) := by
  dsimp only [linear]
  rewrite [RationalFunction.derivative_eval_add _ _ _ _
    (RationalFunction.defined_mul _ _ _ (RationalFunction.defined_constant _ _) defined.1)
    (RationalFunction.defined_mul _ _ _ (RationalFunction.defined_constant _ _) defined.2),
    RationalFunction.derivative_eval_mul _ _ _ _ (RationalFunction.defined_constant _ _) defined.1,
    RationalFunction.derivative_eval_mul _ _ _ _ (RationalFunction.defined_constant _ _) defined.2,
    RationalFunction.derivative_eval_constant, RationalFunction.derivative_eval_constant,
    RationalFunction.eval_constant, RationalFunction.eval_constant]
  ring1

/-- Construct the original physical coordinate map from the supplied scalar normalizer and actual rotation map.

The original real action matrix is retained once outside both coordinate
expressions. The supplied maps stay as their actual owners; multiplication
by the first normalizer coordinate is real scaling, while all quadratic
parameter multiplication occurs in the original action matrix.
-/
def physicalMap (form : GramForm Rational) (normalizer rotation : RationalMap)
    (vector : Point Rational) : RationalMap :=
  let matrix := actionMatrix form vector
  let first := linear matrix.a matrix.b rotation
  let second := linear matrix.c matrix.d rotation
  let scalar := normalizer.x
  ⟨RationalFunction.mul scalar first, RationalFunction.mul scalar second⟩

/-- Both physical coordinates retain the same original normalizer and rotation denominator factors.

The displayed quotient construction gives this exact evaluation even outside
its admitted domain. The original maps and their coefficient tables remain
the operands, so a supplied denominator floor can be transported without
constructing another preparation or derivative bank.
-/
theorem physicalMap_denominator (form : GramForm Rational) (normalizer rotation : RationalMap)
    (vector point : Point Rational) (axis : Fin 2) :
    (Point.environment (physicalMap form normalizer rotation vector) axis).denominator.eval
        (Point.environment point) =
      normalizer.x.denominator.eval (Point.environment point) *
        (rotation.x.denominator.eval (Point.environment point) *
          rotation.y.denominator.eval (Point.environment point)) := by
  refine Fin.cases ?_ (fun tail => Fin.cases ?_ (fun empty => nomatch empty) tail) axis
  all_goals
    change (Sparse.mul normalizer.x.denominator (linear _ _ rotation).denominator).eval _ = _
    rewrite [Sparse.eval_mul, linear_denominator]
    rfl

/-- The original normalizer and rotation domains define that same physical rational map. -/
theorem physicalMap_defined (form : GramForm Rational) (normalizer rotation : RationalMap)
    (vector point : Point Rational) (normalizerDefined : normalizer.Defined point)
    (rotationDefined : rotation.Defined point) : (physicalMap form normalizer rotation vector).Defined point :=
  ⟨RationalFunction.defined_mul _ _ _ normalizerDefined.1
    (linear_defined _ _ rotation point rotationDefined),
    RationalFunction.defined_mul _ _ _ normalizerDefined.1
      (linear_defined _ _ rotation point rotationDefined)⟩

/-- The original physical rational map reads exactly its same determinant-valued coordinate action. -/
private theorem physicalMap_eval (form : GramForm Rational) (normalizer rotation : RationalMap)
    (vector point : Point Rational) (rotationDefined : rotation.Defined point) :
    (physicalMap form normalizer rotation vector).eval point =
      action form ⟨(rotation.eval point).x, (rotation.eval point).y⟩
        (normalizer.eval point).x vector := by
  rewrite [matrix_action]
  dsimp only [physicalMap, RationalMap.eval, Point.Vector.transform]
  rewrite [RationalFunction.eval_mul, RationalFunction.eval_mul,
    linear_eval _ _ rotation point rotationDefined,
    linear_eval _ _ rotation point rotationDefined]
  rfl

/-- Actual quotient rules differentiate the same physical map through both retained coordinate inputs. -/
private theorem physicalMap_derivative (form : GramForm Rational) (normalizer rotation : RationalMap)
    (vector point : Point Rational) (direction : Fin 2)
    (normalizerDefined : normalizer.Defined point) (rotationDefined : rotation.Defined point) :
    (⟨((physicalMap form normalizer rotation vector).x.derivative direction).eval (Point.environment point),
      ((physicalMap form normalizer rotation vector).y.derivative direction).eval (Point.environment point)⟩ :
        Point Rational) =
      let position := rotation.eval point
      let tangent : Point Rational :=
        ⟨(rotation.x.derivative direction).eval (Point.environment point),
          (rotation.y.derivative direction).eval (Point.environment point)⟩
      let first := action form ⟨position.x, position.y⟩
        ((normalizer.x.derivative direction).eval (Point.environment point)) vector
      let second := action form ⟨tangent.x, tangent.y⟩ (normalizer.eval point).x vector
      ⟨first.x + second.x, first.y + second.y⟩ := by
  dsimp only
  rewrite [matrix_action form vector (rotation.eval point)
    ((normalizer.x.derivative direction).eval (Point.environment point)),
    matrix_action form vector
      ⟨(rotation.x.derivative direction).eval (Point.environment point),
        (rotation.y.derivative direction).eval (Point.environment point)⟩ (normalizer.eval point).x]
  dsimp only [physicalMap, Point.Vector.transform, RationalMap.eval]
  rewrite [RationalFunction.derivative_eval_mul _ _ _ _ normalizerDefined.1
    (linear_defined _ _ rotation point rotationDefined),
    RationalFunction.derivative_eval_mul _ _ _ _ normalizerDefined.1
      (linear_defined _ _ rotation point rotationDefined),
    linear_eval _ _ rotation point rotationDefined,
    linear_eval _ _ rotation point rotationDefined,
    linear_derivative _ _ rotation point direction rotationDefined,
    linear_derivative _ _ rotation point direction rotationDefined]
  rfl

/-- The supplied physical curve reads both retained original quotient preparations through the same real action.

Each preparation retains the actual differential and denominator-cleared
coordinate tables of its original curve. The target Horizontal consumes the
two corresponding rational maps; genuine original denominator domains derive
the physical point without a desired point equality as an input.
-/
theorem physical_point (form : GramForm Rational) {normalizerCurve rotationCurve : RationalCurve}
    {normalizerStart normalizerStop start stop : Rational}
    (normalizer : RationalCurve.Turning.Prepared normalizerCurve normalizerStart normalizerStop)
    (rotation : RationalCurve.Turning.Prepared rotationCurve start stop) (vector : Point Rational)
    (target : RationalMap.Horizontal
      (physicalMap form (normalizer.rationalMap 0) (rotation.rationalMap 0) vector) 0)
    (time : Rational) (normalizerDefined : normalizerCurve.denominatorAt time ≠ 0)
    (rotationDefined : rotationCurve.denominatorAt time ≠ 0) :
    target.curve.point time =
      let actual := action form ⟨(rotationCurve.point time).re, (rotationCurve.point time).im⟩
        (normalizerCurve.point time).re vector
      ⟨actual.x, actual.y⟩ := by
  have normalizerDomain := normalizer.rationalMap_defined 0 (⟨time, 0⟩ : Point Rational) normalizerDefined
  have rotationDomain := rotation.rationalMap_defined 0 (⟨time, 0⟩ : Point Rational) rotationDefined
  have actual := target.point time
    (physicalMap_defined form (normalizer.rationalMap 0) (rotation.rationalMap 0) vector ⟨time, 0⟩
      normalizerDomain rotationDomain)
  have reading := physicalMap_eval form (normalizer.rationalMap 0) (rotation.rationalMap 0)
    vector ⟨time, 0⟩ rotationDomain
  rewrite [rotation.rationalMap_eval 0 (⟨time, 0⟩ : Point Rational) rotationDefined,
    normalizer.rationalMap_eval 0 (⟨time, 0⟩ : Point Rational) normalizerDefined] at reading
  exact actual.trans (congrArg (fun value : Point Rational => (⟨value.x, value.y⟩ : Canonical)) reading)

/-- The supplied physical Differential derives the genuine normalizer-times-rotation product variation.

Both source differentials remain the exact supplied preparation caches.
Original quotient partial laws derive both summands through the same real
matrix; no parameter-one multiplication, rebuilt differential or desired
tangent reading is supplied.
-/
theorem physical_tangent (form : GramForm Rational) {normalizerCurve rotationCurve : RationalCurve}
    {normalizerStart normalizerStop start stop : Rational}
    (normalizer : RationalCurve.Turning.Prepared normalizerCurve normalizerStart normalizerStop)
    (rotation : RationalCurve.Turning.Prepared rotationCurve start stop) (vector : Point Rational)
    (target : RationalMap.Horizontal
      (physicalMap form (normalizer.rationalMap 0) (rotation.rationalMap 0) vector) 0)
    (differential : target.curve.Differential) (time : Rational)
    (normalizerDefined : normalizerCurve.denominatorAt time ≠ 0)
    (rotationDefined : rotationCurve.denominatorAt time ≠ 0) :
    differential.tangent time =
      let first := action form ⟨(rotationCurve.point time).re, (rotationCurve.point time).im⟩
        (normalizer.differential.tangent time).re vector
      let second := action form ⟨(rotation.differential.tangent time).re, (rotation.differential.tangent time).im⟩
        (normalizerCurve.point time).re vector
      ⟨first.x + second.x, first.y + second.y⟩ := by
  have normalizerDomain := normalizer.rationalMap_defined 0 (⟨time, 0⟩ : Point Rational) normalizerDefined
  have rotationDomain := rotation.rationalMap_defined 0 (⟨time, 0⟩ : Point Rational) rotationDefined
  have actual := horizontal_tangent target differential time
    (physicalMap_defined form (normalizer.rationalMap 0) (rotation.rationalMap 0) vector ⟨time, 0⟩
      normalizerDomain rotationDomain)
  have reading := physicalMap_derivative form (normalizer.rationalMap 0) (rotation.rationalMap 0) vector
    (⟨time, 0⟩ : Point Rational) 0 normalizerDomain rotationDomain
  rewrite [rotation.rationalMap_eval 0 (⟨time, 0⟩ : Point Rational) rotationDefined,
    normalizer.rationalMap_eval 0 (⟨time, 0⟩ : Point Rational) normalizerDefined,
    normalizer.rationalMap_partial_x 0 0 (⟨time, 0⟩ : Point Rational) normalizerDefined,
    rotation.rationalMap_partial_x 0 0 (⟨time, 0⟩ : Point Rational) rotationDefined,
    rotation.rationalMap_partial_y 0 0 (⟨time, 0⟩ : Point Rational) rotationDefined] at reading
  simp only [-eq_self, -iff_self, ite_eq_left (rfl : (0 : Fin 2) = 0)] at reading
  exact actual.trans (congrArg (fun value : Point Rational => (⟨value.x, value.y⟩ : Canonical)) reading)

/-- The same physical quotient curve retains the exact original scalar-Gram metric quadrance.

Its original scale-normalizer quotient and supplied rotation preparation
are the actual physical-map inputs. Genuine domains derive the ratio; no
desired point identity, metric equality or area interpretation is supplied.
-/
theorem physical_metric {form : GramForm Rational} (positive : form.Positive)
    {scale : RationalFunction 2} {map : RationalMap} (initial : Rational)
    (normalizer : RationalMap.Horizontal (normalizerMap scale map initial) 0)
    {normalizerStart normalizerStop : Rational}
    (normalizerPrepared : RationalCurve.Turning.Prepared normalizer.curve normalizerStart normalizerStop)
    {rotationCurve : RationalCurve} {start stop : Rational}
    (rotation : RationalCurve.Turning.Prepared rotationCurve start stop) (vector : Point Rational)
    (target : RationalMap.Horizontal
      (physicalMap form (normalizerPrepared.rationalMap 0) (rotation.rationalMap 0) vector) 0)
    (time : Rational) (mapDefined : map.Defined ⟨time, 0⟩)
    (scaleDefined : scale.Defined (Point.environment (map.eval ⟨time, 0⟩)))
    (nonzero : scale.eval (Point.environment (map.eval ⟨time, 0⟩)) ≠ 0)
    (rotationDefined : rotationCurve.denominatorAt time ≠ 0) :
    ((Field.conformalGram form (RationalFunction.mul scale scale)).formAt (map.eval ⟨time, 0⟩)).quadrance
      ⟨(target.curve.point time).re, (target.curve.point time).im⟩ =
        initial * initial *
          (⟨(rotationCurve.point time).re, (rotationCurve.point time).im⟩ :
            Pair Rational form.determinant).norm * form.quadrance vector := by
  have normalizerDomain := normalizer_defined scale map initial ⟨time, 0⟩ mapDefined scaleDefined nonzero
  have normalizerDefined := normalizer.defined time normalizerDomain
  have scalar := normalizer.point time normalizerDomain
  rewrite [normalizer_eval scale map initial ⟨time, 0⟩ mapDefined scaleDefined nonzero] at scalar
  have actual := physical_point form normalizerPrepared rotation vector target time normalizerDefined rotationDefined
  rewrite [scalar] at actual
  have position := congrArg (fun value : Canonical => (⟨value.re, value.im⟩ : Point Rational)) actual
  rewrite [position]
  exact action_metric form positive scale (map.eval ⟨time, 0⟩) initial _ vector nonzero

/-- The same first-axis Gram turn preserves actual linear coordinate variations. -/
private theorem first_linear (form : GramForm Rational) (first second : Rational)
    (left right : Point Rational) :
    form.turn ⟨1, 0⟩ ⟨first * left.x + second * right.x, first * left.y + second * right.y⟩ =
      Pair.scale first (form.turn ⟨1, 0⟩ left) + Pair.scale second (form.turn ⟨1, 0⟩ right) := by
  apply Pair.ext
  all_goals
    dsimp only [GramForm.turn, GramForm.pairing, Point.Determinant.positionDeterminant, Pair.scale]
    simp only [Pair.add_re, Pair.add_im]
    ring1

/-- The original product variation cancels only the genuine scale derivative and ratio identities. -/
private theorem normalized_product {determinant : Rational} (rotation derivative vector : Pair Rational determinant)
    (scale ratio variation ratioDerivative angular initial : Rational)
    (ratio_eq : scale * ratio = initial) (variation_eq : scale * ratioDerivative + variation * ratio = 0) :
    Pair.scale scale (Pair.scale ratioDerivative (rotation * vector) + Pair.scale ratio (derivative * vector)) +
        Pair.scale variation (Pair.scale ratio (rotation * vector)) +
        (⟨0, angular⟩ : Pair Rational determinant) * Pair.scale scale (Pair.scale ratio (rotation * vector)) =
      Pair.scale initial ((derivative + (⟨0, angular⟩ : Pair Rational determinant) * rotation) * vector) := by
  have regroup : Pair.scale scale
      (Pair.scale ratioDerivative (rotation * vector) + Pair.scale ratio (derivative * vector)) +
        Pair.scale variation (Pair.scale ratio (rotation * vector)) +
        (⟨0, angular⟩ : Pair Rational determinant) * Pair.scale scale (Pair.scale ratio (rotation * vector)) =
      Pair.scale (scale * ratioDerivative + variation * ratio) (rotation * vector) +
        Pair.scale (scale * ratio)
          ((derivative + (⟨0, angular⟩ : Pair Rational determinant) * rotation) * vector) := by
    apply Pair.ext <;> simp only [Pair.add_re, Pair.add_im, Pair.mul_re, Pair.mul_im, Pair.scale] <;> ring1
  rewrite [regroup, ratio_eq, variation_eq]
  apply Pair.ext <;> simp only [Pair.add_re, Pair.add_im, Pair.scale] <;> ring1

/-- The actual physical quotient curve normalizes to the same supplied rotation's connection defect.

The retained normalizer is the original metric-scale quotient on the same
physical path. Its genuine quotient tangent derives scale cancellation.
Both preparations and the target Differential remain supplied original
owners; no physical differential equation or desired residual is an input.
-/
theorem physical_normalized_defect {form : GramForm Rational} (positive : form.Positive)
    {scale : RationalFunction 2} {map : RationalMap}
    (path : RationalMap.Horizontal map 0) (source : path.curve.Differential) (initial : Rational)
    (normalizer : RationalMap.Horizontal (normalizerMap scale map initial) 0)
    {normalizerStart normalizerStop : Rational}
    (normalizerPrepared : RationalCurve.Turning.Prepared normalizer.curve normalizerStart normalizerStop)
    {rotationCurve : RationalCurve} {start stop : Rational}
    (rotation : RationalCurve.Turning.Prepared rotationCurve start stop) (vector : Point Rational)
    (target : RationalMap.Horizontal
      (physicalMap form (normalizerPrepared.rationalMap 0) (rotation.rationalMap 0) vector) 0)
    (differential : target.curve.Differential) (time : Rational)
    {point : Point Rational}
    {admitted : (Field.conformalGram form (RationalFunction.mul scale scale)).Admitted point}
    {data : Field.Differential (Field.conformalGram form (RationalFunction.mul scale scale)) point admitted}
    (connection : Connection data) (pointOriginal : point = map.eval ⟨time, 0⟩)
    (mapDefined : map.Defined ⟨time, 0⟩)
    (scaleDefined : scale.Defined (Point.environment (map.eval ⟨time, 0⟩)))
    (nonzero : scale.eval (Point.environment (map.eval ⟨time, 0⟩)) ≠ 0)
    (rotationDefined : rotationCurve.denominatorAt time ≠ 0) :
    let factor := scale.eval (Point.environment (map.eval ⟨time, 0⟩))
    let velocity := source.tangent time
    let position := target.curve.point time
    let derivative := differential.tangent time
    let actual := connection.covariantDerivative ⟨velocity.re, velocity.im⟩
      ⟨position.re, position.im⟩ ⟨derivative.re, derivative.im⟩
    form.turn ⟨1, 0⟩ ⟨factor * actual.x, factor * actual.y⟩ =
      Pair.scale initial
        (((⟨(rotation.differential.tangent time).re, (rotation.differential.tangent time).im⟩ :
          Pair Rational form.determinant) +
            (⟨0, Square.Gram.angular form scale (map.eval ⟨time, 0⟩) ⟨velocity.re, velocity.im⟩⟩ :
              Pair Rational form.determinant) *
                ⟨(rotationCurve.point time).re, (rotationCurve.point time).im⟩) * form.turn ⟨1, 0⟩ vector) := by
  cases pointOriginal
  let factor := scale.eval (Point.environment (map.eval ⟨time, 0⟩))
  let velocity : Point Rational := ⟨(source.tangent time).re, (source.tangent time).im⟩
  let variation := Square.variation scale (map.eval ⟨time, 0⟩) velocity
  let ratio := initial / factor
  let ratioDerivative := -(initial * variation) / (factor * factor)
  let r : Pair Rational form.determinant := ⟨(rotationCurve.point time).re, (rotationCurve.point time).im⟩
  let dr : Pair Rational form.determinant :=
    ⟨(rotation.differential.tangent time).re, (rotation.differential.tangent time).im⟩
  let coordinates := form.turn ⟨1, 0⟩ vector
  let position : Point Rational := ⟨(target.curve.point time).re, (target.curve.point time).im⟩
  let derivative : Point Rational := ⟨(differential.tangent time).re, (differential.tangent time).im⟩
  have normalizerDomain := normalizer_defined scale map initial ⟨time, 0⟩ mapDefined scaleDefined nonzero
  have normalizerDefined := normalizer.defined time normalizerDomain
  have scalar := normalizer.point time normalizerDomain
  rewrite [normalizer_eval scale map initial ⟨time, 0⟩ mapDefined scaleDefined nonzero] at scalar
  have scalarDerivative := normalizer_tangent path source initial normalizer normalizerPrepared.differential
    time mapDefined scaleDefined nonzero
  have pointReading := physical_point form normalizerPrepared rotation vector target time
    normalizerDefined rotationDefined
  have derivativeReading := physical_tangent form normalizerPrepared rotation vector target differential time
    normalizerDefined rotationDefined
  rewrite [scalar] at pointReading derivativeReading
  rewrite [scalarDerivative] at derivativeReading
  have pointEq : position = action form r ratio vector :=
    congrArg (fun value : Canonical => (⟨value.re, value.im⟩ : Point Rational)) pointReading
  have derivativeEq : derivative =
      ⟨(action form r ratioDerivative vector).x + (action form dr ratio vector).x,
        (action form r ratioDerivative vector).y + (action form dr ratio vector).y⟩ :=
    congrArg (fun value : Canonical => (⟨value.re, value.im⟩ : Point Rational)) derivativeReading
  have pointCoordinates : form.turn ⟨1, 0⟩ position = Pair.scale ratio (r * coordinates) := by
    rewrite [pointEq]
    exact action_coordinates form positive r ratio vector
  have derivativeCoordinates : form.turn ⟨1, 0⟩ derivative =
      Pair.scale ratioDerivative (r * coordinates) + Pair.scale ratio (dr * coordinates) := by
    have joined := first_linear form 1 1 (action form r ratioDerivative vector) (action form dr ratio vector)
    simp only [Fraction.Field.one_mul] at joined
    rewrite [derivativeEq]
    apply joined.trans
    rewrite [action_coordinates form positive r ratioDerivative vector,
      action_coordinates form positive dr ratio vector]
    apply Pair.ext <;> simp only [Pair.add_re, Pair.add_im, Pair.scale] <;> ring1
  have actual := Square.Gram.normalized_covariantDerivative (form := form) (scale := scale) (data := data)
    connection positive velocity position derivative scaleDefined nonzero
  change form.turn ⟨1, 0⟩
    ⟨factor * (connection.covariantDerivative velocity position derivative).x,
      factor * (connection.covariantDerivative velocity position derivative).y⟩ =
    form.turn ⟨1, 0⟩
      ⟨factor * derivative.x + variation * position.x, factor * derivative.y + variation * position.y⟩ +
      (⟨0, Square.Gram.angular form scale (map.eval ⟨time, 0⟩) velocity⟩ : Pair Rational form.determinant) *
        Pair.scale factor (form.turn ⟨1, 0⟩ position) at actual
  rewrite [first_linear, pointCoordinates, derivativeCoordinates] at actual
  have cancel := Fraction.Field.mul_inv_cancel factor nonzero
  have ratio_eq : factor * ratio = initial := by
    dsimp only [ratio]
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    calc
      _ = initial * (factor * factor⁻¹) := by ring1
      _ = _ := by rewrite [cancel]; ring1
  have variation_eq : factor * ratioDerivative + variation * ratio = 0 := by
    dsimp only [ratioDerivative, ratio]
    simp only [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_mul_direct]
    calc
      _ = initial * variation * factor⁻¹ * (1 - factor * factor⁻¹) := by ring1
      _ = _ := by rewrite [cancel]; ring1
  exact actual.trans (normalized_product r dr coordinates factor ratio variation ratioDerivative
    (Square.Gram.angular form scale (map.eval ⟨time, 0⟩) velocity) initial ratio_eq variation_eq)

/-- The same scaled first-axis Gram coordinates read the actual scalar-Gram metric quadrance. -/
private theorem metric_norm (form : GramForm Rational) (scale : RationalFunction 2)
    (point vector : Point Rational) :
    (form.turn ⟨1, 0⟩
      ⟨scale.eval (Point.environment point) * vector.x, scale.eval (Point.environment point) * vector.y⟩).norm =
        form.matrix.a * ((Field.conformalGram form (RationalFunction.mul scale scale)).formAt point).quadrance
          vector := by
  rewrite [form.turn_norm, form.quadrance_scale, Field.ConformalGram.formAt, RationalFunction.eval_mul]
  dsimp only [GramForm.quadrance, GramForm.pairing, GramForm.ofCoefficients, GramForm.ofMatrix]
  rewrite [form.symmetric]
  ring1

/-- The physical quotient curve's actual metric residual is the same retained quadratic rotation defect.

The original connection and metric Differential remain supplied at their
actual source point. The quotient-derived normalization and the first-axis
Gram norm cancel only the positive principal minor, preserving the original
determinant and physical scalar density.
-/
theorem physical_covariant_quadrance {form : GramForm Rational} (positive : form.Positive)
    {scale : RationalFunction 2} {map : RationalMap}
    (path : RationalMap.Horizontal map 0) (source : path.curve.Differential) (initial : Rational)
    (normalizer : RationalMap.Horizontal (normalizerMap scale map initial) 0)
    {normalizerStart normalizerStop : Rational}
    (normalizerPrepared : RationalCurve.Turning.Prepared normalizer.curve normalizerStart normalizerStop)
    {rotationCurve : RationalCurve} {start stop : Rational}
    (rotation : RationalCurve.Turning.Prepared rotationCurve start stop) (vector : Point Rational)
    (target : RationalMap.Horizontal
      (physicalMap form (normalizerPrepared.rationalMap 0) (rotation.rationalMap 0) vector) 0)
    (differential : target.curve.Differential) (time : Rational)
    {point : Point Rational}
    {admitted : (Field.conformalGram form (RationalFunction.mul scale scale)).Admitted point}
    {data : Field.Differential (Field.conformalGram form (RationalFunction.mul scale scale)) point admitted}
    (connection : Connection data) (pointOriginal : point = map.eval ⟨time, 0⟩)
    (mapDefined : map.Defined ⟨time, 0⟩)
    (scaleDefined : scale.Defined (Point.environment (map.eval ⟨time, 0⟩)))
    (nonzero : scale.eval (Point.environment (map.eval ⟨time, 0⟩)) ≠ 0)
    (rotationDefined : rotationCurve.denominatorAt time ≠ 0) :
    let velocity := source.tangent time
    let position := target.curve.point time
    let derivative := differential.tangent time
    let actual := connection.covariantDerivative ⟨velocity.re, velocity.im⟩
      ⟨position.re, position.im⟩ ⟨derivative.re, derivative.im⟩
    data.form.quadrance actual =
      initial * initial *
        (((⟨(rotation.differential.tangent time).re, (rotation.differential.tangent time).im⟩ :
          Pair Rational form.determinant) +
            (⟨0, Square.Gram.angular form scale (map.eval ⟨time, 0⟩) ⟨velocity.re, velocity.im⟩⟩ :
              Pair Rational form.determinant) *
                ⟨(rotationCurve.point time).re, (rotationCurve.point time).im⟩).norm) * form.quadrance vector := by
  cases pointOriginal
  have reading := physical_normalized_defect positive path source initial normalizer normalizerPrepared
    rotation vector target differential time connection rfl mapDefined scaleDefined nonzero rotationDefined
  have norm := congrArg Pair.norm reading
  rewrite [metric_norm, Pair.norm_scale, Pair.norm_mul, form.turn_norm] at norm
  have axis : form.quadrance (⟨1, 0⟩ : Point Rational) = form.matrix.a := by
    dsimp only [GramForm.quadrance, GramForm.pairing]; ring1
  rewrite [axis] at norm
  dsimp only
  rewrite [data.form_eq]
  apply Fraction.Field.mul_right_cancel_of_ne positive.1.ne'
  calc
    _ = form.matrix.a *
      ((Field.conformalGram form (RationalFunction.mul scale scale)).formAt (map.eval ⟨time, 0⟩)).quadrance
        (connection.covariantDerivative ⟨(source.tangent time).re, (source.tangent time).im⟩
          ⟨(target.curve.point time).re, (target.curve.point time).im⟩
          ⟨(differential.tangent time).re, (differential.tangent time).im⟩) := by ring1
    _ = _ := norm
    _ = _ := by ring1

/-- Actual coefficient variation pays the original physical quadratic-step metric residual.

The supplied original circle and physical quotient Differential derive the
full determinant-valued freezing defect. Both original metric and source
owners remain explicit. The scalar variation bound can be supplied by a
retained rational coefficient secant; no transport or curvature comparison
is assumed.
-/
theorem physical_covariant_le {form : GramForm Rational} (positive : form.Positive)
    (circle : (Circle.quadratic form.determinant).Differential)
    {scale : RationalFunction 2} {map : RationalMap}
    (path : RationalMap.Horizontal map 0) (source : path.curve.Differential) (initial : Rational)
    (normalizer : RationalMap.Horizontal (normalizerMap scale map initial) 0)
    {normalizerStart normalizerStop : Rational}
    (normalizerPrepared : RationalCurve.Turning.Prepared normalizer.curve normalizerStart normalizerStop)
    (frozen start : Rational) {stop : Rational}
    (rotation : RationalCurve.Turning.Prepared (Step.Gram.rotation form.determinant frozen start) start stop)
    (vector : Point Rational)
    (target : RationalMap.Horizontal
      (physicalMap form (normalizerPrepared.rationalMap 0) (rotation.rationalMap 0) vector) 0)
    (differential : target.curve.Differential) (time : Rational)
    {point : Point Rational}
    {admitted : (Field.conformalGram form (RationalFunction.mul scale scale)).Admitted point}
    {data : Field.Differential (Field.conformalGram form (RationalFunction.mul scale scale)) point admitted}
    (connection : Connection data) (pointOriginal : point = map.eval ⟨time, 0⟩)
    (mapDefined : map.Defined ⟨time, 0⟩)
    (scaleDefined : scale.Defined (Point.environment (map.eval ⟨time, 0⟩)))
    (nonzero : scale.eval (Point.environment (map.eval ⟨time, 0⟩)) ≠ 0)
    (bound : Rational)
    (variationBound : (Square.Gram.angular form scale (map.eval ⟨time, 0⟩)
      ⟨(source.tangent time).re, (source.tangent time).im⟩ - frozen) ^ 2 ≤ bound) :
    let velocity := source.tangent time
    let position := target.curve.point time
    let derivative := differential.tangent time
    data.form.quadrance (connection.covariantDerivative ⟨velocity.re, velocity.im⟩
      ⟨position.re, position.im⟩ ⟨derivative.re, derivative.im⟩) ≤
      2 * initial ^ 2 * form.determinant *
        (bound + form.determinant ^ 2 * frozen ^ 2 * (-frozen * (time - start) / 2) ^ 4) *
          form.quadrance vector := by
  have actual := physical_covariant_quadrance positive path source initial normalizer normalizerPrepared
    rotation vector target differential time connection pointOriginal mapDefined scaleDefined nonzero
    (rotation_defined positive.2 frozen start time)
  dsimp only at actual ⊢
  rewrite [actual]
  have bounded := rotation_defect_le positive.2 circle frozen start rotation.differential time
    (Square.Gram.angular form scale (map.eval ⟨time, 0⟩)
      ⟨(source.tangent time).re, (source.tangent time).im⟩) bound variationBound
  have scaleNonnegative : 0 ≤ initial * initial := (Arithmetic.sq_nonneg_direct initial).trans_eq (by ring1)
  have scaled := Arithmetic.mul_le_mul_of_nonneg_left_direct bounded scaleNonnegative
  have physical := Arithmetic.mul_le_mul_of_nonneg_right_direct scaled (form.quadrance_nonneg positive vector)
  exact physical.trans_eq (by ring1)

/-- Construct the actual fixed-Gram connection coefficient on the same retained physical parameter map.

The same scale partials and actual map-coordinate derivatives supply both
linear terms. The denominator retains the original Gram determinant and
physical scale, with no unit-parameter substitution.
-/
@[expose] def angularMap (form : GramForm Rational) (scale : RationalFunction 2) (map : RationalMap) :
    RationalFunction 2 :=
  let first := (scale.derivative 0).compose (Point.environment map)
  let second := (scale.derivative 1).compose (Point.environment map)
  let horizontal := RationalFunction.sub
    (RationalFunction.mul (RationalFunction.constant form.matrix.b) first)
    (RationalFunction.mul (RationalFunction.constant form.matrix.a) second)
  let vertical := RationalFunction.sub
    (RationalFunction.mul (RationalFunction.constant form.matrix.d) first)
    (RationalFunction.mul (RationalFunction.constant form.matrix.b) second)
  let numerator := RationalFunction.add (RationalFunction.mul horizontal (map.x.derivative 0))
    (RationalFunction.mul vertical (map.y.derivative 0))
  let denominator := RationalFunction.mul (RationalFunction.constant form.determinant)
    (scale.compose (Point.environment map))
  RationalFunction.div numerator denominator

/-- The original map and scale domains certify both retained composed scale partials. -/
private theorem gradient_domain (scale : RationalFunction 2) (map : RationalMap) (point : Point Rational)
    (mapDefined : map.Defined point) (scaleDefined : scale.Defined (Point.environment (map.eval point))) :
    ((scale.derivative 0).compose (Point.environment map)).Defined (Point.environment point) ∧
      ((scale.derivative 1).compose (Point.environment map)).Defined (Point.environment point) :=
  ⟨composed_defined _ map point mapDefined (RationalFunction.defined_derivative 0 _ _ scaleDefined),
    composed_defined _ map point mapDefined (RationalFunction.defined_derivative 1 _ _ scaleDefined)⟩

/-- The actual positive Gram determinant and nonzero physical scale exclude the same coefficient quotient's poles. -/
theorem angularMap_defined {form : GramForm Rational} (positive : form.Positive)
    (scale : RationalFunction 2) (map : RationalMap) (point : Point Rational)
    (mapDefined : map.Defined point) (scaleDefined : scale.Defined (Point.environment (map.eval point)))
    (nonzero : scale.eval (Point.environment (map.eval point)) ≠ 0) :
    (angularMap form scale map).Defined (Point.environment point) := by
  have gradient := gradient_domain scale map point mapDefined scaleDefined
  apply RationalFunction.defined_div
  · apply RationalFunction.defined_add
    · apply RationalFunction.defined_mul
      · exact RationalFunction.defined_sub _ _ _
          (RationalFunction.defined_mul _ _ _ (RationalFunction.defined_constant _ _) gradient.1)
          (RationalFunction.defined_mul _ _ _ (RationalFunction.defined_constant _ _) gradient.2)
      · exact RationalFunction.defined_derivative _ _ _ mapDefined.1
    · apply RationalFunction.defined_mul
      · exact RationalFunction.defined_sub _ _ _
          (RationalFunction.defined_mul _ _ _ (RationalFunction.defined_constant _ _) gradient.1)
          (RationalFunction.defined_mul _ _ _ (RationalFunction.defined_constant _ _) gradient.2)
      · exact RationalFunction.defined_derivative _ _ _ mapDefined.2
  · rewrite [RationalFunction.eval_mul, RationalFunction.eval_constant,
      composition_reading scale map point mapDefined scaleDefined]
    exact Fraction.Field.mul_ne_zero_direct positive.2.ne' nonzero

/-- Actual source quotient tangents and scale partials derive the retained Gram connection coefficient.

The original supplied source Differential remains the velocity owner. The
map coefficient and the compatible-connection generator are compared by
actual quotient and chain readbacks, without a prescribed coefficient.
-/
theorem angularMap_eval {form : GramForm Rational} (positive : form.Positive)
    (scale : RationalFunction 2) {map : RationalMap}
    (path : RationalMap.Horizontal map 0) (source : path.curve.Differential) (time : Rational)
    (mapDefined : map.Defined ⟨time, 0⟩)
    (scaleDefined : scale.Defined (Point.environment (map.eval ⟨time, 0⟩)))
    (nonzero : scale.eval (Point.environment (map.eval ⟨time, 0⟩)) ≠ 0) :
    (angularMap form scale map).eval (Point.environment (⟨time, 0⟩ : Point Rational)) =
      Square.Gram.angular form scale (map.eval ⟨time, 0⟩)
        ⟨(source.tangent time).re, (source.tangent time).im⟩ := by
  have gradient := gradient_domain scale map (⟨time, 0⟩ : Point Rational) mapDefined scaleDefined
  have horizontal := RationalFunction.defined_sub _ _ _
    (RationalFunction.defined_mul _ _ _ (RationalFunction.defined_constant _ form.matrix.b) gradient.1)
    (RationalFunction.defined_mul _ _ _ (RationalFunction.defined_constant _ form.matrix.a) gradient.2)
  have vertical := RationalFunction.defined_sub _ _ _
    (RationalFunction.defined_mul _ _ _ (RationalFunction.defined_constant _ form.matrix.d) gradient.1)
    (RationalFunction.defined_mul _ _ _ (RationalFunction.defined_constant _ form.matrix.b) gradient.2)
  have denominator := RationalFunction.defined_mul _ _ _
    (RationalFunction.defined_constant _ form.determinant)
    (composed_defined scale map (⟨time, 0⟩ : Point Rational) mapDefined scaleDefined)
  have denominatorNonzero :
      (RationalFunction.mul (RationalFunction.constant form.determinant)
        (scale.compose (Point.environment map))).eval (Point.environment (⟨time, 0⟩ : Point Rational)) ≠ 0 := by
    rewrite [RationalFunction.eval_mul, RationalFunction.eval_constant,
      composition_reading scale map (⟨time, 0⟩ : Point Rational) mapDefined scaleDefined]
    exact Fraction.Field.mul_ne_zero_direct positive.2.ne' nonzero
  dsimp only [angularMap]
  rewrite [RationalFunction.eval_div _ _ _ denominator denominatorNonzero,
    RationalFunction.eval_add _ _ _
      (RationalFunction.defined_mul _ _ _ horizontal (RationalFunction.defined_derivative _ _ _ mapDefined.1))
      (RationalFunction.defined_mul _ _ _ vertical (RationalFunction.defined_derivative _ _ _ mapDefined.2)),
    RationalFunction.eval_mul, RationalFunction.eval_mul,
    RationalFunction.eval_sub _ _ _
      (RationalFunction.defined_mul _ _ _ (RationalFunction.defined_constant _ _) gradient.1)
      (RationalFunction.defined_mul _ _ _ (RationalFunction.defined_constant _ _) gradient.2),
    RationalFunction.eval_sub _ _ _
      (RationalFunction.defined_mul _ _ _ (RationalFunction.defined_constant _ _) gradient.1)
      (RationalFunction.defined_mul _ _ _ (RationalFunction.defined_constant _ _) gradient.2)]
  simp only [RationalFunction.eval_mul, RationalFunction.eval_constant]
  rewrite [composition_reading _ map _ mapDefined (RationalFunction.defined_derivative 0 _ _ scaleDefined),
    composition_reading _ map _ mapDefined (RationalFunction.defined_derivative 1 _ _ scaleDefined),
    composition_reading scale map _ mapDefined scaleDefined, horizontal_tangent path source time mapDefined]
  dsimp only [Square.Gram.angular]
  simp only [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_mul_direct]
  ring1

/-- Restrict the original fixed-Gram connection quotient on the same actual parameter line. -/
@[expose] def angularExpression (form : GramForm Rational) (scale : RationalFunction 2) (map : RationalMap) :
    Purelib.RationalFunctions.Ascending.Rational.Basic.RationalPolynomial :=
  (angularMap form scale map).horizontal 0

/-- The retained fixed-Gram parameter expression has the same genuine original scale and map domains. -/
theorem angularExpression_defined {form : GramForm Rational} (positive : form.Positive)
    (scale : RationalFunction 2) (map : RationalMap) (time : Rational)
    (mapDefined : map.Defined ⟨time, 0⟩)
    (scaleDefined : scale.Defined (Point.environment (map.eval ⟨time, 0⟩)))
    (nonzero : scale.eval (Point.environment (map.eval ⟨time, 0⟩)) ≠ 0) :
    (angularExpression form scale map).Defined (Gaussian.Cast.Path.ofCoordinate time) :=
  ((angularMap form scale map).horizontal_defined 0 time).mpr
    (angularMap_defined positive scale map _ mapDefined scaleDefined nonzero)

/-- The same retained rational parameter expression reads its actual original source's Gram coefficient. -/
theorem angularExpression_eval {form : GramForm Rational} (positive : form.Positive)
    (scale : RationalFunction 2) {map : RationalMap}
    (path : RationalMap.Horizontal map 0) (source : path.curve.Differential) (time : Rational)
    (mapDefined : map.Defined ⟨time, 0⟩)
    (scaleDefined : scale.Defined (Point.environment (map.eval ⟨time, 0⟩)))
    (nonzero : scale.eval (Point.environment (map.eval ⟨time, 0⟩)) ≠ 0) :
    (angularExpression form scale map).eval (Gaussian.Cast.Path.ofCoordinate time) =
      (⟨Square.Gram.angular form scale (map.eval ⟨time, 0⟩)
        ⟨(source.tangent time).re, (source.tangent time).im⟩, 0⟩ : Canonical) := by
  dsimp only [Gaussian.Cast.Path.ofCoordinate]
  rewrite [angularExpression, RationalFunction.horizontal_eval (angularMap form scale map) 0 time
    (angularMap_defined positive scale map _ mapDefined scaleDefined nonzero)]
  change (⟨(angularMap form scale map).eval (Point.environment (⟨time, 0⟩ : Point Rational)), 0⟩ : Canonical) = _
  rewrite [angularMap_eval positive scale path source time mapDefined scaleDefined nonzero]
  rfl

/-- The original Gram-coordinate inverse realizes multiplication by the supplied quadratic pair on physical vectors.

The off-diagonal coefficients and cached determinant remain those of the
same original Gram form. Its determinant identity cancels every division,
so these four rational coefficients need no square-root representation.
-/
@[expose] def vectorMatrix (form : GramForm Rational) (rotation : Pair Rational form.determinant) : Matrix Rational :=
  ⟨rotation.re - form.matrix.b * rotation.im, -form.matrix.d * rotation.im,
    form.matrix.a * rotation.im, rotation.re + form.matrix.b * rotation.im⟩

/-- The first-axis coefficient calculation retains the exact original Gram determinant. -/
private theorem vectorMatrix_first (a b c determinant re im x y : Rational)
    (original : determinant = a * c - b * b) :
    a * ((re - b * im) * x + (-c * im) * y) + b * ((a * im) * x + (re + b * im) * y) =
      re * (a * x + b * y) - determinant * im * y := by
  rewrite [original]
  ring1

/-- The same matrix reads actual quadratic multiplication through the original first-axis Gram normalization. -/
theorem vectorMatrix_coordinates (form : GramForm Rational) (rotation : Pair Rational form.determinant)
    (vector : Point Rational) :
    form.turn ⟨1, 0⟩ (Point.Vector.transform (vectorMatrix form rotation) vector) =
      rotation * form.turn ⟨1, 0⟩ vector := by
  rewrite [first_coordinates, first_coordinates]
  apply Pair.ext
  · exact vectorMatrix_first form.matrix.a form.matrix.b form.matrix.d form.determinant
      rotation.re rotation.im vector.x vector.y form.determinant_coordinate
  · dsimp only [vectorMatrix, Point.Vector.transform, Pair.mul_im]
    ring1

/-- The computed physical matrix agrees with the original Gram action for every vector, including zero. -/
theorem vectorMatrix_apply (form : GramForm Rational) (positive : form.Positive)
    (rotation : Pair Rational form.determinant) (vector : Point Rational) :
    Point.Vector.transform (vectorMatrix form rotation) vector = action form rotation 1 vector := by
  have coordinates := vectorMatrix_coordinates form rotation vector
  have actual := action_coordinates form positive rotation 1 vector
  have identity : Pair.scale (1 : Rational) (rotation * form.turn ⟨1, 0⟩ vector) =
      rotation * form.turn ⟨1, 0⟩ vector := by
    apply Pair.ext <;> dsimp only [Pair.scale] <;> ring1
  have same := coordinates.trans (actual.trans identity).symm
  rewrite [first_coordinates, first_coordinates] at same
  have y := congrArg Pair.im same
  have x := congrArg Pair.re same
  dsimp only at x y
  apply Point.ext
  · apply Fraction.Field.mul_right_cancel_of_ne positive.1.ne'
    calc
      _ = (form.matrix.a * (Point.Vector.transform (vectorMatrix form rotation) vector).x +
        form.matrix.b * (Point.Vector.transform (vectorMatrix form rotation) vector).y) -
          form.matrix.b * (Point.Vector.transform (vectorMatrix form rotation) vector).y := by ring1
      _ = _ := by rewrite [x, y]; ring1
  · exact y

/-- Physical quadrance of the computed matrix is the original quadratic norm times the original Gram quadrance. -/
theorem vectorMatrix_quadrance (form : GramForm Rational) (positive : form.Positive)
    (rotation : Pair Rational form.determinant) (vector : Point Rational) :
    form.quadrance (Point.Vector.transform (vectorMatrix form rotation) vector) =
      rotation.norm * form.quadrance vector := by
  rewrite [vectorMatrix_apply form positive rotation vector, action_quadrance form positive rotation 1 vector]
  ring1

/-- The physical matrix determinant is the same retained parameter-valued norm. -/
theorem vectorMatrix_determinant (form : GramForm Rational) (rotation : Pair Rational form.determinant) :
    (vectorMatrix form rotation).determinant = rotation.norm := by
  have identity (a b c determinant re im : Rational) (original : determinant = a * c - b * b) :
      (re - b * im) * (re + b * im) - (-c * im) * (a * im) = re * re + determinant * im * im := by
    rewrite [original]
    ring1
  exact identity form.matrix.a form.matrix.b form.matrix.d form.determinant rotation.re rotation.im
    form.determinant_coordinate

/-- Scaling the same original quadratic rotation is exactly the original physical action's scalar ratio. -/
theorem action_scaled_rotation (form : GramForm Rational) (rotation : Pair Rational form.determinant)
    (ratio : Rational) (vector : Point Rational) :
    action form (Pair.scale ratio rotation) 1 vector = action form rotation ratio vector := by
  apply Point.ext
  · dsimp only [action, Pair.scale, Pair.mul_re, Pair.mul_im]
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  · dsimp only [action, Pair.scale, Pair.mul_re, Pair.mul_im]
    ring1

/-- The physical matrix multiplication is the genuine determinant-valued multiplication of its same retained pairs. -/
theorem vectorMatrix_product (form : GramForm Rational) (first last : Pair Rational form.determinant) :
    vectorMatrix form (first * last) = Matrix.mul (vectorMatrix form first) (vectorMatrix form last) := by
  have scalar (a b c determinant re im real imag : Rational) (original : determinant = a * c - b * b) :
      (⟨(re * real - determinant * im * imag) - b * (re * imag + im * real),
        -c * (re * imag + im * real), a * (re * imag + im * real),
        (re * real - determinant * im * imag) + b * (re * imag + im * real)⟩ : Matrix Rational) =
      Matrix.mul ⟨re - b * im, -c * im, a * im, re + b * im⟩
        ⟨real - b * imag, -c * imag, a * imag, real + b * imag⟩ := by
    subst determinant
    apply Matrix.ext <;> dsimp only [Matrix.mul] <;> ring1
  exact scalar form.matrix.a form.matrix.b form.matrix.d form.determinant first.re first.im last.re last.im
    form.determinant_coordinate

/-- Two physical matrix readings differ by the original action of their same quadratic-pair difference. -/
theorem vectorMatrix_difference (form : GramForm Rational) (first last : Pair Rational form.determinant)
    (vector : Point Rational) :
    (⟨(Point.Vector.transform (vectorMatrix form first) vector).x -
      (Point.Vector.transform (vectorMatrix form last) vector).x,
      (Point.Vector.transform (vectorMatrix form first) vector).y -
      (Point.Vector.transform (vectorMatrix form last) vector).y⟩ : Point Rational) =
        Point.Vector.transform (vectorMatrix form (first - last)) vector := by
  apply Point.ext <;> dsimp only [vectorMatrix, Point.Vector.transform] <;>
    simp only [Pair.sub_re, Pair.sub_im] <;> ring1

/-- Parameter one preserves the complete original Gaussian frozen-rotation curve.

The same retained half-angle polynomial precomposes the original circle
identity. This equality constructs neither a new rotation nor a transport bank.
-/
theorem rotation_one (frozen start : Rational) : rotation 1 frozen start = Step.rotation frozen start :=
  congrArg (fun curve : RationalCurve => curve.precompose (Step.parameter frozen start)) Circle.quadratic_one

end Gram

namespace Values

/-- A supplied rotation's original identity endpoint gives the same cached physical step its identity endpoint.

The actual retained normalizer and rotation supply their separate denominator
domains. The original metric-scale value cancels its same initial value;
no curve, differential or alternate rotation is constructed.
-/
theorem initial_point_of_rotation
    {scale : RationalFunction 2} {map : RationalMap} {initial frozen start : Rational}
    {rotationFactory : Rational → Rational → RationalCurve}
    (values : Values scale map initial frozen start rotationFactory)
    (mapDefined : map.Defined ⟨start, 0⟩)
    (scaleDefined : scale.Defined (Point.environment (map.eval ⟨start, 0⟩)))
    (nonzero : scale.eval (Point.environment (map.eval ⟨start, 0⟩)) ≠ 0)
    (initial_eq : initial = scale.eval (Point.environment (map.eval ⟨start, 0⟩)))
    (rotationDefined : values.rotation.denominatorAt start ≠ 0)
    (rotationInitial : values.rotation.point start = 1) : values.curve.point start = 1 := by
  have normalizerDefined := normalizer_defined scale map initial ⟨start, 0⟩ mapDefined scaleDefined nonzero
  rewrite [values.curve_eq, RationalCurve.point_mul _ _ _
    (values.normalizer.defined start normalizerDefined) rotationDefined,
    values.normalizer.point start normalizerDefined,
    normalizer_eval scale map initial ⟨start, 0⟩ mapDefined scaleDefined nonzero,
    rotationInitial, Gaussian.Basic.mul_one, initial_eq,
    Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.mul_inv_cancel _ nonzero]
  rfl

end Values

end Purelib.Geometry.Plane.Metric.Connection.Transport.Step

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Transport.Step

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Geometry.Plane.Point (RationalMap)
open Conformal

/-- The saved physical normalizer differentiates along a supplied genuine first jet of its original source map.

Both source partial equations concern the same map and physical time. The
retained normalizer and quotient differential remain operands; the source
curve need not be identified with a different horizontal quotient owner.
-/
theorem normalizer_tangent_of_jet {scale : RationalFunction 2} {map : RationalMap} (initial : Rational)
    (normalizer : RationalMap.Horizontal (normalizerMap scale map initial) 0)
    (differential : normalizer.curve.Differential) (time : Rational) (velocity : Point Rational)
    (first : (map.x.derivative 0).eval (Point.environment (⟨time, 0⟩ : Point Rational)) = velocity.x)
    (second : (map.y.derivative 0).eval (Point.environment (⟨time, 0⟩ : Point Rational)) = velocity.y)
    (mapDefined : map.Defined ⟨time, 0⟩)
    (defined : scale.Defined (Point.environment (map.eval ⟨time, 0⟩)))
    (nonzero : scale.eval (Point.environment (map.eval ⟨time, 0⟩)) ≠ 0) :
    differential.tangent time =
      ⟨-(initial * Square.variation scale (map.eval ⟨time, 0⟩) velocity) /
        (scale.eval (Point.environment (map.eval ⟨time, 0⟩)) *
          scale.eval (Point.environment (map.eval ⟨time, 0⟩))), 0⟩ := by
  rewrite [horizontal_tangent normalizer differential time
    (normalizer_defined scale map initial _ mapDefined defined nonzero)]
  apply Gaussian.Basic.ext
  · change (((RationalFunction.div (RationalFunction.constant initial) scale).compose _).derivative 0).eval _ = _
    rewrite [composition_partial _ map _ mapDefined (RationalFunction.defined_div _ _ _
      (RationalFunction.defined_constant _ _) nonzero),
      RationalFunction.derivative_eval_div _ _ _ _ (RationalFunction.defined_constant _ _) defined nonzero,
      RationalFunction.derivative_eval_div _ _ _ _ (RationalFunction.defined_constant _ _) defined nonzero,
      RationalFunction.derivative_eval_constant, RationalFunction.derivative_eval_constant,
      RationalFunction.eval_constant, first, second]
    dsimp only [Square.variation]
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  · exact RationalFunction.derivative_eval_constant _ _ _

namespace Values

/-- The original physical product jet follows from the same retained source-map jet and factor caches.

The genuine source first partials, normalizer differential and rotation
and product differentials are supplied independently. No second source
curve, derivative bank or desired covariant equation is constructed.
-/
theorem tangent_of_jet {scale : RationalFunction 2} {map : RationalMap} {initial frozen start : Rational}
    (values : Values scale map initial frozen start) (circleDifferential : (Circle.circle 1).Differential)
    (time : Rational) (velocity : Point Rational)
    (first : (map.x.derivative 0).eval (Point.environment (⟨time, 0⟩ : Point Rational)) = velocity.x)
    (second : (map.y.derivative 0).eval (Point.environment (⟨time, 0⟩ : Point Rational)) = velocity.y)
    (mapDefined : map.Defined ⟨time, 0⟩)
    (defined : scale.Defined (Point.environment (map.eval ⟨time, 0⟩)))
    (nonzero : scale.eval (Point.environment (map.eval ⟨time, 0⟩)) ≠ 0) :
    values.differential.tangent time =
      (⟨-(initial * Square.variation scale (map.eval ⟨time, 0⟩) velocity) /
        (scale.eval (Point.environment (map.eval ⟨time, 0⟩)) *
          scale.eval (Point.environment (map.eval ⟨time, 0⟩))), 0⟩ : Canonical) *
        (Step.rotation frozen start).point time +
      (⟨initial / scale.eval (Point.environment (map.eval ⟨time, 0⟩)), 0⟩ : Canonical) *
        ((⟨0, -frozen / ((-frozen * (time - start) / 2) ^ 2 + 1)⟩ : Canonical) *
          (Step.rotation frozen start).point time) := by
  have normalizerDefined := normalizer_defined scale map initial _ mapDefined defined nonzero
  have rotationDefined : values.rotation.denominatorAt time ≠ 0 := by
    rewrite [values.rotation_eq]
    exact rotation_defined _ _ _
  have product := values.normalizerDifferential.tangent_mul values.rotationDifferential
    (values.differential.cast values.curve_eq) time
    (values.normalizer.defined time normalizerDefined) rotationDefined
  have rotated := rotation_tangent circleDifferential frozen start
    (values.rotationDifferential.cast values.rotation_eq) time
  rewrite [RationalCurve.Differential.cast_tangent] at rotated
  rewrite [RationalCurve.Differential.cast_tangent,
    normalizer_tangent_of_jet initial values.normalizer values.normalizerDifferential time velocity
      first second mapDefined defined nonzero,
    values.normalizer.point time normalizerDefined, normalizer_eval _ _ _ _ mapDefined defined nonzero,
    rotated, values.rotation_eq] at product
  exact product

end Values

end Purelib.Geometry.Plane.Metric.Connection.Transport.Step

end
