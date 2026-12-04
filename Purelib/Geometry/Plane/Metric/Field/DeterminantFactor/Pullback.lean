module

public import Purelib.Geometry.Plane.Metric.Field.DeterminantFactor
public import Purelib.Geometry.Plane.Metric.Field.Pullback
public import Purelib.Geometry.Plane.Metric.Field.Conformal
import Purelib.Polynomial.Multivariate.Sparse.Ring
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.LinearAlgebra.Coordinates2.Matrix
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Geometry.Plane.Point.Basic
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.RationalFunctions.Multivariate.Composition
import Purelib.RationalFunctions.Multivariate.Composition.Guarded
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Original supplied determinant densities under rational metric pullback

Both original density witnesses and their same positive parameter remain
inputs. The actual metric determinant transformation and density positivity
identify the signed coordinate factor; no square-root procedure is used.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Field.DeterminantFactor

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)

/-- Rational coefficient products preserve the conformal determinant square in the original finite tables.

The original sparse-ring operations compare the complete rational cross
products symbolically, without evaluating repeated closed convolutions.
-/
private theorem conformal_product_identity (density : RationalFunction 2)
    (jacobian : Matrix (RationalFunction 2)) :
    let product := Matrix.mul jacobian.transpose
      (Matrix.mul (Field.conformal density).matrixExpressions jacobian)
    (⟨product.a, product.b, product.d⟩ : Metric.Field).determinant.Identity
      (RationalFunction.mul
        (RationalFunction.mul (RationalFunction.mul jacobian.determinant density)
          (RationalFunction.mul jacobian.determinant density)) (RationalFunction.constant 1)) := by
  dsimp only [Field.conformal, Field.matrixExpressions, Matrix.mul, Matrix.transpose,
    Matrix.determinant, Field.determinant, RationalFunction.Identity, RationalFunction.sub,
    RationalFunction.add, RationalFunction.neg, RationalFunction.mul, RationalFunction.constant,
    RationalFunction.ofPolynomial, HAdd.hAdd, HSub.hSub, HMul.hMul, Add.add, Sub.sub, Mul.mul, Neg.neg,
    RationalFunction.instAdd, RationalFunction.instSub, RationalFunction.instMul, RationalFunction.instNeg]
  apply congrArg Sparse.terms
  rewrite [Sparse.constant_zero, Sparse.constant_one]
  have mul_spec (left right : Sparse Rational 2) : left.mul right = left * right := rfl
  have add_spec (left right : Sparse Rational 2) : left.add right = left + right := rfl
  have neg_spec (value : Sparse Rational 2) : value.neg = -value := rfl
  simp only [mul_spec, add_spec, neg_spec]
  ring1

/-- An actual conformal pullback has its genuine finite signed-density factorization.

The supplied composed field and density equations retain the original
pullback caches and Jacobian expression. Original finite sparse-ring
algebra proves the determinant square; no global density positivity,
source admission, inverse or region coverage is asserted.
-/
theorem Factorization.conformal_pullback {coefficient : RationalFunction 2}
    (pullback : Field.Pullback (Field.conformal coefficient) expressions)
    (composedDensity sourceDensity : RationalFunction 2)
    (composed_original : pullback.composed = Field.conformal composedDensity)
    (source_original : sourceDensity = RationalFunction.mul expressions.determinant composedDensity) :
    Factorization pullback.source 1 sourceDensity := by
  apply Factorization.ofIdentity (by decide)
  rewrite [source_original, expressions.determinant_eq, pullback.source_eq, pullback.product_eq, composed_original]
  exact conformal_product_identity _ _

/-- Unit original map coordinates retain unit denominators in every supplied formal Jacobian entry. -/
private theorem jacobian_unit {map : RationalMap} (expressions : RationalMap.Expressions map)
    (unit : ∀ index, (Point.environment map index).denominator = Sparse.constant 1) :
    expressions.jacobian.a.denominator = Sparse.constant 1 ∧
      expressions.jacobian.b.denominator = Sparse.constant 1 ∧
      expressions.jacobian.c.denominator = Sparse.constant 1 ∧
      expressions.jacobian.d.denominator = Sparse.constant 1 := by
  have entry (direction component : Fin 2) :
      ((expressions.first.get direction).get component).denominator = Sparse.constant 1 := by
    rewrite [expressions.first_eq]
    change Sparse.mul (Point.environment map component).denominator
      (Point.environment map component).denominator = Sparse.constant 1
    rewrite [unit component]
    exact one_mul _
  rewrite [expressions.jacobian_eq]
  exact ⟨entry 0 0, entry 1 0, entry 0 1, entry 1 1⟩

/-- The same supplied target factorization is preserved in the actual cached composed coefficient field. -/
private theorem composed_identity_of_unit_coordinates {metric : Field} {map : RationalMap}
    {expressions : RationalMap.Expressions map} {parameter : Rational} {density : RationalFunction 2}
    (factor : Factorization metric parameter density) (pullback : Field.Pullback metric expressions)
    (composedDensity : RationalFunction 2)
    (composed_original : composedDensity = density.compose (Point.environment map))
    (unit : ∀ index, (Point.environment map index).denominator = Sparse.constant 1) :
    pullback.composed.determinant.Identity
      (RationalFunction.mul (RationalFunction.mul composedDensity composedDensity)
        (RationalFunction.constant parameter)) := by
  have original := factor.identity.compose_of_unit_coordinates (Point.environment map) unit
  change ((RationalFunction.sub (RationalFunction.mul metric.xx metric.yy)
    (RationalFunction.mul metric.xy metric.xy)).compose _).Identity _ at original
  rewrite [RationalFunction.compose_sub_of_unit_coordinates _ _ _ unit,
    RationalFunction.compose_mul_of_unit_coordinates _ _ _ unit,
    RationalFunction.compose_mul_of_unit_coordinates _ _ _ unit,
    RationalFunction.compose_mul_of_unit_coordinates _ _ _ unit,
    RationalFunction.compose_mul_of_unit_coordinates _ _ _ unit,
    RationalFunction.compose_constant_of_unit_coordinates parameter _ unit] at original
  rewrite [← composed_original] at original
  rewrite [pullback.composed_eq]
  exact original

/-- Pull an arbitrary retained positive-parameter factorization through genuine unit-denominator map coordinates.

The original target and source metric caches, supplied formal Jacobian and
the independently retained composed and signed source densities remain the
inputs. Finite coefficient substitution and exact determinant padding derive
the source certificate without cancelling a possibly zero factor. This
asserts no density positivity, inverse admission or physical coverage.
-/
theorem Factorization.pullback_of_unit_coordinates {metric : Field} {map : RationalMap}
    {expressions : RationalMap.Expressions map} {parameter : Rational} {density : RationalFunction 2}
    (factor : Factorization metric parameter density) (pullback : Field.Pullback metric expressions)
    (composedDensity sourceDensity : RationalFunction 2)
    (composed_original : composedDensity = density.compose (Point.environment map))
    (source_original : sourceDensity = RationalFunction.mul expressions.determinant composedDensity)
    (unit : ∀ index, (Point.environment map index).denominator = Sparse.constant 1) :
    Factorization pullback.source parameter sourceDensity := by
  apply Factorization.ofIdentity factor.parameter_positive
  have units := jacobian_unit expressions unit
  have detUnit : expressions.determinant.denominator = Sparse.constant 1 := by
    rewrite [expressions.determinant_eq]
    change Sparse.mul (Sparse.mul expressions.jacobian.a.denominator expressions.jacobian.d.denominator)
      (Sparse.mul expressions.jacobian.b.denominator expressions.jacobian.c.denominator) = Sparse.constant 1
    rewrite [units.1, units.2.1, units.2.2.1, units.2.2.2]
    change ((1 * 1) * (1 * 1) : Sparse Rational 2) = 1
    ring1
  have composed := composed_identity_of_unit_coordinates factor pullback composedDensity composed_original unit
  have cross : Sparse.mul pullback.composed.determinant.numerator
      (RationalFunction.mul (RationalFunction.mul composedDensity composedDensity)
        (RationalFunction.constant parameter)).denominator =
      Sparse.mul (RationalFunction.mul (RationalFunction.mul composedDensity composedDensity)
        (RationalFunction.constant parameter)).numerator pullback.composed.determinant.denominator :=
    Sparse.ext (fun index => congrArg (Purelib.Polynomial.Multivariate.Terms.coefficient index) composed)
  rewrite [source_original, pullback.source_determinant_of_unit_jacobian units]
  apply congrArg Sparse.terms
  dsimp only [RationalFunction.mul, RationalFunction.constant, RationalFunction.ofPolynomial] at cross ⊢
  rewrite [detUnit]
  have mul_spec (left right : Sparse Rational 2) : left.mul right = left * right := rfl
  simp only [mul_spec, Sparse.constant_one, mul_one, one_mul] at cross ⊢
  let padding := pullback.composed.determinant.denominator *
    (pullback.composed.determinant.denominator * pullback.composed.determinant.denominator)
  calc
    _ = (expressions.determinant.numerator * expressions.determinant.numerator) *
        (pullback.composed.determinant.numerator * (composedDensity.denominator * composedDensity.denominator)) *
        padding := by dsimp only [padding]; ring1
    _ = (expressions.determinant.numerator * expressions.determinant.numerator) *
        ((composedDensity.numerator * composedDensity.numerator * Sparse.constant parameter) *
          pullback.composed.determinant.denominator) * padding :=
      congrArg (fun polynomial : Sparse Rational 2 =>
        (expressions.determinant.numerator * expressions.determinant.numerator) * polynomial * padding) cross
    _ = _ := by dsimp only [padding]; ring1

variable {metric : Field} {map : RationalMap} {expressions : RationalMap.Expressions map}
variable {point : Point Rational} {mapAdmitted : expressions.Admitted point}
variable (mapData : RationalMap.Differential expressions point mapAdmitted)
variable (pullback : Field.Pullback metric expressions)
variable {parameter : Rational} {targetDensity sourceDensity : RationalFunction 2}

/-- Actual positive source/image density readings identify their same signed-Jacobian transport.

The original finite coefficient factorizations and actual metric pullback
supply equality of density squares. Genuine point domains and positivity
cancel their nonzero sum, without a global positive density extension or
any source, integral or output relation as input.
-/
theorem density_pullback_of_positive (targetFactor : Factorization metric parameter targetDensity)
    (sourceFactor : Factorization pullback.source parameter sourceDensity)
    (targetAdmitted : metric.Admitted mapData.image) (sourceAdmitted : pullback.source.Admitted point)
    (targetDefined : targetDensity.Defined (Point.environment mapData.image))
    (sourceDefined : sourceDensity.Defined (Point.environment point))
    (targetPositive : 0 < targetDensity.eval (Point.environment mapData.image))
    (sourcePositive : 0 < sourceDensity.eval (Point.environment point))
    (orientation : Rational) (orientationSquare : orientation * orientation = 1)
    (orientationPositive : 0 < orientation * mapData.factor) :
    sourceDensity.eval (Point.environment point) =
      orientation * mapData.factor * targetDensity.eval (Point.environment mapData.image) := by
  have target : metric.Admitted (map.eval point) := mapData.image_eq ▸ targetAdmitted
  have determinant := pullback.source_determinant point mapAdmitted.1 target.1
  rewrite [sourceFactor.eval point sourceAdmitted sourceDefined, ← mapData.image_eq,
    targetFactor.eval mapData.image targetAdmitted targetDefined, ← mapData.factor_original] at determinant
  have parameterNonzero := targetFactor.parameter_positive.ne'
  have squares : sourceDensity.eval (Point.environment point) * sourceDensity.eval (Point.environment point) =
      (orientation * mapData.factor * targetDensity.eval (Point.environment mapData.image)) *
        (orientation * mapData.factor * targetDensity.eval (Point.environment mapData.image)) := by
    apply Fraction.Field.mul_right_cancel_of_ne parameterNonzero
    calc
      _ = _ := determinant
      _ = (orientation * orientation) * mapData.factor * mapData.factor *
          (targetDensity.eval (Point.environment mapData.image) *
            targetDensity.eval (Point.environment mapData.image) * parameter) := by
        rewrite [orientationSquare]
        ring1
      _ = _ := by ring1
  have transportedPositive := Fraction.Order.Arithmetic.mul_pos_direct orientationPositive
    targetPositive
  have sumPositive := Fraction.Order.Arithmetic.add_pos_of_pos_of_nonneg_direct
    sourcePositive transportedPositive.le
  apply Fraction.Field.mul_right_cancel_of_ne sumPositive.ne'
  calc
    _ = sourceDensity.eval (Point.environment point) * sourceDensity.eval (Point.environment point) +
        sourceDensity.eval (Point.environment point) *
          (orientation * mapData.factor * targetDensity.eval (Point.environment mapData.image)) := by ring1
    _ = _ := by rewrite [squares]; ring1

/-- Both original positive density witnesses transform by the same positively oriented signed Jacobian factor.

The original source and target metrics, density certificates and common
positive parameter remain inputs. The actual Jacobian-square determinant
law gives equality of the two density squares. Their supplied positivity
then cancels their nonzero sum and identifies the same density readings.
The orientation is supplied with its unit-square and positive-factor laws.
-/
theorem density_pullback (targetFactor : DeterminantFactor metric parameter targetDensity)
    (sourceFactor : DeterminantFactor pullback.source parameter sourceDensity)
    (targetAdmitted : metric.Admitted mapData.image) (sourceAdmitted : pullback.source.Admitted point)
    (orientation : Rational) (orientationSquare : orientation * orientation = 1)
    (orientationPositive : 0 < orientation * mapData.factor) :
    sourceDensity.eval (Point.environment point) =
      orientation * mapData.factor * targetDensity.eval (Point.environment mapData.image) :=
  density_pullback_of_positive mapData pullback targetFactor.factorization sourceFactor.factorization
    targetAdmitted sourceAdmitted
    (targetFactor.density_defined mapData.image targetAdmitted) (sourceFactor.density_defined point sourceAdmitted)
    (targetFactor.density_positive mapData.image targetAdmitted) (sourceFactor.density_positive point sourceAdmitted)
    orientation orientationSquare orientationPositive

namespace On

/-- Both genuine local positive density views give transport at the same admitted source and actual image.

Each original domain predicate and membership remains explicit. The same
finite factorization and original map/metric caches derive the signed
reading; no global positivity, inverse or physical coverage is inferred.
-/
theorem density_pullback {targetDomain sourceDomain : Point Rational → Prop}
    (targetFactor : On metric parameter targetDensity targetDomain)
    (sourceFactor : On pullback.source parameter sourceDensity sourceDomain)
    (targetAdmitted : metric.Admitted mapData.image) (sourceAdmitted : pullback.source.Admitted point)
    (targetInside : targetDomain mapData.image) (sourceInside : sourceDomain point)
    (orientation : Rational) (orientationSquare : orientation * orientation = 1)
    (orientationPositive : 0 < orientation * mapData.factor) :
    sourceDensity.eval (Point.environment point) =
      orientation * mapData.factor * targetDensity.eval (Point.environment mapData.image) :=
  density_pullback_of_positive mapData pullback targetFactor.factorization sourceFactor.factorization
    targetAdmitted sourceAdmitted
    (targetFactor.density_defined mapData.image targetAdmitted targetInside)
    (sourceFactor.density_defined point sourceAdmitted sourceInside)
    (targetFactor.density_positive mapData.image targetAdmitted targetInside)
    (sourceFactor.density_positive point sourceAdmitted sourceInside)
    orientation orientationSquare orientationPositive

end On

end Purelib.Geometry.Plane.Metric.Field.DeterminantFactor

namespace Purelib.Geometry.Plane.Metric.Field.DeterminantFactor.Factorization

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Multivariate.RationalFunction
open Purelib.Polynomial.Multivariate (Sparse)

/-- Genuine coefficient domains define the same original displayed metric determinant. -/
private theorem determinant_domain (metric : Field) (point : Point Rational) (defined : metric.Defined point) :
    metric.determinant.Defined (Point.environment point) :=
  RationalFunction.defined_sub _ _ _
    (RationalFunction.defined_mul _ _ _ defined.1 defined.2.2)
    (RationalFunction.defined_mul _ _ _ defined.2.1 defined.2.1)

/-- The actual composed metric determinant is the literal composition of the original determinant on its domains. -/
private theorem composed_determinant_identity {metric : Field} {map : RationalMap}
    {expressions : RationalMap.Expressions map} (pullback : Field.Pullback metric expressions)
    (point : Point Rational) (mapDefined : map.Defined point) (metricDefined : metric.Defined (map.eval point)) :
    pullback.composed.determinant.Identity (metric.determinant.compose (Point.environment map)) := by
  let coordinates := Point.environment map
  let environment := Point.environment point
  have coordinatesDefined := map.coordinate_defined point mapDefined
  have xx := RationalFunction.defined_congr metric.xx _ _ (map.coordinate_eval point) metricDefined.1
  have xy := RationalFunction.defined_congr metric.xy _ _ (map.coordinate_eval point) metricDefined.2.1
  have yy := RationalFunction.defined_congr metric.yy _ _ (map.coordinate_eval point) metricDefined.2.2
  have first := Composition.sub_identity_of_defined (RationalFunction.mul metric.xx metric.yy)
    (RationalFunction.mul metric.xy metric.xy) coordinates environment coordinatesDefined
    (RationalFunction.defined_mul _ _ _ xx yy) (RationalFunction.defined_mul _ _ _ xy xy)
  have second := (Composition.mul_identity_of_defined metric.xx metric.yy
    coordinates environment coordinatesDefined).sub
    (Composition.mul_identity_of_defined metric.xy metric.xy coordinates environment coordinatesDefined)
  have middle := RationalFunction.defined_sub environment _ _
    ((RationalFunction.mul metric.xx metric.yy).defined_compose coordinates environment coordinatesDefined
      (RationalFunction.defined_mul _ _ _ xx yy))
    ((RationalFunction.mul metric.xy metric.xy).defined_compose coordinates environment coordinatesDefined
      (RationalFunction.defined_mul _ _ _ xy xy))
  have result := first.trans_of_defined second environment middle
  rewrite [pullback.composed_eq]
  exact result.symm

/-- Literal composition preserves the same squared-density expression and retained parameter on its real domains. -/
private theorem composed_square_identity (density : RationalFunction 2) (parameter : Rational)
    (coordinates : Fin 2 → RationalFunction 2) (environment : Fin 2 → Rational)
    (coordinatesDefined : ∀ index, (coordinates index).Defined environment)
    (defined : density.Defined (fun index => (coordinates index).eval environment)) :
    ((RationalFunction.mul (RationalFunction.mul density density)
      (RationalFunction.constant parameter)).compose coordinates).Identity
      (RationalFunction.mul (RationalFunction.mul (density.compose coordinates) (density.compose coordinates))
        (RationalFunction.constant parameter)) := by
  have first := Composition.mul_identity_of_defined (RationalFunction.mul density density)
    (RationalFunction.constant parameter) coordinates environment coordinatesDefined
  have second := (Composition.mul_identity_of_defined density density coordinates environment coordinatesDefined).mul
    (Composition.constant_identity_of_defined parameter coordinates environment coordinatesDefined)
  have middle := RationalFunction.defined_mul environment _ _
    ((RationalFunction.mul density density).defined_compose coordinates environment coordinatesDefined
      (RationalFunction.defined_mul _ _ _ defined defined))
    ((RationalFunction.constant parameter : RationalFunction 2).defined_compose
      coordinates environment coordinatesDefined
      (RationalFunction.defined_constant _ _))
  exact first.trans_of_defined second environment middle

/-- Target factorization survives actual rational-coordinate composition with a genuine domain witness. -/
private theorem composed_factorization {metric : Field} {map : RationalMap}
    {expressions : RationalMap.Expressions map} {parameter : Rational} {density : RationalFunction 2}
    (factor : Factorization metric parameter density) (pullback : Field.Pullback metric expressions)
    (composedDensity : RationalFunction 2)
    (composedOriginal : composedDensity = density.compose (Point.environment map))
    (point : Point Rational) (mapDefined : map.Defined point) (metricDefined : metric.Defined (map.eval point))
    (densityDefined : density.Defined (Point.environment (map.eval point))) :
    pullback.composed.determinant.Identity
      (RationalFunction.mul (RationalFunction.mul composedDensity composedDensity)
        (RationalFunction.constant parameter)) := by
  let coordinates := Point.environment map
  let environment := Point.environment point
  let source := Composition.Source.ofCoordinates coordinates
  let first := Composition.Guarded.ofInput metric.determinant source
  let second := Composition.Guarded.ofInput
    (RationalFunction.mul (RationalFunction.mul density density) (RationalFunction.constant parameter)) source
  have coordinatesDefined := map.coordinate_defined point mapDefined
  have detDefined := RationalFunction.defined_congr metric.determinant _ _ (map.coordinate_eval point)
    (determinant_domain metric (map.eval point) metricDefined)
  have rhoDefined := RationalFunction.defined_congr density _ _ (map.coordinate_eval point) densityDefined
  have squareDefined := RationalFunction.defined_mul _ _ _
    (RationalFunction.defined_mul _ _ _ rhoDefined rhoDefined) (RationalFunction.defined_constant _ parameter)
  have transported := first.composed_identity_of_defined second factor.identity environment
    ⟨coordinatesDefined 0, coordinatesDefined 1⟩ detDefined squareDefined
  have start := composed_determinant_identity pullback point mapDefined metricDefined
  have middle := metric.determinant.defined_compose coordinates environment coordinatesDefined detDefined
  have finish := composed_square_identity density parameter coordinates environment coordinatesDefined rhoDefined
  have last := (RationalFunction.mul (RationalFunction.mul density density)
    (RationalFunction.constant parameter)).defined_compose coordinates environment coordinatesDefined squareDefined
  rewrite [composedOriginal]
  exact (start.trans_of_defined transported environment middle).trans_of_defined finish environment last

/-- Signed Jacobian multiplication gives the same original squared source-density coefficient expression. -/
private theorem signed_square_identity (jacobian density : RationalFunction 2) (parameter : Rational) :
    (RationalFunction.mul (RationalFunction.mul jacobian jacobian)
      (RationalFunction.mul (RationalFunction.mul density density) (RationalFunction.constant parameter))).Identity
      (RationalFunction.mul
        (RationalFunction.mul (RationalFunction.mul jacobian density) (RationalFunction.mul jacobian density))
        (RationalFunction.constant parameter)) := by
  apply congrArg Sparse.terms
  dsimp only [RationalFunction.mul]
  have multiply (left right : Sparse Rational 2) : Sparse.mul left right = left * right := rfl
  simp only [multiply]
  ring1

/-- Pull the retained determinant factorization through arbitrary rational coordinates on a genuine domain.

The original map, supplied formal Jacobian, composed metric and independent
source metric remain the same owners. Both actual density caches retain
their exact composition/product equations. Finite homogeneous coefficient
transport and the actual pullback determinant identity derive the source
certificate. One genuine source/image domain witness justifies each formal
guard cancellation; no positive orientation or density extension is assumed.
-/
theorem pullback {metric : Field} {map : RationalMap}
    {expressions : RationalMap.Expressions map} {parameter : Rational} {density : RationalFunction 2}
    (factor : Factorization metric parameter density) (pullback : Field.Pullback metric expressions)
    (composedDensity sourceDensity : RationalFunction 2)
    (composedOriginal : composedDensity = density.compose (Point.environment map))
    (sourceOriginal : sourceDensity = RationalFunction.mul expressions.determinant composedDensity)
    (point : Point Rational) (mapDefined : map.Defined point) (metricDefined : metric.Defined (map.eval point))
    (densityDefined : density.Defined (Point.environment (map.eval point))) :
    Factorization pullback.source parameter sourceDensity := by
  apply ofIdentity factor.parameter_positive
  let environment := Point.environment point
  have jacobianDefined := expressions.determinant_defined point mapDefined
  have composedDefined : composedDensity.Defined environment := by
    rewrite [composedOriginal]
    exact density.defined_compose (Point.environment map) environment (map.coordinate_defined point mapDefined)
      (RationalFunction.defined_congr density _ _ (map.coordinate_eval point) densityDefined)
  have determinantDefined := determinant_domain pullback.composed point
    (pullback.composed_defined point mapDefined metricDefined)
  have original := composed_factorization factor pullback composedDensity composedOriginal
    point mapDefined metricDefined densityDefined
  have fixed : (RationalFunction.mul expressions.determinant expressions.determinant).Identity
      (RationalFunction.mul expressions.determinant expressions.determinant) := rfl
  have one := pullback.source_determinant_identity.trans_of_defined (fixed.mul original) environment
    (RationalFunction.defined_mul environment _ _
      (RationalFunction.defined_mul environment _ _ jacobianDefined jacobianDefined) determinantDefined)
  have middle := RationalFunction.defined_mul environment _ _
    (RationalFunction.defined_mul environment _ _ jacobianDefined jacobianDefined)
    (RationalFunction.defined_mul environment _ _
      (RationalFunction.defined_mul environment _ _ composedDefined composedDefined)
      (RationalFunction.defined_constant environment parameter))
  rewrite [sourceOriginal]
  exact one.trans_of_defined (signed_square_identity expressions.determinant composedDensity parameter)
    environment middle

end Purelib.Geometry.Plane.Metric.Field.DeterminantFactor.Factorization
