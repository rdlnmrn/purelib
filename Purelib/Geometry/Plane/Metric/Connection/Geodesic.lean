module

public import Purelib.Geometry.Plane.Metric.Field.Pullback
public import Purelib.Geometry.Plane.Metric.Connection.Frame
public import Purelib.Geometry.Plane.Metric.Field.DeterminantFactor.Frame
import Purelib.Geometry.Plane.Metric.Connection.Transport
import Purelib.Geometry.Plane.Metric.Connection.Comparison
import Purelib.Geometry.Plane.Metric.Connection.Geodesic.VariableParameter
import Purelib.Geometry.Plane.Metric.Field.DeterminantFactor.Pullback

public import Purelib.Geometry.Plane.Metric.Connection.Scaled.Conformal
import Purelib.Geometry.Plane.Metric.Connection.Expressions
public import Purelib.Geometry.Plane.RationalForm.Curve
public import Purelib.RationalFunctions.Curve.Turning
import Purelib.Geometry.Plane.Point.Determinant
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# Intrinsic geodesic coefficients on original rational curves

The original positive determinant density weights the alternating product
of a field value and its genuine covariant derivative. Its denominator is
the original metric quadrance. Its actual retained metric-frame turning
reads this quotient minus the same retained connection form. Original
curve differentials and supplied tangent-curve preparations retain their
actual acceleration caches; no derivative or connection factory runs here.

Intrinsic frame rates retain the original positive quadratic parameter `D`
and its turning and period units. The quotient reads `eta_D` of that same
frame; it inserts no `sqrt(D)` and does not substitute ordinary `eta_1`.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Geodesic

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.Geometry.Rational.Plane
open Purelib.LinearAlgebra.Coordinates2 (Matrix)

section Value

variable {metric : Field} {partials : Field.Expressions metric}
variable {parameter : Rational} {density : RationalFunction 2}
variable {point : Point Rational} {admitted : metric.Admitted point}
variable {data : Field.Differential metric point admitted}

/-- Read the original density-weighted covariant alternating product in the original metric quadrance.

The determinant factorization retains its original positive quadratic
parameter and volume density. Positivity is local to a supplied geometric frame. The actual
connection, value and coordinate variation remain unchanged; geometric use
requires a nonzero field value. The scalar retains that parameter's
turning units, as read by the same frame in `frame_decomposition`.
-/
@[expose] def value (_factor : Field.DeterminantFactor.Factorization metric parameter density)
    (connection : Connection data)
    (velocity field derivative : Point Rational) : Rational :=
  density.eval (Point.environment point) *
    Point.Determinant.positionDeterminant field (connection.covariantDerivative velocity field derivative) /
      data.form.quadrance field

/-- Evaluate the same intrinsic quotient through the retained original rational connection expressions.

The supplied point and vectors are read directly. The actual connection
coefficient bank and metric Gram evaluation are used; no pointwise inverse,
metric differential or new connection is constructed by this reader.
-/
@[expose] def expressionValue (_factor : Field.DeterminantFactor.Factorization metric parameter density)
    (expressions : Expressions metric partials) (point velocity field derivative : Point Rational) : Rational :=
  density.eval (Point.environment point) *
    Point.Determinant.positionDeterminant field
      (expressions.covariantDerivative point velocity field derivative) /
        (metric.formAt point).quadrance field

/-- Actual original coefficient readback identifies the expression quotient with the supplied pointwise connection. -/
theorem expressionValue_eq (factor : Field.DeterminantFactor.Factorization metric parameter density)
    (expressions : Expressions metric partials) (retained : data.expressions = partials)
    (connection : Connection data) (velocity field derivative : Point Rational) :
    expressionValue factor expressions point velocity field derivative =
      value factor connection velocity field derivative :=
  (congrArg (fun covariant : Point Rational => density.eval (Point.environment point) *
    Point.Determinant.positionDeterminant field covariant / (metric.formAt point).quadrance field)
      (expressions.covariantDerivative_eval point admitted data retained connection velocity field derivative)).trans
    (congrArg (fun form : Gram Rational => density.eval (Point.environment point) *
      Point.Determinant.positionDeterminant field (connection.covariantDerivative velocity field derivative) /
        form.quadrance field) data.form_eq).symm

end Value

section Frame

variable {metric : Field} {partials : Field.Expressions metric}
variable {expressions : Expressions metric partials} {curvature : Curvature.Expressions expressions}
variable {parameter : Rational} {density : RationalFunction 2}
variable {point : Point Rational} {admitted : metric.Admitted point}
variable {data : Field.Differential metric point admitted} {retained : data.expressions = partials}
variable {connection : Connection data}

/-- Intrinsic geodesic turning is actual retained-frame turning plus the same scaled connection contraction.

The original determinant density and arbitrary positive metric remain
unchanged. The supplied parameter map retains its actual density reading at
this point, so no positivity on another metric component is required.
The frame derivative uses the actual metric first bank
and connection trace along the supplied velocity. No conformal coefficient,
replacement frame, path period or proposed geodesic identity is supplied.
Both turning and connection terms use the retained quadratic parameter's
units; neither a square root nor parameter-one turning is introduced.
-/
theorem frame_decomposition (factor : Field.DeterminantFactor.Factorization metric parameter density)
    (differential : Differential expressions data retained connection)
    (scaled : Scaled curvature factor)
    {change : Pair.ParameterMap Rational data.form.determinant parameter}
    (frame : Gram.Frame data.form change (⟨1, 0⟩ : Point Rational))
    (parameterOriginal : change.factor = density.eval (Point.environment point))
    (velocity field derivative : Point Rational) (nonzero : field ≠ ⟨0, 0⟩) :
    let position := Point.Vector.transform frame.map.matrix field
    let variation := Point.Vector.transform (Frame.variation connection frame velocity) field
    let tangent := Point.Vector.transform frame.map.matrix derivative
    value factor connection velocity field derivative =
      Turn.Differential.eta (⟨position.x, position.y⟩ : Pair Rational parameter)
        ⟨variation.x + tangent.x, variation.y + tangent.y⟩ +
        RationalForm.value scaled.forms point velocity := by
  have densityOriginal : frame.map.matrix.d = density.eval (Point.environment point) :=
    (congrArg Matrix.d frame.first_axis_matrix).trans parameterOriginal
  have correction : RationalForm.value scaled.forms point velocity =
      (frame.map.matrix.d / data.form.matrix.a) * (connection.along velocity).c := by
    dsimp only [RationalForm.value]
    rewrite [scaled.forms_eval (differential := differential) 0,
      scaled.forms_eval (differential := differential) 1,
      differential.forms_eq 0, differential.forms_eq 1, ← densityOriginal]
    dsimp only [Connection.along, Matrix.add, Matrix.scalarScale]
    ring1
  have intrinsic : value factor connection velocity field derivative =
      (frame.map.matrix.d / data.form.quadrance field) *
        Point.Determinant.positionDeterminant field (connection.covariantDerivative velocity field derivative) := by
    dsimp only [value]
    rewrite [← densityOriginal]
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  have actual := Frame.turning connection change frame velocity field derivative nonzero
  dsimp only at actual ⊢
  have added := congrArg (fun rate : Rational => rate +
    (frame.map.matrix.d / data.form.matrix.a) * (connection.along velocity).c) actual
  have cancel : ((frame.map.matrix.d / data.form.quadrance field) *
      Point.Determinant.positionDeterminant field (connection.covariantDerivative velocity field derivative) -
      (frame.map.matrix.d / data.form.matrix.a) * (connection.along velocity).c) +
      (frame.map.matrix.d / data.form.matrix.a) * (connection.along velocity).c =
    (frame.map.matrix.d / data.form.quadrance field) *
      Point.Determinant.positionDeterminant field (connection.covariantDerivative velocity field derivative) := by ring1
  exact intrinsic.trans ((added.trans cancel).symm.trans (congrArg (fun rate : Rational =>
    Turn.Differential.eta
      (⟨(Point.Vector.transform frame.map.matrix field).x,
        (Point.Vector.transform frame.map.matrix field).y⟩ : Pair Rational parameter)
      ⟨(Point.Vector.transform (Frame.variation connection frame velocity) field).x +
          (Point.Vector.transform frame.map.matrix derivative).x,
        (Point.Vector.transform (Frame.variation connection frame velocity) field).y +
          (Point.Vector.transform frame.map.matrix derivative).y⟩ + rate) correction.symm))

end Frame

section Conformal

variable {coefficient : RationalFunction 2} {partials : Field.Expressions (Field.conformal coefficient)}
variable {expressions : Expressions (Field.conformal coefficient) partials}
variable {curvature : Curvature.Expressions expressions}
variable {factor : Field.DeterminantFactor (Field.conformal coefficient) 1 coefficient}
variable {point : Point Rational} {admitted : (Field.conformal coefficient).Admitted point}
variable {data : Field.Differential (Field.conformal coefficient) point admitted}
variable {retained : data.expressions = partials} {connection : Connection data}

/-- The same original conformal Gram cache has its actual density times the coordinate norm. -/
theorem quadrance (field : Point Rational) : data.form.quadrance field =
    coefficient.eval (Point.environment point) *
      ((⟨field.x, field.y⟩ : Pair Rational 1).norm) := by
  rewrite [data.form_eq, Field.Conformal.formAt]
  dsimp only [Gram.quadrance, Gram.pairing, Gram.ofCoefficients, Gram.ofMatrix, Pair.norm]
  ring1

/-- An actual nonzero field has positive original conformal metric quadrance. -/
theorem quadrance_positive (field : Point Rational)
    (nonzero : (⟨field.x, field.y⟩ : Pair Rational 1) ≠ 0) : 0 < data.form.quadrance field := by
  rewrite [quadrance]
  exact Fraction.Order.Arithmetic.mul_pos_direct
    (Field.Conformal.coefficient_positive coefficient point admitted)
    (Pair.norm_pos (by decide : (0 : Rational) < 1) _ nonzero)

/-- The intrinsic conformal geodesic quotient reads the actual angular covariant derivative.

Both denominators are nonzero by original metric positivity and the supplied
nonzero field. The density and the same original Gram norm cancel by finite
field algebra; no replacement metric or completed angle is introduced.
-/
theorem value_eq_eta (factor : Field.DeterminantFactor (Field.conformal coefficient) 1 coefficient)
    (connection : Connection data) (velocity field derivative : Point Rational)
    (nonzero : (⟨field.x, field.y⟩ : Pair Rational 1) ≠ 0) :
    value factor.factorization connection velocity field derivative =
      Turn.Differential.eta (⟨field.x, field.y⟩ : Pair Rational 1)
        ⟨(connection.covariantDerivative velocity field derivative).x,
          (connection.covariantDerivative velocity field derivative).y⟩ := by
  have normNonzero := Turn.Differential.denominator_nonzero (by decide : (0 : Rational) < 1)
    (⟨field.x, field.y⟩ : Pair Rational 1) nonzero
  have denominator := (quadrance_positive (data := data) field nonzero).ne'
  dsimp only [value, Turn.Differential.eta]
  apply Fraction.Field.div_eq_div_of_cross_mul denominator normNonzero
  rewrite [quadrance]
  dsimp only [Point.Determinant.positionDeterminant]
  ring1

/-- Intrinsic geodesic turning is ordinary turning plus the same retained scaled connection contraction. -/
theorem decomposition (differential : Differential expressions data retained connection)
    (scaled : Scaled curvature factor.factorization) (velocity field derivative : Point Rational)
    (nonzero : (⟨field.x, field.y⟩ : Pair Rational 1) ≠ 0) :
    value factor.factorization connection velocity field derivative =
      Turn.Differential.eta (⟨field.x, field.y⟩ : Pair Rational 1) ⟨derivative.x, derivative.y⟩ +
        RationalForm.value scaled.forms point velocity :=
  (value_eq_eta factor connection velocity field derivative nonzero).trans
    (Scaled.Conformal.angular_covariantDerivative differential scaled velocity field derivative nonzero)

end Conformal

section Curve

variable {metric : Field} {partials : Field.Expressions metric}
variable {parameter : Rational} {density : RationalFunction 2}
variable {curve tangentCurve : RationalCurve}

/-- Read genuine intrinsic geodesic curvature along the same original curve and retained tangent preparation.

The supplied equality binds the actual tangent-curve owner to the source
quotient differential. The preparation supplies its existing acceleration
cache. All three actual parameter readings are evaluated once before the
same retained rational connection contraction and intrinsic quotient.
-/
@[expose] def curveCoefficient (factor : Field.DeterminantFactor metric parameter density)
    (expressions : Expressions metric partials) (source : curve.Differential)
    (tangent : RationalCurve.Turning.Prepared tangentCurve 0 1) (_original : tangentCurve = source.tangentCurve)
    (time : Rational) : Canonical :=
  let point := curve.point time
  let velocity := source.tangent time
  let acceleration := tangent.differential.tangent time
  ⟨expressionValue factor.factorization expressions ⟨point.re, point.im⟩ ⟨velocity.re, velocity.im⟩
    ⟨velocity.re, velocity.im⟩ ⟨acceleration.re, acceleration.im⟩, 0⟩

/-- The actual source denominator domain gives the same retained tangent curve's genuine domain. -/
theorem tangent_defined (source : curve.Differential)
    (original : tangentCurve = source.tangentCurve) (time : Rational)
    (defined : curve.denominatorAt time ≠ 0) : tangentCurve.denominatorAt time ≠ 0 := by
  rewrite [original]
  exact source.tangentCurve_defined time defined

end Curve

section CurveConformal

variable {coefficient : RationalFunction 2} {partials : Field.Expressions (Field.conformal coefficient)}
variable {expressions : Expressions (Field.conformal coefficient) partials}
variable {curvature : Curvature.Expressions expressions}
variable {factor : Field.DeterminantFactor (Field.conformal coefficient) 1 coefficient}
variable {curve tangentCurve : RationalCurve} (source : curve.Differential)
variable (tangent : RationalCurve.Turning.Prepared tangentCurve 0 1) (original : tangentCurve = source.tangentCurve)
variable (time : Rational)
variable {admitted : (Field.conformal coefficient).Admitted ⟨(curve.point time).re, (curve.point time).im⟩}
variable {data : Field.Differential (Field.conformal coefficient) _ admitted}
variable {retained : data.expressions = partials} {connection : Connection data}

include original in
/-- The same unit tangent preparation retains its actual ordinary angular source coefficient. -/
private theorem ordinary : tangent.turningCoefficient 1 time =
    (⟨Turn.Differential.eta (⟨(source.tangent time).re, (source.tangent time).im⟩ : Pair Rational 1)
      ⟨(tangent.differential.tangent time).re, (tangent.differential.tangent time).im⟩, 0⟩ : Canonical) := by
  have point := (congrArg (fun curve : RationalCurve => curve.point time) original).trans
    (source.tangentCurve_point time)
  dsimp only [RationalCurve.Turning.Prepared.turningCoefficient]
  rewrite [show (0 : Rational) + (1 - 0) * time = time by ring1,
    show (1 : Rational) - 0 = 1 by decide]
  dsimp only [RationalCurve.Turning.Prepared.position, RationalCurve.Turning.Prepared.tangent]
  rewrite [point, Fraction.Field.one_mul]
  rfl

/-- Genuine intrinsic curve curvature decomposes into its original ordinary angular and connection source coefficients.

The original quotient domain, nonzero tangent and admitted pointwise metric
connection are retained. The full ordinary angular term remains in the law;
its vanishing is a separate geometric property, never an admission premise
hidden in this correspondence.
-/
theorem curve_decomposition (differential : Differential expressions data retained connection)
    (scaled : Scaled curvature factor.factorization) (_defined : curve.denominatorAt time ≠ 0)
    (nonzero : source.tangent time ≠ 0) :
    curveCoefficient factor expressions source tangent original time =
      tangent.turningCoefficient 1 time + RationalForm.coefficient scaled.forms curve source time := by
  have pairNonzero : (⟨(source.tangent time).re, (source.tangent time).im⟩ : Pair Rational 1) ≠ 0 := by
    intro zero
    exact nonzero (Canonical.ext (congrArg Pair.re zero) (congrArg Pair.im zero))
  have actual := (expressionValue_eq factor.factorization expressions retained connection
    ⟨(source.tangent time).re, (source.tangent time).im⟩
    ⟨(source.tangent time).re, (source.tangent time).im⟩
    ⟨(tangent.differential.tangent time).re, (tangent.differential.tangent time).im⟩).trans
    (decomposition (factor := factor) differential scaled _ _ _ pairNonzero)
  rewrite [ordinary source tangent original time]
  apply Canonical.ext
  · exact actual
  · change (0 : Rational) = 0 + 0
    decide

end CurveConformal

section Pullback

open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Point.Vector (transform)

variable {metric : Field} {map : RationalMap} {mapExpressions : RationalMap.Expressions map}
variable {point : Point Rational} {mapAdmitted : mapExpressions.Admitted point}
variable {parameter : Rational} {targetDensity sourceDensity : RationalFunction 2}
variable (pullback : Field.Pullback metric mapExpressions)
variable (mapData : RationalMap.Differential mapExpressions point mapAdmitted)
variable {targetAdmitted : metric.Admitted mapData.image}
variable {targetData : Field.Differential metric mapData.image targetAdmitted}
variable {sourceAdmitted : pullback.source.Admitted point}
variable {sourceData : Field.Differential pullback.source point sourceAdmitted}
variable (targetFactor : Field.DeterminantFactor metric parameter targetDensity)
variable (sourceFactor : Field.DeterminantFactor pullback.source parameter sourceDensity)
variable (target : Connection targetData) (source : Connection sourceData)
variable (orientation : Rational) (orientationSquare : orientation * orientation = 1)
variable (orientationPositive : 0 < orientation * mapData.factor)

include orientationSquare orientationPositive in
/-- Actual local positive densities give the intrinsic coefficient its same signed chart transport.

The original coefficient factorizations retain one positive quadratic
parameter. Definedness and positivity concern the actual source point and
original map image only. The signed Jacobian law and genuine covariant
product derivative derive the quotient transport without a global positive
density extension, replacement frame or source/output identity.
-/
theorem value_pullback_of_positive
    (targetFactorization : Field.DeterminantFactor.Factorization metric parameter targetDensity)
    (sourceFactorization : Field.DeterminantFactor.Factorization pullback.source parameter sourceDensity)
    (targetDefined : targetDensity.Defined (Point.environment mapData.image))
    (sourceDefined : sourceDensity.Defined (Point.environment point))
    (targetPositive : 0 < targetDensity.eval (Point.environment mapData.image))
    (sourcePositive : 0 < sourceDensity.eval (Point.environment point))
    (velocity field derivative : Point Rational) :
    value targetFactorization target (transform mapData.jacobian velocity) (transform mapData.jacobian field)
      (mapData.pushforwardDerivative velocity field derivative) =
      orientation * value sourceFactorization source velocity field derivative := by
  have density := Field.DeterminantFactor.density_pullback_of_positive mapData pullback
    targetFactorization sourceFactorization targetAdmitted sourceAdmitted
    targetDefined sourceDefined targetPositive sourcePositive
    orientation orientationSquare orientationPositive
  have covariant := Connection.pullback_covariantDerivative pullback mapData target source velocity field derivative
  have form := pullback.source_cache mapData targetData sourceData
  dsimp only [value]
  rewrite [← covariant, Point.Vector.transform_determinant,
    ← targetData.form.pullback_quadrance mapData.jacobian field, ← form, density, mapData.factor_eq]
  simp only [Purelib.Data.Rat.Fraction.Field.div_eq_mul_inv_direct]
  calc
    _ = (orientation * orientation) *
        (targetDensity.eval (Point.environment mapData.image) *
          (mapData.jacobian.determinant *
            Point.Determinant.positionDeterminant field (source.covariantDerivative velocity field derivative)) *
              (sourceData.form.quadrance field)⁻¹) := by
        rewrite [orientationSquare]
        ring1
    _ = _ := by ring1

include orientationSquare orientationPositive in
/-- The same intrinsic covariant turning quotient has its actual signed chart transport.

The original metric pullback, Jacobian, connection and positive density
caches derive the transformed numerator and unchanged metric quadrance.
The field derivative uses the genuine Jacobian product rule. Both density
certificates retain the same positive quadratic parameter, and the actual
chart orientation remains a supplied original owner; no geodesic, source, output or frame-charge relation is assumed.
-/
theorem value_pullback (velocity field derivative : Point Rational) :
    value targetFactor.factorization target (transform mapData.jacobian velocity) (transform mapData.jacobian field)
      (mapData.pushforwardDerivative velocity field derivative) =
      orientation * value sourceFactor.factorization source velocity field derivative :=
  value_pullback_of_positive (pullback := pullback) (mapData := mapData)
    (target := target) (source := source) (orientation := orientation)
    (orientationSquare := orientationSquare) (orientationPositive := orientationPositive)
    targetFactor.factorization sourceFactor.factorization
    (targetFactor.density_defined mapData.image targetAdmitted) (sourceFactor.density_defined point sourceAdmitted)
    (targetFactor.density_positive mapData.image targetAdmitted) (sourceFactor.density_positive point sourceAdmitted)
    velocity field derivative

variable {targetPartials : Field.Expressions metric}
variable {sourcePartials : Field.Expressions pullback.source}
variable (targetExpressions : Expressions metric targetPartials)
variable (sourceExpressions : Expressions pullback.source sourcePartials)
variable (targetRetained : targetData.expressions = targetPartials)
variable (sourceRetained : sourceData.expressions = sourcePartials)

include target source targetRetained sourceRetained orientationSquare orientationPositive in
/-- Retained rational connection readers inherit the same local positive-density chart law.

Both expression banks are read through their original pointwise connection
caches. The genuine source and image density domains, positive readings,
Jacobian variation and common quadratic parameter remain explicit. No
global density extension or intrinsic source relation is required.
-/
theorem expressionValue_pullback_of_positive
    (targetFactorization : Field.DeterminantFactor.Factorization metric parameter targetDensity)
    (sourceFactorization : Field.DeterminantFactor.Factorization pullback.source parameter sourceDensity)
    (targetDefined : targetDensity.Defined (Point.environment mapData.image))
    (sourceDefined : sourceDensity.Defined (Point.environment point))
    (targetPositive : 0 < targetDensity.eval (Point.environment mapData.image))
    (sourcePositive : 0 < sourceDensity.eval (Point.environment point))
    (velocity field derivative : Point Rational) :
    expressionValue targetFactorization targetExpressions mapData.image
      (transform mapData.jacobian velocity) (transform mapData.jacobian field)
      (mapData.pushforwardDerivative velocity field derivative) =
      orientation * expressionValue sourceFactorization sourceExpressions point velocity field derivative :=
  (expressionValue_eq targetFactorization targetExpressions targetRetained target
    (transform mapData.jacobian velocity) (transform mapData.jacobian field)
    (mapData.pushforwardDerivative velocity field derivative)).trans
      ((value_pullback_of_positive (pullback := pullback) (mapData := mapData)
        (target := target) (source := source) (orientation := orientation)
        (orientationSquare := orientationSquare) (orientationPositive := orientationPositive)
        targetFactorization sourceFactorization targetDefined sourceDefined targetPositive sourcePositive
        velocity field derivative).trans
          (congrArg (fun value : Rational => orientation * value)
            (expressionValue_eq sourceFactorization sourceExpressions sourceRetained source
              velocity field derivative).symm))

include target source targetRetained sourceRetained orientationSquare orientationPositive in
/-- Original rational connection readers inherit the same signed intrinsic chart law.

Both original expression banks are read through their supplied pointwise
connection caches. The actual source and image metrics, Jacobian variation,
positive determinant densities and orientation remain unchanged.
-/
theorem expressionValue_pullback (velocity field derivative : Point Rational) :
    expressionValue targetFactor.factorization targetExpressions mapData.image
      (transform mapData.jacobian velocity) (transform mapData.jacobian field)
      (mapData.pushforwardDerivative velocity field derivative) =
      orientation * expressionValue sourceFactor.factorization sourceExpressions point velocity field derivative :=
  expressionValue_pullback_of_positive (pullback := pullback) (mapData := mapData)
    (target := target) (source := source) (orientation := orientation)
    (orientationSquare := orientationSquare) (orientationPositive := orientationPositive)
    (targetExpressions := targetExpressions) (sourceExpressions := sourceExpressions)
    (targetRetained := targetRetained) (sourceRetained := sourceRetained)
    targetFactor.factorization sourceFactor.factorization
    (targetFactor.density_defined mapData.image targetAdmitted) (sourceFactor.density_defined point sourceAdmitted)
    (targetFactor.density_positive mapData.image targetAdmitted) (sourceFactor.density_positive point sourceAdmitted)
    velocity field derivative

variable {sourceCurve targetCurve sourceTangentCurve targetTangentCurve : RationalCurve}

include target source targetRetained sourceRetained orientationSquare orientationPositive in
/-- Actual curve and quotient acceleration caches give signed intrinsic transport on the genuine local metric domains.

The two original determinant factorizations and their pointwise positive
densities retain the chart orientation and signed density relation. Actual
position, Jacobian velocity and product-rule acceleration equations bind
both retained source curves and their differential caches. No global density
extension or cleared tangent edge is required; no source balance is input.
-/
theorem curveCoefficient_pullback
    (targetFactorization : Field.DeterminantFactor.Factorization metric parameter targetDensity)
    (sourceFactorization : Field.DeterminantFactor.Factorization pullback.source parameter sourceDensity)
    (targetDefined : targetDensity.Defined (Point.environment mapData.image))
    (sourceDefined : sourceDensity.Defined (Point.environment point))
    (targetPositive : 0 < targetDensity.eval (Point.environment mapData.image))
    (sourcePositive : 0 < sourceDensity.eval (Point.environment point))
    (sourceDifferential : sourceCurve.Differential) (targetDifferential : targetCurve.Differential)
    (sourceTangent : sourceTangentCurve.Differential) (targetTangent : targetTangentCurve.Differential)
    (_sourceOriginal : sourceTangentCurve = sourceDifferential.tangentCurve)
    (_targetOriginal : targetTangentCurve = targetDifferential.tangentCurve)
    (time : Rational)
    (sourcePoint : (⟨(sourceCurve.point time).re, (sourceCurve.point time).im⟩ : Point Rational) = point)
    (targetPoint : (⟨(targetCurve.point time).re, (targetCurve.point time).im⟩ : Point Rational) = mapData.image)
    (velocityOriginal :
      (⟨(targetDifferential.tangent time).re, (targetDifferential.tangent time).im⟩ : Point Rational) =
        transform mapData.jacobian
          ⟨(sourceDifferential.tangent time).re, (sourceDifferential.tangent time).im⟩)
    (accelerationOriginal :
      (⟨(targetTangent.tangent time).re, (targetTangent.tangent time).im⟩ : Point Rational) =
      mapData.pushforwardDerivative
        ⟨(sourceDifferential.tangent time).re, (sourceDifferential.tangent time).im⟩
        ⟨(sourceDifferential.tangent time).re, (sourceDifferential.tangent time).im⟩
        ⟨(sourceTangent.tangent time).re, (sourceTangent.tangent time).im⟩) :
    (⟨expressionValue targetFactorization targetExpressions
      ⟨(targetCurve.point time).re, (targetCurve.point time).im⟩
      ⟨(targetDifferential.tangent time).re, (targetDifferential.tangent time).im⟩
      ⟨(targetDifferential.tangent time).re, (targetDifferential.tangent time).im⟩
      ⟨(targetTangent.tangent time).re, (targetTangent.tangent time).im⟩, 0⟩ : Canonical) =
      (⟨orientation, 0⟩ : Canonical) *
        (⟨expressionValue sourceFactorization sourceExpressions
          ⟨(sourceCurve.point time).re, (sourceCurve.point time).im⟩
          ⟨(sourceDifferential.tangent time).re, (sourceDifferential.tangent time).im⟩
          ⟨(sourceDifferential.tangent time).re, (sourceDifferential.tangent time).im⟩
          ⟨(sourceTangent.tangent time).re, (sourceTangent.tangent time).im⟩, 0⟩ : Canonical) := by
  have scalar : expressionValue targetFactorization targetExpressions
      ⟨(targetCurve.point time).re, (targetCurve.point time).im⟩
      ⟨(targetDifferential.tangent time).re, (targetDifferential.tangent time).im⟩
      ⟨(targetDifferential.tangent time).re, (targetDifferential.tangent time).im⟩
      ⟨(targetTangent.tangent time).re, (targetTangent.tangent time).im⟩ =
      orientation * expressionValue sourceFactorization sourceExpressions
        ⟨(sourceCurve.point time).re, (sourceCurve.point time).im⟩
        ⟨(sourceDifferential.tangent time).re, (sourceDifferential.tangent time).im⟩
        ⟨(sourceDifferential.tangent time).re, (sourceDifferential.tangent time).im⟩
        ⟨(sourceTangent.tangent time).re, (sourceTangent.tangent time).im⟩ := by
    rewrite [targetPoint, sourcePoint, velocityOriginal, accelerationOriginal]
    exact expressionValue_pullback_of_positive pullback mapData target source orientation
      orientationSquare orientationPositive targetExpressions sourceExpressions targetRetained sourceRetained
      targetFactorization sourceFactorization targetDefined sourceDefined targetPositive sourcePositive _ _ _
  have units (value : Rational) : (⟨orientation * value, 0⟩ : Canonical) =
      (⟨orientation, 0⟩ : Canonical) * ⟨value, 0⟩ := by
    apply Purelib.Data.Gaussian.Basic.ext <;>
      dsimp only [Purelib.Data.Gaussian.Basic.mul_re, Purelib.Data.Gaussian.Basic.mul_im] <;> ring1
  exact (congrArg (fun value : Rational => (⟨value, 0⟩ : Canonical)) scalar).trans (units _)

end Pullback

end Purelib.Geometry.Plane.Metric.Connection.Geodesic

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Geodesic

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.Geometry.Rational.Plane
open Purelib.LinearAlgebra.Coordinates2 (Matrix)

variable {metric : Field} {partials : Field.Expressions metric}
variable {parameter : Rational} {density : RationalFunction 2}

/-- Signed path reparameterization scales the original intrinsic geodesic quotient by its actual speed.

Both velocity arguments scale by the same nonzero speed. The genuine
acceleration contains the speed derivative times the original velocity;
its alternating contribution cancels while the metric quadrance retains
the squared speed. The metric, density and connection expressions stay
unchanged, including their original evaluation point.
-/
theorem expressionValue_reparameterization
    (factor : Field.DeterminantFactor.Factorization metric parameter density)
    (expressions : Expressions metric partials) (point velocity acceleration : Point Rational)
    (speed speedDerivative : Rational) (nonzero : speed ≠ 0) :
    expressionValue factor expressions point
        ⟨speed * velocity.x, speed * velocity.y⟩
        ⟨speed * velocity.x, speed * velocity.y⟩
        ⟨speed * speed * acceleration.x + speedDerivative * velocity.x,
          speed * speed * acceleration.y + speedDerivative * velocity.y⟩ =
      speed * expressionValue factor expressions point velocity velocity acceleration := by
  have weighted (direction field derivative : Point Rational) :
      expressionValue factor expressions point direction field derivative =
        density.eval (Point.environment point) *
          covariantTurningExpression expressions point direction field derivative := by
    dsimp only [expressionValue, covariantTurningExpression]
    exact Fraction.Field.mul_assoc _ _ _
  rewrite [weighted, weighted,
    covariantTurningExpression_reparameterization expressions point velocity acceleration
      speed speedDerivative nonzero]
  ring1

/-- Original point, velocity and acceleration caches give the signed geodesic coefficient under a parameter map.

The source and target curves and both complete tangent preparations remain
independent retained owners. The two actual quotient domains and the true
first and second jet equations are explicit; no derivative follows from
pointwise curve equality and no output or winding premise is used.
-/
theorem curveCoefficient_reparameterization
    (factor : Field.DeterminantFactor metric parameter density)
    (expressions : Expressions metric partials)
    {sourceCurve targetCurve sourceTangentCurve targetTangentCurve : RationalCurve}
    (sourceDifferential : sourceCurve.Differential) (targetDifferential : targetCurve.Differential)
    (sourceTangent : RationalCurve.Turning.Prepared sourceTangentCurve 0 1)
    (targetTangent : RationalCurve.Turning.Prepared targetTangentCurve 0 1)
    (sourceOriginal : sourceTangentCurve = sourceDifferential.tangentCurve)
    (targetOriginal : targetTangentCurve = targetDifferential.tangentCurve)
    (time mappedTime speed speedDerivative : Rational) (nonzero : speed ≠ 0)
    (_sourceDefined : sourceCurve.denominatorAt mappedTime ≠ 0)
    (_targetDefined : targetCurve.denominatorAt time ≠ 0)
    (pointOriginal : targetCurve.point time = sourceCurve.point mappedTime)
    (velocityOriginal :
      (⟨(targetDifferential.tangent time).re, (targetDifferential.tangent time).im⟩ : Point Rational) =
        ⟨speed * (sourceDifferential.tangent mappedTime).re,
          speed * (sourceDifferential.tangent mappedTime).im⟩)
    (accelerationOriginal :
      (⟨(targetTangent.differential.tangent time).re,
        (targetTangent.differential.tangent time).im⟩ : Point Rational) =
        ⟨speed * speed * (sourceTangent.differential.tangent mappedTime).re +
            speedDerivative * (sourceDifferential.tangent mappedTime).re,
          speed * speed * (sourceTangent.differential.tangent mappedTime).im +
            speedDerivative * (sourceDifferential.tangent mappedTime).im⟩) :
    curveCoefficient factor expressions targetDifferential targetTangent targetOriginal time =
      (⟨speed, 0⟩ : Canonical) *
        curveCoefficient factor expressions sourceDifferential sourceTangent sourceOriginal mappedTime := by
  have scalar := expressionValue_reparameterization factor.factorization expressions
    ⟨(sourceCurve.point mappedTime).re, (sourceCurve.point mappedTime).im⟩
    ⟨(sourceDifferential.tangent mappedTime).re, (sourceDifferential.tangent mappedTime).im⟩
    ⟨(sourceTangent.differential.tangent mappedTime).re,
      (sourceTangent.differential.tangent mappedTime).im⟩ speed speedDerivative nonzero
  dsimp only [curveCoefficient]
  rewrite [pointOriginal, velocityOriginal, accelerationOriginal, scalar]
  apply Basic.ext <;>
    dsimp only [Basic.mul_re, Basic.mul_im] <;> ring1

end Purelib.Geometry.Plane.Metric.Connection.Geodesic

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Geodesic

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Algebra.Quadratic (Pair)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.Geometry.Rational.Plane

/-- Actual local metric-frame jets decompose the supplied curve's intrinsic coefficient.

The original curve differential and its actual acceleration differential
supply the two jets. The same local density factorization and pointwise
frame suffice; no global positive-density extension or tangent preparation
is constructed. The image's retained time map preserves signed and zero
interval widths.
-/
theorem curve_frame_coefficient
    {metric : Field} {partials : Field.Expressions metric}
    {expressions : Expressions metric partials} {curvature : Curvature.Expressions expressions}
    {parameter : Rational} {density : RationalFunction 2}
    (factor : Field.DeterminantFactor.Factorization metric parameter density)
    {curve imageCurve : RationalCurve}
    (source : curve.Differential) (acceleration : source.tangentCurve.Differential)
    {start stop : Rational} (image : Prepared imageCurve start stop) (unit time : Rational)
    (timeOriginal : start + (stop - start) * unit = time)
    (point : Point Rational)
    (pointOriginal : (⟨(curve.point time).re, (curve.point time).im⟩ : Point Rational) = point)
    {admitted : metric.Admitted point}
    {data : Field.Differential metric point admitted} {retained : data.expressions = partials}
    {connection : Connection data}
    (differential : Differential expressions data retained connection)
    (scaled : Scaled curvature factor)
    {change : Pair.ParameterMap Rational data.form.determinant parameter}
    (frame : Gram.Frame data.form change (⟨1, 0⟩ : Point Rational))
    (parameterOriginal : change.factor = density.eval (Point.environment point))
    (_defined : curve.denominatorAt time ≠ 0) (_imageDefined : imageCurve.denominatorAt time ≠ 0)
    (nonzero : source.tangent time ≠ 0)
    (positionOriginal : image.position parameter time =
      let velocity : Point Rational := ⟨(source.tangent time).re, (source.tangent time).im⟩
      (⟨(transform frame.map.matrix velocity).x, (transform frame.map.matrix velocity).y⟩ : Pair Rational parameter))
    (tangentOriginal : image.tangent parameter time =
      let velocity : Point Rational := ⟨(source.tangent time).re, (source.tangent time).im⟩
      let derivative : Point Rational := ⟨(acceleration.tangent time).re, (acceleration.tangent time).im⟩
      let first := transform (Frame.variation connection frame velocity) velocity
      let last := transform frame.map.matrix derivative
      (⟨first.x + last.x, first.y + last.y⟩ : Pair Rational parameter)) :
    (⟨expressionValue factor expressions point
        ⟨(source.tangent time).re, (source.tangent time).im⟩
        ⟨(source.tangent time).re, (source.tangent time).im⟩
        ⟨(acceleration.tangent time).re, (acceleration.tangent time).im⟩, 0⟩ : Canonical) *
        ⟨stop - start, 0⟩ =
      image.turningCoefficient parameter unit +
        RationalForm.coefficient scaled.forms curve source time * (⟨stop - start, 0⟩ : Canonical) := by
  let velocity : Point Rational := ⟨(source.tangent time).re, (source.tangent time).im⟩
  let derivative : Point Rational := ⟨(acceleration.tangent time).re, (acceleration.tangent time).im⟩
  have vectorNonzero : velocity ≠ ⟨0, 0⟩ := by
    intro zero
    exact nonzero (Canonical.ext (congrArg Point.x zero) (congrArg Point.y zero))
  have actual := (expressionValue_eq factor expressions retained connection
    velocity velocity derivative).trans
      (frame_decomposition factor differential scaled frame parameterOriginal
        velocity velocity derivative vectorNonzero)
  dsimp only [Prepared.turningCoefficient, RationalForm.coefficient]
  rewrite [timeOriginal, positionOriginal, tangentOriginal, pointOriginal]
  have scalar (intrinsic eta omega width : Rational) (law : intrinsic = eta + omega) :
      (⟨intrinsic, 0⟩ : Canonical) * ⟨width, 0⟩ =
        ⟨width * eta, 0⟩ + (⟨omega, 0⟩ : Canonical) * ⟨width, 0⟩ := by
    rewrite [law]
    apply Canonical.ext <;>
      simp only [-eq_self, -iff_self, Basic.add_re, Basic.add_im, Basic.mul_re, Basic.mul_im] <;> ring1
  exact scalar _ _ _ _ actual

/-- Intrinsic curve turning is the same retained framed tangent source plus the original connection source.

The original quotient Differential supplies the actual velocity, while its
supplied tangent-curve preparation retains the genuine acceleration. The
independent image preparation is identified by its position and formal first
jet in the same metric frame. Both curve domains, the density parameter and
every signed or zero interval width remain explicit; no output, period or
curvature balance is an input.
-/
theorem curve_frame_decomposition
    {metric : Field} {partials : Field.Expressions metric}
    {expressions : Expressions metric partials} {curvature : Curvature.Expressions expressions}
    {parameter : Rational} {density : RationalFunction 2}
    (factor : Field.DeterminantFactor metric parameter density)
    {curve tangentCurve imageCurve : RationalCurve}
    (source : curve.Differential) (tangent : Prepared tangentCurve 0 1)
    (original : tangentCurve = source.tangentCurve) {start stop : Rational}
    (image : Prepared imageCurve start stop) (unit time : Rational)
    (timeOriginal : start + (stop - start) * unit = time)
    (point : Point Rational)
    (pointOriginal : (⟨(curve.point time).re, (curve.point time).im⟩ : Point Rational) = point)
    {admitted : metric.Admitted point}
    {data : Field.Differential metric _ admitted} {retained : data.expressions = partials}
    {connection : Connection data}
    (differential : Differential expressions data retained connection)
    (scaled : Scaled curvature factor.factorization)
    {change : Pair.ParameterMap Rational data.form.determinant parameter}
    (frame : Gram.Frame data.form change (⟨1, 0⟩ : Point Rational))
    (parameterOriginal : change.factor = density.eval (Point.environment point))
    (_defined : curve.denominatorAt time ≠ 0) (_imageDefined : imageCurve.denominatorAt time ≠ 0)
    (nonzero : source.tangent time ≠ 0)
    (positionOriginal : image.position parameter time =
      let velocity : Point Rational := ⟨(source.tangent time).re, (source.tangent time).im⟩
      (⟨(transform frame.map.matrix velocity).x, (transform frame.map.matrix velocity).y⟩ : Pair Rational parameter))
    (tangentOriginal : image.tangent parameter time =
      let velocity : Point Rational := ⟨(source.tangent time).re, (source.tangent time).im⟩
      let acceleration : Point Rational :=
        ⟨(tangent.differential.tangent time).re, (tangent.differential.tangent time).im⟩
      let first := transform (Frame.variation connection frame velocity) velocity
      let last := transform frame.map.matrix acceleration
      (⟨first.x + last.x, first.y + last.y⟩ : Pair Rational parameter)) :
    curveCoefficient factor expressions source tangent original time * (⟨stop - start, 0⟩ : Canonical) =
      image.turningCoefficient parameter unit +
        RationalForm.coefficient scaled.forms curve source time * (⟨stop - start, 0⟩ : Canonical) := by
  cases original
  dsimp only [curveCoefficient]
  rewrite [pointOriginal]
  exact curve_frame_coefficient factor.factorization source tangent.differential
    image unit time timeOriginal point pointOriginal differential scaled frame parameterOriginal
    _defined _imageDefined nonzero positionOriginal tangentOriginal

end Purelib.Geometry.Plane.Metric.Connection.Geodesic

end

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Geodesic

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Geometry.Plane (Point)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.Geometry.Plane.Point.Vector (transform)

/-- Read the actual intrinsic curve integrand on its original oriented interval from the retained first and second jets.

The same local determinant factorization, connection expressions, curve
Differential and tangent-curve Differential supply the physical point,
velocity and acceleration. The signed interval width normalizes the
coefficient to the unit source parameter, including a zero width. No
frame, programme, tangent preparation or new derivative bank is needed.
-/
@[expose] def curveExpression {metric : Field} {partials : Field.Expressions metric}
    {parameter : Rational} {density : RationalFunction 2}
    (factor : Field.DeterminantFactor.Factorization metric parameter density)
    (expressions : Expressions metric partials) {curve : RationalCurve}
    (source : curve.Differential) (acceleration : source.tangentCurve.Differential)
    (start stop unit : Rational) : Canonical :=
  let time := start + (stop - start) * unit
  let point : Point Rational := ⟨(curve.point time).re, (curve.point time).im⟩
  let velocity : Point Rational := ⟨(source.tangent time).re, (source.tangent time).im⟩
  let derivative : Point Rational := ⟨(acceleration.tangent time).re, (acceleration.tangent time).im⟩
  (⟨expressionValue factor expressions point velocity velocity derivative, 0⟩ : Canonical) * ⟨stop - start, 0⟩

/-- Restrict the intrinsic geodesic coefficient to an affine subinterval of its original clock.

The curve, jets, and factorization stay the same. The two readings visit
the same source point and the restricted coefficient carries the signed
width of the original unit-clock subinterval.
-/
theorem curveExpression_restrict {metric : Field} {partials : Field.Expressions metric}
    {parameter : Rational} {density : RationalFunction 2}
    (factor : Field.DeterminantFactor.Factorization metric parameter density)
    (expressions : Expressions metric partials) {curve : RationalCurve}
    (source : curve.Differential) (acceleration : source.tangentCurve.Differential)
    (start stop lower upper time : Rational) :
    curveExpression factor expressions source acceleration
        (start + (stop - start) * lower) (start + (stop - start) * upper) time =
      curveExpression factor expressions source acceleration start stop (lower + (upper - lower) * time) *
        (⟨upper - lower, 0⟩ : Canonical) := by
  have width : (start + (stop - start) * upper) - (start + (stop - start) * lower) =
      (stop - start) * (upper - lower) := by ring1
  have clock : (start + (stop - start) * lower) +
      ((start + (stop - start) * upper) - (start + (stop - start) * lower)) * time =
        start + (stop - start) * (lower + (upper - lower) * time) := by ring1
  dsimp only [curveExpression]
  rewrite [clock, width]
  apply Basic.ext <;> dsimp only [Basic.mul_re, Basic.mul_im] <;> ring1

/-- Actual chart and parameter jets transport the same intrinsic curve integrand with its signed interval factor.

Both original curves, acceleration Differentials and local determinant
factorizations remain independent owners. The supplied Jacobian product
jet includes the genuine parameter acceleration. Positive densities and
orientation are required only at the retained source point and image.
The scalar width equation is the actual parameter-speed readback; no
coefficient, source, endpoint-only or output relation is assumed.
-/
theorem curveExpression_transport
    {metric : Field} {map : Point.RationalMap} {mapExpressions : Point.RationalMap.Expressions map}
    {point : Point Rational} {mapAdmitted : mapExpressions.Admitted point}
    {parameter : Rational} {targetDensity sourceDensity : RationalFunction 2}
    (pullback : Field.Pullback metric mapExpressions)
    (mapData : Point.RationalMap.Differential mapExpressions point mapAdmitted)
    {targetAdmitted : metric.Admitted mapData.image}
    {targetData : Field.Differential metric mapData.image targetAdmitted}
    {sourceAdmitted : pullback.source.Admitted point}
    {sourceData : Field.Differential pullback.source point sourceAdmitted}
    (target : Connection targetData) (source : Connection sourceData)
    (orientation : Rational) (orientationSquare : orientation * orientation = 1)
    (orientationPositive : 0 < orientation * mapData.factor)
    {targetPartials : Field.Expressions metric} {sourcePartials : Field.Expressions pullback.source}
    (targetExpressions : Expressions metric targetPartials)
    (sourceExpressions : Expressions pullback.source sourcePartials)
    (targetRetained : targetData.expressions = targetPartials)
    (sourceRetained : sourceData.expressions = sourcePartials)
    (targetFactor : Field.DeterminantFactor.Factorization metric parameter targetDensity)
    (sourceFactor : Field.DeterminantFactor.Factorization pullback.source parameter sourceDensity)
    (targetDefined : targetDensity.Defined (Point.environment mapData.image))
    (sourceDefined : sourceDensity.Defined (Point.environment point))
    (targetPositive : 0 < targetDensity.eval (Point.environment mapData.image))
    (sourcePositive : 0 < sourceDensity.eval (Point.environment point))
    {sourceCurve targetCurve : RationalCurve}
    (sourceDifferential : sourceCurve.Differential) (targetDifferential : targetCurve.Differential)
    (sourceAcceleration : sourceDifferential.tangentCurve.Differential)
    (targetAcceleration : targetDifferential.tangentCurve.Differential)
    (sourceStart sourceStop targetStart targetStop sourceUnit targetUnit sourceTime targetTime : Rational)
    (sourceTimeOriginal : sourceStart + (sourceStop - sourceStart) * sourceUnit = sourceTime)
    (targetTimeOriginal : targetStart + (targetStop - targetStart) * targetUnit = targetTime)
    (speed speedDerivative unitSpeed : Rational) (speedNonzero : speed ≠ 0)
    (widths : speed * (targetStop - targetStart) = unitSpeed * (sourceStop - sourceStart))
    (_sourceDefined : sourceCurve.denominatorAt sourceTime ≠ 0)
    (_targetDefined : targetCurve.denominatorAt targetTime ≠ 0)
    (sourcePoint : (⟨(sourceCurve.point sourceTime).re,
      (sourceCurve.point sourceTime).im⟩ : Point Rational) = point)
    (targetPoint : (⟨(targetCurve.point targetTime).re,
      (targetCurve.point targetTime).im⟩ : Point Rational) = mapData.image)
    (velocityOriginal :
      (⟨(targetDifferential.tangent targetTime).re,
        (targetDifferential.tangent targetTime).im⟩ : Point Rational) =
      transform mapData.jacobian
        ⟨speed * (sourceDifferential.tangent sourceTime).re,
          speed * (sourceDifferential.tangent sourceTime).im⟩)
    (accelerationOriginal :
      (⟨(targetAcceleration.tangent targetTime).re,
        (targetAcceleration.tangent targetTime).im⟩ : Point Rational) =
      mapData.pushforwardDerivative
        ⟨speed * (sourceDifferential.tangent sourceTime).re,
          speed * (sourceDifferential.tangent sourceTime).im⟩
        ⟨speed * (sourceDifferential.tangent sourceTime).re,
          speed * (sourceDifferential.tangent sourceTime).im⟩
        ⟨speed * speed * (sourceAcceleration.tangent sourceTime).re +
            speedDerivative * (sourceDifferential.tangent sourceTime).re,
          speed * speed * (sourceAcceleration.tangent sourceTime).im +
            speedDerivative * (sourceDifferential.tangent sourceTime).im⟩) :
    curveExpression targetFactor targetExpressions targetDifferential targetAcceleration
      targetStart targetStop targetUnit =
      (⟨orientation * unitSpeed, 0⟩ : Canonical) *
        curveExpression sourceFactor sourceExpressions sourceDifferential sourceAcceleration
          sourceStart sourceStop sourceUnit := by
  let velocity : Point Rational :=
    ⟨(sourceDifferential.tangent sourceTime).re,
      (sourceDifferential.tangent sourceTime).im⟩
  let acceleration : Point Rational :=
    ⟨(sourceAcceleration.tangent sourceTime).re,
      (sourceAcceleration.tangent sourceTime).im⟩
  have chart := expressionValue_pullback_of_positive pullback mapData target source orientation
    orientationSquare orientationPositive targetExpressions sourceExpressions targetRetained sourceRetained
    targetFactor sourceFactor targetDefined sourceDefined targetPositive sourcePositive
    ⟨speed * velocity.x, speed * velocity.y⟩ ⟨speed * velocity.x, speed * velocity.y⟩
    ⟨speed * speed * acceleration.x + speedDerivative * velocity.x,
      speed * speed * acceleration.y + speedDerivative * velocity.y⟩
  have parameterized := expressionValue_reparameterization sourceFactor sourceExpressions point
    velocity acceleration speed speedDerivative speedNonzero
  dsimp only [curveExpression]
  rewrite [targetTimeOriginal, sourceTimeOriginal, targetPoint, sourcePoint,
    velocityOriginal, accelerationOriginal, chart, parameterized]
  apply Basic.ext
  · dsimp only [Basic.mul_re, Basic.mul_im]
    calc
      _ = orientation * expressionValue sourceFactor sourceExpressions point velocity velocity acceleration *
          (speed * (targetStop - targetStart)) := by ring1
      _ = _ := by rewrite [widths]; ring1
  · dsimp only [Basic.mul_re, Basic.mul_im]
    ring1
/-- Actual same-point metric jets and density readbacks preserve both original intrinsic expression readings.

The original metric and connection expression owners remain distinct.
Equality of their retained Gram forms and first metric jets derives the
same Levi–Civita action. The supplied density equality concerns those same
point readings; no field, derivative bank or connection is reconstructed.
-/
theorem expressionValue_eq_of_first
    {firstMetric lastMetric : Field} {point : Point Rational}
    {firstAdmission : firstMetric.Admitted point} {lastAdmission : lastMetric.Admitted point}
    {firstData : Field.Differential firstMetric point firstAdmission}
    {lastData : Field.Differential lastMetric point lastAdmission}
    {firstPartials : Field.Expressions firstMetric} {lastPartials : Field.Expressions lastMetric}
    (firstExpressions : Expressions firstMetric firstPartials)
    (lastExpressions : Expressions lastMetric lastPartials)
    (firstRetained : firstData.expressions = firstPartials)
    (lastRetained : lastData.expressions = lastPartials)
    (firstConnection : Connection firstData) (lastConnection : Connection lastData)
    {parameter : Rational} {firstDensity lastDensity : RationalFunction 2}
    (firstFactor : Field.DeterminantFactor.Factorization firstMetric parameter firstDensity)
    (lastFactor : Field.DeterminantFactor.Factorization lastMetric parameter lastDensity)
    (form : firstData.form = lastData.form)
    (first : ∀ direction, firstData.first.get direction = lastData.first.get direction)
    (density : firstDensity.eval (Point.environment point) = lastDensity.eval (Point.environment point))
    (velocity field derivative : Point Rational) :
    expressionValue firstFactor firstExpressions point velocity field derivative =
      expressionValue lastFactor lastExpressions point velocity field derivative := by
  have covariant := firstConnection.covariantDerivative_eq_of_first lastConnection
    form first velocity field derivative
  apply (expressionValue_eq firstFactor firstExpressions firstRetained
    firstConnection velocity field derivative).trans
  apply Eq.trans _ (expressionValue_eq lastFactor lastExpressions lastRetained
    lastConnection velocity field derivative).symm
  dsimp only [value]
  rewrite [density, covariant, form]
  rfl

/-- Equal retained metric values and first jets determine the same intrinsic reading in positive density units.

The original metric and connection caches remain independent. Their local
positive factorizations derive the density equality from the same metric
determinant, so no density matching or intrinsic coefficient equality is
supplied separately.
-/
theorem expressionValue_eq_of_metric
    {firstMetric lastMetric : Field} {point : Point Rational}
    {firstAdmission : firstMetric.Admitted point} {lastAdmission : lastMetric.Admitted point}
    {firstData : Field.Differential firstMetric point firstAdmission}
    {lastData : Field.Differential lastMetric point lastAdmission}
    {firstPartials : Field.Expressions firstMetric} {lastPartials : Field.Expressions lastMetric}
    (firstExpressions : Expressions firstMetric firstPartials)
    (lastExpressions : Expressions lastMetric lastPartials)
    (firstRetained : firstData.expressions = firstPartials)
    (lastRetained : lastData.expressions = lastPartials)
    (firstConnection : Connection firstData) (lastConnection : Connection lastData)
    {parameter : Rational} {firstDensity lastDensity : RationalFunction 2}
    (firstFactor : Field.DeterminantFactor.Factorization firstMetric parameter firstDensity)
    (lastFactor : Field.DeterminantFactor.Factorization lastMetric parameter lastDensity)
    (form : firstData.form = lastData.form)
    (first : ∀ direction, firstData.first.get direction = lastData.first.get direction)
    (firstDefined : firstDensity.Defined (Point.environment point))
    (lastDefined : lastDensity.Defined (Point.environment point))
    (firstPositive : 0 < firstDensity.eval (Point.environment point))
    (lastPositive : 0 < lastDensity.eval (Point.environment point))
    (velocity field derivative : Point Rational) :
    expressionValue firstFactor firstExpressions point velocity field derivative =
      expressionValue lastFactor lastExpressions point velocity field derivative := by
  have metric := firstData.form_eq.symm.trans (form.trans lastData.form_eq)
  have density := firstFactor.density_eq_of_determinant lastFactor point firstAdmission lastAdmission
    firstDefined lastDefined firstPositive lastPositive (congrArg Gram.determinant metric)
  exact expressionValue_eq_of_first firstExpressions lastExpressions firstRetained lastRetained
    firstConnection lastConnection firstFactor lastFactor form first density velocity field derivative

/-- Equal original metric jets identify the same signed intrinsic curve coefficient without replacing its owners.

Both local metric, density and connection caches stay retained. The actual
curve, velocity and acceleration are those of the supplied original
Differentials, and the original interval width is preserved, including
zero and descending widths.
-/
theorem curveExpression_eq_of_metric
    {firstMetric lastMetric : Field} {point : Point Rational}
    {firstAdmission : firstMetric.Admitted point} {lastAdmission : lastMetric.Admitted point}
    {firstData : Field.Differential firstMetric point firstAdmission}
    {lastData : Field.Differential lastMetric point lastAdmission}
    {firstPartials : Field.Expressions firstMetric} {lastPartials : Field.Expressions lastMetric}
    (firstExpressions : Expressions firstMetric firstPartials)
    (lastExpressions : Expressions lastMetric lastPartials)
    (firstRetained : firstData.expressions = firstPartials)
    (lastRetained : lastData.expressions = lastPartials)
    (firstConnection : Connection firstData) (lastConnection : Connection lastData)
    {parameter : Rational} {firstDensity lastDensity : RationalFunction 2}
    (firstFactor : Field.DeterminantFactor.Factorization firstMetric parameter firstDensity)
    (lastFactor : Field.DeterminantFactor.Factorization lastMetric parameter lastDensity)
    (form : firstData.form = lastData.form)
    (first : ∀ direction, firstData.first.get direction = lastData.first.get direction)
    (firstDefined : firstDensity.Defined (Point.environment point))
    (lastDefined : lastDensity.Defined (Point.environment point))
    (firstPositive : 0 < firstDensity.eval (Point.environment point))
    (lastPositive : 0 < lastDensity.eval (Point.environment point))
    {curve : RationalCurve} (source : curve.Differential) (acceleration : source.tangentCurve.Differential)
    (start stop unit time : Rational) (timeOriginal : start + (stop - start) * unit = time)
    (pointOriginal : (⟨(curve.point time).re, (curve.point time).im⟩ : Point Rational) = point) :
    curveExpression firstFactor firstExpressions source acceleration start stop unit =
      curveExpression lastFactor lastExpressions source acceleration start stop unit := by
  dsimp only [curveExpression]
  rewrite [timeOriginal, pointOriginal,
    expressionValue_eq_of_metric firstExpressions lastExpressions firstRetained lastRetained
      firstConnection lastConnection firstFactor lastFactor form first firstDefined lastDefined
      firstPositive lastPositive]
  rfl

/-- Original coefficient identities preserve the intrinsic quotient on both genuine metric domains.

The two metric fields, derivative banks, connection expressions and local
positive density factorizations remain distinct owners. Their actual
coefficient identities determine the first metric jets and hence the same
Levi–Civita action. Equal positive determinant densities then identify the
intrinsic reading without replacing either retained connection or datum.
-/
theorem expressionValue_eq_of_identities
    {firstMetric lastMetric : Field} {point : Point Rational}
    {firstAdmission : firstMetric.Admitted point} {lastAdmission : lastMetric.Admitted point}
    {firstData : Field.Differential firstMetric point firstAdmission}
    {lastData : Field.Differential lastMetric point lastAdmission}
    {firstPartials : Field.Expressions firstMetric} {lastPartials : Field.Expressions lastMetric}
    (firstExpressions : Expressions firstMetric firstPartials)
    (lastExpressions : Expressions lastMetric lastPartials)
    (firstRetained : firstData.expressions = firstPartials)
    (lastRetained : lastData.expressions = lastPartials)
    (firstConnection : Connection firstData) (lastConnection : Connection lastData)
    {parameter : Rational} {firstDensity lastDensity : RationalFunction 2}
    (firstFactor : Field.DeterminantFactor.Factorization firstMetric parameter firstDensity)
    (lastFactor : Field.DeterminantFactor.Factorization lastMetric parameter lastDensity)
    (xx : firstMetric.xx.Identity lastMetric.xx) (xy : firstMetric.xy.Identity lastMetric.xy)
    (yy : firstMetric.yy.Identity lastMetric.yy)
    (firstDefined : firstDensity.Defined (Point.environment point))
    (lastDefined : lastDensity.Defined (Point.environment point))
    (firstPositive : 0 < firstDensity.eval (Point.environment point))
    (lastPositive : 0 < lastDensity.eval (Point.environment point))
    (velocity field derivative : Point Rational) :
    expressionValue firstFactor firstExpressions point velocity field derivative =
      expressionValue lastFactor lastExpressions point velocity field derivative := by
  have comparison := Field.Differential.form_first_eq_of_identities firstData lastData xx xy yy
  exact expressionValue_eq_of_metric firstExpressions lastExpressions firstRetained lastRetained
    firstConnection lastConnection firstFactor lastFactor comparison.1 comparison.2 firstDefined lastDefined
    firstPositive lastPositive velocity field derivative

end Purelib.Geometry.Plane.Metric.Connection.Geodesic

end
