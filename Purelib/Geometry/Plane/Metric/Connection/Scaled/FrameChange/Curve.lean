module

import Purelib.Geometry.Plane.Metric.Frame
public import Purelib.Geometry.Plane.RationalForm.Curve
public import Purelib.Geometry.Plane.Metric.Connection.Frame
public import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange
public import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Integration.Program.Comparison
import Purelib.Integration.Program.Gaussian.Approximation
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Data.Rat.Fraction.Order.Arithmetic
public import Purelib.RationalFunctions.Curve.Turning.Map.Differential
public import Purelib.Geometry.Rational.Plane.Turn.Differential
public import Purelib.Geometry.Plane.Point.RationalMap.Curve
public import Purelib.Geometry.Plane.Point.RationalMap.Composition
public import Purelib.Data.Vector.Dependent
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
public import Purelib.Geometry.Rational.Plane.Turn.Path.Branch
import Purelib.RationalFunctions.Curve.Differential
import Purelib.RationalFunctions.Curve.Turning
import Purelib.RationalFunctions.Curve.Turning.Restriction
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.RationalFunctions.Multivariate.Composition
import Purelib.RationalFunctions.Multivariate.Restriction
import Purelib.RationalFunctions.Ascending.Rational.Basic
import Purelib.Polynomial.Dense.Basic
import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

import Purelib.Geometry.Plane.Metric.Field.Conformal

/-!
# Original frame-change forms along retained rational curves

Contraction consumes the original frame form and coordinate-partial caches.
Its turning identity retains the actual determinant parameter and norm.
The original prepared curve supplies both the physical point and its genuine
quotient derivative, independently of any integral or winding comparison.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.RationalEmbedding
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Point.RationalMap (FirstDerivatives)
open Purelib.Geometry.Rational.Plane
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Multivariate.RationalFunction.Composition (Source Guarded)
open Purelib.RationalFunctions.Multivariate.RationalFunction.Composition
  renaming Realization → ScalarComposition
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve

variable {metric : Field} {metricPartials : Field.Expressions metric}
  {connectionExpressions : Expressions metric metricPartials}
  {curvature : Curvature.Expressions connectionExpressions} {parameter : Rational}
  {density : RationalFunction 2}
  {factorization : Field.DeterminantFactor.Factorization metric parameter density}
  {factor : Field.DeterminantFactor metric parameter density}
  {scaled : Scaled curvature factorization}
  {map : RationalMap} {expressions : RationalMap.Expressions map}
  {pullback : Field.Pullback metric expressions}

/-- Contract the actual two stored frame-turning coefficients with the supplied physical velocity. -/
@[expose] def along (change : FrameChange scaled pullback) (point velocity : Point Rational) : Rational :=
  velocity.x * (change.forms.get 0).eval (Point.environment point) +
    velocity.y * (change.forms.get 1).eval (Point.environment point)

/-- Read the actual frame-coordinate velocity from the same original first-partial bank. -/
@[expose] def coordinateTangent (change : FrameChange scaled pullback) (point velocity : Point Rational) :
    Point Rational :=
  ⟨((change.partials.first.get 0).get 0).eval (Point.environment point) * velocity.x +
      ((change.partials.first.get 1).get 0).eval (Point.environment point) * velocity.y,
    ((change.partials.first.get 0).get 1).eval (Point.environment point) * velocity.x +
      ((change.partials.first.get 1).get 1).eval (Point.environment point) * velocity.y⟩

/-- Genuine domains and the same nonzero norm identify the actual coordinate turning rate. -/
private theorem alongEtaOfCoordinates (change : FrameChange scaled pullback) (point velocity : Point Rational)
    (coordinates : change.coordinates.Defined point)
    (normNonzero : change.norm.eval (Point.environment point) ≠ 0) :
    change.along point velocity =
      Turn.Differential.eta
        (⟨(change.coordinates.eval point).x, (change.coordinates.eval point).y⟩ : Pair Rational parameter)
        ⟨(change.coordinateTangent point velocity).x, (change.coordinateTangent point velocity).y⟩ := by
  dsimp only [along]
  rewrite [change.forms_eval_of_coordinates coordinates normNonzero 0,
    change.forms_eval_of_coordinates coordinates normNonzero 1,
    change.norm_value_of_coordinates coordinates]
  dsimp only [Turn.Differential.eta, Pair.norm, coordinateTangent]
  simp only [Purelib.Data.Rat.Fraction.Field.div_eq_mul_inv_direct]
  ring1

section

variable {point : Point Rational} {admitted : expressions.Admitted point}
  (mapData : RationalMap.Differential expressions point admitted)
  {targetAdmitted : metric.Admitted mapData.image}
  {targetData : Field.Differential metric mapData.image targetAdmitted}
  (frame : Gram.Frame targetData.form (factor.parameterMap targetData) (⟨1, 0⟩ : Point Rational))

include mapData frame

/-- The actual frame-form contraction is the turning differential of its same original coordinate velocity.

The supplied original map and metric frame prove the norm denominator
positive. Both stored form coefficients and the actual coordinate partials
are used with the original determinant parameter; no period is supplied.
-/
theorem along_eq_eta (change : FrameChange scaled pullback) (velocity : Point Rational) :
    change.along point velocity =
      Turn.Differential.eta
        (⟨(change.coordinates.eval point).x, (change.coordinates.eval point).y⟩ : Pair Rational parameter)
        ⟨(change.coordinateTangent point velocity).x, (change.coordinateTangent point velocity).y⟩ := by
  unfold along
  rewrite [change.forms_eval mapData frame 0, change.forms_eval mapData frame 1,
    change.norm_value (factor := factor) mapData (targetAdmitted := targetAdmitted)]
  dsimp only [Turn.Differential.eta, Pair.norm, coordinateTangent]
  simp only [Purelib.Data.Rat.Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- The actual admitted metric frame excludes zero in its same retained quadratic coordinate pair. -/
theorem coordinates_nonzero (change : FrameChange scaled pullback) :
    (⟨(change.coordinates.eval point).x, (change.coordinates.eval point).y⟩ : Pair Rational parameter) ≠ 0 := by
  intro zero
  have positive := change.norm_positive mapData frame
  have first := congrArg Pair.re zero
  have second := congrArg Pair.im zero
  change (change.coordinates.eval point).x = 0 at first
  change (change.coordinates.eval point).y = 0 at second
  rewrite [change.norm_value (factor := factor) mapData (targetAdmitted := targetAdmitted), first, second] at positive
  have scalar : (0 : Rational) * 0 + parameter * 0 * 0 = 0 := by ring1
  rewrite [scalar] at positive
  exact (by decide : ¬ (0 : Rational) < 0) positive

end

/-- Contract the original frame form with the genuine tangent of the supplied original curve. -/
@[expose] def alongCurve (change : FrameChange scaled pullback) {curve : RationalCurve} {start stop : Rational}
    (prepared : Turning.Prepared curve start stop) (time : Rational) : Rational :=
  change.along (prepared.chartPoint time) (prepared.chartTangent time)

/-- The original frame correction along a prepared curve is its actual coordinate-frame turning rate. -/
theorem alongCurve_eq_eta (change : FrameChange scaled pullback) {curve : RationalCurve} {start stop : Rational}
    (prepared : Turning.Prepared curve start stop) (time : Rational)
    {admitted : expressions.Admitted (prepared.chartPoint time)}
    (mapData : RationalMap.Differential expressions (prepared.chartPoint time) admitted)
    {targetAdmitted : metric.Admitted mapData.image}
    {targetData : Field.Differential metric mapData.image targetAdmitted}
    (frame : Gram.Frame targetData.form (factor.parameterMap targetData) (⟨1, 0⟩ : Point Rational)) :
    change.alongCurve prepared time =
      Turn.Differential.eta
        (⟨(change.coordinates.eval (prepared.chartPoint time)).x,
          (change.coordinates.eval (prepared.chartPoint time)).y⟩ : Pair Rational parameter)
        ⟨(change.coordinateTangent (prepared.chartPoint time) (prepared.chartTangent time)).x,
          (change.coordinateTangent (prepared.chartPoint time) (prepared.chartTangent time)).y⟩ :=
  change.along_eq_eta mapData frame (prepared.chartTangent time)

/-- The original target coefficient factorization gives the composed density first jet on raw map domains. -/
private theorem density_first_of_domains (change : FrameChange scaled pullback) (point : Point Rational)
    (mapDefined : map.Defined point) (targetAdmitted : metric.Admitted (map.eval point))
    (densityDefined : density.Defined (Point.environment (map.eval point))) (direction : Fin 2) :
    let form := pullback.composed.coefficientMatrix point
    let first := pullback.composed.derivative point direction
    first.a * form.d + form.a * first.d - 2 * form.b * first.b =
      2 * change.density.eval (Point.environment point) *
        (change.density.derivative direction).eval (Point.environment point) * parameter := by
  have first := factorization.derivative_eval (map.eval point) targetAdmitted densityDefined 0
  have second := factorization.derivative_eval (map.eval point) targetAdmitted densityDefined 1
  rewrite [metric.determinant_derivative_eval _ targetAdmitted.1 0] at first
  rewrite [metric.determinant_derivative_eval _ targetAdmitted.1 1] at second
  have outer := RationalFunction.defined_congr density _ _ (map.coordinate_eval point) densityDefined
  have rho : change.density.eval (Point.environment point) =
      density.eval (Point.environment (map.eval point)) := by
    rewrite [change.density_eq, RationalFunction.eval_compose _ _ _ (map.coordinate_defined point mapDefined) outer]
    exact RationalFunction.eval_congr density _ _ (fun index => (map.coordinate_eval point index).symm)
  have rate : (change.density.derivative direction).eval (Point.environment point) =
      (density.derivative 0).eval (Point.environment (map.eval point)) *
        (map.x.derivative direction).eval (Point.environment point) +
      (density.derivative 1).eval (Point.environment (map.eval point)) *
        (map.y.derivative direction).eval (Point.environment point) := by
    rewrite [change.density_eq, RationalFunction.derivative_eval_compose _ _ _
      (map.coordinate_defined point mapDefined) outer direction, Point.environment_zero, Point.environment_one]
    exact congrArg₂ (fun left right : Rational =>
      left * (map.x.derivative direction).eval (Point.environment point) +
        right * (map.y.derivative direction).eval (Point.environment point))
      (RationalFunction.eval_congr (density.derivative 0) _ _ (fun index => (map.coordinate_eval point index).symm))
      (RationalFunction.eval_congr (density.derivative 1) _ _ (fun index => (map.coordinate_eval point index).symm))
  have actual := congrArg₂ (fun left right : Rational =>
    (map.x.derivative direction).eval (Point.environment point) * left +
      (map.y.derivative direction).eval (Point.environment point) * right) first second
  dsimp only
  rewrite [pullback.composed_derivative point mapDefined targetAdmitted.1 direction,
    pullback.composed_eq, metric.compose_matrix map point mapDefined targetAdmitted.1,
    expressions.first_eq direction 0, expressions.first_eq direction 1,
    Point.environment_zero, Point.environment_one, rho, rate]
  dsimp only [Matrix.add, Matrix.scalarScale]
  exact (Eq.trans (by ring1) actual).trans (by ring1)

namespace Trace

/-- Contract the same retained source first bank with both supplied composed frame-form coefficients. -/
@[expose] def integrandFormula (sourcePartials : FirstDerivatives)
    (forms : Data.Vector (RationalFunction 2) 2) : RationalFunction 2 :=
  RationalFunction.add (RationalFunction.mul ((sourcePartials.get 0).get 0) (forms.get 0))
    (RationalFunction.mul ((sourcePartials.get 0).get 1) (forms.get 1))

end Trace

set_option genInjectivity false in
/-- Specification and source-indexed reading laws for a retained coordinate trace. -/
structure CoordinateTraceLaws (change : FrameChange scaled pullback) {curve : RationalCurve}
    {start stop : Rational} (prepared : Turning.Prepared curve start stop)
    (source : RationalMap) (sourcePartials : FirstDerivatives)
    (coordinates : RationalMap) (partials : FirstDerivatives) : Prop where
  /-- The source map consumes the same original prepared coordinate tables. -/
  source_eq : source = prepared.rationalMap 0
  /-- Every retained first entry is the same original source coordinate derivative. -/
  sourcePartials_eq : FirstDerivatives.Equations source sourcePartials
  /-- Every retained first entry differentiates the same retained coordinate map. -/
  partials_eq : FirstDerivatives.Equations coordinates partials
  /-- Original source and frame domains admit the retained coordinate map. -/
  coordinateDefined : ∀ time, curve.denominatorAt time ≠ 0 →
    change.coordinates.Defined (prepared.chartPoint time) →
    coordinates.Defined (⟨time, 0⟩ : Point Rational)
  /-- The retained coordinate map reads the original frame at the original source point. -/
  coordinateEval : ∀ time, curve.denominatorAt time ≠ 0 →
    change.coordinates.Defined (prepared.chartPoint time) →
    coordinates.eval (⟨time, 0⟩ : Point Rational) = change.coordinates.eval (prepared.chartPoint time)
  /-- Its actual first bank reads the original frame derivative on the source tangent. -/
  coordinateFirst : ∀ time, curve.denominatorAt time ≠ 0 →
    change.coordinates.Defined (prepared.chartPoint time) →
    (⟨((partials.get 0).get 0).eval (Point.environment (⟨time, 0⟩ : Point Rational)),
      ((partials.get 0).get 1).eval (Point.environment (⟨time, 0⟩ : Point Rational))⟩ : Point Rational) =
      change.coordinateTangent (prepared.chartPoint time) (prepared.chartTangent time)

set_option genInjectivity false in
/-- Retained source map, clearing, composite frame-coordinate map, first-partial banks and source-indexed readings. -/
structure CoordinateTrace (change : FrameChange scaled pullback) {curve : RationalCurve} {start stop : Rational}
    (prepared : Turning.Prepared curve start stop) where
  /-- The retained original source curve map. -/
  source : RationalMap
  /-- The supplied actual source map partial bank. -/
  sourcePartials : FirstDerivatives
  /-- The original source clearing bank, retained for full compositions and later constructions. -/
  clearing : Source (Point.environment source)
  /-- The retained source-restricted frame-coordinate map. -/
  coordinates : RationalMap
  /-- When supplied, the original full coordinate composition keeps its shared clearing bank. -/
  coordinateComposition : Option (RationalMap.Composition.Realization change.coordinates source clearing coordinates)
  /-- The supplied actual coordinate partial bank. -/
  partials : FirstDerivatives
  /-- Specification and source-indexed reading laws for the retained coordinate trace. -/
  laws : CoordinateTraceLaws change prepared source sourcePartials coordinates partials

constructive_injectivity CoordinateTrace

namespace CoordinateTrace

/-- The source map consumes the same original prepared coordinate tables. -/
theorem source_eq {change : FrameChange scaled pullback} {curve : RationalCurve} {start stop : Rational}
    {prepared : Turning.Prepared curve start stop} (coordinate : CoordinateTrace change prepared) :
    coordinate.source = prepared.rationalMap 0 :=
  coordinate.laws.source_eq

/-- Every retained first entry is the same original source coordinate derivative. -/
theorem sourcePartials_eq {change : FrameChange scaled pullback} {curve : RationalCurve} {start stop : Rational}
    {prepared : Turning.Prepared curve start stop} (coordinate : CoordinateTrace change prepared) :
    FirstDerivatives.Equations coordinate.source coordinate.sourcePartials :=
  coordinate.laws.sourcePartials_eq

/-- Every retained first entry differentiates the same retained coordinate map. -/
theorem partials_eq {change : FrameChange scaled pullback} {curve : RationalCurve} {start stop : Rational}
    {prepared : Turning.Prepared curve start stop} (coordinate : CoordinateTrace change prepared) :
    FirstDerivatives.Equations coordinate.coordinates coordinate.partials :=
  coordinate.laws.partials_eq

/-- Original source and frame domains admit the retained coordinate map. -/
theorem coordinateDefined {change : FrameChange scaled pullback} {curve : RationalCurve} {start stop : Rational}
    {prepared : Turning.Prepared curve start stop} (coordinate : CoordinateTrace change prepared) :
    ∀ time, curve.denominatorAt time ≠ 0 →
      change.coordinates.Defined (prepared.chartPoint time) →
      coordinate.coordinates.Defined (⟨time, 0⟩ : Point Rational) :=
  coordinate.laws.coordinateDefined

/-- The retained coordinate map reads the original frame at the original source point. -/
theorem coordinateEval {change : FrameChange scaled pullback} {curve : RationalCurve} {start stop : Rational}
    {prepared : Turning.Prepared curve start stop} (coordinate : CoordinateTrace change prepared) :
    ∀ time, curve.denominatorAt time ≠ 0 →
      change.coordinates.Defined (prepared.chartPoint time) →
      coordinate.coordinates.eval (⟨time, 0⟩ : Point Rational) =
        change.coordinates.eval (prepared.chartPoint time) :=
  coordinate.laws.coordinateEval

/-- Its actual first bank reads the original frame derivative on the source tangent. -/
theorem coordinateFirst {change : FrameChange scaled pullback} {curve : RationalCurve} {start stop : Rational}
    {prepared : Turning.Prepared curve start stop} (coordinate : CoordinateTrace change prepared) :
    ∀ time, curve.denominatorAt time ≠ 0 →
      change.coordinates.Defined (prepared.chartPoint time) →
      (⟨((coordinate.partials.get 0).get 0).eval (Point.environment (⟨time, 0⟩ : Point Rational)),
        ((coordinate.partials.get 0).get 1).eval (Point.environment (⟨time, 0⟩ : Point Rational))⟩ : Point Rational) =
        change.coordinateTangent (prepared.chartPoint time) (prepared.chartTangent time) :=
  coordinate.laws.coordinateFirst

end CoordinateTrace

set_option genInjectivity false in
/-- Retained horizontal restriction, output curve preparation, derivative bank and coordinate-to-output laws. -/
structure OutputCurveTrace {change : FrameChange scaled pullback} {curve : RationalCurve} {start stop : Rational}
    {prepared : Turning.Prepared curve start stop} (coordinate : CoordinateTrace change prepared) where
  /-- The retained horizontal restriction of the coordinate map. -/
  horizontal : RationalMap.Horizontal coordinate.coordinates 0
  /-- The independently represented output curve. -/
  outputCurve : RationalCurve
  /-- The supplied output curve preparation with its genuine differential. -/
  outputPrepared : Turning.Prepared outputCurve start stop
  /-- Original coordinate admission gives the actual output quotient domain. -/
  outputDefined : ∀ time, coordinate.coordinates.Defined (⟨time, 0⟩ : Point Rational) →
    outputCurve.denominatorAt time ≠ 0
  /-- The output curve reads the same admitted retained coordinate. -/
  outputPoint : ∀ time, coordinate.coordinates.Defined (⟨time, 0⟩ : Point Rational) →
    outputCurve.point time =
      (⟨(coordinate.coordinates.eval (⟨time, 0⟩ : Point Rational)).x,
        (coordinate.coordinates.eval (⟨time, 0⟩ : Point Rational)).y⟩ : Canonical)
  /-- The output differential reads the same admitted retained first bank. -/
  outputTangent : ∀ time, coordinate.coordinates.Defined (⟨time, 0⟩ : Point Rational) →
    outputPrepared.differential.tangent time =
      (⟨((coordinate.partials.get 0).get 0).eval (Point.environment (⟨time, 0⟩ : Point Rational)),
        ((coordinate.partials.get 0).get 1).eval (Point.environment (⟨time, 0⟩ : Point Rational))⟩ : Canonical)
  /-- The retained actual output-edge coordinate derivative bank. -/
  edgePartials : Data.Vector (DensePolynomial Rational) 2
  /-- These derivatives come from that same original prepared output edge. -/
  edgePartials_eq : edgePartials = outputPrepared.edge.derivatives

constructive_injectivity OutputCurveTrace

set_option genInjectivity false in
/-- Retained composed frame forms, bivariate contraction integrand and horizontal univariate expression. -/
structure IntegrandTrace {change : FrameChange scaled pullback} {curve : RationalCurve} {start stop : Rational}
    {prepared : Turning.Prepared curve start stop} (coordinate : CoordinateTrace change prepared) where
  /-- The two retained original frame-form compositions. -/
  forms : Data.Vector (RationalFunction 2) 2
  /-- The retained scalar forms have the original form domains and readings along the actual source curve. -/
  formsReading : ∀ (time : Rational), curve.denominatorAt time ≠ 0 → ∀ direction,
    (change.forms.get direction).Defined (Point.environment (prepared.chartPoint time)) →
    (forms.get direction).Defined (Point.environment (⟨time, 0⟩ : Point Rational)) ∧
      (forms.get direction).eval (Point.environment (⟨time, 0⟩ : Point Rational)) =
        (change.forms.get direction).eval (Point.environment (prepared.chartPoint time))
  /-- The actual scalar contraction integrand before horizontal restriction. -/
  integrand : RationalFunction 2
  /-- The contraction consumes the same supplied source partials and retained form compositions. -/
  integrand_eq : integrand = Trace.integrandFormula coordinate.sourcePartials forms
  /-- The retained original univariate scalar expression. -/
  expression : RationalPolynomial
  /-- The scalar expression is the horizontal restriction of this same original integrand. -/
  expression_eq : expression = integrand.horizontal 0

constructive_injectivity IntegrandTrace

set_option genInjectivity false in
/-- A retained quotient-curve realization of the original frame change along one original prepared curve.

The original frame change and source preparation remain indices. The bank
adds a coordinate map with proved source-indexed domain, point and tangent
readings, a supplied output curve preparation and scalar-integrand provenance.
Its output reads that same retained coordinate bank. It reuses
the original map, curve, derivative and expression owners; uniform scanner
evidence is supplied independently afterwards.
-/
structure Trace (change : FrameChange scaled pullback) {curve : RationalCurve} {start stop : Rational}
    (prepared : Turning.Prepared curve start stop) where
  /-- The retained source map, clearing, composite coordinate map, partial banks and source-indexed laws. -/
  coordinate : CoordinateTrace change prepared
  /-- The retained horizontal restriction, output curve preparation, derivative bank and output laws. -/
  output : OutputCurveTrace coordinate
  /-- The retained composed frame forms, contraction integrand and univariate scalar expression. -/
  integrand : IntegrandTrace coordinate

constructive_injectivity Trace

namespace Trace

variable {curve : RationalCurve} {start stop : Rational}
  {prepared : Turning.Prepared curve start stop} {change : FrameChange scaled pullback}

/-- A full composition retained by this trace, with its original source and clearing owners. -/
abbrev FullComposition (trace : Trace change prepared) :=
  { composition :
      RationalMap.Composition.Realization change.coordinates trace.coordinate.source
        trace.coordinate.clearing trace.coordinate.coordinates //
    trace.coordinate.coordinateComposition = some composition }

/-- Recover a full composition from the trace's retained composition and its exact option equation. -/
def fullCompositionOfEq (trace : Trace change prepared)
    (composition : RationalMap.Composition.Realization change.coordinates trace.coordinate.source
      trace.coordinate.clearing trace.coordinate.coordinates)
    (same : trace.coordinate.coordinateComposition = some composition) : trace.FullComposition :=
  ⟨composition, same⟩

/-- An actual scalar composition supplies the corresponding original-curve domain and reading. -/
theorem formsReading_ofComposition (prepared : Turning.Prepared curve start stop)
    (change : FrameChange scaled pullback) (source : RationalMap)
    (source_eq : source = prepared.rationalMap 0) (clearing : Source (Point.environment source))
    (forms : Data.Vector (RationalFunction 2) 2)
    (composition : ∀ direction, ScalarComposition (change.forms.get direction) clearing (forms.get direction))
    (time : Rational) (defined : curve.denominatorAt time ≠ 0) (direction : Fin 2)
    (outer : (change.forms.get direction).Defined (Point.environment (prepared.chartPoint time))) :
    (forms.get direction).Defined (Point.environment (⟨time, 0⟩ : Point Rational)) ∧
      (forms.get direction).eval (Point.environment (⟨time, 0⟩ : Point Rational)) =
        (change.forms.get direction).eval (Point.environment (prepared.chartPoint time)) := by
  have sourceDefined : source.Defined (⟨time, 0⟩ : Point Rational) := by
    rewrite [source_eq]
    exact prepared.rationalMap_defined 0 _ defined
  have sourceValue : source.eval (⟨time, 0⟩ : Point Rational) = prepared.chartPoint time := by
    rewrite [source_eq]
    exact prepared.rationalMap_eval 0 _ defined
  have clear := RationalMap.Composition.source_defined source clearing _ sourceDefined
  have mapped : (change.forms.get direction).Defined (fun index =>
      (Point.environment source index).eval (Point.environment (⟨time, 0⟩ : Point Rational))) := by
    rewrite [← sourceValue] at outer
    exact RationalFunction.defined_congr _ _ _
      (fun index => source.coordinate_eval (⟨time, 0⟩ : Point Rational) index) outer
  refine ⟨(composition direction).defined _ clear mapped, ?_⟩
  have actual := RationalFunction.eval_congr (change.forms.get direction) _ _
    (source.coordinate_eval (⟨time, 0⟩ : Point Rational))
  rewrite [sourceValue] at actual
  exact ((composition direction).eval _ clear mapped).trans actual.symm

/-- Adopt a coordinate map and output curve with their source-indexed readings.

The original source, clearing and first banks remain retained. The coordinate
laws refer to the original frame change and source preparation; the output
laws refer to the same retained map and its actual derivative bank.
-/
@[expose] def ofSourceCaches (change : FrameChange scaled pullback) (prepared : Turning.Prepared curve start stop)
    (source : RationalMap) (source_eq : source = prepared.rationalMap 0)
    (sourcePartials : FirstDerivatives) (sourcePartials_eq : FirstDerivatives.Equations source sourcePartials)
    (clearing : Source (Point.environment source))
    (coordinates : RationalMap)
    (coordinateComposition :
      Option (RationalMap.Composition.Realization change.coordinates source clearing coordinates))
    (partials : FirstDerivatives) (partials_eq : FirstDerivatives.Equations coordinates partials)
    (coordinateDefined : ∀ time, curve.denominatorAt time ≠ 0 →
      change.coordinates.Defined (prepared.chartPoint time) → coordinates.Defined (⟨time, 0⟩ : Point Rational))
    (coordinateEval : ∀ time, curve.denominatorAt time ≠ 0 →
      change.coordinates.Defined (prepared.chartPoint time) →
      coordinates.eval (⟨time, 0⟩ : Point Rational) = change.coordinates.eval (prepared.chartPoint time))
    (coordinateFirst : ∀ time, curve.denominatorAt time ≠ 0 →
      change.coordinates.Defined (prepared.chartPoint time) →
      (⟨((partials.get 0).get 0).eval (Point.environment (⟨time, 0⟩ : Point Rational)),
        ((partials.get 0).get 1).eval (Point.environment (⟨time, 0⟩ : Point Rational))⟩ : Point Rational) =
        change.coordinateTangent (prepared.chartPoint time) (prepared.chartTangent time))
    (horizontal : RationalMap.Horizontal coordinates 0) (outputCurve : RationalCurve)
    (outputPrepared : Turning.Prepared outputCurve start stop)
    (outputDefined : ∀ time, coordinates.Defined (⟨time, 0⟩ : Point Rational) →
      outputCurve.denominatorAt time ≠ 0)
    (outputPoint : ∀ time, coordinates.Defined (⟨time, 0⟩ : Point Rational) →
      outputCurve.point time =
        (⟨(coordinates.eval (⟨time, 0⟩ : Point Rational)).x,
          (coordinates.eval (⟨time, 0⟩ : Point Rational)).y⟩ : Canonical))
    (outputTangent : ∀ time, coordinates.Defined (⟨time, 0⟩ : Point Rational) →
      outputPrepared.differential.tangent time =
        (⟨((partials.get 0).get 0).eval (Point.environment (⟨time, 0⟩ : Point Rational)),
          ((partials.get 0).get 1).eval (Point.environment (⟨time, 0⟩ : Point Rational))⟩ : Canonical))
    (edgePartials : Data.Vector (DensePolynomial Rational) 2)
    (edgePartials_eq : edgePartials = outputPrepared.edge.derivatives)
    (forms : Data.Vector (RationalFunction 2) 2)
    (formsReading : ∀ (time : Rational), curve.denominatorAt time ≠ 0 → ∀ direction,
      (change.forms.get direction).Defined (Point.environment (prepared.chartPoint time)) →
      (forms.get direction).Defined (Point.environment (⟨time, 0⟩ : Point Rational)) ∧
        (forms.get direction).eval (Point.environment (⟨time, 0⟩ : Point Rational)) =
          (change.forms.get direction).eval (Point.environment (prepared.chartPoint time)))
    (integrand : RationalFunction 2) (integrand_eq : integrand = integrandFormula sourcePartials forms)
    (expression : RationalPolynomial) (expression_eq : expression = integrand.horizontal 0) :
    Trace change prepared :=
  ⟨⟨source, sourcePartials, clearing, coordinates, coordinateComposition, partials,
      ⟨source_eq, sourcePartials_eq, partials_eq, coordinateDefined, coordinateEval, coordinateFirst⟩⟩,
    ⟨horizontal, outputCurve, outputPrepared, outputDefined, outputPoint, outputTangent, edgePartials,
      edgePartials_eq⟩,
    ⟨forms, formsReading, integrand, integrand_eq, expression, expression_eq⟩⟩

/-- A genuine coordinate composition supplies its source-indexed domain and first-jet readings. -/
theorem composition_readings (change : FrameChange scaled pullback) (prepared : Turning.Prepared curve start stop)
    (source : RationalMap) (source_eq : source = prepared.rationalMap 0)
    (sourcePartials : FirstDerivatives) (sourcePartials_eq : FirstDerivatives.Equations source sourcePartials)
    (clearing : Source (Point.environment source)) (coordinates : RationalMap)
    (composition : RationalMap.Composition.Realization change.coordinates source clearing coordinates)
    (partials : FirstDerivatives) (partials_eq : FirstDerivatives.Equations coordinates partials)
    (time : Rational) (sourceDefined : curve.denominatorAt time ≠ 0)
    (frameDefined : change.coordinates.Defined (prepared.chartPoint time)) :
    coordinates.Defined (⟨time, 0⟩ : Point Rational) ∧
    coordinates.eval (⟨time, 0⟩ : Point Rational) = change.coordinates.eval (prepared.chartPoint time) ∧
    (⟨((partials.get 0).get 0).eval (Point.environment (⟨time, 0⟩ : Point Rational)),
      ((partials.get 0).get 1).eval (Point.environment (⟨time, 0⟩ : Point Rational))⟩ : Point Rational) =
      change.coordinateTangent (prepared.chartPoint time) (prepared.chartTangent time) := by
  have sourceDomain : source.Defined (⟨time, 0⟩ : Point Rational) := by
    rewrite [source_eq]
    exact prepared.rationalMap_defined 0 _ sourceDefined
  have sourceValue : source.eval (⟨time, 0⟩ : Point Rational) = prepared.chartPoint time := by
    rewrite [source_eq]
    exact prepared.rationalMap_eval 0 _ sourceDefined
  have outer : change.coordinates.Defined (source.eval (⟨time, 0⟩ : Point Rational)) := by
    rewrite [sourceValue]
    exact frameDefined
  have equations : FirstDerivatives.Equations (prepared.rationalMap 0) sourcePartials := by
    intro direction component
    have original := sourcePartials_eq direction component
    rewrite [source_eq] at original
    exact original
  have sourceFirst := prepared.rationalMap_first_of_partials 0 sourcePartials equations 0
    (⟨time, 0⟩ : Point Rational) sourceDefined
  simp only [-eq_self, -iff_self, ite_eq_left rfl] at sourceFirst
  have first := composition.first_compose_of_partials change.partials.first change.partials.first_eq
    sourcePartials sourcePartials_eq partials partials_eq (⟨time, 0⟩ : Point Rational) sourceDomain outer 0 0
  have second := composition.first_compose_of_partials change.partials.first change.partials.first_eq
    sourcePartials sourcePartials_eq partials partials_eq (⟨time, 0⟩ : Point Rational) sourceDomain outer 0 1
  have firstSource := congrArg Point.x sourceFirst
  have secondSource := congrArg Point.y sourceFirst
  change ((sourcePartials.get 0).get 0).eval (Point.environment (⟨time, 0⟩ : Point Rational)) =
    (prepared.chartTangent time).x at firstSource
  change ((sourcePartials.get 0).get 1).eval (Point.environment (⟨time, 0⟩ : Point Rational)) =
    (prepared.chartTangent time).y at secondSource
  rewrite [sourceValue, firstSource, secondSource] at first second
  have value := composition.eval _ sourceDomain outer
  rewrite [sourceValue] at value
  exact ⟨composition.defined _ sourceDomain outer, value, Point.ext first second⟩

/-- Adopt a full composition and independently supplied output, deriving its source-indexed readings. -/
@[expose] def ofOutputCaches (change : FrameChange scaled pullback) (prepared : Turning.Prepared curve start stop)
    (source : RationalMap) (source_eq : source = prepared.rationalMap 0)
    (sourcePartials : FirstDerivatives) (sourcePartials_eq : FirstDerivatives.Equations source sourcePartials)
    (clearing : Source (Point.environment source))
    (coordinates : RationalMap)
    (coordinateComposition : RationalMap.Composition.Realization change.coordinates source clearing coordinates)
    (partials : FirstDerivatives) (partials_eq : FirstDerivatives.Equations coordinates partials)
    (horizontal : RationalMap.Horizontal coordinates 0) (outputCurve : RationalCurve)
    (outputPrepared : Turning.Prepared outputCurve start stop)
    (outputDefined : ∀ time, coordinates.Defined (⟨time, 0⟩ : Point Rational) →
      outputCurve.denominatorAt time ≠ 0)
    (outputPoint : ∀ time, coordinates.Defined (⟨time, 0⟩ : Point Rational) →
      outputCurve.point time =
        (⟨(coordinates.eval (⟨time, 0⟩ : Point Rational)).x,
          (coordinates.eval (⟨time, 0⟩ : Point Rational)).y⟩ : Canonical))
    (outputTangent : ∀ time, coordinates.Defined (⟨time, 0⟩ : Point Rational) →
      outputPrepared.differential.tangent time =
        (⟨((partials.get 0).get 0).eval (Point.environment (⟨time, 0⟩ : Point Rational)),
          ((partials.get 0).get 1).eval (Point.environment (⟨time, 0⟩ : Point Rational))⟩ : Canonical))
    (edgePartials : Data.Vector (DensePolynomial Rational) 2)
    (edgePartials_eq : edgePartials = outputPrepared.edge.derivatives)
    (forms : Data.Vector (RationalFunction 2) 2)
    (formsReading : ∀ (time : Rational), curve.denominatorAt time ≠ 0 → ∀ direction,
      (change.forms.get direction).Defined (Point.environment (prepared.chartPoint time)) →
      (forms.get direction).Defined (Point.environment (⟨time, 0⟩ : Point Rational)) ∧
        (forms.get direction).eval (Point.environment (⟨time, 0⟩ : Point Rational)) =
          (change.forms.get direction).eval (Point.environment (prepared.chartPoint time)))
    (integrand : RationalFunction 2) (integrand_eq : integrand = integrandFormula sourcePartials forms)
    (expression : RationalPolynomial) (expression_eq : expression = integrand.horizontal 0) :
    Trace change prepared :=
  ofSourceCaches change prepared source source_eq sourcePartials sourcePartials_eq clearing coordinates
    (some coordinateComposition) partials partials_eq
    (fun time sourceDefined frameDefined =>
      (composition_readings change prepared source source_eq sourcePartials sourcePartials_eq clearing
        coordinates coordinateComposition partials partials_eq time sourceDefined frameDefined).1)
    (fun time sourceDefined frameDefined =>
      (composition_readings change prepared source source_eq sourcePartials sourcePartials_eq clearing
        coordinates coordinateComposition partials partials_eq time sourceDefined frameDefined).2.1)
    (fun time sourceDefined frameDefined =>
      (composition_readings change prepared source source_eq sourcePartials sourcePartials_eq clearing
        coordinates coordinateComposition partials partials_eq time sourceDefined frameDefined).2.2)
    horizontal outputCurve outputPrepared outputDefined outputPoint outputTangent edgePartials edgePartials_eq
    forms formsReading integrand integrand_eq expression expression_eq

/-- Adopt all supplied original composition, curve, partial and scalar caches with their actual source identities. -/
@[expose] def ofCaches (change : FrameChange scaled pullback) (prepared : Turning.Prepared curve start stop)
    (source : RationalMap) (source_eq : source = prepared.rationalMap 0)
    (sourcePartials : FirstDerivatives) (sourcePartials_eq : FirstDerivatives.Equations source sourcePartials)
    (clearing : Source (Point.environment source))
    (coordinates : RationalMap)
    (coordinateComposition : RationalMap.Composition.Realization change.coordinates source clearing coordinates)
    (partials : FirstDerivatives) (partials_eq : FirstDerivatives.Equations coordinates partials)
    (horizontal : RationalMap.Horizontal coordinates 0)
    (outputPrepared : Turning.Prepared horizontal.curve start stop)
    (edgePartials : Data.Vector (DensePolynomial Rational) 2)
    (edgePartials_eq : edgePartials = outputPrepared.edge.derivatives)
    (forms : Data.Vector (RationalFunction 2) 2)
    (formsReading : ∀ (time : Rational), curve.denominatorAt time ≠ 0 → ∀ direction,
      (change.forms.get direction).Defined (Point.environment (prepared.chartPoint time)) →
      (forms.get direction).Defined (Point.environment (⟨time, 0⟩ : Point Rational)) ∧
        (forms.get direction).eval (Point.environment (⟨time, 0⟩ : Point Rational)) =
          (change.forms.get direction).eval (Point.environment (prepared.chartPoint time)))
    (integrand : RationalFunction 2) (integrand_eq : integrand = integrandFormula sourcePartials forms)
    (expression : RationalPolynomial) (expression_eq : expression = integrand.horizontal 0) :
    Trace change prepared :=
  ofOutputCaches change prepared source source_eq sourcePartials sourcePartials_eq clearing coordinates
    coordinateComposition partials partials_eq horizontal horizontal.curve outputPrepared
    (fun time admitted => horizontal.defined time admitted)
    (fun time admitted => horizontal.point time admitted)
    (fun time admitted => horizontal.tangent_of_partials outputPrepared.differential partials partials_eq
      time admitted) edgePartials edgePartials_eq forms formsReading integrand integrand_eq expression expression_eq

/-- Adopt supplied original full expression banks through their exact stored first projections.

Both full parents remain supplied caches. This constructor projects their
actual first vectors and literal derivative equations without rebuilding
either parent or first bank. All other original trace caches are adopted.
-/
@[expose] def ofExpressions (change : FrameChange scaled pullback) (prepared : Turning.Prepared curve start stop)
    (source : RationalMap) (source_eq : source = prepared.rationalMap 0)
    (sourcePartials : RationalMap.Expressions source) (clearing : Source (Point.environment source))
    (coordinates : RationalMap)
    (coordinateComposition : RationalMap.Composition.Realization change.coordinates source clearing coordinates)
    (partials : RationalMap.Expressions coordinates)
    (horizontal : RationalMap.Horizontal coordinates 0)
    (outputPrepared : Turning.Prepared horizontal.curve start stop)
    (edgePartials : Data.Vector (DensePolynomial Rational) 2)
    (edgePartials_eq : edgePartials = outputPrepared.edge.derivatives)
    (forms : Data.Vector (RationalFunction 2) 2)
    (formsReading : ∀ (time : Rational), curve.denominatorAt time ≠ 0 → ∀ direction,
      (change.forms.get direction).Defined (Point.environment (prepared.chartPoint time)) →
      (forms.get direction).Defined (Point.environment (⟨time, 0⟩ : Point Rational)) ∧
        (forms.get direction).eval (Point.environment (⟨time, 0⟩ : Point Rational)) =
          (change.forms.get direction).eval (Point.environment (prepared.chartPoint time)))
    (integrand : RationalFunction 2) (integrand_eq : integrand = integrandFormula sourcePartials.first forms)
    (expression : RationalPolynomial) (expression_eq : expression = integrand.horizontal 0) :
    Trace change prepared :=
  ofCaches change prepared source source_eq sourcePartials.first sourcePartials.first_eq clearing
    coordinates coordinateComposition partials.first partials.first_eq horizontal outputPrepared edgePartials
    edgePartials_eq forms formsReading integrand integrand_eq expression expression_eq

/-- Adopt the actual frame coordinate and form caches, then compute each retained trace cache once.

The frame change and original preparation remain indices. The supplied
coordinate and form records have their exact original projection equations;
their equality transports affect provenance only. Execution consumes those
supplied records without evaluating unrelated frame-change derivative banks.
-/
@[expose] def ofFrameCaches (change : FrameChange scaled pullback)
    (prepared : Turning.Prepared curve start stop)
    (frameCoordinates : RationalMap) (frameCoordinates_eq : frameCoordinates = change.coordinates)
    (frameForms : Data.Vector (RationalFunction 2) 2) (frameForms_eq : frameForms = change.forms) :
    Trace change prepared :=
  let source := prepared.rationalMap 0
  let sourcePartials := FirstDerivatives.ofMap source
  let clearing := Source.ofCoordinates (Point.environment source)
  let composition := RationalMap.Composition.Realization.ofMaps frameCoordinates source clearing
  let coordinates := composition.1
  let coordinateComposition : RationalMap.Composition.Realization change.coordinates source clearing coordinates :=
    frameCoordinates_eq ▸ composition.2
  let partials := FirstDerivatives.ofMap coordinates
  let horizontal := RationalMap.Horizontal.ofMap coordinates 0
  let outputDifferential := RationalCurve.Differential.ofCurve horizontal.curve
  let outputPrepared := Turning.Prepared.ofDifferential outputDifferential start stop
  let edgePartials := outputPrepared.edge.derivatives
  let formBanks := Data.Vector.DependentVector.ofFn
    (fun direction => Guarded.ofInput (frameForms.get direction) clearing)
  let forms := vectorOfFn (fun direction => (formBanks.get direction).result)
  let formsComposition : ∀ direction, ScalarComposition (change.forms.get direction) clearing (forms.get direction) :=
    frameForms_eq ▸ (fun direction =>
      ScalarComposition.guarded (formBanks.get direction) (vectorOfFn_apply _ direction))
  let integrand := integrandFormula sourcePartials forms
  let expression := integrand.horizontal 0
  ofCaches change prepared source rfl sourcePartials (FirstDerivatives.ofMap_equations source)
    clearing coordinates coordinateComposition partials (FirstDerivatives.ofMap_equations coordinates) horizontal
    outputPrepared edgePartials rfl forms
    (formsReading_ofComposition prepared change source rfl clearing forms formsComposition)
    integrand rfl expression rfl

/-- Construct a trace from the original coordinate factory and supplied curve-restricted scalar forms.

The scalar readings are proved on the original prepared curve and retain the
original frame forms. Coordinate composition and the output differential
are still constructed from the original frame coordinates and shared clearing.
-/
@[expose] def ofCoordinateCaches (change : FrameChange scaled pullback)
    (prepared : Turning.Prepared curve start stop)
    (frameCoordinates : RationalMap) (frameCoordinates_eq : frameCoordinates = change.coordinates)
    (forms : Data.Vector (RationalFunction 2) 2)
    (formsReading : ∀ (time : Rational), curve.denominatorAt time ≠ 0 → ∀ direction,
      (change.forms.get direction).Defined (Point.environment (prepared.chartPoint time)) →
      (forms.get direction).Defined (Point.environment (⟨time, 0⟩ : Point Rational)) ∧
        (forms.get direction).eval (Point.environment (⟨time, 0⟩ : Point Rational)) =
          (change.forms.get direction).eval (Point.environment (prepared.chartPoint time))) :
    Trace change prepared :=
  let source := prepared.rationalMap 0
  let sourcePartials := FirstDerivatives.ofMap source
  let clearing := Source.ofCoordinates (Point.environment source)
  let composition := RationalMap.Composition.Realization.ofMaps frameCoordinates source clearing
  let coordinates := composition.1
  let coordinateComposition : RationalMap.Composition.Realization change.coordinates source clearing coordinates :=
    frameCoordinates_eq ▸ composition.2
  let partials := FirstDerivatives.ofMap coordinates
  let horizontal := RationalMap.Horizontal.ofMap coordinates 0
  let outputDifferential := RationalCurve.Differential.ofCurve horizontal.curve
  let outputPrepared := Turning.Prepared.ofDifferential outputDifferential start stop
  let edgePartials := outputPrepared.edge.derivatives
  let integrand := integrandFormula sourcePartials forms
  let expression := integrand.horizontal 0
  ofCaches change prepared source rfl sourcePartials (FirstDerivatives.ofMap_equations source)
    clearing coordinates coordinateComposition partials (FirstDerivatives.ofMap_equations coordinates) horizontal
    outputPrepared edgePartials rfl forms formsReading integrand rfl expression rfl

/-- Compute the original trace from the actual stored frame-coordinate and form projections. -/
@[expose] def ofPrepared (change : FrameChange scaled pullback) (prepared : Turning.Prepared curve start stop) :
    Trace change prepared :=
  ofFrameCaches change prepared change.coordinates rfl change.forms rfl

/-- Frame-cache adoption retains the original prepared source map without rebuilding another source owner. -/
theorem ofFrameCaches_source (change : FrameChange scaled pullback)
    (prepared : Turning.Prepared curve start stop)
    (frameCoordinates : RationalMap) (frameCoordinates_eq : frameCoordinates = change.coordinates)
    (frameForms : Data.Vector (RationalFunction 2) 2) (frameForms_eq : frameForms = change.forms) :
    (ofFrameCaches change prepared frameCoordinates frameCoordinates_eq frameForms frameForms_eq).coordinate.source =
      prepared.rationalMap 0 := rfl

/-- The retained source map has its actual original quotient denominator domain at the same time. -/
theorem source_defined (trace : Trace change prepared) (time : Rational) (defined : curve.denominatorAt time ≠ 0) :
    trace.coordinate.source.Defined (⟨time, 0⟩ : Point Rational) := by
  rewrite [trace.coordinate.source_eq]
  exact prepared.rationalMap_defined 0 _ defined

/-- The retained source map reads the same original physical prepared point. -/
theorem source_eval (trace : Trace change prepared) (time : Rational) (defined : curve.denominatorAt time ≠ 0) :
    trace.coordinate.source.eval (⟨time, 0⟩ : Point Rational) = prepared.chartPoint time := by
  rewrite [trace.coordinate.source_eq]
  exact prepared.rationalMap_eval 0 _ defined

/-- The actual supplied source first bank reads the same original prepared quotient tangent. -/
theorem source_first (trace : Trace change prepared) (time : Rational) (defined : curve.denominatorAt time ≠ 0) :
    (⟨((trace.coordinate.sourcePartials.get 0).get 0).eval (Point.environment (⟨time, 0⟩ : Point Rational)),
      ((trace.coordinate.sourcePartials.get 0).get 1).eval
        (Point.environment (⟨time, 0⟩ : Point Rational))⟩ : Point Rational) =
        prepared.chartTangent time := by
  have equations : FirstDerivatives.Equations (prepared.rationalMap 0) trace.coordinate.sourcePartials := by
    intro direction component
    have original := trace.coordinate.sourcePartials_eq direction component
    rewrite [trace.coordinate.source_eq] at original
    exact original
  have first := prepared.rationalMap_first_of_partials 0 trace.coordinate.sourcePartials equations 0
    (⟨time, 0⟩ : Point Rational) defined
  simp only [-eq_self, -iff_self, ite_eq_left rfl] at first
  exact first

/-- The same retained source clearing bank is admitted wherever the original prepared source curve is defined. -/
theorem clearing_defined (trace : Trace change prepared) (time : Rational)
    (defined : curve.denominatorAt time ≠ 0) :
    trace.coordinate.clearing.Defined (Point.environment (⟨time, 0⟩ : Point Rational)) :=
  RationalMap.Composition.source_defined trace.coordinate.source trace.coordinate.clearing _
    (trace.source_defined time defined)

/-- Both retained composite coordinate domains follow from the original source and frame-coordinate domains. -/
theorem coordinates_defined (trace : Trace change prepared) (time : Rational)
    (defined : curve.denominatorAt time ≠ 0)
    (frameDefined : change.coordinates.Defined (prepared.chartPoint time)) :
    trace.coordinate.coordinates.Defined (⟨time, 0⟩ : Point Rational) :=
  trace.coordinate.coordinateDefined time defined frameDefined

/-- The actual composite map reads the original frame coordinates at the same original prepared point. -/
theorem coordinates_eval (trace : Trace change prepared) (time : Rational)
    (defined : curve.denominatorAt time ≠ 0)
    (frameDefined : change.coordinates.Defined (prepared.chartPoint time)) :
    trace.coordinate.coordinates.eval (⟨time, 0⟩ : Point Rational) =
      change.coordinates.eval (prepared.chartPoint time) :=
  trace.coordinate.coordinateEval time defined frameDefined

/-- The retained output quotient curve is defined on those same original source and frame-coordinate domains. -/
theorem defined (trace : Trace change prepared) (time : Rational) (sourceDefined : curve.denominatorAt time ≠ 0)
    (frameDefined : change.coordinates.Defined (prepared.chartPoint time)) :
    trace.output.outputCurve.denominatorAt time ≠ 0 :=
  trace.output.outputDefined time (trace.coordinates_defined time sourceDefined frameDefined)

/-- The retained actual output curve reads the same original composed frame-coordinate point. -/
theorem point (trace : Trace change prepared) (time : Rational) (sourceDefined : curve.denominatorAt time ≠ 0)
    (frameDefined : change.coordinates.Defined (prepared.chartPoint time)) :
    trace.output.outputCurve.point time =
      (⟨(change.coordinates.eval (prepared.chartPoint time)).x,
        (change.coordinates.eval (prepared.chartPoint time)).y⟩ : Canonical) := by
  have original := trace.output.outputPoint time (trace.coordinates_defined time sourceDefined frameDefined)
  rewrite [trace.coordinates_eval time sourceDefined frameDefined] at original
  exact original

/-- The supplied original output preparation retains that same actual point in its original quadratic parameter. -/
theorem position (trace : Trace change prepared) (time : Rational) (sourceDefined : curve.denominatorAt time ≠ 0)
    (frameDefined : change.coordinates.Defined (prepared.chartPoint time)) :
    trace.output.outputPrepared.position parameter time =
      (⟨(change.coordinates.eval (prepared.chartPoint time)).x,
        (change.coordinates.eval (prepared.chartPoint time)).y⟩ : Pair Rational parameter) :=
  Pair.ext (congrArg Canonical.re (trace.point time sourceDefined frameDefined))
    (congrArg Canonical.im (trace.point time sourceDefined frameDefined))

/-- The same supplied composite first bank obeys the genuine original map-chain rule. -/
theorem first (trace : Trace change prepared) (time : Rational) (sourceDefined : curve.denominatorAt time ≠ 0)
    (frameDefined : change.coordinates.Defined (prepared.chartPoint time)) :
    (⟨((trace.coordinate.partials.get 0).get 0).eval (Point.environment (⟨time, 0⟩ : Point Rational)),
      ((trace.coordinate.partials.get 0).get 1).eval
        (Point.environment (⟨time, 0⟩ : Point Rational))⟩ : Point Rational) =
      change.coordinateTangent (prepared.chartPoint time) (prepared.chartTangent time) :=
  trace.coordinate.coordinateFirst time sourceDefined frameDefined

/-- The supplied output quotient differential reads the genuine retained composite-coordinate velocity. -/
theorem tangent (trace : Trace change prepared) (time : Rational) (sourceDefined : curve.denominatorAt time ≠ 0)
    (frameDefined : change.coordinates.Defined (prepared.chartPoint time)) :
    trace.output.outputPrepared.differential.tangent time =
      (⟨(change.coordinateTangent (prepared.chartPoint time) (prepared.chartTangent time)).x,
        (change.coordinateTangent (prepared.chartPoint time) (prepared.chartTangent time)).y⟩ : Canonical) := by
  have original := trace.output.outputTangent time (trace.coordinates_defined time sourceDefined frameDefined)
  have first := congrArg Point.x (trace.first time sourceDefined frameDefined)
  have second := congrArg Point.y (trace.first time sourceDefined frameDefined)
  change ((trace.coordinate.partials.get 0).get 0).eval (Point.environment (⟨time, 0⟩ : Point Rational)) =
    (change.coordinateTangent (prepared.chartPoint time) (prepared.chartTangent time)).x at first
  change ((trace.coordinate.partials.get 0).get 1).eval (Point.environment (⟨time, 0⟩ : Point Rational)) =
    (change.coordinateTangent (prepared.chartPoint time) (prepared.chartTangent time)).y at second
  rewrite [first, second] at original
  exact original

/-- The original trace reads the same coordinate correction from its actual domains and nonzero quadratic norm.

The retained quotient differential and original formal composition bank
supply the derivative. No inverse source Jacobian or globally positive
density witness is required. A singular source edge therefore retains only
this coordinate-correction interpretation, without a source metric frame.
-/
theorem eta_of_coordinates (trace : Trace change prepared) (time : Rational)
    (sourceDefined : curve.denominatorAt time ≠ 0)
    (coordinates : change.coordinates.Defined (prepared.chartPoint time))
    (normNonzero : change.norm.eval (Point.environment (prepared.chartPoint time)) ≠ 0) :
    change.alongCurve prepared time =
      Turn.Differential.eta (trace.output.outputPrepared.position parameter time)
        (trace.output.outputPrepared.tangent parameter time) := by
  have position := trace.position time sourceDefined coordinates
  have velocity := trace.tangent time sourceDefined coordinates
  have tangent : trace.output.outputPrepared.tangent parameter time =
      (⟨(change.coordinateTangent (prepared.chartPoint time) (prepared.chartTangent time)).x,
        (change.coordinateTangent (prepared.chartPoint time) (prepared.chartTangent time)).y⟩ :
        Pair Rational parameter) :=
    Pair.ext (congrArg Canonical.re velocity) (congrArg Canonical.im velocity)
  exact (change.alongEtaOfCoordinates (prepared.chartPoint time) (prepared.chartTangent time)
    coordinates normNonzero).trans
      (congrArg₂ Turn.Differential.eta position.symm tangent.symm)

/-- The retained scalar expression is defined wherever the original curve and both original forms are defined. -/
theorem expression_defined_of_forms (trace : Trace change prepared) (time : Rational)
    (sourceDefined : curve.denominatorAt time ≠ 0)
    (formDefined : ∀ direction, (change.forms.get direction).Defined
      (Point.environment (prepared.chartPoint time))) :
    trace.integrand.expression.Defined (Cast.Path.ofCoordinate time) := by
  have source := trace.source_defined time sourceDefined
  have first := FirstDerivatives.defined trace.coordinate.sourcePartials trace.coordinate.sourcePartials_eq _ source 0 0
  have second := FirstDerivatives.defined trace.coordinate.sourcePartials
    trace.coordinate.sourcePartials_eq _ source 0 1
  have horizontal := (trace.integrand.formsReading time sourceDefined 0 (formDefined 0)).1
  have vertical := (trace.integrand.formsReading time sourceDefined 1 (formDefined 1)).1
  rewrite [trace.integrand.expression_eq]
  apply (trace.integrand.integrand.horizontal_defined 0 time).mpr
  rewrite [trace.integrand.integrand_eq]
  exact RationalFunction.defined_add _ _ _ (RationalFunction.defined_mul _ _ _ first horizontal)
    (RationalFunction.defined_mul _ _ _ second vertical)

/-- The retained scalar expression reads the original frame form on the actual prepared tangent. -/
theorem expression_eval_of_forms (trace : Trace change prepared) (time : Rational)
    (sourceDefined : curve.denominatorAt time ≠ 0)
    (formDefined : ∀ direction, (change.forms.get direction).Defined
      (Point.environment (prepared.chartPoint time))) :
    trace.integrand.expression.eval (Cast.Path.ofCoordinate time) =
      PolynomialEmbedding.coordinate (change.alongCurve prepared time) := by
  have source := trace.source_defined time sourceDefined
  have first := FirstDerivatives.defined trace.coordinate.sourcePartials trace.coordinate.sourcePartials_eq _ source 0 0
  have second := FirstDerivatives.defined trace.coordinate.sourcePartials
    trace.coordinate.sourcePartials_eq _ source 0 1
  have horizontal := (trace.integrand.formsReading time sourceDefined 0 (formDefined 0)).1
  have vertical := (trace.integrand.formsReading time sourceDefined 1 (formDefined 1)).1
  have sourceFirst := congrArg Point.x (trace.source_first time sourceDefined)
  have sourceSecond := congrArg Point.y (trace.source_first time sourceDefined)
  change ((trace.coordinate.sourcePartials.get 0).get 0).eval (Point.environment (⟨time, 0⟩ : Point Rational)) =
    (prepared.chartTangent time).x at sourceFirst
  change ((trace.coordinate.sourcePartials.get 0).get 1).eval (Point.environment (⟨time, 0⟩ : Point Rational)) =
    (prepared.chartTangent time).y at sourceSecond
  have integrandDefined : trace.integrand.integrand.Defined (Point.environment (⟨time, 0⟩ : Point Rational)) := by
    rewrite [trace.integrand.integrand_eq]
    exact RationalFunction.defined_add _ _ _ (RationalFunction.defined_mul _ _ _ first horizontal)
      (RationalFunction.defined_mul _ _ _ second vertical)
  rewrite [trace.integrand.expression_eq]
  change (trace.integrand.integrand.horizontal 0).eval (⟨time, 0⟩ : Canonical) = _
  rewrite [trace.integrand.integrand.horizontal_eval 0 time integrandDefined]
  apply congrArg PolynomialEmbedding.coordinate
  change trace.integrand.integrand.eval (Point.environment (⟨time, 0⟩ : Point Rational)) = _
  rewrite [trace.integrand.integrand_eq]
  dsimp only [integrandFormula]
  rewrite [RationalFunction.eval_add _ _ _ (RationalFunction.defined_mul _ _ _ first horizontal)
    (RationalFunction.defined_mul _ _ _ second vertical), RationalFunction.eval_mul, RationalFunction.eval_mul,
    (trace.integrand.formsReading time sourceDefined 0 (formDefined 0)).2,
    (trace.integrand.formsReading time sourceDefined 1 (formDefined 1)).2, sourceFirst, sourceSecond]
  rfl

section

variable (trace : Trace change prepared) (time : Rational) (sourceDefined : curve.denominatorAt time ≠ 0)
  {admitted : expressions.Admitted (prepared.chartPoint time)}
  (mapData : RationalMap.Differential expressions (prepared.chartPoint time) admitted)
  {targetAdmitted : metric.Admitted mapData.image}
  {targetData : Field.Differential metric mapData.image targetAdmitted}
  (frame : Gram.Frame targetData.form (factor.parameterMap targetData) (⟨1, 0⟩ : Point Rational))

include sourceDefined mapData frame

/-- The genuine original frame-form contraction equals the retained output curve's actual parameter-D turning rate. -/
theorem eta : change.alongCurve prepared time =
    Turn.Differential.eta (trace.output.outputPrepared.position parameter time)
      (trace.output.outputPrepared.tangent parameter time) := by
  have domain := change.coordinates_defined (factor := factor) mapData targetAdmitted
  have position := trace.position time sourceDefined domain
  have velocity := trace.tangent time sourceDefined domain
  have tangent : trace.output.outputPrepared.tangent parameter time =
      (⟨(change.coordinateTangent (prepared.chartPoint time) (prepared.chartTangent time)).x,
        (change.coordinateTangent (prepared.chartPoint time) (prepared.chartTangent time)).y⟩ :
        Pair Rational parameter) :=
    Pair.ext (congrArg Canonical.re velocity) (congrArg Canonical.im velocity)
  exact (change.alongCurve_eq_eta prepared time mapData frame).trans
    (congrArg₂ Turn.Differential.eta position.symm tangent.symm)

/-- Actual admitted frame data excludes a zero output position here without supplying uniform clearance. -/
theorem nonzero : trace.output.outputPrepared.position parameter time ≠ 0 := by
  rewrite [trace.position time sourceDefined (change.coordinates_defined (factor := factor) mapData targetAdmitted)]
  exact change.coordinates_nonzero mapData frame

/-- The actual output-edge derivative bank gives the same original frame-form contraction after genuine radial
normalization. -/
theorem turning : change.alongCurve prepared time =
    Turn.Path.turning trace.output.outputPrepared.edge trace.output.edgePartials parameter time :=
  (trace.eta time sourceDefined mapData frame).trans
    (trace.output.outputPrepared.edge_turning_parameter factor.parameter_positive trace.output.edgePartials
      trace.output.edgePartials_eq time
      (trace.defined time sourceDefined (change.coordinates_defined (factor := factor) mapData targetAdmitted))
      (trace.nonzero time sourceDefined mapData frame)).symm

/-- Every retained original frame-form composition has the same actual source and frame denominator domains. -/
theorem forms_defined (direction : Fin 2) :
    (trace.integrand.forms.get direction).Defined (Point.environment (⟨time, 0⟩ : Point Rational)) := by
  exact (trace.integrand.formsReading time sourceDefined direction (change.forms_defined mapData frame direction)).1

/-- Each actual retained form composition reads the same original frame coefficient at the prepared physical point. -/
theorem forms_eval (direction : Fin 2) :
    (trace.integrand.forms.get direction).eval (Point.environment (⟨time, 0⟩ : Point Rational)) =
      (change.forms.get direction).eval (Point.environment (prepared.chartPoint time)) := by
  exact (trace.integrand.formsReading time sourceDefined direction (change.forms_defined mapData frame direction)).2

/-- The retained scalar contraction keeps the genuine source first-bank and original form-composition domains. -/
theorem integrand_defined : trace.integrand.integrand.Defined (Point.environment (⟨time, 0⟩ : Point Rational)) := by
  have source := trace.source_defined time sourceDefined
  have first := FirstDerivatives.defined trace.coordinate.sourcePartials trace.coordinate.sourcePartials_eq _ source 0 0
  have second := FirstDerivatives.defined trace.coordinate.sourcePartials
    trace.coordinate.sourcePartials_eq _ source 0 1
  have horizontal := trace.forms_defined time sourceDefined mapData frame 0
  have vertical := trace.forms_defined time sourceDefined mapData frame 1
  rewrite [trace.integrand.integrand_eq]
  dsimp only [integrandFormula]
  exact RationalFunction.defined_add _ _ _ (RationalFunction.defined_mul _ _ _ first horizontal)
    (RationalFunction.defined_mul _ _ _ second vertical)

/-- The constructed scalar integrand reads the actual original frame-form contraction on the same supplied tangent. -/
theorem integrand_eval : trace.integrand.integrand.eval (Point.environment (⟨time, 0⟩ : Point Rational)) =
    change.alongCurve prepared time := by
  have source := trace.source_defined time sourceDefined
  have first := FirstDerivatives.defined trace.coordinate.sourcePartials trace.coordinate.sourcePartials_eq _ source 0 0
  have second := FirstDerivatives.defined trace.coordinate.sourcePartials
    trace.coordinate.sourcePartials_eq _ source 0 1
  have horizontal := trace.forms_defined time sourceDefined mapData frame 0
  have vertical := trace.forms_defined time sourceDefined mapData frame 1
  have sourceFirst := congrArg Point.x (trace.source_first time sourceDefined)
  have sourceSecond := congrArg Point.y (trace.source_first time sourceDefined)
  change ((trace.coordinate.sourcePartials.get 0).get 0).eval (Point.environment (⟨time, 0⟩ : Point Rational)) =
    (prepared.chartTangent time).x at sourceFirst
  change ((trace.coordinate.sourcePartials.get 0).get 1).eval (Point.environment (⟨time, 0⟩ : Point Rational)) =
    (prepared.chartTangent time).y at sourceSecond
  rewrite [trace.integrand.integrand_eq]
  dsimp only [integrandFormula]
  rewrite [RationalFunction.eval_add _ _ _ (RationalFunction.defined_mul _ _ _ first horizontal)
    (RationalFunction.defined_mul _ _ _ second vertical), RationalFunction.eval_mul, RationalFunction.eval_mul,
    trace.forms_eval time sourceDefined mapData frame 0, trace.forms_eval time sourceDefined mapData frame 1,
    sourceFirst, sourceSecond]
  rfl

/-- The retained univariate scalar expression has its same original horizontal denominator domain. -/
theorem expression_defined : trace.integrand.expression.Defined (Cast.Path.ofCoordinate time) := by
  rewrite [trace.integrand.expression_eq]
  exact (trace.integrand.integrand.horizontal_defined 0 time).mpr
    (trace.integrand_defined time sourceDefined mapData frame)

/-- The actual constructed original scalar expression reads the same physical frame-form contraction. -/
theorem expression_eval : trace.integrand.expression.eval (Cast.Path.ofCoordinate time) =
    PolynomialEmbedding.coordinate (change.alongCurve prepared time) := by
  rewrite [trace.integrand.expression_eq]
  change (trace.integrand.integrand.horizontal 0).eval (⟨time, 0⟩ : Canonical) = _
  have original := trace.integrand.integrand.horizontal_eval 0 time
    (trace.integrand_defined time sourceDefined mapData frame)
  change (trace.integrand.integrand.horizontal 0).eval (⟨time, 0⟩ : Canonical) =
    PolynomialEmbedding.coordinate
      (trace.integrand.integrand.eval (Point.environment (⟨time, 0⟩ : Point Rational))) at original
  exact original.trans (congrArg PolynomialEmbedding.coordinate
    (trace.integrand_eval time sourceDefined mapData frame))

end

section

variable {interval : Purelib.Data.Rat.Interval.Bounds}
  (sourceDefined : ∀ time, interval.Contains time → curve.denominatorAt time ≠ 0)
  {admitted : ∀ time, interval.Contains time → expressions.Admitted (prepared.chartPoint time)}
  (mapData : ∀ time (inside : interval.Contains time),
    RationalMap.Differential expressions (prepared.chartPoint time) (admitted time inside))
  {targetAdmitted : ∀ time (inside : interval.Contains time), metric.Admitted (mapData time inside).image}
  {targetData : ∀ time (inside : interval.Contains time),
    Field.Differential metric (mapData time inside).image (targetAdmitted time inside)}
  (frames : ∀ time (inside : interval.Contains time),
    Gram.Frame (targetData time inside).form (factor.parameterMap (targetData time inside))
      (⟨1, 0⟩ : Point Rational))

include sourceDefined mapData frames

/-- Construct the checked original scalar-expression pullback from actual source domains and original frame caches.

The output curve, supplied differential and constructed integrand remain the
same original retained owners. Actual map/metric admissions and supplied
frames give their pointwise domain and turning identities. No uniform
scanner clearance, winding or integral interpretation is inferred here.
-/
theorem expression_pullback (trace : Trace change prepared) :
    Turning.Pullback trace.output.outputPrepared trace.integrand.expression parameter interval :=
  ⟨factor.parameter_positive,
    fun time inside => trace.defined time (sourceDefined time inside)
      (change.coordinates_defined (factor := factor) (mapData time inside) (targetAdmitted time inside)),
    fun time inside => trace.nonzero time (sourceDefined time inside) (mapData time inside) (frames time inside),
    fun time inside => trace.expression_defined time (sourceDefined time inside)
      (mapData time inside) (frames time inside),
    fun time inside => (trace.expression_eval time (sourceDefined time inside)
      (mapData time inside) (frames time inside)).trans
        (congrArg PolynomialEmbedding.coordinate
          (trace.eta time (sourceDefined time inside) (mapData time inside) (frames time inside)))⟩

/-- Adopt an independently supplied original output-path comparison with the constructed actual differential pullback.

The comparison retains its own whole-interval resolution, clearance witnesses,
endpoint caches and signed traversal. Only its original interval is aligned
with the supplied source-domain banks. The constructor neither rescans that
path nor assigns its winding from the differential identity.
-/
@[expose] def reduction (trace : Trace change prepared)
    (comparison : Turn.Path.Winding.Comparison trace.output.outputPrepared.edge parameter)
    (same : comparison.interval = interval) :
    Turning.Reduction trace.output.outputPrepared trace.integrand.expression parameter :=
  Turning.Reduction.ofComparison comparison (same.symm ▸ trace.expression_pullback sourceDefined mapData frames)

/-- Actual reduction construction retains the exact supplied original comparison without re-running its scanner. -/
theorem reduction_comparison (trace : Trace change prepared)
    (comparison : Turn.Path.Winding.Comparison trace.output.outputPrepared.edge parameter)
    (same : comparison.interval = interval) :
    (trace.reduction sourceDefined mapData frames comparison same).val = comparison := rfl

end

open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Program
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Data.Rat.Fraction.Order

/-- The original unit-clock coordinate correction gives the same retained trace coefficient. -/
private theorem coefficient_eq_of_coordinates {sourceCurve : RationalCurve}
    {sourcePrepared : Turning.Prepared sourceCurve 0 1} (trace : Trace change sourcePrepared)
    (time : Rational) (sourceDefined : sourceCurve.denominatorAt time ≠ 0)
    (coordinates : change.coordinates.Defined (sourcePrepared.chartPoint time))
    (normNonzero : change.norm.eval (Point.environment (sourcePrepared.chartPoint time)) ≠ 0) :
    (⟨change.alongCurve sourcePrepared time, 0⟩ : Canonical) =
      trace.output.outputPrepared.turningCoefficient parameter time := by
  rw [Turning.Prepared.turningCoefficient_unit]
  exact congrArg (fun value : Rational => (⟨value, 0⟩ : Canonical))
    (trace.eta_of_coordinates time sourceDefined coordinates normNonzero)

/-- A signed original frame-form coefficient is the same signed turning coefficient of its retained trace.

The physical coefficient uses the prepared source's original differential.
The actual coordinate domain and nonzero norm supply the equality in the
unit clock, with the original determinant parameter and scalar weight.
-/
theorem signed_coefficient_eq_of_coordinates {sourceCurve : RationalCurve}
    {sourcePrepared : Turning.Prepared sourceCurve 0 1} (trace : Trace change sourcePrepared)
    (time weight : Rational) (sourceDefined : sourceCurve.denominatorAt time ≠ 0)
    (coordinates : change.coordinates.Defined (sourcePrepared.chartPoint time))
    (normNonzero : change.norm.eval (Point.environment (sourcePrepared.chartPoint time)) ≠ 0) :
    (⟨weight, 0⟩ : Canonical) *
        RationalForm.coefficient change.forms sourceCurve sourcePrepared.differential time =
      (⟨weight, 0⟩ : Canonical) * trace.output.outputPrepared.turningCoefficient parameter time := by
  apply congrArg (fun coefficient : Canonical => (⟨weight, 0⟩ : Canonical) * coefficient)
  exact (show RationalForm.coefficient change.forms sourceCurve sourcePrepared.differential time =
    (⟨change.alongCurve sourcePrepared time, 0⟩ : Canonical) by rfl).trans
      (trace.coefficient_eq_of_coordinates time sourceDefined coordinates normNonzero)

/-- The same physical correction programme admits its original trace turning coefficient on genuine coordinate domains.

Both actual source and output preparations retain their original quotient
and formal derivative caches. The full unit domain and nonzero original
quadratic norm derive coefficient compatibility. This transports admission
only; neither a source output nor a scanner or period is reconstructed.
-/
theorem turning_admitted_of_coordinates {sourceCurve : RationalCurve}
    {sourcePrepared : Turning.Prepared sourceCurve 0 1} (trace : Trace change sourcePrepared)
    (sourceDefined : ∀ time, 0 ≤ time → time ≤ 1 → sourceCurve.denominatorAt time ≠ 0)
    (coordinates : ∀ time, 0 ≤ time → time ≤ 1 →
      change.coordinates.Defined (sourcePrepared.chartPoint time))
    (normNonzero : ∀ time, 0 ≤ time → time ≤ 1 →
      change.norm.eval (Point.environment (sourcePrepared.chartPoint time)) ≠ 0)
    (program : RefinementProgram)
    (admitted : program.Admits (fun time => (⟨change.alongCurve sourcePrepared time, 0⟩ : Canonical))) :
    program.Admits (trace.output.outputPrepared.turningCoefficient parameter) := by
  apply admitted.congr
  intro time lower upper
  exact trace.coefficient_eq_of_coordinates time (sourceDefined time lower upper) (coordinates time lower upper)
    (normNonzero time lower upper)

section

variable {sourceCurve : RationalCurve}
  {sourcePrepared : Turning.Prepared sourceCurve 0 1} (trace : Trace change sourcePrepared)
  (sourceDefined : ∀ time, 0 ≤ time ∧ time ≤ 1 → sourceCurve.denominatorAt time ≠ 0)
  {mapAdmitted : ∀ time, 0 ≤ time ∧ time ≤ 1 → expressions.Admitted (sourcePrepared.chartPoint time)}
  (mapData : ∀ time (inside : 0 ≤ time ∧ time ≤ 1),
    RationalMap.Differential expressions (sourcePrepared.chartPoint time) (mapAdmitted time inside))
  {targetAdmitted : ∀ time (inside : 0 ≤ time ∧ time ≤ 1), metric.Admitted (mapData time inside).image}
  {targetData : ∀ time (inside : 0 ≤ time ∧ time ≤ 1),
    Field.Differential metric (mapData time inside).image (targetAdmitted time inside)}
  (frames : ∀ time (inside : 0 ≤ time ∧ time ≤ 1),
    Gram.Frame (targetData time inside).form (factor.parameterMap (targetData time inside))
      (⟨1, 0⟩ : Point Rational))

include sourceDefined mapData frames

/-- The same original unit-interval turning coefficient is the genuine retained physical frame-form contraction. -/
private theorem coefficient_eq (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    trace.output.outputPrepared.turningCoefficient parameter time =
      (⟨change.alongCurve sourcePrepared time, 0⟩ : Canonical) := by
  dsimp only [Turning.Prepared.turningCoefficient]
  rewrite [show (0 : Rational) + (1 - 0) * time = time by ring1,
    ← trace.eta time (sourceDefined time inside) (mapData time inside) (frames time inside)]
  apply Canonical.ext
  · change (1 - 0) * _ = _
    ring1
  · rfl

/-- Genuine admission of the retained scalar expression gives the same program physical frame-form meaning.

Actual source denominators, admitted map/metric caches and original frames
identify the expression with contraction of the same frame-change forms.
No physical-program admission, source/output relation or winding is input.
-/
theorem form_admitted (program : RefinementProgram)
    (admitted : program.Admits (fun time => trace.integrand.expression.eval (Cast.Path.ofCoordinate time))) :
    program.Admits (fun time => (⟨change.alongCurve sourcePrepared time, 0⟩ : Canonical)) := by
  apply admitted.congr
  intro time lower upper
  exact trace.expression_eval time (sourceDefined time ⟨lower, upper⟩)
    (mapData time ⟨lower, upper⟩) (frames time ⟨lower, upper⟩)

/-- Actual physical frame-form admission gives the same program its retained trace turning meaning.

The original map, metric and frame domains identify the full retained trace
coefficient on the actual unit interval. The program, models, error scales
and chronological controllers are unchanged; no scalar-expression program
or endpoint-selected interpolation is constructed.
-/
theorem turning_admitted_of_form (program : RefinementProgram)
    (admitted : program.Admits
      (fun time => (⟨change.alongCurve sourcePrepared time, 0⟩ : Canonical))) :
    program.Admits (trace.output.outputPrepared.turningCoefficient parameter) := by
  apply admitted.congr
  intro time lower upper
  exact (trace.coefficient_eq sourceDefined mapData frames time ⟨lower, upper⟩).symm

/-- Genuine scalar-expression admission gives the same program the actual prepared output curve's angular meaning.

The original trace retains the quotient output curve and its supplied
actual derivative caches. The physical unit interval has its true unit
Jacobian; all scalar-expression and frame domains are independently proved.
No program, scanner or endpoint observation is reconstructed.
-/
theorem turning_admitted (program : RefinementProgram)
    (admitted : program.Admits (fun time => trace.integrand.expression.eval (Cast.Path.ofCoordinate time))) :
    program.Admits (trace.output.outputPrepared.turningCoefficient parameter) := by
  apply (trace.form_admitted sourceDefined mapData frames program admitted).congr
  intro time lower upper
  exact (trace.coefficient_eq sourceDefined mapData frames time ⟨lower, upper⟩).symm

/-- Derived physical and angular admissions compare the supplied original outputs through both retained geometries.

The same trace identifies the actual physical form and quotient tangent.
Their independently supplied singleton models retain their own residuals,
allowances and scales. Finite primitive estimates pay the sample difference;
original choosing and observation adopters consume both supplied output and
geometric caches without replaying their factories or assigning a period.
-/
def source_output_equivalent_ofObservations (physical angular : RefinementProgram)
    (physicalAdmitted : physical.Admits
      (fun time => (⟨change.alongCurve sourcePrepared time, 0⟩ : Canonical)))
    (angularAdmitted : angular.Admits (trace.output.outputPrepared.turningCoefficient parameter))
    (physicalOutput angularOutput : CoherentNamed)
    (physicalOriginal : physicalOutput = physical.output) (angularOriginal : angularOutput = angular.output)
    (physicalGeometric angularGeometric : Geometric.GeometricApproximation)
    (physicalGeometricOriginal : physicalGeometric = physical.geometric)
    (angularGeometricOriginal : angularGeometric = angular.geometric) :
    Equivalence.NamedEquivalent physicalOutput.name angularOutput.name := by
  have same := angularAdmitted.congr (fun time lower upper =>
    trace.coefficient_eq sourceDefined mapData frames time ⟨lower, upper⟩)
  let scale := 4 * (physical.errorScale + angular.errorScale)
  have nonnegative : 0 ≤ scale := Arithmetic.mul_nonneg_direct (by decide)
    (Arithmetic.add_le_add_direct physical.errorScale_nonneg angular.errorScale_nonneg)
  let first := Comparison.output_equivalent_geometric_ofObservations physical physicalOutput physicalGeometric
    physicalOriginal physicalGeometricOriginal
  let last := Comparison.output_equivalent_geometric_ofObservations angular angularOutput angularGeometric
    angularOriginal angularGeometricOriginal
  let middle := Comparison.geometricNamed_equivalent_of_samples_close physicalGeometric angularGeometric
    scale nonnegative (by
      intro stage
      rewrite [physicalGeometricOriginal, angularGeometricOriginal,
        RefinementProgram.geometric_sample, RefinementProgram.geometric_sample]
      exact physicalAdmitted.difference_sample_le same stage)
  exact first.trans (middle.trans last.symm)

end

/-- The source first bank's formal acceleration equals the supplied original velocity-curve jet.

The second bank remains a supplied owner with its exact derivative equations.
A proper rational interval and the original curve domains justify the finite
coefficient identity, including either endpoint. No derivative bank or
preparation is reconstructed by this readback.
-/
theorem source_second (trace : Trace change prepared) {velocityCurve : RationalCurve}
    (velocity : velocityCurve.Differential)
    (velocityOriginal : velocityCurve = prepared.differential.tangentCurve)
    (seconds : RationalMap.SecondDerivatives)
    (secondEquations : ∀ direction previous component,
      ((seconds.get direction).get previous).get component =
        ((trace.coordinate.sourcePartials.get previous).get component).derivative direction)
    (first last : Rational) (proper : first < last)
    (domains : ∀ time, first ≤ time → time ≤ last → curve.denominatorAt time ≠ 0)
    (time : Rational) (defined : curve.denominatorAt time ≠ 0) :
    (⟨(((trace.coordinate.sourcePartials.get 0).get 0).derivative 0).eval
        (Point.environment (⟨time, 0⟩ : Point Rational)),
      (((trace.coordinate.sourcePartials.get 0).get 1).derivative 0).eval
        (Point.environment (⟨time, 0⟩ : Point Rational))⟩ : Point Rational) =
      ⟨(velocity.tangent time).re, (velocity.tangent time).im⟩ := by
  have equations : FirstDerivatives.Equations (prepared.rationalMap 0) trace.coordinate.sourcePartials := by
    intro direction component
    have original := trace.coordinate.sourcePartials_eq direction component
    rewrite [trace.coordinate.source_eq] at original
    exact original
  have actual := prepared.rationalMap_second_of_partials velocity velocityOriginal
    trace.coordinate.sourcePartials equations seconds secondEquations first last proper domains time defined
  have component (index : Fin 2) := congrArg
    (fun expression : RationalFunction 2 =>
      expression.eval (Point.environment (⟨time, 0⟩ : Point Rational)))
    (secondEquations 0 0 index).symm
  exact (Point.ext (component 0) (component 1)).trans actual

end Trace

end Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Trace

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Multivariate.RationalFunction.Composition (Guarded)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)

variable {metric : Field} {metricPartials : Field.Expressions metric}
  {connectionExpressions : Expressions metric metricPartials}
  {curvature : Curvature.Expressions connectionExpressions} {parameter : Rational}
  {density : RationalFunction 2}
  {factorization : Field.DeterminantFactor.Factorization metric parameter density}
  {factor : Field.DeterminantFactor metric parameter density}
  {scaled : Scaled curvature factorization}
  {map : RationalMap} {expressions : RationalMap.Expressions map}
  {pullback : Field.Pullback metric expressions} {change : FrameChange scaled pullback}
  {curve : RationalCurve} {start stop : Rational} {prepared : Turning.Prepared curve start stop}

/-- Actual retained map and metric frames derive the whole-vector product on the same original physical curve. -/
theorem relative_product (trace : Trace change prepared)
    (time : Rational) (sourceDefined : curve.denominatorAt time ≠ 0)
    {mapAdmitted : expressions.Admitted (prepared.chartPoint time)}
    (mapData : RationalMap.Differential expressions (prepared.chartPoint time) mapAdmitted)
    {targetAdmitted : metric.Admitted mapData.image}
    {targetData : Field.Differential metric mapData.image targetAdmitted}
    (targetFrame : Gram.Frame targetData.form (factor.parameterMap targetData) (⟨1, 0⟩ : Point Rational))
    {sourceAdmitted : pullback.source.Admitted (prepared.chartPoint time)}
    (sourceData : Field.Differential pullback.source (prepared.chartPoint time) sourceAdmitted)
    {sourceChange : Pair.ParameterMap Rational sourceData.form.determinant parameter}
    (sourceFrame : Gram.Frame sourceData.form sourceChange (⟨1, 0⟩ : Point Rational))
    (oriented : 0 < mapData.factor)
    (parameterTransport : sourceChange.factor = (factor.parameterMap targetData).factor * mapData.factor)
    (vector : Point Rational) :
    trace.output.outputPrepared.position parameter time *
      (⟨(transform sourceFrame.map.matrix vector).x,
        (transform sourceFrame.map.matrix vector).y⟩ : Pair Rational parameter) =
    Pair.scale sourceData.form.matrix.a
      ⟨(transform targetFrame.map.matrix (transform mapData.jacobian vector)).x,
        (transform targetFrame.map.matrix (transform mapData.jacobian vector)).y⟩ := by
  let originalIsometry := pullback.isometryOfCaches mapData targetData sourceData oriented
  have actualTransport : sourceChange.factor = (factor.parameterMap targetData).factor * originalIsometry.factor :=
    parameterTransport.trans (congrArg (fun value => (factor.parameterMap targetData).factor * value)
      (pullback.isometryOfCaches_factor mapData targetData sourceData oriented).symm)
  have actual := sourceFrame.isometry_product targetFrame originalIsometry actualTransport vector
  have original := trace.position time sourceDefined
    (change.coordinates_defined (factor := factor) mapData targetAdmitted)
  have mapped := change.coordinates_eval (factor := factor) mapData targetFrame
  have first : transform mapData.jacobian (⟨1, 0⟩ : Point Rational) =
      (⟨mapData.jacobian.a, mapData.jacobian.c⟩ : Point Rational) := by
    apply Point.ext <;> dsimp only [transform] <;> ring1
  have same := original.trans (congrArg (fun point : Point Rational =>
    (⟨point.x, point.y⟩ : Pair Rational parameter))
    (mapped.trans (congrArg (transform targetFrame.map.matrix) first.symm)))
  exact (congrArg (fun point : Pair Rational parameter => point *
    (⟨(transform sourceFrame.map.matrix vector).x,
      (transform sourceFrame.map.matrix vector).y⟩ : Pair Rational parameter)) same).trans actual

open Purelib.Data.Rat in
/-- The retained phase scan ends in the multiplier for its original chart Jacobian.

The trace's actual final quotient coordinates are the canonical source-axis
column in the target frame. Dividing out the positive original source
quadrance leaves exactly the multiplier used by the physical word seam.
The same retained sample and positive quotient clearing determine its ray.
-/
theorem terminal_multiplier_direction (trace : Trace change prepared)
    (scan : Turn.Path.Winding.Comparison trace.output.outputPrepared.edge parameter)
    (sourceDefined : curve.denominatorAt scan.interval.upper ≠ 0)
    {mapAdmitted : expressions.Admitted (prepared.chartPoint scan.interval.upper)}
    (mapData : RationalMap.Differential expressions (prepared.chartPoint scan.interval.upper) mapAdmitted)
    {targetAdmitted : metric.Admitted mapData.image}
    {targetData : Field.Differential metric mapData.image targetAdmitted}
    {targetChange : Pair.ParameterMap Rational targetData.form.determinant parameter}
    (targetFrame : Gram.Frame targetData.form targetChange (⟨1, 0⟩ : Point Rational))
    (densityDefined : density.Defined (Point.environment mapData.image))
    (densityOriginal : targetChange.factor = density.eval (Point.environment mapData.image))
    {sourceForm : Gram Rational} {sourceChange : Pair.ParameterMap Rational sourceForm.determinant parameter}
    (sourceFrame : Gram.Frame sourceForm sourceChange (⟨1, 0⟩ : Point Rational))
    (isometry : Gram.Isometry sourceForm targetData.form mapData.invertible) :
    scan.traversal.terminal.direction =
      Turn.Direction.ofPair (sourceFrame.mappedReexpression targetFrame mapData.invertible)
        (sourceFrame.mappedReexpression_nonzero targetFrame mapData.invertible isometry) := by
  let phase := sourceFrame.mappedReexpression targetFrame mapData.invertible
  have phaseNonzero := sourceFrame.mappedReexpression_nonzero targetFrame mapData.invertible isometry
  have frameDefined := change.coordinates_defined_of_defined mapData targetAdmitted densityDefined
  have outputDefined := trace.defined scan.interval.upper sourceDefined frameDefined
  have first : transform mapData.jacobian (⟨1, 0⟩ : Point Rational) =
      (⟨mapData.jacobian.a, mapData.jacobian.c⟩ : Point Rational) := by
    apply Point.ext <;> dsimp only [transform] <;> ring1
  let pair (vector : Point Rational) : Pair Rational parameter := ⟨vector.x, vector.y⟩
  have coordinates := change.coordinates_eval_of_map mapData densityDefined targetChange densityOriginal targetFrame
  have column : trace.output.outputPrepared.position parameter scan.interval.upper =
      pair (transform targetFrame.map.matrix (transform mapData.jacobian ⟨1, 0⟩)) :=
    (trace.position scan.interval.upper sourceDefined frameDefined).trans
      (congrArg pair (coordinates.trans
        (congrArg (transform targetFrame.map.matrix) first.symm)))
  have reading : trace.output.outputPrepared.position parameter scan.interval.upper =
      Pair.scale sourceFrame.quadrance phase := by
    refine column.trans ?_
    dsimp only [phase]
    rewrite [sourceFrame.mappedReexpression_original, Pair.scale_scale,
      Fraction.Field.mul_inv_cancel _ sourceFrame.positive.ne', Pair.scale_one]
    rfl
  apply Turn.Direction.ext
  exact (congrArg Turn.Direction.value scan.traversal.terminal.direction_eq).symm.trans
    ((trace.output.outputPrepared.normalized_sample parameter scan.interval.upper scan.traversal.terminal
      outputDefined).trans ((congrArg Turn.Direction.normalizedPair reading).trans
        (congrArg Turn.Direction.value (Turn.Direction.ofPair_scale _ sourceFrame.positive phase phaseNonzero))))

open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge) in
/-- Continue an original lifted word scan in the chart determined by its retained phase branch.

The overlap trace's retained scan fixes the signed phase relative to the
supplied anchor lift. Its final lift acts on the original source word's
saved final lift. The new branch consumes the actual continued scan and the
projected seam relation, preserving both complete turns and the product carry.
-/
def continueBranch (trace : Trace change prepared)
    (phaseScan : Turn.Path.Winding.Comparison trace.output.outputPrepared.edge parameter)
    {phaseInitial : Turn.Lifted parameter} (phaseBranch : Turn.Path.Branch phaseScan.traversal phaseInitial)
    (sourceDefined : curve.denominatorAt phaseScan.interval.upper ≠ 0)
    {mapAdmitted : expressions.Admitted (prepared.chartPoint phaseScan.interval.upper)}
    (mapData : RationalMap.Differential expressions (prepared.chartPoint phaseScan.interval.upper) mapAdmitted)
    {targetAdmitted : metric.Admitted mapData.image}
    {targetData : Field.Differential metric mapData.image targetAdmitted}
    {targetChange : Pair.ParameterMap Rational targetData.form.determinant parameter}
    (targetFrame : Gram.Frame targetData.form targetChange (⟨1, 0⟩ : Point Rational))
    (densityDefined : density.Defined (Point.environment mapData.image))
    (densityOriginal : targetChange.factor = density.eval (Point.environment mapData.image))
    {sourceForm : Gram Rational} {sourceChange : Pair.ParameterMap Rational sourceForm.determinant parameter}
    (sourceFrame : Gram.Frame sourceForm sourceChange (⟨1, 0⟩ : Point Rational))
    (isometry : Gram.Isometry sourceForm targetData.form mapData.invertible)
    {firstEdge nextEdge : PolynomialEdge}
    {sourceScan : Turn.Path.Winding.Comparison firstEdge parameter}
    {sourceInitial : Turn.Lifted parameter} (sourceBranch : Turn.Path.Branch sourceScan.traversal sourceInitial)
    (nextScan : Turn.Path.Winding.Comparison nextEdge parameter)
    (projected : nextScan.traversal.initial.direction = Turn.Direction.multiply phaseScan.traversal.positive
      (Turn.Direction.ofPair (sourceFrame.mappedReexpression targetFrame mapData.invertible)
        (sourceFrame.mappedReexpression_nonzero targetFrame mapData.invertible isometry))
      sourceScan.traversal.terminal.direction) :
    Turn.Path.Branch nextScan.traversal (Turn.Lifted.compose phaseBranch.final sourceBranch.final) := by
  apply Turn.Path.Branch.ofComparison
  have phaseDir := (phaseBranch.terminal_eq).trans
    (trace.terminal_multiplier_direction phaseScan sourceDefined mapData targetFrame
      densityDefined densityOriginal sourceFrame isometry)
  have sourceDir := sourceBranch.terminal_eq
  exact (Turn.Lifted.compose_direction _ _).trans
    ((congrArg₂ (Turn.Direction.multiply phaseScan.traversal.positive) phaseDir sourceDir).trans projected.symm)

/-- The original chart-phase preparation has its exact metric norm and is nonzero.

The retained map and both original metric differentials identify the phase
norm with the source's first metric coefficient times the target frame's
cached quadrance. Actual density and curve domains suffice independently
of the chart orientation. No vector, winding or source reading is assumed.
-/
theorem relative_norm (trace : Trace change prepared)
    (time : Rational) (sourceDefined : curve.denominatorAt time ≠ 0)
    (point : Point Rational) (pointOriginal : prepared.chartPoint time = point)
    {mapAdmitted : expressions.Admitted point}
    (mapData : RationalMap.Differential expressions point mapAdmitted)
    {targetAdmitted : metric.Admitted mapData.image}
    (targetData : Field.Differential metric mapData.image targetAdmitted)
    (densityDefined : density.Defined (Point.environment mapData.image))
    (targetChange : Pair.ParameterMap Rational targetData.form.determinant parameter)
    (targetFactor : targetChange.factor = density.eval (Point.environment mapData.image))
    (targetFrame : Gram.Frame targetData.form targetChange (⟨1, 0⟩ : Point Rational))
    {sourceAdmitted : pullback.source.Admitted point}
    (sourceData : Field.Differential pullback.source point sourceAdmitted) :
    (trace.output.outputPrepared.position parameter time).norm = sourceData.form.matrix.a * targetFrame.quadrance ∧
      0 < (trace.output.outputPrepared.position parameter time).norm ∧
      trace.output.outputPrepared.position parameter time ≠ 0 := by
  cases pointOriginal
  have coordinates := change.coordinates_defined_of_defined mapData targetAdmitted densityDefined
  have position := trace.position time sourceDefined coordinates
  have norm : (trace.output.outputPrepared.position parameter time).norm =
      change.norm.eval (Point.environment (prepared.chartPoint time)) := by
    apply (congrArg (fun value : Pair Rational parameter => value.norm) position).trans
    exact (change.norm_value_of_coordinates coordinates).symm
  have sourceMetric := pullback.source_cache mapData targetData sourceData
  have column : transform mapData.jacobian (⟨1, 0⟩ : Point Rational) =
      (⟨mapData.jacobian.a, mapData.jacobian.c⟩ : Point Rational) := by
    apply Point.ext <;> dsimp only [transform] <;> ring1
  have sourceFirst : targetData.form.quadrance (⟨mapData.jacobian.a, mapData.jacobian.c⟩ : Point Rational) =
      sourceData.form.matrix.a := by
    rewrite [← column, ← targetData.form.pullback_quadrance, ← sourceMetric]
    dsimp only [Gram.quadrance, Gram.pairing]
    ring1
  have actual : (trace.output.outputPrepared.position parameter time).norm =
      sourceData.form.matrix.a * targetFrame.quadrance := by
    rewrite [norm, change.norm_eval_of_map mapData densityDefined targetChange targetFactor targetFrame, sourceFirst]
    ring1
  have positive : 0 < (trace.output.outputPrepared.position parameter time).norm := by
    rewrite [actual]
    exact Arithmetic.mul_pos_direct sourceData.positive.1 targetFrame.positive
  refine ⟨actual, positive, ?_⟩
  intro zero
  have zeroNorm : (trace.output.outputPrepared.position parameter time).norm = 0 := by
    rewrite [zero]
    change (0 : Rational) * 0 + parameter * 0 * 0 = 0
    ring1
  exact positive.ne' zeroNorm

/-- Act on the original source derivative column using three supplied relative-frame scalar caches. -/
def relativeFormula (sourcePartials : RationalMap.FirstDerivatives)
    (first mixed density : RationalFunction 2) : RationalMap :=
  ⟨RationalFunction.add (RationalFunction.mul first ((sourcePartials.get 0).get 0))
      (RationalFunction.mul mixed ((sourcePartials.get 0).get 1)),
    RationalFunction.mul density ((sourcePartials.get 0).get 1)⟩

set_option genInjectivity false in
/-- The relative curve retains three actual scalar compositions and the same source clearing and derivative owners.

Only missing relative-frame map, derivative and prepared-curve data are
stored. Its original scalar Guarded caches share the supplied Trace clearing;
the physical source map, source derivative bank and Trace remain indices.
No scanner, source program, observation, anchor or balance is included.
-/
structure Relative (trace : Trace change prepared) (sourceDensity : RationalFunction 2) where
  /-- The same retained source first-metric scalar composition. -/
  first : Guarded pullback.source.xx trace.coordinate.clearing
  /-- The same retained source mixed-metric scalar composition. -/
  mixed : Guarded pullback.source.xy trace.coordinate.clearing
  /-- The same retained signed source-density composition. -/
  volume : Guarded sourceDensity trace.coordinate.clearing
  /-- The same original relative-coordinate map without reconstructing it. -/
  coordinates : RationalMap
  /-- The saved relative map reads its exact scalar-construction parents and original source derivative column. -/
  coordinates_original :
    coordinates = relativeFormula trace.coordinate.sourcePartials first.result mixed.result volume.result
  /-- The actual same retained relative first-derivative bank. -/
  partials : RationalMap.FirstDerivatives
  /-- The saved relative first bank differentiates that same original coordinate map. -/
  partials_original : RationalMap.FirstDerivatives.Equations coordinates partials
  /-- The original retained horizontal relative curve and its coordinate tables. -/
  horizontal : RationalMap.Horizontal coordinates 0
  /-- The same complete prepared relative curve and original differential caches. -/
  preparation : Turning.Prepared horizontal.curve start stop

namespace Relative

variable {trace : Trace change prepared} {sourceDensity : RationalFunction 2}

/-- Adopt all complete supplied relative scalar, map, derivative and prepared-curve payloads once. -/
def ofCaches (trace : Trace change prepared) (sourceDensity : RationalFunction 2)
    (first : Guarded pullback.source.xx trace.coordinate.clearing)
    (mixed : Guarded pullback.source.xy trace.coordinate.clearing)
    (density : Guarded sourceDensity trace.coordinate.clearing)
    (coordinates : RationalMap)
    (coordinatesOriginal : coordinates =
      relativeFormula trace.coordinate.sourcePartials first.result mixed.result density.result)
    (partials : RationalMap.FirstDerivatives)
    (partialsOriginal : RationalMap.FirstDerivatives.Equations coordinates partials)
    (horizontal : RationalMap.Horizontal coordinates 0)
    (preparation : Turning.Prepared horizontal.curve start stop) : Relative trace sourceDensity :=
  ⟨first, mixed, density, coordinates, coordinatesOriginal, partials, partialsOriginal, horizontal, preparation⟩

/-- The relative cache adopter keeps the exact complete supplied record. -/
private theorem ofCaches_original_proof (trace : Trace change prepared) (sourceDensity : RationalFunction 2)
    (first : Guarded pullback.source.xx trace.coordinate.clearing)
    (mixed : Guarded pullback.source.xy trace.coordinate.clearing)
    (density : Guarded sourceDensity trace.coordinate.clearing)
    (coordinates : RationalMap)
    (coordinatesOriginal : coordinates =
      relativeFormula trace.coordinate.sourcePartials first.result mixed.result density.result)
    (partials : RationalMap.FirstDerivatives)
    (partialsOriginal : RationalMap.FirstDerivatives.Equations coordinates partials)
    (horizontal : RationalMap.Horizontal coordinates 0) (preparation : Turning.Prepared horizontal.curve start stop) :
    ofCaches trace sourceDensity first mixed density coordinates coordinatesOriginal partials partialsOriginal
      horizontal preparation =
    ⟨first, mixed, density, coordinates, coordinatesOriginal,
      partials, partialsOriginal, horizontal, preparation⟩ := rfl

/-- Read the complete original relative record retained by the opaque cache adopter. -/
theorem ofCaches_original (trace : Trace change prepared) (sourceDensity : RationalFunction 2)
    (first : Guarded pullback.source.xx trace.coordinate.clearing)
    (mixed : Guarded pullback.source.xy trace.coordinate.clearing)
    (density : Guarded sourceDensity trace.coordinate.clearing)
    (coordinates : RationalMap)
    (coordinatesOriginal : coordinates =
      relativeFormula trace.coordinate.sourcePartials first.result mixed.result density.result)
    (partials : RationalMap.FirstDerivatives)
    (partialsOriginal : RationalMap.FirstDerivatives.Equations coordinates partials)
    (horizontal : RationalMap.Horizontal coordinates 0) (preparation : Turning.Prepared horizontal.curve start stop) :
    ofCaches trace sourceDensity first mixed density coordinates coordinatesOriginal partials partialsOriginal
      horizontal preparation =
    ⟨first, mixed, density, coordinates, coordinatesOriginal,
      partials, partialsOriginal, horizontal, preparation⟩ :=
  ofCaches_original_proof trace sourceDensity first mixed density coordinates coordinatesOriginal
    partials partialsOriginal horizontal preparation

/-- Construct only missing relative data while adopting the same physical Trace source, clearing and derivative banks.

All three scalar compositions use the same retained clearing. Their actual
results form one coordinate map; one first bank, horizontal curve and full
preparation are computed before any downstream source or observation call.
-/
def prepare (trace : Trace change prepared) (sourceDensity : RationalFunction 2) : Relative trace sourceDensity :=
  let first := Guarded.ofInput pullback.source.xx trace.coordinate.clearing
  let mixed := Guarded.ofInput pullback.source.xy trace.coordinate.clearing
  let density := Guarded.ofInput sourceDensity trace.coordinate.clearing
  let coordinates := relativeFormula trace.coordinate.sourcePartials first.result mixed.result density.result
  let partials := RationalMap.FirstDerivatives.ofMap coordinates
  let horizontal := RationalMap.Horizontal.ofMap coordinates 0
  let preparation := Turning.Prepared.ofCurve horizontal.curve start stop
  ofCaches trace sourceDensity first mixed density coordinates rfl partials
    (RationalMap.FirstDerivatives.ofMap_equations coordinates) horizontal preparation

/-- A supplied scalar composition is defined on the same genuine physical source and outer scalar domains. -/
private theorem scalar_domain {input : RationalFunction 2} (value : Guarded input trace.coordinate.clearing)
    (time : Rational) (sourceDefined : curve.denominatorAt time ≠ 0)
    (inputDefined : input.Defined (Point.environment (prepared.chartPoint time))) :
    value.Domain (Point.environment (⟨time, 0⟩ : Point Rational)) := by
  have original : input.Defined (Point.environment (trace.coordinate.source.eval (⟨time, 0⟩ : Point Rational))) := by
    rewrite [trace.source_eval time sourceDefined]
    exact inputDefined
  exact ⟨trace.clearing_defined time sourceDefined,
    RationalFunction.defined_congr input _ _ (trace.coordinate.source.coordinate_eval _) original⟩

/-- The same guarded scalar cache reads its original physical-point coefficient without an environment equality. -/
private theorem scalar_value {input : RationalFunction 2} (value : Guarded input trace.coordinate.clearing)
    (time : Rational) (sourceDefined : curve.denominatorAt time ≠ 0)
    (inputDefined : input.Defined (Point.environment (prepared.chartPoint time))) :
    value.result.eval (Point.environment (⟨time, 0⟩ : Point Rational)) =
      input.eval (Point.environment (prepared.chartPoint time)) :=
  (value.eval _ (scalar_domain value time sourceDefined inputDefined)).trans
    ((RationalFunction.eval_congr input _ _
      (fun axis => (trace.coordinate.source.coordinate_eval (⟨time, 0⟩ : Point Rational) axis).symm)).trans
        (congrArg (fun point : Point Rational => input.eval (Point.environment point))
          (trace.source_eval time sourceDefined)))

/-- Genuine original source-metric and density domains define the complete retained relative-coordinate map. -/
theorem defined (value : Relative trace sourceDensity) (time : Rational)
    (sourceDefined : curve.denominatorAt time ≠ 0)
    (metricDefined : pullback.source.Defined (prepared.chartPoint time))
    (densityDefined : sourceDensity.Defined (Point.environment (prepared.chartPoint time))) :
    value.coordinates.Defined (⟨time, 0⟩ : Point Rational) := by
  have first := (value.first.defined_iff _).mpr (scalar_domain value.first time sourceDefined metricDefined.1)
  have mixed := (value.mixed.defined_iff _).mpr (scalar_domain value.mixed time sourceDefined metricDefined.2.1)
  have volume := (value.volume.defined_iff _).mpr (scalar_domain value.volume time sourceDefined densityDefined)
  have velocityX := RationalMap.FirstDerivatives.defined trace.coordinate.sourcePartials
    trace.coordinate.sourcePartials_eq
    (⟨time, 0⟩ : Point Rational) (trace.source_defined time sourceDefined) 0 0
  have velocityY := RationalMap.FirstDerivatives.defined trace.coordinate.sourcePartials
    trace.coordinate.sourcePartials_eq
    (⟨time, 0⟩ : Point Rational) (trace.source_defined time sourceDefined) 0 1
  rewrite [value.coordinates_original]
  exact ⟨RationalFunction.defined_add _ _ _
    (RationalFunction.defined_mul _ _ _ first velocityX) (RationalFunction.defined_mul _ _ _ mixed velocityY),
      RationalFunction.defined_mul _ _ _ volume velocityY⟩

/-- The retained relative map reads the original source first metric row and signed density on its true velocity. -/
theorem coordinate_value (value : Relative trace sourceDensity) (time : Rational)
    (sourceDefined : curve.denominatorAt time ≠ 0)
    (metricDefined : pullback.source.Defined (prepared.chartPoint time))
    (densityDefined : sourceDensity.Defined (Point.environment (prepared.chartPoint time))) :
    value.coordinates.eval (⟨time, 0⟩ : Point Rational) =
      ⟨pullback.source.xx.eval (Point.environment (prepared.chartPoint time)) * (prepared.chartTangent time).x +
          pullback.source.xy.eval (Point.environment (prepared.chartPoint time)) * (prepared.chartTangent time).y,
        sourceDensity.eval (Point.environment (prepared.chartPoint time)) * (prepared.chartTangent time).y⟩ := by
  have first := scalar_value value.first time sourceDefined metricDefined.1
  have mixed := scalar_value value.mixed time sourceDefined metricDefined.2.1
  have volume := scalar_value value.volume time sourceDefined densityDefined
  have firstDefined := (value.first.defined_iff _).mpr (scalar_domain value.first time sourceDefined metricDefined.1)
  have mixedDefined := (value.mixed.defined_iff _).mpr (scalar_domain value.mixed time sourceDefined metricDefined.2.1)
  have velocityX := RationalMap.FirstDerivatives.defined trace.coordinate.sourcePartials
    trace.coordinate.sourcePartials_eq
    (⟨time, 0⟩ : Point Rational) (trace.source_defined time sourceDefined) 0 0
  have velocityY := RationalMap.FirstDerivatives.defined trace.coordinate.sourcePartials
    trace.coordinate.sourcePartials_eq
    (⟨time, 0⟩ : Point Rational) (trace.source_defined time sourceDefined) 0 1
  have tangent := trace.source_first time sourceDefined
  have x := congrArg Point.x tangent
  have y := congrArg Point.y tangent
  dsimp only at x y
  rewrite [value.coordinates_original]
  apply Point.ext
  · dsimp only [relativeFormula, RationalMap.eval]
    rewrite [RationalFunction.eval_add _ _ _
      (RationalFunction.defined_mul _ _ _ firstDefined velocityX)
      (RationalFunction.defined_mul _ _ _ mixedDefined velocityY),
      RationalFunction.eval_mul, RationalFunction.eval_mul, first, mixed, x, y]
    rfl
  · dsimp only [relativeFormula, RationalMap.eval]
    rewrite [RationalFunction.eval_mul, volume, y]
    rfl

/-- The same complete relative preparation has its original source-frame coordinate reading at every actual time. -/
theorem position (value : Relative trace sourceDensity) (time : Rational)
    (sourceDefined : curve.denominatorAt time ≠ 0)
    (metricDefined : pullback.source.Defined (prepared.chartPoint time))
    (densityDefined : sourceDensity.Defined (Point.environment (prepared.chartPoint time))) :
    value.preparation.position parameter time =
      ⟨pullback.source.xx.eval (Point.environment (prepared.chartPoint time)) * (prepared.chartTangent time).x +
          pullback.source.xy.eval (Point.environment (prepared.chartPoint time)) * (prepared.chartTangent time).y,
        sourceDensity.eval (Point.environment (prepared.chartPoint time)) * (prepared.chartTangent time).y⟩ := by
  have original := value.horizontal.point time (value.defined time sourceDefined metricDefined densityDefined)
  have coordinates := value.coordinate_value time sourceDefined metricDefined densityDefined
  exact Pair.ext ((congrArg Canonical.re original).trans (congrArg Point.x coordinates))
    ((congrArg Canonical.im original).trans (congrArg Point.y coordinates))

/-- The original guarded coefficient identity gives its genuine chain derivative on the same physical velocity. -/
private theorem scalar_derivative {input : RationalFunction 2} (value : Guarded input trace.coordinate.clearing)
    (time : Rational) (sourceDefined : curve.denominatorAt time ≠ 0)
    (inputDefined : input.Defined (Point.environment (prepared.chartPoint time))) :
    (value.result.derivative 0).eval (Point.environment (⟨time, 0⟩ : Point Rational)) =
      (input.derivative 0).eval (Point.environment (prepared.chartPoint time)) * (prepared.chartTangent time).x +
      (input.derivative 1).eval (Point.environment (prepared.chartPoint time)) * (prepared.chartTangent time).y := by
  have actual := value.derivative_eval _ (scalar_domain value time sourceDefined inputDefined) 0
  have outerFirst := RationalFunction.eval_congr (input.derivative 0) _ _
    (fun axis => (trace.coordinate.source.coordinate_eval (⟨time, 0⟩ : Point Rational) axis).symm)
  have outerSecond := RationalFunction.eval_congr (input.derivative 1) _ _
    (fun axis => (trace.coordinate.source.coordinate_eval (⟨time, 0⟩ : Point Rational) axis).symm)
  rewrite [trace.source_eval time sourceDefined] at outerFirst outerSecond
  have first := congrArg Point.x (trace.source_first time sourceDefined)
  have second := congrArg Point.y (trace.source_first time sourceDefined)
  dsimp only at first second
  rewrite [outerFirst, outerSecond, ← trace.coordinate.sourcePartials_eq 0 0, ← trace.coordinate.sourcePartials_eq 0 1,
    first, second] at actual
  exact actual

/-- The complete retained relative tangent follows from the original coefficient and product derivative banks.

The final acceleration entries differentiate the same stored physical-source
first bank. All scalar compositions use their genuine guarded identities;
no derivative is inferred from pointwise equality of curves.
-/
theorem tangent (value : Relative trace sourceDensity) (time : Rational)
    (sourceDefined : curve.denominatorAt time ≠ 0)
    (metricDefined : pullback.source.Defined (prepared.chartPoint time))
    (densityDefined : sourceDensity.Defined (Point.environment (prepared.chartPoint time))) :
    let point := prepared.chartPoint time
    let velocity := prepared.chartTangent time
    let acceleration : Point Rational :=
      ⟨(((trace.coordinate.sourcePartials.get 0).get 0).derivative 0).eval
          (Point.environment (⟨time, 0⟩ : Point Rational)),
        (((trace.coordinate.sourcePartials.get 0).get 1).derivative 0).eval
          (Point.environment (⟨time, 0⟩ : Point Rational))⟩
    value.preparation.tangent parameter time =
      ⟨((pullback.source.xx.derivative 0).eval (Point.environment point) * velocity.x +
          (pullback.source.xx.derivative 1).eval (Point.environment point) * velocity.y) * velocity.x +
          pullback.source.xx.eval (Point.environment point) * acceleration.x +
        ((pullback.source.xy.derivative 0).eval (Point.environment point) * velocity.x +
          (pullback.source.xy.derivative 1).eval (Point.environment point) * velocity.y) * velocity.y +
          pullback.source.xy.eval (Point.environment point) * acceleration.y,
        ((sourceDensity.derivative 0).eval (Point.environment point) * velocity.x +
          (sourceDensity.derivative 1).eval (Point.environment point) * velocity.y) * velocity.y +
          sourceDensity.eval (Point.environment point) * acceleration.y⟩ := by
  have firstDefined := (value.first.defined_iff _).mpr (scalar_domain value.first time sourceDefined metricDefined.1)
  have mixedDefined := (value.mixed.defined_iff _).mpr (scalar_domain value.mixed time sourceDefined metricDefined.2.1)
  have volumeDefined := (value.volume.defined_iff _).mpr (scalar_domain value.volume time sourceDefined densityDefined)
  have velocityX := RationalMap.FirstDerivatives.defined trace.coordinate.sourcePartials
    trace.coordinate.sourcePartials_eq
    (⟨time, 0⟩ : Point Rational) (trace.source_defined time sourceDefined) 0 0
  have velocityY := RationalMap.FirstDerivatives.defined trace.coordinate.sourcePartials
    trace.coordinate.sourcePartials_eq
    (⟨time, 0⟩ : Point Rational) (trace.source_defined time sourceDefined) 0 1
  have firstValue := scalar_value value.first time sourceDefined metricDefined.1
  have mixedValue := scalar_value value.mixed time sourceDefined metricDefined.2.1
  have volumeValue := scalar_value value.volume time sourceDefined densityDefined
  have firstRate := scalar_derivative value.first time sourceDefined metricDefined.1
  have mixedRate := scalar_derivative value.mixed time sourceDefined metricDefined.2.1
  have volumeRate := scalar_derivative value.volume time sourceDefined densityDefined
  have sourceFirst := congrArg Point.x (trace.source_first time sourceDefined)
  have sourceSecond := congrArg Point.y (trace.source_first time sourceDefined)
  dsimp only at sourceFirst sourceSecond
  have actual := value.horizontal.tangent_of_partials value.preparation.differential value.partials
    value.partials_original time (value.defined time sourceDefined metricDefined densityDefined)
  apply Pair.ext
  · apply (congrArg Canonical.re actual).trans
    rewrite [value.partials_original 0 0, Point.environment_zero, value.coordinates_original]
    dsimp only [relativeFormula]
    rewrite [RationalFunction.derivative_eval_add 0 _ _ _
      (RationalFunction.defined_mul _ _ _ firstDefined velocityX)
      (RationalFunction.defined_mul _ _ _ mixedDefined velocityY),
      RationalFunction.derivative_eval_mul 0 _ _ _ firstDefined velocityX,
      RationalFunction.derivative_eval_mul 0 _ _ _ mixedDefined velocityY,
      firstValue, mixedValue, firstRate, mixedRate, sourceFirst, sourceSecond]
    ring1
  · apply (congrArg Canonical.im actual).trans
    rewrite [value.partials_original 0 1, Point.environment_one, value.coordinates_original]
    dsimp only [relativeFormula]
    rewrite [RationalFunction.derivative_eval_mul 0 _ _ _ volumeDefined velocityY,
      volumeValue, volumeRate, sourceSecond]
    rfl

/-- The retained relative curve is the actual original source-frame action on the original physical velocity. -/
theorem frame_position (value : Relative trace sourceDensity) (time : Rational)
    (sourceDefined : curve.denominatorAt time ≠ 0)
    {sourceAdmitted : pullback.source.Admitted (prepared.chartPoint time)}
    (sourceData : Field.Differential pullback.source (prepared.chartPoint time) sourceAdmitted)
    {sourceChange : Pair.ParameterMap Rational sourceData.form.determinant parameter}
    (sourceFrame : Gram.Frame sourceData.form sourceChange (⟨1, 0⟩ : Point Rational))
    (densityDefined : sourceDensity.Defined (Point.environment (prepared.chartPoint time)))
    (densityOriginal : sourceChange.factor = sourceDensity.eval (Point.environment (prepared.chartPoint time))) :
    value.preparation.position parameter time =
      ⟨(transform sourceFrame.map.matrix (prepared.chartTangent time)).x,
        (transform sourceFrame.map.matrix (prepared.chartTangent time)).y⟩ := by
  have xx := congrArg (fun form : Gram Rational => form.matrix.a) sourceData.form_eq
  have xy := congrArg (fun form : Gram Rational => form.matrix.b) sourceData.form_eq
  change sourceData.form.matrix.a = pullback.source.xx.eval
    (Point.environment (prepared.chartPoint time)) at xx
  change sourceData.form.matrix.b = pullback.source.xy.eval
    (Point.environment (prepared.chartPoint time)) at xy
  rewrite [value.position time sourceDefined sourceAdmitted.1 densityDefined,
    sourceFrame.first_axis_matrix, densityOriginal, xx, xy]
  apply Pair.ext
  · rfl
  · dsimp only [transform]
    ring1

/-- The actual retained relative derivative is the same source-frame product derivative on the original velocity.

The genuine original first bank supplies the acceleration, while the
original metric differential and density law supply both frame variations.
Every scalar composition and complete preparation remains the supplied
cache. The finite coefficient factorization and actual local parameter-map
readback suffice at the same admitted point; no global density extension or
derivative inferred from a pointwise curve equality is required.
-/
theorem frame_tangent (value : Relative trace sourceDensity) (time : Rational)
    (sourceDefined : curve.denominatorAt time ≠ 0)
    {sourceAdmitted : pullback.source.Admitted (prepared.chartPoint time)}
    (sourceData : Field.Differential pullback.source (prepared.chartPoint time) sourceAdmitted)
    (sourceFactor : Field.DeterminantFactor.Factorization pullback.source parameter sourceDensity)
    (sourceConnection : Connection sourceData)
    {sourceChange : Pair.ParameterMap Rational sourceData.form.determinant parameter}
    (sourceFrame : Gram.Frame sourceData.form sourceChange (⟨1, 0⟩ : Point Rational))
    (densityDefined : sourceDensity.Defined (Point.environment (prepared.chartPoint time)))
    (densityOriginal : sourceChange.factor = sourceDensity.eval (Point.environment (prepared.chartPoint time))) :
    let velocity := prepared.chartTangent time
    let acceleration : Point Rational :=
      ⟨(((trace.coordinate.sourcePartials.get 0).get 0).derivative 0).eval
          (Point.environment (⟨time, 0⟩ : Point Rational)),
        (((trace.coordinate.sourcePartials.get 0).get 1).derivative 0).eval
          (Point.environment (⟨time, 0⟩ : Point Rational))⟩
    let variation := Point.Vector.transform (Connection.Frame.variation sourceConnection sourceFrame velocity) velocity
    let tangent := Point.Vector.transform sourceFrame.map.matrix acceleration
    value.preparation.tangent parameter time = ⟨variation.x + tangent.x, variation.y + tangent.y⟩ := by
  have actual := value.tangent time sourceDefined sourceAdmitted.1
    densityDefined
  have first0 : (sourceData.first.get 0).a =
      (pullback.source.xx.derivative 0).eval (Point.environment (prepared.chartPoint time)) :=
    congrArg Matrix.a (sourceData.first_original 0)
  have first1 : (sourceData.first.get 1).a =
      (pullback.source.xx.derivative 1).eval (Point.environment (prepared.chartPoint time)) :=
    congrArg Matrix.a (sourceData.first_original 1)
  have mixed0 : (sourceData.first.get 0).b =
      (pullback.source.xy.derivative 0).eval (Point.environment (prepared.chartPoint time)) :=
    congrArg Matrix.b (sourceData.first_original 0)
  have mixed1 : (sourceData.first.get 1).b =
      (pullback.source.xy.derivative 1).eval (Point.environment (prepared.chartPoint time)) :=
    congrArg Matrix.b (sourceData.first_original 1)
  have first : sourceData.form.matrix.a =
      pullback.source.xx.eval (Point.environment (prepared.chartPoint time)) :=
    congrArg (fun form : Gram Rational => form.matrix.a) sourceData.form_eq
  have mixed : sourceData.form.matrix.b =
      pullback.source.xy.eval (Point.environment (prepared.chartPoint time)) :=
    congrArg (fun form : Gram Rational => form.matrix.b) sourceData.form_eq
  have volume0 := Scaled.density_derivative sourceFactor sourceData sourceConnection
    densityDefined 0
  have volume1 := Scaled.density_derivative sourceFactor sourceData sourceConnection
    densityDefined 1
  have frameDensityOriginal : sourceFrame.map.matrix.d =
      sourceDensity.eval (Point.environment (prepared.chartPoint time)) :=
    (congrArg Matrix.d sourceFrame.first_axis_matrix).trans densityOriginal
  dsimp only at actual ⊢
  apply actual.trans
  rewrite [sourceFrame.first_axis_matrix]
  apply Pair.ext
  · dsimp only [Connection.Frame.variation, Point.Vector.transform, Field.Differential.firstVariation,
      Matrix.add, Matrix.scalarScale]
    rewrite [first0, first1, mixed0, mixed1, first, mixed]
    ring1
  · dsimp only [Connection.Frame.variation, Point.Vector.transform, Field.Differential.firstVariation,
      Matrix.add, Matrix.scalarScale]
    rewrite [frameDensityOriginal, volume0, volume1, densityOriginal]
    dsimp only [Connection.along, Matrix.add, Matrix.scalarScale, Matrix.trace]
    ring1

/-- The original relative curve reads its actual intrinsic covariant quotient and full source connection correction.

The same metric frame and original acceleration cache determine both terms.
The supplied nonzero physical velocity keeps the actual frame denominator
nonzero. The original quadratic parameter and the complete retained curve
preparation remain unchanged; no period or winding relation is supplied.
-/
theorem frame_turning (value : Relative trace sourceDensity) (time : Rational)
    (sourceDefined : curve.denominatorAt time ≠ 0)
    {sourceAdmitted : pullback.source.Admitted (prepared.chartPoint time)}
    (sourceData : Field.Differential pullback.source (prepared.chartPoint time) sourceAdmitted)
    (sourceFactor : Field.DeterminantFactor pullback.source parameter sourceDensity)
    (sourceConnection : Connection sourceData)
    (sourceFrame : Gram.Frame sourceData.form (sourceFactor.parameterMap sourceData) (⟨1, 0⟩ : Point Rational))
    (nonzero : prepared.chartTangent time ≠ ⟨0, 0⟩) :
    let velocity := prepared.chartTangent time
    let acceleration : Point Rational :=
      ⟨(((trace.coordinate.sourcePartials.get 0).get 0).derivative 0).eval
          (Point.environment (⟨time, 0⟩ : Point Rational)),
        (((trace.coordinate.sourcePartials.get 0).get 1).derivative 0).eval
          (Point.environment (⟨time, 0⟩ : Point Rational))⟩
    Turn.Differential.eta (value.preparation.position parameter time) (value.preparation.tangent parameter time) =
      (sourceFrame.map.matrix.d / sourceData.form.quadrance velocity) *
        Point.Determinant.positionDeterminant velocity
          (sourceConnection.covariantDerivative velocity velocity acceleration) -
      (sourceFrame.map.matrix.d / sourceData.form.matrix.a) * (sourceConnection.along velocity).c := by
  rewrite [value.frame_position time sourceDefined sourceData sourceFrame
    (sourceFactor.density_defined (prepared.chartPoint time) sourceAdmitted) rfl,
    value.frame_tangent time sourceDefined sourceData sourceFactor.factorization sourceConnection sourceFrame
      (sourceFactor.density_defined (prepared.chartPoint time) sourceAdmitted) rfl]
  exact Connection.Frame.turning sourceConnection (sourceFactor.parameterMap sourceData) sourceFrame
    (prepared.chartTangent time) (prepared.chartTangent time) _ nonzero

/-- The actual relative and first-column preparations multiply to the same pushed tangent without a source inverse.

The supplied target frame retains the original common parameter. Its
factor reads the genuine composed density, and the relative density reads
that factor times the signed Jacobian determinant. Raw pullback domains
suffice even when the source metric is singular. This is a whole-vector
identity, with no source admission, angular or winding assertion.
-/
theorem product_of_domains (value : Relative trace sourceDensity) (time : Rational)
    (sourceDefined : curve.denominatorAt time ≠ 0)
    (mapDefined : map.Defined (prepared.chartPoint time))
    (targetDefined : metric.Defined (map.eval (prepared.chartPoint time)))
    (composedDensityDefined : change.density.Defined (Point.environment (prepared.chartPoint time)))
    (densityDefined : sourceDensity.Defined (Point.environment (prepared.chartPoint time)))
    {targetForm : Gram Rational}
    {targetChange : Pair.ParameterMap Rational targetForm.determinant parameter}
    (targetFrame : Gram.Frame targetForm targetChange (⟨1, 0⟩ : Point Rational))
    (targetOriginal : targetForm = metric.formAt (map.eval (prepared.chartPoint time)))
    (targetDensityOriginal : targetChange.factor =
      change.density.eval (Point.environment (prepared.chartPoint time)))
    (sourceDensityOriginal : sourceDensity.eval (Point.environment (prepared.chartPoint time)) =
      targetChange.factor *
        (Matrix.RationalFunctions.eval (Point.environment (prepared.chartPoint time))
          expressions.jacobian).determinant) :
    trace.output.outputPrepared.position parameter time * value.preparation.position parameter time =
      Pair.scale (pullback.source.formAt (prepared.chartPoint time)).matrix.a
        ⟨(transform targetFrame.map.matrix
          (transform (Matrix.RationalFunctions.eval (Point.environment (prepared.chartPoint time))
            expressions.jacobian) (prepared.chartTangent time))).x,
          (transform targetFrame.map.matrix
          (transform (Matrix.RationalFunctions.eval (Point.environment (prepared.chartPoint time))
            expressions.jacobian) (prepared.chartTangent time))).y⟩ := by
  let point := prepared.chartPoint time
  let jacobian := Matrix.RationalFunctions.eval (Point.environment point) expressions.jacobian
  let velocity := prepared.chartTangent time
  have metricMatrix : (pullback.source.formAt point).matrix = (targetForm.pullback jacobian).matrix :=
    (congrArg Gram.matrix (pullback.source_form point mapDefined targetDefined)).trans
      (congrArg (fun form : Gram Rational => (form.pullback jacobian).matrix) targetOriginal.symm)
  have composed : pullback.composed.coefficientMatrix point = targetForm.matrix := by
    rewrite [pullback.composed_eq]
    exact (metric.compose_matrix map point mapDefined targetDefined).trans
      (congrArg Gram.matrix targetOriginal.symm)
  have actual := targetFrame.pullback_product jacobian velocity
  rewrite [← metricMatrix] at actual
  have column := trace.position time sourceDefined
    (change.coordinates_defined_of_domains mapDefined targetDefined composedDensityDefined)
  have coordinates := change.coordinates_eval_of_domains mapDefined targetDefined
  change change.coordinates.eval point = _ at coordinates
  rewrite [composed] at coordinates
  have columnOriginal : trace.output.outputPrepared.position parameter time =
      (⟨(transform targetFrame.map.matrix (transform jacobian ⟨1, 0⟩)).x,
        (transform targetFrame.map.matrix (transform jacobian ⟨1, 0⟩)).y⟩ : Pair Rational parameter) := by
    apply column.trans
    rewrite [targetFrame.first_axis_matrix]
    apply Pair.ext
    · apply (congrArg Point.x coordinates).trans
      dsimp only [transform]
      ring1
    · apply (congrArg Point.y coordinates).trans
      rewrite [← targetDensityOriginal]
      dsimp only [transform]
      ring1
  have relative := value.position time sourceDefined (pullback.source_defined point mapDefined targetDefined)
    densityDefined
  have relativeOriginal : value.preparation.position parameter time =
      (⟨(pullback.source.formAt point).matrix.a * velocity.x +
          (pullback.source.formAt point).matrix.b * velocity.y,
        targetChange.factor * jacobian.determinant * velocity.y⟩ : Pair Rational parameter) := by
    apply relative.trans
    apply Pair.ext
    · rfl
    · exact congrArg (fun scalar : Rational => scalar * velocity.y) sourceDensityOriginal
  rewrite [columnOriginal, relativeOriginal]
  exact actual

/-- Genuine formal coefficient and Jacobian jets give the product-rule tangent of both original preparations.

The signed source density is the actual determinant-times-composed-density
expression. Its first jet is derived by formal multiplication and the
retained determinant derivative bank. The target metric factorization gives
the frame first jet on its genuine domain. No source frame, source positivity
or inverse Jacobian is required, including at a singular chart boundary.
-/
theorem product_tangent_of_domains (value : Relative trace sourceDensity) (time : Rational)
    (sourceDefined : curve.denominatorAt time ≠ 0)
    (mapDefined : map.Defined (prepared.chartPoint time))
    (targetAdmitted : metric.Admitted (map.eval (prepared.chartPoint time)))
    (targetDensityDefined : density.Defined (Point.environment (map.eval (prepared.chartPoint time))))
    {targetForm : Gram Rational}
    {targetChange : Pair.ParameterMap Rational targetForm.determinant parameter}
    (targetFrame : Gram.Frame targetForm targetChange (⟨1, 0⟩ : Point Rational))
    (targetOriginal : targetForm = metric.formAt (map.eval (prepared.chartPoint time)))
    (targetDensityOriginal : targetChange.factor =
      change.density.eval (Point.environment (prepared.chartPoint time)))
    (sourceDensityOriginal : sourceDensity = RationalFunction.mul expressions.determinant change.density) :
  let point := prepared.chartPoint time
  let environment := Point.environment point
  let velocity := prepared.chartTangent time
  let acceleration : Point Rational :=
    ⟨(((trace.coordinate.sourcePartials.get 0).get 0).derivative 0).eval
        (Point.environment (⟨time, 0⟩ : Point Rational)),
      (((trace.coordinate.sourcePartials.get 0).get 1).derivative 0).eval
        (Point.environment (⟨time, 0⟩ : Point Rational))⟩
  let jacobian := Matrix.RationalFunctions.eval environment expressions.jacobian
  let jacobianFirst := Matrix.RationalFunctions.eval environment (expressions.jacobianDerivatives.get 0)
  let jacobianSecond := Matrix.RationalFunctions.eval environment (expressions.jacobianDerivatives.get 1)
  let jacobianRate := Matrix.add (Matrix.scalarScale velocity.x jacobianFirst)
    (Matrix.scalarScale velocity.y jacobianSecond)
  let formRate := Matrix.add (Matrix.scalarScale velocity.x (pullback.composed.derivative point 0))
    (Matrix.scalarScale velocity.y (pullback.composed.derivative point 1))
  let densityRate := (change.density.derivative 0).eval environment * velocity.x +
    (change.density.derivative 1).eval environment * velocity.y
  let frameRate : Matrix Rational := ⟨formRate.a, formRate.b, 0, densityRate⟩
  let mapped := transform jacobian velocity
  let mappedBefore := transform jacobianRate velocity
  let mappedAfter := transform jacobian acceleration
  let mappedRate : Point Rational := ⟨mappedBefore.x + mappedAfter.x, mappedBefore.y + mappedAfter.y⟩
  let physical := transform targetFrame.map.matrix mapped
  let physicalBefore := transform frameRate mapped
  let physicalAfter := transform targetFrame.map.matrix mappedRate
  let physicalRate : Point Rational := ⟨physicalBefore.x + physicalAfter.x, physicalBefore.y + physicalAfter.y⟩
  let sourceRate := Matrix.add (Matrix.scalarScale velocity.x (pullback.source.derivative point 0))
    (Matrix.scalarScale velocity.y (pullback.source.derivative point 1))
  trace.output.outputPrepared.tangent parameter time * value.preparation.position parameter time +
    trace.output.outputPrepared.position parameter time * value.preparation.tangent parameter time =
      Pair.scale (pullback.source.formAt point).matrix.a
        (⟨physicalRate.x, physicalRate.y⟩ : Pair Rational parameter) +
      Pair.scale sourceRate.a (⟨physical.x, physical.y⟩ : Pair Rational parameter) := by
  intro point environment velocity acceleration jacobian jacobianFirst jacobianSecond jacobianRate
    formRate densityRate frameRate mapped mappedBefore mappedAfter mappedRate
    physical physicalBefore physicalAfter physicalRate sourceRate
  have outer := RationalFunction.defined_congr density _ _ (map.coordinate_eval point) targetDensityDefined
  have composedDefined : change.density.Defined environment := by
    rewrite [change.density_eq]
    exact RationalFunction.defined_compose _ _ _ (map.coordinate_defined point mapDefined) outer
  have determinantDefined := expressions.determinant_defined point mapDefined
  have volumeDefined : sourceDensity.Defined environment := by
    rewrite [sourceDensityOriginal]
    exact RationalFunction.defined_mul _ _ _ determinantDefined composedDefined
  have sourceMetricDefined := pullback.source_defined point mapDefined targetAdmitted.1
  have composed : pullback.composed.coefficientMatrix point = targetForm.matrix := by
    rewrite [pullback.composed_eq]
    exact (metric.compose_matrix map point mapDefined targetAdmitted.1).trans
      (congrArg Gram.matrix targetOriginal.symm)
  have sourceMatrix : (pullback.source.formAt point).matrix = (targetForm.pullback jacobian).matrix :=
    (congrArg Gram.matrix (pullback.source_form point mapDefined targetAdmitted.1)).trans
      (congrArg (fun form : Gram Rational => (form.pullback jacobian).matrix) targetOriginal.symm)
  have symmetric : formRate.c = formRate.b := by
    dsimp only [formRate, Matrix.add, Matrix.scalarScale]
    rewrite [pullback.composed.derivative_symmetric point 0, pullback.composed.derivative_symmetric point 1]
    rfl
  have densityFirst := change.density_first_of_domains point mapDefined targetAdmitted targetDensityDefined 0
  have densitySecond := change.density_first_of_domains point mapDefined targetAdmitted targetDensityDefined 1
  dsimp only at densityFirst densitySecond
  rewrite [composed, ← targetDensityOriginal] at densityFirst densitySecond
  have densityJet : formRate.a * targetForm.matrix.d + targetForm.matrix.a * formRate.d -
      2 * targetForm.matrix.b * formRate.b = 2 * targetChange.factor * densityRate * parameter := by
    have actual := congrArg₂ (fun left right : Rational => velocity.x * left + velocity.y * right)
      densityFirst densitySecond
    dsimp only [formRate, Matrix.add, Matrix.scalarScale, densityRate]
    exact (Eq.trans (by ring1) actual).trans (by ring1)
  have actual := targetFrame.pullback_product_derivative jacobian jacobianRate formRate densityRate
    symmetric densityJet velocity acceleration
  dsimp only at actual
  have column := trace.position time sourceDefined
    (change.coordinates_defined_of_domains mapDefined targetAdmitted.1 composedDefined)
  have columnRate : trace.output.outputPrepared.tangent parameter time =
      (⟨(change.coordinateTangent point velocity).x, (change.coordinateTangent point velocity).y⟩ :
        Pair Rational parameter) := by
    have original := trace.tangent time sourceDefined
      (change.coordinates_defined_of_domains mapDefined targetAdmitted.1 composedDefined)
    exact Pair.ext (congrArg Canonical.re original) (congrArg Canonical.im original)
  have coordinates := change.coordinates_eval_of_domains mapDefined targetAdmitted.1
  have coordinatesFirst := change.coordinates_first_eval_of_domains mapDefined targetAdmitted.1 composedDefined 0
  have coordinatesSecond := change.coordinates_first_eval_of_domains mapDefined targetAdmitted.1 composedDefined 1
  dsimp only at coordinates coordinatesFirst coordinatesSecond
  rewrite [composed, ← targetDensityOriginal] at coordinates coordinatesFirst coordinatesSecond
  have relative := value.position time sourceDefined sourceMetricDefined volumeDefined
  have relativeRate := value.tangent time sourceDefined sourceMetricDefined volumeDefined
  dsimp only at relativeRate
  have volume : sourceDensity.eval environment = targetChange.factor * jacobian.determinant := by
    rewrite [sourceDensityOriginal, RationalFunction.eval_mul, expressions.determinant_eval point mapDefined,
      ← targetDensityOriginal]
    ring1
  have volumeRate (direction : Fin 2) : (sourceDensity.derivative direction).eval environment =
      let variation := Matrix.RationalFunctions.eval environment (expressions.jacobianDerivatives.get direction)
      (variation.a * jacobian.d + jacobian.a * variation.d -
        variation.b * jacobian.c - jacobian.b * variation.c) * targetChange.factor +
        jacobian.determinant * (change.density.derivative direction).eval environment := by
    have determinant := Matrix.RationalFunctions.derivative_eval_determinant direction environment
      expressions.jacobian (expressions.jacobian_defined point mapDefined)
    rewrite [← expressions.determinant_eq, ← expressions.jacobian_derivative_original direction] at determinant
    rewrite [sourceDensityOriginal, RationalFunction.derivative_eval_mul direction _ _ _
      determinantDefined composedDefined, determinant, expressions.determinant_eval point mapDefined,
      ← targetDensityOriginal]
    rfl
  have sourceFirst := pullback.source_derivative point mapDefined targetAdmitted.1 0
  have sourceSecond := pullback.source_derivative point mapDefined targetAdmitted.1 1
  dsimp only at sourceFirst sourceSecond
  rewrite [composed] at sourceFirst sourceSecond
  have firstX := congrArg Point.x coordinatesFirst
  have firstY := congrArg Point.y coordinatesFirst
  have secondX := congrArg Point.x coordinatesSecond
  have secondY := congrArg Point.y coordinatesSecond
  dsimp only at firstX firstY secondX secondY
  have xx : pullback.source.xx.eval environment = (targetForm.pullback jacobian).matrix.a :=
    congrArg Matrix.a sourceMatrix
  have xy : pullback.source.xy.eval environment = (targetForm.pullback jacobian).matrix.b :=
    congrArg Matrix.b sourceMatrix
  have xxFirst : (pullback.source.xx.derivative 0).eval environment = _ := congrArg Matrix.a sourceFirst
  have xyFirst : (pullback.source.xy.derivative 0).eval environment = _ := congrArg Matrix.b sourceFirst
  have xxSecond : (pullback.source.xx.derivative 1).eval environment = _ := congrArg Matrix.a sourceSecond
  have xySecond : (pullback.source.xy.derivative 1).eval environment = _ := congrArg Matrix.b sourceSecond
  have firstProduct := congrArg₂ (fun left right : Pair Rational parameter => left * right) columnRate relative
  have secondProduct := congrArg₂ (fun left right : Pair Rational parameter => left * right) column relativeRate
  have leftOriginal := congrArg₂ (fun left right : Pair Rational parameter => left + right) firstProduct secondProduct
  apply leftOriginal.trans
  apply Pair.ext
  all_goals
    simp only [Pair.add_re, Pair.add_im, Pair.mul_re, Pair.mul_im, Pair.scale]
    rewrite [congrArg Point.x coordinates, congrArg Point.y coordinates]
    dsimp only [coordinateTangent]
    rewrite [firstX, firstY, secondX, secondY]
    rewrite [volume, volumeRate 0, volumeRate 1, xx, xy, xxFirst, xyFirst, xxSecond, xySecond]
  · have original := congrArg Pair.re actual
    simp only [Pair.add_re, Pair.mul_re, Pair.scale] at original
    apply (Eq.trans ?_ original).trans ?_
    · rewrite [targetFrame.first_axis_matrix]
      dsimp only [jacobianRate, formRate, densityRate, Matrix.add, Matrix.scalarScale,
        transform, Gram.pullback, Gram.ofMatrix, Gram.pullbackVariation, Matrix.mul,
        Matrix.transpose, Matrix.determinant]
      ring1
    · dsimp only [sourceRate]
      rewrite [sourceMatrix, sourceFirst, sourceSecond]
      dsimp only [physical, physicalRate, physicalBefore, physicalAfter, frameRate,
        mapped, mappedRate, mappedBefore, mappedAfter, jacobianRate, formRate, densityRate,
        transform, Gram.pullbackVariation, Matrix.add, Matrix.scalarScale, Matrix.mul, Matrix.transpose]
      ring1
  · have original := congrArg Pair.im actual
    simp only [Pair.add_im, Pair.mul_im, Pair.scale] at original
    apply (Eq.trans ?_ original).trans ?_
    · rewrite [targetFrame.first_axis_matrix]
      dsimp only [jacobianRate, formRate, densityRate, Matrix.add, Matrix.scalarScale,
        transform, Gram.pullback, Gram.ofMatrix, Gram.pullbackVariation, Matrix.mul,
        Matrix.transpose, Matrix.determinant]
      ring1
    · dsimp only [sourceRate]
      rewrite [sourceMatrix, sourceFirst, sourceSecond]
      dsimp only [physical, physicalRate, physicalBefore, physicalAfter, frameRate,
        mapped, mappedRate, mappedBefore, mappedAfter, jacobianRate, formRate, densityRate,
        transform, Gram.pullbackVariation, Matrix.add, Matrix.scalarScale, Matrix.mul, Matrix.transpose]
      ring1

/-- The same actual product-rule tangent identifies frame plus relative turning with physical turning.

The original three positions and source first coefficient are explicitly
nonzero. The signed-density factory and genuine formal jets derive both
product identities; the original radial-scaling and product turning laws
then remove the scalar derivative. No source frame, winding or angular
source balance is supplied.
-/
theorem product_eta_of_domains (value : Relative trace sourceDensity) (time : Rational)
    (sourceDefined : curve.denominatorAt time ≠ 0)
    (mapDefined : map.Defined (prepared.chartPoint time))
    (targetAdmitted : metric.Admitted (map.eval (prepared.chartPoint time)))
    (targetDensityDefined : density.Defined (Point.environment (map.eval (prepared.chartPoint time))))
    {targetForm : Gram Rational}
    {targetChange : Pair.ParameterMap Rational targetForm.determinant parameter}
    (targetFrame : Gram.Frame targetForm targetChange (⟨1, 0⟩ : Point Rational))
    (targetOriginal : targetForm = metric.formAt (map.eval (prepared.chartPoint time)))
    (targetDensityOriginal : targetChange.factor =
      change.density.eval (Point.environment (prepared.chartPoint time)))
    (sourceDensityOriginal : sourceDensity = RationalFunction.mul expressions.determinant change.density)
    (columnNonzero : trace.output.outputPrepared.position parameter time ≠ 0)
    (relativeNonzero : value.preparation.position parameter time ≠ 0)
    (physicalNonzero : (⟨(transform targetFrame.map.matrix
      (transform (Matrix.RationalFunctions.eval (Point.environment (prepared.chartPoint time))
        expressions.jacobian) (prepared.chartTangent time))).x,
      (transform targetFrame.map.matrix
      (transform (Matrix.RationalFunctions.eval (Point.environment (prepared.chartPoint time))
        expressions.jacobian) (prepared.chartTangent time))).y⟩ : Pair Rational parameter) ≠ 0)
    (scaleNonzero : (pullback.source.formAt (prepared.chartPoint time)).matrix.a ≠ 0) :
  let point := prepared.chartPoint time
  let environment := Point.environment point
  let velocity := prepared.chartTangent time
  let acceleration : Point Rational :=
    ⟨(((trace.coordinate.sourcePartials.get 0).get 0).derivative 0).eval
        (Point.environment (⟨time, 0⟩ : Point Rational)),
      (((trace.coordinate.sourcePartials.get 0).get 1).derivative 0).eval
        (Point.environment (⟨time, 0⟩ : Point Rational))⟩
  let jacobian := Matrix.RationalFunctions.eval environment expressions.jacobian
  let jacobianFirst := Matrix.RationalFunctions.eval environment (expressions.jacobianDerivatives.get 0)
  let jacobianSecond := Matrix.RationalFunctions.eval environment (expressions.jacobianDerivatives.get 1)
  let jacobianRate := Matrix.add (Matrix.scalarScale velocity.x jacobianFirst)
    (Matrix.scalarScale velocity.y jacobianSecond)
  let formRate := Matrix.add (Matrix.scalarScale velocity.x (pullback.composed.derivative point 0))
    (Matrix.scalarScale velocity.y (pullback.composed.derivative point 1))
  let densityRate := (change.density.derivative 0).eval environment * velocity.x +
    (change.density.derivative 1).eval environment * velocity.y
  let frameRate : Matrix Rational := ⟨formRate.a, formRate.b, 0, densityRate⟩
  let mapped := transform jacobian velocity
  let mappedBefore := transform jacobianRate velocity
  let mappedAfter := transform jacobian acceleration
  let mappedRate : Point Rational := ⟨mappedBefore.x + mappedAfter.x, mappedBefore.y + mappedAfter.y⟩
  let physical := transform targetFrame.map.matrix mapped
  let physicalBefore := transform frameRate mapped
  let physicalAfter := transform targetFrame.map.matrix mappedRate
  let physicalRate : Point Rational := ⟨physicalBefore.x + physicalAfter.x, physicalBefore.y + physicalAfter.y⟩
  Turn.Differential.eta (trace.output.outputPrepared.position parameter time)
    (trace.output.outputPrepared.tangent parameter time) +
    Turn.Differential.eta (value.preparation.position parameter time) (value.preparation.tangent parameter time) =
      Turn.Differential.eta (⟨physical.x, physical.y⟩ : Pair Rational parameter)
        ⟨physicalRate.x, physicalRate.y⟩ := by
  intro point environment velocity acceleration jacobian jacobianFirst jacobianSecond jacobianRate
    formRate densityRate frameRate mapped mappedBefore mappedAfter mappedRate
    physical physicalBefore physicalAfter physicalRate
  let sourceRate := Matrix.add (Matrix.scalarScale velocity.x (pullback.source.derivative point 0))
    (Matrix.scalarScale velocity.y (pullback.source.derivative point 1))
  have outer := RationalFunction.defined_congr density _ _ (map.coordinate_eval point) targetDensityDefined
  have composedDefined : change.density.Defined environment := by
    rewrite [change.density_eq]
    exact RationalFunction.defined_compose _ _ _ (map.coordinate_defined point mapDefined) outer
  have volumeDefined : sourceDensity.Defined environment := by
    rewrite [sourceDensityOriginal]
    exact RationalFunction.defined_mul _ _ _ (expressions.determinant_defined point mapDefined) composedDefined
  have volume : sourceDensity.eval environment = targetChange.factor * jacobian.determinant := by
    rewrite [sourceDensityOriginal, RationalFunction.eval_mul, expressions.determinant_eval point mapDefined,
      ← targetDensityOriginal]
    ring1
  have positionOriginal := value.product_of_domains time sourceDefined mapDefined targetAdmitted.1
    composedDefined volumeDefined targetFrame targetOriginal targetDensityOriginal volume
  have tangentOriginal := value.product_tangent_of_domains time sourceDefined mapDefined targetAdmitted
    targetDensityDefined targetFrame targetOriginal targetDensityOriginal sourceDensityOriginal
  exact Turn.Differential.product_scale_derivative factorization.parameter_positive
    (trace.output.outputPrepared.position parameter time) (value.preparation.position parameter time)
    (trace.output.outputPrepared.tangent parameter time) (value.preparation.tangent parameter time)
    (⟨physical.x, physical.y⟩ : Pair Rational parameter) ⟨physicalRate.x, physicalRate.y⟩
    columnNonzero relativeNonzero physicalNonzero (pullback.source.formAt point).matrix.a sourceRate.a
    scaleNonzero positionOriginal tangentOriginal

/-- Actual signed source and target frame transport derives the whole physical-velocity product.

The source density is the retained parameter-map factor, while the supplied
signed determinant law transports it through the same original Jacobian.
The relative curve and original Trace keep their own full preparations.
-/
theorem product (value : Relative trace sourceDensity) (time : Rational)
    (sourceDefined : curve.denominatorAt time ≠ 0)
    {mapAdmitted : expressions.Admitted (prepared.chartPoint time)}
    (mapData : RationalMap.Differential expressions (prepared.chartPoint time) mapAdmitted)
    {targetAdmitted : metric.Admitted mapData.image}
    {targetData : Field.Differential metric mapData.image targetAdmitted}
    (targetFrame : Gram.Frame targetData.form (factor.parameterMap targetData) (⟨1, 0⟩ : Point Rational))
    {sourceAdmitted : pullback.source.Admitted (prepared.chartPoint time)}
    (sourceData : Field.Differential pullback.source (prepared.chartPoint time) sourceAdmitted)
    {sourceChange : Pair.ParameterMap Rational sourceData.form.determinant parameter}
    (sourceFrame : Gram.Frame sourceData.form sourceChange (⟨1, 0⟩ : Point Rational))
    (densityDefined : sourceDensity.Defined (Point.environment (prepared.chartPoint time)))
    (densityOriginal : sourceChange.factor = sourceDensity.eval (Point.environment (prepared.chartPoint time)))
    (oriented : 0 < mapData.factor)
    (parameterTransport : sourceChange.factor = (factor.parameterMap targetData).factor * mapData.factor) :
    trace.output.outputPrepared.position parameter time * value.preparation.position parameter time =
      Pair.scale sourceData.form.matrix.a
        ⟨(transform targetFrame.map.matrix (transform mapData.jacobian (prepared.chartTangent time))).x,
          (transform targetFrame.map.matrix (transform mapData.jacobian (prepared.chartTangent time))).y⟩ := by
  rewrite [value.frame_position time sourceDefined sourceData sourceFrame densityDefined densityOriginal]
  exact trace.relative_product time sourceDefined mapData targetFrame sourceData sourceFrame oriented
    parameterTransport (prepared.chartTangent time)

/-- The original preparation branch returns the exact complete seven-payload constructor tuple. -/
private theorem prepare_original_proof
    (trace : Trace change prepared) (sourceDensity : RationalFunction 2) :
    prepare trace sourceDensity =
      let first := Guarded.ofInput pullback.source.xx trace.coordinate.clearing
      let mixed := Guarded.ofInput pullback.source.xy trace.coordinate.clearing
      let volume := Guarded.ofInput sourceDensity trace.coordinate.clearing
      let coordinates := relativeFormula trace.coordinate.sourcePartials first.result mixed.result volume.result
      let partials := RationalMap.FirstDerivatives.ofMap coordinates
      let horizontal := RationalMap.Horizontal.ofMap coordinates 0
      let preparation := Turning.Prepared.ofCurve horizontal.curve start stop
      ⟨first, mixed, volume, coordinates, rfl, partials,
        RationalMap.FirstDerivatives.ofMap_equations coordinates, horizontal, preparation⟩ := rfl

/-- The opaque relative preparation has its complete all-input factory and payload equation.

The same Trace supplies its original source first bank and clearing to the
three missing scalar compositions. Every original result, derivative bank,
horizontal curve and complete preparation remains the exact tuple payload.
-/
theorem prepare_original
    (trace : Trace change prepared) (sourceDensity : RationalFunction 2) :
    prepare trace sourceDensity =
      let first := Guarded.ofInput pullback.source.xx trace.coordinate.clearing
      let mixed := Guarded.ofInput pullback.source.xy trace.coordinate.clearing
      let volume := Guarded.ofInput sourceDensity trace.coordinate.clearing
      let coordinates := relativeFormula trace.coordinate.sourcePartials first.result mixed.result volume.result
      let partials := RationalMap.FirstDerivatives.ofMap coordinates
      let horizontal := RationalMap.Horizontal.ofMap coordinates 0
      let preparation := Turning.Prepared.ofCurve horizontal.curve start stop
      ⟨first, mixed, volume, coordinates, rfl, partials,
        RationalMap.FirstDerivatives.ofMap_equations coordinates, horizontal, preparation⟩ :=
  prepare_original_proof trace sourceDensity

/-- The once-built relative map has its exact original three guarded scalar parents and source first bank. -/
theorem prepare_coordinates (trace : Trace change prepared) (sourceDensity : RationalFunction 2) :
    (prepare trace sourceDensity).coordinates = relativeFormula trace.coordinate.sourcePartials
      (Guarded.ofInput pullback.source.xx trace.coordinate.clearing).result
      (Guarded.ofInput pullback.source.xy trace.coordinate.clearing).result
      (Guarded.ofInput sourceDensity trace.coordinate.clearing).result :=
  congrArg (fun value : Relative trace sourceDensity => value.coordinates) (prepare_original trace sourceDensity)

/-- The original relative preparation keeps exactly the guarded first-metric scalar computed by its producer. -/
theorem prepare_first (trace : Trace change prepared) (sourceDensity : RationalFunction 2) :
    (prepare trace sourceDensity).first = Guarded.ofInput pullback.source.xx trace.coordinate.clearing :=
  congrArg (fun value : Relative trace sourceDensity => value.first) (prepare_original trace sourceDensity)

end Relative

open Purelib.Polynomial.Multivariate (Sparse)

/-- Unit scalar and source-partial denominator readings give both original relative-coordinate denominator readings.

The actual formula retains all three scalar quotient owners and both
source-column entries. This law reads their original products without
normalizing or replacing any coefficient, map or derivative bank.
-/
theorem relativeFormula_denominators (bank : RationalMap.FirstDerivatives)
    (first mixed density : RationalFunction 2) (env : Fin 2 → Rational)
    (firstUnit : first.denominator.eval env = 1) (mixedUnit : mixed.denominator.eval env = 1)
    (densityUnit : density.denominator.eval env = 1)
    (firstPartial : ((bank.get 0).get 0).denominator.eval env = 1)
    (secondPartial : ((bank.get 0).get 1).denominator.eval env = 1) :
    (relativeFormula bank first mixed density).x.denominator.eval env = 1 ∧
      (relativeFormula bank first mixed density).y.denominator.eval env = 1 := by
  constructor
  · change (Sparse.mul (Sparse.mul first.denominator ((bank.get 0).get 0).denominator)
      (Sparse.mul mixed.denominator ((bank.get 0).get 1).denominator)).eval env = 1
    rewrite [Sparse.eval_mul, Sparse.eval_mul, Sparse.eval_mul, firstUnit, mixedUnit, firstPartial, secondPartial]
    rfl
  · change (Sparse.mul density.denominator ((bank.get 0).get 1).denominator).eval env = 1
    rewrite [Sparse.eval_mul, densityUnit, secondPartial]
    rfl

/-- A supplied original output preparation reads the physical correction on its actual signed interval.

The same trace supplies its true quotient position and formal derivative.
The supplied piece keeps its original differential and endpoints; genuine
source, coordinate and quadratic-norm domains are required at its actual
physical parameter. The signed interval width is retained, including zero
and reversed intervals. No replacement preparation or source is built.
-/
theorem turningCoefficient_of_coordinates (trace : Trace change prepared)
    {first last : Rational} (part : Turning.Prepared trace.output.outputCurve first last)
    (time : Rational)
    (sourceDefined : curve.denominatorAt (first + (last - first) * time) ≠ 0)
    (coordinates : change.coordinates.Defined
      (prepared.chartPoint (first + (last - first) * time)))
    (normNonzero : change.norm.eval
      (Point.environment (prepared.chartPoint (first + (last - first) * time))) ≠ 0) :
    part.turningCoefficient parameter time =
      (⟨(last - first) * change.alongCurve prepared (first + (last - first) * time), 0⟩ : Canonical) := by
  have same := part.turningCoefficient_congr (trace.output.outputPrepared.restrict first last)
    rfl rfl rfl parameter time
  have actual := trace.eta_of_coordinates (first + (last - first) * time) sourceDefined coordinates normNonzero
  apply same.trans
  dsimp only [Turning.Prepared.turningCoefficient]
  rewrite [trace.output.outputPrepared.restrict_position, trace.output.outputPrepared.restrict_tangent, ← actual]
  rfl

namespace Relative

open Purelib.Data.Rat

variable {trace : Trace change prepared} {sourceDensity : RationalFunction 2}

/-- The actual physical-frame velocity is the retained parameter product divided by its original clearing coefficient.

Both coordinate maps and the first scalar composition are supplied caches.
The quotient keeps the original parameter and is interpreted only where
that same first coefficient is nonzero, without an inverse Jacobian.
-/
def physicalFormula (value : Relative trace sourceDensity) : RationalMap :=
  let first := trace.coordinate.coordinates
  let last := value.coordinates
  let clearing := value.first.result
  ⟨RationalFunction.div
      (RationalFunction.sub (RationalFunction.mul first.x last.x)
        (RationalFunction.mul (RationalFunction.constant parameter) (RationalFunction.mul first.y last.y))) clearing,
    RationalFunction.div
      (RationalFunction.add (RationalFunction.mul first.x last.y) (RationalFunction.mul first.y last.x)) clearing⟩

set_option genInjectivity false in
/-- A physical-frame curve retains only its missing quotient map, first bank and complete prepared restriction.

The original Trace and Relative cache remain indices. No programme, head,
scan or new metric/chart owner is included; all coordinate construction
provenance concerns those same saved factors.
-/
structure Physical (value : Relative trace sourceDensity) where
  /-- The same retained physical-frame quotient map. -/
  coordinates : RationalMap
  /-- The retained quotient map has its exact original factor construction. -/
  coordinates_original : coordinates = value.physicalFormula
  /-- The actual original first-derivative bank of that same quotient map. -/
  partials : RationalMap.FirstDerivatives
  /-- The supplied first bank differentiates that same actual physical-frame map. -/
  partials_original : RationalMap.FirstDerivatives.Equations coordinates partials
  /-- The once-retained horizontal curve and its original coordinate restrictions. -/
  horizontal : RationalMap.Horizontal coordinates 0
  /-- The same complete original physical-frame preparation and quotient differential. -/
  preparation : Turning.Prepared horizontal.curve start stop

namespace Physical

variable {value : Relative trace sourceDensity}

/-- The physical quotient's actual denominator is the square of its retained coordinate factors and clearing numerator.

This exact scalar readback concerns the original horizontal curve and its
five existing coefficient operands. It needs no source-frame admission,
inverse Jacobian or denominator cancellation. Bounds may therefore be
proved from those same retained factors without reopening the constructor.
-/
theorem denominator (physical : Physical value) (time : Rational) :
    physical.horizontal.curve.denominatorAt time =
      let env := Point.environment (⟨time, 0⟩ : Point Rational)
      (⟨(trace.coordinate.coordinates.x.denominator.eval env * trace.coordinate.coordinates.y.denominator.eval env *
        value.coordinates.x.denominator.eval env * value.coordinates.y.denominator.eval env *
        value.first.result.numerator.eval env) ^ 2, 0⟩ : Canonical) := by
  apply (physical.horizontal.denominator_coordinates time).trans
  rewrite [physical.coordinates_original]
  apply Canonical.ext
  · change (Sparse.mul
      (Sparse.mul (Sparse.mul trace.coordinate.coordinates.x.denominator value.coordinates.x.denominator)
        (Sparse.mul (Sparse.constant 1)
          (Sparse.mul trace.coordinate.coordinates.y.denominator value.coordinates.y.denominator)))
      value.first.result.numerator).eval _ *
      (Sparse.mul
        (Sparse.mul (Sparse.mul trace.coordinate.coordinates.x.denominator value.coordinates.y.denominator)
          (Sparse.mul trace.coordinate.coordinates.y.denominator value.coordinates.x.denominator))
        value.first.result.numerator).eval _ = _
    repeat rewrite [Sparse.eval_mul]
    rewrite [Sparse.eval_constant]
    ring1
  · rfl

/-- Adopt the complete supplied physical quotient, derivative and prepared-curve caches unchanged. -/
def ofCaches (value : Relative trace sourceDensity) (coordinates : RationalMap)
    (coordinatesOriginal : coordinates = value.physicalFormula) (partials : RationalMap.FirstDerivatives)
    (partialsOriginal : RationalMap.FirstDerivatives.Equations coordinates partials)
    (horizontal : RationalMap.Horizontal coordinates 0)
    (preparation : Turning.Prepared horizontal.curve start stop) : Physical value :=
  ⟨coordinates, coordinatesOriginal, partials, partialsOriginal, horizontal, preparation⟩

/-- Keep the opaque cache adopter equation inside its original implementation owner. -/
private theorem ofCaches_original_proof (value : Relative trace sourceDensity) (coordinates : RationalMap)
    (coordinatesOriginal : coordinates = value.physicalFormula) (partials : RationalMap.FirstDerivatives)
    (partialsOriginal : RationalMap.FirstDerivatives.Equations coordinates partials)
    (horizontal : RationalMap.Horizontal coordinates 0)
    (preparation : Turning.Prepared horizontal.curve start stop) :
    ofCaches value coordinates coordinatesOriginal partials partialsOriginal horizontal preparation =
      ⟨coordinates, coordinatesOriginal, partials, partialsOriginal, horizontal, preparation⟩ := rfl

/-- The cache adopter keeps the complete original supplied record. -/
theorem ofCaches_original (value : Relative trace sourceDensity) (coordinates : RationalMap)
    (coordinatesOriginal : coordinates = value.physicalFormula) (partials : RationalMap.FirstDerivatives)
    (partialsOriginal : RationalMap.FirstDerivatives.Equations coordinates partials)
    (horizontal : RationalMap.Horizontal coordinates 0)
    (preparation : Turning.Prepared horizontal.curve start stop) :
    ofCaches value coordinates coordinatesOriginal partials partialsOriginal horizontal preparation =
      ⟨coordinates, coordinatesOriginal, partials, partialsOriginal, horizontal, preparation⟩ :=
  ofCaches_original_proof value coordinates coordinatesOriginal partials partialsOriginal horizontal preparation

end Physical

/-- Compute only the missing physical-frame quotient and prepared curve from the three retained original factors. -/
def preparePhysical (value : Relative trace sourceDensity) : Physical value :=
  let coordinates := value.physicalFormula
  let partials := RationalMap.FirstDerivatives.ofMap coordinates
  let horizontal := RationalMap.Horizontal.ofMap coordinates 0
  let preparation := Turning.Prepared.ofCurve horizontal.curve start stop
  Physical.ofCaches value coordinates rfl partials
    (RationalMap.FirstDerivatives.ofMap_equations coordinates) horizontal preparation

/-- Retain the opaque producer equation at its actual implementation owner. -/
private theorem preparePhysical_original_proof (value : Relative trace sourceDensity) :
    preparePhysical value =
      let coordinates := value.physicalFormula
      let partials := RationalMap.FirstDerivatives.ofMap coordinates
      let horizontal := RationalMap.Horizontal.ofMap coordinates 0
      let preparation := Turning.Prepared.ofCurve horizontal.curve start stop
      ⟨coordinates, rfl, partials, RationalMap.FirstDerivatives.ofMap_equations coordinates,
        horizontal, preparation⟩ := rfl

/-- The physical-frame producer has its complete original cache and factory equation. -/
theorem preparePhysical_original (value : Relative trace sourceDensity) :
    preparePhysical value =
      let coordinates := value.physicalFormula
      let partials := RationalMap.FirstDerivatives.ofMap coordinates
      let horizontal := RationalMap.Horizontal.ofMap coordinates 0
      let preparation := Turning.Prepared.ofCurve horizontal.curve start stop
      ⟨coordinates, rfl, partials, RationalMap.FirstDerivatives.ofMap_equations coordinates,
        horizontal, preparation⟩ :=
  preparePhysical_original_proof value

/-- A retained horizontal preparation reads its same coordinate map in the supplied quadratic parameter. -/
private theorem horizontal_position {coordinates : RationalMap}
    (horizontal : RationalMap.Horizontal coordinates 0)
    (out : Turning.Prepared horizontal.curve start stop) (time : Rational)
    (domain : coordinates.Defined (⟨time, 0⟩ : Point Rational)) :
    out.position parameter time = (⟨(coordinates.eval (⟨time, 0⟩ : Point Rational)).x,
      (coordinates.eval (⟨time, 0⟩ : Point Rational)).y⟩ : Pair Rational parameter) := by
  have actual := horizontal.point time domain
  exact Pair.ext (congrArg Canonical.re actual) (congrArg Canonical.im actual)

/-- The retained preparation's tangent reads the actual first expressions of that same horizontal map. -/
private theorem horizontal_tangent {coordinates : RationalMap}
    (horizontal : RationalMap.Horizontal coordinates 0)
    (out : Turning.Prepared horizontal.curve start stop) (partials : RationalMap.FirstDerivatives)
    (equations : RationalMap.FirstDerivatives.Equations coordinates partials) (time : Rational)
    (domain : coordinates.Defined (⟨time, 0⟩ : Point Rational)) :
    out.tangent parameter time =
      (⟨(coordinates.x.derivative 0).eval (Point.environment (⟨time, 0⟩ : Point Rational)),
        (coordinates.y.derivative 0).eval (Point.environment (⟨time, 0⟩ : Point Rational))⟩ :
          Pair Rational parameter) := by
  have actual := horizontal.tangent_of_partials out.differential partials equations time domain
  rewrite [equations 0 0, equations 0 1] at actual
  exact Pair.ext (congrArg Canonical.re actual) (congrArg Canonical.im actual)

/-- The retained output preparation reads the admitted original composite coordinates. -/
private theorem output_position (trace : Trace change prepared) (time : Rational)
    (domain : trace.coordinate.coordinates.Defined (⟨time, 0⟩ : Point Rational)) :
    trace.output.outputPrepared.position parameter time =
      (⟨(trace.coordinate.coordinates.eval (⟨time, 0⟩ : Point Rational)).x,
        (trace.coordinate.coordinates.eval (⟨time, 0⟩ : Point Rational)).y⟩ : Pair Rational parameter) := by
  have actual := trace.output.outputPoint time domain
  exact Pair.ext (congrArg Canonical.re actual) (congrArg Canonical.im actual)

/-- The retained output tangent reads the original composite first-coordinate derivatives. -/
private theorem output_tangent (trace : Trace change prepared) (time : Rational)
    (domain : trace.coordinate.coordinates.Defined (⟨time, 0⟩ : Point Rational)) :
    trace.output.outputPrepared.tangent parameter time =
      (⟨(trace.coordinate.coordinates.x.derivative 0).eval (Point.environment (⟨time, 0⟩ : Point Rational)),
        (trace.coordinate.coordinates.y.derivative 0).eval (Point.environment (⟨time, 0⟩ : Point Rational))⟩ :
          Pair Rational parameter) := by
  have actual := trace.output.outputTangent time domain
  rewrite [trace.coordinate.partials_eq 0 0, trace.coordinate.partials_eq 0 1] at actual
  exact Pair.ext (congrArg Canonical.re actual) (congrArg Canonical.im actual)

/-- Nonzero rational scaling is injective on the same quadratic-coordinate pair. -/
private theorem scale_injective (scale : Rational) (nonzero : scale ≠ 0)
    (first last : Pair Rational parameter) (same : Pair.scale scale first = Pair.scale scale last) :
    first = last := by
  apply Pair.ext
  · apply Fraction.Field.mul_right_cancel_of_ne nonzero
    exact (Fraction.Field.mul_comm _ _).trans ((congrArg Pair.re same).trans (Fraction.Field.mul_comm _ _))
  · apply Fraction.Field.mul_right_cancel_of_ne nonzero
    exact (Fraction.Field.mul_comm _ _).trans ((congrArg Pair.im same).trans (Fraction.Field.mul_comm _ _))

namespace Physical

variable {value : Relative trace sourceDensity}

/-- Actual denominator domains define the retained product quotient at its original horizontal parameter. -/
private theorem formula_defined (point : Point Rational)
    (firstDefined : trace.coordinate.coordinates.Defined point) (lastDefined : value.coordinates.Defined point)
    (clearingNonzero : value.first.result.eval (Point.environment point) ≠ 0) :
    value.physicalFormula.Defined point := by
  have first := RationalFunction.defined_mul _ _ _ firstDefined.1 lastDefined.1
  have last := RationalFunction.defined_mul _ _ _ firstDefined.2 lastDefined.2
  have weighted := RationalFunction.defined_mul _ (RationalFunction.constant parameter) _
    (RationalFunction.defined_constant _ _) last
  have real := RationalFunction.defined_sub _ _ _ first weighted
  have imaginary := RationalFunction.defined_add _ _ _
    (RationalFunction.defined_mul _ _ _ firstDefined.1 lastDefined.2)
    (RationalFunction.defined_mul _ _ _ firstDefined.2 lastDefined.1)
  exact ⟨RationalFunction.defined_div _ _ _ real clearingNonzero,
    RationalFunction.defined_div _ _ _ imaginary clearingNonzero⟩

/-- The literal coordinate product quotient reads its actual original rational operands. -/
private theorem formula_value (point : Point Rational)
    (firstDefined : trace.coordinate.coordinates.Defined point) (lastDefined : value.coordinates.Defined point)
    (clearingDefined : value.first.result.Defined (Point.environment point))
    (clearingNonzero : value.first.result.eval (Point.environment point) ≠ 0) :
    value.physicalFormula.eval point =
      ⟨((trace.coordinate.coordinates.eval point).x * (value.coordinates.eval point).x -
          parameter * (trace.coordinate.coordinates.eval point).y * (value.coordinates.eval point).y) /
            value.first.result.eval (Point.environment point),
        ((trace.coordinate.coordinates.eval point).x * (value.coordinates.eval point).y +
          (trace.coordinate.coordinates.eval point).y * (value.coordinates.eval point).x) /
            value.first.result.eval (Point.environment point)⟩ := by
  have first := RationalFunction.defined_mul _ _ _ firstDefined.1 lastDefined.1
  have last := RationalFunction.defined_mul _ _ _ firstDefined.2 lastDefined.2
  have weighted := RationalFunction.defined_mul _ (RationalFunction.constant parameter) _
    (RationalFunction.defined_constant _ _) last
  have left := RationalFunction.defined_mul _ _ _ firstDefined.1 lastDefined.2
  have right := RationalFunction.defined_mul _ _ _ firstDefined.2 lastDefined.1
  dsimp only [physicalFormula, RationalMap.eval]
  rewrite [RationalFunction.eval_div _ _ _ clearingDefined clearingNonzero,
    RationalFunction.eval_sub _ _ _ first weighted, RationalFunction.eval_mul,
    RationalFunction.eval_mul, RationalFunction.eval_constant, RationalFunction.eval_mul,
    RationalFunction.eval_div _ _ _ clearingDefined clearingNonzero,
    RationalFunction.eval_add _ _ _ left right, RationalFunction.eval_mul, RationalFunction.eval_mul]
  apply Point.ext
  · apply congrArg (fun numerator : Rational => numerator / value.first.result.eval (Point.environment point))
    ring1
  · rfl

/-- The saved physical curve is defined on the same original coordinate domains and nonzero clearing coefficient. -/
theorem defined (physical : Physical value) (time : Rational)
    (firstDefined : trace.coordinate.coordinates.Defined (⟨time, 0⟩ : Point Rational))
    (lastDefined : value.coordinates.Defined (⟨time, 0⟩ : Point Rational))
    (clearingNonzero : value.first.result.eval (Point.environment (⟨time, 0⟩ : Point Rational)) ≠ 0) :
    physical.horizontal.curve.denominatorAt time ≠ 0 := by
  apply physical.horizontal.defined time
  rewrite [physical.coordinates_original]
  exact formula_defined _ firstDefined lastDefined clearingNonzero

/-- Clearing the saved physical position gives the product of both retained original coordinate positions.

This identity follows from the literal rational quotient and actual
horizontal restriction. It retains all original denominator conditions;
no source metric, inverse map or count relation is supplied.
-/
theorem position_product (physical : Physical value) (time : Rational)
    (firstDefined : trace.coordinate.coordinates.Defined (⟨time, 0⟩ : Point Rational))
    (lastDefined : value.coordinates.Defined (⟨time, 0⟩ : Point Rational))
    (clearingDefined : value.first.result.Defined (Point.environment (⟨time, 0⟩ : Point Rational)))
    (clearingNonzero : value.first.result.eval (Point.environment (⟨time, 0⟩ : Point Rational)) ≠ 0) :
    Pair.scale (value.first.result.eval (Point.environment (⟨time, 0⟩ : Point Rational)))
      (physical.preparation.position parameter time) =
      (⟨(trace.coordinate.coordinates.eval (⟨time, 0⟩ : Point Rational)).x,
        (trace.coordinate.coordinates.eval (⟨time, 0⟩ : Point Rational)).y⟩ : Pair Rational parameter) *
      ⟨(value.coordinates.eval (⟨time, 0⟩ : Point Rational)).x,
        (value.coordinates.eval (⟨time, 0⟩ : Point Rational)).y⟩ := by
  have domain : physical.coordinates.Defined (⟨time, 0⟩ : Point Rational) := by
    rewrite [physical.coordinates_original]
    exact formula_defined _ firstDefined lastDefined clearingNonzero
  have actual := physical.horizontal.point time domain
  have formula := formula_value _ firstDefined lastDefined clearingDefined clearingNonzero
  rewrite [← physical.coordinates_original] at formula
  have coordinates := actual.trans (congrArg (fun point : Point Rational => (⟨point.x, point.y⟩ : Canonical)) formula)
  apply Pair.ext
  · change _ * (physical.horizontal.curve.point time).re = _
    rewrite [congrArg Canonical.re coordinates]
    exact (Fraction.Field.mul_comm _ _).trans (Fraction.Field.div_mul_cancel_of_ne _ _ clearingNonzero)
  · change _ * (physical.horizontal.curve.point time).im = _
    rewrite [congrArg Canonical.im coordinates]
    exact (Fraction.Field.mul_comm _ _).trans (Fraction.Field.div_mul_cancel_of_ne _ _ clearingNonzero)

/-- The literal quotient differentiates the same saved factor expressions by their formal product and quotient rules. -/
private theorem formula_derivative (point : Point Rational)
    (firstDefined : trace.coordinate.coordinates.Defined point) (lastDefined : value.coordinates.Defined point)
    (clearingDefined : value.first.result.Defined (Point.environment point))
    (clearingNonzero : value.first.result.eval (Point.environment point) ≠ 0) :
    let first := trace.coordinate.coordinates.eval point
    let last := value.coordinates.eval point
    let firstRate : Point Rational := ⟨(trace.coordinate.coordinates.x.derivative 0).eval (Point.environment point),
      (trace.coordinate.coordinates.y.derivative 0).eval (Point.environment point)⟩
    let lastRate : Point Rational := ⟨(value.coordinates.x.derivative 0).eval (Point.environment point),
      (value.coordinates.y.derivative 0).eval (Point.environment point)⟩
    let clearing := value.first.result.eval (Point.environment point)
    let clearingRate := (value.first.result.derivative 0).eval (Point.environment point)
    (⟨(value.physicalFormula.x.derivative 0).eval (Point.environment point),
      (value.physicalFormula.y.derivative 0).eval (Point.environment point)⟩ : Point Rational) =
      ⟨((firstRate.x * last.x + first.x * lastRate.x -
          parameter * (firstRate.y * last.y + first.y * lastRate.y)) * clearing -
          (first.x * last.x - parameter * first.y * last.y) * clearingRate) / (clearing * clearing),
        ((firstRate.x * last.y + first.x * lastRate.y +
          firstRate.y * last.x + first.y * lastRate.x) * clearing -
          (first.x * last.y + first.y * last.x) * clearingRate) / (clearing * clearing)⟩ := by
  have first := RationalFunction.defined_mul _ _ _ firstDefined.1 lastDefined.1
  have last := RationalFunction.defined_mul _ _ _ firstDefined.2 lastDefined.2
  have weighted := RationalFunction.defined_mul _ (RationalFunction.constant parameter) _
    (RationalFunction.defined_constant _ _) last
  have real := RationalFunction.defined_sub _ _ _ first weighted
  have left := RationalFunction.defined_mul _ _ _ firstDefined.1 lastDefined.2
  have right := RationalFunction.defined_mul _ _ _ firstDefined.2 lastDefined.1
  have imaginary := RationalFunction.defined_add _ _ _ left right
  apply Point.ext
  · dsimp only [physicalFormula, RationalMap.eval]
    rewrite [RationalFunction.derivative_eval_div 0 _ _ _ real clearingDefined clearingNonzero,
      RationalFunction.derivative_eval_sub 0 _ _ _ first weighted,
      RationalFunction.derivative_eval_mul 0 _ _ _ firstDefined.1 lastDefined.1,
      RationalFunction.derivative_eval_mul 0 _ _ _ (RationalFunction.defined_constant _ _) last,
      RationalFunction.derivative_eval_constant, RationalFunction.eval_constant,
      RationalFunction.derivative_eval_mul 0 _ _ _ firstDefined.2 lastDefined.2,
      RationalFunction.eval_sub _ _ _ first weighted]
    simp only [RationalFunction.eval_mul, RationalFunction.eval_constant]
    apply congrArg (fun numerator : Rational => numerator /
      (value.first.result.eval (Point.environment point) * value.first.result.eval (Point.environment point)))
    ring1
  · dsimp only [physicalFormula, RationalMap.eval]
    rewrite [RationalFunction.derivative_eval_div 0 _ _ _ imaginary clearingDefined clearingNonzero,
      RationalFunction.derivative_eval_add 0 _ _ _ left right,
      RationalFunction.derivative_eval_mul 0 _ _ _ firstDefined.1 lastDefined.2,
      RationalFunction.derivative_eval_mul 0 _ _ _ firstDefined.2 lastDefined.1,
      RationalFunction.eval_add _ _ _ left right]
    simp only [RationalFunction.eval_mul]
    apply congrArg (fun numerator : Rational => numerator /
      (value.first.result.eval (Point.environment point) * value.first.result.eval (Point.environment point)))
    ring1

/-- The same nonzero clearing removes a literal quotient-rule denominator without discarding its derivative. -/
private theorem quotient_balance (position tangent clearing clearingRate : Rational) (nonzero : clearing ≠ 0) :
    clearing * ((tangent * clearing - position * clearingRate) / (clearing * clearing)) +
      clearingRate * (position / clearing) = tangent := by
  have square := Fraction.Field.mul_ne_zero_direct nonzero nonzero
  apply Fraction.Field.mul_right_cancel_of_ne square
  calc
    _ = clearing * (((tangent * clearing - position * clearingRate) / (clearing * clearing)) *
          (clearing * clearing)) + clearingRate * ((position / clearing) * clearing) * clearing := by ring1
    _ = clearing * (tangent * clearing - position * clearingRate) + clearingRate * position * clearing := by
      rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ square, Fraction.Field.div_mul_cancel_of_ne _ _ nonzero]
      rfl
    _ = _ := by ring1

/-- The original first banks and retained quotient differential give the physical curve's full product-rule tangent.

The derivative of the clearing coefficient remains explicit. This identity
uses formal rational expression derivatives and the supplied horizontal
curve differential, rather than differentiating a position equality.
-/
theorem tangent_product (physical : Physical value) (time : Rational)
    (firstDefined : trace.coordinate.coordinates.Defined (⟨time, 0⟩ : Point Rational))
    (lastDefined : value.coordinates.Defined (⟨time, 0⟩ : Point Rational))
    (clearingDefined : value.first.result.Defined (Point.environment (⟨time, 0⟩ : Point Rational)))
    (clearingNonzero : value.first.result.eval (Point.environment (⟨time, 0⟩ : Point Rational)) ≠ 0) :
    let point : Point Rational := ⟨time, 0⟩
    let first : Pair Rational parameter :=
      ⟨(trace.coordinate.coordinates.eval point).x, (trace.coordinate.coordinates.eval point).y⟩
    let last : Pair Rational parameter := ⟨(value.coordinates.eval point).x, (value.coordinates.eval point).y⟩
    let firstRate : Pair Rational parameter :=
      ⟨(trace.coordinate.coordinates.x.derivative 0).eval (Point.environment point),
      (trace.coordinate.coordinates.y.derivative 0).eval (Point.environment point)⟩
    let lastRate : Pair Rational parameter := ⟨(value.coordinates.x.derivative 0).eval (Point.environment point),
      (value.coordinates.y.derivative 0).eval (Point.environment point)⟩
    Pair.scale (value.first.result.eval (Point.environment point)) (physical.preparation.tangent parameter time) +
      Pair.scale ((value.first.result.derivative 0).eval (Point.environment point))
        (physical.preparation.position parameter time) = firstRate * last + first * lastRate := by
  have domain : physical.coordinates.Defined (⟨time, 0⟩ : Point Rational) := by
    rewrite [physical.coordinates_original]
    exact formula_defined _ firstDefined lastDefined clearingNonzero
  have actual := physical.horizontal.tangent_of_partials physical.preparation.differential physical.partials
    physical.partials_original time domain
  have pointActual := physical.horizontal.point time domain
  have formula := formula_value _ firstDefined lastDefined clearingDefined clearingNonzero
  have rate := formula_derivative _ firstDefined lastDefined clearingDefined clearingNonzero
  rewrite [← physical.coordinates_original] at formula rate
  have position := pointActual.trans
    (congrArg (fun point : Point Rational => (⟨point.x, point.y⟩ : Canonical)) formula)
  have first := (congrArg Canonical.re actual).trans (by
    rewrite [physical.partials_original 0 0]
    exact congrArg Point.x rate)
  have last := (congrArg Canonical.im actual).trans (by
    rewrite [physical.partials_original 0 1]
    exact congrArg Point.y rate)
  apply Pair.ext
  · change _ * (physical.preparation.differential.tangent time).re +
      _ * (physical.horizontal.curve.point time).re = _
    apply (congrArg₂ (fun tangent position : Rational =>
      value.first.result.eval (Point.environment (⟨time, 0⟩ : Point Rational)) * tangent +
        (value.first.result.derivative 0).eval (Point.environment (⟨time, 0⟩ : Point Rational)) * position)
      first (congrArg Canonical.re position)).trans
    dsimp only
    apply (quotient_balance _ _ _ _ clearingNonzero).trans
    dsimp only [Pair.add_re, Pair.mul_re, RationalMap.eval]
    ring1
  · change _ * (physical.preparation.differential.tangent time).im +
      _ * (physical.horizontal.curve.point time).im = _
    apply (congrArg₂ (fun tangent position : Rational =>
      value.first.result.eval (Point.environment (⟨time, 0⟩ : Point Rational)) * tangent +
        (value.first.result.derivative 0).eval (Point.environment (⟨time, 0⟩ : Point Rational)) * position)
      last (congrArg Canonical.im position)).trans
    dsimp only
    apply (quotient_balance _ _ _ _ clearingNonzero).trans
    dsimp only [Pair.add_im, Pair.mul_im, RationalMap.eval]
    ring1

/-- The actual target metric frame and original Jacobian identify the retained physical quotient's complete position.

Only raw metric, map and density domains and the nonzero first clearing
coefficient are required. The source metric and Jacobian may be singular;
the target frame and its supplied common-parameter density remain original.
-/
theorem position_of_domains (physical : Physical value) (time : Rational)
    (sourceDefined : curve.denominatorAt time ≠ 0)
    (mapDefined : map.Defined (prepared.chartPoint time))
    (targetDefined : metric.Defined (map.eval (prepared.chartPoint time)))
    (composedDensityDefined : change.density.Defined (Point.environment (prepared.chartPoint time)))
    (densityDefined : sourceDensity.Defined (Point.environment (prepared.chartPoint time)))
    {targetForm : Gram Rational}
    {targetChange : Pair.ParameterMap Rational targetForm.determinant parameter}
    (targetFrame : Gram.Frame targetForm targetChange (⟨1, 0⟩ : Point Rational))
    (targetOriginal : targetForm = metric.formAt (map.eval (prepared.chartPoint time)))
    (targetDensityOriginal : targetChange.factor =
      change.density.eval (Point.environment (prepared.chartPoint time)))
    (sourceDensityOriginal : sourceDensity.eval (Point.environment (prepared.chartPoint time)) =
      targetChange.factor *
        (Matrix.RationalFunctions.eval (Point.environment (prepared.chartPoint time))
          expressions.jacobian).determinant)
    (scaleNonzero : (pullback.source.formAt (prepared.chartPoint time)).matrix.a ≠ 0) :
    physical.preparation.position parameter time =
      ⟨(transform targetFrame.map.matrix
          (transform (Matrix.RationalFunctions.eval (Point.environment (prepared.chartPoint time))
            expressions.jacobian) (prepared.chartTangent time))).x,
        (transform targetFrame.map.matrix
          (transform (Matrix.RationalFunctions.eval (Point.environment (prepared.chartPoint time))
            expressions.jacobian) (prepared.chartTangent time))).y⟩ := by
  have metricDefined := pullback.source_defined (prepared.chartPoint time) mapDefined targetDefined
  have firstDefined := (value.first.defined_iff _).mpr
    (scalar_domain value.first time sourceDefined metricDefined.1)
  have firstValue := scalar_value value.first time sourceDefined metricDefined.1
  have firstNonzero : value.first.result.eval (Point.environment (⟨time, 0⟩ : Point Rational)) ≠ 0 := by
    rewrite [firstValue]
    exact scaleNonzero
  have frameDefined := trace.coordinates_defined time sourceDefined
    (change.coordinates_defined_of_domains mapDefined targetDefined composedDensityDefined)
  have relativeDefined := value.defined time sourceDefined metricDefined densityDefined
  have actual := physical.position_product time frameDefined relativeDefined firstDefined firstNonzero
  have framePosition := output_position (parameter := parameter) trace time frameDefined
  have relativePosition := horizontal_position (parameter := parameter)
    value.horizontal value.preparation time relativeDefined
  have factors := congrArg₂ (fun first last : Pair Rational parameter => first * last)
    framePosition relativePosition
  have before := actual.trans factors.symm
  have rescaled := (congrArg (fun scale : Rational =>
    Pair.scale scale (physical.preparation.position parameter time)) firstValue).symm.trans before
  have geometric := value.product_of_domains time sourceDefined mapDefined targetDefined composedDensityDefined
    densityDefined targetFrame targetOriginal targetDensityOriginal sourceDensityOriginal
  exact scale_injective _ scaleNonzero _ _ (rescaled.trans geometric)

/-- Genuine original metric and Jacobian jets give the retained physical-frame curve its full varying-frame tangent.

The signed density is the original determinant-times-composed-density
factory. Its derivative, both original factor derivatives and the actual
source acceleration remain explicit until the common nonzero clearing is
cancelled. No source positivity, inverse Jacobian or zero frame rate is used.
-/
theorem tangent_of_domains (physical : Physical value) (time : Rational)
    (sourceDefined : curve.denominatorAt time ≠ 0)
    (mapDefined : map.Defined (prepared.chartPoint time))
    (targetAdmitted : metric.Admitted (map.eval (prepared.chartPoint time)))
    (targetDensityDefined : density.Defined (Point.environment (map.eval (prepared.chartPoint time))))
    {targetForm : Gram Rational}
    {targetChange : Pair.ParameterMap Rational targetForm.determinant parameter}
    (targetFrame : Gram.Frame targetForm targetChange (⟨1, 0⟩ : Point Rational))
    (targetOriginal : targetForm = metric.formAt (map.eval (prepared.chartPoint time)))
    (targetDensityOriginal : targetChange.factor =
      change.density.eval (Point.environment (prepared.chartPoint time)))
    (sourceDensityOriginal : sourceDensity = RationalFunction.mul expressions.determinant change.density)
    (scaleNonzero : (pullback.source.formAt (prepared.chartPoint time)).matrix.a ≠ 0) :
  let point := prepared.chartPoint time
  let environment := Point.environment point
  let velocity := prepared.chartTangent time
  let acceleration : Point Rational :=
    ⟨(((trace.coordinate.sourcePartials.get 0).get 0).derivative 0).eval
        (Point.environment (⟨time, 0⟩ : Point Rational)),
      (((trace.coordinate.sourcePartials.get 0).get 1).derivative 0).eval
        (Point.environment (⟨time, 0⟩ : Point Rational))⟩
  let jacobian := Matrix.RationalFunctions.eval environment expressions.jacobian
  let jacobianFirst := Matrix.RationalFunctions.eval environment (expressions.jacobianDerivatives.get 0)
  let jacobianSecond := Matrix.RationalFunctions.eval environment (expressions.jacobianDerivatives.get 1)
  let jacobianRate := Matrix.add (Matrix.scalarScale velocity.x jacobianFirst)
    (Matrix.scalarScale velocity.y jacobianSecond)
  let formRate := Matrix.add (Matrix.scalarScale velocity.x (pullback.composed.derivative point 0))
    (Matrix.scalarScale velocity.y (pullback.composed.derivative point 1))
  let densityRate := (change.density.derivative 0).eval environment * velocity.x +
    (change.density.derivative 1).eval environment * velocity.y
  let frameRate : Matrix Rational := ⟨formRate.a, formRate.b, 0, densityRate⟩
  let mapped := transform jacobian velocity
  let mappedBefore := transform jacobianRate velocity
  let mappedAfter := transform jacobian acceleration
  let mappedRate : Point Rational := ⟨mappedBefore.x + mappedAfter.x, mappedBefore.y + mappedAfter.y⟩
  let physicalBefore := transform frameRate mapped
  let physicalAfter := transform targetFrame.map.matrix mappedRate
  let physicalRate : Point Rational := ⟨physicalBefore.x + physicalAfter.x, physicalBefore.y + physicalAfter.y⟩
  physical.preparation.tangent parameter time = (⟨physicalRate.x, physicalRate.y⟩ : Pair Rational parameter) := by
  intro point environment velocity acceleration jacobian jacobianFirst jacobianSecond jacobianRate
    formRate densityRate frameRate mapped mappedBefore mappedAfter mappedRate
    physicalBefore physicalAfter physicalRate
  let physicalPoint := transform targetFrame.map.matrix mapped
  let sourceRate := Matrix.add (Matrix.scalarScale velocity.x (pullback.source.derivative point 0))
    (Matrix.scalarScale velocity.y (pullback.source.derivative point 1))
  have outer := RationalFunction.defined_congr density _ _ (map.coordinate_eval point) targetDensityDefined
  have composedDefined : change.density.Defined environment := by
    rewrite [change.density_eq]
    exact RationalFunction.defined_compose _ _ _ (map.coordinate_defined point mapDefined) outer
  have densityDefined : sourceDensity.Defined environment := by
    rewrite [sourceDensityOriginal]
    exact RationalFunction.defined_mul _ _ _ (expressions.determinant_defined point mapDefined) composedDefined
  have volume : sourceDensity.eval environment = targetChange.factor * jacobian.determinant := by
    rewrite [sourceDensityOriginal, RationalFunction.eval_mul, expressions.determinant_eval point mapDefined,
      ← targetDensityOriginal]
    ring1
  have metricDefined := pullback.source_defined point mapDefined targetAdmitted.1
  have firstDefined := (value.first.defined_iff _).mpr
    (scalar_domain value.first time sourceDefined metricDefined.1)
  have firstValue := scalar_value value.first time sourceDefined metricDefined.1
  have firstNonzero : value.first.result.eval (Point.environment (⟨time, 0⟩ : Point Rational)) ≠ 0 := by
    rewrite [firstValue]
    exact scaleNonzero
  have firstRate : (value.first.result.derivative 0).eval
      (Point.environment (⟨time, 0⟩ : Point Rational)) = sourceRate.a := by
    apply (scalar_derivative value.first time sourceDefined metricDefined.1).trans
    dsimp only [sourceRate, Matrix.add, Matrix.scalarScale, Field.derivative,
      Field.differentiate, Field.coefficientMatrix]
    ring1
  have frameDefined := trace.coordinates_defined time sourceDefined
    (change.coordinates_defined_of_domains mapDefined targetAdmitted.1 composedDefined)
  have relativeDefined := value.defined time sourceDefined metricDefined densityDefined
  have framePosition := output_position (parameter := parameter) trace time frameDefined
  have relativePosition := horizontal_position (parameter := parameter)
    value.horizontal value.preparation time relativeDefined
  have frameTangent := output_tangent (parameter := parameter) trace time frameDefined
  have relativeTangent := horizontal_tangent (parameter := parameter)
    value.horizontal value.preparation value.partials value.partials_original time relativeDefined
  have factors := congrArg₂ (fun first last : Pair Rational parameter => first + last)
    (congrArg₂ (fun first last : Pair Rational parameter => first * last) frameTangent relativePosition)
    (congrArg₂ (fun first last : Pair Rational parameter => first * last) framePosition relativeTangent)
  have actual := (physical.tangent_product time frameDefined relativeDefined firstDefined firstNonzero).trans
    factors.symm
  have positionOriginal := physical.position_of_domains time sourceDefined mapDefined targetAdmitted.1
    composedDefined densityDefined targetFrame targetOriginal targetDensityOriginal volume scaleNonzero
  change physical.preparation.position parameter time =
    (⟨physicalPoint.x, physicalPoint.y⟩ : Pair Rational parameter) at positionOriginal
  have rescale := congrArg₂ (fun first last : Pair Rational parameter => first + last)
    (congrArg (fun scale : Rational => Pair.scale scale (physical.preparation.tangent parameter time)) firstValue)
    (congrArg₂ (fun scale : Rational => fun position : Pair Rational parameter => Pair.scale scale position)
      firstRate positionOriginal)
  have geometric := value.product_tangent_of_domains time sourceDefined mapDefined targetAdmitted
    targetDensityDefined targetFrame targetOriginal targetDensityOriginal sourceDensityOriginal
  have same := rescale.symm.trans (actual.trans geometric)
  apply scale_injective _ scaleNonzero _ _
  have cancel (first last tail : Rational) (same : first + tail = last + tail) : first = last := by
    calc
      _ = (first + tail) - tail := by ring1
      _ = (last + tail) - tail := congrArg (fun value : Rational => value - tail) same
      _ = _ := by ring1
  exact Pair.ext (cancel _ _ _ (congrArg Pair.re same)) (cancel _ _ _ (congrArg Pair.im same))

/-- The same retained physical curve reads the sum of both original turning differentials.

Actual factor and quotient domains and all three nonzero positions stay
explicit. The clearing derivative is removed by the original product and
radial-scale differential law; no winding, integral or source balance is
assumed, and the resulting physical rate need not vanish.
-/
theorem eta (physical : Physical value) (time : Rational)
    (firstDefined : trace.coordinate.coordinates.Defined (⟨time, 0⟩ : Point Rational))
    (lastDefined : value.coordinates.Defined (⟨time, 0⟩ : Point Rational))
    (clearingDefined : value.first.result.Defined (Point.environment (⟨time, 0⟩ : Point Rational)))
    (clearingNonzero : value.first.result.eval (Point.environment (⟨time, 0⟩ : Point Rational)) ≠ 0)
    (columnNonzero : trace.output.outputPrepared.position parameter time ≠ 0)
    (relativeNonzero : value.preparation.position parameter time ≠ 0)
    (physicalNonzero : physical.preparation.position parameter time ≠ 0) :
    Turn.Differential.eta (trace.output.outputPrepared.position parameter time)
      (trace.output.outputPrepared.tangent parameter time) +
      Turn.Differential.eta (value.preparation.position parameter time) (value.preparation.tangent parameter time) =
        Turn.Differential.eta (physical.preparation.position parameter time)
          (physical.preparation.tangent parameter time) := by
  have framePosition := output_position (parameter := parameter) trace time firstDefined
  have relativePosition := horizontal_position (parameter := parameter)
    value.horizontal value.preparation time lastDefined
  have frameTangent := output_tangent (parameter := parameter) trace time firstDefined
  have relativeTangent := horizontal_tangent (parameter := parameter)
    value.horizontal value.preparation value.partials value.partials_original time lastDefined
  have positions := congrArg₂ (fun first last : Pair Rational parameter => first * last)
    framePosition relativePosition
  have position := positions.trans
    (physical.position_product time firstDefined lastDefined clearingDefined clearingNonzero).symm
  have tangents := congrArg₂ (fun first last : Pair Rational parameter => first + last)
    (congrArg₂ (fun first last : Pair Rational parameter => first * last) frameTangent relativePosition)
    (congrArg₂ (fun first last : Pair Rational parameter => first * last) framePosition relativeTangent)
  have tangent := tangents.trans
    (physical.tangent_product time firstDefined lastDefined clearingDefined clearingNonzero).symm
  exact Turn.Differential.product_scale_derivative factorization.parameter_positive
    (trace.output.outputPrepared.position parameter time) (value.preparation.position parameter time)
    (trace.output.outputPrepared.tangent parameter time) (value.preparation.tangent parameter time)
    (physical.preparation.position parameter time) (physical.preparation.tangent parameter time)
    columnNonzero relativeNonzero physicalNonzero
    (value.first.result.eval (Point.environment (⟨time, 0⟩ : Point Rational)))
    ((value.first.result.derivative 0).eval (Point.environment (⟨time, 0⟩ : Point Rational)))
    clearingNonzero position tangent

/-- Original signed interval widths transport the same frame-factor turning addition to all three prepared coefficients.

Each domain and nonzero condition concerns the same actual physical time
selected by the original interval. Reversed and zero-width intervals keep
their original coefficients and require no replacement preparation.
-/
theorem turningCoefficient (physical : Physical value) (time : Rational)
    (firstDefined : trace.coordinate.coordinates.Defined (⟨start + (stop - start) * time, 0⟩ : Point Rational))
    (lastDefined : value.coordinates.Defined (⟨start + (stop - start) * time, 0⟩ : Point Rational))
    (clearingDefined : value.first.result.Defined
      (Point.environment (⟨start + (stop - start) * time, 0⟩ : Point Rational)))
    (clearingNonzero : value.first.result.eval
      (Point.environment (⟨start + (stop - start) * time, 0⟩ : Point Rational)) ≠ 0)
    (columnNonzero : trace.output.outputPrepared.position parameter (start + (stop - start) * time) ≠ 0)
    (relativeNonzero : value.preparation.position parameter (start + (stop - start) * time) ≠ 0)
    (physicalNonzero : physical.preparation.position parameter (start + (stop - start) * time) ≠ 0) :
    trace.output.outputPrepared.turningCoefficient parameter time +
      value.preparation.turningCoefficient parameter time =
      physical.preparation.turningCoefficient parameter time := by
  have actual := physical.eta (start + (stop - start) * time) firstDefined lastDefined clearingDefined
    clearingNonzero columnNonzero relativeNonzero physicalNonzero
  have scalar := congrArg (fun rate : Rational => (stop - start) * rate) actual
  apply Canonical.ext
  · change (stop - start) * _ + (stop - start) * _ = _
    exact (Fraction.Field.left_distrib _ _ _).symm.trans scalar
  · change (0 : Rational) + 0 = 0
    decide

end Physical

end Relative

end Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Trace

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Algebra.Quadratic (Pair)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Rational.Plane
open Purelib.LinearAlgebra.Coordinates2 (Matrix)

section ConformalColumn

variable {coefficient : RationalFunction 2} {partials : Field.Expressions (Field.conformal coefficient)}
  {connectionExpressions : Expressions (Field.conformal coefficient) partials}
  {curvature : Curvature.Expressions connectionExpressions}
  {factor : Field.DeterminantFactor (Field.conformal coefficient) 1 coefficient}
  {scaled : Scaled curvature factor.factorization}
  {map : RationalMap} {expressions : RationalMap.Expressions map}
  {pullback : Field.Pullback (Field.conformal coefficient) expressions}
  {point : Point Rational} {admitted : expressions.Admitted point}
  (mapData : RationalMap.Differential expressions point admitted)
  {targetAdmitted : (Field.conformal coefficient).Admitted mapData.image}
  {targetData : Field.Differential (Field.conformal coefficient) mapData.image targetAdmitted}
  (frame : Gram.Frame targetData.form (factor.parameterMap targetData) (⟨1, 0⟩ : Point Rational))

include mapData frame

/-- The conformal frame correction reads the original Jacobian first-column turn.

The same density and its genuine derivative cancel only as a nonzero scalar
normalization. The original map and all retained first/second partial banks
remain the operands; no turning count or source balance is supplied.
-/
theorem along_conformal_column (change : FrameChange scaled pullback) (velocity : Point Rational) :
    change.along point velocity =
      let jacobian := Matrix.RationalFunctions.eval (Point.environment point) expressions.jacobian
      let variation := Matrix.add
        (Matrix.scalarScale velocity.x (Matrix.RationalFunctions.eval (Point.environment point)
          (expressions.jacobianDerivatives.get 0)))
        (Matrix.scalarScale velocity.y (Matrix.RationalFunctions.eval (Point.environment point)
          (expressions.jacobianDerivatives.get 1)))
      Turn.Differential.eta (⟨jacobian.a, jacobian.c⟩ : Pair Rational 1) ⟨variation.a, variation.c⟩ := by
  let environment := Point.environment point
  let jacobian := Matrix.RationalFunctions.eval environment expressions.jacobian
  let rho := change.density.eval environment
  let rate := (change.density.derivative 0).eval environment * velocity.x +
    (change.density.derivative 1).eval environment * velocity.y
  let variation := Matrix.add
    (Matrix.scalarScale velocity.x (Matrix.RationalFunctions.eval environment
      (expressions.jacobianDerivatives.get 0)))
    (Matrix.scalarScale velocity.y (Matrix.RationalFunctions.eval environment
      (expressions.jacobianDerivatives.get 1)))
  have targetDefined : (Field.conformal coefficient).Defined (map.eval point) :=
    mapData.image_eq ▸ targetAdmitted.1
  have mapDefined := admitted.1
  have densityDefined := change.density_defined (factor := factor) mapData targetAdmitted
  have same : pullback.composed.xx = change.density := by
    rewrite [pullback.composed_eq, change.density_eq]
    rfl
  have mixed : (pullback.composed.coefficientMatrix point).b = 0 := by
    rewrite [pullback.composed_eq, Field.compose_matrix _ _ _ mapDefined targetDefined,
      Field.Conformal.formAt]
    rfl
  have mixedFirst (direction : Fin 2) : (pullback.composed.derivative point direction).b = 0 := by
    rewrite [pullback.composed_derivative point mapDefined targetDefined direction,
      Field.Conformal.derivative, Field.Conformal.derivative]
    dsimp only [Matrix.add, Matrix.scalarScale]
    ring1
  have first (direction : Fin 2) : (pullback.composed.derivative point direction).a =
      (change.density.derivative direction).eval environment :=
    congrArg (fun expression : RationalFunction 2 => (expression.derivative direction).eval environment) same
  have value : (pullback.composed.coefficientMatrix point).a = rho :=
    congrArg (fun expression : RationalFunction 2 => expression.eval environment) same
  have coordinates : (⟨(change.coordinates.eval point).x,
      (change.coordinates.eval point).y⟩ : Pair Rational 1) =
      Pair.scale rho (⟨jacobian.a, jacobian.c⟩ : Pair Rational 1) := by
    rewrite [change.coordinates_eval_of_domains mapDefined targetDefined]
    apply Pair.ext
    · dsimp only [Pair.scale]
      rewrite [value, mixed]
      ring1
    · rfl
  have tangent : (⟨(change.coordinateTangent point velocity).x,
      (change.coordinateTangent point velocity).y⟩ : Pair Rational 1) =
      Pair.scale rho (⟨variation.a, variation.c⟩ : Pair Rational 1) +
        Pair.scale rate (⟨jacobian.a, jacobian.c⟩ : Pair Rational 1) := by
    have zero := change.coordinates_first_eval_of_domains mapDefined targetDefined densityDefined 0
    have one := change.coordinates_first_eval_of_domains mapDefined targetDefined densityDefined 1
    have zeroX := congrArg Point.x zero
    have zeroY := congrArg Point.y zero
    have oneX := congrArg Point.x one
    have oneY := congrArg Point.y one
    dsimp only at zeroX zeroY oneX oneY
    apply Pair.ext
    · dsimp only [coordinateTangent, Pair.scale, Pair.add_re]
      rewrite [zeroX, oneX, first 0, first 1, mixedFirst 0, mixedFirst 1, value, mixed]
      dsimp only [variation, rate, Matrix.add, Matrix.scalarScale]
      ring1
    · dsimp only [coordinateTangent, Pair.scale, Pair.add_im]
      rewrite [zeroY, oneY]
      dsimp only [variation, rate, Matrix.add, Matrix.scalarScale]
      ring1
  have nonzero : (⟨jacobian.a, jacobian.c⟩ : Pair Rational 1) ≠ 0 := by
    intro zero
    have a := congrArg Pair.re zero
    have c := congrArg Pair.im zero
    change jacobian.a = 0 at a
    change jacobian.c = 0 at c
    have determinant : jacobian.determinant = 0 := by
      dsimp only [Matrix.determinant]
      rewrite [a, c]
      ring1
    exact mapData.factor_ne_zero (mapData.factor_eq.trans
      ((congrArg Matrix.determinant mapData.jacobian_eq).trans determinant))
  have rhoNonzero : rho ≠ 0 := by
    dsimp only [rho]
    rewrite [change.density_eval (factor := factor) mapData targetAdmitted]
    exact (Field.Conformal.coefficient_positive coefficient mapData.image targetAdmitted).ne'
  rewrite [change.along_eq_eta mapData frame velocity, coordinates, tangent]
  exact Turn.Differential.scale_radial (by decide : (0 : Rational) < 1) _ _ nonzero rho rate rhoNonzero

end ConformalColumn

end Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange
