module

public import Purelib.Geometry.Plane.Metric.Connection.Scaled
public import Purelib.Geometry.Plane.Metric.Field.DeterminantFactor.Frame
public import Purelib.Geometry.Plane.Metric.Field.Pullback
import Purelib.Geometry.Plane.Point.RationalMap
public import Purelib.Geometry.Plane.Metric.Connection.Pullback
import Purelib.RationalFunctions.Multivariate.Composition
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Retained rational coordinates of original supplied metric frames

The original scaled connection and rational metric pullback remain indices
of the refinement. It caches the supplied density's actual composition, the
original Jacobian first column in the existing metric-frame coordinates,
its original rational partial bank, norm and turning coefficients. The
existing `Gram.Frame` remains the numeric frame owner; this refinement only
retains its varying rational expression bank and actual derivatives.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Scaled

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Rat
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)

namespace FrameChange

/-- Construct the original Jacobian first column in the supplied target metric-frame coordinate expressions. -/
@[expose] def coordinateFormula {metric : Field} {map : RationalMap} {expressions : RationalMap.Expressions map}
    (pullback : Field.Pullback metric expressions) (density : RationalFunction 2) : RationalMap :=
  ⟨RationalFunction.add (RationalFunction.mul pullback.composed.xx expressions.jacobian.a)
      (RationalFunction.mul pullback.composed.xy expressions.jacobian.c),
    RationalFunction.mul density expressions.jacobian.c⟩

/-- Construct the original quadratic-frame norm from the same retained parameter and coordinate expressions. -/
@[expose] def normFormula (parameter : Rational) (coordinates : RationalMap) : RationalFunction 2 :=
  RationalFunction.add (RationalFunction.mul coordinates.x coordinates.x)
    (RationalFunction.mul (RationalFunction.constant parameter) (RationalFunction.mul coordinates.y coordinates.y))

/-- Construct one actual frame-turning coefficient from the same retained original first partials and norm. -/
@[expose] def formOfFirst (coordinates : RationalMap) (partials : RationalMap.FirstDerivatives)
    (norm : RationalFunction 2) (direction : Fin 2) : RationalFunction 2 :=
  RationalFunction.div (RationalFunction.sub
    (RationalFunction.mul coordinates.x ((partials.get direction).get 1))
    (RationalFunction.mul coordinates.y ((partials.get direction).get 0))) norm

/-- The original turning-form component reads its genuine supplied coordinate derivatives and retained norm.

The coordinate and first-partial banks keep their original map and exact
formal derivative equations. The retained norm is independently defined
and nonzero at the same point. No metric inverse, positive frame or angular
source/output equality is assumed by this scalar readback.
-/
theorem formOfFirst_eval (coordinates : RationalMap) (partials : RationalMap.FirstDerivatives)
    (equations : RationalMap.FirstDerivatives.Equations coordinates partials)
    (norm : RationalFunction 2) (point : Point Rational) (defined : coordinates.Defined point)
    (normDefined : norm.Defined (Point.environment point))
    (normNonzero : norm.eval (Point.environment point) ≠ 0) (direction : Fin 2) :
    (formOfFirst coordinates partials norm direction).eval (Point.environment point) =
      ((coordinates.eval point).x * ((partials.get direction).get 1).eval (Point.environment point) -
        (coordinates.eval point).y * ((partials.get direction).get 0).eval (Point.environment point)) /
        norm.eval (Point.environment point) := by
  have first := RationalMap.FirstDerivatives.defined partials equations point defined direction 0
  have second := RationalMap.FirstDerivatives.defined partials equations point defined direction 1
  dsimp only [formOfFirst, RationalMap.eval]
  rewrite [RationalFunction.eval_div _ _ _ normDefined normNonzero,
    RationalFunction.eval_sub _ _ _ (RationalFunction.defined_mul _ _ _ defined.1 second)
      (RationalFunction.defined_mul _ _ _ defined.2 first),
    RationalFunction.eval_mul, RationalFunction.eval_mul]
  rfl

/-- The original full coordinate bank supplies its exact stored first projection to the same frame-form formula. -/
@[expose] def formFormula (coordinates : RationalMap) (partials : RationalMap.Expressions coordinates)
    (norm : RationalFunction 2) (direction : Fin 2) : RationalFunction 2 :=
  formOfFirst coordinates partials.first norm direction

set_option genInjectivity false in
/-- Lazily cached turning coefficients, coordinate partials and exterior derivative of a frame-coordinate bank. -/
structure TurningCaches (coordinates : RationalMap) (partialsCache : Thunk (RationalMap.Expressions coordinates))
    (norm : RationalFunction 2) where
  /-- Both actual turning coefficients of that same frame-coordinate bank. -/
  formsCache : Thunk (Data.Vector (RationalFunction 2) 2)
  /-- Turning uses the same retained actual coordinate partial and norm bank. -/
  formsCache_eq : ∀ direction, formsCache.get.get direction =
    FrameChange.formFormula coordinates partialsCache.get norm direction
  /-- Both actual coordinate partials of each retained turning coefficient. -/
  derivativesCache : Thunk (Data.Vector (Data.Vector (RationalFunction 2) 2) 2)
  /-- Actual derivative construction consumes the same retained turning coefficients. -/
  derivativesCache_eq : ∀ outer inner, (derivativesCache.get.get outer).get inner =
    (formsCache.get.get inner).derivative outer
  /-- The original turning form's actual exterior coefficient. -/
  exteriorCache : Thunk (RationalFunction 2)
  /-- Exterior differentiation consumes the same retained turning derivative bank. -/
  exteriorCache_eq : exteriorCache.get = RationalFunction.sub
    ((derivativesCache.get.get 0).get 1) ((derivativesCache.get.get 1).get 0)

end FrameChange

set_option genInjectivity false in
/-- A varying rational expression refinement retaining the original scaled connection and metric pullback owners.

The original `Gram.Frame` owns numeric pairing coordinates and its invertible
map. `Scaled` owns the connection's supplied-density coefficients. This
refinement instead caches the actual composed density, mapped first-column
frame coordinates, original rational partial bank and its actual turning
form derivatives. It introduces no metric, density or numeric frame owner.
-/
structure FrameChange {metric : Field} {partials : Field.Expressions metric}
    {connection : Expressions metric partials} {curvature : Curvature.Expressions connection}
    {parameter : Rational} {originalDensity : RationalFunction 2}
    {factor : Field.DeterminantFactor.Factorization metric parameter originalDensity}
    (scaled : Scaled curvature factor)
    {map : RationalMap} {expressions : RationalMap.Expressions map} (pullback : Field.Pullback metric expressions) where
  /-- The original supplied density composed with the same original coordinate map. -/
  density : RationalFunction 2
  /-- The density composition retains those exact original inputs. -/
  density_eq : density = originalDensity.compose (Point.environment map)
  /-- The original mapped first column in target metric-frame coordinates. -/
  coordinates : RationalMap
  /-- Coordinates consume the same retained composition and original pullback caches. -/
  coordinates_eq : coordinates = FrameChange.coordinateFormula pullback density
  /-- The actual coordinate partial bank is indexed by those same retained frame coordinates. -/
  partialsCache : Thunk (RationalMap.Expressions coordinates)
  /-- The original common-parameter quadratic norm expression. -/
  norm : RationalFunction 2
  /-- The norm consumes the same parameter and coordinate caches. -/
  norm_eq : norm = FrameChange.normFormula parameter coordinates
  /-- Lazily cached turning coefficients, coordinate partials and exterior derivative. -/
  turning : FrameChange.TurningCaches coordinates partialsCache norm

constructive_injectivity FrameChange

namespace FrameChange

variable {metric : Field} {metricPartials : Field.Expressions metric}
variable {connection : Expressions metric metricPartials}
variable {curvature : Curvature.Expressions connection} {parameter : Rational} {density : RationalFunction 2}
variable {factorization : Field.DeterminantFactor.Factorization metric parameter density}
variable {factor : Field.DeterminantFactor metric parameter density}
variable {map : RationalMap} {expressions : RationalMap.Expressions map}
variable {scaled : Scaled curvature factorization} {pullback : Field.Pullback metric expressions}

/-- The retained coordinate expression bank, computed on its first use. -/
@[expose] def partials (change : FrameChange scaled pullback) : RationalMap.Expressions change.coordinates :=
  change.partialsCache.get

/-- The retained turning coefficients, computed from the original coordinate bank. -/
@[expose] def forms (change : FrameChange scaled pullback) : Data.Vector (RationalFunction 2) 2 :=
  change.turning.formsCache.get

/-- The retained partials of the original turning coefficients. -/
@[expose] def derivatives (change : FrameChange scaled pullback) :
    Data.Vector (Data.Vector (RationalFunction 2) 2) 2 :=
  change.turning.derivativesCache.get

/-- The retained exterior coefficient of the original turning form. -/
@[expose] def exterior (change : FrameChange scaled pullback) : RationalFunction 2 :=
  change.turning.exteriorCache.get

/-- Each turning coefficient uses the same retained coordinate and partial banks. -/
theorem forms_eq (change : FrameChange scaled pullback) (direction : Fin 2) :
    change.forms.get direction = formFormula change.coordinates change.partials change.norm direction :=
  change.turning.formsCache_eq direction

/-- Each turning-form partial differentiates the same retained coefficient. -/
theorem derivatives_eq (change : FrameChange scaled pullback) (outer inner : Fin 2) :
    (change.derivatives.get outer).get inner = (change.forms.get inner).derivative outer :=
  change.turning.derivativesCache_eq outer inner

/-- The exterior coefficient uses the retained ordered turning-form partials. -/
theorem exterior_eq (change : FrameChange scaled pullback) : change.exterior =
    RationalFunction.sub ((change.derivatives.get 0).get 1) ((change.derivatives.get 1).get 0) :=
  change.turning.exteriorCache_eq

/-- Cache the original composed density, metric-frame coordinate bank and actual turning derivatives once.

Every downstream coordinate, norm and coefficient consumes the same retained
input caches. The original metric, density, parameter certificate, scaled
connection, coordinate map and metric pullback remain indices.
-/
@[expose] def ofPullback (scaled : Scaled curvature factorization) (pullback : Field.Pullback metric expressions) :
    FrameChange scaled pullback :=
  let composedDensity := density.compose (Point.environment map)
  let coordinates := coordinateFormula pullback composedDensity
  let partials := Thunk.mk fun _ => RationalMap.Expressions.ofMap coordinates
  let norm := normFormula parameter coordinates
  let forms := Thunk.mk fun _ => vectorOfFn (formFormula coordinates partials.get norm)
  let derivatives := Thunk.mk fun _ => vectorOfFn (fun outer =>
    vectorOfFn (fun inner => (forms.get.get inner).derivative outer))
  let exterior := Thunk.mk fun _ => RationalFunction.sub
    ((derivatives.get.get 0).get 1) ((derivatives.get.get 1).get 0)
  ⟨composedDensity, rfl, coordinates, rfl, partials, norm, rfl,
    ⟨forms, fun direction => vectorOfFn_apply _ direction, derivatives, fun outer inner => by
      change (vectorOfFn (fun outer => vectorOfFn (fun inner =>
        (forms.get.get inner).derivative outer)) outer).get inner = _
      rewrite [vectorOfFn_apply]
      exact vectorOfFn_apply _ inner, exterior, rfl⟩⟩

variable {scaled : Scaled curvature factorization} {pullback : Field.Pullback metric expressions}
variable {point : Point Rational} {mapAdmitted : expressions.Admitted point}
variable (mapData : RationalMap.Differential expressions point mapAdmitted)
variable {targetAdmitted : metric.Admitted mapData.image}
variable {targetData : Field.Differential metric mapData.image targetAdmitted}
variable (frame : Gram.Frame targetData.form (factor.parameterMap targetData) (⟨1, 0⟩ : Point Rational))

section

/-- Original map, target coefficient and retained density domains define the same frame-coordinate cache.

No inverse or determinant condition is required. In particular these
coordinates can retain their genuine domain at a collapsed source edge.
-/
theorem coordinates_defined_of_domains (change : FrameChange scaled pullback)
    (mapDefined : map.Defined point) (targetDefined : metric.Defined (map.eval point))
    (densityDefined : change.density.Defined (Point.environment point)) :
    change.coordinates.Defined point := by
  have composed := pullback.composed_defined point mapDefined targetDefined
  have jacobian := expressions.jacobian_defined point mapDefined
  rewrite [change.coordinates_eq]
  exact ⟨RationalFunction.defined_add _ _ _
    (RationalFunction.defined_mul _ _ _ composed.1 jacobian.1)
    (RationalFunction.defined_mul _ _ _ composed.2.1 jacobian.2.2.1),
    RationalFunction.defined_mul _ _ _ densityDefined jacobian.2.2.1⟩

/-- The same defined coordinate cache reads its original composed metric and first Jacobian column.

The actual raw coefficient banks are retained. This finite readback does
not require the source Jacobian to be invertible.
-/
theorem coordinates_eval_of_domains (change : FrameChange scaled pullback)
    (mapDefined : map.Defined point) (targetDefined : metric.Defined (map.eval point)) :
    change.coordinates.eval point =
      let jacobian := Matrix.RationalFunctions.eval (Point.environment point) expressions.jacobian
      let form := pullback.composed.coefficientMatrix point
      ⟨form.a * jacobian.a + form.b * jacobian.c,
        change.density.eval (Point.environment point) * jacobian.c⟩ := by
  have composed := pullback.composed_defined point mapDefined targetDefined
  have jacobian := expressions.jacobian_defined point mapDefined
  rewrite [change.coordinates_eq]
  apply Point.ext
  · change (RationalFunction.add _ _).eval _ = _
    rewrite [RationalFunction.eval_add _ _ _
      (RationalFunction.defined_mul _ _ _ composed.1 jacobian.1)
      (RationalFunction.defined_mul _ _ _ composed.2.1 jacobian.2.2.1),
      RationalFunction.eval_mul, RationalFunction.eval_mul]
    rfl
  · change (RationalFunction.mul _ _).eval _ = _
    rewrite [RationalFunction.eval_mul]
    rfl

/-- Genuine formal product derivatives read the retained coordinate first bank without a source inverse.

Both original Jacobian derivative and composed metric derivative banks
remain the operands. The density partial differentiates the same retained
composition; no pointwise observation is used as a derivative premise.
-/
theorem coordinates_first_eval_of_domains (change : FrameChange scaled pullback)
    (mapDefined : map.Defined point) (targetDefined : metric.Defined (map.eval point))
    (densityDefined : change.density.Defined (Point.environment point)) (direction : Fin 2) :
    (⟨((change.partials.first.get direction).get 0).eval (Point.environment point),
      ((change.partials.first.get direction).get 1).eval (Point.environment point)⟩ : Point Rational) =
      let jacobian := Matrix.RationalFunctions.eval (Point.environment point) expressions.jacobian
      let variation := Matrix.RationalFunctions.eval (Point.environment point)
        (expressions.jacobianDerivatives.get direction)
      let form := pullback.composed.coefficientMatrix point
      let first := pullback.composed.derivative point direction
      ⟨first.a * jacobian.a + form.a * variation.a + (first.b * jacobian.c + form.b * variation.c),
        (change.density.derivative direction).eval (Point.environment point) * jacobian.c +
          change.density.eval (Point.environment point) * variation.c⟩ := by
  have composed := pullback.composed_defined point mapDefined targetDefined
  have jacobian := expressions.jacobian_defined point mapDefined
  have xFormula := congrArg Point.x change.coordinates_eq
  have yFormula := congrArg Point.y change.coordinates_eq
  rewrite [expressions.jacobian_derivative_original]
  apply Point.ext
  · change ((change.partials.first.get direction).get 0).eval _ = _
    rewrite [change.partials.first_eq, Point.environment_zero, xFormula]
    dsimp only [coordinateFormula]
    rewrite [RationalFunction.derivative_eval_add _ _ _ _
      (RationalFunction.defined_mul _ _ _ composed.1 jacobian.1)
      (RationalFunction.defined_mul _ _ _ composed.2.1 jacobian.2.2.1),
      RationalFunction.derivative_eval_mul _ _ _ _ composed.1 jacobian.1,
      RationalFunction.derivative_eval_mul _ _ _ _ composed.2.1 jacobian.2.2.1]
    rfl
  · change ((change.partials.first.get direction).get 1).eval _ = _
    rewrite [change.partials.first_eq, Point.environment_one, yFormula]
    dsimp only [coordinateFormula]
    rewrite [RationalFunction.derivative_eval_mul _ _ _ _ densityDefined jacobian.2.2.1]
    rfl

/-- Genuine target density definedness defines its original retained composition at the same map point. -/
theorem density_defined_of_defined (change : FrameChange scaled pullback)
    (densityDefined : density.Defined (Point.environment mapData.image)) :
    change.density.Defined (Point.environment point) := by
  have original : density.Defined (Point.environment (map.eval point)) :=
    mapData.image_eq ▸ densityDefined
  rewrite [change.density_eq]
  exact RationalFunction.defined_compose _ _ _ (map.coordinate_defined point mapAdmitted.1)
    (RationalFunction.defined_congr density _ _ (map.coordinate_eval point) original)

/-- The same retained composed density reads its actual admitted map image under its true domain witness. -/
theorem density_eval_of_defined (change : FrameChange scaled pullback)
    (densityDefined : density.Defined (Point.environment mapData.image)) :
    change.density.eval (Point.environment point) = density.eval (Point.environment mapData.image) := by
  have original : density.Defined (Point.environment (map.eval point)) :=
    mapData.image_eq ▸ densityDefined
  rewrite [change.density_eq, RationalFunction.eval_compose _ _ _ (map.coordinate_defined point mapAdmitted.1)
    (RationalFunction.defined_congr density _ _ (map.coordinate_eval point) original)]
  exact RationalFunction.eval_congr density _ _ (fun index =>
    (map.coordinate_eval point index).symm.trans
      (congrArg (fun image => Point.environment image index) mapData.image_eq.symm))

/-- Actual target density and original metric domains define both retained frame coordinates. -/
theorem coordinates_defined_of_defined (change : FrameChange scaled pullback)
    (targetAdmitted : metric.Admitted mapData.image)
    (densityDefined : density.Defined (Point.environment mapData.image)) :
    change.coordinates.Defined point := by
  have target : metric.Admitted (map.eval point) := mapData.image_eq ▸ targetAdmitted
  have composed := pullback.composed_defined point mapAdmitted.1 target.1
  have jacobian := expressions.jacobian_defined point mapAdmitted.1
  rewrite [change.coordinates_eq]
  constructor
  · exact RationalFunction.defined_add _ _ _
      (RationalFunction.defined_mul _ _ _ composed.1 jacobian.1)
      (RationalFunction.defined_mul _ _ _ composed.2.1 jacobian.2.2.1)
  · exact RationalFunction.defined_mul _ _ _ (change.density_defined_of_defined mapData densityDefined)
      jacobian.2.2.1

/-- The actual frame-coordinate cache reads a supplied original parameter map and its same density factor.

The map differential, admitted metric differential and coordinate frame are
retained objects. Only genuine density definedness and the parameter map's
actual scalar readback are needed; no globally positive factor is assumed.
-/
theorem coordinates_eval_of_map (change : FrameChange scaled pullback)
    (densityDefined : density.Defined (Point.environment mapData.image))
    (parameterMap : Pair.ParameterMap Rational targetData.form.determinant parameter)
    (mapFactor : parameterMap.factor = density.eval (Point.environment mapData.image))
    (frame : Gram.Frame targetData.form parameterMap (⟨1, 0⟩ : Point Rational)) :
    change.coordinates.eval point = Point.Vector.transform frame.map.matrix
      (⟨mapData.jacobian.a, mapData.jacobian.c⟩ : Point Rational) := by
  have target : metric.Admitted (map.eval point) := mapData.image_eq ▸ targetAdmitted
  have composedDefined := pullback.composed_defined point mapAdmitted.1 target.1
  have jacobianDefined := expressions.jacobian_defined point mapAdmitted.1
  have composed := pullback.composed_cache mapData targetData
  have xx := congrArg (fun form : Gram Rational => form.matrix.a) composed
  have xy := congrArg (fun form : Gram Rational => form.matrix.b) composed
  change pullback.composed.xx.eval (Point.environment point) = targetData.form.matrix.a at xx
  change pullback.composed.xy.eval (Point.environment point) = targetData.form.matrix.b at xy
  have first := congrArg Matrix.a mapData.jacobian_eq.symm
  have second := congrArg Matrix.c mapData.jacobian_eq.symm
  change expressions.jacobian.a.eval (Point.environment point) = mapData.jacobian.a at first
  change expressions.jacobian.c.eval (Point.environment point) = mapData.jacobian.c at second
  rewrite [change.coordinates_eq, frame.first_axis_matrix]
  apply Point.ext
  · dsimp only [coordinateFormula, RationalMap.eval]
    rewrite [RationalFunction.eval_add _ _ _
      (RationalFunction.defined_mul _ _ _ composedDefined.1 jacobianDefined.1)
      (RationalFunction.defined_mul _ _ _ composedDefined.2.1 jacobianDefined.2.2.1),
      RationalFunction.eval_mul, RationalFunction.eval_mul, xx, xy, first, second]
    dsimp only [Point.Vector.transform]
  · dsimp only [coordinateFormula, RationalMap.eval]
    rewrite [RationalFunction.eval_mul, change.density_eval_of_defined mapData densityDefined, second]
    dsimp only [Point.Vector.transform]
    rewrite [mapFactor]
    ring1

end

include factor

/-- The retained original density composition keeps its original map and target-density denominator witnesses. -/
theorem density_defined (change : FrameChange scaled pullback) (targetAdmitted : metric.Admitted mapData.image) :
    change.density.Defined (Point.environment point) :=
  change.density_defined_of_defined mapData (factor.density_defined mapData.image targetAdmitted)

/-- The retained composed density reads its same original supplied density at the actual original map image. -/
theorem density_eval (change : FrameChange scaled pullback) (targetAdmitted : metric.Admitted mapData.image) :
    change.density.eval (Point.environment point) = density.eval (Point.environment mapData.image) :=
  change.density_eval_of_defined mapData (factor.density_defined mapData.image targetAdmitted)

/-- Both original frame-coordinate denominators are defined on the original admitted map and target metric domain. -/
theorem coordinates_defined (change : FrameChange scaled pullback) (targetAdmitted : metric.Admitted mapData.image) :
    change.coordinates.Defined point :=
  change.coordinates_defined_of_defined mapData targetAdmitted
    (factor.density_defined mapData.image targetAdmitted)

/-- The actual rational coordinates read the original metric frame on the same cached Jacobian first column.

The original metric differential, point and admission remain inputs. The
existing `Gram.Frame` retains its supplied parameter map, cached quadrance
and invertible map; evaluation consumes its actual matrix and the same
original map Jacobian cache, without reconstructing another frame owner.
-/
theorem coordinates_eval (change : FrameChange scaled pullback) :
    change.coordinates.eval point = Point.Vector.transform frame.map.matrix
      (⟨mapData.jacobian.a, mapData.jacobian.c⟩ : Point Rational) :=
  change.coordinates_eval_of_map mapData (factor.density_defined mapData.image targetAdmitted)
    (factor.parameterMap targetData) rfl frame

section

variable (targetConnection : Connection targetData)

section

omit factor

/-- The existing retained coordinate frame varies through the original metric first bank and density trace.

Both original admitted metric and map caches remain inputs. The original
frame supplies the retained density as its actual last matrix entry; the
genuine connection density derivative gives that entry's trace variation.
-/
@[expose] def frameVariation (mapData : RationalMap.Differential expressions point mapAdmitted)
    {targetAdmitted : metric.Admitted mapData.image}
    {targetData : Field.Differential metric mapData.image targetAdmitted}
    {parameterMap : Pair.ParameterMap Rational targetData.form.determinant parameter}
    (frame : Gram.Frame targetData.form parameterMap (⟨1, 0⟩ : Point Rational))
    (targetConnection : Connection targetData) (direction : Fin 2) : Matrix Rational :=
  let variation := targetData.firstVariation (mapData.coordinateDerivative direction)
  ⟨variation.a, variation.b, 0, frame.map.matrix.d * (Connection.composedForm mapData targetConnection direction).trace⟩

/-- Compute the first-column variation from the same original frame, Jacobian and Jacobian partial caches. -/
@[expose] def coordinateDerivativeFormula (mapData : RationalMap.Differential expressions point mapAdmitted)
    {targetAdmitted : metric.Admitted mapData.image}
    {targetData : Field.Differential metric mapData.image targetAdmitted}
    {parameterMap : Pair.ParameterMap Rational targetData.form.determinant parameter}
    (frame : Gram.Frame targetData.form parameterMap (⟨1, 0⟩ : Point Rational))
    (targetConnection : Connection targetData) (direction : Fin 2) : Point Rational :=
  let first := Point.Vector.transform (frameVariation mapData frame targetConnection direction)
    (⟨mapData.jacobian.a, mapData.jacobian.c⟩ : Point Rational)
  let second := Point.Vector.transform frame.map.matrix
    (⟨(mapData.derivatives.get direction).a, (mapData.derivatives.get direction).c⟩ : Point Rational)
  ⟨first.x + second.x, first.y + second.y⟩

end

section

omit factor

/-- A defined density derivative reads the actual supplied frame factor and original connection trace. -/
theorem density_derivative_eval_of_map (change : FrameChange scaled pullback)
    (densityDefined : density.Defined (Point.environment mapData.image))
    (parameterMap : Pair.ParameterMap Rational targetData.form.determinant parameter)
    (mapFactor : parameterMap.factor = density.eval (Point.environment mapData.image))
    (frame : Gram.Frame targetData.form parameterMap (⟨1, 0⟩ : Point Rational))
    (targetConnection : Connection targetData) (direction : Fin 2) :
    (change.density.derivative direction).eval (Point.environment point) =
      frame.map.matrix.d * (Connection.composedForm mapData targetConnection direction).trace := by
  have original : density.Defined (Point.environment (map.eval point)) :=
    mapData.image_eq ▸ densityDefined
  have outer := RationalFunction.defined_congr density _ _ (map.coordinate_eval point) original
  have target (input : RationalFunction 2) :
      input.eval (fun index => (Point.environment map index).eval (Point.environment point)) =
        input.eval (Point.environment mapData.image) :=
    RationalFunction.eval_congr input _ _ (fun index =>
      (map.coordinate_eval point index).symm.trans
        (congrArg (fun image => Point.environment image index) mapData.image_eq.symm))
  rewrite [change.density_eq, RationalFunction.derivative_eval_compose _ _ _
    (map.coordinate_defined point mapAdmitted.1) outer direction,
    Point.environment_zero, Point.environment_one, target (density.derivative 0), target (density.derivative 1),
    density_derivative factorization targetData targetConnection
      densityDefined 0,
    density_derivative factorization targetData targetConnection
      densityDefined 1,
    frame.first_axis_matrix]
  dsimp only [Connection.composedForm, Matrix.trace, Matrix.add, Matrix.scalarScale]
  rewrite [mapData.coordinateDerivative_eq, expressions.first_eq direction 0, expressions.first_eq direction 1,
    Point.environment_zero, Point.environment_one]
  rewrite [mapFactor]
  ring1

/-- The actual frame-coordinate derivative reads the same parameter map, metric first bank and map second bank.

The original quotient, composition and product laws differentiate the retained
coordinates themselves. Every matrix/vector is read from the supplied map,
metric, parameter-map, frame and connection caches at that genuine image.
-/
theorem coordinates_derivative_eval_of_map (change : FrameChange scaled pullback)
    (densityDefined : density.Defined (Point.environment mapData.image))
    (parameterMap : Pair.ParameterMap Rational targetData.form.determinant parameter)
    (mapFactor : parameterMap.factor = density.eval (Point.environment mapData.image))
    (frame : Gram.Frame targetData.form parameterMap (⟨1, 0⟩ : Point Rational))
    (targetConnection : Connection targetData) (direction : Fin 2) :
    (⟨((change.partials.first.get direction).get 0).eval (Point.environment point),
      ((change.partials.first.get direction).get 1).eval (Point.environment point)⟩ : Point Rational) =
      coordinateDerivativeFormula mapData frame targetConnection direction := by
  have target : metric.Admitted (map.eval point) := mapData.image_eq ▸ targetAdmitted
  have composed := pullback.composed_defined point mapAdmitted.1 target.1
  have jacobian := expressions.jacobian_defined point mapAdmitted.1
  have first := congrArg Matrix.a mapData.jacobian_eq.symm
  have second := congrArg Matrix.c mapData.jacobian_eq.symm
  change expressions.jacobian.a.eval (Point.environment point) = mapData.jacobian.a at first
  change expressions.jacobian.c.eval (Point.environment point) = mapData.jacobian.c at second
  have firstDerivative := congrArg Matrix.a (mapData.derivative_original direction).symm
  have secondDerivative := congrArg Matrix.c (mapData.derivative_original direction).symm
  change (expressions.jacobian.a.derivative direction).eval (Point.environment point) =
    (mapData.derivatives.get direction).a at firstDerivative
  change (expressions.jacobian.c.derivative direction).eval (Point.environment point) =
    (mapData.derivatives.get direction).c at secondDerivative
  have cache := pullback.composed_cache mapData targetData
  have xx := congrArg (fun form : Gram Rational => form.matrix.a) cache
  have xy := congrArg (fun form : Gram Rational => form.matrix.b) cache
  change pullback.composed.xx.eval (Point.environment point) = targetData.form.matrix.a at xx
  change pullback.composed.xy.eval (Point.environment point) = targetData.form.matrix.b at xy
  have derivative := pullback.composed_first mapData targetData direction
  have xxDerivative := congrArg Matrix.a derivative
  have xyDerivative := congrArg Matrix.b derivative
  change (pullback.composed.xx.derivative direction).eval (Point.environment point) = _ at xxDerivative
  change (pullback.composed.xy.derivative direction).eval (Point.environment point) = _ at xyDerivative
  have xFormula := congrArg Point.x change.coordinates_eq
  have yFormula := congrArg Point.y change.coordinates_eq
  apply Point.ext
  · change ((change.partials.first.get direction).get 0).eval (Point.environment point) = _
    rewrite [change.partials.first_eq, Point.environment_zero, xFormula]
    dsimp only [coordinateFormula]
    rewrite [RationalFunction.derivative_eval_add _ _ _ _
      (RationalFunction.defined_mul _ _ _ composed.1 jacobian.1)
      (RationalFunction.defined_mul _ _ _ composed.2.1 jacobian.2.2.1),
      RationalFunction.derivative_eval_mul _ _ _ _ composed.1 jacobian.1,
      RationalFunction.derivative_eval_mul _ _ _ _ composed.2.1 jacobian.2.2.1,
      first, second, firstDerivative, secondDerivative, xx, xy, xxDerivative, xyDerivative]
    dsimp only [coordinateDerivativeFormula, frameVariation, Point.Vector.transform]
    rewrite [frame.first_axis_matrix]
    dsimp only [Point.Vector.transform]
    ring1
  · change ((change.partials.first.get direction).get 1).eval (Point.environment point) = _
    rewrite [change.partials.first_eq, Point.environment_one, yFormula]
    dsimp only [coordinateFormula]
    rewrite [RationalFunction.derivative_eval_mul _ _ _ _
      (change.density_defined_of_defined mapData densityDefined)
      jacobian.2.2.1,
      change.density_derivative_eval_of_map mapData densityDefined parameterMap mapFactor frame
        targetConnection direction,
      change.density_eval_of_defined mapData densityDefined, second, secondDerivative]
    dsimp only [coordinateDerivativeFormula, frameVariation, Point.Vector.transform]
    rewrite [frame.first_axis_matrix]
    rewrite [mapFactor]
    ring1

end

/-- The actual retained density-composition partial reads the original frame density and composed connection trace. -/
theorem density_derivative_eval (change : FrameChange scaled pullback) (direction : Fin 2) :
    (change.density.derivative direction).eval (Point.environment point) =
      frame.map.matrix.d * (Connection.composedForm mapData targetConnection direction).trace :=
  change.density_derivative_eval_of_map mapData (factor.density_defined mapData.image targetAdmitted)
    (factor.parameterMap targetData) rfl frame targetConnection direction

/-- The retained coordinate partial bank consumes the original metric, density, Jacobian and frame variations.

The quotient composition, sum and product rules differentiate the retained
coordinate expressions themselves. Their readbacks use the same original
metric first bank, frame density and cached Jacobian partials; no variation
identity or replacement frame is assumed.
-/
theorem coordinates_derivative_eval (change : FrameChange scaled pullback) (direction : Fin 2) :
    (⟨((change.partials.first.get direction).get 0).eval (Point.environment point),
      ((change.partials.first.get direction).get 1).eval (Point.environment point)⟩ : Point Rational) =
      coordinateDerivativeFormula mapData frame targetConnection direction :=
  change.coordinates_derivative_eval_of_map mapData
    (factor.density_defined mapData.image targetAdmitted) (factor.parameterMap targetData) rfl
    frame targetConnection direction

end

section

omit factor

/-- The retained quadratic norm keeps the genuine original coordinate and density domains. -/
theorem norm_defined_of_defined (change : FrameChange scaled pullback)
    (targetAdmitted : metric.Admitted mapData.image)
    (densityDefined : density.Defined (Point.environment mapData.image)) :
    change.norm.Defined (Point.environment point) := by
  have coordinates := change.coordinates_defined_of_defined mapData targetAdmitted densityDefined
  rewrite [change.norm_eq]
  exact RationalFunction.defined_add _ _ _
    (RationalFunction.defined_mul _ _ _ coordinates.1 coordinates.1)
    (RationalFunction.defined_mul _ _ _ (RationalFunction.defined_constant _ _)
      (RationalFunction.defined_mul _ _ _ coordinates.2 coordinates.2))

/-- The supplied local frame identifies the actual retained norm with its original metric quadrance. -/
theorem norm_eval_of_map (change : FrameChange scaled pullback)
    (densityDefined : density.Defined (Point.environment mapData.image))
    (parameterMap : Pair.ParameterMap Rational targetData.form.determinant parameter)
    (mapFactor : parameterMap.factor = density.eval (Point.environment mapData.image))
    (frame : Gram.Frame targetData.form parameterMap (⟨1, 0⟩ : Point Rational)) :
    change.norm.eval (Point.environment point) = frame.quadrance *
      targetData.form.quadrance (⟨mapData.jacobian.a, mapData.jacobian.c⟩ : Point Rational) := by
  have coordinates := change.coordinates_defined_of_defined mapData targetAdmitted densityDefined
  have coordinate := change.coordinates_eval_of_map mapData densityDefined parameterMap mapFactor frame
  have first := congrArg Point.x coordinate
  have second := congrArg Point.y coordinate
  change change.coordinates.x.eval (Point.environment point) = _ at first
  change change.coordinates.y.eval (Point.environment point) = _ at second
  rewrite [change.norm_eq]
  dsimp only [normFormula]
  rewrite [RationalFunction.eval_add _ _ _
    (RationalFunction.defined_mul _ _ _ coordinates.1 coordinates.1)
    (RationalFunction.defined_mul _ _ _ (RationalFunction.defined_constant _ _)
      (RationalFunction.defined_mul _ _ _ coordinates.2 coordinates.2)),
    RationalFunction.eval_mul, RationalFunction.eval_mul, RationalFunction.eval_mul,
    RationalFunction.eval_constant, first, second]
  calc
    _ = (Point.Vector.transform frame.map.matrix
          (⟨mapData.jacobian.a, mapData.jacobian.c⟩ : Point Rational)).x *
        (Point.Vector.transform frame.map.matrix
          (⟨mapData.jacobian.a, mapData.jacobian.c⟩ : Point Rational)).x +
      parameter * (Point.Vector.transform frame.map.matrix
          (⟨mapData.jacobian.a, mapData.jacobian.c⟩ : Point Rational)).y *
        (Point.Vector.transform frame.map.matrix
          (⟨mapData.jacobian.a, mapData.jacobian.c⟩ : Point Rational)).y := by ring1
    _ = _ := frame.pairing _ _

/-- The original admitted Jacobian and same positive local frame give a genuine nonzero norm denominator. -/
theorem norm_positive_of_map (change : FrameChange scaled pullback)
    (densityDefined : density.Defined (Point.environment mapData.image))
    (parameterMap : Pair.ParameterMap Rational targetData.form.determinant parameter)
    (mapFactor : parameterMap.factor = density.eval (Point.environment mapData.image))
    (frame : Gram.Frame targetData.form parameterMap (⟨1, 0⟩ : Point Rational)) :
    0 < change.norm.eval (Point.environment point) := by
  have nonzero : (⟨mapData.jacobian.a, mapData.jacobian.c⟩ : Point Rational) ≠ ⟨0, 0⟩ := by
    intro zero
    have first := congrArg Point.x zero
    have second := congrArg Point.y zero
    apply mapData.factor_ne_zero
    rewrite [mapData.factor_eq]
    dsimp only [Matrix.determinant]
    change mapData.jacobian.a = 0 at first
    change mapData.jacobian.c = 0 at second
    rewrite [first, second]
    ring1
  rewrite [change.norm_eval_of_map mapData densityDefined parameterMap mapFactor frame]
  exact Fraction.Order.Arithmetic.mul_pos_direct frame.positive
    (targetData.form.quadrance_pos targetData.positive _ nonzero)

/-- Both actual correction-form coefficients retain their original partial and local norm domains. -/
theorem forms_defined_of_map (change : FrameChange scaled pullback)
    (densityDefined : density.Defined (Point.environment mapData.image))
    (parameterMap : Pair.ParameterMap Rational targetData.form.determinant parameter)
    (mapFactor : parameterMap.factor = density.eval (Point.environment mapData.image))
    (frame : Gram.Frame targetData.form parameterMap (⟨1, 0⟩ : Point Rational)) (direction : Fin 2) :
    (change.forms.get direction).Defined (Point.environment point) := by
  have coordinates := change.coordinates_defined_of_defined mapData targetAdmitted densityDefined
  rewrite [change.forms_eq]
  exact RationalFunction.defined_div _ _ _
    (RationalFunction.defined_sub _ _ _
      (RationalFunction.defined_mul _ _ _ coordinates.1 (change.partials.first_defined point coordinates direction 1))
      (RationalFunction.defined_mul _ _ _ coordinates.2 (change.partials.first_defined point coordinates direction 0)))
    (change.norm_positive_of_map mapData densityDefined parameterMap mapFactor frame).ne'

/-- The same local-frame correction coefficient is its retained coordinate determinant divided by actual norm.

The coordinate, derivative and norm banks are the original FrameChange
fields. The supplied metric/frame/map caches derive the denominator's
nonzero bound; no source, integral or correction equality is assumed.
-/
theorem forms_eval_of_map (change : FrameChange scaled pullback)
    (densityDefined : density.Defined (Point.environment mapData.image))
    (parameterMap : Pair.ParameterMap Rational targetData.form.determinant parameter)
    (mapFactor : parameterMap.factor = density.eval (Point.environment mapData.image))
    (frame : Gram.Frame targetData.form parameterMap (⟨1, 0⟩ : Point Rational)) (direction : Fin 2) :
    (change.forms.get direction).eval (Point.environment point) =
      ((change.coordinates.eval point).x *
          ((change.partials.first.get direction).get 1).eval (Point.environment point) -
        (change.coordinates.eval point).y *
          ((change.partials.first.get direction).get 0).eval (Point.environment point)) /
        change.norm.eval (Point.environment point) := by
  have coordinates := change.coordinates_defined_of_defined mapData targetAdmitted densityDefined
  rewrite [change.forms_eq]
  dsimp only [formFormula, formOfFirst, RationalMap.eval]
  rewrite [RationalFunction.eval_div _ _ _ (change.norm_defined_of_defined mapData targetAdmitted densityDefined)
    (change.norm_positive_of_map mapData densityDefined parameterMap mapFactor frame).ne',
    RationalFunction.eval_sub _ _ _
      (RationalFunction.defined_mul _ _ _ coordinates.1 (change.partials.first_defined point coordinates direction 1))
      (RationalFunction.defined_mul _ _ _ coordinates.2 (change.partials.first_defined point coordinates direction 0)),
    RationalFunction.eval_mul, RationalFunction.eval_mul]
  rfl

end

/-- The same original frame-coordinate and parameter domains define its retained quadratic norm. -/
theorem norm_defined (change : FrameChange scaled pullback) (targetAdmitted : metric.Admitted mapData.image) :
    change.norm.Defined (Point.environment point) :=
  change.norm_defined_of_defined mapData targetAdmitted
    (factor.density_defined mapData.image targetAdmitted)

/-- The retained actual norm reads the original frame quadrance times the metric quadrance of the same Jacobian column.

The original numeric `Gram.Frame` pairing law supplies the norm identity.
Both the frame's retained quadrance and the original target Gram cache
remain inputs, and the mapped vector is the same original Jacobian column.
-/
theorem norm_eval (change : FrameChange scaled pullback) :
    change.norm.eval (Point.environment point) = frame.quadrance *
      targetData.form.quadrance (⟨mapData.jacobian.a, mapData.jacobian.c⟩ : Point Rational) :=
  change.norm_eval_of_map mapData (factor.density_defined mapData.image targetAdmitted)
    (factor.parameterMap targetData) rfl frame

section

omit factor

/-- The original quadratic coordinate norm retains the same supplied coordinate domain. -/
private theorem norm_defined_of_coordinates (change : FrameChange scaled pullback)
    (coordinates : change.coordinates.Defined point) : change.norm.Defined (Point.environment point) := by
  rewrite [change.norm_eq]
  exact RationalFunction.defined_add _ _ _
    (RationalFunction.defined_mul _ _ _ coordinates.1 coordinates.1)
    (RationalFunction.defined_mul _ _ _ (RationalFunction.defined_constant _ _)
      (RationalFunction.defined_mul _ _ _ coordinates.2 coordinates.2))

/-- The actual retained correction coefficients are defined by the same coordinate domain and nonzero norm. -/
theorem forms_defined_of_coordinates (change : FrameChange scaled pullback)
    (coordinates : change.coordinates.Defined point)
    (normNonzero : change.norm.eval (Point.environment point) ≠ 0) (direction : Fin 2) :
    (change.forms.get direction).Defined (Point.environment point) := by
  rewrite [change.forms_eq]
  exact RationalFunction.defined_div _ _ _
    (RationalFunction.defined_sub _ _ _
      (RationalFunction.defined_mul _ _ _ coordinates.1 (change.partials.first_defined point coordinates direction 1))
      (RationalFunction.defined_mul _ _ _ coordinates.2 (change.partials.first_defined point coordinates direction 0)))
    normNonzero

/-- The actual coordinate-turning coefficient reads its retained first bank and nonzero norm.

Only the original coordinate domain and genuine nonzero quadratic norm are
needed. The underlying map may have singular Jacobian; this readback does
not construct a positive source-metric frame there.
-/
theorem forms_eval_of_coordinates (change : FrameChange scaled pullback)
    (coordinates : change.coordinates.Defined point)
    (normNonzero : change.norm.eval (Point.environment point) ≠ 0) (direction : Fin 2) :
    (change.forms.get direction).eval (Point.environment point) =
      ((change.coordinates.eval point).x *
          ((change.partials.first.get direction).get 1).eval (Point.environment point) -
        (change.coordinates.eval point).y *
          ((change.partials.first.get direction).get 0).eval (Point.environment point)) /
        change.norm.eval (Point.environment point) := by
  rewrite [change.forms_eq]
  exact formOfFirst_eval change.coordinates change.partials.first change.partials.first_eq change.norm point
    coordinates (change.norm_defined_of_coordinates coordinates) normNonzero direction

/-- The original determinant numerator keeps the supplied genuine coordinate domain. -/
private theorem numerator_defined_of_coordinates (change : FrameChange scaled pullback)
    (coordinates : change.coordinates.Defined point) (direction : Fin 2) :
    (RationalFunction.sub
      (RationalFunction.mul change.coordinates.x ((change.partials.first.get direction).get 1))
      (RationalFunction.mul change.coordinates.y ((change.partials.first.get direction).get 0))).Defined
        (Point.environment point) := by
  exact RationalFunction.defined_sub _ _ _
    (RationalFunction.defined_mul _ _ _ coordinates.1 (change.partials.first_defined point coordinates direction 1))
    (RationalFunction.defined_mul _ _ _ coordinates.2 (change.partials.first_defined point coordinates direction 0))

/-- The retained norm reads its same actual quadratic coordinate polynomial. -/
theorem norm_value_of_coordinates (change : FrameChange scaled pullback)
    (coordinates : change.coordinates.Defined point) :
    change.norm.eval (Point.environment point) =
      (change.coordinates.eval point).x * (change.coordinates.eval point).x +
        parameter * (change.coordinates.eval point).y * (change.coordinates.eval point).y := by
  rewrite [change.norm_eq]
  dsimp only [normFormula, RationalMap.eval]
  rewrite [RationalFunction.eval_add _ _ _
    (RationalFunction.defined_mul _ _ _ coordinates.1 coordinates.1)
    (RationalFunction.defined_mul _ _ _ (RationalFunction.defined_constant _ _)
      (RationalFunction.defined_mul _ _ _ coordinates.2 coordinates.2)),
    RationalFunction.eval_mul, RationalFunction.eval_mul, RationalFunction.eval_mul,
    RationalFunction.eval_constant]
  ring1

/-- The norm derivative reads the same supplied coordinate and retained first-partial banks. -/
private theorem norm_derivative_eval_of_coordinates (change : FrameChange scaled pullback)
    (coordinates : change.coordinates.Defined point) (direction : Fin 2) :
    (change.norm.derivative direction).eval (Point.environment point) =
      2 * (change.coordinates.eval point).x *
        ((change.partials.first.get direction).get 0).eval (Point.environment point) +
      2 * parameter * (change.coordinates.eval point).y *
        ((change.partials.first.get direction).get 1).eval (Point.environment point) := by
  have first := congrArg (fun input : RationalFunction 2 => input.eval (Point.environment point))
    (change.partials.first_eq direction 0)
  have second := congrArg (fun input : RationalFunction 2 => input.eval (Point.environment point))
    (change.partials.first_eq direction 1)
  rewrite [Point.environment_zero] at first
  rewrite [Point.environment_one] at second
  rewrite [change.norm_eq]
  dsimp only [normFormula, RationalMap.eval]
  rewrite [RationalFunction.derivative_eval_add _ _ _ _
    (RationalFunction.defined_mul _ _ _ coordinates.1 coordinates.1)
    (RationalFunction.defined_mul _ _ _ (RationalFunction.defined_constant _ _)
      (RationalFunction.defined_mul _ _ _ coordinates.2 coordinates.2)),
    RationalFunction.derivative_eval_mul _ _ _ _ coordinates.1 coordinates.1,
    RationalFunction.derivative_eval_mul _ _ _ _ (RationalFunction.defined_constant _ _)
      (RationalFunction.defined_mul _ _ _ coordinates.2 coordinates.2),
    RationalFunction.derivative_eval_mul _ _ _ _ coordinates.2 coordinates.2,
    RationalFunction.derivative_eval_constant, RationalFunction.eval_constant, ← first, ← second]
  ring1

/-- Genuine quotient differentiation reads the same first and ordered second coordinate banks. -/
private theorem derivatives_eval_of_coordinates (change : FrameChange scaled pullback)
    (coordinates : change.coordinates.Defined point)
    (normNonzero : change.norm.eval (Point.environment point) ≠ 0) (outer inner : Fin 2) :
    ((change.derivatives.get outer).get inner).eval (Point.environment point) =
      ((((change.partials.first.get outer).get 0).eval (Point.environment point) *
            ((change.partials.first.get inner).get 1).eval (Point.environment point) +
          (change.coordinates.eval point).x *
            (((change.partials.second.get outer).get inner).get 1).eval (Point.environment point) -
        (((change.partials.first.get outer).get 1).eval (Point.environment point) *
            ((change.partials.first.get inner).get 0).eval (Point.environment point) +
          (change.coordinates.eval point).y *
            (((change.partials.second.get outer).get inner).get 0).eval (Point.environment point))) *
          change.norm.eval (Point.environment point) -
        ((change.coordinates.eval point).x *
            ((change.partials.first.get inner).get 1).eval (Point.environment point) -
          (change.coordinates.eval point).y *
            ((change.partials.first.get inner).get 0).eval (Point.environment point)) *
          (change.norm.derivative outer).eval (Point.environment point)) /
        (change.norm.eval (Point.environment point) * change.norm.eval (Point.environment point)) := by
  have firstX := congrArg (fun input : RationalFunction 2 => input.eval (Point.environment point))
    (change.partials.first_eq outer 0)
  have firstY := congrArg (fun input : RationalFunction 2 => input.eval (Point.environment point))
    (change.partials.first_eq outer 1)
  have secondX := congrArg (fun input : RationalFunction 2 => input.eval (Point.environment point))
    (change.partials.second_eq outer inner 0)
  have secondY := congrArg (fun input : RationalFunction 2 => input.eval (Point.environment point))
    (change.partials.second_eq outer inner 1)
  rewrite [Point.environment_zero] at firstX
  rewrite [Point.environment_one] at firstY
  rewrite [change.derivatives_eq, change.forms_eq]
  dsimp only [formFormula, formOfFirst, RationalMap.eval]
  rewrite [RationalFunction.derivative_eval_div _ _ _ _
    (change.numerator_defined_of_coordinates coordinates inner)
    (change.norm_defined_of_coordinates coordinates) normNonzero,
    RationalFunction.derivative_eval_sub _ _ _ _
      (RationalFunction.defined_mul _ _ _ coordinates.1 (change.partials.first_defined point coordinates inner 1))
      (RationalFunction.defined_mul _ _ _ coordinates.2 (change.partials.first_defined point coordinates inner 0)),
    RationalFunction.derivative_eval_mul _ _ _ _ coordinates.1
      (change.partials.first_defined point coordinates inner 1),
    RationalFunction.derivative_eval_mul _ _ _ _ coordinates.2
      (change.partials.first_defined point coordinates inner 0),
    RationalFunction.eval_sub _ _ _
      (RationalFunction.defined_mul _ _ _ coordinates.1 (change.partials.first_defined point coordinates inner 1))
      (RationalFunction.defined_mul _ _ _ coordinates.2 (change.partials.first_defined point coordinates inner 0)),
    RationalFunction.eval_mul, RationalFunction.eval_mul, ← firstX, ← firstY, ← secondX, ← secondY]
  rfl

/-- Each correction partial retains the actual coordinate domain and nonzero norm. -/
theorem derivatives_defined_of_coordinates (change : FrameChange scaled pullback)
    (coordinates : change.coordinates.Defined point)
    (normNonzero : change.norm.eval (Point.environment point) ≠ 0) (outer inner : Fin 2) :
    ((change.derivatives.get outer).get inner).Defined (Point.environment point) := by
  rewrite [change.derivatives_eq]
  exact RationalFunction.defined_derivative _ _ _ (change.forms_defined_of_coordinates coordinates normNonzero inner)

/-- The retained exterior coefficient has that same actual coordinate and nonzero-norm domain. -/
theorem exterior_defined_of_coordinates (change : FrameChange scaled pullback)
    (coordinates : change.coordinates.Defined point)
    (normNonzero : change.norm.eval (Point.environment point) ≠ 0) :
    change.exterior.Defined (Point.environment point) := by
  rewrite [change.exterior_eq]
  exact RationalFunction.defined_sub _ _ _
    (change.derivatives_defined_of_coordinates coordinates normNonzero 0 1)
    (change.derivatives_defined_of_coordinates coordinates normNonzero 1 0)

/-- The original coordinate correction has zero exterior wherever its genuine norm is nonzero.

The retained quotient and ordered partial banks derive cancellation from
actual mixed partials. No curl, source, period or output identity is supplied. -/
theorem exterior_zero_of_coordinates (change : FrameChange scaled pullback)
    (coordinates : change.coordinates.Defined point)
    (normNonzero : change.norm.eval (Point.environment point) ≠ 0) :
    change.exterior.eval (Point.environment point) = 0 := by
  have actual := RationalMap.angular_curl_zero change.coordinates change.partials.first change.partials.first_eq
    change.norm change.forms (fun direction => change.forms_eq direction) parameter point coordinates
    (change.norm_defined_of_coordinates coordinates) normNonzero (change.norm_value_of_coordinates coordinates)
    (change.norm_derivative_eval_of_coordinates coordinates)
  rewrite [change.exterior_eq, RationalFunction.eval_sub _ _ _
    (change.derivatives_defined_of_coordinates coordinates normNonzero 0 1)
    (change.derivatives_defined_of_coordinates coordinates normNonzero 1 0),
    change.derivatives_eq 0 1, change.derivatives_eq 1 0]
  exact actual

end

section

include mapData targetData frame

/-- The original admitted metric and nonzero cached Jacobian make that same retained frame norm strictly positive. -/
theorem norm_positive (change : FrameChange scaled pullback) : 0 < change.norm.eval (Point.environment point) :=
  change.norm_positive_of_map mapData (factor.density_defined mapData.image targetAdmitted)
    (factor.parameterMap targetData) rfl frame

/-- Each retained turning coefficient keeps its original coordinate partial domains and positive norm denominator. -/
theorem forms_defined (change : FrameChange scaled pullback) (direction : Fin 2) :
    (change.forms.get direction).Defined (Point.environment point) :=
  change.forms_defined_of_map mapData (factor.density_defined mapData.image targetAdmitted)
    (factor.parameterMap targetData) rfl frame direction

section

omit frame targetData
include targetAdmitted

/-- The original turning numerator is defined by its retained coordinate and first-partial domains. -/
private theorem numerator_defined (change : FrameChange scaled pullback) (direction : Fin 2) :
    (RationalFunction.sub
      (RationalFunction.mul change.coordinates.x ((change.partials.first.get direction).get 1))
      (RationalFunction.mul change.coordinates.y ((change.partials.first.get direction).get 0))).Defined
        (Point.environment point) := by
  have coordinates := change.coordinates_defined (factor := factor) mapData targetAdmitted
  exact change.numerator_defined_of_coordinates coordinates direction

/-- The retained norm reads the actual quadratic polynomial of those same original coordinate values. -/
theorem norm_value (change : FrameChange scaled pullback) :
    change.norm.eval (Point.environment point) =
      (change.coordinates.eval point).x * (change.coordinates.eval point).x +
        parameter * (change.coordinates.eval point).y * (change.coordinates.eval point).y := by
  have coordinates := change.coordinates_defined (factor := factor) mapData targetAdmitted
  exact change.norm_value_of_coordinates coordinates

/-- The actual norm partial reads the same original coordinate and first-partial caches. -/
theorem norm_derivative_eval (change : FrameChange scaled pullback) (direction : Fin 2) :
    (change.norm.derivative direction).eval (Point.environment point) =
      2 * (change.coordinates.eval point).x *
        ((change.partials.first.get direction).get 0).eval (Point.environment point) +
      2 * parameter * (change.coordinates.eval point).y *
        ((change.partials.first.get direction).get 1).eval (Point.environment point) := by
  have coordinates := change.coordinates_defined (factor := factor) mapData targetAdmitted
  exact change.norm_derivative_eval_of_coordinates coordinates direction

end

/-- The actual retained turning coefficient reads its same coordinate determinant divided by the original norm cache. -/
theorem forms_eval (change : FrameChange scaled pullback) (direction : Fin 2) :
    (change.forms.get direction).eval (Point.environment point) =
      ((change.coordinates.eval point).x *
          ((change.partials.first.get direction).get 1).eval (Point.environment point) -
        (change.coordinates.eval point).y *
          ((change.partials.first.get direction).get 0).eval (Point.environment point)) /
        change.norm.eval (Point.environment point) :=
  change.forms_eval_of_map mapData (factor.density_defined mapData.image targetAdmitted)
    (factor.parameterMap targetData) rfl frame direction

/-- Actual turning coefficient differentiation reads the same original first and ordered second coordinate banks.

The quotient rule differentiates the retained turning coefficient itself.
Both coordinate product variations consume the original first and second
partial caches; the denominator variation consumes the same actual norm.
-/
theorem derivatives_eval (change : FrameChange scaled pullback) (outer inner : Fin 2) :
    ((change.derivatives.get outer).get inner).eval (Point.environment point) =
      ((((change.partials.first.get outer).get 0).eval (Point.environment point) *
            ((change.partials.first.get inner).get 1).eval (Point.environment point) +
          (change.coordinates.eval point).x *
            (((change.partials.second.get outer).get inner).get 1).eval (Point.environment point) -
        (((change.partials.first.get outer).get 1).eval (Point.environment point) *
            ((change.partials.first.get inner).get 0).eval (Point.environment point) +
          (change.coordinates.eval point).y *
            (((change.partials.second.get outer).get inner).get 0).eval (Point.environment point))) *
          change.norm.eval (Point.environment point) -
        ((change.coordinates.eval point).x *
            ((change.partials.first.get inner).get 1).eval (Point.environment point) -
          (change.coordinates.eval point).y *
            ((change.partials.first.get inner).get 0).eval (Point.environment point)) *
          (change.norm.derivative outer).eval (Point.environment point)) /
        (change.norm.eval (Point.environment point) * change.norm.eval (Point.environment point)) := by
  have coordinates := change.coordinates_defined (factor := factor) mapData targetAdmitted
  exact change.derivatives_eval_of_coordinates coordinates (change.norm_positive mapData frame).ne' outer inner

/-- Actual turning coefficient partials retain the same original frame-coordinate domain. -/
theorem derivatives_defined (change : FrameChange scaled pullback) (outer inner : Fin 2) :
    ((change.derivatives.get outer).get inner).Defined (Point.environment point) := by
  have coordinates := change.coordinates_defined (factor := factor) mapData targetAdmitted
  exact change.derivatives_defined_of_coordinates coordinates (change.norm_positive mapData frame).ne' outer inner

/-- The actual retained turning exterior coefficient has the same admitted original frame-coordinate domain. -/
theorem exterior_defined (change : FrameChange scaled pullback) :
    change.exterior.Defined (Point.environment point) := by
  have coordinates := change.coordinates_defined (factor := factor) mapData targetAdmitted
  exact change.exterior_defined_of_coordinates coordinates (change.norm_positive mapData frame).ne'

/-- The retained frame-turning form has actual zero exterior derivative on the same original admitted domain.

Its original quotient coefficients are differentiated with their retained
first and ordered second coordinate banks. The genuine mixed-partial laws
cancel the coordinate second variations, and the actual quadratic norm
variation cancels the remaining first-partial determinant terms.
-/
theorem exterior_zero (change : FrameChange scaled pullback) :
    change.exterior.eval (Point.environment point) = 0 := by
  have coordinates := change.coordinates_defined (factor := factor) mapData targetAdmitted
  exact change.exterior_zero_of_coordinates coordinates (change.norm_positive mapData frame).ne'

end

section

omit factor

/-- A genuine local image frame defines the same original frame-correction exterior coefficient. -/
theorem exterior_defined_of_map (change : FrameChange scaled pullback)
    (densityDefined : density.Defined (Point.environment mapData.image))
    (parameterMap : Pair.ParameterMap Rational targetData.form.determinant parameter)
    (mapFactor : parameterMap.factor = density.eval (Point.environment mapData.image))
    (frame : Gram.Frame targetData.form parameterMap (⟨1, 0⟩ : Point Rational)) :
    change.exterior.Defined (Point.environment point) :=
  change.exterior_defined_of_coordinates
    (change.coordinates_defined_of_defined mapData targetAdmitted densityDefined)
    (change.norm_positive_of_map mapData densityDefined parameterMap mapFactor frame).ne'

/-- The same admitted image/frame caches derive zero exterior without a global positive density extension. -/
theorem exterior_zero_of_map (change : FrameChange scaled pullback)
    (densityDefined : density.Defined (Point.environment mapData.image))
    (parameterMap : Pair.ParameterMap Rational targetData.form.determinant parameter)
    (mapFactor : parameterMap.factor = density.eval (Point.environment mapData.image))
    (frame : Gram.Frame targetData.form parameterMap (⟨1, 0⟩ : Point Rational)) :
    change.exterior.eval (Point.environment point) = 0 :=
  change.exterior_zero_of_coordinates
    (change.coordinates_defined_of_defined mapData targetAdmitted densityDefined)
    (change.norm_positive_of_map mapData densityDefined parameterMap mapFactor frame).ne'

/-- Zero genuine metric, Jacobian and density first jets give zero coordinate-frame correction.

The original map, target coefficient and composed-density domains remain
inputs, together with the retained coordinate norm's nonzero value. This
uses no inverse source Jacobian or positive source-metric interpretation.
-/
theorem forms_zero_of_constant_jets (change : FrameChange scaled pullback)
    (mapDefined : map.Defined point) (targetDefined : metric.Defined (map.eval point))
    (densityDefined : change.density.Defined (Point.environment point))
    (normNonzero : change.norm.eval (Point.environment point) ≠ 0)
    (metricFirst : ∀ direction, pullback.composed.derivative point direction = ⟨0, 0, 0, 0⟩)
    (mapFirst : ∀ direction, Matrix.RationalFunctions.eval (Point.environment point)
      (expressions.jacobianDerivatives.get direction) = ⟨0, 0, 0, 0⟩)
    (densityFirst : ∀ direction,
      (change.density.derivative direction).eval (Point.environment point) = 0)
    (direction : Fin 2) : (change.forms.get direction).eval (Point.environment point) = 0 := by
  have first := change.coordinates_first_eval_of_domains mapDefined targetDefined densityDefined direction
  rewrite [metricFirst direction, mapFirst direction, densityFirst direction] at first
  have zero : (⟨((change.partials.first.get direction).get 0).eval (Point.environment point),
      ((change.partials.first.get direction).get 1).eval (Point.environment point)⟩ : Point Rational) =
      ⟨0, 0⟩ := first.trans (by apply Point.ext <;> dsimp only <;> ring1)
  have horizontal := congrArg Point.x zero
  have vertical := congrArg Point.y zero
  change ((change.partials.first.get direction).get 0).eval _ = 0 at horizontal
  change ((change.partials.first.get direction).get 1).eval _ = 0 at vertical
  rewrite [change.forms_eval_of_coordinates
    (change.coordinates_defined_of_domains mapDefined targetDefined densityDefined) normNonzero direction,
    horizontal, vertical]
  have numerator : (change.coordinates.eval point).x * 0 - (change.coordinates.eval point).y * 0 = 0 := by
    ring1
  exact (congrArg (fun value : Rational => value / change.norm.eval (Point.environment point)) numerator).trans
    (Fraction.Field.zero_div_direct _)

end

end FrameChange

end Purelib.Geometry.Plane.Metric.Connection.Scaled
