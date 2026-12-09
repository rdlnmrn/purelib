module
public import Purelib.Geometry.Plane.Metric.Connection.Transport.Step.Coframe

public import Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Source.Construction
import Purelib.Integration.Program.Gaussian.Admission

import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.RationalFunctions.Curve.Turning.Map.Differential
import Purelib.Geometry.Plane.Metric.Connection.Transport
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring
import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.RationalFunctions.Curve.Turning.Clearance

/-!
# Based transport traversal

Retain the original based traversal preparation and its scan.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Entry.AngularSource.Traversal

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Geometry.Rational.Plane
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)

variable {scale : RationalFunction 2} {map : RationalMap} {path : RationalMap.Horizontal map 0}
  {differential : path.curve.Differential} {coefficient : Rational → Rational} {determinant : Rational}
  {normalizerFamily : Rational → RationalMap}
  {bank : Bank scale path differential coefficient (Step.Gram.rotation determinant)
    (Word.Quadratic.multiply determinant) normalizerFamily} {factory : Factory}

/-- Base a supplied unit-traversal map at its actual original cached quadratic prefix.

The original prefix acts by multiplication in the same positive-parameter
quadratic algebra. The supplied local map is consumed directly; this
operation constructs neither its curve nor its coefficient conversion.
-/
@[expose] def basedMap (reading : Word.Path bank) (index : Word.Path.Index bank)
    (localMap : RationalMap) : RationalMap :=
  frameCoordinates (RationalFunction.constant 1) localMap
    (⟨(reading.rotationPrefix index.val index.isLt.le).re,
      (reading.rotationPrefix index.val index.isLt.le).im⟩ : Pair Rational determinant)

/-- The based map retains its complete original local-map and cached-prefix factory equation. -/
theorem basedMap_original (reading : Word.Path bank) (index : Word.Path.Index bank) (localMap : RationalMap) :
    basedMap reading index localMap =
      frameCoordinates (RationalFunction.constant 1) localMap
        (⟨(reading.rotationPrefix index.val index.isLt.le).re,
          (reading.rotationPrefix index.val index.isLt.le).im⟩ : Pair Rational determinant) := rfl

/-- The same retained unit traversal gives its adopted local rational map a whole-plane domain. -/
theorem localMap_defined (positive : 0 < determinant) (reading : Word.Path bank) (index : Word.Path.Index bank)
    (source : AngularSource (reading.entry index) factory) (saved : Preparation source) (localMap : RationalMap)
    (localOriginal : localMap = (prepared source saved).rationalMap 0) (position : Point Rational) :
    localMap.Defined position := by
  rewrite [localOriginal]
  exact (prepared source saved).rationalMap_defined 0 position (defined source saved positive _)

/-- The adopted based traversal is defined at every actual original rational parameter-plane point. -/
theorem basedMap_defined (positive : 0 < determinant) (reading : Word.Path bank) (index : Word.Path.Index bank)
    (source : AngularSource (reading.entry index) factory) (saved : Preparation source) (localMap : RationalMap)
    (localOriginal : localMap = (prepared source saved).rationalMap 0) (position : Point Rational) :
    (basedMap reading index localMap).Defined position :=
  frameCoordinates_defined (RationalFunction.defined_constant _ _)
    (localMap_defined positive reading index source saved localMap localOriginal position)

/-- The actual based map reads its same local unit traversal multiplied by the saved original prefix. -/
theorem basedMap_eval (positive : 0 < determinant) (reading : Word.Path bank) (index : Word.Path.Index bank)
    (source : AngularSource (reading.entry index) factory) (saved : Preparation source) (localMap : RationalMap)
    (localOriginal : localMap = (prepared source saved).rationalMap 0) (position : Point Rational) :
    (⟨((basedMap reading index localMap).eval position).x,
      ((basedMap reading index localMap).eval position).y⟩ : Pair Rational determinant) =
        (⟨(reading.rotationPrefix index.val index.isLt.le).re,
          (reading.rotationPrefix index.val index.isLt.le).im⟩ : Pair Rational determinant) *
            ⟨((curve source saved).point position.x).re, ((curve source saved).point position.x).im⟩ := by
  have localValue := (prepared source saved).rationalMap_eval 0 position (defined source saved positive _)
  rewrite [← localOriginal] at localValue
  rewrite [basedMap, frameCoordinates_eval (RationalFunction.defined_constant _ _)
    (localMap_defined positive reading index source saved localMap localOriginal position),
    RationalFunction.eval_constant, localValue, Point.environment_zero]
  apply Pair.ext <;> dsimp only [Pair.scale, Pair.mul_re, Pair.mul_im] <;> ring1

/-- Actual source and target Jacobians derive the constant-prefix product rule without differentiating values. -/
theorem basedMap_derivative (positive : 0 < determinant)
    (reading : Word.Path bank) (index : Word.Path.Index bank)
    (source : AngularSource (reading.entry index) factory) (saved : Preparation source) (localMap : RationalMap)
    (localOriginal : localMap = (prepared source saved).rationalMap 0)
    (localExpressions : RationalMap.Expressions localMap)
    (expressions : RationalMap.Expressions (basedMap reading index localMap)) (position velocity : Point Rational) :
    let rate := transform (Matrix.RationalFunctions.eval (Point.environment position) localExpressions.jacobian)
      velocity
    let actual := transform (Matrix.RationalFunctions.eval (Point.environment position) expressions.jacobian) velocity
    (⟨actual.x, actual.y⟩ : Pair Rational determinant) =
      (⟨(reading.rotationPrefix index.val index.isLt.le).re,
        (reading.rotationPrefix index.val index.isLt.le).im⟩ : Pair Rational determinant) * ⟨rate.x, rate.y⟩ := by
  have actual := frameCoordinates_derivative (RationalFunction.defined_constant _ _)
    (localMap_defined positive reading index source saved localMap localOriginal position)
    localExpressions expressions velocity
  rewrite [RationalFunction.derivative_eval_constant, RationalFunction.derivative_eval_constant,
    RationalFunction.eval_constant] at actual
  dsimp only at actual ⊢
  apply (congrArg (fun value : Point Rational => (⟨value.x, value.y⟩ : Pair Rational determinant)) actual).trans
  apply Pair.ext <;> dsimp only [Pair.scale, Pair.add_re, Pair.add_im, Pair.mul_re, Pair.mul_im] <;> ring1

/-- The adopted local Jacobian reads the same supplied quotient Differential and signed affine chain factor. -/
theorem localMap_tangent (positive : 0 < determinant)
    (reading : Word.Path bank) (index : Word.Path.Index bank)
    (source : AngularSource (reading.entry index) factory) (saved : Preparation source) (localMap : RationalMap)
    (localOriginal : localMap = (prepared source saved).rationalMap 0)
    (expressions : RationalMap.Expressions localMap) (position velocity : Point Rational) :
    transform (Matrix.RationalFunctions.eval (Point.environment position) expressions.jacobian) velocity =
      (⟨velocity.x * ((data source saved).tangent position.x).re,
        velocity.x * ((data source saved).tangent position.x).im⟩ : Point Rational) := by
  subst localMap
  have p0 := (prepared source saved).rationalMap_first 0 expressions 0 position
    (defined source saved positive _)
  have p1 := (prepared source saved).rationalMap_first 0 expressions 1 position
    (defined source saved positive _)
  simp only [-eq_self, -iff_self, ite_eq_left rfl, ite_eq_right (show ¬ (0 : Fin 2) = 1 by decide)] at p0 p1
  have x0 := congrArg Point.x p0
  have y0 := congrArg Point.y p0
  have x1 := congrArg Point.x p1
  have y1 := congrArg Point.y p1
  rewrite [Point.environment_zero, differential_original] at x0 y0
  rewrite [expressions.jacobian_eq]
  apply Point.ext
  · dsimp only [Matrix.RationalFunctions.eval, Matrix.map, transform]
    dsimp only at x0 x1
    rewrite [x0, x1]
    ring1
  · dsimp only [Matrix.RationalFunctions.eval, Matrix.map, transform]
    dsimp only at y0 y1
    rewrite [y0, y1]
    ring1

/-- The cumulative traversal starts at its same original stored prefix, including the empty prefix. -/
theorem basedMap_initial (positive : 0 < determinant) (reading : Word.Path bank) (index : Word.Path.Index bank)
    (source : AngularSource (reading.entry index) factory) (saved : Preparation source) (localMap : RationalMap)
    (localOriginal : localMap = (prepared source saved).rationalMap 0) :
    (basedMap reading index localMap).eval ⟨0, 0⟩ =
      (⟨(reading.rotationPrefix index.val index.isLt.le).re,
        (reading.rotationPrefix index.val index.isLt.le).im⟩ : Point Rational) := by
  have actual := basedMap_eval positive reading index source saved localMap localOriginal ⟨0, 0⟩
  rewrite [initial source saved positive] at actual
  apply Point.ext
  · exact (congrArg Pair.re actual).trans (by
      dsimp only [Gaussian.Basic.one_re, Gaussian.Basic.one_im, Pair.mul_re]
      ring1)
  · exact (congrArg Pair.im actual).trans (by
      dsimp only [Gaussian.Basic.one_re, Gaussian.Basic.one_im, Pair.mul_im]
      ring1)

/-- The cumulative terminal is the actual next stored prefix, with the original signed-width endpoint. -/
theorem basedMap_terminal (positive : 0 < determinant) (reading : Word.Path bank) (index : Word.Path.Index bank)
    (source : AngularSource (reading.entry index) factory) (saved : Preparation source) (localMap : RationalMap)
    (localOriginal : localMap = (prepared source saved).rationalMap 0) :
    (basedMap reading index localMap).eval ⟨1, 0⟩ =
      (⟨(reading.rotationPrefix (index.val + 1) index.isLt).re,
        (reading.rotationPrefix (index.val + 1) index.isLt).im⟩ : Point Rational) := by
  have actual := basedMap_eval positive reading index source saved localMap localOriginal ⟨1, 0⟩
  rewrite [terminal source saved positive] at actual
  rewrite [reading.rotationPrefix_succ]
  apply Point.ext
  · exact congrArg Pair.re actual
  · exact congrArg Pair.im actual

/-- The genuine positive-parameter prefix and actual local circle give unit weighted norm at every time. -/
theorem basedMap_norm (positive : 0 < determinant) (reading : Word.Path bank) (index : Word.Path.Index bank)
    (source : AngularSource (reading.entry index) factory) (saved : Preparation source) (localMap : RationalMap)
    (localOriginal : localMap = (prepared source saved).rationalMap 0) (position : Point Rational) :
    (⟨((basedMap reading index localMap).eval position).x,
      ((basedMap reading index localMap).eval position).y⟩ : Pair Rational determinant).norm = 1 := by
  rewrite [basedMap_eval positive reading index source saved localMap localOriginal position,
    Pair.norm_mul, reading.quadratic_rotationPrefix_norm positive]
  have unit := Circle.quadratic_point_norm positive ((-source.frozen * source.width / 2) * position.x)
  rewrite [← point_circle source saved position.x positive] at unit
  exact (show (1 : Rational) * _ = _ by ring1).trans unit

/-- The original displayed quadratic coordinate action retains the product of both input denominators. -/
private theorem coordinate_denominator (localMap : RationalMap) (action : Pair Rational determinant)
    (position : Point Rational) (axis : Fin 2) :
    (Point.environment (frameCoordinates (RationalFunction.constant 1) localMap action) axis).denominator.eval
      (Point.environment position) =
        localMap.x.denominator.eval (Point.environment position) *
          localMap.y.denominator.eval (Point.environment position) := by
  have axes : ∀ value : Fin 2, value = 0 ∨ value = 1 := by decide
  rcases axes axis with rfl | rfl
  all_goals
    change (Sparse.mul (Sparse.constant 1)
      (Sparse.mul (Sparse.mul localMap.x.denominator (Sparse.constant 1))
        (Sparse.mul localMap.y.denominator (Sparse.constant 1)))).eval (Point.environment position) = _
    rewrite [Sparse.eval_mul, Sparse.eval_mul, Sparse.eval_mul, Sparse.eval_mul,
      Sparse.eval_constant]
    ring1

/-- Each actual based coordinate retains the square of the original unit denominator quadrance. -/
theorem basedMap_denominator (reading : Word.Path bank) (index : Word.Path.Index bank)
    (source : AngularSource (reading.entry index) factory) (saved : Preparation source) (localMap : RationalMap)
    (localOriginal : localMap = (prepared source saved).rationalMap 0) (position : Point Rational) (axis : Fin 2) :
    (Point.environment (basedMap reading index localMap) axis).denominator.eval (Point.environment position) =
      ((curve source saved).denominatorAt position.x).normSq ^ 2 := by
  have first := (prepared source saved).rationalMap_denominator 0 position 0
  have second := (prepared source saved).rationalMap_denominator 0 position 1
  rewrite [← localOriginal] at first second
  simp only [Point.environment_zero, Point.environment_one] at first second
  rewrite [basedMap, coordinate_denominator]
  change localMap.x.denominator.eval (Point.environment position) = _ at first
  change localMap.y.denominator.eval (Point.environment position) = _ at second
  rewrite [first, second]
  ring1

namespace Based

variable (reading : Word.Path bank) (index : Word.Path.Index bank)
  (source : AngularSource (reading.entry index) factory) (unit : Traversal.Preparation source)

set_option genInjectivity false in
/-- Retained local map, based map, horizontal restriction, differential and turning preparation data. -/
structure PreparationData where
  /-- The same once-converted original local unit-traversal map. -/
  localMap : RationalMap
  /-- The same actual based map without another prefix action. -/
  rationalMap : RationalMap
  /-- The original horizontal curve restriction of this same based map. -/
  horizontal : RationalMap.Horizontal rationalMap 0
  /-- The based curve's original formal quotient Differential. -/
  data : horizontal.curve.Differential
  /-- The same based turning preparation without another cleared-table construction. -/
  prepared : Turning.Prepared horizontal.curve 0 1

set_option genInjectivity false in
/-- Exact factory equations certifying all five retained based-traversal caches. -/
structure PreparationLaws (values : PreparationData) : Prop where
  /-- The adopted local map retains the complete original preparation conversion equation. -/
  localMap_eq : values.localMap = (Traversal.prepared source unit).rationalMap 0
  /-- The based map retains the same supplied original prefix and local map. -/
  map_eq : values.rationalMap = basedMap reading index values.localMap
  /-- The horizontal restriction retains its complete original map factory equation. -/
  horizontal_eq : values.horizontal = RationalMap.Horizontal.ofMap values.rationalMap 0
  /-- The saved original quotient Differential retains its full based-curve constructor equation. -/
  data_eq : values.data = RationalCurve.Differential.ofCurve values.horizontal.curve
  /-- The based preparation consumes the same retained original quotient Differential. -/
  prepared_eq : values.prepared = Turning.Prepared.ofDifferential values.data 0 1

set_option genInjectivity false in
/-- Retain the based map conversion, horizontal curve, formal Differential and preparation exactly once.

The local map is converted from the supplied original unit preparation.
The five values have distinct construction boundaries and complete factory
equations; the original local curve, source programme and bank stay indices.
-/
structure Preparation where
  /-- The five retained based-traversal cache values. -/
  values : PreparationData
  /-- The exact original factory equations for the retained values. -/
  laws : PreparationLaws reading index source unit values

/-- Adopt every supplied based-traversal cache through its exact original factory equation. -/
@[expose] def ofCaches (localMap : RationalMap)
    (localOriginal : localMap = (Traversal.prepared source unit).rationalMap 0) (based : RationalMap)
    (basedOriginal : based = basedMap reading index localMap) (horizontal : RationalMap.Horizontal based 0)
    (horizontalOriginal : horizontal = RationalMap.Horizontal.ofMap based 0) (data : horizontal.curve.Differential)
    (dataOriginal : data = RationalCurve.Differential.ofCurve horizontal.curve)
    (prepared : Turning.Prepared horizontal.curve 0 1)
    (preparedOriginal : prepared = Turning.Prepared.ofDifferential data 0 1) :
    Preparation reading index source unit :=
  ⟨⟨localMap, based, horizontal, data, prepared⟩,
    ⟨localOriginal, basedOriginal, horizontalOriginal, dataOriginal, preparedOriginal⟩⟩

/-- Construct only the missing based traversal stages from the supplied original unit preparation and prefix. -/
def prepare : Preparation reading index source unit :=
  let localMap := (Traversal.prepared source unit).rationalMap 0
  let based := basedMap reading index localMap
  let horizontal := RationalMap.Horizontal.ofMap based 0
  let data := RationalCurve.Differential.ofCurve horizontal.curve
  let prepared := Turning.Prepared.ofDifferential data 0 1
  ofCaches reading index source unit localMap rfl based rfl horizontal rfl data rfl prepared rfl

variable {reading index source unit}

namespace Preparation

/-- Read the same once-converted original local unit-traversal map. -/
abbrev localMap (saved : Preparation reading index source unit) : RationalMap := saved.values.localMap

/-- Read the same actual based map without another prefix action. -/
abbrev rationalMap (saved : Preparation reading index source unit) : RationalMap := saved.values.rationalMap

/-- Read the original horizontal curve restriction of this same based map. -/
abbrev horizontal (saved : Preparation reading index source unit) :
    RationalMap.Horizontal saved.rationalMap 0 :=
  saved.values.horizontal

/-- Read the based curve's original formal quotient Differential. -/
abbrev data (saved : Preparation reading index source unit) : saved.horizontal.curve.Differential :=
  saved.values.data

/-- Read the same based turning preparation without another cleared-table construction. -/
abbrev prepared (saved : Preparation reading index source unit) :
    Turning.Prepared saved.horizontal.curve 0 1 :=
  saved.values.prepared

/-- The adopted local map retains the complete original preparation conversion equation. -/
theorem localMap_original (saved : Preparation reading index source unit) :
    saved.localMap = (Traversal.prepared source unit).rationalMap 0 := saved.laws.localMap_eq

/-- The based map retains the same supplied original prefix and local map. -/
theorem map_original (saved : Preparation reading index source unit) :
    saved.rationalMap = basedMap reading index saved.localMap := saved.laws.map_eq

/-- The horizontal restriction retains its complete original map factory equation. -/
theorem horizontal_original (saved : Preparation reading index source unit) :
    saved.horizontal = RationalMap.Horizontal.ofMap saved.rationalMap 0 := saved.laws.horizontal_eq

/-- The saved original quotient Differential retains its full based-curve constructor equation. -/
theorem data_original (saved : Preparation reading index source unit) :
    saved.data = RationalCurve.Differential.ofCurve saved.horizontal.curve := saved.laws.data_eq

/-- The based preparation consumes the same retained original quotient Differential. -/
theorem prepared_original (saved : Preparation reading index source unit) :
    saved.prepared = Turning.Prepared.ofDifferential saved.data 0 1 := saved.laws.prepared_eq

end Preparation

/-- Read the same once-converted original local unit-traversal map. -/
@[expose] def localMap (saved : Preparation reading index source unit) : RationalMap := saved.localMap

/-- Read the same actual based map without another prefix action. -/
@[expose] def rationalMap (saved : Preparation reading index source unit) : RationalMap := saved.rationalMap

/-- Read the original horizontal curve restriction of this same based map. -/
@[expose] def horizontal (saved : Preparation reading index source unit) :
    RationalMap.Horizontal (rationalMap saved) 0 :=
  saved.horizontal

/-- Read the same original based rational curve. -/
@[expose] def curve (saved : Preparation reading index source unit) : RationalCurve := (horizontal saved).curve

/-- Read the based curve's original formal quotient Differential. -/
@[expose] def data (saved : Preparation reading index source unit) : (curve saved).Differential := saved.data

/-- Read the same based turning preparation without another cleared-table construction. -/
@[expose] def prepared (saved : Preparation reading index source unit) : Turning.Prepared (curve saved) 0 1 :=
  saved.prepared

/-- The adopted local map retains the complete original preparation conversion equation. -/
theorem localMap_original (saved : Preparation reading index source unit) :
    (localMap saved) = (Traversal.prepared source unit).rationalMap 0 := saved.localMap_original

/-- The based map retains the same supplied original prefix and local map. -/
theorem map_original (saved : Preparation reading index source unit) :
    (rationalMap saved) = basedMap reading index (localMap saved) := saved.map_original

/-- The horizontal restriction retains its complete original map factory equation. -/
theorem horizontal_original (saved : Preparation reading index source unit) :
    (horizontal saved) = RationalMap.Horizontal.ofMap (rationalMap saved) 0 := saved.horizontal_original

/-- The saved original quotient Differential retains its full based-curve constructor equation. -/
theorem data_original (saved : Preparation reading index source unit) :
    (data saved) = RationalCurve.Differential.ofCurve (curve saved) := saved.data_original

/-- The based preparation consumes the same retained original quotient Differential. -/
theorem prepared_original (saved : Preparation reading index source unit) :
    (prepared saved) = Turning.Prepared.ofDifferential (data saved) 0 1 := saved.prepared_original

/-- The complete original based-preparation constructor equation. -/
private theorem prepare_original_proof : prepare reading index source unit =
    let localMap := (Traversal.prepared source unit).rationalMap 0
    let based := basedMap reading index localMap
    let horizontal := RationalMap.Horizontal.ofMap based 0
    let data := RationalCurve.Differential.ofCurve horizontal.curve
    let prepared := Turning.Prepared.ofDifferential data 0 1
    (⟨⟨localMap, based, horizontal, data, prepared⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩ :
      Preparation reading index source unit) := rfl

/-- The complete based preparation retains every original construction stage on all inputs. -/
theorem prepare_original : prepare reading index source unit =
    let localMap := (Traversal.prepared source unit).rationalMap 0
    let based := basedMap reading index localMap
    let horizontal := RationalMap.Horizontal.ofMap based 0
    let data := RationalCurve.Differential.ofCurve horizontal.curve
    let prepared := Turning.Prepared.ofDifferential data 0 1
    (⟨⟨localMap, based, horizontal, data, prepared⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩ :
      Preparation reading index source unit) := prepare_original_proof

/-- Positive quadratic parameter supplies the SAME adopted based map with its whole rational domain. -/
theorem map_defined (saved : Preparation reading index source unit) (positive : 0 < determinant)
    (position : Point Rational) : (rationalMap saved).Defined position := by
  rewrite [(map_original saved)]
  exact basedMap_defined positive reading index source unit (localMap saved) (localMap_original saved) position

/-- The original horizontal restriction is defined throughout the actual rational time line. -/
theorem defined (saved : Preparation reading index source unit) (positive : 0 < determinant) (time : Rational) :
    (curve saved).denominatorAt time ≠ 0 :=
  (horizontal saved).defined time ((map_defined saved) positive ⟨time, 0⟩)

/-- The retained based curve is the original prefix times the same supplied unit Cayley traversal. -/
theorem point (saved : Preparation reading index source unit) (positive : 0 < determinant) (time : Rational) :
    (⟨((curve saved).point time).re, ((curve saved).point time).im⟩ : Pair Rational determinant) =
      (⟨(reading.rotationPrefix index.val index.isLt.le).re,
        (reading.rotationPrefix index.val index.isLt.le).im⟩ : Pair Rational determinant) *
          ⟨((Traversal.curve source unit).point time).re, ((Traversal.curve source unit).point time).im⟩ := by
  dsimp only [curve]
  rewrite [(horizontal saved).point time ((map_defined saved) positive ⟨time, 0⟩), (map_original saved)]
  exact basedMap_eval positive reading index source unit (localMap saved) (localMap_original saved) ⟨time, 0⟩

/-- The based curve starts at its actual stored prefix, independently of the signed physical width. -/
theorem initial (saved : Preparation reading index source unit) (positive : 0 < determinant) :
    (curve saved).point 0 = reading.rotationPrefix index.val index.isLt.le := by
  dsimp only [curve]
  rewrite [(horizontal saved).point 0 ((map_defined saved) positive ⟨0, 0⟩), (map_original saved),
    basedMap_initial positive reading index source unit (localMap saved) (localMap_original saved)]
  rfl

/-- The same actual based curve ends at the next original chronological prefix. -/
theorem terminal (saved : Preparation reading index source unit) (positive : 0 < determinant) :
    (curve saved).point 1 = reading.rotationPrefix (index.val + 1) index.isLt := by
  dsimp only [curve]
  rewrite [(horizontal saved).point 1 ((map_defined saved) positive ⟨1, 0⟩), (map_original saved),
    basedMap_terminal positive reading index source unit (localMap saved) (localMap_original saved)]
  rfl

/-- Every based point has the unit weighted norm of its actual original Pair-D word. -/
theorem norm (saved : Preparation reading index source unit) (positive : 0 < determinant) (time : Rational) :
    (⟨((curve saved).point time).re, ((curve saved).point time).im⟩ : Pair Rational determinant).norm = 1 := by
  dsimp only [curve]
  rewrite [(horizontal saved).point time ((map_defined saved) positive ⟨time, 0⟩), (map_original saved)]
  exact basedMap_norm positive reading index source unit (localMap saved) (localMap_original saved) ⟨time, 0⟩

/-- The same retained horizontal denominator reads the fourth power of the original unit denominator quadrance. -/
theorem denominator (saved : Preparation reading index source unit) (time : Rational) :
    (curve saved).denominatorAt time =
      (⟨((Traversal.curve source unit).denominatorAt time).normSq ^ 4, 0⟩ : Canonical) := by
  dsimp only [curve]
  rewrite [(horizontal saved).denominator_coordinates, (map_original saved)]
  have first := basedMap_denominator reading index source unit (localMap saved) (localMap_original saved) ⟨time, 0⟩ 0
  have second := basedMap_denominator reading index source unit (localMap saved) (localMap_original saved) ⟨time, 0⟩ 1
  change ((basedMap reading index (localMap saved)).x.denominator.eval _) = _ at first
  change ((basedMap reading index (localMap saved)).y.denominator.eval _) = _ at second
  rewrite [first, second]
  apply Gaussian.Basic.ext
  · dsimp only
    ring1
  · rfl

/-- The actual retained denominator has the executable uniform quadrance floor one. -/
theorem denominator_lower (saved : Preparation reading index source unit) (positive : 0 < determinant)
    (time : Rational) : 1 ≤ ((curve saved).denominatorAt time).normSq := by
  have lower := Traversal.denominator_lower source unit positive time
  have powered := Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 1) lower 8
  rewrite [(denominator saved)]
  change 1 ≤ _ ^ 4 * _ ^ 4 + 0 * 0
  exact (show (1 : Rational) = 1 ^ 8 by decide).trans_le (powered.trans_eq (by ring1))

/-- The retained preparation stores the SAME formal quotient Differential used by its based-curve jets. -/
theorem differential_original (saved : Preparation reading index source unit) :
    (prepared saved).differential = data saved :=
  (congrArg Turning.Prepared.differential (prepared_original saved)).trans
    (Turning.Prepared.ofDifferential_differential _ _ _)

/-- Both actual Jacobian banks derive the true first jet of the same retained based rational curve.

The source Jacobian reads the supplied unit Differential. The target
horizontal quotient rule reads its own retained Differential; the product
rule then supplies the prefix action without differentiating point equality.
-/
theorem tangent (saved : Preparation reading index source unit) (positive : 0 < determinant)
    (localExpressions : RationalMap.Expressions (localMap saved))
    (expressions : RationalMap.Expressions (rationalMap saved)) (time : Rational) :
    (⟨((data saved).tangent time).re, ((data saved).tangent time).im⟩ : Pair Rational determinant) =
      (⟨(reading.rotationPrefix index.val index.isLt.le).re,
        (reading.rotationPrefix index.val index.isLt.le).im⟩ : Pair Rational determinant) *
          ⟨((Traversal.data source unit).tangent time).re, ((Traversal.data source unit).tangent time).im⟩ := by
  have actual := basedMap_derivative positive reading index source unit (localMap saved)
    (localMap_original saved) localExpressions (expressions.cast (map_original saved)) ⟨time, 0⟩ ⟨1, 0⟩
  have localRate := localMap_tangent positive reading index source unit (localMap saved)
    (localMap_original saved) localExpressions ⟨time, 0⟩ ⟨1, 0⟩
  dsimp only at actual
  rewrite [RationalMap.Expressions.cast_jacobian, localRate] at actual
  have target := (horizontal saved).tangent (data saved) expressions time (map_defined saved positive ⟨time, 0⟩)
  have targetRate : transform (Matrix.RationalFunctions.eval
      (Point.environment (⟨time, 0⟩ : Point Rational)) expressions.jacobian) ⟨1, 0⟩ =
        (⟨((data saved).tangent time).re, ((data saved).tangent time).im⟩ : Point Rational) := by
    rewrite [expressions.jacobian_eq]
    apply Point.ext
    · dsimp only [Matrix.RationalFunctions.eval, Matrix.map, transform]
      exact (show _ = ((expressions.first.get 0).get 0).eval
        (Point.environment (⟨time, 0⟩ : Point Rational)) by ring1).trans (congrArg Canonical.re target).symm
    · dsimp only [Matrix.RationalFunctions.eval, Matrix.map, transform]
      exact (show _ = ((expressions.first.get 0).get 1).eval
        (Point.environment (⟨time, 0⟩ : Point Rational)) by ring1).trans (congrArg Canonical.im target).symm
  rewrite [targetRate] at actual
  exact actual.trans (by
    apply Pair.ext <;> dsimp only [Pair.mul_re, Pair.mul_im] <;> ring1)

/-- Unit weighted norm excludes zero by direct scalar evaluation. -/
private theorem unit_nonzero (value : Pair Rational determinant) (unit : value.norm = 1) : value ≠ 0 := by
  intro zero
  have impossible : (1 : Rational) = 0 := unit.symm.trans ((congrArg Pair.norm zero).trans (by
    change (0 : Rational) * 0 + determinant * 0 * 0 = 0
    ring1))
  exact (by decide : ¬ (1 : Rational) = 0) impossible

/-- The based and original unit preparations have the SAME turning coefficient from their retained first jets. -/
theorem turningCoefficient (saved : Preparation reading index source unit) (positive : 0 < determinant)
    (localExpressions : RationalMap.Expressions (localMap saved))
    (expressions : RationalMap.Expressions (rationalMap saved)) (time : Rational) :
    (prepared saved).turningCoefficient determinant time =
      (Traversal.prepared source unit).turningCoefficient determinant time := by
  rewrite [(prepared saved).turningCoefficient_unit, (Traversal.prepared source unit).turningCoefficient_unit]
  apply congrArg (fun scalar : Rational => (⟨scalar, 0⟩ : Canonical))
  have position := point saved positive time
  change (prepared saved).position determinant time = _ at position
  have velocity : (prepared saved).tangent determinant time =
      (⟨(reading.rotationPrefix index.val index.isLt.le).re,
        (reading.rotationPrefix index.val index.isLt.le).im⟩ : Pair Rational determinant) *
          (Traversal.prepared source unit).tangent determinant time := by
    dsimp only [Turning.Prepared.tangent]
    rewrite [differential_original, Traversal.differential_original]
    exact tangent saved positive localExpressions expressions time
  have localUnit := Circle.quadratic_point_norm positive ((-source.frozen * source.width / 2) * time)
  rewrite [← Traversal.point_circle source unit time positive] at localUnit
  have nonzero := unit_nonzero
    ((Traversal.prepared source unit).position determinant time) localUnit
  rewrite [position, velocity]
  exact Turn.Differential.multiply positive _ _ _
    (unit_nonzero _ (reading.quadratic_rotationPrefix_norm positive _ _)) nonzero

/-- The SAME original source programme admits the negative cumulative traversal coefficient.

The original signed Cayley admission is transported by the constant-prefix
first-jet identity. No source, geometric observation, period reading or
programme output is recomputed or equated by a winding argument.
-/
theorem admitted (saved : Preparation reading index source unit) (positive : 0 < determinant)
    (localExpressions : RationalMap.Expressions (localMap saved))
    (expressions : RationalMap.Expressions (rationalMap saved))
    (circle : (Circle.quadratic determinant).Differential)
    (expressionOriginal : source.expression = Step.Angular.Quadratic.expression determinant source.frozen source.width)
    (programOriginal : source.program = Step.Angular.Quadratic.ofExpression determinant positive
      source.frozen source.width source.expression expressionOriginal) :
    source.program.Admits (fun time => -(prepared saved).turningCoefficient determinant time) := by
  apply (Traversal.admitted source unit positive circle expressionOriginal programOriginal).congr
  intro time _ _
  exact congrArg Neg.neg (turningCoefficient saved positive localExpressions expressions time).symm

/-- The actual based point has its positive Euclidean clearance derived from the same unit weighted norm. -/
theorem point_lower (saved : Preparation reading index source unit) (positive : 0 < determinant) (time : Rational) :
    1 / (1 + determinant) ≤ ((curve saved).point time).normSq := by
  have actual := norm saved positive time
  change ((curve saved).point time).re * ((curve saved).point time).re +
    determinant * ((curve saved).point time).im * ((curve saved).point time).im = 1 at actual
  exact (euclidean_lower determinant positive _ _ actual).trans_eq (by
    change _ = _ * _ + _ * _
    ring1)

/-- The original based preparation retains its genuine proper unit interval for every signed physical width. -/
theorem proper (saved : Preparation reading index source unit) :
    (prepared saved).edge.start < (prepared saved).edge.stop :=
  ((prepared saved).edge_start.trans_lt (by decide : (0 : Rational) < 1)).trans_eq (prepared saved).edge_stop.symm

/-- The actual based clearance consumes its retained preparation and derived denominator and point floors. -/
def clearance (saved : Preparation reading index source unit) (positive : 0 < determinant) :
    Purelib.Polynomial.Clearance.Pair.Basic.Certificate (prepared saved).edge.realPart
      (prepared saved).edge.imagPart
      ⟨(prepared saved).edge.start, (prepared saved).edge.stop, (proper saved).le⟩ :=
  (prepared saved).clearance _ 1 (1 / (1 + determinant)) (by decide)
    (Field.div_pos_direct (by decide)
      (Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide) positive.le))
    (fun time _ => defined saved positive time)
    (fun time _ => denominator_lower saved positive time)
    (fun time _ => point_lower saved positive time)

set_option genInjectivity false in
/-- Retain the same based preparation, actual clearance and independently completed scan once.

This scanner belongs to the cumulative based path. Its original local unit
scanner remains a separate operand; no source programme, observation or
endpoint-period controller is run by this construction.
-/
structure Scan (positive : 0 < determinant) : Type where
  /-- The same retained cumulative traversal preparation. -/
  preparation : Preparation reading index source unit
  /-- The same original based clearance certificate. -/
  certificate : Purelib.Polynomial.Clearance.Pair.Basic.Certificate (prepared preparation).edge.realPart
    (prepared preparation).edge.imagPart
    ⟨(prepared preparation).edge.start, (prepared preparation).edge.stop, (proper preparation).le⟩
  /-- Every supplied based scan retains its exact original clearance constructor equation. -/
  certificate_eq : certificate = clearance preparation positive
  /-- The independently retained cumulative scan with its actual endpoint factors and cut conventions. -/
  result : Comparison (prepared preparation).edge determinant
  /-- The cumulative scanner retains the SAME actual based preparation and clearance without replay. -/
  result_eq : result = Comparison.scan (prepared preparation).edge positive (proper preparation) certificate

/-- Construct the genuinely missing cumulative traversal caches and scan from the original supplied unit preparation. -/
def scan (positive : 0 < determinant) : Scan (reading := reading) (index := index) (source := source) (unit := unit)
    positive :=
  let saved := prepare reading index source unit
  let floor := clearance saved positive
  let compared := Comparison.scan (prepared saved).edge
    positive (proper saved) floor
  ⟨saved, floor, rfl, compared, rfl⟩

/-- The complete original based-scan construction equation. -/
private theorem scan_original_proof (positive : 0 < determinant) :
    scan (reading := reading) (index := index) (source := source) (unit := unit) positive =
      let saved := prepare reading index source unit
      let floor := clearance saved positive
      let compared := Comparison.scan (prepared saved).edge
        positive (proper saved) floor
      (⟨saved, floor, rfl, compared, rfl⟩ :
        Scan (reading := reading) (index := index) (source := source) (unit := unit) positive) := rfl

/-- The cumulative constructor retains its SAME once-built preparation, clearance and completed independent scanner. -/
theorem scan_original (positive : 0 < determinant) :
    scan (reading := reading) (index := index) (source := source) (unit := unit) positive =
      let saved := prepare reading index source unit
      let floor := clearance saved positive
      let compared := Comparison.scan (prepared saved).edge
        positive (proper saved) floor
      (⟨saved, floor, rfl, compared, rfl⟩ :
        Scan (reading := reading) (index := index) (source := source) (unit := unit) positive) :=
  scan_original_proof positive

/-- Read the same retained cumulative traversal preparation, without a second map or curve conversion. -/
@[expose] def scanPreparation {positive : 0 < determinant}
    (saved : Scan (reading := reading) (index := index) (source := source) (unit := unit) positive) :
    Preparation reading index source unit := saved.preparation

/-- Read the same original based clearance certificate. -/
@[expose] def scanClearance {positive : 0 < determinant}
    (saved : Scan (reading := reading) (index := index) (source := source) (unit := unit) positive) :=
  saved.certificate

/-- Read the independently retained cumulative scan with its actual endpoint factors and cut conventions. -/
@[expose] def comparison {positive : 0 < determinant}
    (saved : Scan (reading := reading) (index := index) (source := source) (unit := unit) positive) := saved.result

/-- Every supplied based scan retains its exact original clearance constructor equation. -/
theorem scanClearance_original {positive : 0 < determinant}
    (saved : Scan (reading := reading) (index := index) (source := source) (unit := unit) positive) :
    scanClearance saved = clearance saved.preparation positive := saved.certificate_eq

/-- The cumulative scanner retains the SAME actual based preparation and clearance without replay. -/
theorem comparison_original {positive : 0 < determinant}
    (saved : Scan (reading := reading) (index := index) (source := source) (unit := unit) positive) :
    comparison saved = Comparison.scan (prepared saved.preparation).edge
      positive (proper saved.preparation) (scanClearance saved) := saved.result_eq

/-- The actual cumulative scanner has genuine unit endpoints independently of the original physical width sign. -/
theorem comparison_unit {positive : 0 < determinant}
    (saved : Scan (reading := reading) (index := index) (source := source) (unit := unit) positive) :
    (comparison saved).interval.lower = 0 ∧ (comparison saved).interval.upper = 1 :=
  ⟨(comparison saved).start_eq.trans (prepared saved.preparation).edge_start,
    (comparison saved).stop_eq.trans (prepared saved.preparation).edge_stop⟩

section EndpointDirections

variable {positive : 0 < determinant}

/-- The cumulative scanner's actual initial direction is the normalized original stored prefix. -/
theorem initial_direction
    (saved : Scan (reading := reading) (index := index) (source := source) (unit := unit) positive) :
    (comparison saved).traversal.initial.direction.value = Turn.Direction.normalizedPair
      (⟨(reading.rotationPrefix index.val index.isLt.le).re,
        (reading.rotationPrefix index.val index.isLt.le).im⟩ : Pair Rational determinant) := by
  have actual := (prepared saved.preparation).normalized_sample determinant (comparison saved).interval.lower
    (comparison saved).traversal.initial (defined saved.preparation positive _)
  have original := congrArg Turn.Direction.value (comparison saved).traversal.initial.direction_eq
  apply original.symm.trans
  apply actual.trans
  apply congrArg Turn.Direction.normalizedPair
  dsimp only [Turning.Prepared.position]
  rewrite [(comparison_unit saved).1, initial saved.preparation positive]
  rfl

/-- The cumulative scanner's actual terminal direction is the normalized next chronological prefix. -/
theorem terminal_direction
    (saved : Scan (reading := reading) (index := index) (source := source) (unit := unit) positive) :
    (comparison saved).traversal.terminal.direction.value = Turn.Direction.normalizedPair
      (⟨(reading.rotationPrefix (index.val + 1) index.isLt).re,
        (reading.rotationPrefix (index.val + 1) index.isLt).im⟩ : Pair Rational determinant) := by
  have actual := (prepared saved.preparation).normalized_sample determinant (comparison saved).interval.upper
    (comparison saved).traversal.terminal (defined saved.preparation positive _)
  have original := congrArg Turn.Direction.value (comparison saved).traversal.terminal.direction_eq
  apply original.symm.trans
  apply actual.trans
  apply congrArg Turn.Direction.normalizedPair
  dsimp only [Turning.Prepared.position]
  rewrite [(comparison_unit saved).2, terminal saved.preparation positive]
  rfl

end EndpointDirections

end Based

end Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Entry.AngularSource.Traversal

end
