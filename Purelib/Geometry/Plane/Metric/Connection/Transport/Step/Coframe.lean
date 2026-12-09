module

public import Purelib.Geometry.Plane.Metric.Connection.Transport.Step
import Purelib.Data.Rat.Fraction.Compatibility
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
import Purelib.RationalFunctions.Multivariate.Composition
import Purelib.RationalFunctions.Multivariate.Restriction
import Purelib.RationalFunctions.Curve.Turning.Map.Differential
import Purelib.RationalFunctions.Ascending.Rational.Basic
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-!
# Coframe transport steps for general scaled metric fields

Composes the genuine inverse coframe along a physical base map and extracts
frozen-connection coframe transport steps and physical-frame bounds.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Transport.Step.Coframe

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate.RationalFunction
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.Geometry.Plane.Point.RationalMap.Horizontal (ExpressionTables)
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data renaming Vector → VectorData
open Field.DeterminantFactor (Factorization frameExpressions inverseFrameExpressions)

/-- Compose the same genuine inverse coframe with an independently retained physical base map. -/
@[expose] def inverseAlong (metric : Field) (density : RationalFunction 2) (base : RationalMap) :
    Matrix (RationalFunction 2) :=
  Matrix.map (fun coefficient => coefficient.compose (environment base)) (inverseFrameExpressions metric density)

set_option genInjectivity false in
/-- The original inverse coframe coefficients with their restricted derivative tables.

Each table belongs to the corresponding coefficient of the inverse coframe
composed with the same base map.
-/
structure InverseAlongTables (metric : Field) (density : RationalFunction 2) (base : RationalMap)
    (ordinate : Rational) where
  /-- The restricted derivative tables of the upper-left composed inverse entry. -/
  a : ExpressionTables ordinate (inverseAlong metric density base).a
  /-- The restricted derivative tables of the upper-right composed inverse entry. -/
  b : ExpressionTables ordinate (inverseAlong metric density base).b
  /-- The restricted derivative tables of the lower-left composed inverse entry. -/
  c : ExpressionTables ordinate (inverseAlong metric density base).c
  /-- The restricted derivative tables of the lower-right composed inverse entry. -/
  d : ExpressionTables ordinate (inverseAlong metric density base).d

/-- Compose the original inverse-coframe expressions with the supplied base differential tables.

The four coefficients share the two original coordinate tables extracted from
the supplied horizontal differential. Their derivatives are assembled by the
literal composition operations, without differentiating the completed inverse.
-/
@[expose] def inverseAlongTables (metric : Field) (density : RationalFunction 2) {base : RationalMap}
    {ordinate : Rational} (horizontal : RationalMap.Horizontal base ordinate)
    (differential : horizontal.Differential) : InverseAlongTables metric density base ordinate :=
  let coordinates := RationalMap.Horizontal.coordinateTables horizontal differential
  let tables : ∀ index, ExpressionTables ordinate (environment base index) :=
    Fin.cases coordinates.1 (fun _ => coordinates.2)
  let inverse := inverseFrameExpressions metric density
  ⟨ExpressionTables.compose inverse.a (environment base) tables,
    ExpressionTables.compose inverse.b (environment base) tables,
    ExpressionTables.compose inverse.c (environment base) tables,
    ExpressionTables.compose inverse.d (environment base) tables⟩

/-- A true inverse product jet is preserved by the same supplied directional contraction. -/
private theorem directional_product (matrix inverse first last inverseFirst inverseLast : Matrix Rational)
    (velocity : Point Rational)
    (firstZero : Matrix.add (Matrix.mul first inverse) (Matrix.mul matrix inverseFirst) = ⟨0, 0, 0, 0⟩)
    (lastZero : Matrix.add (Matrix.mul last inverse) (Matrix.mul matrix inverseLast) = ⟨0, 0, 0, 0⟩) :
    Matrix.add
      (Matrix.mul (Matrix.add (Matrix.scalarScale velocity.x first) (Matrix.scalarScale velocity.y last)) inverse)
      (Matrix.mul matrix
        (Matrix.add (Matrix.scalarScale velocity.x inverseFirst) (Matrix.scalarScale velocity.y inverseLast))) =
      ⟨0, 0, 0, 0⟩ := by
  apply Matrix.ext
  all_goals
    first
    | have f := congrArg Matrix.a firstZero; have l := congrArg Matrix.a lastZero
      change _ = 0
      calc
        _ = velocity.x * (Matrix.add (Matrix.mul first inverse) (Matrix.mul matrix inverseFirst)).a +
          velocity.y * (Matrix.add (Matrix.mul last inverse) (Matrix.mul matrix inverseLast)).a := by
            dsimp only [Matrix.add, Matrix.mul, Matrix.scalarScale]; ring1
        _ = 0 := by rewrite [f, l]; ring1
    | have f := congrArg Matrix.b firstZero; have l := congrArg Matrix.b lastZero
      change _ = 0
      calc
        _ = velocity.x * (Matrix.add (Matrix.mul first inverse) (Matrix.mul matrix inverseFirst)).b +
          velocity.y * (Matrix.add (Matrix.mul last inverse) (Matrix.mul matrix inverseLast)).b := by
            dsimp only [Matrix.add, Matrix.mul, Matrix.scalarScale]; ring1
        _ = 0 := by rewrite [f, l]; ring1
    | have f := congrArg Matrix.c firstZero; have l := congrArg Matrix.c lastZero
      change _ = 0
      calc
        _ = velocity.x * (Matrix.add (Matrix.mul first inverse) (Matrix.mul matrix inverseFirst)).c +
          velocity.y * (Matrix.add (Matrix.mul last inverse) (Matrix.mul matrix inverseLast)).c := by
            dsimp only [Matrix.add, Matrix.mul, Matrix.scalarScale]; ring1
        _ = 0 := by rewrite [f, l]; ring1
    | have f := congrArg Matrix.d firstZero; have l := congrArg Matrix.d lastZero
      change _ = 0
      calc
        _ = velocity.x * (Matrix.add (Matrix.mul first inverse) (Matrix.mul matrix inverseFirst)).d +
          velocity.y * (Matrix.add (Matrix.mul last inverse) (Matrix.mul matrix inverseLast)).d := by
            dsimp only [Matrix.add, Matrix.mul, Matrix.scalarScale]; ring1
        _ = 0 := by rewrite [f, l]; ring1

/-- The original inverse product and its actual first jet recover an arbitrary independent coordinate derivative. -/
private theorem inverse_action_jet (matrix inverse rate inverseRate : Matrix Rational)
    (product : Matrix.mul matrix inverse = Matrix.identity)
    (jet : Matrix.add (Matrix.mul rate inverse) (Matrix.mul matrix inverseRate) = ⟨0, 0, 0, 0⟩)
    (value derivative : Point Rational) :
    let position := transform inverse value
    let first := transform inverseRate value
    let last := transform inverse derivative
    transform matrix (⟨first.x + last.x, first.y + last.y⟩ : Point Rational) =
      ⟨derivative.x - (transform rate position).x, derivative.y - (transform rate position).y⟩ := by
  dsimp only
  have combined :
      (⟨(transform matrix
          ⟨(transform inverseRate value).x + (transform inverse derivative).x,
            (transform inverseRate value).y + (transform inverse derivative).y⟩).x +
          (transform rate (transform inverse value)).x,
        (transform matrix
          ⟨(transform inverseRate value).x + (transform inverse derivative).x,
            (transform inverseRate value).y + (transform inverse derivative).y⟩).y +
          (transform rate (transform inverse value)).y⟩ : Point Rational) =
      let first := transform (Matrix.add (Matrix.mul rate inverse) (Matrix.mul matrix inverseRate)) value
      let last := transform (Matrix.mul matrix inverse) derivative
      ⟨first.x + last.x, first.y + last.y⟩ := by
    apply Point.ext <;> dsimp only [transform, Matrix.add, Matrix.mul] <;> ring1
  rewrite [jet, product] at combined
  have real := congrArg Point.x combined
  have imaginary := congrArg Point.y combined
  apply Point.ext
  · change _ + _ = _ at real
    change _ = _ - _
    calc
      _ = _ + (transform rate (transform inverse value)).x -
          (transform rate (transform inverse value)).x := by ring1
      _ = derivative.x - (transform rate (transform inverse value)).x := by
        rewrite [real]
        dsimp only [transform, Matrix.identity]
        ring1
  · change _ + _ = _ at imaginary
    change _ = _ - _
    calc
      _ = _ + (transform rate (transform inverse value)).y -
          (transform rate (transform inverse value)).y := by ring1
      _ = derivative.y - (transform rate (transform inverse value)).y := by
        rewrite [imaginary]
        dsimp only [transform, Matrix.identity]
        ring1

/-- The genuine composed inverse coframe and actual matrix action have the original inverse-field first jet.

The base and coordinate maps are independent retained operands. Their
actual quotient domains and formal partials supply the full composition
and product jets, including zero base positions or velocities. The metric
first bank and determinant identity identify the same original frame
variation; no proposed physical-field derivative or residual is assumed.
-/
theorem inverse_field_jet {metric : Field} {density : RationalFunction 2} {parameter : Rational}
    (factor : Factorization metric parameter density)
    (base coordinates : RationalMap) (input : Point Rational)
    (baseDefined : base.Defined input) (coordinatesDefined : coordinates.Defined input)
    {admitted : metric.Admitted (base.eval input)}
    (data : Field.Differential metric (base.eval input) admitted) (connection : Connection data)
    (parameterMap : Pair.ParameterMap Rational data.form.determinant parameter)
    (frame : Gram.Frame data.form parameterMap (⟨1, 0⟩ : Point Rational))
    (densityOriginal : parameterMap.factor = density.eval (environment (base.eval input)))
    (densityDefined : density.Defined (environment (base.eval input)))
    (retained : Matrix (RationalFunction 2)) (original : retained = inverseAlong metric density base)
    (direction : Fin 2) :
    let physical := RationalMap.matrixAction retained coordinates
    let velocity : Point Rational :=
      ⟨(base.x.derivative direction).eval (environment input), (base.y.derivative direction).eval (environment input)⟩
    let coordinateJet : Point Rational :=
      ⟨(coordinates.x.derivative direction).eval (environment input),
        (coordinates.y.derivative direction).eval (environment input)⟩
    let physicalJet : Point Rational :=
      ⟨(physical.x.derivative direction).eval (environment input),
        (physical.y.derivative direction).eval (environment input)⟩
    let correction := transform (Frame.variation connection frame velocity) (physical.eval input)
    transform frame.map.matrix physicalJet =
      ⟨coordinateJet.x - correction.x, coordinateJet.y - correction.y⟩ := by
  let point := base.eval input
  let velocity : Point Rational :=
    ⟨(base.x.derivative direction).eval (environment input), (base.y.derivative direction).eval (environment input)⟩
  let inverse := Matrix.RationalFunctions.eval (environment point) (inverseFrameExpressions metric density)
  let inverseRate := Matrix.add
    (Matrix.scalarScale velocity.x (Matrix.RationalFunctions.eval (environment point)
      (Matrix.map (RationalFunction.derivative 0) (inverseFrameExpressions metric density))))
    (Matrix.scalarScale velocity.y (Matrix.RationalFunctions.eval (environment point)
      (Matrix.map (RationalFunction.derivative 1) (inverseFrameExpressions metric density))))
  have firstNonzero : metric.xx.eval (environment point) ≠ 0 := admitted.2.1.ne'
  have densityNonzero : density.eval (environment point) ≠ 0 := factor.density_ne_zero point admitted densityDefined
  have inverseDefined := Field.DeterminantFactor.inverseFrameExpressions_defined metric density point
    admitted.1 firstNonzero densityNonzero
  have alongDefined : Matrix.RationalFunctions.Defined retained (environment input) := by
    rewrite [original]
    exact Matrix.RationalFunctions.defined_compose (inverseFrameExpressions metric density)
      (environment base) (environment input) (environment point)
      (base.coordinate_defined input baseDefined)
      (fun index => (base.coordinate_eval input index).symm) inverseDefined
  have alongValue : Matrix.RationalFunctions.eval (environment input) retained = inverse := by
    rewrite [original]
    exact Matrix.RationalFunctions.eval_compose (inverseFrameExpressions metric density)
      (environment base) (environment input) (environment point)
      (base.coordinate_defined input baseDefined)
      (fun index => (base.coordinate_eval input index).symm) inverseDefined
  have alongRate : Matrix.RationalFunctions.eval (environment input)
      (Matrix.map (RationalFunction.derivative direction) retained) = inverseRate := by
    rewrite [original]
    exact Matrix.RationalFunctions.derivative_eval_compose (inverseFrameExpressions metric density)
      (environment base) (environment input) (environment point)
      (base.coordinate_defined input baseDefined)
      (fun index => (base.coordinate_eval input index).symm) inverseDefined direction
  have inverseOriginal : inverse = frame.map.inverse.matrix :=
    Field.DeterminantFactor.inverseFrameExpressions_value data parameterMap frame densityOriginal densityDefined
  have product : Matrix.mul frame.map.matrix inverse = Matrix.identity := by
    rewrite [inverseOriginal]
    exact frame.map.mul_inverse_matrix
  have partial0 := Field.DeterminantFactor.inverseFrameExpressions_partial_product metric density point
    admitted.1 firstNonzero densityDefined densityNonzero 0
  have partial1 := Field.DeterminantFactor.inverseFrameExpressions_partial_product metric density point
    admitted.1 firstNonzero densityDefined densityNonzero 1
  have frameValue : Matrix.RationalFunctions.eval (environment point) (frameExpressions metric density) =
      frame.map.matrix := by
    rewrite [frame.first_axis_matrix, densityOriginal]
    apply Matrix.ext
    · exact (congrArg (fun form : Gram Rational => form.matrix.a) data.form_eq).symm
    · exact (congrArg (fun form : Gram Rational => form.matrix.b) data.form_eq).symm
    · exact RationalFunction.eval_constant _ _
    · rfl
  have rate := Frame.variation_of_expressions factor connection parameterMap frame
    densityOriginal densityDefined velocity
  have productJet := directional_product _ _ _ _ _ _ velocity partial0 partial1
  rewrite [frameValue, rate] at productJet
  have value := RationalMap.matrixAction_eval retained coordinates input alongDefined coordinatesDefined
  have derivative := RationalMap.matrixAction_partial retained coordinates input
    alongDefined coordinatesDefined direction
  rewrite [alongValue] at value
  rewrite [alongValue, alongRate] at derivative
  dsimp only
  rewrite [derivative, value]
  exact inverse_action_jet frame.map.matrix inverse (Frame.variation connection frame velocity) inverseRate
    product productJet (coordinates.eval input)
    ⟨(coordinates.x.derivative direction).eval (environment input),
      (coordinates.y.derivative direction).eval (environment input)⟩

/-- The same retained inverse action is defined and recovers its original coframe-coordinate value. -/
theorem inverse_field_point {metric : Field} {density : RationalFunction 2} {parameter : Rational}
    (base coordinates : RationalMap) (input : Point Rational)
    (baseDefined : base.Defined input) (coordinatesDefined : coordinates.Defined input)
    {admitted : metric.Admitted (base.eval input)}
    (data : Field.Differential metric (base.eval input) admitted)
    (parameterMap : Pair.ParameterMap Rational data.form.determinant parameter)
    (frame : Gram.Frame data.form parameterMap (⟨1, 0⟩ : Point Rational))
    (densityOriginal : parameterMap.factor = density.eval (environment (base.eval input)))
    (densityDefined : density.Defined (environment (base.eval input)))
    (retained : Matrix (RationalFunction 2)) (original : retained = inverseAlong metric density base) :
    (RationalMap.matrixAction retained coordinates).Defined input ∧
      transform frame.map.matrix ((RationalMap.matrixAction retained coordinates).eval input) =
        coordinates.eval input := by
  have densityNonzero : density.eval (environment (base.eval input)) ≠ 0 :=
    densityOriginal ▸ parameterMap.nonzero
  have inverseDefined := Field.DeterminantFactor.inverseFrameExpressions_defined metric density (base.eval input)
    admitted.1 admitted.2.1.ne' densityNonzero
  have alongDefined : Matrix.RationalFunctions.Defined retained (environment input) := by
    rewrite [original]
    exact Matrix.RationalFunctions.defined_compose (inverseFrameExpressions metric density)
      (environment base) (environment input) (environment (base.eval input))
      (base.coordinate_defined input baseDefined) (fun index => (base.coordinate_eval input index).symm) inverseDefined
  refine ⟨RationalMap.matrixAction_defined retained coordinates input alongDefined coordinatesDefined, ?_⟩
  have alongValue : Matrix.RationalFunctions.eval (environment input) retained = frame.map.inverse.matrix := by
    rewrite [original]
    exact (Matrix.RationalFunctions.eval_compose (inverseFrameExpressions metric density)
      (environment base) (environment input) (environment (base.eval input))
      (base.coordinate_defined input baseDefined) (fun index => (base.coordinate_eval input index).symm)
      inverseDefined).trans
        (Field.DeterminantFactor.inverseFrameExpressions_value data parameterMap frame densityOriginal densityDefined)
  rewrite [RationalMap.matrixAction_eval retained coordinates input alongDefined coordinatesDefined, alongValue]
  exact Point.Vector.transform_after_inverse frame.map (coordinates.eval input)

/-- The actual inverse-coframe field has its genuine radial and angular covariant residual.

The physical field is the same retained rational matrix action. Its actual
formal derivative comes from the inverse-field jet, and the original
metric connection supplies both rates. No parallel-field or residual
balance is accepted as an assumption.
-/
theorem inverse_field_residual {metric : Field} {density : RationalFunction 2} {parameter : Rational}
    (factor : Factorization metric parameter density)
    (base coordinates : RationalMap) (input : Point Rational)
    (baseDefined : base.Defined input) (coordinatesDefined : coordinates.Defined input)
    {admitted : metric.Admitted (base.eval input)}
    (data : Field.Differential metric (base.eval input) admitted) (connection : Connection data)
    (parameterMap : Pair.ParameterMap Rational data.form.determinant parameter)
    (frame : Gram.Frame data.form parameterMap (⟨1, 0⟩ : Point Rational))
    (densityOriginal : parameterMap.factor = density.eval (environment (base.eval input)))
    (densityDefined : density.Defined (environment (base.eval input)))
    (retained : Matrix (RationalFunction 2)) (original : retained = inverseAlong metric density base)
    (direction : Fin 2) :
    let physical := RationalMap.matrixAction retained coordinates
    let velocity : Point Rational :=
      ⟨(base.x.derivative direction).eval (environment input), (base.y.derivative direction).eval (environment input)⟩
    let coordinateJet : Point Rational :=
      ⟨(coordinates.x.derivative direction).eval (environment input),
        (coordinates.y.derivative direction).eval (environment input)⟩
    let physicalJet : Point Rational :=
      ⟨(physical.x.derivative direction).eval (environment input),
        (physical.y.derivative direction).eval (environment input)⟩
    let radial := (data.firstVariation velocity).a / (2 * data.form.matrix.a)
    let angular := (frame.map.matrix.d / data.form.matrix.a) * (connection.along velocity).c
    transform frame.map.matrix (connection.covariantDerivative velocity (physical.eval input) physicalJet) =
      ⟨coordinateJet.x - radial * (coordinates.eval input).x - parameter * angular * (coordinates.eval input).y,
        coordinateJet.y - radial * (coordinates.eval input).y + angular * (coordinates.eval input).x⟩ := by
  let physical := RationalMap.matrixAction retained coordinates
  let velocity : Point Rational :=
    ⟨(base.x.derivative direction).eval (environment input), (base.y.derivative direction).eval (environment input)⟩
  let coordinateJet : Point Rational :=
    ⟨(coordinates.x.derivative direction).eval (environment input),
      (coordinates.y.derivative direction).eval (environment input)⟩
  let physicalJet : Point Rational :=
    ⟨(physical.x.derivative direction).eval (environment input),
      (physical.y.derivative direction).eval (environment input)⟩
  have point := (inverse_field_point base coordinates input baseDefined coordinatesDefined
    data parameterMap frame densityOriginal densityDefined retained original).2
  have jet := inverse_field_jet factor base coordinates input baseDefined coordinatesDefined
    data connection parameterMap frame densityOriginal densityDefined retained original direction
  have actual := Frame.covariantDerivative connection parameterMap frame velocity (physical.eval input) physicalJet
  dsimp only at jet actual ⊢
  rewrite [jet, point] at actual
  exact actual.trans (by apply Point.ext <;> dsimp only <;> ring1)

/-- The same fixed coframe vector gives its true quadratic multiplication matrix. -/
private def coordinateMatrix (parameter : Rational) (initial : Point Rational) : Matrix (RationalFunction 2) :=
  Matrix.map RationalFunction.constant ⟨initial.x, -parameter * initial.y, initial.y, initial.x⟩

/-- Materialize the coframe-coordinate field from the same normalizer, rotation and fixed initial vector.

This uses the original matrix-action constructor. The parameter belongs to
the retained quadratic rotation, while the normalizer is its actual saved
rational scalar; neither is replaced by a metric or a phase convention.
-/
def coordinates (parameter : Rational) (normalizer : RationalFunction 2)
    (rotation : RationalMap) (initial : Point Rational) : RationalMap :=
  RationalMap.matrixAction (Matrix.scalarScale normalizer (coordinateMatrix parameter initial)) rotation

/-- Assemble coframe coordinate tables from the saved normalizer and supplied rotation tables.

The scalar table consumes the original `Values.normalizerDifferential`. Both
rows use the supplied rotation expressions and the original fixed vector.
-/
def coordinateTablesOfValues {scale : RationalFunction 2} {base : RationalMap}
    {scalar frozen start : Rational} {rotationFactory : Rational → Rational → RationalCurve}
    {normalizerSource : RationalMap}
    (values : Values scale base scalar frozen start rotationFactory normalizerSource)
    (zero : normalizerSource.y = RationalFunction.constant 0) (parameter : Rational)
    (rotation : RationalMap) (initial : Point Rational)
    (first : ExpressionTables 0 rotation.x)
    (second : ExpressionTables 0 rotation.y) :
    ExpressionTables 0
        (coordinates parameter normalizerSource.x rotation initial).x ×
      ExpressionTables 0
        (coordinates parameter normalizerSource.x rotation initial).y :=
  let normalizer := (values.normalizerTables zero)
  let constant := ExpressionTables.constant 0
  RationalMap.Horizontal.matrixActionTables
    (Matrix.scalarScale normalizerSource.x
      ⟨RationalFunction.constant initial.x, RationalFunction.constant (-parameter * initial.y),
        RationalFunction.constant initial.y, RationalFunction.constant initial.x⟩) rotation 0
    (normalizer.mul (constant initial.x)) (normalizer.mul (constant (-parameter * initial.y)))
    (normalizer.mul (constant initial.y)) (normalizer.mul (constant initial.x)) first second

/-- The first coordinate's numerator derivative uses the saved scalar and supplied rotation tables. -/
theorem coordinateTablesOfValues_first_numerator {scale : RationalFunction 2} {base : RationalMap}
    {scalar frozen start : Rational} {rotationFactory : Rational → Rational → RationalCurve}
    {normalizerSource : RationalMap}
    (values : Values scale base scalar frozen start rotationFactory normalizerSource)
    (zero : normalizerSource.y = RationalFunction.constant 0) (parameter : Rational)
    (rotation : RationalMap) (initial : Point Rational)
    (first : ExpressionTables 0 rotation.x)
    (second : ExpressionTables 0 rotation.y) :
    (coordinateTablesOfValues values zero parameter rotation initial first second).1.numerator.derivative =
      (ExpressionTables.row
        ((values.normalizerTables zero).mul (ExpressionTables.constant 0 (initial.x)))
        ((values.normalizerTables zero).mul (ExpressionTables.constant 0 (-parameter * initial.y)))
        first second).numerator.derivative := (rfl)

/-- The first coordinate's denominator derivative uses the saved scalar and supplied rotation tables. -/
theorem coordinateTablesOfValues_first_denominator {scale : RationalFunction 2} {base : RationalMap}
    {scalar frozen start : Rational} {rotationFactory : Rational → Rational → RationalCurve}
    {normalizerSource : RationalMap}
    (values : Values scale base scalar frozen start rotationFactory normalizerSource)
    (zero : normalizerSource.y = RationalFunction.constant 0) (parameter : Rational)
    (rotation : RationalMap) (initial : Point Rational)
    (first : ExpressionTables 0 rotation.x)
    (second : ExpressionTables 0 rotation.y) :
    (coordinateTablesOfValues values zero parameter rotation initial first second).1.denominator.derivative =
      (ExpressionTables.row
        ((values.normalizerTables zero).mul (ExpressionTables.constant 0 (initial.x)))
        ((values.normalizerTables zero).mul (ExpressionTables.constant 0 (-parameter * initial.y)))
        first second).denominator.derivative := (rfl)

/-- The second coordinate's numerator derivative uses the saved scalar and supplied rotation tables. -/
theorem coordinateTablesOfValues_second_numerator {scale : RationalFunction 2} {base : RationalMap}
    {scalar frozen start : Rational} {rotationFactory : Rational → Rational → RationalCurve}
    {normalizerSource : RationalMap}
    (values : Values scale base scalar frozen start rotationFactory normalizerSource)
    (zero : normalizerSource.y = RationalFunction.constant 0) (parameter : Rational)
    (rotation : RationalMap) (initial : Point Rational)
    (first : ExpressionTables 0 rotation.x)
    (second : ExpressionTables 0 rotation.y) :
    (coordinateTablesOfValues values zero parameter rotation initial first second).2.numerator.derivative =
      (ExpressionTables.row
        ((values.normalizerTables zero).mul (ExpressionTables.constant 0 (initial.y)))
        ((values.normalizerTables zero).mul (ExpressionTables.constant 0 (initial.x)))
        first second).numerator.derivative := (rfl)

/-- The second coordinate's denominator derivative uses the saved scalar and supplied rotation tables. -/
theorem coordinateTablesOfValues_second_denominator {scale : RationalFunction 2} {base : RationalMap}
    {scalar frozen start : Rational} {rotationFactory : Rational → Rational → RationalCurve}
    {normalizerSource : RationalMap}
    (values : Values scale base scalar frozen start rotationFactory normalizerSource)
    (zero : normalizerSource.y = RationalFunction.constant 0) (parameter : Rational)
    (rotation : RationalMap) (initial : Point Rational)
    (first : ExpressionTables 0 rotation.x)
    (second : ExpressionTables 0 rotation.y) :
    (coordinateTablesOfValues values zero parameter rotation initial first second).2.denominator.derivative =
      (ExpressionTables.row
        ((values.normalizerTables zero).mul (ExpressionTables.constant 0 (initial.y)))
        ((values.normalizerTables zero).mul (ExpressionTables.constant 0 (initial.x)))
        first second).denominator.derivative := (rfl)

/-- Each actual coframe coordinate retains both normalizer denominators and both rotation denominators.

The equality concerns the displayed polynomial denominator, including outside
its domain. Each matrix-action summand has its own scaled coefficient, so
the supplied normalizer denominator occurs twice.
-/
theorem coordinates_denominator (parameter : Rational) (normalizer : RationalFunction 2)
    (rotation : RationalMap) (initial input : Point Rational) (axis : Fin 2) :
    (environment (coordinates parameter normalizer rotation initial) axis).denominator.eval (environment input) =
      normalizer.denominator.eval (environment input) ^ 2 *
        rotation.x.denominator.eval (environment input) * rotation.y.denominator.eval (environment input) := by
  refine Fin.cases ?_ (fun tail => Fin.cases ?_ (fun empty => nomatch empty) tail) axis
  all_goals
    change (Sparse.mul (Sparse.mul (Sparse.mul normalizer.denominator (Sparse.constant 1)) rotation.x.denominator)
      (Sparse.mul (Sparse.mul normalizer.denominator (Sparse.constant 1)) rotation.y.denominator)).eval _ = _
    simp only [Sparse.eval_mul, Sparse.eval_constant]
    ring1

/-- Positive squared floors for the supplied denominators give a positive floor for either coordinate.

The bound uses the literal denominator above and the original three inputs;
it requires no sign assumption on any denominator reading.
-/
theorem coordinates_denominator_sq_lower (parameter : Rational) (normalizer : RationalFunction 2)
    (rotation : RationalMap) (initial input : Point Rational) (axis : Fin 2)
    (normalizerFloor xFloor yFloor : Rational)
    (normalizerPositive : 0 < normalizerFloor) (xPositive : 0 < xFloor) (yPositive : 0 < yFloor)
    (normalizerBound : normalizerFloor ≤ normalizer.denominator.eval (environment input) ^ 2)
    (xBound : xFloor ≤ rotation.x.denominator.eval (environment input) ^ 2)
    (yBound : yFloor ≤ rotation.y.denominator.eval (environment input) ^ 2) :
    0 < normalizerFloor * normalizerFloor * xFloor * yFloor ∧
      normalizerFloor * normalizerFloor * xFloor * yFloor ≤
        (environment (coordinates parameter normalizer rotation initial) axis).denominator.eval
          (environment input) ^ 2 := by
  have nn := Arithmetic.mul_le_mul_direct normalizerBound normalizerBound normalizerPositive.le
    (normalizerPositive.le.trans normalizerBound)
  have nx := Arithmetic.mul_le_mul_direct nn xBound xPositive.le
    ((Arithmetic.mul_pos_direct normalizerPositive normalizerPositive).le.trans nn)
  have nxy := Arithmetic.mul_le_mul_direct nx yBound yPositive.le
    ((Arithmetic.mul_pos_direct (Arithmetic.mul_pos_direct normalizerPositive normalizerPositive)
      xPositive).le.trans nx)
  constructor
  · exact Arithmetic.mul_pos_direct (Arithmetic.mul_pos_direct
      (Arithmetic.mul_pos_direct normalizerPositive normalizerPositive) xPositive) yPositive
  · rewrite [coordinates_denominator]
    exact nxy.trans_eq (by ring1)

/-- The actual constant coefficient table is defined at every original input. -/
private theorem coordinateMatrix_defined (parameter : Rational) (initial input : Point Rational) :
    Matrix.RationalFunctions.Defined (coordinateMatrix parameter initial) (environment input) :=
  ⟨RationalFunction.defined_constant _ _, RationalFunction.defined_constant _ _,
    RationalFunction.defined_constant _ _, RationalFunction.defined_constant _ _⟩

/-- The coefficient table reads the same fixed quadratic multiplication matrix. -/
private theorem coordinateMatrix_value (parameter : Rational) (initial input : Point Rational) :
    Matrix.RationalFunctions.eval (environment input) (coordinateMatrix parameter initial) =
      ⟨initial.x, -parameter * initial.y, initial.y, initial.x⟩ :=
  Matrix.ext (RationalFunction.eval_constant _ _) (RationalFunction.eval_constant _ _)
    (RationalFunction.eval_constant _ _) (RationalFunction.eval_constant _ _)

/-- The retained fixed initial-vector coefficient table has its genuine zero formal partial. -/
private theorem coordinateMatrix_partial (parameter : Rational) (initial input : Point Rational) (direction : Fin 2) :
    Matrix.RationalFunctions.eval (environment input)
      (Matrix.map (RationalFunction.derivative direction) (coordinateMatrix parameter initial)) = ⟨0, 0, 0, 0⟩ :=
  Matrix.ext (RationalFunction.derivative_eval_constant _ _ _) (RationalFunction.derivative_eval_constant _ _ _)
    (RationalFunction.derivative_eval_constant _ _ _) (RationalFunction.derivative_eval_constant _ _ _)

/-- Original normalizer and rotation domains certify the same constructed coordinate field. -/
theorem coordinates_defined (parameter : Rational) (normalizer : RationalFunction 2)
    (rotation : RationalMap) (initial input : Point Rational)
    (normalizerDefined : normalizer.Defined (environment input)) (rotationDefined : rotation.Defined input) :
    (coordinates parameter normalizer rotation initial).Defined input :=
  RationalMap.matrixAction_defined _ _ _
    (Matrix.RationalFunctions.defined_scalarScale _ _ _ normalizerDefined
      (coordinateMatrix_defined parameter initial input)) rotationDefined

/-- The coordinate field reads its actual normalizer times the same quadratic rotation of the initial vector. -/
theorem coordinates_point (parameter : Rational) (normalizer : RationalFunction 2)
    (rotation : RationalMap) (initial input : Point Rational)
    (normalizerDefined : normalizer.Defined (environment input)) (rotationDefined : rotation.Defined input) :
    let position := (⟨(rotation.eval input).x, (rotation.eval input).y⟩ : Pair Rational parameter) *
      ⟨initial.x, initial.y⟩
    (coordinates parameter normalizer rotation initial).eval input =
      ⟨normalizer.eval (environment input) * position.re, normalizer.eval (environment input) * position.im⟩ := by
  have original := RationalMap.matrixAction_eval
    (Matrix.scalarScale normalizer (coordinateMatrix parameter initial)) rotation input
    (Matrix.RationalFunctions.defined_scalarScale _ _ _ normalizerDefined
      (coordinateMatrix_defined parameter initial input)) rotationDefined
  rewrite [Matrix.RationalFunctions.eval_scalarScale, coordinateMatrix_value] at original
  exact original.trans (by
    apply Point.ext <;> dsimp only [transform, Matrix.scalarScale, Pair.mul_re, Pair.mul_im] <;> ring1)

/-- The actual coordinate field's formal partial is the true scalar and quadratic product jet.

Both input quotient owners retain their real derivatives. The fixed vector
has zero derivative, and no equality of sampled values is differentiated.
-/
theorem coordinates_partial (parameter : Rational) (normalizer : RationalFunction 2)
    (rotation : RationalMap) (initial input : Point Rational)
    (normalizerDefined : normalizer.Defined (environment input)) (rotationDefined : rotation.Defined input)
    (direction : Fin 2) :
    let position := (⟨(rotation.eval input).x, (rotation.eval input).y⟩ : Pair Rational parameter) *
      ⟨initial.x, initial.y⟩
    let derivative := (⟨(rotation.x.derivative direction).eval (environment input),
      (rotation.y.derivative direction).eval (environment input)⟩ : Pair Rational parameter) * ⟨initial.x, initial.y⟩
    (⟨((coordinates parameter normalizer rotation initial).x.derivative direction).eval (environment input),
      ((coordinates parameter normalizer rotation initial).y.derivative direction).eval (environment input)⟩ :
        Point Rational) =
      ⟨(normalizer.derivative direction).eval (environment input) * position.re +
          normalizer.eval (environment input) * derivative.re,
        (normalizer.derivative direction).eval (environment input) * position.im +
          normalizer.eval (environment input) * derivative.im⟩ := by
  have original := RationalMap.matrixAction_partial
    (Matrix.scalarScale normalizer (coordinateMatrix parameter initial)) rotation input
    (Matrix.RationalFunctions.defined_scalarScale _ _ _ normalizerDefined
      (coordinateMatrix_defined parameter initial input)) rotationDefined direction
  rewrite [Matrix.RationalFunctions.derivative_eval_scalarScale _ _ _ _ normalizerDefined
      (coordinateMatrix_defined parameter initial input),
    Matrix.RationalFunctions.eval_scalarScale, coordinateMatrix_value,
    coordinateMatrix_partial] at original
  exact original.trans (by
    apply Point.ext <;>
      dsimp only [transform, Matrix.scalarScale, Matrix.add, Pair.mul_re, Pair.mul_im] <;> ring1)

/-- The true quadratic radial and angular generator components have their exact orthogonal squared norm. -/
private theorem generator_norm (parameter n nd radial angular frozen : Rational)
    (rotation initial : Pair Rational parameter) (unit : rotation.norm = 1) :
    let position := rotation * initial
    let derivative := (⟨0, -frozen⟩ : Pair Rational parameter) * rotation * initial
    (⟨nd * position.re + n * derivative.re - radial * n * position.re - parameter * angular * n * position.im,
      nd * position.im + n * derivative.im - radial * n * position.im + angular * n * position.re⟩ :
        Pair Rational parameter).norm =
      initial.norm * ((nd - radial * n) ^ 2 + parameter * n ^ 2 * (angular - frozen) ^ 2) := by
  have product :
      (⟨nd * (rotation * initial).re + n * ((⟨0, -frozen⟩ : Pair Rational parameter) * rotation * initial).re -
          radial * n * (rotation * initial).re - parameter * angular * n * (rotation * initial).im,
        nd * (rotation * initial).im + n * ((⟨0, -frozen⟩ : Pair Rational parameter) * rotation * initial).im -
          radial * n * (rotation * initial).im + angular * n * (rotation * initial).re⟩ : Pair Rational parameter) =
      (⟨nd - radial * n, n * (angular - frozen)⟩ : Pair Rational parameter) * rotation * initial := by
    apply Pair.ext <;> simp only [Pair.mul_re, Pair.mul_im] <;> ring1
  dsimp only
  rewrite [product, Pair.norm_mul, Pair.norm_mul, unit]
  dsimp only [Pair.norm]
  ring1

/-- The supplied original quadratic rotation map retains its genuine unit value and full formal generator jet. -/
private theorem rotation_readings {parameter : Rational} (positive : 0 < parameter)
    (circle : (Circle.quadratic parameter).Differential)
    (frozen start : Rational) {rotationStart rotationStop : Rational}
    (rotation : Turning.Prepared (Gram.rotation parameter frozen start) rotationStart rotationStop)
    (retained : RationalMap) (original : retained = rotation.rationalMap 0) (time : Rational) :
    let position : Pair Rational parameter := ⟨(retained.eval ⟨time, 0⟩).x, (retained.eval ⟨time, 0⟩).y⟩
    position.norm = 1 ∧
      (⟨(retained.x.derivative 0).eval (environment (⟨time, 0⟩ : Point Rational)),
        (retained.y.derivative 0).eval (environment (⟨time, 0⟩ : Point Rational))⟩ : Pair Rational parameter) =
      (⟨0, -frozen / (1 + parameter * (-frozen * (time - start) / 2) ^ 2)⟩ : Pair Rational parameter) * position := by
  cases original
  have domain := Gram.rotation_defined positive frozen start time
  have point := rotation.rationalMap_eval 0 (⟨time, 0⟩ : Point Rational) domain
  have real := rotation.rationalMap_partial_x 0 0 (⟨time, 0⟩ : Point Rational) domain
  have imaginary := rotation.rationalMap_partial_y 0 0 (⟨time, 0⟩ : Point Rational) domain
  dsimp only
  rewrite [point]
  refine ⟨Gram.rotation_norm positive frozen start time, ?_⟩
  rewrite [real, imaginary]
  exact Gram.rotation_tangent positive circle frozen start rotation.differential time

/-- The same inverse product jet reads the complete coordinate derivative before its frame rates are split. -/
private theorem jet_sum (variation tangent derivative : Point Rational)
    (original : tangent = ⟨derivative.x - variation.x, derivative.y - variation.y⟩) :
    (⟨variation.x + tangent.x, variation.y + tangent.y⟩ : Point Rational) = derivative := by
  rewrite [original]
  apply Point.ext <;> dsimp only <;> ring1

/-- Actual coframe point and product jets determine the metric norm of the complete physical residual. -/
private theorem norm_given_germs {metric : Field} {point : Point Rational} {admitted : metric.Admitted point}
    {data : Field.Differential metric point admitted} {parameter : Rational}
    (connection : Connection data) (parameterMap : Pair.ParameterMap Rational data.form.determinant parameter)
    (frame : Gram.Frame data.form parameterMap (⟨1, 0⟩ : Point Rational))
    (velocity value derivative : Point Rational) (n nd frozen : Rational)
    (rotation initial : Pair Rational parameter) (unit : rotation.norm = 1)
    (position : transform frame.map.matrix value =
      ⟨n * (rotation * initial).re, n * (rotation * initial).im⟩)
    (jet :
      (⟨(transform (Frame.variation connection frame velocity) value).x +
          (transform frame.map.matrix derivative).x,
        (transform (Frame.variation connection frame velocity) value).y +
          (transform frame.map.matrix derivative).y⟩ : Point Rational) =
      ⟨nd * (rotation * initial).re + n * ((⟨0, -frozen⟩ : Pair Rational parameter) * rotation * initial).re,
        nd * (rotation * initial).im + n * ((⟨0, -frozen⟩ : Pair Rational parameter) * rotation * initial).im⟩) :
    data.form.matrix.a * data.form.quadrance (connection.covariantDerivative velocity value derivative) =
      initial.norm *
        ((nd - (data.firstVariation velocity).a / (2 * data.form.matrix.a) * n) ^ 2 +
          parameter * n ^ 2 * ((frame.map.matrix.d / data.form.matrix.a) *
            (connection.along velocity).c - frozen) ^ 2) := by
  have realPosition := congrArg Point.x position
  have imaginaryPosition := congrArg Point.y position
  have realRate := congrArg Point.x jet
  have imaginaryRate := congrArg Point.y jet
  change (transform frame.map.matrix value).x = _ at realPosition
  change (transform frame.map.matrix value).y = _ at imaginaryPosition
  change (transform (Frame.variation connection frame velocity) value).x +
    (transform frame.map.matrix derivative).x = _ at realRate
  change (transform (Frame.variation connection frame velocity) value).y +
    (transform frame.map.matrix derivative).y = _ at imaginaryRate
  have norm := Frame.covariantDerivative_norm connection parameterMap frame velocity value derivative
  dsimp only at norm
  rewrite [realPosition, imaginaryPosition, realRate, imaginaryRate] at norm
  have scalar := generator_norm parameter n nd
    ((data.firstVariation velocity).a / (2 * data.form.matrix.a))
    ((frame.map.matrix.d / data.form.matrix.a) * (connection.along velocity).c)
    frozen rotation initial unit
  apply norm.symm.trans
  apply Eq.trans ?_ scalar
  apply congrArg (fun value : Pair Rational parameter => value.norm)
  apply Pair.ext <;> dsimp only <;> ring1

/-- The real inverse-coframe field's covariant norm separates its actual scalar and frozen angular defects.

The retained rotation is the genuine finite quadratic Cayley curve. Its
formal first jet, the actual normalizer derivative, and the original
metric/frame connection derive both terms; no field residual is supplied.
-/
theorem physical_covariant_quadrance {metric : Field} {density : RationalFunction 2} {parameter : Rational}
    (factor : Factorization metric parameter density)
    (base : RationalMap) (normalizer : RationalFunction 2)
    (circle : (Circle.quadratic parameter).Differential)
    (frozen start : Rational) {rotationStart rotationStop : Rational}
    (rotation : Turning.Prepared (Gram.rotation parameter frozen start) rotationStart rotationStop)
    (rotationMap : RationalMap) (rotationOriginal : rotationMap = rotation.rationalMap 0)
    (initial : Point Rational) (time : Rational)
    (baseDefined : base.Defined ⟨time, 0⟩)
    (normalizerDefined : normalizer.Defined (environment (⟨time, 0⟩ : Point Rational)))
    {admitted : metric.Admitted (base.eval ⟨time, 0⟩)}
    (data : Field.Differential metric (base.eval ⟨time, 0⟩) admitted) (connection : Connection data)
    (parameterMap : Pair.ParameterMap Rational data.form.determinant parameter)
    (frame : Gram.Frame data.form parameterMap (⟨1, 0⟩ : Point Rational))
    (densityOriginal : parameterMap.factor = density.eval (environment (base.eval ⟨time, 0⟩)))
    (densityDefined : density.Defined (environment (base.eval ⟨time, 0⟩)))
    (retained : Matrix (RationalFunction 2)) (original : retained = inverseAlong metric density base)
    (coordinate physical : RationalMap) :
    coordinate = coordinates parameter normalizer rotationMap initial →
    physical = RationalMap.matrixAction retained coordinate →
    let input : Point Rational := ⟨time, 0⟩
    let velocity : Point Rational :=
      ⟨(base.x.derivative 0).eval (environment input), (base.y.derivative 0).eval (environment input)⟩
    let physicalJet : Point Rational :=
      ⟨(physical.x.derivative 0).eval (environment input), (physical.y.derivative 0).eval (environment input)⟩
    let radial := (data.firstVariation velocity).a / (2 * data.form.matrix.a)
    let angular := (frame.map.matrix.d / data.form.matrix.a) * (connection.along velocity).c
    data.form.matrix.a * data.form.quadrance
      (connection.covariantDerivative velocity (physical.eval input) physicalJet) =
      (⟨initial.x, initial.y⟩ : Pair Rational parameter).norm *
        (((normalizer.derivative 0).eval (environment input) - radial * normalizer.eval (environment input)) ^ 2 +
          parameter * normalizer.eval (environment input) ^ 2 *
            (angular - frozen / (1 + parameter * (-frozen * (time - start) / 2) ^ 2)) ^ 2) := by
  intro coordinateOriginal physicalOriginal
  have positive := factor.parameter_positive
  have rotationDefined : rotationMap.Defined ⟨time, 0⟩ := by
    rewrite [rotationOriginal]
    exact rotation.rationalMap_defined 0 ⟨time, 0⟩ (Gram.rotation_defined positive frozen start time)
  have coordinateDefined : coordinate.Defined ⟨time, 0⟩ := by
    rewrite [coordinateOriginal]
    exact coordinates_defined parameter normalizer rotationMap initial ⟨time, 0⟩
      normalizerDefined rotationDefined
  let input : Point Rational := ⟨time, 0⟩
  let velocity : Point Rational :=
    ⟨(base.x.derivative 0).eval (environment input), (base.y.derivative 0).eval (environment input)⟩
  let physicalJet : Point Rational :=
    ⟨(physical.x.derivative 0).eval (environment input), (physical.y.derivative 0).eval (environment input)⟩
  let coordinateJet : Point Rational :=
    ⟨(coordinate.x.derivative 0).eval (environment input), (coordinate.y.derivative 0).eval (environment input)⟩
  have actualPoint : transform frame.map.matrix (physical.eval input) = coordinate.eval input := by
    rewrite [physicalOriginal]
    exact (inverse_field_point base coordinate input baseDefined coordinateDefined
      data parameterMap frame densityOriginal densityDefined retained original).2
  have actualJet : transform frame.map.matrix physicalJet =
      ⟨coordinateJet.x - (transform (Frame.variation connection frame velocity) (physical.eval input)).x,
        coordinateJet.y - (transform (Frame.variation connection frame velocity) (physical.eval input)).y⟩ := by
    dsimp only [physicalJet, coordinateJet]
    rewrite [physicalOriginal]
    exact inverse_field_jet factor base coordinate input baseDefined coordinateDefined
      data connection parameterMap frame densityOriginal densityDefined retained original 0
  have sumJet := jet_sum (transform (Frame.variation connection frame velocity) (physical.eval input))
    (transform frame.map.matrix physicalJet) coordinateJet actualJet
  have point := (congrArg (fun map : RationalMap => map.eval input) coordinateOriginal).trans
    (coordinates_point parameter normalizer rotationMap initial input normalizerDefined rotationDefined)
  have jet := (congrArg (fun map : RationalMap =>
    (⟨(map.x.derivative 0).eval (environment input), (map.y.derivative 0).eval (environment input)⟩ :
      Point Rational)) coordinateOriginal).trans
    (coordinates_partial parameter normalizer rotationMap initial input normalizerDefined rotationDefined 0)
  have rays := rotation_readings positive circle frozen start rotation rotationMap rotationOriginal time
  dsimp only at point jet rays
  rewrite [rays.2] at jet
  have position := actualPoint.trans point
  have coordinateRate := sumJet.trans jet
  simp only [Fraction.Compatibility.negativeDiv] at coordinateRate
  exact norm_given_germs connection parameterMap frame velocity (physical.eval input) physicalJet
    (normalizer.eval (environment input)) ((normalizer.derivative 0).eval (environment input))
    (frozen / (1 + parameter * (-frozen * (time - start) / 2) ^ 2))
    (⟨(rotationMap.eval input).x, (rotationMap.eval input).y⟩ : Pair Rational parameter)
    (⟨initial.x, initial.y⟩ : Pair Rational parameter) rays.1 position coordinateRate

/-- The original physical first metric coefficient gives its genuine current-to-initial normalizing ratio. -/
def normalizerTarget (metric : Field) (base : RationalMap) (initial : Rational) : RationalFunction 2 :=
  RationalFunction.div (metric.xx.compose (environment base)) (RationalFunction.constant initial)

/-- The normalizer target is the original composed metric quotient by the supplied initial coefficient. -/
theorem normalizerTarget_original (metric : Field) (base : RationalMap) (initial : Rational) :
    normalizerTarget metric base initial =
      RationalFunction.div (metric.xx.compose (environment base)) (RationalFunction.constant initial) := (rfl)

/-- The original normalizing target retains the initial coefficient in its displayed denominator.

The readback uses the denominator of the actual composed metric coefficient;
it does not cancel the supplied start coefficient or change the quotient.
-/
theorem normalizerTarget_denominator (metric : Field) (base : RationalMap) (initial : Rational)
    (input : Fin 2 → Rational) :
    (normalizerTarget metric base initial).denominator.eval input =
      (metric.xx.compose (environment base)).denominator.eval input * initial := by
  change (Sparse.mul (metric.xx.compose (environment base)).denominator
    (Sparse.constant initial)).eval input = _
  rewrite [Sparse.eval_mul, Sparse.eval_constant]
  rfl

/-- The finite unit-seeded Newton normalizer family of the original metric and base.

Each actual start uses the original metric coefficient at its base point and
its supplied finite refinement count. The resulting map is the real scalar
normalizer with zero imaginary component.
-/
def newtonFamily (metric : Field) (base : RationalMap) (counts : Rational → Nat)
    (start : Rational) : RationalMap :=
  let initial := metric.xx.eval (environment (base.eval ⟨start, 0⟩))
  let target := normalizerTarget metric base initial
  ⟨SquareRoot.refine target (counts start) (SquareRoot.step target (RationalFunction.constant 1)),
    RationalFunction.constant 0⟩

/-- The Newton normalizer has zero second coordinate at every original start. -/
theorem newtonFamily_y (metric : Field) (base : RationalMap) (counts : Rational → Nat)
    (start : Rational) : (newtonFamily metric base counts start).y = RationalFunction.constant 0 := (rfl)

/-- The actual Newton family uses the coefficient retained by the same start datum.

The retained differential's original form equation identifies its first
coefficient with the metric evaluation. The finite count is the supplied
schedule at that same start; no Newton producer or paid word is rerun.
-/
theorem newtonFamily_start (metric : Field) (base : RationalMap) (counts : Rational → Nat)
    (start : Rational) {admitted : metric.Admitted (base.eval ⟨start, 0⟩)}
    (data : Field.Differential metric (base.eval ⟨start, 0⟩) admitted) :
    (newtonFamily metric base counts start).x =
      SquareRoot.refine (normalizerTarget metric base data.form.matrix.a) (counts start)
        (SquareRoot.step (normalizerTarget metric base data.form.matrix.a) (RationalFunction.constant 1)) := by
  have initial : metric.xx.eval (environment (base.eval ⟨start, 0⟩)) = data.form.matrix.a :=
    (congrArg (fun form : Gram Rational => form.matrix.a) data.form_eq).symm
  change SquareRoot.refine (normalizerTarget metric base _) (counts start)
    (SquareRoot.step (normalizerTarget metric base _) (RationalFunction.constant 1)) = _
  exact congrArg (fun value => SquareRoot.refine (normalizerTarget metric base value) (counts start)
    (SquareRoot.step (normalizerTarget metric base value) (RationalFunction.constant 1))) initial

/-- Original base and metric domains define the same retained normalizing target. -/
theorem normalizerTarget_defined (metric : Field) (base : RationalMap) (initial : Rational)
    (target : RationalFunction 2) (original : target = normalizerTarget metric base initial)
    (input : Point Rational) (baseDefined : base.Defined input) (defined : metric.Defined (base.eval input))
    (initialNonzero : initial ≠ 0) : target.Defined (environment input) := by
  cases original
  have composed := RationalFunction.defined_compose metric.xx (environment base) (environment input)
    (base.coordinate_defined input baseDefined)
    (RationalFunction.defined_congr metric.xx _ _ (base.coordinate_eval input) defined.1)
  exact RationalFunction.defined_div _ _ _ composed (by
    rewrite [RationalFunction.eval_constant]
    exact initialNonzero)

/-- The retained target reads the actual original first coefficient divided by its same initial cache. -/
theorem normalizerTarget_value (metric : Field) (base : RationalMap) (initial : Rational)
    (target : RationalFunction 2) (original : target = normalizerTarget metric base initial)
    (input : Point Rational) (baseDefined : base.Defined input) (defined : metric.Defined (base.eval input))
    (initialNonzero : initial ≠ 0) :
    target.eval (environment input) = metric.xx.eval (environment (base.eval input)) / initial := by
  cases original
  have composed := RationalFunction.eval_compose metric.xx (environment base) (environment input)
    (base.coordinate_defined input baseDefined)
    (RationalFunction.defined_congr metric.xx _ _ (base.coordinate_eval input) defined.1)
  have point := composed.trans (RationalFunction.eval_congr metric.xx _ (environment (base.eval input))
    (fun index => (base.coordinate_eval input index).symm))
  dsimp only [normalizerTarget]
  rewrite [RationalFunction.eval_div _ _ _ (RationalFunction.defined_constant _ _)
    (by rewrite [RationalFunction.eval_constant]; exact initialNonzero), RationalFunction.eval_constant, point]
  rfl

/-- The genuine retained target is exactly one at its original initial metric datum. -/
theorem normalizerTarget_initial {metric : Field} (base : RationalMap) (start : Rational)
    (baseDefined : base.Defined ⟨start, 0⟩)
    {admitted : metric.Admitted (base.eval ⟨start, 0⟩)}
    (data : Field.Differential metric (base.eval ⟨start, 0⟩) admitted)
    (target : RationalFunction 2) (original : target = normalizerTarget metric base data.form.matrix.a) :
    target.eval (environment (⟨start, 0⟩ : Point Rational)) = 1 := by
  have first : metric.xx.eval (environment (base.eval ⟨start, 0⟩)) = data.form.matrix.a :=
    (congrArg (fun form : Gram Rational => form.matrix.a) data.form_eq).symm
  have actual := normalizerTarget_value metric base data.form.matrix.a target original
    ⟨start, 0⟩ baseDefined admitted.1 data.positive.1.ne'
  exact actual.trans (by
    rewrite [first, Fraction.Field.div_eq_mul_inv_direct]
    exact Fraction.Field.mul_inv_cancel _ data.positive.1.ne')

/-- Every finite retained Newton normalizer preserves the exact original initial unit value.

The target uses the same initial pointwise first metric datum. Its first
unit-seeded step and all later original finite refinements keep the genuine
initial quotient domain and value, without a supplied field condition.
-/
theorem normalizer_initial {metric : Field} (base : RationalMap) (start : Rational)
    (baseDefined : base.Defined ⟨start, 0⟩)
    {admitted : metric.Admitted (base.eval ⟨start, 0⟩)}
    (data : Field.Differential metric (base.eval ⟨start, 0⟩) admitted)
    (target : RationalFunction 2) (targetOriginal : target = normalizerTarget metric base data.form.matrix.a)
    (count : Nat) (normalizer : RationalFunction 2)
    (original : normalizer = SquareRoot.refine target count (SquareRoot.step target (RationalFunction.constant 1))) :
    normalizer.Defined (environment (⟨start, 0⟩ : Point Rational)) ∧
      normalizer.eval (environment (⟨start, 0⟩ : Point Rational)) = 1 := by
  cases original
  let input : Point Rational := ⟨start, 0⟩
  have targetDefined := normalizerTarget_defined metric base data.form.matrix.a target targetOriginal input
    baseDefined admitted.1 data.positive.1.ne'
  have targetOne := normalizerTarget_initial base start baseDefined data target targetOriginal
  have oneDefined : (RationalFunction.constant (1 : Rational) : RationalFunction 2).Defined (environment input) :=
    RationalFunction.defined_constant _ _
  have oneNonzero : (RationalFunction.constant (1 : Rational) : RationalFunction 2).eval (environment input) ≠ 0 := by
    rewrite [RationalFunction.eval_constant]
    decide
  have seedDefined := SquareRoot.step_defined (environment input) target (RationalFunction.constant 1)
    targetDefined oneDefined oneNonzero
  have seedOne : (SquareRoot.step target (RationalFunction.constant 1)).eval (environment input) = 1 := by
    rewrite [SquareRoot.step_eval (environment input) target (RationalFunction.constant 1)
      targetDefined oneDefined oneNonzero, targetOne, RationalFunction.eval_constant]
    decide
  exact SquareRoot.refine_at_one count (environment input) target
    (SquareRoot.step target (RationalFunction.constant 1)) targetDefined seedDefined targetOne seedOne

/-- The true constant-divisor quotient jet retains its original nonzero divisor. -/
private theorem constant_quotient_jet (value variation initial : Rational) (nonzero : initial ≠ 0) :
    (variation * initial - value * 0) / (initial * initial) = variation / initial := by
  have square := Fraction.Field.mul_ne_zero_direct nonzero nonzero
  apply Fraction.Field.mul_right_cancel_of_ne square
  rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ square]
  calc
    _ = ((variation / initial) * initial) * initial := by
      rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ nonzero]
      ring1
    _ = _ := by ring1

/-- The original normalizing target reads the composed metric coefficient divided by its retained initial value.

The supplied composed function is the same original metric composition and the initial value is nonzero.
-/
theorem normalizerTarget_composed_value (metric : Field) (base : RationalMap) (initial : Rational)
    (composed : RationalFunction 2) (composedOriginal : composed = metric.xx.compose (environment base))
    (input : Point Rational) (nonzero : initial ≠ 0) :
    (normalizerTarget metric base initial).eval (environment input) = composed.eval (environment input) / initial := by
  have targetOriginal : normalizerTarget metric base initial =
      RationalFunction.div composed (RationalFunction.constant initial) := by
    dsimp only [normalizerTarget]
    rewrite [composedOriginal]
    rfl
  rewrite [targetOriginal, RationalFunction.eval_div _ _ _ (RationalFunction.defined_constant _ _)
    (by rewrite [RationalFunction.eval_constant]; exact nonzero), RationalFunction.eval_constant]
  rfl

/-- The original target's partial is the actual composed coefficient partial divided by the initial value.

The supplied original composition is defined at the point, and the retained initial value is nonzero.
-/
theorem normalizerTarget_composed_partial (metric : Field) (base : RationalMap) (initial : Rational)
    (composed : RationalFunction 2) (composedOriginal : composed = metric.xx.compose (environment base))
    (input : Point Rational) (composedDefined : composed.Defined (environment input)) (nonzero : initial ≠ 0)
    (direction : Fin 2) :
    ((normalizerTarget metric base initial).derivative direction).eval (environment input) =
      (composed.derivative direction).eval (environment input) / initial := by
  have targetOriginal : normalizerTarget metric base initial =
      RationalFunction.div composed (RationalFunction.constant initial) := by
    dsimp only [normalizerTarget]
    rewrite [composedOriginal]
    rfl
  rewrite [targetOriginal, RationalFunction.derivative_eval_div direction (environment input) composed
    (RationalFunction.constant initial) composedDefined (RationalFunction.defined_constant _ _)
    (by rewrite [RationalFunction.eval_constant]; exact nonzero), RationalFunction.eval_constant,
    RationalFunction.derivative_eval_constant]
  exact constant_quotient_jet _ _ _ nonzero

/-- The retained normalizing target has the original metric's genuine directional first coefficient jet.

The source map's actual formal partials give its velocity. Original scalar
quotient composition and the same metric first bank give the derivative;
no equality of sampled evaluator functions is differentiated.
-/
theorem normalizerTarget_derivative {metric : Field} (base : RationalMap) (initial : Rational)
    (target : RationalFunction 2) (original : target = normalizerTarget metric base initial)
    (input : Point Rational) (baseDefined : base.Defined input)
    {admitted : metric.Admitted (base.eval input)}
    (data : Field.Differential metric (base.eval input) admitted)
    (initialNonzero : initial ≠ 0) (direction : Fin 2) :
    let velocity : Point Rational :=
      ⟨(base.x.derivative direction).eval (environment input), (base.y.derivative direction).eval (environment input)⟩
    (target.derivative direction).eval (environment input) = (data.firstVariation velocity).a / initial := by
  cases original
  have compositionDomain := RationalFunction.defined_congr metric.xx _ _ (base.coordinate_eval input) admitted.1.1
  have composedDefined := RationalFunction.defined_compose metric.xx (environment base) (environment input)
    (base.coordinate_defined input baseDefined) compositionDomain
  have composedJet := RationalFunction.derivative_eval_compose metric.xx (environment base) (environment input)
    (base.coordinate_defined input baseDefined) compositionDomain direction
  have first := RationalFunction.eval_congr (metric.xx.derivative 0) _ (environment (base.eval input))
    (fun index => (base.coordinate_eval input index).symm)
  have last := RationalFunction.eval_congr (metric.xx.derivative 1) _ (environment (base.eval input))
    (fun index => (base.coordinate_eval input index).symm)
  rewrite [first, last] at composedJet
  have metricFirst : (metric.xx.derivative 0).eval (environment (base.eval input)) = (data.first.get 0).a :=
    (congrArg Matrix.a (data.first_original 0)).symm
  have metricLast : (metric.xx.derivative 1).eval (environment (base.eval input)) = (data.first.get 1).a :=
    (congrArg Matrix.a (data.first_original 1)).symm
  dsimp only [normalizerTarget]
  rewrite [RationalFunction.derivative_eval_div direction (environment input)
    (metric.xx.compose (environment base)) (RationalFunction.constant initial)
    composedDefined (RationalFunction.defined_constant _ _)
    (by rewrite [RationalFunction.eval_constant]; exact initialNonzero),
    RationalFunction.eval_constant, RationalFunction.derivative_eval_constant,
    constant_quotient_jet _ _ _ initialNonzero, composedJet, metricFirst, metricLast]
  apply congrArg (fun value : Rational => value / initial)
  dsimp only [Field.Differential.firstVariation, Matrix.add, Matrix.scalarScale, environment]
  rewrite [ite_eq_left (by decide : (0 : Fin 2).val = 0), ite_eq_right (by decide : ¬ (1 : Fin 2).val = 0)]
  ring1

/-- The same nonzero target ratio converts its actual derivative defect to the physical radial rate. -/
private theorem ratio_radial (a initial variation target targetRate normalizer : Rational)
    (aNonzero : a ≠ 0) (initialNonzero : initial ≠ 0)
    (targetNonzero : target ≠ 0) (targetOriginal : target = a / initial)
    (rateOriginal : targetRate = variation / initial) :
    normalizer * targetRate / (2 * target) = (variation / (2 * a)) * normalizer := by
  have targetProduct : targetRate * a = target * variation := by
    rewrite [targetOriginal, rateOriginal]
    apply Fraction.Field.mul_right_cancel_of_ne initialNonzero
    calc
      _ = ((variation / initial) * initial) * a := by ring1
      _ = variation * a := by rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ initialNonzero]; rfl
      _ = ((a / initial) * initial) * variation := by
        rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ initialNonzero]
        ring1
      _ = _ := by ring1
  have twiceTarget := Fraction.Field.mul_ne_zero_direct (show (2 : Rational) ≠ 0 by decide) targetNonzero
  have twiceA := Fraction.Field.mul_ne_zero_direct (show (2 : Rational) ≠ 0 by decide) aNonzero
  have denominator := Fraction.Field.mul_ne_zero_direct twiceA targetNonzero
  apply Fraction.Field.mul_right_cancel_of_ne denominator
  calc
    _ = ((normalizer * targetRate / (2 * target)) * (2 * target)) * a := by ring1
    _ = normalizer * (targetRate * a) := by
      rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ twiceTarget]
      ring1
    _ = normalizer * (target * variation) := congrArg (fun value : Rational => normalizer * value) targetProduct
    _ = ((variation / (2 * a)) * (2 * a)) * (normalizer * target) := by
      rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ twiceA]
      ring1
    _ = _ := by ring1

/-- The same retained target's actual quotient derivative gives the original physical radial rate. -/
theorem normalizerTarget_radial {metric : Field} (base : RationalMap) (initial : Rational)
    (target : RationalFunction 2) (original : target = normalizerTarget metric base initial)
    (input : Point Rational) (baseDefined : base.Defined input)
    {admitted : metric.Admitted (base.eval input)}
    (data : Field.Differential metric (base.eval input) admitted)
    (initialPositive : 0 < initial) (direction : Fin 2) (normalizer : Rational) :
    let velocity : Point Rational :=
      ⟨(base.x.derivative direction).eval (environment input), (base.y.derivative direction).eval (environment input)⟩
    normalizer * (target.derivative direction).eval (environment input) /
      (2 * target.eval (environment input)) =
      ((data.firstVariation velocity).a / (2 * data.form.matrix.a)) * normalizer := by
  have first : metric.xx.eval (environment (base.eval input)) = data.form.matrix.a :=
    (congrArg (fun form : Gram Rational => form.matrix.a) data.form_eq).symm
  have value := (normalizerTarget_value metric base initial target original input baseDefined admitted.1
    initialPositive.ne').trans (congrArg (fun value : Rational => value / initial) first)
  have positive : 0 < target.eval (environment input) := by
    rewrite [value]
    exact Fraction.Order.Field.div_pos_direct data.positive.1 initialPositive
  exact ratio_radial data.form.matrix.a initial
    (data.firstVariation
      ⟨(base.x.derivative direction).eval (environment input),
        (base.y.derivative direction).eval (environment input)⟩).a
    (target.eval (environment input)) ((target.derivative direction).eval (environment input)) normalizer
    data.positive.1.ne' initialPositive.ne' positive.ne' value
    (normalizerTarget_derivative base initial target original input baseDefined data initialPositive.ne' direction)

set_option genInjectivity false in
/-- A physical field realization retains its original inverse, coordinate map, actual curve and Differential.

Both cached rational operands keep their exact original factory equations.
The Horizontal and its Differential belong to their same matrix action;
normalizer and rotation parents stay as indices rather than copied columns.
-/
structure Physical (metric : Field) (density : RationalFunction 2) (base : RationalMap)
    (parameter : Rational) (normalizer : RationalFunction 2) (rotation : RationalMap)
    (initial : Point Rational) where
  /-- The same cached inverse along the original physical base map. -/
  inverse : {value : Matrix (RationalFunction 2) // value = inverseAlong metric density base}
  /-- The same cached normalizer and rotation coordinate field. -/
  coordinate : {value : RationalMap // value = coordinates parameter normalizer rotation initial}
  /-- The same computed physical map before its actual quotient restriction. -/
  field : {value : RationalMap // value = RationalMap.matrixAction inverse.val coordinate.val}
  /-- The actual retained quotient curve of the original inverse action. -/
  horizontal : RationalMap.Horizontal field.val 0
  /-- The same original numerator and denominator derivative caches. -/
  differential : horizontal.curve.Differential

/-- Construct the physical field differential from the supplied base and coordinate tables.

The inverse coefficients use the original base horizontal differential. The
physical row derivatives use those coefficient tables and the two supplied
coordinate tables directly; they do not differentiate the completed field.
The caller retains the construction of the supplied coordinate tables.
-/
@[expose] def prepareWithTables (metric : Field) (density : RationalFunction 2) (base : RationalMap)
    (parameter : Rational) (normalizer : RationalFunction 2) (rotation : RationalMap) (initial : Point Rational)
    (source : RationalMap.Horizontal base 0) (sourceDifferential : source.Differential)
    (first : ExpressionTables 0 (coordinates parameter normalizer rotation initial).x)
    (second : ExpressionTables 0 (coordinates parameter normalizer rotation initial).y) :
    Physical metric density base parameter normalizer rotation initial :=
  let inverse := inverseAlong metric density base
  let coordinate := coordinates parameter normalizer rotation initial
  let field := RationalMap.matrixAction inverse coordinate
  let horizontal := RationalMap.Horizontal.ofMap field 0
  let coefficients := inverseAlongTables metric density source sourceDifferential
  let rows := RationalMap.Horizontal.matrixActionTables inverse coordinate 0
    coefficients.a coefficients.b coefficients.c coefficients.d first second
  let differential := RationalMap.Horizontal.matrixActionDifferentialOfTables inverse coordinate 0
    rows.1 rows.2 horizontal
  ⟨⟨inverse, rfl⟩, ⟨coordinate, rfl⟩, ⟨field, rfl⟩, horizontal, differential.curve⟩

/-- Construct the physical field using the original saved normalizer and supplied rotation tables.

The base differential and the normalizer's quotient differential remain the
actual supplied caches. The rotation tables must be supplied by their original
rotation preparation.
-/
@[expose] def prepareWithValues {scale : RationalFunction 2} {base : RationalMap}
    {scalar frozen start : Rational} {rotationFactory : Rational → Rational → RationalCurve}
    {normalizerSource : RationalMap}
    (metric : Field) (density : RationalFunction 2)
    (values : Values scale base scalar frozen start rotationFactory normalizerSource)
    (zero : normalizerSource.y = RationalFunction.constant 0) (parameter : Rational)
    (rotation : RationalMap) (initial : Point Rational)
    (source : RationalMap.Horizontal base 0) (sourceDifferential : source.Differential)
    (first : ExpressionTables 0 rotation.x)
    (second : ExpressionTables 0 rotation.y) :
    Physical metric density base parameter normalizerSource.x rotation initial :=
  let tables := coordinateTablesOfValues values zero parameter rotation initial first second
  prepareWithTables metric density base parameter normalizerSource.x rotation initial
    source sourceDifferential tables.1 tables.2

/-- Adopt a whole physical realization before producing any missing inverse, coordinate or curve cache. -/
def prepare (metric : Field) (density : RationalFunction 2) (base : RationalMap)
    (parameter : Rational) (normalizer : RationalFunction 2) (rotation : RationalMap) (initial : Point Rational)
    (cached : Option (Physical metric density base parameter normalizer rotation initial)) :
    Physical metric density base parameter normalizer rotation initial :=
  match cached with
  | some actual => actual
  | none =>
    let inverse := inverseAlong metric density base
    let coordinate := coordinates parameter normalizer rotation initial
    let field := RationalMap.matrixAction inverse coordinate
    let actual := RationalMap.Horizontal.ofMap field 0
    ⟨⟨inverse, rfl⟩, ⟨coordinate, rfl⟩, ⟨field, rfl⟩, actual, RationalCurve.Differential.ofCurve actual.curve⟩

/-- Whole realization adoption preserves every supplied original cache before any producer runs. -/
theorem prepare_some (metric : Field) (density : RationalFunction 2) (base : RationalMap)
    (parameter : Rational) (normalizer : RationalFunction 2) (rotation : RationalMap) (initial : Point Rational)
    (actual : Physical metric density base parameter normalizer rotation initial) :
    prepare metric density base parameter normalizer rotation initial (some actual) = actual := by rfl

/-- The missing branch constructs exactly the original inverse action and its original quotient Differential. -/
theorem prepare_none (metric : Field) (density : RationalFunction 2) (base : RationalMap)
    (parameter : Rational) (normalizer : RationalFunction 2) (rotation : RationalMap) (initial : Point Rational) :
    prepare metric density base parameter normalizer rotation initial none =
      let inverse := inverseAlong metric density base
      let coordinate := coordinates parameter normalizer rotation initial
      let field := RationalMap.matrixAction inverse coordinate
      let actual := RationalMap.Horizontal.ofMap field 0
      (⟨⟨inverse, rfl⟩, ⟨coordinate, rfl⟩, ⟨field, rfl⟩, actual, RationalCurve.Differential.ofCurve actual.curve⟩ :
        Physical metric density base parameter normalizer rotation initial) := by rfl

/-- The actual Horizontal point reads the same original map without another realization. -/
private theorem curve_point {map : RationalMap} (horizontal : RationalMap.Horizontal map 0)
    (time : Rational) (defined : map.Defined ⟨time, 0⟩) :
    (⟨(horizontal.curve.point time).re, (horizontal.curve.point time).im⟩ : Point Rational) =
      map.eval ⟨time, 0⟩ := by
  have point := horizontal.point time defined
  exact Point.ext (congrArg Basic.re point) (congrArg Basic.im point)

/-- The retained quotient Differential reads the same formal partials, including at the chart origin. -/
private theorem curve_tangent {map : RationalMap} (horizontal : RationalMap.Horizontal map 0)
    (differential : horizontal.curve.Differential) (time : Rational) (defined : map.Defined ⟨time, 0⟩) :
    (⟨(differential.tangent time).re, (differential.tangent time).im⟩ : Point Rational) =
      ⟨(map.x.derivative 0).eval (environment (⟨time, 0⟩ : Point Rational)),
        (map.y.derivative 0).eval (environment (⟨time, 0⟩ : Point Rational))⟩ := by
  have tangent := horizontal.tangent_of_partials differential (RationalMap.FirstDerivatives.ofMap map)
    (RationalMap.FirstDerivatives.ofMap_equations map) time defined
  rewrite [RationalMap.FirstDerivatives.ofMap_get, RationalMap.FirstDerivatives.ofMap_get] at tangent
  exact Point.ext (congrArg Basic.re tangent) (congrArg Basic.im tangent)

/-- Genuine original input domains certify the same realized physical curve and its retained coframe position. -/
theorem Physical.point {metric : Field} {density : RationalFunction 2} {base : RationalMap}
    {parameter : Rational} {normalizer : RationalFunction 2} {rotation : RationalMap} {initial : Point Rational}
    (value : Physical metric density base parameter normalizer rotation initial) (time : Rational)
    (baseDefined : base.Defined ⟨time, 0⟩)
    (normalizerDefined : normalizer.Defined (environment (⟨time, 0⟩ : Point Rational)))
    (rotationDefined : rotation.Defined ⟨time, 0⟩)
    {admitted : metric.Admitted (base.eval ⟨time, 0⟩)}
    (data : Field.Differential metric (base.eval ⟨time, 0⟩) admitted)
    (parameterMap : Pair.ParameterMap Rational data.form.determinant parameter)
    (frame : Gram.Frame data.form parameterMap (⟨1, 0⟩ : Point Rational))
    (densityOriginal : parameterMap.factor = density.eval (environment (base.eval ⟨time, 0⟩)))
    (densityDefined : density.Defined (environment (base.eval ⟨time, 0⟩))) :
    value.horizontal.curve.denominatorAt time ≠ 0 ∧
      transform frame.map.matrix
        ⟨(value.horizontal.curve.point time).re, (value.horizontal.curve.point time).im⟩ =
          value.coordinate.val.eval ⟨time, 0⟩ := by
  have coordinateDefined : value.coordinate.val.Defined ⟨time, 0⟩ := by
    rewrite [value.coordinate.property]
    exact coordinates_defined parameter normalizer rotation initial ⟨time, 0⟩ normalizerDefined rotationDefined
  have actual := inverse_field_point base value.coordinate.val ⟨time, 0⟩ baseDefined coordinateDefined
    data parameterMap frame densityOriginal densityDefined value.inverse.val value.inverse.property
  have fieldDefined : value.field.val.Defined ⟨time, 0⟩ := by
    rewrite [value.field.property]
    exact actual.1
  have fieldPoint := (congrArg (fun map : RationalMap => transform frame.map.matrix (map.eval ⟨time, 0⟩))
    value.field.property).trans actual.2
  exact ⟨value.horizontal.defined time fieldDefined,
    (congrArg (transform frame.map.matrix) (curve_point value.horizontal time fieldDefined)).trans fieldPoint⟩

/-- The finite Newton and Cayley factories preserve the same original physical initial vector.

The normalizer uses the genuine initial metric datum, and the rotation is
the retained original quadratic step at that same start. The computed
inverse frame recovers the input vector, including zero, without a supplied
field initial-value or parallelism equation.
-/
theorem Physical.initial {metric : Field} {density : RationalFunction 2} {base : RationalMap}
    {parameter : Rational} (factor : Factorization metric parameter density)
    (frozen start : Rational) {rotationStart rotationStop : Rational}
    (rotation : Prepared
      (Gram.rotation parameter frozen start) rotationStart rotationStop)
    (rotationMap : RationalMap) (rotationOriginal : rotationMap = rotation.rationalMap 0)
    (baseDefined : base.Defined ⟨start, 0⟩)
    {admitted : metric.Admitted (base.eval ⟨start, 0⟩)}
    (data : Field.Differential metric (base.eval ⟨start, 0⟩) admitted)
    (parameterMap : Pair.ParameterMap Rational data.form.determinant parameter)
    (frame : Gram.Frame data.form parameterMap (⟨1, 0⟩ : Point Rational))
    (densityOriginal : parameterMap.factor = density.eval (environment (base.eval ⟨start, 0⟩)))
    (densityDefined : density.Defined (environment (base.eval ⟨start, 0⟩)))
    (target : RationalFunction 2) (targetOriginal : target = normalizerTarget metric base data.form.matrix.a)
    (count : Nat) (normalizer : RationalFunction 2)
    (normalizerOriginal : normalizer = RationalFunction.SquareRoot.refine target count
      (RationalFunction.SquareRoot.step target (RationalFunction.constant 1)))
    (initial : Point Rational)
    (value : Physical metric density base parameter normalizer rotationMap (transform frame.map.matrix initial)) :
    value.horizontal.curve.denominatorAt start ≠ 0 ∧
      value.horizontal.curve.point start = (⟨initial.x, initial.y⟩ : Canonical) := by
  let input : Point Rational := ⟨start, 0⟩
  have normalizerOne := normalizer_initial base start baseDefined data target targetOriginal count
    normalizer normalizerOriginal
  have rotationDomain := Gram.rotation_defined factor.parameter_positive frozen start start
  have rotationDefined : rotationMap.Defined input := by
    rewrite [rotationOriginal]
    exact rotation.rationalMap_defined 0 input rotationDomain
  have rotationPoint : rotationMap.eval input = (⟨1, 0⟩ : Point Rational) := by
    rewrite [rotationOriginal, rotation.rationalMap_eval 0 input rotationDomain]
    change (⟨((Gram.rotation parameter frozen start).point start).re,
      ((Gram.rotation parameter frozen start).point start).im⟩ : Point Rational) = ⟨1, 0⟩
    rewrite [Gram.rotation_initial parameter frozen start]
    rfl
  have physical := value.point start baseDefined normalizerOne.1 rotationDefined
    data parameterMap frame densityOriginal densityDefined
  have originalPoint := coordinates_point parameter normalizer rotationMap (transform frame.map.matrix initial)
    input normalizerOne.1 rotationDefined
  dsimp only at originalPoint
  rewrite [normalizerOne.2, rotationPoint] at originalPoint
  have coordinatePoint : value.coordinate.val.eval input = transform frame.map.matrix initial :=
    (congrArg (fun map : RationalMap => map.eval input) value.coordinate.property).trans
      (originalPoint.trans (by apply Point.ext <;> simp only [Pair.mul_re, Pair.mul_im] <;> ring1))
  have framed := physical.2.trans coordinatePoint
  have recovered := congrArg (transform frame.map.inverse.matrix) framed
  rewrite [Point.Vector.transform_inverse_after, Point.Vector.transform_inverse_after] at recovered
  exact ⟨physical.1, Canonical.ext (congrArg Point.x recovered) (congrArg Point.y recovered)⟩

/-- The realized field has the same genuine finite normalizer metric quadrance in the original pointwise form. -/
theorem Physical.metric {metric : Field} {density : RationalFunction 2} {base : RationalMap}
    {parameter : Rational} (factor : Factorization metric parameter density)
    (normalizer : RationalFunction 2) (frozen start : Rational) {rotationStart rotationStop : Rational}
    (rotation : Prepared
      (Gram.rotation parameter frozen start) rotationStart rotationStop)
    (rotationMap : RationalMap) (rotationOriginal : rotationMap = rotation.rationalMap 0)
    (initial : Point Rational) (value : Physical metric density base parameter normalizer rotationMap initial)
    (time : Rational) (baseDefined : base.Defined ⟨time, 0⟩)
    (normalizerDefined : normalizer.Defined (environment (⟨time, 0⟩ : Point Rational)))
    {admitted : metric.Admitted (base.eval ⟨time, 0⟩)}
    (data : Field.Differential metric (base.eval ⟨time, 0⟩) admitted)
    (parameterMap : Pair.ParameterMap Rational data.form.determinant parameter)
    (frame : Gram.Frame data.form parameterMap (⟨1, 0⟩ : Point Rational))
    (densityOriginal : parameterMap.factor = density.eval (environment (base.eval ⟨time, 0⟩)))
    (densityDefined : density.Defined (environment (base.eval ⟨time, 0⟩))) :
    data.form.matrix.a * data.form.quadrance
      ⟨(value.horizontal.curve.point time).re, (value.horizontal.curve.point time).im⟩ =
      normalizer.eval (environment (⟨time, 0⟩ : Point Rational)) ^ 2 *
        (⟨initial.x, initial.y⟩ : Pair Rational parameter).norm := by
  let input : Point Rational := ⟨time, 0⟩
  have domain := Gram.rotation_defined factor.parameter_positive frozen start time
  have rotationDefined : rotationMap.Defined input := by
    rewrite [rotationOriginal]
    exact rotation.rationalMap_defined 0 input domain
  have rotationPoint : rotationMap.eval input =
      ⟨((Gram.rotation parameter frozen start).point time).re,
        ((Gram.rotation parameter frozen start).point time).im⟩ := by
    rewrite [rotationOriginal]
    exact rotation.rationalMap_eval 0 input domain
  have unit : (⟨(rotationMap.eval input).x, (rotationMap.eval input).y⟩ : Pair Rational parameter).norm = 1 := by
    rewrite [rotationPoint]
    exact Gram.rotation_norm factor.parameter_positive frozen start time
  have physical := value.point time baseDefined normalizerDefined rotationDefined
    data parameterMap frame densityOriginal densityDefined
  have coordinate := (congrArg (fun map : RationalMap => map.eval input) value.coordinate.property).trans
    (coordinates_point parameter normalizer rotationMap initial input normalizerDefined rotationDefined)
  have position := physical.2.trans coordinate
  have measured := congrArg (fun point : Point Rational => (⟨point.x, point.y⟩ : Pair Rational parameter).norm) position
  have pairing := frame.pairing
    (⟨(value.horizontal.curve.point time).re, (value.horizontal.curve.point time).im⟩ : Point Rational)
    (⟨(value.horizontal.curve.point time).re, (value.horizontal.curve.point time).im⟩ : Point Rational)
  have quadrance : frame.quadrance = data.form.matrix.a := by
    rewrite [frame.quadrance_eq]
    dsimp only [Gram.quadrance, Gram.pairing]
    ring1
  rewrite [quadrance] at pairing
  have normPairing :
      (⟨(transform frame.map.matrix ⟨(value.horizontal.curve.point time).re,
          (value.horizontal.curve.point time).im⟩).x,
        (transform frame.map.matrix ⟨(value.horizontal.curve.point time).re,
          (value.horizontal.curve.point time).im⟩).y⟩ : Pair Rational parameter).norm =
      data.form.matrix.a * data.form.quadrance
        ⟨(value.horizontal.curve.point time).re, (value.horizontal.curve.point time).im⟩ := pairing
  apply normPairing.symm.trans
  apply measured.trans
  dsimp only
  calc
    _ = normalizer.eval (environment input) ^ 2 *
        (((⟨(rotationMap.eval input).x, (rotationMap.eval input).y⟩ : Pair Rational parameter) *
          ⟨initial.x, initial.y⟩).norm) := by dsimp only [Pair.norm]; ring1
    _ = _ := by rewrite [Pair.norm_mul, unit]; ring1

/-- The retained physical Differential realizes the true covariant norm of the finite coframe step.

Both source and physical velocities are read from their same original
quotient Differential caches. Actual map and metric domains transport the
formal inverse-field norm without replacing either curve or its point.
-/
theorem Physical.covariant_quadrance {metric : Field} {density : RationalFunction 2} {base : RationalMap}
    {parameter : Rational} (factor : Factorization metric parameter density)
    (source : RationalMap.Horizontal base 0) (sourceDifferential : source.curve.Differential)
    (normalizer : RationalFunction 2)
    (circle : (Circle.quadratic parameter).Differential)
    (frozen start : Rational) {rotationStart rotationStop : Rational}
    (rotation : Prepared
      (Gram.rotation parameter frozen start) rotationStart rotationStop)
    (rotationMap : RationalMap) (rotationOriginal : rotationMap = rotation.rationalMap 0)
    (initial : Point Rational) (value : Physical metric density base parameter normalizer rotationMap initial)
    (time : Rational) (baseDefined : base.Defined ⟨time, 0⟩)
    (normalizerDefined : normalizer.Defined (environment (⟨time, 0⟩ : Point Rational)))
    {admitted : metric.Admitted (base.eval ⟨time, 0⟩)}
    (data : Field.Differential metric (base.eval ⟨time, 0⟩) admitted) (connection : Connection data)
    (parameterMap : Pair.ParameterMap Rational data.form.determinant parameter)
    (frame : Gram.Frame data.form parameterMap (⟨1, 0⟩ : Point Rational))
    (densityOriginal : parameterMap.factor = density.eval (environment (base.eval ⟨time, 0⟩)))
    (densityDefined : density.Defined (environment (base.eval ⟨time, 0⟩))) :
    let input : Point Rational := ⟨time, 0⟩
    let velocity : Point Rational := ⟨(sourceDifferential.tangent time).re, (sourceDifferential.tangent time).im⟩
    let position : Point Rational := ⟨(value.horizontal.curve.point time).re, (value.horizontal.curve.point time).im⟩
    let derivative : Point Rational := ⟨(value.differential.tangent time).re, (value.differential.tangent time).im⟩
    let radial := (data.firstVariation velocity).a / (2 * data.form.matrix.a)
    let angular := (frame.map.matrix.d / data.form.matrix.a) * (connection.along velocity).c
    data.form.matrix.a * data.form.quadrance (connection.covariantDerivative velocity position derivative) =
      (⟨initial.x, initial.y⟩ : Pair Rational parameter).norm *
        (((normalizer.derivative 0).eval (environment input) - radial * normalizer.eval (environment input)) ^ 2 +
          parameter * normalizer.eval (environment input) ^ 2 *
            (angular - frozen / (1 + parameter * (-frozen * (time - start) / 2) ^ 2)) ^ 2) := by
  let input : Point Rational := ⟨time, 0⟩
  have rotationDefined : rotationMap.Defined input := by
    rewrite [rotationOriginal]
    exact rotation.rationalMap_defined 0 input (Gram.rotation_defined factor.parameter_positive frozen start time)
  have coordinateDefined : value.coordinate.val.Defined input := by
    rewrite [value.coordinate.property]
    exact coordinates_defined parameter normalizer rotationMap initial input normalizerDefined rotationDefined
  have rawDefined := (inverse_field_point base value.coordinate.val input baseDefined coordinateDefined
    data parameterMap
    frame densityOriginal densityDefined value.inverse.val value.inverse.property).1
  have fieldDefined : value.field.val.Defined input := by
    rewrite [value.field.property]
    exact rawDefined
  have actual := physical_covariant_quadrance factor base normalizer circle frozen start rotation rotationMap
    rotationOriginal initial time baseDefined normalizerDefined data connection parameterMap frame
    densityOriginal densityDefined value.inverse.val value.inverse.property value.coordinate.val value.field.val
    value.coordinate.property value.field.property
  have baseJet := curve_tangent source sourceDifferential time baseDefined
  have physicalPoint := curve_point value.horizontal time fieldDefined
  have physicalJet := curve_tangent value.horizontal value.differential time fieldDefined
  dsimp only at actual ⊢
  rewrite [← baseJet, ← physicalPoint, ← physicalJet] at actual
  exact actual

/-- The original saved rational form pullback reads the true coframe angular rate on the retained source curve.

The same metric, connection expressions, scaled forms, map first bank and
horizontal quotient Differential supply every coefficient. The actual
horizontal expression keeps its own domain. Chart-origin positions and
stationary source velocities need no turning preparation or inverse map.
-/
theorem angularExpression_reading {metric : Field} {partials : Field.Expressions metric}
    {connectionExpressions : Connection.Expressions metric partials}
    {curvature : Curvature.Expressions connectionExpressions} {parameter : Rational} {density : RationalFunction 2}
    {factor : Factorization metric parameter density}
    (scaled : Scaled curvature factor) {base : RationalMap} (baseExpressions : RationalMap.Expressions base)
    (composed : VectorData (RationalFunction 2) 2)
    (composedOriginal : RationalMap.ComposedForm base scaled.forms composed)
    (pulled : VectorData (RationalFunction 2) 2)
    (pulledOriginal : pulled = RationalMap.pullbackForm baseExpressions composed)
    (expression : RationalPolynomial) (expressionOriginal : expression = (pulled.get 0).horizontal 0)
    (source : RationalMap.Horizontal base 0) (sourceDifferential : source.curve.Differential) (time : Rational)
    (baseDefined : base.Defined ⟨time, 0⟩)
    {admitted : metric.Admitted (base.eval ⟨time, 0⟩)}
    (data : Field.Differential metric (base.eval ⟨time, 0⟩) admitted)
    (retained : data.expressions = partials) (connection : Connection data)
    (differential : Connection.Differential connectionExpressions data retained connection)
    (parameterMap : Pair.ParameterMap Rational data.form.determinant parameter)
    (frame : Gram.Frame data.form parameterMap (⟨1, 0⟩ : Point Rational))
    (densityOriginal : parameterMap.factor = density.eval (environment (base.eval ⟨time, 0⟩)))
    (densityDefined : density.Defined (environment (base.eval ⟨time, 0⟩))) :
    expression.Defined (⟨time, 0⟩ : Canonical) ∧
      expression.eval ⟨time, 0⟩ =
        ⟨(frame.map.matrix.d / data.form.matrix.a) *
          (connection.along ⟨(sourceDifferential.tangent time).re, (sourceDifferential.tangent time).im⟩).c, 0⟩ := by
  let input : Point Rational := ⟨time, 0⟩
  let point := base.eval input
  let velocity : Point Rational := ⟨(sourceDifferential.tangent time).re, (sourceDifferential.tangent time).im⟩
  have formsDefined (component : Fin 2) := scaled.forms_defined point admitted densityDefined component
  have pulledDefined : (pulled.get 0).Defined (environment input) := by
    rewrite [pulledOriginal]
    exact RationalMap.pullbackForm_defined baseExpressions composedOriginal input baseDefined formsDefined 0
  have horizontalDefined : expression.Defined (⟨time, 0⟩ : Canonical) := by
    rewrite [expressionOriginal]
    exact ((pulled.get 0).horizontal_defined 0 time).mpr pulledDefined
  have pulledValue : (pulled.get 0).eval (environment input) =
      (scaled.forms.get 0).eval (environment point) *
          ((baseExpressions.first.get 0).get 0).eval (environment input) +
        (scaled.forms.get 1).eval (environment point) *
          ((baseExpressions.first.get 0).get 1).eval (environment input) := by
    rewrite [pulledOriginal]
    exact RationalMap.pullbackForm_eval baseExpressions composedOriginal input baseDefined formsDefined 0
  have sourceJet := source.tangent sourceDifferential baseExpressions time baseDefined
  have first := congrArg Basic.re sourceJet
  have last := congrArg Basic.im sourceJet
  change (sourceDifferential.tangent time).re =
    ((baseExpressions.first.get 0).get 0).eval (environment input) at first
  change (sourceDifferential.tangent time).im =
    ((baseExpressions.first.get 0).get 1).eval (environment input) at last
  have contraction : (pulled.get 0).eval (environment input) = RationalForm.value scaled.forms point velocity := by
    dsimp only [RationalForm.value]
    change _ = (sourceDifferential.tangent time).re * (scaled.forms.get 0).eval (environment point) +
      (sourceDifferential.tangent time).im * (scaled.forms.get 1).eval (environment point)
    rewrite [first, last]
    exact pulledValue.trans (by ring1)
  have actual := Scaled.forms_value (differential := differential) scaled velocity
  have frameDensity := (congrArg Matrix.d frame.first_axis_matrix).trans densityOriginal
  have scalar : (pulled.get 0).eval (environment input) =
      (frame.map.matrix.d / data.form.matrix.a) * (connection.along velocity).c := by
    rewrite [frameDensity]
    exact contraction.trans actual
  refine ⟨horizontalDefined, ?_⟩
  rewrite [expressionOriginal, RationalFunction.horizontal_eval _ 0 time pulledDefined]
  exact congrArg (fun value : Rational => (⟨value, 0⟩ : Canonical)) scalar

/-- A finite coframe step starts at the same retained previous endpoint on a genuinely joined base path.

The next initial vector is the original predecessor curve's endpoint.
The supplied base-point equation records the real path incidence; no
parallelism, preserved metric or endpoint relation is assumed for the new
field, which is computed by the original Newton and Cayley factories.
-/
theorem Physical.initial_of_endpoint {metric : Field} {density : RationalFunction 2} {base : RationalMap}
    {parameter : Rational} (factor : Factorization metric parameter density)
    (frozen start : Rational) {rotationStart rotationStop : Rational}
    (rotation : Prepared
      (Gram.rotation parameter frozen start) rotationStart rotationStop)
    (rotationMap : RationalMap) (rotationOriginal : rotationMap = rotation.rationalMap 0)
    (previousBase : RationalMap) (previous : RationalCurve) (finish : Rational)
    (previousDefined : previous.denominatorAt finish ≠ 0)
    (joined : previousBase.eval ⟨finish, 0⟩ = base.eval ⟨start, 0⟩)
    (baseDefined : base.Defined ⟨start, 0⟩)
    {admitted : metric.Admitted (base.eval ⟨start, 0⟩)}
    (data : Field.Differential metric (base.eval ⟨start, 0⟩) admitted)
    (parameterMap : Pair.ParameterMap Rational data.form.determinant parameter)
    (frame : Gram.Frame data.form parameterMap (⟨1, 0⟩ : Point Rational))
    (densityOriginal : parameterMap.factor = density.eval (environment (base.eval ⟨start, 0⟩)))
    (densityDefined : density.Defined (environment (base.eval ⟨start, 0⟩)))
    (target : RationalFunction 2) (targetOriginal : target = normalizerTarget metric base data.form.matrix.a)
    (count : Nat) (normalizer : RationalFunction 2)
    (normalizerOriginal : normalizer = RationalFunction.SquareRoot.refine target count
      (RationalFunction.SquareRoot.step target (RationalFunction.constant 1)))
    (value : Physical metric density base parameter normalizer rotationMap
      (transform frame.map.matrix ⟨(previous.point finish).re, (previous.point finish).im⟩)) :
    previousBase.eval ⟨finish, 0⟩ = base.eval ⟨start, 0⟩ ∧
      previous.denominatorAt finish ≠ 0 ∧ value.horizontal.curve.denominatorAt start ≠ 0 ∧
      value.horizontal.curve.point start = previous.point finish := by
  have actual := value.initial factor frozen start rotation rotationMap rotationOriginal baseDefined data
    parameterMap frame densityOriginal densityDefined target targetOriginal count normalizer normalizerOriginal
    ⟨(previous.point finish).re, (previous.point finish).im⟩
  exact ⟨joined, previousDefined, actual.1, actual.2⟩

end Purelib.Geometry.Plane.Metric.Connection.Transport.Step.Coframe
