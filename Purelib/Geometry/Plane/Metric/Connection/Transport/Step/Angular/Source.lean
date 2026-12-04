module
public import Purelib.Geometry.Plane.Metric.Connection.Transport.Step.Coframe

public import Purelib.Geometry.Plane.Metric.Connection.Transport.Step.Angular
public import Purelib.Integration.Program.Gaussian.Rational
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Geometry.Plane.Point.RationalMap.Curve

/-!
# Genuine rational source cells for frozen physical angular motion

The original Cayley generator is pulled through the actual affine interval
width. Its positive quadratic denominator gives explicit whole-unit bounds.
Original finite reciprocal polynomials then construct admitted source cells;
no angular period, exact ODE or desired integral is assigned.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Transport.Step.Angular

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Rational.Plane
open Purelib.Polynomial.Ascending
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)

/-- The actual affine-width pullback of the positive frozen Cayley connection coefficient. -/
@[expose] def expression (frozen width : Rational) : RationalPolynomial :=
  ⟨⟨[frozen * width]⟩, ⟨[1, 0, (frozen * width / 2) ^ 2]⟩⟩

/-- The same original numerator table reads the actual frozen coefficient times its signed interval width. -/
theorem numerator_eval (frozen width parameter : Rational) :
    Rational.Evaluation.scalarEval parameter (expression frozen width).numerator = frozen * width := by
  change frozen * width + parameter * 0 = frozen * width
  ring1

/-- The same original quadratic denominator reads one plus the genuine squared Cayley half-angle. -/
theorem denominator_eval (frozen width parameter : Rational) :
    Rational.Evaluation.scalarEval parameter (expression frozen width).denominator =
      1 + (frozen * width * parameter / 2) ^ 2 := by
  change 1 + parameter * (0 + parameter * ((frozen * width / 2) ^ 2 + parameter * 0)) = _
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- The original Cayley tables have explicit positive-denominator and numerator bounds on the whole unit interval. -/
theorem bounds (frozen width : Rational) :
    RefinementProgram.RationalBounds (expression frozen width) 1
      (1 + (frozen * width / 2) ^ 2) ((frozen * width) ^ 2) := by
  refine ⟨by decide, Arithmetic.sq_nonneg_direct _, ?_⟩
  intro parameter lower upper
  rewrite [denominator_eval, numerator_eval]
  have squared := Arithmetic.pow_le_pow_direct lower upper 2
  have paid := Arithmetic.mul_le_mul_of_nonneg_left_direct squared
    (Arithmetic.sq_nonneg_direct (frozen * width / 2))
  have denominator : (frozen * width * parameter / 2) ^ 2 =
      (frozen * width / 2) ^ 2 * parameter ^ 2 := by
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  refine ⟨?_, ?_, Fraction.Order.Basic.le_refl _⟩
  · exact (show (1 : Rational) = 1 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl _)
        (Arithmetic.sq_nonneg_direct (frozen * width * parameter / 2)))
  · rewrite [denominator]
    exact (Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl (1 : Rational)) paid).trans_eq (by ring1)

/-- The actual original rational source expression reads its same genuine signed-width Cayley coefficient. -/
theorem eval (frozen width parameter : Rational) :
    (expression frozen width).eval ⟨parameter, 0⟩ =
      (⟨frozen * width / (1 + (frozen * width * parameter / 2) ^ 2), 0⟩ : Canonical) := by
  have positive : 0 < 1 + (frozen * width * parameter / 2) ^ 2 :=
    Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide) (Arithmetic.sq_nonneg_direct _)
  have defined : Rational.Evaluation.scalarEval parameter (expression frozen width).denominator ≠ 0 := by
    rewrite [denominator_eval]
    exact positive.ne'
  have reading := (expression frozen width).eval_scalar parameter defined
  rewrite [numerator_eval, denominator_eval] at reading
  exact reading

/-- Adopt supplied original Cayley tables in the original finite reciprocal source constructor.

The numerator and signed width are retained scalars. Actual positive whole-
unit denominator bounds derive the original program, whose reciprocal,
residual, schedule and polynomial stages are constructed by `ofRational`.
-/
def ofExpression (frozen width : Rational) (retained : RationalPolynomial)
    (original : retained = expression frozen width) : RefinementProgram :=
  RefinementProgram.ofRational retained 1 (1 + (frozen * width / 2) ^ 2) ((frozen * width) ^ 2)
    (original.symm ▸ bounds frozen width)

/-- The same original Cayley program retains its actual squared frozen-span source payment scale. -/
theorem ofExpression_errorScale (frozen width : Rational) (retained : RationalPolynomial)
    (original : retained = expression frozen width) :
    (ofExpression frozen width retained original).errorScale = 4 * (frozen * width) ^ 2 := by
  change (RefinementProgram.ofRational retained 1 (1 + (frozen * width / 2) ^ 2) ((frozen * width) ^ 2)
    (original.symm ▸ bounds frozen width)).errorScale = _
  rewrite [RefinementProgram.ofRational_errorScale]
  rewrite [show (1 : Rational)⁻¹ = 1 by decide]
  ring1

/-- The original constructed singleton stages admit the actual Cayley coefficient throughout their whole unit cell. -/
theorem ofExpression_admits (frozen width : Rational) (retained : RationalPolynomial)
    (original : retained = expression frozen width) :
    (ofExpression frozen width retained original).Admits (fun parameter =>
      (⟨frozen * width / (1 + (frozen * width * parameter / 2) ^ 2), 0⟩ : Canonical)) := by
  have actual := RefinementProgram.ofRational_admits retained 1
    (1 + (frozen * width / 2) ^ 2) ((frozen * width) ^ 2) (original.symm ▸ bounds frozen width)
  apply actual.congr
  intro parameter _ _
  rewrite [original]
  exact eval frozen width parameter

/-- Admit an actual supplied program through its erased original constructor equation and retained Cayley tables. -/
theorem admits (program : RefinementProgram) (frozen width : Rational) (retained : RationalPolynomial)
    (expressionOriginal : retained = expression frozen width)
    (programOriginal : program = ofExpression frozen width retained expressionOriginal) :
    program.Admits (fun parameter =>
      (⟨frozen * width / (1 + (frozen * width * parameter / 2) ^ 2), 0⟩ : Canonical)) := by
  cases programOriginal
  exact ofExpression_admits frozen width retained expressionOriginal

namespace Quadratic

/-- The signed frozen-span source retains its original positive quadratic norm parameter. -/
@[expose] def expression (determinant frozen width : Rational) : RationalPolynomial :=
  ⟨⟨[frozen * width]⟩, ⟨[1, 0, determinant * (frozen * width / 2) ^ 2]⟩⟩

/-- The actual numerator reads its original frozen coefficient times the signed interval span. -/
theorem numerator_eval (determinant frozen width parameter : Rational) :
    Rational.Evaluation.scalarEval parameter (expression determinant frozen width).numerator = frozen * width := by
  change frozen * width + parameter * 0 = frozen * width
  ring1

/-- The actual denominator reads one plus the same norm parameter times its squared Cayley half-angle. -/
theorem denominator_eval (determinant frozen width parameter : Rational) :
    Rational.Evaluation.scalarEval parameter (expression determinant frozen width).denominator =
      1 + determinant * (frozen * width * parameter / 2) ^ 2 := by
  change 1 + parameter * (0 + parameter * (determinant * (frozen * width / 2) ^ 2 + parameter * 0)) = _
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- Positive norm parameter supplies actual whole-cell denominator and numerator bounds for either span sign. -/
theorem bounds (determinant : Rational) (positive : 0 < determinant) (frozen width : Rational) :
    RefinementProgram.RationalBounds (expression determinant frozen width) 1
      (1 + determinant * (frozen * width / 2) ^ 2) ((frozen * width) ^ 2) := by
  refine ⟨by decide, Arithmetic.sq_nonneg_direct _, ?_⟩
  intro parameter lower upper
  rewrite [denominator_eval, numerator_eval]
  have squared := Arithmetic.pow_le_pow_direct lower upper 2
  have nonnegative := Arithmetic.mul_nonneg_direct positive.le
    (Arithmetic.sq_nonneg_direct (frozen * width / 2))
  have paid := Arithmetic.mul_le_mul_of_nonneg_left_direct squared nonnegative
  have denominator : determinant * (frozen * width * parameter / 2) ^ 2 =
      (determinant * (frozen * width / 2) ^ 2) * parameter ^ 2 := by
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  refine ⟨?_, ?_, Fraction.Order.Basic.le_refl _⟩
  · exact (show (1 : Rational) = 1 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl _)
        (Arithmetic.mul_nonneg_direct positive.le
          (Arithmetic.sq_nonneg_direct (frozen * width * parameter / 2))))
  · rewrite [denominator]
    exact (Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl (1 : Rational)) paid).trans_eq (by ring1)

/-- The retained actual rational expression reads its original parameter-valued signed frozen generator. -/
theorem eval (determinant : Rational) (positive : 0 < determinant) (frozen width parameter : Rational) :
    (expression determinant frozen width).eval ⟨parameter, 0⟩ =
      (⟨frozen * width / (1 + determinant * (frozen * width * parameter / 2) ^ 2), 0⟩ : Canonical) := by
  have denominatorPositive : 0 < 1 + determinant * (frozen * width * parameter / 2) ^ 2 :=
    Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide)
      (Arithmetic.mul_nonneg_direct positive.le (Arithmetic.sq_nonneg_direct _))
  have defined : Rational.Evaluation.scalarEval parameter
      (expression determinant frozen width).denominator ≠ 0 := by
    rewrite [denominator_eval]
    exact denominatorPositive.ne'
  have reading := (expression determinant frozen width).eval_scalar parameter defined
  rewrite [numerator_eval, denominator_eval] at reading
  exact reading

/-- Construct the original finite reciprocal programme from supplied actual positive-parameter Cayley tables.

The signed numerator, norm parameter and interval span remain retained inputs.
Whole-cell denominator floor one and the derived upper bound feed the original
ofRational constructor; no integral, period or winding value is assigned.
-/
def ofExpression (determinant : Rational) (positive : 0 < determinant) (frozen width : Rational)
    (retained : RationalPolynomial) (original : retained = expression determinant frozen width) : RefinementProgram :=
  RefinementProgram.ofRational retained 1 (1 + determinant * (frozen * width / 2) ^ 2) ((frozen * width) ^ 2)
    (original.symm ▸ bounds determinant positive frozen width)

/-- The positive-parameter source keeps the same actual squared frozen-span error payment scale. -/
theorem ofExpression_errorScale (determinant : Rational) (positive : 0 < determinant) (frozen width : Rational)
    (retained : RationalPolynomial) (original : retained = expression determinant frozen width) :
    (ofExpression determinant positive frozen width retained original).errorScale = 4 * (frozen * width) ^ 2 := by
  change (RefinementProgram.ofRational retained 1 (1 + determinant * (frozen * width / 2) ^ 2)
    ((frozen * width) ^ 2) (original.symm ▸ bounds determinant positive frozen width)).errorScale = _
  rewrite [RefinementProgram.ofRational_errorScale]
  rewrite [show (1 : Rational)⁻¹ = 1 by decide]
  ring1

/-- The original supplied finite programme admits its genuine parameter-valued generator on the entire unit cell. -/
theorem ofExpression_admits (determinant : Rational) (positive : 0 < determinant) (frozen width : Rational)
    (retained : RationalPolynomial) (original : retained = expression determinant frozen width) :
    (ofExpression determinant positive frozen width retained original).Admits (fun parameter =>
      (⟨frozen * width / (1 + determinant * (frozen * width * parameter / 2) ^ 2), 0⟩ : Canonical)) := by
  have actual := RefinementProgram.ofRational_admits retained 1
    (1 + determinant * (frozen * width / 2) ^ 2) ((frozen * width) ^ 2)
      (original.symm ▸ bounds determinant positive frozen width)
  apply actual.congr
  intro parameter _ _
  rewrite [original]
  exact eval determinant positive frozen width parameter

/-- Adopt a supplied same-owner programme through its erased constructor equation and original Cayley table. -/
theorem admits (program : RefinementProgram) (determinant : Rational) (positive : 0 < determinant)
    (frozen width : Rational) (retained : RationalPolynomial)
    (expressionOriginal : retained = expression determinant frozen width)
    (programOriginal : program = ofExpression determinant positive frozen width retained expressionOriginal) :
    program.Admits (fun parameter =>
      (⟨frozen * width / (1 + determinant * (frozen * width * parameter / 2) ^ 2), 0⟩ : Canonical)) := by
  cases programOriginal
  exact ofExpression_admits determinant positive frozen width retained expressionOriginal

/-- At norm parameter one the complete new coefficient table is the original signed-span Cayley table. -/
theorem expression_one (frozen width : Rational) : expression 1 frozen width = Angular.expression frozen width := by
  apply congrArg₂ RationalPolynomial.mk
  · rfl
  · rewrite [Fraction.Field.one_mul]
    rfl

/-- At parameter one the complete programme agrees with the original constructor, including its finite caches. -/
theorem ofExpression_one (positive : (0 : Rational) < 1) (frozen width : Rational)
    (retained : RationalPolynomial) (original : retained = expression 1 frozen width) :
    ofExpression 1 positive frozen width retained original =
      Angular.ofExpression frozen width retained (original.trans (expression_one frozen width)) := by
  have factory (left right : Rational) (same : left = right)
      (leftBounds : RefinementProgram.RationalBounds retained 1 left ((frozen * width) ^ 2))
      (rightBounds : RefinementProgram.RationalBounds retained 1 right ((frozen * width) ^ 2)) :
      RefinementProgram.ofRational retained 1 left ((frozen * width) ^ 2) leftBounds =
        RefinementProgram.ofRational retained 1 right ((frozen * width) ^ 2) rightBounds := by
    cases same
    rfl
  dsimp only [ofExpression, Angular.ofExpression]
  apply factory
  exact congrArg (fun value : Rational => 1 + value)
    (Fraction.Field.one_mul ((frozen * width / 2) ^ 2))

/-- The supplied frozen source admits the actual negative angular form of its retained normalized coordinate curve.

The affine time substitution keeps its true signed width. All original map,
scale and curve domains hold at the same source times; the source polynomial
and both formal quotient-derivative banks remain the supplied cached objects.
The coefficient sign follows from the actual rotation and radial-normalizer
identities, without a source balance, period or winding premise.
-/
theorem admits_normalized (program : RefinementProgram) (determinant : Rational) (positive : 0 < determinant)
    (frozen start width : Rational) (retained : RationalPolynomial)
    (expressionOriginal : retained = expression determinant frozen width)
    (programOriginal : program = ofExpression determinant positive frozen width retained expressionOriginal)
    (circle : (Circle.quadratic determinant).Differential)
    {scale : RationalFunction 2} {map : RationalMap}
    (path : RationalMap.Horizontal map 0) (source : path.curve.Differential) (initial : Rational)
    (normalizer : RationalMap.Horizontal (Step.normalizerMap scale map initial) 0)
    (normalizerDifferential : normalizer.curve.Differential)
    {rotationCurve : RationalCurve} (rotationOriginal : rotationCurve = Gram.rotation determinant frozen start)
    (rotationDifferential : rotationCurve.Differential)
    {target : RationalCurve} (targetOriginal : target = normalizer.curve.mul rotationCurve)
    (differential : target.Differential)
    (mapDefined : ∀ parameter, 0 ≤ parameter → parameter ≤ 1 → map.Defined ⟨start + width * parameter, 0⟩)
    (scaleDefined : ∀ parameter, 0 ≤ parameter → parameter ≤ 1 →
      scale.Defined (Point.environment (map.eval ⟨start + width * parameter, 0⟩)))
    (scaleNonzero : ∀ parameter, 0 ≤ parameter → parameter ≤ 1 →
      scale.eval (Point.environment (map.eval ⟨start + width * parameter, 0⟩)) ≠ 0)
    (initialNonzero : initial ≠ 0) :
    program.Admits (fun parameter => (⟨-width * Turn.Differential.eta
      (⟨(target.point (start + width * parameter)).re,
        (target.point (start + width * parameter)).im⟩ : Pair Rational determinant)
      ⟨(differential.tangent (start + width * parameter)).re,
        (differential.tangent (start + width * parameter)).im⟩, 0⟩ : Canonical)) := by
  apply (admits program determinant positive frozen width retained expressionOriginal programOriginal).congr
  intro parameter lower upper
  have angular := Gram.normalized_turning positive circle path source initial frozen start normalizer
    normalizerDifferential rotationOriginal rotationDifferential targetOriginal differential
      (start + width * parameter) (mapDefined parameter lower upper) (scaleDefined parameter lower upper)
        (scaleNonzero parameter lower upper) initialNonzero
  rewrite [angular]
  have argument : (-frozen * (start + width * parameter - start) / 2) ^ 2 =
      (frozen * width * parameter / 2) ^ 2 := by
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  rewrite [argument]
  apply Canonical.ext
  · change frozen * width / (1 + determinant * (frozen * width * parameter / 2) ^ 2) =
      -width * (-frozen / (1 + determinant * (frozen * width * parameter / 2) ^ 2))
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  · rfl

open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Metric renaming Gram → GramForm

/-- The original signed-span source coefficient measures the genuine physical field's covariant residual.

The same original normalizer, rotation and physical quotient Differential
supply the metric derivative. The retained Cayley expression reads its
actual unit-cell coefficient. Both signed and zero widths are allowed;
no division by the interval width or prescribed residual is required.
-/
theorem physical_covariant_residual {form : GramForm Rational} (positive : form.Positive)
    (circle : (Circle.quadratic form.determinant).Differential)
    {scale : RationalFunction 2} {map : RationalMap}
    (path : RationalMap.Horizontal map 0) (source : path.curve.Differential) (initial : Rational)
    (normalizer : RationalMap.Horizontal (Step.normalizerMap scale map initial) 0)
    {normalizerStart normalizerStop : Rational}
    (normalizerPrepared : RationalCurve.Turning.Prepared normalizer.curve normalizerStart normalizerStop)
    (frozen start width : Rational) {stop : Rational}
    (rotation : RationalCurve.Turning.Prepared (Step.Gram.rotation form.determinant frozen start) start stop)
    (vector : Point Rational)
    (target : RationalMap.Horizontal
      (Step.Gram.physicalMap form (normalizerPrepared.rationalMap 0) (rotation.rationalMap 0) vector) 0)
    (differential : target.curve.Differential)
    (retained : RationalPolynomial) (expressionOriginal : retained = expression form.determinant frozen width)
    (parameter : Rational)
    {point : Point Rational}
    {admitted : (Metric.Field.conformalGram form (RationalFunction.mul scale scale)).Admitted point}
    {data : Metric.Field.Differential (Metric.Field.conformalGram form (RationalFunction.mul scale scale))
      point admitted}
    (connection : Metric.Connection data) (pointOriginal : point = map.eval ⟨start + width * parameter, 0⟩)
    (mapDefined : map.Defined ⟨start + width * parameter, 0⟩)
    (scaleDefined : scale.Defined (Point.environment (map.eval ⟨start + width * parameter, 0⟩)))
    (nonzero : scale.eval (Point.environment (map.eval ⟨start + width * parameter, 0⟩)) ≠ 0) :
    let time := start + width * parameter
    let velocity := source.tangent time
    let position := target.curve.point time
    let derivative := differential.tangent time
    width ^ 2 * data.form.quadrance (connection.covariantDerivative ⟨velocity.re, velocity.im⟩
      ⟨position.re, position.im⟩ ⟨derivative.re, derivative.im⟩) =
        initial ^ 2 * form.determinant * form.quadrance vector *
          ((⟨width * Conformal.Square.Gram.angular form scale (map.eval ⟨time, 0⟩)
            ⟨velocity.re, velocity.im⟩, 0⟩ : Canonical) - retained.eval ⟨parameter, 0⟩).normSq := by
  have physical := Step.Gram.physical_covariant_quadrance positive path source initial normalizer
    normalizerPrepared rotation vector target differential (start + width * parameter) connection
    pointOriginal mapDefined scaleDefined nonzero
    (Step.Gram.rotation_defined positive.2 frozen start (start + width * parameter))
  dsimp only at physical ⊢
  rewrite [Step.Gram.rotation_defect_norm positive.2 circle] at physical
  have half : (-frozen * (start + width * parameter - start) / 2) ^ 2 =
      (frozen * width * parameter / 2) ^ 2 := by
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  rewrite [half] at physical
  rewrite [physical, expressionOriginal, eval form.determinant positive.2 frozen width parameter]
  dsimp only [Canonical.normSq, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im]
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  ring1

section Turning

open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)

/-- The same original source admits the signed angular coefficient of the actual coframe-coordinate field.

The genuine coordinate quotient jets cancel the retained scalar normalizer.
Original rotation jets then recover the frozen Cayley integrand on the
supplied signed affine interval; zero width needs no separate construction.
-/
theorem admits_coordinates (program : RefinementProgram) (determinant : Rational) (positive : 0 < determinant)
    (frozen start width : Rational) (retained : RationalPolynomial)
    (expressionOriginal : retained = expression determinant frozen width)
    (programOriginal : program = ofExpression determinant positive frozen width retained expressionOriginal)
    (circle : (Circle.quadratic determinant).Differential) (normalizer : RationalFunction 2)
    {rotationCurve : RationalCurve} (curveOriginal : rotationCurve = Gram.rotation determinant frozen start)
    {rotationStart rotationStop : Rational} (rotation : Prepared rotationCurve rotationStart rotationStop)
    (rotationMap : RationalMap) (rotationOriginal : rotationMap = rotation.rationalMap 0)
    (initial : Point Rational) (coordinateMap : RationalMap)
    (coordinateOriginal : coordinateMap = Coframe.coordinates determinant normalizer rotationMap initial)
    (horizontal : RationalMap.Horizontal coordinateMap 0) (differential : horizontal.curve.Differential)
    (first : RationalMap.FirstDerivatives) (equations : RationalMap.FirstDerivatives.Equations coordinateMap first)
    (normalizerDefined : ∀ parameter, 0 ≤ parameter → parameter ≤ 1 →
      normalizer.Defined (Point.environment (⟨start + width * parameter, 0⟩ : Point Rational)))
    (normalizerNonzero : ∀ parameter, 0 ≤ parameter → parameter ≤ 1 →
      normalizer.eval (Point.environment (⟨start + width * parameter, 0⟩ : Point Rational)) ≠ 0)
    (initialNonzero : (⟨initial.x, initial.y⟩ : Pair Rational determinant) ≠ 0) :
    program.Admits (fun parameter => (⟨-width * Turn.Differential.eta
      (⟨(horizontal.curve.point (start + width * parameter)).re,
        (horizontal.curve.point (start + width * parameter)).im⟩ : Pair Rational determinant)
      ⟨(differential.tangent (start + width * parameter)).re,
        (differential.tangent (start + width * parameter)).im⟩, 0⟩ : Canonical)) := by
  apply (admits program determinant positive frozen width retained expressionOriginal programOriginal).congr
  intro parameter lower upper
  let time := start + width * parameter
  have defined : rotationCurve.denominatorAt time ≠ 0 := by
    rewrite [curveOriginal]
    exact Gram.rotation_defined positive frozen start time
  have pointOriginal := congrArg (fun curve : RationalCurve => curve.point time) curveOriginal
  have nonzero : rotation.position determinant time ≠ 0 := by
    dsimp only [Prepared.position]
    rewrite [pointOriginal, Gram.rotation_point]
    exact Circle.quadratic_point_nonzero positive _
  have angular := Coframe.coordinates_turning positive normalizer rotation rotationMap rotationOriginal initial
    coordinateMap coordinateOriginal horizontal differential first equations time defined
    (normalizerDefined parameter lower upper) (normalizerNonzero parameter lower upper) nonzero initialNonzero
  have rate := Gram.rotation_turning positive circle frozen start (rotation.differential.cast curveOriginal) time
  rewrite [RationalCurve.Differential.cast_tangent, ← pointOriginal] at rate
  change Turn.Differential.eta (rotation.position determinant time) (rotation.tangent determinant time) = _ at rate
  rewrite [angular, rate]
  have argument : (-frozen * (start + width * parameter - start) / 2) ^ 2 =
      (frozen * width * parameter / 2) ^ 2 := by
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  dsimp only [time]
  rewrite [argument]
  apply Canonical.ext
  · change frozen * width / (1 + determinant * (frozen * width * parameter / 2) ^ 2) =
      -width * (-frozen / (1 + determinant * (frozen * width * parameter / 2) ^ 2))
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  · rfl

/-- The retained negative source view admits the true signed-interval turning coefficient of its actual Cayley curve.

The supplied preparation retains its original quotient Differential and
cleared polynomial edge. Its genuine curve factory, signed interval width
and the positive quadratic-circle Differential derive the turning form.
The source programme remains the same original reciprocal construction;
neither endpoint phases nor a winding or period equality is assumed.
-/
theorem admits_rotation (program : RefinementProgram) (determinant : Rational) (positive : 0 < determinant)
    (frozen first last width : Rational) (widthOriginal : width = last - first)
    (retained : RationalPolynomial) (expressionOriginal : retained = expression determinant frozen width)
    (programOriginal : program = ofExpression determinant positive frozen width retained expressionOriginal)
    {curve : RationalCurve} (curveOriginal : curve = Gram.rotation determinant frozen first)
    (prepared : Prepared curve first last) (circle : (Circle.quadratic determinant).Differential) :
    (program.scale (-1)).Admits (prepared.turningCoefficient determinant) := by
  have source := admits program determinant positive frozen width retained expressionOriginal programOriginal
  apply (source.scale (-1)).congr
  intro parameter _ _
  let time := first + (last - first) * parameter
  have turning := Gram.rotation_turning positive circle frozen first
    (prepared.differential.cast curveOriginal) time
  rewrite [RationalCurve.Differential.cast_tangent] at turning
  have pointOriginal : curve.point time = (Gram.rotation determinant frozen first).point time :=
    congrArg (fun original : RationalCurve => original.point time) curveOriginal
  rewrite [← pointOriginal] at turning
  dsimp only [Prepared.turningCoefficient, Prepared.position, Prepared.tangent]
  rewrite [turning, widthOriginal]
  have argument : (-frozen * (first + (last - first) * parameter - first) / 2) ^ 2 =
      (frozen * (last - first) * parameter / 2) ^ 2 := by
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  rewrite [argument]
  apply Canonical.ext
  · change (-1 : Rational) * (frozen * (last - first) /
      (1 + determinant * (frozen * (last - first) * parameter / 2) ^ 2)) - 0 * 0 =
        (last - first) * (-frozen / (1 + determinant * (frozen * (last - first) * parameter / 2) ^ 2))
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  · change (-1 : Rational) * 0 + 0 * _ = 0
    ring1

end Turning

end Quadratic

end Purelib.Geometry.Plane.Metric.Connection.Transport.Step.Angular
