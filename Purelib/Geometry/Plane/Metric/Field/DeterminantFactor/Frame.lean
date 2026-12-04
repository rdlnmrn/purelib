module
import Purelib.RationalFunctions.Multivariate.Differential

public import Purelib.Geometry.Plane.Metric.Field.DeterminantFactor
public import Purelib.Geometry.Plane.Metric.Field.Conformal
public import Purelib.Geometry.Plane.Metric.Frame
public import Purelib.LinearAlgebra.Coordinates2.Matrix.Interpolation
import Purelib.Geometry.Plane.Metric.Field
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Algebra.Quadratic.Pair.Parameter
import Purelib.LinearAlgebra.Coordinates2.Matrix
import Purelib.Tactic.Ring
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions

/-!
# Original supplied determinant densities as retained metric frame factors

The supplied density at the original admitted metric point gives an actual
parameter map for its same Gram cache. The original coordinate axis and first
coefficient supply the existing frame's positive cached quadrance.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Field.DeterminantFactor

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Data.Rat.Fraction.Order
open Point.Vector (transform)

variable {metric : Field} {parameter : Rational} {density : Purelib.RationalFunctions.Multivariate.RationalFunction 2}
variable {point : Point Rational} {admitted : metric.Admitted point}

/-- The original supplied positive density is the parameter-map factor for the same admitted metric Gram cache.

The original metric, point, admission and exact determinant-factor witness
remain inputs. Its actual determinant identity supplies the parameter law;
the original positive density supplies the same nonzero retained factor.
-/
@[expose] def parameterMap (factor : DeterminantFactor metric parameter density)
    (data : Field.Differential metric point admitted) : Pair.ParameterMap Rational data.form.determinant parameter :=
  let value := density.eval (Point.environment point)
  ⟨value, factor.density_ne_zero point admitted,
    (congrArg Gram.determinant data.form_eq).trans (factor.eval point admitted)⟩

/-- Construct the existing original coordinate frame from the supplied density and cached first coefficient.

The original Gram cache, supplied parameter map and first coordinate axis
remain indices of `Gram.Frame`. Its actual first coefficient is adopted
as the positive quadrance cache, and its map uses the same retained density
factor. No new frame or coefficient owner is introduced.
-/
@[expose] def frame (factor : DeterminantFactor metric parameter density)
    (data : Field.Differential metric point admitted) :
    Gram.Frame data.form (factor.parameterMap data) (⟨1, 0⟩ : Point Rational) :=
  Gram.Frame.ofQuadrance (factor.parameterMap data) (factor.density_positive point admitted)
    ⟨1, 0⟩ data.form.matrix.a (by
      dsimp only [Gram.quadrance, Gram.pairing]
      ring1) data.positive.1

/-- The same original frame adopts the first coefficient cache as its actual retained quadrance. -/
theorem frame_quadrance (factor : DeterminantFactor metric parameter density)
    (data : Field.Differential metric point admitted) : (factor.frame data).quadrance = data.form.matrix.a := rfl

/-- The original coordinate frame reads the original metric's first row and same supplied density cache.

The original `Gram.Frame` map remains the owner. Its matrix uses the same
metric first row and retained parameter-map factor, preserving the original
point, metric, parameter certificate and axis.
-/
theorem frame_matrix (factor : DeterminantFactor metric parameter density)
    (data : Field.Differential metric point admitted)
    (originalFrame : Gram.Frame data.form (factor.parameterMap data) (⟨1, 0⟩ : Point Rational)) :
    originalFrame.map.matrix = ⟨data.form.matrix.a, data.form.matrix.b, 0, (factor.parameterMap data).factor⟩ := by
  exact originalFrame.first_axis_matrix

/-- A conformal metric's actual supplied coordinate frame is the same positive density times the identity.

The original Gram cache, determinant factor, frame map and coordinate axis
remain indexed inputs. This reads the actual original conformal coefficients;
it constructs neither a replacement frame nor a new parameter map.
-/
theorem frame_matrix_conformal {density : Purelib.RationalFunctions.Multivariate.RationalFunction 2}
    (factor : DeterminantFactor (conformal density) 1 density) {point : Point Rational}
    {admitted : (conformal density).Admitted point}
    (data : Field.Differential (conformal density) point admitted)
    (originalFrame : Gram.Frame data.form (factor.parameterMap data) (⟨1, 0⟩ : Point Rational)) :
    originalFrame.map.matrix = Matrix.scalarScale (density.eval (Point.environment point)) Matrix.identity := by
  rewrite [factor.frame_matrix data originalFrame]
  change (⟨data.form.matrix.a, data.form.matrix.b, 0, density.eval (Point.environment point)⟩ : Matrix Rational) = _
  rewrite [data.form_eq, Conformal.formAt]
  apply Matrix.ext <;> dsimp only [Gram.ofCoefficients, Gram.ofMatrix, Matrix.scalarScale, Matrix.identity] <;> ring1

/-- A supplied conformal ray frame reads the original density times its actual axis-coordinate rotation.

The metric differential, determinant factor and original `Gram.Frame` keep
their actual owners. The axis can vary with a retained curve or chart point;
this law neither constructs another frame nor changes the canonical chart
transition coordinates. A unit axis gives a genuine rotation, while its
nonzero quadrance remains the original frame's certified cache.
-/
theorem frame_matrix_axis_conformal {density : Purelib.RationalFunctions.Multivariate.RationalFunction 2}
    (factor : DeterminantFactor (conformal density) 1 density) {point : Point Rational}
    {admitted : (conformal density).Admitted point}
    (data : Field.Differential (conformal density) point admitted) (axis : Point Rational)
    (originalFrame : Gram.Frame data.form (factor.parameterMap data) axis) :
    originalFrame.map.matrix = Matrix.scalarScale (density.eval (Point.environment point))
      ⟨axis.x, axis.y, -axis.y, axis.x⟩ := by
  rewrite [originalFrame.map_eq]
  apply Matrix.ext
  · change data.form.matrix.a * axis.x + data.form.matrix.c * axis.y = _
    rewrite [data.form_eq, Conformal.formAt]
    dsimp only [Gram.ofCoefficients, Gram.ofMatrix, Matrix.scalarScale]
    ring1
  · change data.form.matrix.b * axis.x + data.form.matrix.d * axis.y = _
    rewrite [data.form_eq, Conformal.formAt]
    dsimp only [Gram.ofCoefficients, Gram.ofMatrix, Matrix.scalarScale]
    ring1
  · change -(density.eval (Point.environment point)) * axis.y =
      density.eval (Point.environment point) * (-axis.y)
    ring1
  · rfl

/-- An actual diagonal metric frame scales each selected coordinate by its retained positive factor.

The original metric differential, determinant factor and supplied coordinate
frame remain indices. A zero actual off-diagonal cache identifies the first
coordinate factor with the cached metric coefficient and the second with
the same original supplied density.
-/
theorem frame_coordinate (factor : DeterminantFactor metric parameter density)
    (data : Field.Differential metric point admitted)
    (originalFrame : Gram.Frame data.form (factor.parameterMap data) (⟨1, 0⟩ : Point Rational))
    (diagonal : data.form.matrix.b = 0) (vector : Point Rational) (imaginary : Bool) :
    (if imaginary then (transform originalFrame.map.matrix vector).y
      else (transform originalFrame.map.matrix vector).x) =
      (if imaginary then (factor.parameterMap data).factor else data.form.matrix.a) *
        (if imaginary then vector.y else vector.x) := by
  rewrite [factor.frame_matrix data originalFrame]
  cases imaginary with
  | false =>
      change data.form.matrix.a * vector.x + data.form.matrix.b * vector.y = data.form.matrix.a * vector.x
      rewrite [diagonal, zero_mul, add_zero]
      rfl
  | true =>
      change 0 * vector.x + (factor.parameterMap data).factor * vector.y = _
      rewrite [zero_mul, zero_add]
      rfl

/-- Genuine coordinate products persist under the same actual positive diagonal metric frame.

Both positive scale factors come from the retained original admission and
determinant-factor certificate. The pivot and vector remain unchanged, so
this transports actual whole-path half-plane evidence pointwise without
replacing a path or choosing a winding.
-/
theorem frame_coordinate_product_positive (factor : DeterminantFactor metric parameter density)
    (data : Field.Differential metric point admitted)
    (originalFrame : Gram.Frame data.form (factor.parameterMap data) (⟨1, 0⟩ : Point Rational))
    (diagonal : data.form.matrix.b = 0) (vector : Point Rational) (imaginary : Bool)
    (pivot : Rational) (positive : 0 < pivot * (if imaginary then vector.y else vector.x)) :
    0 < pivot * (if imaginary then (transform originalFrame.map.matrix vector).y
      else (transform originalFrame.map.matrix vector).x) := by
  have scalePositive : 0 < (if imaginary then (factor.parameterMap data).factor else data.form.matrix.a) := by
    cases imaginary with
    | false => exact data.positive.1
    | true => exact factor.density_positive point admitted
  rewrite [factor.frame_coordinate data originalFrame diagonal vector imaginary]
  exact (Arithmetic.mul_pos_direct scalePositive positive).trans_eq (by ring1)

/-- The same actual canonical metric frame has a quantitative nonzero identity interpolation.

Both diagonal floors concern the supplied original first coefficient and
positive density. The retained off-diagonal coefficient is unrestricted;
the canonical frame's genuine zero lower-left entry supplies the sign law.
The same actual matrix and vector remain the interpolation parents.
-/
theorem frame_interpolation_normSq_lower (factor : DeterminantFactor metric parameter density)
    (data : Field.Differential metric point admitted)
    (originalFrame : Gram.Frame data.form (factor.parameterMap data) (⟨1, 0⟩ : Point Rational))
    (vector : Point Rational) (time lowerA lowerD vectorFloor upper : Rational)
    (inside : 0 ≤ time ∧ time ≤ 1) (nonnegativeA : 0 ≤ lowerA) (nonnegativeD : 0 ≤ lowerD)
    (identityA : lowerA ≤ 1) (identityD : lowerD ≤ 1)
    (diagonalA : lowerA ≤ data.form.matrix.a) (diagonalD : lowerD ≤ (factor.parameterMap data).factor)
    (vectorNonnegative : 0 ≤ vectorFloor) (vectorLower : vectorFloor ≤ vector.x ^ 2 + vector.y ^ 2)
    (bounded : data.form.matrix.a ^ 2 + data.form.matrix.b ^ 2 + (factor.parameterMap data).factor ^ 2 ≤ upper) :
    (lowerA * lowerD) ^ 2 * vectorFloor / (2 + upper) ≤
      (transform (Matrix.identityInterpolation originalFrame.map.matrix time) vector).x ^ 2 +
        (transform (Matrix.identityInterpolation originalFrame.map.matrix time) vector).y ^ 2 := by
  have original := factor.frame_matrix data originalFrame
  have first : lowerA ≤ originalFrame.map.matrix.a :=
    diagonalA.trans_eq (congrArg Matrix.a original).symm
  have last : lowerD ≤ originalFrame.map.matrix.d :=
    diagonalD.trans_eq (congrArg Matrix.d original).symm
  have crossed : originalFrame.map.matrix.b * originalFrame.map.matrix.c ≤ 0 := by
    rewrite [original]
    exact (show data.form.matrix.b * (0 : Rational) = 0 from mul_zero _).le
  have coefficients : originalFrame.map.matrix.a ^ 2 + originalFrame.map.matrix.b ^ 2 +
      originalFrame.map.matrix.c ^ 2 + originalFrame.map.matrix.d ^ 2 ≤ upper := by
    have reading : originalFrame.map.matrix.a ^ 2 + originalFrame.map.matrix.b ^ 2 +
        originalFrame.map.matrix.c ^ 2 + originalFrame.map.matrix.d ^ 2 =
          data.form.matrix.a ^ 2 + data.form.matrix.b ^ 2 + (factor.parameterMap data).factor ^ 2 := by
      rewrite [original]
      ring1
    exact reading.trans_le bounded
  exact Matrix.identityInterpolation_normSq_lower originalFrame.map.matrix vector time lowerA lowerD vectorFloor upper
    inside nonnegativeA nonnegativeD identityA identityD first last crossed vectorNonnegative vectorLower coefficients

namespace On

variable {domain : Point Rational → Prop}

/-- Adopt a supplied actual density reading as the original point's parameter-map factor.

The original differential and coefficient identity remain indices. The
value equation ties the retained scalar cache to the same density at this
point; the original parameter map consumes that cache without evaluation.
-/
def parameterMapOfValue (factor : On metric parameter density domain)
    (data : Field.Differential metric point admitted) (inside : domain point)
    (value : Rational) (value_original : value = density.eval (Point.environment point)) :
    Pair.ParameterMap Rational data.form.determinant parameter :=
  Pair.ParameterMap.ofFactor value (value_original ▸ factor.density_ne_zero point admitted inside)
    ((congrArg Gram.determinant data.form_eq).trans
      ((factor.eval point admitted inside).trans (congrArg (fun scalar => scalar * scalar * parameter)
        value_original.symm)))

/-- Construct the original parameter map from a genuine local density reading at the same metric point.

The retained original Gram differential and finite factorization supply the
same parameter equation. Only membership in the actual local domain is
added; no globally positive extension of the density is constructed.
-/
def parameterMap (factor : On metric parameter density domain)
    (data : Field.Differential metric point admitted) (inside : domain point) :
    Pair.ParameterMap Rational data.form.determinant parameter :=
  parameterMapOfValue factor data inside (density.eval (Point.environment point)) rfl

/-- The adopted parameter map retains the exact supplied scalar cache as its factor. -/
theorem parameterMapOfValue_factor (factor : On metric parameter density domain)
    (data : Field.Differential metric point admitted) (inside : domain point)
    (value : Rational) (value_original : value = density.eval (Point.environment point)) :
    (factor.parameterMapOfValue data inside value value_original).factor = value := by
  exact Eq.trans (by rfl) (Eq.refl _)

/-- The local parameter map retains the actual original density reading as its factor. -/
theorem parameterMap_factor (factor : On metric parameter density domain)
    (data : Field.Differential metric point admitted) (inside : domain point) :
    (factor.parameterMap data inside).factor = density.eval (Point.environment point) := by
  exact Eq.trans (by rfl) (Eq.refl _)

/-- Adopt a supplied original parameter map to construct the same locally positive metric frame.

The parameter map and metric differential are actual retained inputs. Its
factor equation supplies local positivity while the original first metric
coefficient remains the frame's certified quadrance cache.
-/
def frameOfMap (factor : On metric parameter density domain)
    (data : Field.Differential metric point admitted) (inside : domain point)
    (change : Pair.ParameterMap Rational data.form.determinant parameter)
    (factor_original : change.factor = density.eval (Point.environment point)) :
    Gram.Frame data.form change (⟨1, 0⟩ : Point Rational) :=
  Gram.Frame.ofQuadrance change (factor_original ▸ factor.density_positive point admitted inside)
    ⟨1, 0⟩ data.form.matrix.a (by
      dsimp only [Gram.quadrance, Gram.pairing]
      ring1) data.positive.1

/-- The supplied-map frame adopts the original first metric coefficient as its exact quadrance cache. -/
theorem frameOfMap_quadrance (factor : On metric parameter density domain)
    (data : Field.Differential metric point admitted) (inside : domain point)
    (change : Pair.ParameterMap Rational data.form.determinant parameter)
    (factor_original : change.factor = density.eval (Point.environment point)) :
    (factor.frameOfMap data inside change factor_original).quadrance = data.form.matrix.a := by
  exact Eq.trans (by rfl) (Eq.refl _)

/-- Construct the original coordinate frame from the same locally positive density and metric differential. -/
def frame (factor : On metric parameter density domain)
    (data : Field.Differential metric point admitted) (inside : domain point) :
    Gram.Frame data.form (factor.parameterMap data inside) (⟨1, 0⟩ : Point Rational) :=
  frameOfMap factor data inside (factor.parameterMap data inside) rfl

/-- The local frame keeps the original first metric coefficient as its positive quadrance cache. -/
theorem frame_quadrance (factor : On metric parameter density domain)
    (data : Field.Differential metric point admitted) (inside : domain point) :
    (factor.frame data inside).quadrance = data.form.matrix.a := by
  exact Eq.trans (by rfl) (Eq.refl _)

/-- The adopted local frame reads the same original metric row and supplied density scalar.

The original density reading and its local parameter-map construction remain
indexed inputs of the retained frame. Local positivity is required at that
same admitted point, without extending it to another metric component.
-/
theorem frame_matrix (factor : On metric parameter density domain)
    (data : Field.Differential metric point admitted) (inside : domain point)
    (value : Rational) (value_original : value = density.eval (Point.environment point))
    (originalFrame : Gram.Frame data.form (factor.parameterMapOfValue data inside value value_original)
      (⟨1, 0⟩ : Point Rational)) :
    originalFrame.map.matrix = ⟨data.form.matrix.a, data.form.matrix.b, 0, value⟩ := by
  rewrite [originalFrame.first_axis_matrix, factor.parameterMapOfValue_factor data inside value value_original]
  rfl

/-- Restricting an original global factor adopts its exact original parameter map. -/
theorem parameterMap_ofFactor (factor : DeterminantFactor metric parameter density)
    (data : Field.Differential metric point admitted) (inside : domain point) :
    ((On.ofFactor factor domain).parameterMap data inside) = factor.parameterMap data := by
  exact Eq.trans (by rfl) (Eq.refl _)

/-- Restricting an original global factor adopts its exact original coordinate frame. -/
theorem frame_ofFactor (factor : DeterminantFactor metric parameter density)
    (data : Field.Differential metric point admitted) (inside : domain point) :
    Eq.ndrec (motive := fun change => Gram.Frame data.form change (⟨1, 0⟩ : Point Rational))
      ((On.ofFactor factor domain).frame data inside) (parameterMap_ofFactor factor data inside) =
    factor.frame data := by
  exact Eq.trans (by rfl) (Eq.refl _)

end On

section Coframe

open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Multivariate.RationalFunction.Composition (Source)
open Purelib.Geometry.Plane.Point.Vector (scale)
open Purelib.Geometry.Plane.Point (environment)

/-- The original canonical coframe reads the retained first metric row and same supplied density expression.

The lower-left entry is the genuine zero coordinate of the original first-axis
frame. This is a rational coframe expression, with no map-Jacobian or
integrability assertion and no replacement metric or density owner.
-/
@[expose] def frameExpressions (metric : Field) (density : RationalFunction 2) :
    Matrix (RationalFunction 2) :=
  ⟨metric.xx, metric.xy, RationalFunction.constant 0, density⟩

section Global

/-- The coframe expressions retain their original metric and supplied-density domains at every admitted point. -/
theorem frameExpressions_defined (factor : DeterminantFactor metric parameter density)
    (point : Point Rational) (admitted : metric.Admitted point) :
    Matrix.RationalFunctions.Defined (frameExpressions metric density) (environment point) :=
  ⟨admitted.1.1, admitted.1.2.1, RationalFunction.defined_constant _ _, factor.density_defined point admitted⟩

/-- Reading the retained coframe expressions gives exactly the same original canonical metric frame matrix. -/
theorem frameExpressions_value (factor : DeterminantFactor metric parameter density)
    {point : Point Rational} {admitted : metric.Admitted point} (data : Field.Differential metric point admitted)
    (originalFrame : Gram.Frame data.form (factor.parameterMap data) (⟨1, 0⟩ : Point Rational)) :
    Matrix.RationalFunctions.eval (environment point) (frameExpressions metric density) = originalFrame.map.matrix := by
  rewrite [factor.frame_matrix data originalFrame]
  apply Matrix.ext
  · exact (congrArg (fun form : Gram Rational => form.matrix.a) data.form_eq).symm
  · exact (congrArg (fun form : Gram Rational => form.matrix.b) data.form_eq).symm
  · exact RationalFunction.eval_constant _ _
  · rfl

variable (factor : DeterminantFactor metric parameter density)
  (first : Source (Matrix.RationalFunctions.row (frameExpressions metric density) false))
  (last : Source (Matrix.RationalFunctions.row (frameExpressions metric density) true))
  {point : Point Rational} {admitted : metric.Admitted point}
  (data : Field.Differential metric point admitted)
  (originalFrame : Gram.Frame data.form (factor.parameterMap data) (⟨1, 0⟩ : Point Rational))

/-- The polynomial clearing is the positive common-denominator square times the same retained frame matrix.

Both original row Source caches remain the parents of the supplied
polynomial construction. The original metric admission and density factor
prove nonzero denominator and positive square without a desired direction,
turn, winding or period premise.
-/
theorem frame_square_matrix :
    let actual := Matrix.RationalFunctions.squareCoefficients (frameExpressions metric density) first last
    0 < actual.1.eval (environment point) ^ 2 ∧
      Matrix.map (fun table => table.eval (environment point)) actual.2 =
        Matrix.scalarScale (actual.1.eval (environment point) ^ 2) originalFrame.map.matrix := by
  have defined := factor.frameExpressions_defined point admitted
  refine ⟨Arithmetic.exact_rational_sq_pos
    (Matrix.RationalFunctions.squareCoefficients_denominator_ne_zero
      (frameExpressions metric density) first last (environment point) defined), ?_⟩
  exact (Matrix.RationalFunctions.squareCoefficients_value
    (frameExpressions metric density) first last (environment point) defined).trans
      (congrArg (Matrix.scalarScale _) (factor.frameExpressions_value data originalFrame))

/-- Every actual cleared frame action has the same direction with its genuine positive retained scalar factor. -/
theorem frame_square_action (vector : Point Rational) :
    let actual := Matrix.RationalFunctions.squareCoefficients (frameExpressions metric density) first last
    0 < actual.1.eval (environment point) ^ 2 ∧
      transform (Matrix.map (fun table => table.eval (environment point)) actual.2) vector =
        scale (actual.1.eval (environment point) ^ 2) (transform originalFrame.map.matrix vector) := by
  have actual := factor.frame_square_matrix first last data originalFrame
  refine ⟨actual.1, ?_⟩
  rewrite [actual.2]
  apply Point.ext <;> dsimp only [transform, Matrix.scalarScale, scale] <;> ring1

include data originalFrame

/-- The same original positive metric coefficient and density give the cleared matrix's true positive diagonals.

These are pointwise readings of the original polynomial cache. They do
not supply a uniform box floor or an integration/interpolation certificate;
finite quantitative bounds remain separate actual inputs of Grid.Matrix.
-/
theorem frame_square_diagonal :
    let actual := Matrix.RationalFunctions.squareCoefficients (frameExpressions metric density) first last
    let value := Matrix.map (fun table => table.eval (environment point)) actual.2
    0 < value.a ∧ value.c = 0 ∧ 0 < value.d ∧ value.b * value.c ≤ 0 := by
  have actual := factor.frame_square_matrix first last data originalFrame
  have frame := factor.frame_matrix data originalFrame
  constructor
  · rewrite [actual.2, frame]
    exact Arithmetic.mul_pos_direct actual.1 data.positive.1
  constructor
  · rewrite [actual.2, frame]
    exact mul_zero _
  constructor
  · rewrite [actual.2, frame]
    exact Arithmetic.mul_pos_direct actual.1 (factor.density_positive point admitted)
  · rewrite [actual.2, frame]
    have zero := mul_zero ((Matrix.RationalFunctions.squareCoefficients
      (frameExpressions metric density) first last).1.eval (environment point) ^ 2)
    change _ * (_ * 0) ≤ 0
    rewrite [zero, mul_zero]
    exact Purelib.Data.Rat.Fraction.Order.Basic.le_refl _

end Global

namespace On

variable {domain : Point Rational → Prop}

/-- The same canonical coframe expressions keep the genuinely local metric/density admission. -/
theorem frameExpressions_defined (factor : On metric parameter density domain)
    (point : Point Rational) (admitted : metric.Admitted point) (inside : domain point) :
    Matrix.RationalFunctions.Defined (frameExpressions metric density) (environment point) :=
  ⟨admitted.1.1, admitted.1.2.1, RationalFunction.defined_constant _ _,
    factor.density_defined point admitted inside⟩

/-- The local expression reading identifies the same supplied cached density factor and original frame matrix. -/
theorem frameExpressions_value (factor : On metric parameter density domain)
    {point : Point Rational} {admitted : metric.Admitted point} (data : Field.Differential metric point admitted)
    (inside : domain point) (value : Rational) (value_original : value = density.eval (environment point))
    (originalFrame : Gram.Frame data.form (factor.parameterMapOfValue data inside value value_original)
      (⟨1, 0⟩ : Point Rational)) :
    Matrix.RationalFunctions.eval (environment point) (frameExpressions metric density) = originalFrame.map.matrix := by
  rewrite [factor.frame_matrix data inside value value_original originalFrame]
  apply Matrix.ext
  · exact (congrArg (fun form : Gram Rational => form.matrix.a) data.form_eq).symm
  · exact (congrArg (fun form : Gram Rational => form.matrix.b) data.form_eq).symm
  · exact RationalFunction.eval_constant _ _
  · exact value_original.symm

variable (factor : On metric parameter density domain)
  (first : Source (Matrix.RationalFunctions.row (frameExpressions metric density) false))
  (last : Source (Matrix.RationalFunctions.row (frameExpressions metric density) true))
  {point : Point Rational} {admitted : metric.Admitted point}
  (data : Field.Differential metric point admitted) (inside : domain point)
  (value : Rational) (value_original : value = density.eval (environment point))
  (originalFrame : Gram.Frame data.form (factor.parameterMapOfValue data inside value value_original)
    (⟨1, 0⟩ : Point Rational))

/-- Local original domains give the exact positive-square polynomial scaling of the same supplied coframe. -/
theorem frame_square_matrix :
    let actual := Matrix.RationalFunctions.squareCoefficients (frameExpressions metric density) first last
    0 < actual.1.eval (environment point) ^ 2 ∧
      Matrix.map (fun table => table.eval (environment point)) actual.2 =
        Matrix.scalarScale (actual.1.eval (environment point) ^ 2) originalFrame.map.matrix := by
  have defined := factor.frameExpressions_defined point admitted inside
  refine ⟨Arithmetic.exact_rational_sq_pos
    (Matrix.RationalFunctions.squareCoefficients_denominator_ne_zero
      (frameExpressions metric density) first last (environment point) defined), ?_⟩
  exact (Matrix.RationalFunctions.squareCoefficients_value
    (frameExpressions metric density) first last (environment point) defined).trans
      (congrArg (Matrix.scalarScale _) (factor.frameExpressions_value data inside value value_original originalFrame))

/-- The local same-frame endpoint action retains its exact original density cache and positive clearing scalar. -/
theorem frame_square_action (vector : Point Rational) :
    let actual := Matrix.RationalFunctions.squareCoefficients (frameExpressions metric density) first last
    0 < actual.1.eval (environment point) ^ 2 ∧
      transform (Matrix.map (fun table => table.eval (environment point)) actual.2) vector =
        scale (actual.1.eval (environment point) ^ 2) (transform originalFrame.map.matrix vector) := by
  have actual := factor.frame_square_matrix first last data inside value value_original originalFrame
  refine ⟨actual.1, ?_⟩
  rewrite [actual.2]
  apply Point.ext <;> dsimp only [transform, Matrix.scalarScale, scale] <;> ring1

end On

end Coframe

end Purelib.Geometry.Plane.Metric.Field.DeterminantFactor

namespace Purelib.Geometry.Plane.Metric.Field.DeterminantFactor

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Point (environment)

/-- Invert the same rational first-axis coframe, sharing its two reciprocal expressions.

The original metric first row and density remain the operands. Definedness
uses their actual quotient domains and nonzero first coefficient and
density; no chart-Jacobian or integrability condition is imposed.
-/
@[expose] def inverseFrameExpressions (metric : Field) (density : RationalFunction 2) :
    Matrix (RationalFunction 2) :=
  let first := RationalFunction.inv metric.xx
  let last := RationalFunction.inv density
  ⟨first, RationalFunction.neg (RationalFunction.mul (RationalFunction.mul first metric.xy) last),
    RationalFunction.constant 0, last⟩

/-- The inverse coframe preserves the genuine quotient domains of the original first row and density. -/
theorem inverseFrameExpressions_defined (metric : Field) (density : RationalFunction 2) (point : Point Rational)
    (defined : metric.Defined point) (firstNonzero : metric.xx.eval (environment point) ≠ 0)
    (densityNonzero : density.eval (environment point) ≠ 0) :
    Matrix.RationalFunctions.Defined (inverseFrameExpressions metric density) (environment point) := by
  have first := RationalFunction.defined_inv (environment point) metric.xx firstNonzero
  have last := RationalFunction.defined_inv (environment point) density densityNonzero
  exact ⟨first, RationalFunction.defined_neg _ _
    (RationalFunction.defined_mul _ _ _
      (RationalFunction.defined_mul _ _ _ first defined.2.1) last),
    RationalFunction.defined_constant _ _, last⟩

/-- Reading the original inverse expressions gives the actual triangular inverse coefficients. -/
theorem inverseFrameExpressions_eval (metric : Field) (density : RationalFunction 2) (point : Point Rational)
    (defined : metric.Defined point) (firstNonzero : metric.xx.eval (environment point) ≠ 0)
    (densityDefined : density.Defined (environment point)) (densityNonzero : density.eval (environment point) ≠ 0) :
    Matrix.RationalFunctions.eval (environment point) (inverseFrameExpressions metric density) =
      ⟨(metric.xx.eval (environment point))⁻¹,
        -((metric.xx.eval (environment point))⁻¹ * metric.xy.eval (environment point) *
          (density.eval (environment point))⁻¹), 0, (density.eval (environment point))⁻¹⟩ := by
  apply Matrix.ext
  · exact RationalFunction.eval_inv _ _ defined.1 firstNonzero
  · change (RationalFunction.neg _).eval _ = _
    rewrite [RationalFunction.eval_neg, RationalFunction.eval_mul, RationalFunction.eval_mul,
      RationalFunction.eval_inv _ _ defined.1 firstNonzero,
      RationalFunction.eval_inv _ _ densityDefined densityNonzero]
    rfl
  · exact RationalFunction.eval_constant _ _
  · exact RationalFunction.eval_inv _ _ densityDefined densityNonzero

/-- The genuine inverse expression reads the same retained original frame inverse.

The supplied parameter map keeps its actual density equation. Metric
admission supplies the first positive coefficient; the original frame map
and its cached computed inverse remain the owners.
-/
theorem inverseFrameExpressions_value {metric : Field} {density : RationalFunction 2}
    {point : Point Rational} {admitted : metric.Admitted point}
    (data : Field.Differential metric point admitted) {parameter : Rational}
    (parameterMap : Purelib.Algebra.Quadratic.Pair.ParameterMap Rational data.form.determinant parameter)
    (frame : Gram.Frame data.form parameterMap (⟨1, 0⟩ : Point Rational))
    (densityOriginal : parameterMap.factor = density.eval (environment point))
    (densityDefined : density.Defined (environment point)) :
    Matrix.RationalFunctions.eval (environment point) (inverseFrameExpressions metric density) =
      frame.map.inverse.matrix := by
  have first : metric.xx.eval (environment point) = data.form.matrix.a :=
    (congrArg (fun form : Gram Rational => form.matrix.a) data.form_eq).symm
  have aNonzero : metric.xx.eval (environment point) ≠ 0 := first ▸ data.positive.1.ne'
  have sNonzero : density.eval (environment point) ≠ 0 :=
    densityOriginal ▸ parameterMap.nonzero
  have matrix : frame.map.matrix =
      ⟨metric.xx.eval (environment point), metric.xy.eval (environment point), 0,
        density.eval (environment point)⟩ := by
    rewrite [frame.first_axis_matrix, densityOriginal]
    apply Matrix.ext
    · exact first.symm
    · exact (congrArg (fun form : Gram Rational => form.matrix.b) data.form_eq)
    · rfl
    · rfl
  have product : Matrix.mul frame.map.matrix
      (Matrix.RationalFunctions.eval (environment point) (inverseFrameExpressions metric density)) =
        Matrix.identity := by
    rewrite [matrix, inverseFrameExpressions_eval metric density point admitted.1 aNonzero densityDefined sNonzero]
    apply Matrix.ext
    · change _ * _ + _ * 0 = 1
      rewrite [Fraction.Field.mul_inv_cancel _ aNonzero]
      ring1
    · change _ * (-(_ * _ * _)) + _ * _ = 0
      calc
        _ = -(metric.xx.eval (environment point) * (metric.xx.eval (environment point))⁻¹) *
            (metric.xy.eval (environment point) * (density.eval (environment point))⁻¹) +
          metric.xy.eval (environment point) * (density.eval (environment point))⁻¹ := by ring1
        _ = 0 := by rewrite [Fraction.Field.mul_inv_cancel _ aNonzero]; ring1
    · change 0 * _ + _ * 0 = 0
      ring1
    · change 0 * _ + _ * _ = 1
      rewrite [Fraction.Field.mul_inv_cancel _ sNonzero]
      ring1
  calc
    _ = Matrix.mul Matrix.identity
        (Matrix.RationalFunctions.eval (environment point) (inverseFrameExpressions metric density)) :=
      (Matrix.identity_mul _).symm
    _ = Matrix.mul (Matrix.mul frame.map.inverse.matrix frame.map.matrix)
        (Matrix.RationalFunctions.eval (environment point) (inverseFrameExpressions metric density)) :=
      congrArg (fun matrix => Matrix.mul matrix _) frame.map.inverse_mul_matrix.symm
    _ = Matrix.mul frame.map.inverse.matrix
        (Matrix.mul frame.map.matrix
          (Matrix.RationalFunctions.eval (environment point) (inverseFrameExpressions metric density))) :=
      Matrix.mul_assoc _ _ _
    _ = Matrix.mul frame.map.inverse.matrix Matrix.identity := congrArg (Matrix.mul frame.map.inverse.matrix) product
    _ = frame.map.inverse.matrix := Matrix.mul_identity _

/-- The two reciprocal product jets determine the complete triangular inverse product jet. -/
private theorem inverse_first_product (a b s ia is da db ds dia dis : Rational)
    (firstValue : a * ia = 1) (firstJet : a * dia + da * ia = 0)
    (lastJet : s * dis + ds * is = 0) :
    Matrix.add (Matrix.mul (⟨da, db, 0, ds⟩ : Matrix Rational) ⟨ia, -(ia * b * is), 0, is⟩)
      (Matrix.mul (⟨a, b, 0, s⟩ : Matrix Rational)
        ⟨dia, -(dia * b * is + ia * db * is + ia * b * dis), 0, dis⟩) = ⟨0, 0, 0, 0⟩ := by
  apply Matrix.ext
  · change da * ia + db * 0 + (a * dia + b * 0) = 0
    exact (show da * ia + db * 0 + (a * dia + b * 0) = a * dia + da * ia by ring1).trans firstJet
  · change da * (-(ia * b * is)) + db * is +
      (a * (-(dia * b * is + ia * db * is + ia * b * dis)) + b * dis) = 0
    calc
      _ = -(a * dia + da * ia) * (b * is) + (1 - a * ia) * (db * is + b * dis) := by ring1
      _ = 0 := by rewrite [firstJet, firstValue]; ring1
  · change 0 * ia + ds * 0 + (0 * dia + s * 0) = 0
    ring1
  · change 0 * (-(ia * b * is)) + ds * is +
      (0 * (-(dia * b * is + ia * db * is + ia * b * dis)) + s * dis) = 0
    exact (show 0 * (-(ia * b * is)) + ds * is +
      (0 * (-(dia * b * is + ia * db * is + ia * b * dis)) + s * dis) = s * dis + ds * is by ring1).trans lastJet

/-- Actual formal inverse partials satisfy the zero product jet with the same original coframe.

The original reciprocal quotient derivative rules supply both diagonal
relations. The mixed inverse entry is differentiated by the actual retained
product rules, rather than by differentiating a pointwise matrix equality.
-/
theorem inverseFrameExpressions_partial_product (metric : Field) (density : RationalFunction 2)
    (point : Point Rational) (defined : metric.Defined point)
    (firstNonzero : metric.xx.eval (environment point) ≠ 0)
    (densityDefined : density.Defined (environment point)) (densityNonzero : density.eval (environment point) ≠ 0)
    (direction : Fin 2) :
    Matrix.add
      (Matrix.mul
        (Matrix.RationalFunctions.eval (environment point)
          (Matrix.map (RationalFunction.derivative direction) (frameExpressions metric density)))
        (Matrix.RationalFunctions.eval (environment point) (inverseFrameExpressions metric density)))
      (Matrix.mul (Matrix.RationalFunctions.eval (environment point) (frameExpressions metric density))
        (Matrix.RationalFunctions.eval (environment point)
          (Matrix.map (RationalFunction.derivative direction) (inverseFrameExpressions metric density)))) =
      ⟨0, 0, 0, 0⟩ := by
  let first := RationalFunction.inv metric.xx
  let last := RationalFunction.inv density
  have firstDefined : first.Defined (environment point) := RationalFunction.defined_inv _ _ firstNonzero
  have lastDefined : last.Defined (environment point) := RationalFunction.defined_inv _ _ densityNonzero
  have firstValue : metric.xx.eval (environment point) * first.eval (environment point) = 1 := by
    rewrite [RationalFunction.eval_inv _ _ defined.1 firstNonzero]
    exact Fraction.Field.mul_inv_cancel _ firstNonzero
  have firstOriginal := RationalFunction.derivative_eval_inv_relation direction (environment point)
    metric.xx defined.1 firstNonzero
  have lastOriginal := RationalFunction.derivative_eval_inv_relation direction (environment point)
    density densityDefined densityNonzero
  have firstJet : metric.xx.eval (environment point) * (first.derivative direction).eval (environment point) +
      (metric.xx.derivative direction).eval (environment point) * first.eval (environment point) = 0 :=
    (by ring1 : _ = (first.derivative direction).eval (environment point) * metric.xx.eval (environment point) +
      first.eval (environment point) * (metric.xx.derivative direction).eval (environment point)).trans firstOriginal
  have lastJet : density.eval (environment point) * (last.derivative direction).eval (environment point) +
      (density.derivative direction).eval (environment point) * last.eval (environment point) = 0 :=
    (by ring1 : _ = (last.derivative direction).eval (environment point) * density.eval (environment point) +
      last.eval (environment point) * (density.derivative direction).eval (environment point)).trans lastOriginal
  have inverseValue : Matrix.RationalFunctions.eval (environment point) (inverseFrameExpressions metric density) =
      ⟨first.eval (environment point), -(first.eval (environment point) * metric.xy.eval (environment point) *
        last.eval (environment point)), 0, last.eval (environment point)⟩ := by
    apply Matrix.ext
    · rfl
    · change (RationalFunction.neg _).eval _ = _
      rewrite [RationalFunction.eval_neg, RationalFunction.eval_mul, RationalFunction.eval_mul]
      rfl
    · exact RationalFunction.eval_constant _ _
    · rfl
  have inverseJet : Matrix.RationalFunctions.eval (environment point)
      (Matrix.map (RationalFunction.derivative direction) (inverseFrameExpressions metric density)) =
      ⟨(first.derivative direction).eval (environment point),
        -((first.derivative direction).eval (environment point) * metric.xy.eval (environment point) *
          last.eval (environment point) + first.eval (environment point) *
          (metric.xy.derivative direction).eval (environment point) * last.eval (environment point) +
          first.eval (environment point) * metric.xy.eval (environment point) *
            (last.derivative direction).eval (environment point)), 0,
        (last.derivative direction).eval (environment point)⟩ := by
    apply Matrix.ext
    · rfl
    · change ((RationalFunction.neg (RationalFunction.mul (RationalFunction.mul first metric.xy) last)).derivative
        direction).eval _ = _
      rewrite [RationalFunction.derivative_eval_neg,
        RationalFunction.derivative_eval_mul _ _ _ _
          (RationalFunction.defined_mul _ _ _ firstDefined defined.2.1) lastDefined,
        RationalFunction.derivative_eval_mul _ _ _ _ firstDefined defined.2.1,
        RationalFunction.eval_mul]
      ring1
    · exact RationalFunction.derivative_eval_constant _ _ _
    · rfl
  have forwardValue : Matrix.RationalFunctions.eval (environment point) (frameExpressions metric density) =
      ⟨metric.xx.eval (environment point), metric.xy.eval (environment point), 0,
        density.eval (environment point)⟩ :=
    Matrix.ext rfl rfl (RationalFunction.eval_constant _ _) rfl
  have forwardJet : Matrix.RationalFunctions.eval (environment point)
      (Matrix.map (RationalFunction.derivative direction) (frameExpressions metric density)) =
      ⟨(metric.xx.derivative direction).eval (environment point),
        (metric.xy.derivative direction).eval (environment point), 0,
        (density.derivative direction).eval (environment point)⟩ :=
    Matrix.ext rfl rfl (RationalFunction.derivative_eval_constant _ _ _) rfl
  rewrite [inverseValue, inverseJet, forwardValue, forwardJet]
  exact inverse_first_product _ _ _ _ _ _ _ _ _ _ firstValue firstJet lastJet

end Purelib.Geometry.Plane.Metric.Field.DeterminantFactor
