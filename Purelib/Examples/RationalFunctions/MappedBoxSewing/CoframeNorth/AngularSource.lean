module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.North.Angular

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.North.Mesh

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.North

public import Purelib.Geometry.Rational.Box.Polynomial.Green

import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Approximation.Gaussian.Geometric
public import Purelib.Data.Rat.Geometric.Contraction
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
public import Purelib.Geometry.Plane.Point.Basic
public import Purelib.Polynomial.Multivariate.Sparse
public import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.RationalFunctions.Multivariate.Differential
public import Purelib.Geometry.Rational.Box.Polynomial.Integral
public import Purelib.Polynomial.Multivariate.Evaluation
public import Purelib.RationalFunctions.Multivariate.Reciprocal.Box
public import Purelib.RationalFunctions.Multivariate.Reciprocal.Box.Horner
import Purelib.Data.Rat.Bounds.Square
import Purelib.Approximation.Gaussian.Name.Coherent
public import Purelib.Data.Gaussian.Basic
import Purelib.Polynomial.Multivariate.Rational.Partial
public import Purelib.Integration.Program.Gaussian.Cached.Basic
import Purelib.Approximation.Gaussian.Equivalence

/-!
# Local positive frame density on the original radial chart
The original chart and pullback caches remain private in their parent, whose
bodies are needed for the actual finite determinant identity. The same signed
Jacobian is positive on the retained unit box and negative on another admitted
component of this same source metric. A local factor constructs the original
parameter map and frame there without asserting a positive global extension.
The retained scalar, map and frame caches are built once outside readers.
-/
open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct)

namespace Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

namespace Coframe.North.Angular.Source

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Metric.Connection.Scaled (FrameChange)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Family)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Polynomial.Bounds (Horner)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Multivariate.RationalFunction

/-- Each retained polynomial coordinate first partial has its original literal unit denominator. -/
private theorem first_denominator (direction component : Fin 2) :
    ((first.get direction).get component).denominator = Sparse.constant 1 := by
  rewrite [first_equations direction component]
  rcases (by decide : ∀ component : Fin 2, component = 0 ∨ component = 1) component with rfl | rfl
  · rewrite [Point.environment_zero]
    exact RationalFunction.derivative_denominator_ofPolynomial _ _
  · rewrite [Point.environment_one]
    exact RationalFunction.derivative_denominator_ofPolynomial _ _

/-- Every actual angular denominator reads the same retained positive squared-image polynomial. -/
private theorem denominator_value (direction : Fin 2) (point : Point Rational) :
    (forms.get direction).denominator.eval (Point.environment point) = norm.eval (Point.environment point) := by
  rewrite [form_original]
  dsimp only [FrameChange.formOfFirst, RationalFunction.div, RationalFunction.mul, RationalFunction.inv,
    RationalFunction.sub, RationalFunction.add, RationalFunction.neg]
  rewrite [first_denominator direction 0, first_denominator direction 1]
  dsimp only [image, norm, RationalFunction.ofPolynomial]
  repeat rewrite [Sparse.eval_mul]
  repeat rewrite [Sparse.eval_constant]
  change 1 * 1 * (1 * 1) * normPolynomial.eval (Point.environment point) =
    (RationalFunction.ofPolynomial normPolynomial).eval (Point.environment point)
  rewrite [RationalFunction.eval_ofPolynomial]
  ring1

/-- The original whole-box floor excludes poles of each same actual angular expression. -/
public theorem denominator_lower (direction : Fin 2) (point : Canonical) (inside : Box.unit.Contains point) :
    Mesh.floor ≤ (forms.get direction).denominator.eval
      (Point.environment (⟨point.re, point.im⟩ : Point Rational)) :=
  (norm_lower point inside).trans_eq (denominator_value direction _).symm

/-- The selected partial is the same horizontal-second or vertical-first occurrence used by original Green. -/
@[expose] public def crossAxis (direction : Fin 2) : Fin 2 := if direction.val = 0 then 1 else 0

/-- The exact original Horner field type retains the same expression and original unit box as its indices. -/
@[expose]
public def Budget (direction : Fin 2) : Type := Reciprocal.CoefficientBounds.Horners (forms.get direction) Box.unit

/-- Construct the missing original numerator, denominator and partial bounds once through their existing producer. -/
@[expose] public def budgets : DependentVector Budget :=
  .ofFn (fun direction => Reciprocal.CoefficientBounds.Horners.ofInput (forms.get direction) Box.unit)

/-- Every retained complete bound cache keeps its actual original constructor equation. -/
private theorem budget_original (direction : Fin 2) : budgets.get direction =
    Reciprocal.CoefficientBounds.Horners.ofInput (forms.get direction) Box.unit :=
  DependentVector.ofFn_get _ direction

/-- The original positive denominator floor is squared once outside all entry callbacks. -/
public def lower := Mesh.floor ^ 2

/-- The original Horner reader retains the exact five scalar bounds from the same actual cache. -/
@[expose] public def data : VectorData (VectorData Rational 5) 2 :=
  vectorOfFn (fun direction => (budgets.get direction).data lower)

/-- Every retained scalar row has the original same-cache field reader equation. -/
private theorem data_original (direction : Fin 2) : data.get direction = (budgets.get direction).data lower := by
  dsimp only [data]
  exact vectorOfFn_apply _ direction

/-- The original actual whole-box denominator floor supplies the same genuine squared lower bound. -/
private theorem denominator_square (direction : Fin 2) (point : Canonical) (inside : Box.unit.Contains point) :
    lower ≤ (forms.get direction).denominator.eval
      (Point.environment (⟨point.re, point.im⟩ : Point Rational)) ^ 2 :=
  Bounds.Square.sq_le_sq_of_nonneg (denominator_lower direction point inside) floor_positive.le
    (floor_positive.le.trans (denominator_lower direction point inside))

/-- The existing original Horner operation derives each full reciprocal certificate from those genuine caches. -/
public theorem bounded (direction : Fin 2) :
    Reciprocal.CoefficientBounds Box.unit (forms.get direction) (crossAxis direction) (data.get direction) := by
  rewrite [data_original]
  exact (budgets.get direction).coefficient_bounds lower
    (Arithmetic.exact_rational_sq_pos floor_positive.ne') (denominator_square direction) (crossAxis direction)

/-- Both genuine coefficient rows meet the original Green bounds contract in its exact fixed order. -/
public theorem bounds : Family.ReciprocalBounds Box.unit forms data := ⟨bounded 0, bounded 1⟩

end Coframe.North.Angular.Source

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

namespace Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

namespace Coframe.North.Angular.Source

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Geometric
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box (PolynomialBoundary)
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Family)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate.RationalFunction
open Purelib.Integration.Program.Gaussian.Cached.Basic (CachedProgram)

/-- Construct only the two missing original reciprocal-complement tables outside model callbacks. -/
@[expose] public def parameters : VectorData (Sparse Rational 2) 2 :=
  vectorOfFn (fun direction => Reciprocal.parameter (forms.get direction) ((data.get direction).get 1))

/-- Every complement retains its exact original expression and scalar upper-bound owners. -/
public theorem parameter_original (direction : Fin 2) : parameters.get direction =
    Reciprocal.parameter (forms.get direction) ((data.get direction).get 1) := by
  dsimp only [parameters]
  exact vectorOfFn_apply _ direction

/-- Construct only the two missing scaled numerator tables beside their original parameter tables. -/
@[expose] public def numerators : VectorData (Sparse Rational 2) 2 :=
  vectorOfFn (fun direction => Reciprocal.scaledNumerator (forms.get direction) ((data.get direction).get 1))

/-- Every numerator retains its exact same original expression and upper-bound factory equation. -/
public theorem numerator_original (direction : Fin 2) : numerators.get direction =
    Reciprocal.scaledNumerator (forms.get direction) ((data.get direction).get 1) := by
  dsimp only [numerators]
  exact vectorOfFn_apply _ direction

/-- Cache both original contraction schedules once before the actual finite-model callbacks. -/
@[expose] public def blocks : VectorData Nat 2 := vectorOfFn (fun direction =>
  Contraction.block ((data.get direction).get 0) ((data.get direction).get 1))

/-- Every retained schedule has the same actual original positive-floor/upper-bound factory equation. -/
public theorem block_original (direction : Fin 2) : blocks.get direction =
    Contraction.block ((data.get direction).get 0) ((data.get direction).get 1) := by
  dsimp only [blocks]
  exact vectorOfFn_apply _ direction

/-- Each original stage consumes its same saved complement, numerator and contraction schedule. -/
@[expose] public def model (direction : Fin 2) (stage : Nat) :=
  Reciprocal.model (forms.get direction) ((data.get direction).get 1)
    (parameters.get direction) (parameter_original direction) (numerators.get direction) (numerator_original direction)
    (blocks.get direction * (2 * stage + 2))

/-- The retained model callback satisfies the original exact finite schedule reader without rebuilding input caches. -/
public theorem model_original (direction : Fin 2) : Reciprocal.ModelReadback (forms.get direction)
    (data.get direction) (parameters.get direction) (parameter_original direction)
    (numerators.get direction) (numerator_original direction) (model direction) := by
  intro stage
  dsimp only [model]
  rewrite [block_original]
  rfl

/-- Both actual coefficient-model rows retain their exact original reciprocal cache equations. -/
public theorem models : Family.ReciprocalModels forms data parameters numerators parameter_original numerator_original
    (model 0) (model 1) := ⟨model_original 0, model_original 1⟩

/-- Every original model stage retains its exact four polynomial boundary restrictions in positive order. -/
@[expose] public def family : Family (box := Box.unit) (model 0) (model 1) :=
  fun stage => PolynomialBoundary.ofPolynomials Box.unit (model 0 stage) (model 1 stage)

/-- The same original two cross-partials supply the actual curl model orientation. -/
public theorem cross_original : Family.CurlPartials forms cross := ⟨rfl, rfl⟩

/-- Genuine reciprocal residuals construct the actual original Green programme once. -/
@[expose] public def program : CachedProgram := Family.program family (Family.reciprocalProgramScale Box.unit data)
  (Family.reciprocalProgramScale_nonnegative bounds)
  (Family.reciprocal_coherent family bounds models cross_original curl rfl)

/-- The actual area programme keeps its complete original same-family constructor equation. -/
public theorem program_original : program = Family.program family (Family.reciprocalProgramScale Box.unit data)
    (Family.reciprocalProgramScale_nonnegative bounds)
    (Family.reciprocal_coherent family bounds models cross_original curl rfl) := by rfl

/-- Actual coordinate curl cancellation gives the same finite Green programme its genuine zero integrand. -/
public theorem integrates : Family.Integrates family (fun _ => 0) (Family.reciprocalCurlScale data) program := by
  have original := Family.Integrates.ofProgram family
    (fun point => curl.eval (fun component => if component.val = 0 then point.re else point.im))
    (Family.reciprocalCurlScale data) (Family.reciprocalCurlScale_nonnegative bounds)
    (Family.reciprocalProgramScale Box.unit data) (Family.reciprocalProgramScale_nonnegative bounds)
    (Family.reciprocal_coherent family bounds models cross_original curl rfl)
    (Family.reciprocalCurlScale_le_programScale bounds) program program_original
    (Family.reciprocal_curl_error_le bounds models cross_original curl rfl)
  refine ⟨original.nonnegative, original.scale_le, original.sample, ?_⟩
  intro stage point inside
  have paid := original.residual stage point inside
  have zero := curl_zero point inside
  change curl.eval (fun component => if component.val = 0 then point.re else point.im) = 0 at zero
  rewrite [zero] at paid
  exact paid

/-- Retain the single missing original area head from its same actual finite Green programme. -/
@[expose] public def output := program.output

/-- Retain the same programme geometric view once before any source comparison callback. -/
@[expose] public def geometric := program.geometric

/-- The actual head keeps its complete original programme-output equation. -/
public theorem output_original : output = program.output := by rfl

/-- The retained geometric observation keeps its exact same original programme equation. -/
public theorem geometric_original : geometric = program.geometric := by rfl

/-- Genuine finite zero-curl estimates pay the same area head against exact zero without a boundary premise. -/
@[expose] public def zeroMeaning := integrates.zero_output_equivalent_ofObservations
  output geometric output_original geometric_original

/-- The actual zero-area controller has its complete same-observation factory equation. -/
private theorem zeroMeaning_original : zeroMeaning = integrates.zero_output_equivalent_ofObservations
    output geometric output_original geometric_original := by rfl

end Coframe.North.Angular.Source

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
