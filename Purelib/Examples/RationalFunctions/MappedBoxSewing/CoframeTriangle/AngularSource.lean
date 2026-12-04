module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.Triangle.Angular

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.North.Angular
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeNorth.AngularSource

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.Triangle

public import Purelib.Geometry.Rational.Box.Polynomial.Green

import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange
import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Approximation.Gaussian.Geometric
import Purelib.Data.Rat.Geometric.Contraction
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.RationalMap
public import Purelib.Polynomial.Multivariate.Sparse
public import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.RationalFunctions.Multivariate.Differential
public import Purelib.Geometry.Rational.Box.Polynomial.Integral
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.RationalFunctions.Multivariate.Reciprocal.Box
public import Purelib.RationalFunctions.Multivariate.Reciprocal.Box.Horner
import Purelib.Data.Rat.Bounds.Square
public import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Data.Gaussian.Basic
import Purelib.Polynomial.Multivariate.Rational.Partial
public import Purelib.Integration.Program.Gaussian.Cached.Basic
public import Purelib.Approximation.Gaussian.Equivalence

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

namespace Coframe.Triangle.Angular.Source

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Metric.Connection.Scaled (FrameChange)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Family)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Multivariate.RationalFunction

/-- Each same original polynomial image partial has its actual unit denominator. -/
private theorem first_denominator (index : Fin 6) (direction component : Fin 2) :
    (((firsts.get index).get direction).get component).denominator = Sparse.constant 1 := by
  rewrite [first_equations index direction component]
  rcases (by decide : ∀ selected : Fin 2, selected = 0 ∨ selected = 1) component with rfl | rfl
  · rewrite [image_original, Point.environment_zero]
    exact RationalFunction.derivative_denominator_ofPolynomial _ _
  · rewrite [image_original, Point.environment_one]
    exact RationalFunction.derivative_denominator_ofPolynomial _ _

/-- Every actual angular quotient denominator reads its same retained original norm polynomial. -/
private theorem denominator_value (index : Fin 6) (direction : Fin 2) (point : Point Rational) :
    ((forms.get index).get direction).denominator.eval (Point.environment point) =
      (norms.get index).eval (Point.environment point) := by
  rewrite [form_original]
  dsimp only [FrameChange.formOfFirst, RationalFunction.div, RationalFunction.mul, RationalFunction.inv,
    RationalFunction.sub, RationalFunction.add, RationalFunction.neg]
  rewrite [first_denominator index direction 0, first_denominator index direction 1,
    image_original, norm_original]
  dsimp only [RationalFunction.ofPolynomial]
  repeat rewrite [Sparse.eval_mul]
  repeat rewrite [Sparse.eval_constant]
  change 1 * 1 * (1 * 1) * (normPolynomials.get index).eval (Point.environment point) =
    (RationalFunction.ofPolynomial (normPolynomials.get index)).eval (Point.environment point)
  rewrite [RationalFunction.eval_ofPolynomial]
  ring1

/-- The original numerical image floor gives the true angular denominator floor throughout every original box. -/
private theorem denominator_lower (index : Fin 6) (direction : Fin 2) (point : Canonical)
    (inside : Box.unit.Contains point) : floor index ≤ ((forms.get index).get direction).denominator.eval
      (Point.environment (⟨point.re, point.im⟩ : Point Rational)) :=
  (norm_lower index point inside).trans_eq (denominator_value index direction _).symm

/-- Retain the same genuine positive floor square once per original occurrence. -/
public def lower (index : Fin 6) : Rational := floor index ^ 2

/-- Actual sign evidence permits the same whole denominator floor to be squared without a numerical guess. -/
private theorem denominator_square (index : Fin 6) (direction : Fin 2) (point : Canonical)
    (inside : Box.unit.Contains point) : lower index ≤ ((forms.get index).get direction).denominator.eval
      (Point.environment (⟨point.re, point.im⟩ : Point Rational)) ^ 2 :=
  Bounds.Square.sq_le_sq_of_nonneg (denominator_lower index direction point inside) (floor_positive index).le
    ((floor_positive index).le.trans (denominator_lower index direction point inside))

/-- Each original form has its exact dependent Horner-cache field type. -/
@[expose] public def Budget (index : Fin 6) (direction : Fin 2) : Type :=
  Reciprocal.CoefficientBounds.Horners ((forms.get index).get direction) Box.unit

/-- Read the same supplied complete Horner cache through only its original form-index equality. -/
private theorem budget_cast_original (before after : VectorData (RationalFunction 2) 2)
    (same : before = after) (direction : Fin 2)
    (actual : Reciprocal.CoefficientBounds.Horners (after.get direction) Box.unit) :
    HEq (Eq.mpr (congrArg (fun row : VectorData (RationalFunction 2) 2 =>
      Reciprocal.CoefficientBounds.Horners (row.get direction) Box.unit) same) actual)
      actual := by
  cases same
  rfl

/-- Adopt the original North Horner entries before running the missing-row constructor. -/
private def budgetAt (index : Fin 6) (direction : Fin 2) : Budget index direction := by
  change Reciprocal.CoefficientBounds.Horners ((forms.get index).get direction) Box.unit
  exact if same : index = 2 then
    Eq.mpr (congrArg (fun row : VectorData (RationalFunction 2) 2 =>
      Reciprocal.CoefficientBounds.Horners (row.get direction) Box.unit)
      ((congrArg (fun selected => forms.get selected) same).trans north_forms))
      (North.Angular.Source.budgets.get direction)
  else Reciprocal.CoefficientBounds.Horners.ofInput ((forms.get index).get direction) Box.unit

/-- All ten missing complete Horner caches are retained outside every model or source callback. -/
public def budgets : DependentVector fun index : Fin 6 => DependentVector (Budget index) :=
  .ofFn fun index => .ofFn (budgetAt index)

/-- Each retained entry keeps the exact original optional-cache branch factory. -/
private theorem budget_original (index : Fin 6) (direction : Fin 2) :
    (budgets.get index).get direction = budgetAt index direction := by
  have row := DependentVector.ofFn_get (fun selected => DependentVector.ofFn (budgetAt selected)) index
  have entry := congrArg (fun retained : DependentVector (Budget index) => retained.get direction) row
  exact entry.trans (DependentVector.ofFn_get (budgetAt index) direction)

/-- The actual North Horner pair remains the original complete cache, including its certificate fields. -/
private theorem north_budget (direction : Fin 2) : HEq ((budgets.get 2).get direction)
    (North.Angular.Source.budgets.get direction) := by
  rewrite [budget_original]
  dsimp only [budgetAt]
  rewrite [dite_eq_left rfl]
  exact budget_cast_original (forms.get 2) North.Angular.forms north_forms direction
    (North.Angular.Source.budgets.get direction)

/-- Missing entries alone use the nearest original complete Horner constructor on those actual forms. -/
private theorem missing_budget (index : Fin 6) (missing : index ≠ 2) (direction : Fin 2) :
    (budgets.get index).get direction =
      Reciprocal.CoefficientBounds.Horners.ofInput ((forms.get index).get direction) Box.unit := by
  rewrite [budget_original]
  dsimp only [budgetAt]
  rewrite [dite_eq_right missing]
  rfl

/-- Retain North's same scalar rows while reading only the missing Horner data with their actual floor squares. -/
@[expose] public def data : VectorData (VectorData (VectorData Rational 5) 2) 6 := vectorOfFn fun index =>
  if index = 2 then North.Angular.Source.data else
    vectorOfFn fun direction => ((budgets.get index).get direction).data (lower index)

/-- The original North reciprocal budgets keep their identical scalar data, without a new cache reader factory. -/
private theorem north_data : data.get 2 = North.Angular.Source.data := by
  rewrite [data, vectorOfFn_apply, ite_eq_left rfl]
  rfl

/-- Every missing scalar row reads its same original retained Horner cache and genuine image floor. -/
private theorem missing_data (index : Fin 6) (missing : index ≠ 2) (direction : Fin 2) :
    (data.get index).get direction = ((budgets.get index).get direction).data (lower index) := by
  rewrite [data, vectorOfFn_apply, ite_eq_right missing, vectorOfFn_apply]
  rfl

/-- The same ordered cross-partial axis is used by the original Green model. -/
private def crossAxis (direction : Fin 2) : Fin 2 := if direction.val = 0 then 1 else 0

/-- Actual finite Horner bounds and image floors prove each missing full reciprocal coefficient certificate. -/
private theorem bounded (index : Fin 6) (missing : index ≠ 2) (direction : Fin 2) :
    Reciprocal.CoefficientBounds Box.unit ((forms.get index).get direction) (crossAxis direction)
      ((data.get index).get direction) := by
  rewrite [missing_data index missing direction]
  exact ((budgets.get index).get direction).coefficient_bounds (lower index)
    (Arithmetic.exact_rational_sq_pos (floor_positive index).ne')
    (denominator_square index direction) (crossAxis direction)

/-- Both genuine reciprocal rows retain the original Green contract at every original occurrence. -/
public theorem bounds (index : Fin 6) : Family.ReciprocalBounds Box.unit (forms.get index) (data.get index) := by
  by_cases north : index = 2
  · cases north
    rewrite [north_forms, north_data]
    exact North.Angular.Source.bounds
  · exact ⟨bounded index north 0, bounded index north 1⟩

end Coframe.Triangle.Angular.Source

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

namespace Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

namespace Coframe.Triangle.Angular.Source

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Geometric
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box (PolynomialBoundary)
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Family)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Multivariate.RationalFunction
open Purelib.Integration.Program.Gaussian.Cached.Basic (CachedProgram)

/-- Retain North's complements and construct only the ten absent actual reciprocal-parameter tables. -/
@[expose] public def parameters : VectorData (VectorData (Sparse Rational 2) 2) 6 := vectorOfFn fun index =>
  if index = 2 then North.Angular.Source.parameters else
    vectorOfFn fun direction => Reciprocal.parameter ((forms.get index).get direction)
      (((data.get index).get direction).get 1)

/-- Each same actual parameter keeps its complete original expression and scalar-budget factory equation. -/
public theorem parameter_original (index : Fin 6) (direction : Fin 2) :
    (parameters.get index).get direction = Reciprocal.parameter ((forms.get index).get direction)
      (((data.get index).get direction).get 1) := by
  rewrite [parameters, vectorOfFn_apply]
  by_cases north : index = 2
  · cases north
    rewrite [ite_eq_left rfl, north_forms, north_data]
    exact North.Angular.Source.parameter_original direction
  · rewrite [ite_eq_right north, vectorOfFn_apply]
    rfl

/-- Retain North's numerator tables and construct only the absent original scaled numerators. -/
@[expose] public def numerators : VectorData (VectorData (Sparse Rational 2) 2) 6 := vectorOfFn fun index =>
  if index = 2 then North.Angular.Source.numerators else
    vectorOfFn fun direction => Reciprocal.scaledNumerator ((forms.get index).get direction)
      (((data.get index).get direction).get 1)

/-- Every actual numerator retains its same expression and true retained scalar upper bound. -/
public theorem numerator_original (index : Fin 6) (direction : Fin 2) :
    (numerators.get index).get direction = Reciprocal.scaledNumerator ((forms.get index).get direction)
      (((data.get index).get direction).get 1) := by
  rewrite [numerators, vectorOfFn_apply]
  by_cases north : index = 2
  · cases north
    rewrite [ite_eq_left rfl, north_forms, north_data]
    exact North.Angular.Source.numerator_original direction
  · rewrite [ite_eq_right north, vectorOfFn_apply]
    rfl

/-- Retain North's schedules and compute only the ten missing genuine contraction blocks. -/
public def blocks : VectorData (VectorData Nat 2) 6 := vectorOfFn fun index =>
  if index = 2 then North.Angular.Source.blocks else vectorOfFn fun direction =>
    Contraction.block (((data.get index).get direction).get 0) (((data.get index).get direction).get 1)

/-- Each actual schedule retains its original positive-floor and upper-budget operands. -/
private theorem block_original (index : Fin 6) (direction : Fin 2) :
    (blocks.get index).get direction =
      Contraction.block (((data.get index).get direction).get 0) (((data.get index).get direction).get 1) := by
  rewrite [blocks, vectorOfFn_apply]
  by_cases north : index = 2
  · cases north
    rewrite [ite_eq_left rfl, north_data]
    exact North.Angular.Source.block_original direction
  · rewrite [ite_eq_right north, vectorOfFn_apply]
    rfl

/-- The old North model callback is adopted before the missing reciprocal model operation. -/
@[expose] public def model (index : Fin 6) (direction : Fin 2) (stage : Nat) :=
  if index = 2 then North.Angular.Source.model direction stage else
    Reciprocal.model ((forms.get index).get direction) (((data.get index).get direction).get 1)
      ((parameters.get index).get direction) (parameter_original index direction)
      ((numerators.get index).get direction) (numerator_original index direction)
      ((blocks.get index).get direction * (2 * stage + 2))

/-- Each callback reads its actual retained reciprocal schedule and original polynomial tables. -/
private theorem model_original (index : Fin 6) (direction : Fin 2) :
    Reciprocal.ModelReadback ((forms.get index).get direction) ((data.get index).get direction)
      ((parameters.get index).get direction) (parameter_original index direction)
      ((numerators.get index).get direction) (numerator_original index direction) (model index direction) := by
  intro stage
  dsimp only [model]
  by_cases north : index = 2
  · cases north
    rewrite [ite_eq_left rfl]
    have old := North.Angular.Source.model_original direction stage
    have params : parameters.get 2 = North.Angular.Source.parameters := by
      rewrite [parameters, vectorOfFn_apply, ite_eq_left rfl]; rfl
    have nums : numerators.get 2 = North.Angular.Source.numerators := by
      rewrite [numerators, vectorOfFn_apply, ite_eq_left rfl]; rfl
    dsimp only [Reciprocal.model] at old ⊢
    rewrite [north_data, params, nums]
    exact old
  · rewrite [ite_eq_right north, block_original]
    rfl

/-- Each pair of original reciprocal models satisfies the same existing finite Green contract. -/
public theorem models (index : Fin 6) :
    Family.ReciprocalModels (forms.get index) (data.get index) (parameters.get index) (numerators.get index)
      (parameter_original index) (numerator_original index) (model index 0) (model index 1) :=
  ⟨model_original index 0, model_original index 1⟩

/-- Retain North's finite boundary family and construct only the absent same-model polynomial restrictions. -/
@[expose] public def family (index : Fin 6) : Family (box := Box.unit) (model index 0) (model index 1) :=
  if same : index = 2 then by
    cases same
    exact North.Angular.Source.family
  else fun stage => PolynomialBoundary.ofPolynomials Box.unit (model index 0 stage) (model index 1 stage)

/-- Retain the original curl partials at North and compute only the absent same-form mixed partials. -/
public def cross : VectorData (VectorData (RationalFunction 2) 2) 6 := vectorOfFn fun index =>
  if index = 2 then North.Angular.cross else
    .cons (((forms.get index).get 0).derivative 1) (.cons (((forms.get index).get 1).derivative 0) .nil)

/-- The genuine cross-partial bank keeps its original horizontal-second/vertical-first order. -/
public theorem cross_original (index : Fin 6) : Family.CurlPartials (forms.get index) (cross.get index) := by
  rewrite [cross, vectorOfFn_apply]
  by_cases north : index = 2
  · cases north
    rewrite [ite_eq_left rfl, north_forms]
    exact ⟨rfl, rfl⟩
  · rewrite [ite_eq_right north]
    exact ⟨rfl, rfl⟩

/-- Each missing curl uses its same retained mixed partials while North keeps its original complete expression. -/
public def curls : VectorData (RationalFunction 2) 6 := vectorOfFn fun index =>
  if index = 2 then North.Angular.curl else RationalFunction.sub ((cross.get index).get 1) ((cross.get index).get 0)

/-- Every curl retains its complete original two-partial subtraction equation. -/
public theorem curl_original (index : Fin 6) : curls.get index =
    RationalFunction.sub ((cross.get index).get 1) ((cross.get index).get 0) := by
  rewrite [curls, vectorOfFn_apply]
  by_cases north : index = 2
  · cases north
    rewrite [ite_eq_left rfl, cross, vectorOfFn_apply, ite_eq_left rfl]
    rfl
  · rewrite [ite_eq_right north]
    rfl

/-- Retain the old North area programme and construct only five absent actual finite Green source programmes. -/
@[expose] public def programs : VectorData CachedProgram 6 := vectorOfFn fun index =>
  if index = 2 then North.Angular.Source.program else
    Family.program (family index) (Family.reciprocalProgramScale Box.unit (data.get index))
      (Family.reciprocalProgramScale_nonnegative (bounds index))
      (Family.reciprocal_coherent (family index) (bounds index) (models index)
        (cross_original index) (curls.get index) (curl_original index))

/-- The actual area programmes keep their complete original same-family construction equations. -/
private theorem program_original (index : Fin 6) : programs.get index =
    Family.program (family index) (Family.reciprocalProgramScale Box.unit (data.get index))
      (Family.reciprocalProgramScale_nonnegative (bounds index))
      (Family.reciprocal_coherent (family index) (bounds index) (models index)
        (cross_original index) (curls.get index) (curl_original index)) := by
  rewrite [programs, vectorOfFn_apply]
  by_cases north : index = 2
  · cases north
    rewrite [ite_eq_left rfl]
    exact North.Angular.Source.program_original
  · rewrite [ite_eq_right north]
    rfl

open Purelib.Geometry.Plane (Point)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)

/-- Genuine original image jets give zero curl of each same retained angular form on its actual box. -/
private theorem curl_eval_zero (index : Fin 6) (point : Canonical) (inside : Box.unit.Contains point) :
    (curls.get index).eval (Point.environment (⟨point.re, point.im⟩ : Point Rational)) = 0 := by
  have cross := cross_original index
  rewrite [curl_original, cross.1, cross.2]
  rewrite [RationalFunction.eval_sub _ _ _
    (RationalFunction.defined_derivative _ _ _ (form_defined index point inside 1))
    (RationalFunction.defined_derivative _ _ _ (form_defined index point inside 0))]
  exact curl_zero index point inside

/-- Each genuine finite Green programme integrates zero curl, preserving the original North proof as its own input. -/
public theorem integrates (index : Fin 6) :
    Family.Integrates (family index) (fun _ => 0) (Family.reciprocalCurlScale (data.get index))
      (programs.get index) := by
  by_cases north : index = 2
  · cases north
    exact North.Angular.Source.integrates
  · have original := Family.Integrates.ofProgram (family index)
      (fun point => (curls.get index).eval (fun component => if component.val = 0 then point.re else point.im))
      (Family.reciprocalCurlScale (data.get index)) (Family.reciprocalCurlScale_nonnegative (bounds index))
      (Family.reciprocalProgramScale Box.unit (data.get index))
      (Family.reciprocalProgramScale_nonnegative (bounds index))
      (Family.reciprocal_coherent (family index) (bounds index) (models index)
        (cross_original index) (curls.get index) (curl_original index))
      (Family.reciprocalCurlScale_le_programScale (bounds index)) (programs.get index) (program_original index)
      (Family.reciprocal_curl_error_le (bounds index) (models index)
        (cross_original index) (curls.get index) (curl_original index))
    refine ⟨original.nonnegative, original.scale_le, original.sample, ?_⟩
    intro stage point inside
    have paid := original.residual stage point inside
    have zero := curl_eval_zero index point inside
    change (curls.get index).eval (fun component => if component.val = 0 then point.re else point.im) = 0 at zero
    rewrite [zero] at paid
    exact paid

/-- Retain North's productive head and construct only the five missing actual finite Green heads. -/
@[expose] public def outputs : VectorData CoherentNamed 6 := vectorOfFn fun index =>
  if index = 2 then North.Angular.Source.output else (programs.get index).output

/-- Retain North's finite sampler and construct only the missing five original programme views. -/
@[expose] public def geometries : VectorData GeometricApproximation 6 := vectorOfFn fun index =>
  if index = 2 then North.Angular.Source.geometric else (programs.get index).geometric

/-- Every productive output keeps its original same-programme equation. -/
public theorem output_original (index : Fin 6) : outputs.get index = (programs.get index).output := by
  rewrite [outputs, vectorOfFn_apply]
  by_cases north : index = 2
  · cases north
    rewrite [ite_eq_left rfl]
    exact North.Angular.Source.output_original
  · rewrite [ite_eq_right north]
    rfl

/-- Every finite sampler keeps its exact original same-programme equation. -/
public theorem geometry_original (index : Fin 6) : geometries.get index = (programs.get index).geometric := by
  rewrite [geometries, vectorOfFn_apply]
  by_cases north : index = 2
  · cases north
    rewrite [ite_eq_left rfl]
    exact North.Angular.Source.geometric_original
  · rewrite [ite_eq_right north]
    rfl

/-- North's complete original Green programme and both observation caches are retained literally. -/
private theorem north_original : programs.get 2 = North.Angular.Source.program ∧
    outputs.get 2 = North.Angular.Source.output ∧ geometries.get 2 = North.Angular.Source.geometric := by
  constructor
  · rewrite [programs, vectorOfFn_apply, ite_eq_left rfl]; rfl
  constructor
  · rewrite [outputs, vectorOfFn_apply, ite_eq_left rfl]; rfl
  · rewrite [geometries, vectorOfFn_apply, ite_eq_left rfl]; rfl

/-- Each completed zero-source controller retains its exact original area output name as an index. -/
@[expose] public def ZeroMeaning (index : Fin 6) : Type :=
  NamedEquivalent (outputs.get index).name (CoherentNamed.Coherence.exact 0).name

/-- Retain the old North zero controller before paying only the absent five genuine zero-curl sources. -/
public def zeroAt (index : Fin 6) : ZeroMeaning index := by
  by_cases north : index = 2
  · cases north
    change NamedEquivalent North.Angular.Source.output.name (CoherentNamed.Coherence.exact 0).name
    exact North.Angular.Source.zeroMeaning
  · exact (integrates index).zero_output_equivalent_ofObservations
      (outputs.get index) (geometries.get index) (output_original index) (geometry_original index)

/-- Cache the five missing zero-source controllers once while directly selecting the complete old North controller. -/
@[expose] public def zeroMeanings : DependentVector ZeroMeaning := .ofFn zeroAt

/-- The complete controller bank keeps its original one-pass dependent-vector factory. -/
private theorem zeroMeanings_original : zeroMeanings = DependentVector.ofFn zeroAt := by rfl

/-- Every consumer selects its already completed same-output controller without another payment factory. -/
private abbrev zeroMeaning (index : Fin 6) := zeroMeanings.get index

/-- The retained controller getter reads the exact completed entry of the original one-pass builder. -/
private theorem zeroMeaning_original (index : Fin 6) : zeroMeaning index = zeroAt index :=
  DependentVector.ofFn_get _ index

/-- Missing zero-source payments consume the same retained output/sampler pair and actual zero-curl certificate. -/
private theorem missing_zero_original (index : Fin 6) (missing : index ≠ 2) : zeroMeaning index =
    (integrates index).zero_output_equivalent_ofObservations
      (outputs.get index) (geometries.get index) (output_original index) (geometry_original index) := by
  refine (zeroMeaning_original index).trans ?_
  dsimp only [zeroAt]
  exact dite_eq_right missing

/-- The actual North zero-source controller remains the same original complete mathematical factor. -/
private theorem north_zero_original : HEq (zeroMeaning 2) North.Angular.Source.zeroMeaning := by
  have retained : zeroAt 2 = (show ZeroMeaning 2 from North.Angular.Source.zeroMeaning) := by
    dsimp only [zeroAt]
    exact dite_eq_left rfl
  exact heq_of_eq ((zeroMeaning_original 2).trans retained)

end Coframe.Triangle.Angular.Source

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
