module
import Purelib.Geometry.Rational.Box.Polynomial.Rational.Pullback

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Curvature
import Purelib.Geometry.Plane.Metric.Connection.Scaled.Integral
import Purelib.Geometry.Rational.Box.Polynomial.Rational.Source.Curve
public import Purelib.Integration.Program.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.Data.Vector.Dependent
import Purelib.Integration.Partition.Affine
import Purelib.Polynomial.Ascending.Rational.GaussianEvaluation
import Purelib.Polynomial.Ascending.Rational.Reciprocal
import Purelib.Polynomial.Multivariate.Rational.Integral
import Purelib.RationalFunctions.Multivariate.Restriction
import Purelib.Tactic.Ring
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.RationalFunctions.Multivariate.Reciprocal.Box.Horner
import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.RationalFunctions.Multivariate.Composition

/-!
# Rational curvature sources on original graph slabs

The graph map pulls the original rational connection coefficients back once.
Positive lower bounds for the two actual pulled denominator squares and
finite bounds on their polynomial tables determine the reciprocal models.
Each original slab box restricts that same source family and curl error.
-/

public section

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs

open Purelib.Data.Rat.Geometric
open Purelib.Data.Rat
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order (Basic.le_refl)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Metric
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box (PolynomialBoundary)
open Purelib.Integration.Partition
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Polynomial.Ascending.Rational.Evaluation (scalarEval)
open Purelib.Polynomial.Ascending.Rational.GaussianEvaluation (eval_scalar)
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Family)
open Purelib.Integration.Program.Gaussian.Cached.Basic (CachedProgram)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Multivariate.RationalFunction

variable {strip : GraphStrip} {cuts : List Rational}

/-- The same original coefficients are composed and contracted through the original graph map and its jets. -/
@[expose] def rationalPullback (expressions : RationalMap.Expressions strip.forward)
    (forms : VectorData (RationalFunction 2) 2) : VectorData (RationalFunction 2) 2 :=
  RationalMap.pullbackForm expressions (RationalMap.composeForm strip.forward forms)

/-- Two original readings at least one retain that lower bound in their displayed product. -/
private theorem one_le_product {first last : Rational} (firstLower : 1 ≤ first) (lastLower : 1 ≤ last) :
    1 ≤ first * last :=
  (show (1 : Rational) = 1 * 1 by decide).trans_le
    (Fraction.Order.Arithmetic.mul_le_mul_direct firstLower lastLower (by decide)
      ((by decide : (0 : Rational) ≤ 1).trans firstLower))

/-- Unit lower bounds on the original coordinate and physical denominators give a unit pulled denominator floor.

Both order-preserving composition and the squared first-partial denominators
contribute factors at least one. The conclusion concerns the actual
unreduced pulled coefficient, with its original sums and products.
-/
theorem rationalPullback_denominator_one_le (expressions : RationalMap.Expressions strip.forward)
    (forms : VectorData (RationalFunction 2) 2) (point : Point Rational)
    (coordinateLower : ∀ component, 1 ≤ (Point.environment strip.forward component).denominator.eval
      point.environment)
    (formLower : ∀ component, 1 ≤ (forms.get component).denominator.eval
      (strip.forward.eval point).environment) (direction : Fin 2) :
    1 ≤ ((rationalPullback expressions forms).get direction).denominator.eval point.environment := by
  let composed := RationalMap.composeForm strip.forward forms
  have compositionLower (component : Fin 2) :
      1 ≤ (composed.get component).denominator.eval point.environment := by
    have outer : 1 ≤ (forms.get component).denominator.eval
        (fun coordinate => (Point.environment strip.forward coordinate).eval point.environment) :=
      (formLower component).trans_eq (Sparse.eval_congr _ _ _ (strip.forward.coordinate_eval point))
    change 1 ≤ ((RationalMap.composeForm strip.forward forms).get component).denominator.eval point.environment
    rewrite [RationalMap.composeForm_original _ _ component]
    exact outer.trans (RationalFunction.compose_denominator_lower _ _ _ coordinateLower
      ((by decide : (0 : Rational) ≤ 1).trans outer))
  have firstLower (component : Fin 2) :
      1 ≤ ((expressions.first.get direction).get component).denominator.eval point.environment := by
    rewrite [expressions.first_eq]
    let table := (Point.environment strip.forward component).denominator
    change 1 ≤ (Sparse.mul table table).eval point.environment
    rewrite [Sparse.eval_mul]
    exact one_le_product (coordinateLower component) (coordinateLower component)
  dsimp only [rationalPullback, RationalMap.pullbackForm]
  rewrite [vectorOfFn_apply]
  change 1 ≤ (Sparse.mul
    (Sparse.mul (composed.get 0).denominator ((expressions.first.get direction).get 0).denominator)
    (Sparse.mul (composed.get 1).denominator ((expressions.first.get direction).get 1).denominator)).eval
      point.environment
  rewrite [Sparse.eval_mul, Sparse.eval_mul, Sparse.eval_mul]
  exact one_le_product (one_le_product (compositionLower 0) (firstLower 0))
    (one_le_product (compositionLower 1) (firstLower 1))

/-- Each original pulled denominator square is uniformly bounded away from zero on the parent parameter box.

Both positive lower bounds are explicit rational data. The floors concern
the displayed pulled coefficient expressions, including any unsimplified
factors retained by the original rational operations.
-/
abbrev DenominatorFloors (strip : GraphStrip) (pulled : VectorData (RationalFunction 2) 2)
    (lower : VectorData Rational 2) : Prop :=
  ∀ coordinate, 0 < lower.get coordinate ∧ ∀ tag : Canonical, strip.box.Contains tag →
    lower.get coordinate ≤ (pulled.get coordinate).denominator.eval
      (Point.environment ⟨tag.re, tag.im⟩) ^ 2

/-- Bound the original coefficient tables and their partials over the parent box by finite Horner evaluation. -/
def reciprocalData (strip : GraphStrip) (pulled : VectorData (RationalFunction 2) 2)
    (lower : VectorData Rational 2) : VectorData (VectorData Rational 5) 2 :=
  vectorOfFn fun coordinate =>
    let saved := Reciprocal.CoefficientBounds.Horners.ofInput (pulled.get coordinate) strip.box
    saved.data (lower.get coordinate)

/-- The initial denominator floors and finite Horner bounds give authentic two-coefficient bounds. -/
private theorem reciprocal_bounds (pulled : VectorData (RationalFunction 2) 2)
    (lower : VectorData Rational 2) (floors : DenominatorFloors strip pulled lower) :
    Family.ReciprocalBounds strip.box pulled (reciprocalData strip pulled lower) := by
  have bound (coordinate derivative : Fin 2) :
      Reciprocal.CoefficientBounds strip.box (pulled.get coordinate) derivative
        ((reciprocalData strip pulled lower).get coordinate) := by
    rewrite [reciprocalData, vectorOfFn_apply]
    exact (Reciprocal.CoefficientBounds.Horners.ofInput (pulled.get coordinate) strip.box).coefficient_bounds
      (lower.get coordinate) (floors coordinate).1 (floors coordinate).2 derivative
  exact ⟨bound 0 1, bound 1 0⟩

/-- Each child retains the unit vertical range and a contained original horizontal interval. -/
private theorem box_refines (slabs : Slabs strip cuts) (cell : slabs.Cell) :
    (slabs.stripAt cell).box.Refines strip.box :=
  let endpoints := slabs.interval_inside (slabs.intervals[cell.val]'cell.isLt) (List.getElem_mem cell.isLt)
  ⟨endpoints.1.1, endpoints.2.2, le_refl _, le_refl _⟩

variable (pulled : VectorData (RationalFunction 2) 2) (data : VectorData (VectorData Rational 5) 2)

/-- The actual first two coefficient cross partials that occur in the oriented curl. -/
private def curlPartials : VectorData (RationalFunction 2) 2 :=
  .cons ((pulled.get 0).derivative 1) (.cons ((pulled.get 1).derivative 0) .nil)

/-- The displayed original rational curl of the two retained partials. -/
private def rationalCurl (partials : VectorData (RationalFunction 2) 2) : RationalFunction 2 :=
  (partials.get 1).sub (partials.get 0)

/-- The actual coefficient schedules each capture one original parameter, numerator and contraction block. -/
def reciprocalTables (coordinate : Fin 2) : Nat → Sparse Rational 2 :=
  let coefficient := pulled.get coordinate
  let bounds := data.get coordinate
  let parameter := Reciprocal.parameter coefficient (bounds.get 1)
  let numerator := Reciprocal.scaledNumerator coefficient (bounds.get 1)
  let block := Contraction.block (bounds.get 0) (bounds.get 1)
  fun stage => Reciprocal.model coefficient (bounds.get 1) parameter rfl numerator rfl (block * (2 * stage + 2))

/-- Both scheduled polynomial coefficient tables use their same actual reciprocal parameter and numerator. -/
private theorem reciprocal_models :
    Family.ReciprocalModels pulled data
      (vectorOfFn fun coordinate => Reciprocal.parameter (pulled.get coordinate) ((data.get coordinate).get 1))
      (vectorOfFn fun coordinate =>
        Reciprocal.scaledNumerator (pulled.get coordinate) ((data.get coordinate).get 1))
      (vectorOfFn_apply _) (vectorOfFn_apply _)
      (reciprocalTables pulled data 0) (reciprocalTables pulled data 1) := by
  constructor <;> intro stage <;> dsimp only [reciprocalTables, Reciprocal.model] <;>
    rewrite [vectorOfFn_apply, vectorOfFn_apply] <;> rfl

/-- The original slab families evaluate the same coefficient schedules on their own retained boxes. -/
def rationalCurvatureFamilies (slabs : Slabs strip cuts) : (cell : slabs.Cell) →
    Family (box := (slabs.stripAt cell).box) (reciprocalTables pulled data 0) (reciprocalTables pulled data 1) :=
  let horizontal := reciprocalTables pulled data 0
  let vertical := reciprocalTables pulled data 1
  fun cell stage => PolynomialBoundary.ofPolynomials (slabs.stripAt cell).box (horizontal stage) (vertical stage)

/-- Restrict the same parent polynomial and reciprocal bounds to an original child box. -/
private theorem cell_bounds (slabs : Slabs strip cuts) (bounds : Family.ReciprocalBounds strip.box pulled data)
    (cell : slabs.Cell) : Family.ReciprocalBounds (slabs.stripAt cell).box pulled data :=
  ⟨bounds.1.refines (box_refines slabs cell), bounds.2.refines (box_refines slabs cell)⟩

/-- Adopt one original reciprocal family and its retained box bounds as the actual signed area program. -/
private def rationalCurvatureProgram {box : Box}
    (family : Family (box := box) (reciprocalTables pulled data 0) (reciprocalTables pulled data 1))
    (bounds : Family.ReciprocalBounds box pulled data) : CachedProgram :=
  Family.program family (Family.reciprocalProgramScale box data)
    (Family.reciprocalProgramScale_nonnegative bounds)
    (Family.reciprocal_coherent family bounds (reciprocal_models pulled data)
      (show Family.CurlPartials pulled (curlPartials pulled) from ⟨rfl, rfl⟩)
      (rationalCurl (curlPartials pulled)) rfl)

/-- Each actual signed box program is built from the original pulled connection and explicit denominator floors.

The positive floors transfer to all original child boxes. The numerator,
denominator, and first-partial upper bounds come from the parent tables.
The finite reciprocal schedule chooses each program's polynomial stages.
-/
def rationalCurvaturePrograms (slabs : Slabs strip cuts) (expressions : RationalMap.Expressions strip.forward)
    (forms : VectorData (RationalFunction 2) 2) (lower : VectorData Rational 2)
    (floors : DenominatorFloors strip (rationalPullback expressions forms) lower) : slabs.Cell → CachedProgram :=
  let pulled := rationalPullback expressions forms
  let data := reciprocalData strip pulled lower
  let families := rationalCurvatureFamilies pulled data slabs
  fun cell =>
    let bounds := cell_bounds pulled data slabs (reciprocal_bounds pulled lower floors) cell
    rationalCurvatureProgram pulled data (families cell) bounds

/-- Each selected rational program reads its own original reciprocal stage on the actual slab box. -/
theorem rationalCurvaturePrograms_sample (slabs : Slabs strip cuts)
    (expressions : RationalMap.Expressions strip.forward) (forms : VectorData (RationalFunction 2) 2)
    (lower : VectorData Rational 2) (floors : DenominatorFloors strip (rationalPullback expressions forms) lower)
    (cell : slabs.Cell) (stage : Nat) :
    let pulled := rationalPullback expressions forms
    let data := reciprocalData strip pulled lower
    (slabs.rationalCurvaturePrograms expressions forms lower floors cell).geometric.sample stage =
      (PolynomialBoundary.ofPolynomials (slabs.stripAt cell).box
        (reciprocalTables pulled data 0 stage) (reciprocalTables pulled data 1 stage)).integral := by
  let pulled := rationalPullback expressions forms
  let data := reciprocalData strip pulled lower
  let family := rationalCurvatureFamilies pulled data slabs cell
  let bounds := cell_bounds pulled data slabs (reciprocal_bounds pulled lower floors) cell
  exact Family.program_sample family (Family.reciprocalProgramScale (slabs.stripAt cell).box data)
    (Family.reciprocalProgramScale_nonnegative bounds)
    (Family.reciprocal_coherent family bounds (reciprocal_models pulled data)
      (show Family.CurlPartials pulled (curlPartials pulled) from ⟨rfl, rfl⟩)
      (rationalCurl (curlPartials pulled)) rfl) stage

/-- Each original directed side uses the matching coefficient of the same pulled form. -/
private def sideDirection (side : Fin 4) : Fin 2 :=
  if side.val = 0 ∨ side.val = 2 then 0 else 1

/-- The original signed affine parameter remains between any bounds containing both endpoints. -/
private theorem sourceParameter_mem {interval : Integration.Partition.Interval} {lower upper time : Rational}
    (first : lower ≤ interval.start ∧ interval.start ≤ upper)
    (last : lower ≤ interval.finish ∧ interval.finish ≤ upper)
    (nonnegative : 0 ≤ time) (bounded : time ≤ 1) :
    lower ≤ Affine.sourceParameter interval time ∧ Affine.sourceParameter interval time ≤ upper := by
  have formula : Affine.sourceParameter interval time =
      interval.start + time * (interval.finish - interval.start) := by
    unfold Affine.sourceParameter
    ring1
  rw [formula]
  exact Box.coordinate_between first last ⟨nonnegative, bounded⟩

/-- Both retained tables of an original horizontal restriction inherit the same whole-box bounds. -/
private theorem horizontal_restriction_bounds {box : Box} {coefficient : RationalFunction 2}
    {row : VectorData Rational 5} (bounds : Reciprocal.CoefficientBounds box coefficient 1 row)
    (x y : Rational) (inside : box.Contains ⟨x, y⟩) :
    let restriction := coefficient.horizontal y
    row.get 0 ≤ scalarEval x restriction.denominator ^ 2 ∧
      scalarEval x restriction.denominator ^ 2 ≤ row.get 1 ∧
      scalarEval x restriction.numerator ^ 2 ≤ row.get 2 := by
  have read (polynomial : Sparse Rational 2) :
      scalarEval x (Sparse.horizontal y polynomial) =
        polynomial.eval (Point.environment (⟨x, y⟩ : Point Rational)) := by
    have scalar := congrArg Canonical.re (eval_scalar x (Sparse.horizontal y polynomial))
    exact scalar.symm.trans (congrArg Canonical.re (Sparse.horizontal_eval y x polynomial))
  dsimp only [RationalFunction.horizontal]
  rw [read, read]
  have actual := bounds.2.2.2.2.2 ⟨x, y⟩ inside
  exact ⟨actual.1, actual.2.1, actual.2.2.1⟩

/-- Both retained tables of an original vertical restriction inherit the same whole-box bounds. -/
private theorem vertical_restriction_bounds {box : Box} {coefficient : RationalFunction 2}
    {row : VectorData Rational 5} (bounds : Reciprocal.CoefficientBounds box coefficient 0 row)
    (x y : Rational) (inside : box.Contains ⟨x, y⟩) :
    let restriction := coefficient.vertical x
    row.get 0 ≤ scalarEval y restriction.denominator ^ 2 ∧
      scalarEval y restriction.denominator ^ 2 ≤ row.get 1 ∧
      scalarEval y restriction.numerator ^ 2 ≤ row.get 2 := by
  have read (polynomial : Sparse Rational 2) :
      scalarEval y (Sparse.vertical x polynomial) =
        polynomial.eval (Point.environment (⟨x, y⟩ : Point Rational)) := by
    have scalar := congrArg Canonical.re (eval_scalar y (Sparse.vertical x polynomial))
    exact scalar.symm.trans (congrArg Canonical.re (Sparse.vertical_eval x y polynomial))
  dsimp only [RationalFunction.vertical]
  rw [read, read]
  have actual := bounds.2.2.2.2.2 ⟨x, y⟩ inside
  exact ⟨actual.1, actual.2.1, actual.2.2.1⟩

/-- The original four side indices exhaust the directed box boundary. -/
private theorem side_cases (side : Fin 4) : side = 0 ∨ side = 1 ∨ side = 2 ∨ side = 3 :=
  (show ∀ index : Fin 4, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 by decide +kernel) side

/-- A signed side inherits the original positive denominator floor and nonnegative numerator bound. -/
private theorem side_bounds_sign {box : Box} (bounds : Family.ReciprocalBounds box pulled data) (side : Fin 4) :
    let row := data.get (sideDirection side)
    0 < row.get 0 ∧ 0 ≤ row.get 2 := by
  rcases side_cases side with rfl | rfl | rfl | rfl
  · exact ⟨bounds.1.1, bounds.1.2.2.1⟩
  · exact ⟨bounds.2.1, bounds.2.2.2.1⟩
  · exact ⟨bounds.1.1, bounds.1.2.2.1⟩
  · exact ⟨bounds.2.1, bounds.2.2.2.1⟩

/-- Each original signed parameter stays in the child box and pays the selected raw coefficient bounds. -/
private theorem side_bounds {box : Box} (bounds : Family.ReciprocalBounds box pulled data)
    (side : Fin 4) (time : Rational) (nonnegative : 0 ≤ time) (bounded : time ≤ 1) :
    let row := data.get (sideDirection side)
    let restriction := PolynomialBoundary.sideRestriction box pulled side
    let coordinate := Affine.sourceParameter (PolynomialBoundary.sideInterval box side) time
    row.get 0 ≤ scalarEval coordinate restriction.denominator ^ 2 ∧
      scalarEval coordinate restriction.denominator ^ 2 ≤ row.get 1 ∧
      scalarEval coordinate restriction.numerator ^ 2 ≤ row.get 2 := by
  have xFirst := And.intro (le_refl box.xLower) box.x_valid
  have xLast := And.intro box.x_valid (le_refl box.xUpper)
  have yFirst := And.intro (le_refl box.yLower) box.y_valid
  have yLast := And.intro box.y_valid (le_refl box.yUpper)
  rcases side_cases side with rfl | rfl | rfl | rfl
  · have inside := sourceParameter_mem (interval := ⟨box.xLower, box.xUpper⟩)
      xFirst xLast nonnegative bounded
    exact horizontal_restriction_bounds bounds.1 _ _ ⟨inside.1, inside.2, yFirst⟩
  · have inside := sourceParameter_mem (interval := ⟨box.yLower, box.yUpper⟩)
      yFirst yLast nonnegative bounded
    exact vertical_restriction_bounds bounds.2 _ _ ⟨xLast.1, xLast.2, inside⟩
  · have inside := sourceParameter_mem (interval := ⟨box.xUpper, box.xLower⟩)
      xLast xFirst nonnegative bounded
    exact horizontal_restriction_bounds bounds.1 _ _ ⟨inside.1, inside.2, yLast⟩
  · have inside := sourceParameter_mem (interval := ⟨box.yUpper, box.yLower⟩)
      yLast yFirst nonnegative bounded
    exact vertical_restriction_bounds bounds.2 _ _ ⟨xFirst.1, xFirst.2, inside⟩

/-- Prepare the four original signed boundary programs once from the same two pulled coefficient bound banks.

Opposite sides share the retained reciprocal scalar and contraction block
of their coefficient. Each side restricts its original raw numerator and
denominator, squares that denominator and adopts its own oriented affine
clock. The returned bank admits all four original coefficient occurrences.
-/
private def rationalSidePrograms {box : Box} (bounds : Family.ReciprocalBounds box pulled data) :
    {programs : VectorData RefinementProgram 4 //
      ∀ side, (programs.get side).Admits (Box.sideCoefficient box pulled side)} := by
  let reciprocals := vectorOfFn fun (direction : Fin 2) => ((data.get direction).get 1)⁻¹
  let blocks := vectorOfFn fun (direction : Fin 2) =>
    Contraction.block ((data.get direction).get 0) ((data.get direction).get 1)
  let entry (side : Fin 4) :
      {program : RefinementProgram // program.Admits (Box.sideCoefficient box pulled side)} := by
    let restriction := PolynomialBoundary.sideRestriction box pulled side
    let normalized := restriction.squareDenominator
    let interval := PolynomialBoundary.sideInterval box side
    let parameter := RationalPolynomial.affine interval.start (interval.finish - interval.start)
    let expression := normalized.pullback parameter
    let coordinate := sideDirection side
    let row := data.get coordinate
    let reciprocal := reciprocals.get coordinate
    let scaled := Polynomial.Ascending.Rational.Basic.scale reciprocal expression.numerator
    let residual := Polynomial.Ascending.Rational.Reciprocal.residual expression.denominator reciprocal
    let block := blocks.get coordinate
    have reciprocalOriginal : reciprocal = (row.get 1)⁻¹ := vectorOfFn_apply _ coordinate
    have blockOriginal : block = Contraction.block (row.get 0) (row.get 1) := vectorOfFn_apply _ coordinate
    have signs := side_bounds_sign pulled data bounds side
    have actual := side_bounds pulled data bounds side
    let source := PolynomialBoundary.sideSource box side restriction normalized parameter expression
      rfl rfl rfl (row.get 0) (row.get 1) (row.get 2) signs.1 signs.2 actual
      reciprocal reciprocalOriginal scaled residual rfl rfl block blockOriginal
    exact ⟨source.program, PolynomialBoundary.sideSource_admits box pulled side
      restriction normalized parameter expression rfl rfl rfl rfl (row.get 0) (row.get 1) (row.get 2)
      signs.1 signs.2 actual reciprocal reciprocalOriginal scaled residual rfl rfl block blockOriginal⟩
  let prepared := DependentVector.ofFn entry
  let programs := vectorOfFn fun side => (prepared.get side).val
  refine ⟨programs, ?_⟩
  intro side
  unfold programs
  rw [vectorOfFn_apply]
  exact (prepared.get side).property

/-- The same reciprocal area program integrates the actual curl of the original pulled form.

The claim applies to any source form with the retained coefficient floors.
The residual and samples use the same reciprocal tables as the area program. -/
private theorem rational_form_integrates (slabs : Slabs strip cuts)
    (expressions : RationalMap.Expressions strip.forward) (forms : VectorData (RationalFunction 2) 2)
    (lower : VectorData Rational 2) (floors : DenominatorFloors strip (rationalPullback expressions forms) lower)
    (cell : slabs.Cell) :
    let pulled := rationalPullback expressions forms
    let data := reciprocalData strip pulled lower
    Family.Integrates (rationalCurvatureFamilies pulled data slabs cell)
      (fun point => (rationalCurl (curlPartials pulled)).eval (Point.environment ⟨point.re, point.im⟩))
      (Family.reciprocalCurlScale data) (rationalCurvaturePrograms slabs expressions forms lower floors cell) := by
  let pulled := rationalPullback expressions forms
  let data := reciprocalData strip pulled lower
  let family := rationalCurvatureFamilies pulled data slabs cell
  let bounds := cell_bounds pulled data slabs (reciprocal_bounds pulled lower floors) cell
  let models := reciprocal_models pulled data
  let partials := curlPartials pulled
  let curl := rationalCurl partials
  have original : Family.CurlPartials pulled partials := ⟨rfl, rfl⟩
  exact Family.Integrates.ofProgram family (fun point => curl.eval (Point.environment ⟨point.re, point.im⟩))
    (Family.reciprocalCurlScale data) (Family.reciprocalCurlScale_nonnegative bounds)
    (Family.reciprocalProgramScale (slabs.stripAt cell).box data) (Family.reciprocalProgramScale_nonnegative bounds)
    (Family.reciprocal_coherent family bounds models original curl rfl)
    (Family.reciprocalCurlScale_le_programScale bounds)
    (rationalCurvaturePrograms slabs expressions forms lower floors cell) rfl
    (Family.reciprocal_curl_error_le bounds models original curl rfl)

/-- Adopt the original side and area programs and their oriented Green comparison. -/
private def rationalSources (slabs : Slabs strip cuts) (expressions : RationalMap.Expressions strip.forward)
    (forms : VectorData (RationalFunction 2) 2) (lower : VectorData Rational 2)
    (floors : DenominatorFloors strip (rationalPullback expressions forms) lower)
    (cell : slabs.Cell) {integrand : Canonical → Rational} {scale : Rational}
    (integrates : Family.Integrates
      (rationalCurvatureFamilies (rationalPullback expressions forms)
        (reciprocalData strip (rationalPullback expressions forms) lower) slabs cell) integrand scale
      (rationalCurvaturePrograms slabs expressions forms lower floors cell)) :
    (sides : VectorData RefinementProgram 4) ×
      Family.SourceComparison (rationalCurvaturePrograms slabs expressions forms lower floors cell) sides := by
  let pulled := rationalPullback expressions forms
  let data := reciprocalData strip pulled lower
  let family := rationalCurvatureFamilies pulled data slabs cell
  let bounds := cell_bounds pulled data slabs (reciprocal_bounds pulled lower floors) cell
  let area := rationalCurvatureProgram pulled data family bounds
  let sides := rationalSidePrograms pulled data bounds
  let exterior := RefinementProgram.outputSum (Family.sidePrograms sides.val)
  have bottom := (sides.property 0).congr (fun time _ _ => Box.sideCoefficient_original _ _ 0 time)
  have right := (sides.property 1).congr (fun time _ _ => Box.sideCoefficient_original _ _ 1 time)
  have top := (sides.property 2).congr (fun time _ _ => Box.sideCoefficient_original _ _ 2 time)
  have left := (sides.property 3).congr (fun time _ _ => Box.sideCoefficient_original _ _ 3 time)
  exact ⟨sides.val, Family.reciprocal_source_comparison family bounds (reciprocal_models pulled data)
    integrates sides.val bottom right top left area.output exterior rfl rfl⟩

/-- Green comparison for the actual signed pullback of an original rational one-form.

The area program integrates its original spatial curl and the boundary
programs retain the four original directed side restrictions. Only the
actual pulled coefficient denominator floors are inputs. -/
def rationalFormSources (slabs : Slabs strip cuts) (expressions : RationalMap.Expressions strip.forward)
    (forms : VectorData (RationalFunction 2) 2) (lower : VectorData Rational 2)
    (floors : DenominatorFloors strip (rationalPullback expressions forms) lower)
    (cell : slabs.Cell) :
    (sides : VectorData RefinementProgram 4) ×
      Family.SourceComparison (rationalCurvaturePrograms slabs expressions forms lower floors cell) sides :=
  rationalSources slabs expressions forms lower floors cell
    (rational_form_integrates slabs expressions forms lower floors cell)

/-- The original rational Green program integrates the physical curl with the chart's signed Jacobian.

Both coordinate derivatives use the actual physical form coefficients.
The local source program and its reciprocal family keep their original
samples and budget. -/
theorem rationalForm_mapped_integrates (slabs : Slabs strip cuts)
    (expressions : RationalMap.Expressions strip.forward) (forms : VectorData (RationalFunction 2) 2)
    (lower : VectorData Rational 2) (floors : DenominatorFloors strip (rationalPullback expressions forms) lower)
    (cell : slabs.Cell)
    (mapDefined : ∀ tag : Canonical, (slabs.stripAt cell).box.Contains tag → strip.forward.Defined ⟨tag.re, tag.im⟩)
    (formDefined : ∀ tag : Canonical, (slabs.stripAt cell).box.Contains tag → ∀ coordinate,
      (forms.get coordinate).Defined (Point.environment (strip.forward.eval ⟨tag.re, tag.im⟩))) :
    let pulled := rationalPullback expressions forms
    let data := reciprocalData strip pulled lower
    Family.Integrates (rationalCurvatureFamilies pulled data slabs cell)
      (fun tag => (RationalFunction.sub ((forms.get 1).derivative 0) ((forms.get 0).derivative 1)).eval
        (Point.environment (strip.forward.eval ⟨tag.re, tag.im⟩)) *
        expressions.determinant.eval (Point.environment (⟨tag.re, tag.im⟩ : Point Rational)))
      (Family.reciprocalCurlScale data) (rationalCurvaturePrograms slabs expressions forms lower floors cell) := by
  let pulled := rationalPullback expressions forms
  let sourcePartials := curlPartials pulled
  let targetPartials : RationalMap.FirstDerivatives := vectorOfFn fun direction =>
    vectorOfFn fun coordinate => (forms.get coordinate).derivative direction
  have targetOriginal (direction coordinate : Fin 2) :
      (targetPartials.get direction).get coordinate = (forms.get coordinate).derivative direction := by
    dsimp only [targetPartials]
    rewrite [vectorOfFn_apply, vectorOfFn_apply]
    rfl
  let targetCurl := RationalFunction.sub ((forms.get 1).derivative 0) ((forms.get 0).derivative 1)
  have curlOriginal :
      targetCurl = RationalFunction.sub ((targetPartials.get 0).get 1) ((targetPartials.get 1).get 0) := by
    rewrite [targetOriginal 0 1, targetOriginal 1 0]
    rfl
  exact Family.Integrates.pullbackForm expressions (RationalMap.composeForm_original _ _)
    mapDefined formDefined targetPartials targetOriginal sourcePartials rfl rfl
    (rationalCurl sourcePartials) targetCurl rfl curlOriginal
    (rational_form_integrates slabs expressions forms lower floors cell)

/-- Each rational-form Green side program admits the actual signed restriction of the pulled form. -/
theorem rationalFormSources_admits (slabs : Slabs strip cuts)
    (expressions : RationalMap.Expressions strip.forward) (forms : VectorData (RationalFunction 2) 2)
    (lower : VectorData Rational 2) (floors : DenominatorFloors strip (rationalPullback expressions forms) lower)
    (cell : slabs.Cell) (side : Fin 4) :
    (((rationalFormSources slabs expressions forms lower floors cell).1).get side).Admits
      (Box.sideCoefficient (slabs.stripAt cell).box (rationalPullback expressions forms) side) := by
  unfold rationalFormSources rationalSources
  let pulled := rationalPullback expressions forms
  let data := reciprocalData strip pulled lower
  let bounds := cell_bounds pulled data slabs (reciprocal_bounds pulled lower floors) cell
  exact (rationalSidePrograms pulled data bounds).property side

/-- The actual same-stage comparison scale for one original pulled rational one-form and its sides. -/
def rationalFormSideScale (slabs : Slabs strip cuts) (expressions : RationalMap.Expressions strip.forward)
    (forms : VectorData (RationalFunction 2) 2) (lower : VectorData Rational 2)
    (cell : slabs.Cell) (sides : VectorData RefinementProgram 4) : Rational :=
  let data := reciprocalData strip (rationalPullback expressions forms) lower
  Family.sideComparisonScale (slabs.stripAt cell).box (Reciprocal.valueScale (data.get 0))
    (Reciprocal.valueScale (data.get 1)) sides

/-- Original coefficient floors make the corresponding side comparison scale nonnegative. -/
theorem rationalFormSideScale_nonnegative (slabs : Slabs strip cuts)
    (expressions : RationalMap.Expressions strip.forward) (forms : VectorData (RationalFunction 2) 2)
    (lower : VectorData Rational 2) (floors : DenominatorFloors strip (rationalPullback expressions forms) lower)
    (cell : slabs.Cell) (sides : VectorData RefinementProgram 4) :
    0 ≤ rationalFormSideScale slabs expressions forms lower cell sides := by
  let pulled := rationalPullback expressions forms
  let data := reciprocalData strip pulled lower
  let bounds := cell_bounds pulled data slabs (reciprocal_bounds pulled lower floors) cell
  exact Family.sideComparisonScale_nonnegative (slabs.stripAt cell).box
    (Reciprocal.valueScale_nonnegative bounds.1) (Reciprocal.valueScale_nonnegative bounds.2) sides

/-- Pay the real original Green area sample against the same-stage signed side source sum.

Both sample indices are the displayed original reciprocal stages. The
actual source coefficients and their four admissions pay the same-stage
comparison with an explicit scale decaying geometrically. -/
theorem rationalForm_side_sample_error (slabs : Slabs strip cuts)
    (expressions : RationalMap.Expressions strip.forward) (forms : VectorData (RationalFunction 2) 2)
    (lower : VectorData Rational 2) (floors : DenominatorFloors strip (rationalPullback expressions forms) lower)
    (cell : slabs.Cell) (sides : VectorData RefinementProgram 4)
    (admitted : ∀ side, (sides.get side).Admits
      (Box.sideCoefficient (slabs.stripAt cell).box (rationalPullback expressions forms) side)) (stage : Nat) :
    normSq ((rationalCurvaturePrograms slabs expressions forms lower floors cell).approximation.sample stage -
      (RefinementProgram.geometricSum (Family.sidePrograms sides)).sample stage) ≤
        quarterRadius (rationalFormSideScale slabs expressions forms lower cell sides) stage := by
  let pulled := rationalPullback expressions forms
  let data := reciprocalData strip pulled lower
  let family := rationalCurvatureFamilies pulled data slabs cell
  let bounds := cell_bounds pulled data slabs (reciprocal_bounds pulled lower floors) cell
  let meaning := rational_form_integrates slabs expressions forms lower floors cell
  have bottom := (admitted 0).congr (fun time _ _ => Box.sideCoefficient_original _ _ 0 time)
  have right := (admitted 1).congr (fun time _ _ => Box.sideCoefficient_original _ _ 1 time)
  have top := (admitted 2).congr (fun time _ _ => Box.sideCoefficient_original _ _ 2 time)
  have left := (admitted 3).congr (fun time _ _ => Box.sideCoefficient_original _ _ 3 time)
  rw [meaning.sample stage]
  exact Family.reciprocal_side_sample_error_le family bounds (reciprocal_models pulled data)
    sides bottom right top left stage

variable {metric : Field} {partials : Field.Expressions metric} {connection : Connection.Expressions metric partials}
    {curvature : Curvature.Expressions connection} {parameter : Rational} {density : RationalFunction 2}
    {factor : Field.DeterminantFactor.Factorization metric parameter density}

/-- The actual finite rational programs integrate the original signed physical curvature on each selected slab.

The physical coefficients are identified with the original scaled metric
by finite numerator and denominator identities. Their derivative banks
are built from the same coefficients. Actual chart containment admits every
image point. The existing pullback Green law supplies the same signed
curvature integrand as the exact polynomial specialization.
-/
theorem rational_curvature_integrates (slabs : Slabs strip cuts) (regular : strip.Regular)
    (expressions : RationalMap.Expressions strip.forward) (scaled : Connection.Scaled curvature factor)
    (forms : VectorData (RationalFunction 2) 2)
    (identities : ∀ coordinate, (forms.get coordinate).Identity (scaled.forms.get coordinate))
    (formDefined : ∀ point, strip.Contains point → ∀ coordinate, (forms.get coordinate).Defined point.environment)
    (metricAdmitted : ∀ point, strip.Contains point → metric.Admitted point)
    (densityDefined : ∀ point, strip.Contains point → density.Defined point.environment)
    (lower : VectorData Rational 2) (floors : DenominatorFloors strip (rationalPullback expressions forms) lower)
    (cell : slabs.Cell) :
    let pulled := rationalPullback expressions forms
    let data := reciprocalData strip pulled lower
    Family.Integrates (rationalCurvatureFamilies pulled data slabs cell) (curvatureIntegrand strip expressions scaled)
      (Family.reciprocalCurlScale data) (rationalCurvaturePrograms slabs expressions forms lower floors cell) := by
  let pulled := rationalPullback expressions forms
  let data := reciprocalData strip pulled lower
  let targetPartials : RationalMap.FirstDerivatives := vectorOfFn fun direction =>
    vectorOfFn fun coordinate => (forms.get coordinate).derivative direction
  have targetOriginal : ∀ direction coordinate,
      (targetPartials.get direction).get coordinate = (forms.get coordinate).derivative direction := by
    intro direction coordinate
    dsimp only [targetPartials]
    rewrite [vectorOfFn_apply, vectorOfFn_apply]
    rfl
  let targetCurl := ((targetPartials.get 0).get 1).sub ((targetPartials.get 1).get 0)
  have imageMem (tag : Canonical) (inside : (slabs.stripAt cell).box.Contains tag) :
      strip.Contains (strip.forward.eval ⟨tag.re, tag.im⟩) := by
    let point : Point Rational := ⟨tag.re, tag.im⟩
    have source : (slabs.stripAt cell).box.Contains ⟨point.x, point.y⟩ := by
      cases tag
      exact inside
    have child := slabs.contains_parent cell ((chart (slabs.regularAt regular cell)).image_mem point source)
    rewrite [slabs.forwardAt cell] at child
    exact child
  have mapDefined (tag : Canonical) (inside : (slabs.stripAt cell).box.Contains tag) :
      strip.forward.Defined ⟨tag.re, tag.im⟩ := by
    have original := forward_defined (slabs.regularAt regular cell) ⟨tag.re, tag.im⟩ ⟨inside.1, inside.2.1⟩
    rewrite [slabs.forwardAt cell] at original
    exact original
  have bounds := cell_bounds pulled data slabs (reciprocal_bounds pulled lower floors) cell
  have derivatives : Family.CurlPartials pulled (curlPartials pulled) := ⟨rfl, rfl⟩
  exact scaled.mapped_integrates expressions identities (RationalMap.composeForm_original _ _) rfl
    mapDefined (fun tag inside => formDefined _ (imageMem tag inside)) targetPartials targetOriginal
    (rationalCurl (curlPartials pulled)) targetCurl derivatives rfl rfl
    (rationalCurvatureFamilies pulled data slabs cell) bounds (reciprocal_models pulled data)
    (rationalCurvaturePrograms slabs expressions forms lower floors cell) rfl
    (fun tag inside => metricAdmitted _ (imageMem tag inside))
    (fun tag inside => densityDefined _ (imageMem tag inside))
    (fun tag inside => Curvature.Values.ofExpressions connection _ (metricAdmitted _ (imageMem tag inside)))

/-- The original rational slab area and the four original signed side programs satisfy native Stokes.

The same pulled forms and reciprocal data prepare the selected slab's
area and the independent directed side programs. The mapped curvature
meaning and original whole-cell side admissions pay their exact output
comparison.
-/
def rationalCurvatureSources (slabs : Slabs strip cuts) (regular : strip.Regular)
    (expressions : RationalMap.Expressions strip.forward) (scaled : Connection.Scaled curvature factor)
    (forms : VectorData (RationalFunction 2) 2)
    (identities : ∀ coordinate, (forms.get coordinate).Identity (scaled.forms.get coordinate))
    (formDefined : ∀ point, strip.Contains point → ∀ coordinate, (forms.get coordinate).Defined point.environment)
    (metricAdmitted : ∀ point, strip.Contains point → metric.Admitted point)
    (densityDefined : ∀ point, strip.Contains point → density.Defined point.environment)
    (lower : VectorData Rational 2) (floors : DenominatorFloors strip (rationalPullback expressions forms) lower)
    (cell : slabs.Cell) :
    (sides : VectorData RefinementProgram 4) ×
      Family.SourceComparison (rationalCurvaturePrograms slabs expressions forms lower floors cell) sides :=
  rationalSources slabs expressions forms lower floors cell
    (rational_curvature_integrates slabs regular expressions scaled forms identities
      formDefined metricAdmitted densityDefined lower floors cell)

/-- Each saved rational side program admits the actual pulled form on that original signed slab side. -/
theorem rationalCurvatureSources_admits (slabs : Slabs strip cuts) (regular : strip.Regular)
    (expressions : RationalMap.Expressions strip.forward) (scaled : Connection.Scaled curvature factor)
    (forms : VectorData (RationalFunction 2) 2)
    (identities : ∀ coordinate, (forms.get coordinate).Identity (scaled.forms.get coordinate))
    (formDefined : ∀ point, strip.Contains point → ∀ coordinate, (forms.get coordinate).Defined point.environment)
    (metricAdmitted : ∀ point, strip.Contains point → metric.Admitted point)
    (densityDefined : ∀ point, strip.Contains point → density.Defined point.environment)
    (lower : VectorData Rational 2) (floors : DenominatorFloors strip (rationalPullback expressions forms) lower)
    (cell : slabs.Cell) (side : Fin 4) :
    (((rationalCurvatureSources slabs regular expressions scaled forms identities formDefined metricAdmitted
      densityDefined lower floors cell).1).get side).Admits
      (Box.sideCoefficient (slabs.stripAt cell).box (rationalPullback expressions forms) side) := by
  unfold rationalCurvatureSources rationalSources
  let pulled := rationalPullback expressions forms
  let data := reciprocalData strip pulled lower
  let bounds := cell_bounds pulled data slabs (reciprocal_bounds pulled lower floors) cell
  exact (rationalSidePrograms pulled data bounds).property side

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs
