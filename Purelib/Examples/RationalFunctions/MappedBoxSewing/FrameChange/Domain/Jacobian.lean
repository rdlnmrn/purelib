module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Traces
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Traces.Sources
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsAnchors

public import Purelib.Geometry.Plane.Point.RationalMap.Contraction
import Purelib.Approximation.Gaussian.Coherent.Additive
public import Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Jacobian
import Purelib.RationalFunctions.Curve.Turning.Scale
public import Purelib.RationalFunctions.Curve.Turning
import Purelib.Algebra.Quadratic.Pair.Scale
import Purelib.Data.Rat.Interval.Basic
import Purelib.Data.Gaussian.Cast
import Purelib.Data.Rat.Fraction.Order.Field
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
import Purelib.Geometry.Plane.Metric.Connection.Scaled
public import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Curve
import Purelib.RationalFunctions.Curve.Basic
public import Purelib.Polynomial.Clearance.Pair.Basic
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Approximation.Gaussian.Geometric
import Purelib.RationalFunctions.Multivariate.Identity
import Purelib.Geometry.Plane.Point.RationalMap.Curve
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Metric.Curvature.Expressions
import Purelib.Geometry.Plane.Metric.Connection.Expressions
import Purelib.Geometry.Plane.Metric.Field.Pullback
import Purelib.Geometry.Plane.Metric.Field
public import Purelib.Geometry.Plane.Point.Basic
public import Purelib.Geometry.Plane.Point.Vector.Matrix
public import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Polynomial.Multivariate.Sparse
public import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
public import Purelib.RationalFunctions.Multivariate.Composition.Guarded
public import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
public import Purelib.Geometry.Rational.Affine
public import Purelib.Polynomial.Multivariate.Evaluation
public import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.Approximation.Gaussian.Name.Coherent
public import Purelib.Data.Gaussian.Basic
import Purelib.Geometry.Plane.Point.RationalMap.Composition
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
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Family)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane.Metric.Field (DeterminantFactor Differential)
open Purelib.Geometry.Plane.Metric.Connection (Scaled)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
namespace Jacobian

open Purelib.Data.Gaussian.Basic (add_re add_im sub_re sub_im mul_re mul_im)
open Purelib.Data.Gaussian.Cast (ofCoordinate_re ofCoordinate_im)
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.Geometry.Rational
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Polynomial.Clearance.Pair.Basic (Certificate)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Approximation.Gaussian.Coherent.Additive
open Traces.Sources.Chords

/-- Read the same retained source-side starting vertices once. -/
@[expose] public def starts : VectorData Canonical 4 :=
  let actual := sourcePoints 0
  vectorOfFn fun side => (⟨(actual.get side).x, (actual.get side).y⟩ : Canonical)

/-- Read the same retained source-side finishing vertices once. -/
@[expose] public def finishes : VectorData Canonical 4 :=
  let actual := sourcePoints 1
  vectorOfFn fun side => (⟨(actual.get side).x, (actual.get side).y⟩ : Canonical)

/-- The fixed source axis is the actual frame-change first-column input. -/
@[expose] public def axis : Point Rational := ⟨1, 0⟩

/-- Retain the one actual Jacobian-vector expression shared by all four original source sides. -/
@[expose] public def sourceDirection := slopeExpressions.tangent axis

/-- Construct each missing original contraction tuple once in the actual retained side order. -/
@[expose] public def contractions : DependentVector (fun side => Grid.Jacobian.Contraction slopeExpressions
    (⟨0, 0⟩ : Canonical) (starts.get side) (finishes.get side) axis) :=
  .ofFn fun side => Grid.Jacobian.Contraction.ofDirection slopeExpressions
    (⟨0, 0⟩ : Canonical) (starts.get side) (finishes.get side) axis sourceDirection rfl

/-- Every retained contraction reads the same actual source direction payload. -/
private theorem direction_shared (side : Fin 4) :
    (contractions.get side).direction = sourceDirection := by
  dsimp only [contractions]
  rewrite [DependentVector.ofFn_get]
  exact Grid.Jacobian.Contraction.ofDirection_direction slopeExpressions
    (⟨0, 0⟩ : Canonical) (starts.get side) (finishes.get side) axis sourceDirection rfl

/-- The retained source-side point is the same affine interpolation of its actual endpoints. -/
public theorem source_affine (side : Fin 4) (time : Rational) :
    (⟨((sourcePoints time).get side).x, ((sourcePoints time).get side).y⟩ : Canonical) =
      Affine.line (starts.get side) (finishes.get side - starts.get side) time := by
  rcases side_cases side with rfl | rfl | rfl | rfl
  all_goals
    apply Canonical.ext
    all_goals
      dsimp only [starts, finishes]
      repeat rewrite [vectorOfFn_apply]
      dsimp only [sourcePoints, VectorData.get, Affine.line]
      simp only [add_re, add_im, sub_re, sub_im, mul_re, mul_im, ofCoordinate_re, ofCoordinate_im]
      ring1

/-- The actual retained first Jacobian entry has its genuine finite polynomial coefficient identity. -/
private theorem first_identity : slopeExpressions.jacobian.a.Identity
    (RationalFunction.ofPolynomial (Sparse.sub (Sparse.constant 1) (Sparse.pow (Sparse.atom 1) 2))) := by
  decide

/-- The actual retained lower first-column entry has its genuine finite polynomial coefficient identity. -/
private theorem second_identity : slopeExpressions.jacobian.c.Identity
    (RationalFunction.ofPolynomial (Sparse.mul (Sparse.constant 2) (Sparse.atom 1))) := by
  decide

/-- Genuine map domains and the retained finite tables read the actual first Jacobian column everywhere. -/
public theorem column (point : Point Rational) :
    Point.Vector.transform (Matrix2.RationalFunctions.eval (Point.environment point) slopeExpressions.jacobian)
      axis = (⟨1 - point.y ^ 2, 2 * point.y⟩ : Point Rational) := by
  have domain := slopeExpressions.jacobian_defined point (slope_defined (⟨point.x, point.y⟩ : Canonical))
  apply Point.ext
  · change slopeExpressions.jacobian.a.eval (Point.environment point) * 1 +
      slopeExpressions.jacobian.b.eval (Point.environment point) * 0 = _
    rewrite [mul_one, mul_zero, add_zero,
      first_identity.eval (Point.environment point) domain.1 (RationalFunction.defined_ofPolynomial _ _),
      RationalFunction.eval_ofPolynomial, Sparse.eval_sub, Sparse.eval_constant, Sparse.eval_pow, Sparse.eval_atom]
    rfl
  · change slopeExpressions.jacobian.c.eval (Point.environment point) * 1 +
      slopeExpressions.jacobian.d.eval (Point.environment point) * 0 = _
    rewrite [mul_one, mul_zero, add_zero,
      second_identity.eval (Point.environment point) domain.2.2.1 (RationalFunction.defined_ofPolynomial _ _),
      RationalFunction.eval_ofPolynomial, Sparse.eval_mul, Sparse.eval_constant, Sparse.eval_atom]
    rfl

/-- The retained second horizontal entry has its actual polynomial coefficient table. -/
private theorem upper_identity : slopeExpressions.jacobian.b.Identity
    (RationalFunction.ofPolynomial (Sparse.mul (Sparse.constant (-2))
      (Sparse.mul (Sparse.add (Sparse.constant 1) (Sparse.atom 0)) (Sparse.atom 1)))) := by decide

/-- The retained final Jacobian entry has its actual polynomial coefficient table. -/
private theorem final_identity : slopeExpressions.jacobian.d.Identity
    (RationalFunction.ofPolynomial (Sparse.mul (Sparse.constant 2)
      (Sparse.add (Sparse.constant 1) (Sparse.atom 0)))) := by decide

/-- All four original Jacobian entries read their actual radial-chart polynomial matrix. -/
public theorem jacobian_value (point : Point Rational) :
    Matrix2.RationalFunctions.eval (Point.environment point) slopeExpressions.jacobian =
      (⟨1 - point.y ^ 2, -(2 * (1 + point.x) * point.y), 2 * point.y, 2 * (1 + point.x)⟩ : Matrix2 Rational) := by
  have domain := slopeExpressions.jacobian_defined point (slope_defined (⟨point.x, point.y⟩ : Canonical))
  apply Matrix2.ext
  · change slopeExpressions.jacobian.a.eval (Point.environment point) = _
    rewrite [first_identity.eval (Point.environment point) domain.1 (RationalFunction.defined_ofPolynomial _ _),
      RationalFunction.eval_ofPolynomial, Sparse.eval_sub, Sparse.eval_constant, Sparse.eval_pow, Sparse.eval_atom]
    rfl
  · change slopeExpressions.jacobian.b.eval (Point.environment point) = _
    rewrite [upper_identity.eval (Point.environment point) domain.2.1 (RationalFunction.defined_ofPolynomial _ _),
      RationalFunction.eval_ofPolynomial, Sparse.eval_mul, Sparse.eval_mul, Sparse.eval_add,
      Sparse.eval_constant, Sparse.eval_constant, Sparse.eval_atom, Sparse.eval_atom,
      Point.environment_zero, Point.environment_one]
    ring1
  · change slopeExpressions.jacobian.c.eval (Point.environment point) = _
    rewrite [second_identity.eval (Point.environment point) domain.2.2.1
      (RationalFunction.defined_ofPolynomial _ _), RationalFunction.eval_ofPolynomial,
      Sparse.eval_mul, Sparse.eval_constant, Sparse.eval_atom]
    rfl
  · change slopeExpressions.jacobian.d.eval (Point.environment point) = _
    rewrite [final_identity.eval (Point.environment point) domain.2.2.2
      (RationalFunction.defined_ofPolynomial _ _), RationalFunction.eval_ofPolynomial,
      Sparse.eval_mul, Sparse.eval_add, Sparse.eval_constant, Sparse.eval_constant, Sparse.eval_atom]
    rfl

/-- Retain the four actual entry-square payments as one shared scalar ceiling. -/
@[expose] public def ceiling : Rational := 1 + 16 + 4 + 16

/-- The radial-chart scalar matrix has a true determinant floor and entry-square ceiling on the unit box. -/
private theorem matrix_bounds (x y : Rational)
    (inside : 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1) :
    let actual : Matrix2 Rational := ⟨1 - y ^ 2, -(2 * (1 + x) * y), 2 * y, 2 * (1 + x)⟩
    4 ≤ actual.determinant ^ 2 ∧ actual.a ^ 2 + actual.b ^ 2 + actual.c ^ 2 + actual.d ^ 2 ≤ ceiling := by
  have radialLower : (1 : Rational) ≤ 1 + x :=
    (show (1 : Rational) = 1 + 0 by decide).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl 1) inside.1)
  have radialUpper : 1 + x ≤ (2 : Rational) :=
    (Arithmetic.add_le_add_direct (Basic.le_refl 1) inside.2.1).trans_eq (by decide)
  have radialSquare : (1 + x) ^ 2 ≤ (4 : Rational) :=
    (Arithmetic.pow_le_pow_direct ((by decide : (0 : Rational) ≤ 1).trans radialLower) radialUpper 2).trans_eq
      (by decide)
  have yNonnegative := Arithmetic.sq_nonneg_direct y
  have ySquare : y ^ 2 ≤ (1 : Rational) :=
    (Arithmetic.pow_le_pow_direct inside.2.2.1 inside.2.2.2 2).trans_eq (by decide)
  have circleLower : (1 : Rational) ≤ 1 + y ^ 2 :=
    (show (1 : Rational) = 1 + 0 by decide).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl 1) yNonnegative)
  have determinantLower : (2 : Rational) ≤ 2 * (1 + x) * (1 + y ^ 2) := by
    have product := Arithmetic.mul_le_mul_direct radialLower circleLower
      (by decide : (0 : Rational) ≤ 1) ((by decide : (0 : Rational) ≤ 1).trans radialLower)
    rewrite [show (1 : Rational) * 1 = 1 by decide] at product
    have scaled := Arithmetic.mul_le_mul_of_nonneg_left_direct product (by decide : (0 : Rational) ≤ 2)
    exact (show (2 : Rational) = 2 * 1 by decide).trans_le (scaled.trans_eq (by ring1))
  have determinantSquare : (4 : Rational) ≤ (2 * (1 + x) * (1 + y ^ 2)) ^ 2 :=
    (show (4 : Rational) = 2 ^ 2 by decide).trans_le
      (Arithmetic.pow_le_pow_direct (by decide) determinantLower 2)
  have firstUpper : 1 - y ^ 2 ≤ (1 : Rational) :=
    Arithmetic.sub_le_iff_le_add_direct.mpr circleLower
  have firstSquare : (1 - y ^ 2) ^ 2 ≤ (1 : Rational) :=
    (Arithmetic.pow_le_pow_direct (Arithmetic.sub_nonneg_direct ySquare) firstUpper 2).trans_eq (by decide)
  have upperSquare : (-(2 * (1 + x) * y)) ^ 2 ≤ (16 : Rational) := by
    have product := Arithmetic.mul_le_mul_direct radialSquare ySquare yNonnegative (by decide : (0 : Rational) ≤ 4)
    have scaled := Arithmetic.mul_le_mul_of_nonneg_left_direct product (by decide : (0 : Rational) ≤ 4)
    exact (show (-(2 * (1 + x) * y)) ^ 2 = 4 * ((1 + x) ^ 2 * y ^ 2) by ring1).trans_le
      (scaled.trans_eq (by decide))
  have lowerSquare : (2 * y) ^ 2 ≤ (4 : Rational) :=
    (show (2 * y) ^ 2 = 4 * y ^ 2 by ring1).trans_le
      ((Arithmetic.mul_le_mul_of_nonneg_left_direct ySquare (by decide : (0 : Rational) ≤ 4)).trans_eq (by decide))
  have finalSquare : (2 * (1 + x)) ^ 2 ≤ (16 : Rational) :=
    (show (2 * (1 + x)) ^ 2 = 4 * (1 + x) ^ 2 by ring1).trans_le
      ((Arithmetic.mul_le_mul_of_nonneg_left_direct radialSquare (by decide : (0 : Rational) ≤ 4)).trans_eq
        (by decide))
  constructor
  · exact (show (⟨1 - y ^ 2, -(2 * (1 + x) * y), 2 * y, 2 * (1 + x)⟩ : Matrix2 Rational).determinant ^ 2 =
        (2 * (1 + x) * (1 + y ^ 2)) ^ 2 by dsimp only [Matrix2.determinant]; ring1).trans_ge determinantSquare
  · exact (Arithmetic.add_le_add_direct
      (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct firstSquare upperSquare) lowerSquare)
      finalSquare)

/-- Genuine original map domains and all four actual tables give the covered Jacobian bounds. -/
public theorem bounds : Grid.Jacobian.Bounds slopeExpressions Box.unit 4 ceiling := by
  intro point inside
  refine ⟨slope_defined point, ?_⟩
  rewrite [jacobian_value (⟨point.re, point.im⟩ : Point Rational)]
  exact matrix_bounds point.re point.im inside

/-- Each retained actual direction keeps the genuine unit Jacobian denominator products. -/
public theorem direction_denominator (side : Fin 4) (point : Point Rational) :
    (contractions.get side).direction.x.denominator.eval (Point.environment point) = 1 ∧
      (contractions.get side).direction.y.denominator.eval (Point.environment point) = 1 := by
  rewrite [(contractions.get side).direction_original]
  have actual := slopeExpressions.tangent_denominators axis point
  have first : slopeExpressions.jacobian.a.denominator.terms = (Sparse.constant (1 : Rational)).terms := by decide
  have second : slopeExpressions.jacobian.b.denominator.terms = (Sparse.constant (1 : Rational)).terms := by decide
  have third : slopeExpressions.jacobian.c.denominator.terms = (Sparse.constant (1 : Rational)).terms := by decide
  have fourth : slopeExpressions.jacobian.d.denominator.terms = (Sparse.constant (1 : Rational)).terms := by decide
  constructor
  · rewrite [actual.1, Sparse.eval_eq_of_terms_eq (Point.environment point) first,
      Sparse.eval_eq_of_terms_eq (Point.environment point) second, Sparse.eval_constant]
    decide
  · rewrite [actual.2, Sparse.eval_eq_of_terms_eq (Point.environment point) third,
      Sparse.eval_eq_of_terms_eq (Point.environment point) fourth, Sparse.eval_constant]
    decide

/-- Original composition and denominator tables give the true uniform lower bound on each retained clearing cache. -/
public theorem denominator_lower (side : Fin 4) (parameters : Canonical) :
    1 ≤ (contractions.get side).source.denominator.eval
      (Point.environment (⟨parameters.re, parameters.im⟩ : Point Rational)) := by
  apply (contractions.get side).denominator_lower parameters
  intro entry
  have actual := direction_denominator side
    ((contractions.get side).points.eval (⟨parameters.re, parameters.im⟩ : Point Rational))
  refine Fin.cases ?_ (fun index => Fin.cases ?_ (fun empty => Fin.elim0 empty) index) entry
  · exact (show (1 : Rational) ≤ 1 by decide).trans_eq actual.1.symm
  · exact (show (1 : Rational) ≤ 1 by decide).trans_eq actual.2.symm

/-- The same retained scalar entry payments give a true positive ceiling. -/
public theorem ceiling_positive : 0 < ceiling :=
  Arithmetic.add_pos_of_pos_of_nonneg_direct
    (Arithmetic.add_pos_of_pos_of_nonneg_direct
      (Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide : (0 : Rational) < 1) (by decide)) (by decide))
    (by decide)

/-- All retained contractions share the same paid scalar image floor. -/
@[expose] public def floor : Rational := 1 ^ 2 * (4 * 1 / ceiling)

/-- Every original source-side start belongs to its same retained unit box. -/
public theorem starts_inside (side : Fin 4) : Box.unit.Contains (starts.get side) := by
  rcases side_cases side with rfl | rfl | rfl | rfl <;> decide

/-- Every original source-side finish belongs to its same retained unit box. -/
public theorem finishes_inside (side : Fin 4) : Box.unit.Contains (finishes.get side) := by
  rcases side_cases side with rfl | rfl | rfl | rfl <;> decide

/-- The original guarded clearing bound gives its true squared denominator floor. -/
public theorem denominator_squared (side : Fin 4) (point : Canonical) :
    1 ≤ (contractions.get side).source.denominator.eval
      (Point.environment (⟨point.re, point.im⟩ : Point Rational)) ^ 2 :=
  (show (1 : Rational) = 1 ^ 2 by decide).trans_le
    (Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 1) (denominator_lower side point) 2)

/-- The actual prepared-grid type retains its same contraction coordinate and Horner owners. -/
public abbrev Prepared (side : Fin 4) :=
  {actual : Grid.Prepared Box.unit ((contractions.get side).coordinates 0) ((contractions.get side).coordinates 1)
    (contractions.get side).horizontalBounds (contractions.get side).verticalBounds floor //
    Grid.CanonicalVertices actual}

/-- Prepare each missing original domain grid once from the same retained contraction tuple and genuine bounds. -/
@[expose] public def prepared : DependentVector Prepared :=
  .ofFn fun side => (contractions.get side).prepare Box.unit (by decide) (starts_inside side) (finishes_inside side)
    1 4 1 ceiling (by decide) (by decide) (by decide) ceiling_positive (by decide) bounds
    (fun point _ => denominator_squared side point)

/-- The actual prepared-grid payment is strictly positive. -/
public theorem floor_positive : 0 < floor :=
  Grid.Jacobian.floor_positive 1 4 1 ceiling (by decide) (by decide) (by decide) ceiling_positive

/-- The retained original chart and denominator bounds derive the true whole-unit image floor. -/
public theorem field_floor (side : Fin 4) : Grid.ImageFloor
    ((contractions.get side).coordinates 0) ((contractions.get side).coordinates 1) Box.unit floor :=
  Grid.Jacobian.image_floor slopeExpressions Box.unit (⟨0, 0⟩ : Canonical) (starts.get side) (finishes.get side) axis
    (by decide) (starts_inside side) (finishes_inside side)
    (contractions.get side).direction (contractions.get side).points (contractions.get side).composition.1
    (contractions.get side).direction_original (contractions.get side).points_original
    (contractions.get side).parameterSource (contractions.get side).composition.2
    (contractions.get side).source (contractions.get side).coordinates (contractions.get side).coordinates_original
    1 4 1 ceiling (by decide) (by decide) (by decide) ceiling_positive (by decide) bounds
    (fun point _ => denominator_squared side point)

/-- Construct only the missing terminal polynomial restrictions from each same retained coordinate pair. -/
@[expose] public def terminalEdges : VectorData PolynomialEdge 4 :=
  vectorOfFn fun side =>
    let actual := (contractions.get side).coordinates
    Grid.segment (actual 0) (actual 1) ⟨1, 0⟩ ⟨1, 1⟩

/-- Every terminal polynomial edge has its exact original same-coordinate restriction constructor. -/
public theorem terminal_original (side : Fin 4) : terminalEdges.get side =
    Grid.segment ((contractions.get side).coordinates 0) ((contractions.get side).coordinates 1) ⟨1, 0⟩ ⟨1, 1⟩ :=
  vectorOfFn_apply _ side

/-- Each terminal restriction has its genuine original unit endpoints. -/
public theorem terminal_unit (side : Fin 4) :
    (terminalEdges.get side).start = 0 ∧ (terminalEdges.get side).stop = 1 := by
  rewrite [terminal_original side]
  exact Grid.segment_unit _ _ _ _

/-- Both actual terminal restriction endpoints give a proper source interval. -/
public theorem terminal_proper (side : Fin 4) : (terminalEdges.get side).start < (terminalEdges.get side).stop := by
  rewrite [(terminal_unit side).1, (terminal_unit side).2]
  decide

/-- The retained original image floor gives a genuine whole-terminal clearance certificate. -/
public def terminalClearance (side : Fin 4) : Certificate (terminalEdges.get side).realPart
    (terminalEdges.get side).imagPart
    ⟨(terminalEdges.get side).start, (terminalEdges.get side).stop, (terminal_proper side).le⟩ :=
  Grid.segment_clearance ((contractions.get side).coordinates 0) ((contractions.get side).coordinates 1)
    Box.unit ⟨1, 0⟩ ⟨1, 1⟩ (terminalEdges.get side) (terminal_original side) (terminal_proper side)
    (by decide) (by decide) floor floor_positive (field_floor side)

/-- Independently scan each genuinely missing terminal restriction once from its derived original clearance. -/
@[expose] public def terminalScans : DependentVector (fun side => Comparison (terminalEdges.get side) 1) :=
  .ofFn fun side => Comparison.ofClearance (terminalEdges.get side) (by decide)
    (terminal_proper side) (terminalClearance side)

/-- Each new terminal scan retains exactly the same original whole unit interval. -/
private theorem terminal_interval (side : Fin 4) : (terminalScans.get side).interval = ⟨0, 1, by decide⟩ := by
  dsimp only [terminalScans]
  rewrite [DependentVector.ofFn_get]
  change (⟨(terminalEdges.get side).start, (terminalEdges.get side).stop,
    (terminal_proper side).le⟩ : Interval.Bounds) = ⟨0, 1, by decide⟩
  exact Traces.Sources.interval_original (terminal_proper side).le (terminal_unit side).1 (terminal_unit side).2

/-- Every terminal field is the original physical Trace curve with its true squared clearing factor. -/
private theorem terminal_trace (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Grid.image ((contractions.get side).coordinates 0) ((contractions.get side).coordinates 1) ⟨1, time⟩ =
      Point.Vector.scale
        ((contractions.get side).source.denominator.eval (Point.environment (⟨1, time⟩ : Point Rational)) ^ 2)
        (⟨((Traces.retained.get side).output.horizontal.curve.point time).re,
          ((Traces.retained.get side).output.horizontal.curve.point time).im⟩ : Point Rational) := by
  have actual := (contractions.get side).terminal_image time
    (slope_defined (Affine.line (starts.get side) (finishes.get side - starts.get side) time))
  have reading := column (⟨(Affine.line (starts.get side) (finishes.get side - starts.get side) time).re,
    (Affine.line (starts.get side) (finishes.get side - starts.get side) time).im⟩ : Point Rational)
  rewrite [reading] at actual
  have affine := congrArg Canonical.im (source_affine side time)
  change ((sourcePoints time).get side).y =
    (Affine.line (starts.get side) (finishes.get side - starts.get side) time).im at affine
  rewrite [← affine] at actual
  rewrite [Traces.point_value side time lower upper]
  exact actual

/-- The complete retained terminal edge has the actual same Trace position and its original squared clearing factor. -/
private theorem terminal_value (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Path.value (terminalEdges.get side) (1 : Rational) time = Pair.scale
      ((contractions.get side).source.denominator.eval (Point.environment (⟨1, time⟩ : Point Rational)) ^ 2)
      ((Traces.retained.get side).output.outputPrepared.position 1 time) := by
  rewrite [terminal_original side, Grid.segment_value]
  have parameter : Affine.line (⟨1, 0⟩ : Canonical) (⟨1, 1⟩ - ⟨1, 0⟩) time = ⟨1, time⟩ := by
    apply Canonical.ext
    all_goals
      dsimp only [Affine.line]
      simp only [add_re, add_im, sub_re, sub_im, mul_re, mul_im, ofCoordinate_re, ofCoordinate_im]
      ring1
  rewrite [parameter]
  change _ = Pair.scale _ ⟨((Traces.retained.get side).output.outputCurve.point time).re,
    ((Traces.retained.get side).output.outputCurve.point time).im⟩
  rewrite [Traces.output_curve_original side]
  exact congrArg (fun value : Point Rational => (⟨value.x, value.y⟩ : Pair Rational 1))
    (terminal_trace side time lower upper)

/-- The inverse retained clearing square is the actual positive whole-interval trace-to-terminal factor. -/
private def scaleAt (side : Fin 4) (time : Rational) : Rational :=
  ((contractions.get side).source.denominator.eval (Point.environment (⟨1, time⟩ : Point Rational)) ^ 2)⁻¹

/-- The genuine original clearing lower bound makes the whole-curve comparison factor positive. -/
private theorem scaleAt_positive (side : Fin 4) (time : Rational) : 0 < scaleAt side time :=
  Field.inv_pos_direct (Arithmetic.exact_rational_sq_pos
    (((by decide : (0 : Rational) < 1).trans_le (denominator_lower side ⟨1, time⟩)).ne'))

/-- The original Trace position is the same complete terminal polynomial path times its true positive inverse square. -/
private theorem position_scale (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (Traces.retained.get side).output.outputPrepared.position 1 time =
      Pair.scale (scaleAt side time) (Path.value (terminalEdges.get side) (1 : Rational) time) := by
  have actual := congrArg (Pair.scale (scaleAt side time)) (terminal_value side time lower upper)
  dsimp only [scaleAt] at actual
  rewrite [Pair.scale_scale, Fraction.Field.inv_mul_cancel _
    (Arithmetic.exact_rational_sq_pos
      (((by decide : (0 : Rational) < 1).trans_le (denominator_lower side ⟨1, time⟩)).ne')).ne',
    Pair.scale_one] at actual
  exact actual.symm

/-- The retained whole terminal interval gives the same physical unit-side bounds. -/
private theorem terminal_inside (side : Fin 4) (time : Rational)
    (inside : (terminalScans.get side).interval.Contains time) : 0 ≤ time ∧ time ≤ 1 := by
  rewrite [terminal_interval side] at inside
  exact inside

/-- The independent terminal and Trace scans retain both endpoint normalizations and full signed readings.

The geometric comparison uses the entire original curve values and both
positive denominator factors. The original Trace quotient clearing is
handled by its retained preparation; both independently computed covers,
axis endpoints and cut conventions remain supplied unchanged.
-/
public theorem terminal_readings (side : Fin 4) :
    (Traces.Sources.scans.get side).traversal.initial.direction =
        (terminalScans.get side).traversal.initial.direction ∧
    (Traces.Sources.scans.get side).traversal.terminal.direction =
        (terminalScans.get side).traversal.terminal.direction ∧
    (Traces.Sources.scans.get side).traversal.turn = (terminalScans.get side).traversal.turn ∧
    (Traces.Sources.scans.get side).traversal.crossings = (terminalScans.get side).traversal.crossings ∧
    (Traces.retained.get side).output.outputPrepared.edge.doubledWinding = (terminalEdges.get side).doubledWinding := by
  have interval := (terminal_interval side).trans (Traces.Sources.scan_interval side).symm
  have domains time (inside : (terminalScans.get side).interval.Contains time) :
      (Traces.retained.get side).output.outputCurve.denominatorAt time ≠ 0 := by
    rewrite [Traces.output_curve_original side]
    exact Traces.defined side time (terminal_inside side time inside).1 (terminal_inside side time inside).2
  have positive time (_inside : (terminalScans.get side).interval.Contains time) := scaleAt_positive side time
  have positions time (inside : (terminalScans.get side).interval.Contains time) :=
    position_scale side time (terminal_inside side time inside).1 (terminal_inside side time inside).2
  have endpoints := (Traces.retained.get side).output.outputPrepared.directions_eq_of_position_scale
    (terminalScans.get side) (Traces.Sources.scans.get side) interval (scaleAt side) domains positive positions
  exact ⟨endpoints.1, endpoints.2,
    (Traces.retained.get side).output.outputPrepared.turn_eq_of_position_scale
      (terminalScans.get side) (Traces.Sources.scans.get side) interval (scaleAt side) domains positive positions,
    (Traces.retained.get side).output.outputPrepared.crossings_eq_of_position_scale
      (terminalScans.get side) (Traces.Sources.scans.get side) interval (scaleAt side) domains positive positions,
    (Traces.retained.get side).output.outputPrepared.raw_eq_of_position_scale
      (terminalScans.get side) (Traces.Sources.scans.get side) interval (scaleAt side) domains positive positions⟩

/-- The old complete endpoint anchors have the same actual terminal-grid sample phases.

Both equations use the original retained physical Trace samples and the
whole-interval positive-scale comparison, including its two denominators.
-/
private theorem anchor_phases (side : Fin 4) :
    Anchors.firstPhases side =
        (terminalScans.get side).traversal.initial.direction ∧
    Anchors.lastPhases side =
        (terminalScans.get side).traversal.terminal.direction :=
  ⟨(vectorOfFn_apply _ side).trans (terminal_readings side).1,
    (vectorOfFn_apply _ side).trans (terminal_readings side).2.1⟩

/-- The actual physical angular output keeps its original anchors and the independent terminal-grid count.

The coefficient comes from the entire positive-scale scanner comparison.
The existing canonical endpoint folds and period are retained unchanged;
no new source program, observation, prefix or anchor is constructed.
-/
private def sourceReading (side : Fin 4) : Equivalence.NamedEquivalent
    (angularObservations.get side).name
    (CoherentNamed.add
      (subtractName (Anchors.lastEndpoints side).1
        (Anchors.firstEndpoints side).1)
      (CoherentNamed.mul
        (CoherentNamed.Coherence.exact ((terminalScans.get side).traversal.crossings : Canonical))
        Anchors.canonicalFolds.1)).name := by
  have reading : Anchors.readings side =
      CoherentNamed.add
        (subtractName (Anchors.lastEndpoints side).1
          (Anchors.firstEndpoints side).1)
        (CoherentNamed.mul
          (CoherentNamed.Coherence.exact ((terminalScans.get side).traversal.crossings : Canonical))
          Anchors.canonicalFolds.1) :=
    (vectorOfFn_apply _ side).trans
      (congrArg (fun count : Int => CoherentNamed.add
        (subtractName (Anchors.lastEndpoints side).1
          (Anchors.firstEndpoints side).1)
        (CoherentNamed.mul (CoherentNamed.Coherence.exact (count : Canonical))
          Anchors.canonicalFolds.1)) (terminal_readings side).2.2.2.1)
  exact Eq.mp (congrArg (fun target : CoherentNamed =>
    Equivalence.NamedEquivalent (angularObservations.get side).name target.name) reading)
    (Anchors.physicalCanonicalMeanings.get side)

end Jacobian

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
