module

public import Purelib.Examples.RationalFunctions.ReversingChart.Source
public import Purelib.Approximation.Gaussian.Name.Coherent
public import Purelib.Approximation.Gaussian.Equivalence

import Purelib.Geometry.Rational.Box.Polynomial.Rational.Pullback
import Purelib.Geometry.Plane.Point.RationalMap.Curve
import Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Jacobian
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Scale
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Segment
import Purelib.Geometry.Rational.Box.Gaussian.Corners
import Purelib.Geometry.Rational.Affine
import Purelib.RationalFunctions.Curve.Turning.Clearance
import Purelib.RationalFunctions.Curve.Turning.Scale
import Purelib.Geometry.Surfaces.Triangulation.Turning.Path
import Purelib.Topology.Surface.Triangulation.Quadrilateral
import Purelib.Topology.Surface.Triangulation.Boundary.Components
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Geometry.Triangles.Metric.Isometry
import Purelib.Geometry.Surfaces.Triangulation.Face.Isometry
import Purelib.Data.Sign.Pair.Cut
import Purelib.Polynomial.Clearance.Pair.Basic
import Purelib.Algebra.Quadratic.Pair.Scale
import Purelib.Integration.Program.Gaussian.Rational
import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Data.List.Permutation
import Purelib.Data.List.Map
import Purelib.Data.List.Append
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Data.Gaussian.Cast
import Purelib.Tactic.Ring

/-!
# Signed Stokes through a genuinely rational non-affine map

The original map (x/(1+x),-y) carries [0,1]×[0,2] onto
[0,1/2]×[-2,0]. Its signed Jacobian is negative throughout the box.
The original target form Y dX has curl -1. Its actual cached pullback
therefore has positive varying curl 1/(1+x)^2. Independent physical
side programs, including the descending top quotient, derive Stokes.
-/

namespace TestPurelib.RationalFunctions.MappedBoxStokes

open Purelib.Examples.RationalFunctions
open Purelib.Examples.RationalFunctions.ReversingChart
open Purelib.Examples.RationalFunctions.ReversingChart.Source

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Polynomial.Bounds (Horner)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Multivariate.RationalFunction
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.Polynomial.Ascending.Rational.Evaluation (scalarEval)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Point.RationalMap
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box (PolynomialBoundary)
open Purelib.Geometry.Rational.Box
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Family)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Program.Gaussian.Cached.Basic (CachedProgram)
open Purelib.Integration
open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Approximation.Gaussian

/-- Actual image coverage supplies the computed rational inverse as an explicit original source witness. -/
theorem covers (point : Canonical) (inside : imageBox.Contains point) :
    ∃ original : Canonical, box.Contains original ∧ map.eval ⟨original.re, original.im⟩ = ⟨point.re, point.im⟩ :=
  ⟨⟨(inverse.eval ⟨point.re, point.im⟩).x, (inverse.eval ⟨point.re, point.im⟩).y⟩,
    inverse_contains point inside, inverse_image point inside⟩

/-- The same original program has the derived interpretation as target curl times the genuine signed Jacobian. -/
private theorem mapped_integrates : Family.Integrates boundaries
    (fun point => targetCurl.eval (Point.environment (map.eval ⟨point.re, point.im⟩)) *
      expressions.determinant.eval (environment point)) (Family.reciprocalCurlScale data) areaProgram :=
  Family.Integrates.pullbackForm expressions (composeForm_original map targetForms) map_defined target_defined
    targetPartials targetOriginal partials rfl rfl density targetCurl rfl rfl integrates

/-- The actual pulled horizontal coefficient reads its original negative ordinate over squared map denominator. -/
private theorem first_value (point : Canonical) :
    (forms.get 0).eval (environment point) = -point.im / (1 + point.re) ^ 2 := by
  change (forms.get 0).numerator.eval _ / (forms.get 0).denominator.eval _ = _
  rewrite [first_numerator, source_denominator]
  rfl

/-- The actual second pulled coefficient vanishes with its own original retained denominator. -/
private theorem second_value (point : Canonical) : (forms.get 1).eval (environment point) = 0 := by
  change (forms.get 1).numerator.eval _ / (forms.get 1).denominator.eval _ = _
  rewrite [second_numerator]
  exact Fraction.Field.zero_mul_direct _

/-- The independent lower source retains its original empty numerator. -/
private def bottomExpression : RationalPolynomial := ⟨⟨[]⟩, ⟨[1]⟩⟩

/-- The independent right source retains a separate actual zero coefficient table. -/
private def rightExpression : RationalPolynomial := ⟨⟨[0]⟩, ⟨[1]⟩⟩

/-- The independent descending top source keeps its true nonlinear positive quotient. -/
private def topExpression : RationalPolynomial := ⟨⟨[2]⟩, ⟨[4, -4, 1]⟩⟩

/-- The actual fourth source retains its own original zero table and unit denominator. -/
private def leftExpression : RationalPolynomial := ⟨⟨[0, 0]⟩, ⟨[1]⟩⟩

/-- Exact original coefficient readings retain the descending top denominator's genuine square. -/
private theorem top_readings (time : Rational) :
    scalarEval time topExpression.numerator = 2 ∧
      scalarEval time topExpression.denominator = (2 - time) ^ 2 := by
  constructor
  · change 2 + time * 0 = 2
    ring1
  · change 4 + time * (-4 + time * (1 + time * 0)) = (2 - time) ^ 2
    ring1

/-- The actual lower zero source has genuine whole-cell numerator and denominator bounds. -/
private theorem bottom_bounds : RefinementProgram.RationalBounds bottomExpression 1 1 0 := by
  refine ⟨by decide, by decide, ?_⟩
  intro time _ _
  change 1 ≤ 1 + time * 0 ∧ 1 + time * 0 ≤ 1 ∧ (0 : Rational) ^ 2 ≤ 0
  rewrite [show (1 : Rational) + time * 0 = 1 by ring1]
  exact ⟨Basic.le_refl _, Basic.le_refl _, by decide⟩

/-- The separately retained right zero table satisfies its genuine original whole-cell bounds. -/
private theorem right_bounds : RefinementProgram.RationalBounds rightExpression 1 1 0 := by
  refine ⟨by decide, by decide, ?_⟩
  intro time _ _
  change 1 ≤ 1 + time * 0 ∧ 1 + time * 0 ≤ 1 ∧ (0 + time * 0 : Rational) ^ 2 ≤ 0
  rewrite [show (1 : Rational) + time * 0 = 1 by ring1, show (0 : Rational) + time * 0 = 0 by ring1]
  exact ⟨Basic.le_refl _, Basic.le_refl _, by decide⟩

/-- True whole-unit inequalities give the original descending top source a uniform positive denominator floor. -/
private theorem top_bounds : RefinementProgram.RationalBounds topExpression 1 4 4 := by
  refine ⟨by decide, by decide, ?_⟩
  intro time lower upper
  rewrite [(top_readings time).1, (top_readings time).2]
  have positive : (1 : Rational) ≤ 2 - time :=
    (show (1 : Rational) = 2 - 1 by decide).trans_le (Arithmetic.sub_le_sub_left_direct upper 2)
  have bounded : 2 - time ≤ (2 : Rational) :=
    (Arithmetic.sub_le_sub_left_direct lower 2).trans_eq (by ring1)
  exact ⟨(show (1 : Rational) = 1 ^ 2 by decide).trans_le
    (Arithmetic.pow_le_pow_direct (by decide) positive 2),
    (Arithmetic.pow_le_pow_direct ((by decide : (0 : Rational) ≤ 1).trans positive) bounded 2).trans_eq (by decide),
    by decide⟩

/-- The fourth actual source's longer zero table has its own exact whole-cell certificate. -/
private theorem left_bounds : RefinementProgram.RationalBounds leftExpression 1 1 0 := by
  refine ⟨by decide, by decide, ?_⟩
  intro time _ _
  change 1 ≤ 1 + time * 0 ∧ 1 + time * 0 ≤ 1 ∧ (0 + time * (0 + time * 0) : Rational) ^ 2 ≤ 0
  rewrite [show (1 : Rational) + time * 0 = 1 by ring1,
    show (0 : Rational) + time * (0 + time * 0) = 0 by ring1]
  exact ⟨Basic.le_refl _, Basic.le_refl _, by decide⟩

/-- The actual independent bottom source is the true original pulled coefficient on the lower physical side. -/
private theorem bottom_physical (time : Rational) (_ : 0 ≤ time) (_ : time ≤ 1) :
    bottomExpression.eval ⟨time, 0⟩ = bottomCoefficient box (forms.get 0) time := by
  have scalar := bottomExpression.eval_scalar time (show scalarEval time bottomExpression.denominator ≠ 0 by
    change 1 + time * 0 ≠ (0 : Rational)
    rewrite [show (1 : Rational) + time * 0 = 1 by ring1]
    decide)
  rewrite [scalar]
  change (⟨0 / (1 + time * 0), 0⟩ : Canonical) =
    ⟨(1 - 0) * (forms.get 0).eval (environment ⟨0 + time * (1 - 0), 0⟩), 0⟩
  rewrite [first_value]
  apply Canonical.ext
  · change (0 : Rational) * _ = _ * (-0 * _)
    ring1
  · rfl

/-- The actual independent right source equals the true height-two vertical contraction. -/
private theorem right_physical (time : Rational) (_ : 0 ≤ time) (_ : time ≤ 1) :
    rightExpression.eval ⟨time, 0⟩ = rightCoefficient box (forms.get 1) time := by
  have scalar := rightExpression.eval_scalar time (show scalarEval time rightExpression.denominator ≠ 0 by
    change 1 + time * 0 ≠ (0 : Rational)
    rewrite [show (1 : Rational) + time * 0 = 1 by ring1]
    decide)
  rewrite [scalar]
  change (⟨(0 + time * 0) / (1 + time * 0), 0⟩ : Canonical) =
    ⟨(2 - 0) * (forms.get 1).eval (environment ⟨1, 0 + time * (2 - 0)⟩), 0⟩
  rewrite [second_value]
  apply Canonical.ext
  · change (0 + time * 0 : Rational) * _ = _ * 0
    ring1
  · rfl

/-- The true descending top quotient equals its actual negative-displacement physical pullback. -/
private theorem top_physical (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    topExpression.eval ⟨time, 0⟩ = topCoefficient box (forms.get 0) time := by
  have positive := (by decide : (0 : Rational) < 1).trans_le (top_bounds.2.2 time lower upper).1
  rewrite [topExpression.eval_scalar time positive.ne', (top_readings time).1, (top_readings time).2]
  change (⟨2 / (2 - time) ^ 2, 0⟩ : Canonical) =
    ⟨(0 - 1) * (forms.get 0).eval (environment ⟨1 + time * (0 - 1), 2⟩), 0⟩
  rewrite [first_value]
  rewrite [show (1 : Rational) + (1 + time * (0 - 1)) = 2 - time by ring1]
  apply Canonical.ext
  · change (2 : Rational) * _ = (0 - 1) * (-2 * _)
    ring1
  · rfl

/-- The separately retained left source follows the genuine descending height-two physical side. -/
private theorem left_physical (time : Rational) (_ : 0 ≤ time) (_ : time ≤ 1) :
    leftExpression.eval ⟨time, 0⟩ = leftCoefficient box (forms.get 1) time := by
  have scalar := leftExpression.eval_scalar time (show scalarEval time leftExpression.denominator ≠ 0 by
    change 1 + time * 0 ≠ (0 : Rational)
    rewrite [show (1 : Rational) + time * 0 = 1 by ring1]
    decide)
  rewrite [scalar]
  change (⟨(0 + time * (0 + time * 0)) / (1 + time * 0), 0⟩ : Canonical) =
    ⟨(0 - 2) * (forms.get 1).eval (environment ⟨0, 2 + time * (0 - 2)⟩), 0⟩
  rewrite [second_value]
  apply Canonical.ext
  · change (0 + time * (0 + time * 0) : Rational) * _ = _ * 0
    ring1
  · rfl

/-- Construct the first independent original source from its own quotient and bound certificate. -/
private def bottomProgram := RefinementProgram.ofRational bottomExpression 1 1 0 bottom_bounds

/-- Construct the second independent original source without replacing its actual coefficient table. -/
private def rightProgram := RefinementProgram.ofRational rightExpression 1 1 0 right_bounds

/-- Construct the genuine descending nonlinear source with its actual original denominator and allowance. -/
private def topProgram := RefinementProgram.ofRational topExpression 1 4 4 top_bounds

/-- Construct the fourth retained original source from its distinct actual quotient table. -/
private def leftProgram := RefinementProgram.ofRational leftExpression 1 1 0 left_bounds

/-- Retain the actual positive-box physical side program occurrences in their complete original order. -/
private def programs : VectorData RefinementProgram 4 :=
  .cons bottomProgram (.cons rightProgram (.cons topProgram (.cons leftProgram .nil)))

/-- The actual lower source has a whole-cell physical admission derived from its genuine quotient. -/
private theorem bottom_admitted : (programs.get 0).Admits (bottomCoefficient box (forms.get 0)) :=
  (RefinementProgram.ofRational_admits bottomExpression 1 1 0 bottom_bounds).congr bottom_physical

/-- The actual right source has its independently proved physical admission. -/
private theorem right_admitted : (programs.get 1).Admits (rightCoefficient box (forms.get 1)) :=
  (RefinementProgram.ofRational_admits rightExpression 1 1 0 right_bounds).congr right_physical

/-- The actual top admission retains the nonlinear denominator and descending physical orientation. -/
private theorem top_admitted : (programs.get 2).Admits (topCoefficient box (forms.get 0)) :=
  (RefinementProgram.ofRational_admits topExpression 1 4 4 top_bounds).congr top_physical

/-- The actual fourth source has the genuine descending-side physical admission. -/
private theorem left_admitted : (programs.get 3).Admits (leftCoefficient box (forms.get 1)) :=
  (RefinementProgram.ofRational_admits leftExpression 1 1 0 left_bounds).congr left_physical

/-- The actual affine source maps retain the four normalized physical side orientations. -/
private def parameterMaps : VectorData RationalMap 4 :=
  .cons ⟨RationalFunction.coordinate 0, RationalFunction.constant 0⟩
    (.cons ⟨RationalFunction.constant 1,
      RationalFunction.ofPolynomial (Sparse.mul (Sparse.constant 2) (Sparse.atom 0))⟩
    (.cons ⟨RationalFunction.ofPolynomial (Sparse.sub (Sparse.constant 1) (Sparse.atom 0)),
      RationalFunction.constant 2⟩
    (.cons ⟨RationalFunction.constant 0,
      RationalFunction.ofPolynomial (Sparse.sub (Sparse.constant 2)
        (Sparse.mul (Sparse.constant 2) (Sparse.atom 0)))⟩ .nil)))

/-- The four actual source side points keep their original increasing or descending coordinates. -/
private def sourcePoints (time : Rational) : VectorData (Point Rational) 4 :=
  .cons ⟨time, 0⟩ (.cons ⟨1, 2 * time⟩ (.cons ⟨1 - time, 2⟩ (.cons ⟨0, 2 - 2 * time⟩ .nil)))

/-- Every original side index is one of its four actual ordered occurrences. -/
private theorem side_cases (side : Fin 4) : side = 0 ∨ side = 1 ∨ side = 2 ∨ side = 3 := by
  have all : ∀ side : Fin 4, side = 0 ∨ side = 1 ∨ side = 2 ∨ side = 3 := by decide
  exact all side

/-- The original affine parameter maps read the exact physical source sides at the same original time. -/
private theorem parameter_value (side : Fin 4) (time : Rational) :
    (parameterMaps.get side).eval ⟨time, 0⟩ = (sourcePoints time).get side := by
  rcases side_cases side with rfl | rfl | rfl | rfl <;> apply Point.ext <;>
    dsimp only [parameterMaps, sourcePoints, VectorData.get, RationalMap.eval, RationalFunction.coordinate,
      RationalFunction.constant] <;>
    simp only [-eq_self, -iff_self, eval_ofPolynomial, Sparse.eval_sub, Sparse.eval_mul, Sparse.eval_constant,
      Sparse.eval_atom, Point.environment_zero] <;> rfl

/-- Every actual affine parameter map is defined before composition with the original rational map. -/
private theorem parameter_defined (side : Fin 4) (time : Rational) :
    (parameterMaps.get side).Defined ⟨time, 0⟩ := by
  rcases side_cases side with rfl | rfl | rfl | rfl <;>
    constructor <;> exact RationalFunction.defined_ofPolynomial _ _

/-- The original physical side source points stay inside the retained whole source box. -/
private theorem source_inside (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    box.Contains ⟨((sourcePoints time).get side).x, ((sourcePoints time).get side).y⟩ := by
  have twiceLower := Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) lower
  have twiceUpper : 2 * time ≤ (2 : Rational) :=
    (Arithmetic.mul_le_mul_of_nonneg_left_direct upper (by decide : (0 : Rational) ≤ 2)).trans_eq (by decide)
  have oneLower := Arithmetic.sub_nonneg_direct upper
  have oneUpper : 1 - time ≤ (1 : Rational) :=
    (Arithmetic.sub_le_sub_left_direct lower 1).trans_eq (by ring1)
  have lastLower := Arithmetic.sub_nonneg_direct twiceUpper
  have lastUpper : 2 - 2 * time ≤ (2 : Rational) :=
    (Arithmetic.sub_le_sub_left_direct twiceLower 2).trans_eq (by ring1)
  rcases side_cases side with rfl | rfl | rfl | rfl
  · change 0 ≤ time ∧ time ≤ 1 ∧ (0 : Rational) ≤ 0 ∧ (0 : Rational) ≤ 2
    exact ⟨lower, upper, by decide, by decide⟩
  · change (0 : Rational) ≤ 1 ∧ (1 : Rational) ≤ 1 ∧ 0 ≤ 2 * time ∧ 2 * time ≤ 2
    exact ⟨by decide, by decide, twiceLower, twiceUpper⟩
  · change 0 ≤ 1 - time ∧ 1 - time ≤ 1 ∧ (0 : Rational) ≤ 2 ∧ (2 : Rational) ≤ 2
    exact ⟨oneLower, oneUpper, by decide, by decide⟩
  · change (0 : Rational) ≤ 0 ∧ (0 : Rational) ≤ 1 ∧ 0 ≤ 2 - 2 * time ∧ 2 - 2 * time ≤ 2
    exact ⟨by decide, by decide, lastLower, lastUpper⟩

/-- Cache each actual original map composition once in the physical occurrence order. -/
private def sideMaps : VectorData RationalMap 4 := vectorOfFn (fun side => map.compose (parameterMaps.get side))

/-- The exact original map-composition identity is retained for each actual side occurrence. -/
private theorem sideMaps_original (side : Fin 4) : sideMaps.get side = map.compose (parameterMaps.get side) :=
  vectorOfFn_apply _ side

/-- Each actual composed map is defined at the original full unit-side parameter. -/
private theorem side_defined (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (sideMaps.get side).Defined ⟨time, 0⟩ := by
  rewrite [sideMaps_original side]
  apply RationalMap.compose_defined _ _ _ (parameter_defined side time)
  rewrite [parameter_value side time]
  exact map_defined ⟨((sourcePoints time).get side).x, ((sourcePoints time).get side).y⟩
    (source_inside side time lower upper)

/-- Materialize the four actual quotient-curve construction banks once over their exact original composed maps. -/
private def sideCurves : DependentVector (fun side => Horizontal (sideMaps.get side) 0) :=
  .ofFn (fun side => Horizontal.ofMap (sideMaps.get side) 0)

/-- Retain the original first and second banks of all actual composed map occurrences once. -/
private def sideExpressions : DependentVector (fun side => Expressions (sideMaps.get side)) :=
  .ofFn (fun side => Expressions.ofMap (sideMaps.get side))

/-- Materialize every genuine curve numerator and denominator derivative once over its same original curve index. -/
private def sideDifferentials : DependentVector (fun side => (sideCurves.get side).curve.Differential) :=
  .ofFn (fun side => RationalCurve.Differential.ofCurve (sideCurves.get side).curve)

/-- Every stored quotient curve is the actual original map image of its physical source side. -/
private theorem side_point (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (sideCurves.get side).curve.point time =
      ⟨(map.eval ((sourcePoints time).get side)).x, (map.eval ((sourcePoints time).get side)).y⟩ := by
  have domain := map_defined ⟨((sourcePoints time).get side).x, ((sourcePoints time).get side).y⟩
    (source_inside side time lower upper)
  have imageDomain : map.Defined ((parameterMaps.get side).eval ⟨time, 0⟩) := by
    rewrite [parameter_value side time]
    exact domain
  have image := RationalMap.compose_eval map (parameterMaps.get side) ⟨time, 0⟩
    (parameter_defined side time) imageDomain
  rewrite [parameter_value side time] at image
  have same := congrArg (fun original : RationalMap => original.eval ⟨time, 0⟩) (sideMaps_original side)
  exact ((sideCurves.get side).point time (side_defined side time lower upper)).trans
    (congrArg (fun point : Point Rational => (⟨point.x, point.y⟩ : Canonical)) (same.trans image))

/-- The actual original first-axis tangent reading on every mapped physical side. -/
private theorem side_tangent_real (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    ((sideDifferentials.get side).tangent time).re =
      (.cons (1 / (1 + time) ^ 2) (.cons 0 (.cons (-1 / (2 - time) ^ 2) (.cons 0 .nil))) :
        VectorData Rational 4).get side := by
  rewrite [(sideCurves.get side).tangent (sideDifferentials.get side) (sideExpressions.get side)
    time (side_defined side time lower upper)]
  change (((sideExpressions.get side).first.get 0).get 0).eval (Point.environment ⟨time, 0⟩) = _
  rcases side_cases side with rfl | rfl | rfl | rfl
  · have top : (((sideExpressions.get 0).first.get 0).get 0).numerator.terms =
        (Sparse.constant 1 : Sparse Rational 2).terms := by decide
    have bottom : (((sideExpressions.get 0).first.get 0).get 0).denominator.terms =
        (Sparse.pow denominator 2).terms := by decide
    change _ / _ = (1 : Rational) / (1 + time) ^ 2
    rewrite [Sparse.eval_eq_of_terms_eq (Point.environment ⟨time, 0⟩) top, Sparse.eval_constant,
      Sparse.eval_eq_of_terms_eq (Point.environment ⟨time, 0⟩) bottom, Sparse.eval_pow]
    dsimp only [ReversingChart.denominator]
    rewrite [Sparse.eval_add, Sparse.eval_constant, Sparse.eval_atom]
    rfl
  · have top : (((sideExpressions.get 1).first.get 0).get 0).numerator.terms =
        (Sparse.constant 0 : Sparse Rational 2).terms := by decide
    change _ / _ = (0 : Rational)
    rewrite [Sparse.eval_eq_of_terms_eq (Point.environment ⟨time, 0⟩) top, Sparse.eval_constant]
    exact Fraction.Field.zero_mul_direct _
  · have top : (((sideExpressions.get 2).first.get 0).get 0).numerator.terms =
        (Sparse.constant (-1) : Sparse Rational 2).terms := by decide
    have bottom : (((sideExpressions.get 2).first.get 0).get 0).denominator.terms =
        (Sparse.pow (Sparse.sub (Sparse.constant 2) (Sparse.atom 0)) 2 : Sparse Rational 2).terms := by decide
    change _ / _ = (-1 : Rational) / (2 - time) ^ 2
    rewrite [Sparse.eval_eq_of_terms_eq (Point.environment ⟨time, 0⟩) top, Sparse.eval_constant,
      Sparse.eval_eq_of_terms_eq (Point.environment ⟨time, 0⟩) bottom, Sparse.eval_pow,
      Sparse.eval_sub, Sparse.eval_constant, Sparse.eval_atom]
    rfl
  · have top : (((sideExpressions.get 3).first.get 0).get 0).numerator.terms =
        (Sparse.constant 0 : Sparse Rational 2).terms := by decide
    change _ / _ = (0 : Rational)
    rewrite [Sparse.eval_eq_of_terms_eq (Point.environment ⟨time, 0⟩) top, Sparse.eval_constant]
    exact Fraction.Field.zero_mul_direct _

/-- The actual target one-form is evaluated on the supplied original quotient curve and its genuine cached tangent. -/
private def physicalCoefficient (side : Fin 4) (time : Rational) : Canonical :=
  let point := (sideCurves.get side).curve.point time
  let tangent := (sideDifferentials.get side).tangent time
  ⟨(targetForms.get 0).eval (environment point) * tangent.re +
    (targetForms.get 1).eval (environment point) * tangent.im, 0⟩

/-- Actual target-coordinate evaluation reduces the same physical contraction to ordinate times genuine velocity. -/
private theorem physical_value (side : Fin 4) (time : Rational) :
    physicalCoefficient side time =
      ⟨((sideCurves.get side).curve.point time).im * ((sideDifferentials.get side).tangent time).re, 0⟩ := by
  dsimp only [physicalCoefficient]
  change (⟨(RationalFunction.coordinate 1).eval _ * _ + (RationalFunction.constant 0).eval _ * _, 0⟩ : Canonical) = _
  rewrite [eval_coordinate, eval_constant]
  apply Canonical.ext
  · change ((sideCurves.get side).curve.point time).im * ((sideDifferentials.get side).tangent time).re +
      0 * ((sideDifferentials.get side).tangent time).im = _
    ring1
  · rfl

/-- Each actual independent side program is admitted for the target form on its original mapped curve and tangent. -/
theorem physical_admitted (side : Fin 4) : (programs.get side).Admits (physicalCoefficient side) := by
  have readings (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      physicalCoefficient side time =
        ((.cons (bottomCoefficient box (forms.get 0) time)
          (.cons (rightCoefficient box (forms.get 1) time)
          (.cons (topCoefficient box (forms.get 0) time)
          (.cons (leftCoefficient box (forms.get 1) time) .nil)))) : VectorData Canonical 4).get side := by
    rewrite [physical_value, side_point side time lower upper, map_value, side_tangent_real side time lower upper]
    rcases side_cases side with rfl | rfl | rfl | rfl <;>
      dsimp only [sourcePoints, VectorData.get, bottomCoefficient, rightCoefficient, topCoefficient, leftCoefficient]
    · change (⟨-0 * (1 / (1 + time) ^ 2), 0⟩ : Canonical) =
        ⟨(1 - 0) * (forms.get 0).eval (environment ⟨0 + time * (1 - 0), 0⟩), 0⟩
      rewrite [first_value]
      apply Canonical.ext
      · simp only [Fraction.Field.div_eq_mul_inv_direct]
        ring1
      · rfl
    · change (⟨-(2 * time) * 0, 0⟩ : Canonical) =
        ⟨(2 - 0) * (forms.get 1).eval (environment ⟨1, 0 + time * (2 - 0)⟩), 0⟩
      rewrite [second_value]
      apply Canonical.ext
      · change _ * 0 = _ * 0
        ring1
      · rfl
    · change (⟨-2 * (-1 / (2 - time) ^ 2), 0⟩ : Canonical) =
        ⟨(0 - 1) * (forms.get 0).eval (environment ⟨1 + time * (0 - 1), 2⟩), 0⟩
      rewrite [first_value]
      rewrite [show (1 : Rational) + (1 + time * (0 - 1)) = 2 - time by ring1]
      apply Canonical.ext
      · simp only [Fraction.Field.div_eq_mul_inv_direct]
        ring1
      · rfl
    · change (⟨-(2 - 2 * time) * 0, 0⟩ : Canonical) =
        ⟨(0 - 2) * (forms.get 1).eval (environment ⟨0, 2 + time * (0 - 2)⟩), 0⟩
      rewrite [second_value]
      apply Canonical.ext
      · change _ * 0 = _ * 0
        ring1
      · rfl
  rcases side_cases side with rfl | rfl | rfl | rfl
  · exact bottom_admitted.congr (fun time lower upper => (readings time lower upper).symm)
  · exact right_admitted.congr (fun time lower upper => (readings time lower upper).symm)
  · exact top_admitted.congr (fun time lower upper => (readings time lower upper).symm)
  · exact left_admitted.congr (fun time lower upper => (readings time lower upper).symm)

/-- The four actual mapped quotient curves meet with their original positive-box boundary orientations. -/
theorem meetings :
    (sideCurves.get 0).curve.point 1 = (sideCurves.get 1).curve.point 0 ∧
    (sideCurves.get 1).curve.point 1 = (sideCurves.get 2).curve.point 0 ∧
    (sideCurves.get 2).curve.point 1 = (sideCurves.get 3).curve.point 0 ∧
    (sideCurves.get 3).curve.point 1 = (sideCurves.get 0).curve.point 0 := by
  have meeting (left right : Fin 4) (same : (sourcePoints 1).get left = (sourcePoints 0).get right) :
      (sideCurves.get left).curve.point 1 = (sideCurves.get right).curve.point 0 :=
    (side_point left 1 (by decide) (by decide)).trans
      ((congrArg (fun point : Point Rational =>
        (⟨(map.eval point).x, (map.eval point).y⟩ : Canonical)) same).trans
          (side_point right 0 (by decide) (by decide)).symm)
  exact ⟨meeting 0 1 (by decide), meeting 1 2 (by decide), meeting 2 3 (by decide), meeting 3 0 (by decide)⟩

/-- Cache the actual output of the original retained area program once. -/
@[expose] public def areaOutput := areaProgram.output

/-- Cache the actual ordered output fold of the same four original side programs once. -/
public def sideOutput := RefinementProgram.outputSum (Family.sidePrograms programs)

/-- Genuine local Stokes adopts the actual area and side caches with their original ownership equations. -/
private def sourceComparison : Family.SourceComparison areaProgram programs :=
  Family.reciprocal_source_comparison boundaries bounds models mapped_integrates programs bottom_admitted
    right_admitted top_admitted left_admitted areaOutput sideOutput rfl rfl

/-- Actual local Stokes compares the two retained outputs derived from genuine coefficient admissions. -/
public def stokes : Equivalence.NamedEquivalent areaOutput.name sideOutput.name := by
  have area_reading : sourceComparison.area = areaOutput := sourceComparison.area_eq
  have side_reading : sourceComparison.sides = sideOutput := sourceComparison.sides_eq
  exact Eq.ndrec (motive := fun area => Equivalence.NamedEquivalent area.name sideOutput.name)
    (Eq.ndrec (motive := fun sides => Equivalence.NamedEquivalent sourceComparison.area.name sides.name)
      sourceComparison.comparison side_reading) area_reading

/-- The same retained source density has two distinct exact original box readings. -/
theorem density_endpoints : density.eval (environment ⟨0, 0⟩) = 1 ∧
    density.eval (environment ⟨1, 0⟩) = 1 / 4 :=
  ⟨(density_value ⟨0, 0⟩ (by decide)).trans (by decide),
    (density_value ⟨1, 0⟩ (by decide)).trans (by decide)⟩

/-- The actual mapped density program pays a positive original request at its retained selected cache. -/
theorem requested_residual (point : Canonical) (inside : box.Contains point) :
    let request : CertifiedProgram.Request := ⟨0, 1 / 16, by decide⟩
    let selected := areaProgram.prepare request
    (targetCurl.eval (Point.environment (map.eval ⟨point.re, point.im⟩)) *
      expressions.determinant.eval (environment point) -
      (Sparse.sub (Sparse.derivative 0 (vertical selected.index))
        (Sparse.derivative 1 (horizontal selected.index))).eval (environment point)) ^ 2 < request.target :=
  mapped_integrates.prepared_residual (areaProgram.prepare ⟨0, 1 / 16, by decide⟩) point inside

namespace JacobianContraction

open Purelib.Data.Rat.Fraction.Cast (natCast_eq_fromInt)
open Purelib.Data.Gaussian.Basic (add_re add_im sub_re sub_im mul_re mul_im)
open Purelib.Data.Gaussian.Cast (ofCoordinate_re ofCoordinate_im)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison Reversal)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.Polynomial.Clearance.Pair.Basic (Certificate)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Topology.Surface.Triangulation
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2

open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Geometry.Rational
open Purelib.Geometry.Rectangle.Partition
open Purelib.Geometry.Plane.Point.RationalMap.Composition renaming Realization → MapRealization
open Purelib.RationalFunctions.Multivariate.RationalFunction.Composition (Source)

/-- The original whole-box Jacobian has a genuine squared determinant floor and coefficient budget. -/
private theorem bounds : Grid.Jacobian.Bounds expressions box (1 / 16) 2 := by
  intro point inside
  have linear := linear_bounds point inside
  have linearPositive := (by decide : (0 : Rational) < 1).trans_le linear.1
  have squareLower : (1 : Rational) ≤ (1 + point.re) ^ 2 :=
    (show (1 : Rational) = 1 ^ 2 by decide).trans_le
      (Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 1) linear.1 2)
  have squareUpper : (1 + point.re) ^ 2 ≤ (4 : Rational) :=
    (Arithmetic.pow_le_pow_direct linearPositive.le linear.2 2).trans_eq (by decide)
  have reciprocalLower : (1 / 4 : Rational) ≤ 1 / (1 + point.re) ^ 2 :=
    Field.div_le_div_of_nonneg_left_direct (by decide) (Arithmetic.pow_pos_direct linearPositive 2) squareUpper
  have reciprocalUpper : 1 / (1 + point.re) ^ 2 ≤ (1 : Rational) :=
    (Field.div_le_div_of_nonneg_left_direct (by decide) (by decide : (0 : Rational) < 1) squareLower).trans_eq
      (by decide)
  have squaredLower : (1 / 16 : Rational) ≤ (1 / (1 + point.re) ^ 2) ^ 2 :=
    (show (1 / 16 : Rational) = (1 / 4) ^ 2 by decide).trans_le
      (Arithmetic.pow_le_pow_direct (by decide) reciprocalLower 2)
  have squaredUpper : (1 / (1 + point.re) ^ 2) ^ 2 ≤ (1 : Rational) :=
    (Arithmetic.pow_le_pow_direct ((by decide : (0 : Rational) ≤ 1 / 4).trans reciprocalLower)
      reciprocalUpper 2).trans_eq (by decide)
  refine ⟨map_defined point inside, ?_⟩
  rewrite [expressions.jacobian_eq]
  change (1 / 16 : Rational) ≤
      (((expressions.first.get 0).get 0).eval (environment point) *
        ((expressions.first.get 1).get 1).eval (environment point) -
       ((expressions.first.get 1).get 0).eval (environment point) *
        ((expressions.first.get 0).get 1).eval (environment point)) ^ 2 ∧
    ((expressions.first.get 0).get 0).eval (environment point) ^ 2 +
      ((expressions.first.get 1).get 0).eval (environment point) ^ 2 +
      ((expressions.first.get 0).get 1).eval (environment point) ^ 2 +
      ((expressions.first.get 1).get 1).eval (environment point) ^ 2 ≤ 2
  rewrite [(jacobian_first point).1, (jacobian_first point).2,
    (jacobian_second point).1, (jacobian_second point).2]
  constructor
  · exact squaredLower.trans_eq (by ring1)
  · have normalized : (1 / (1 + point.re) ^ 2) ^ 2 + (0 : Rational) ^ 2 + 0 ^ 2 + (-1) ^ 2 =
        (1 / (1 + point.re) ^ 2) ^ 2 + 1 := by ring1
    exact normalized.trans_le ((Arithmetic.add_le_add_direct squaredUpper (Basic.le_refl (1 : Rational))).trans_eq
      (by decide : (1 : Rational) + 1 = 2))

/-- The actual retained map's Jacobian acts once on its original lower-side parameter tangent. -/
private def direction := expressions.tangent (⟨1, 0⟩ : Point Rational)

/-- The actual radial source contracts the original lower-side parameter edge within the same source box. -/
private def parameters := Contraction.map (⟨0, 0⟩ : Canonical) ⟨0, 0⟩ ⟨1, 0⟩

/-- The original source coordinate clearing bank is retained before map composition. -/
private def parameterSource := Source.ofCoordinates (Point.environment parameters)

/-- The actual literal quotient composition is materialized once from the two retained maps. -/
private def result := direction.compose parameters

/-- Both original coordinate compositions retain the same supplied source bank and original result. -/
private def realization : MapRealization direction parameters parameterSource result :=
  .ofOriginal direction parameters parameterSource result rfl

/-- Both actual composed coordinate denominators and cross numerators are cached once. -/
private def source := Source.ofCoordinates (Point.environment result)

/-- The actual two polynomial tables use the square of that same retained common denominator. -/
private def coordinates := source.squareCoordinates

/-- The original unreduced Jacobian denominators give their true tangent-table denominator readings. -/
private theorem direction_denominator (point : Point Rational) :
    direction.x.denominator.eval (Point.environment point) = (1 + point.x) ^ 4 ∧
      direction.y.denominator.eval (Point.environment point) = 1 := by
  have actual := expressions.tangent_denominators (⟨1, 0⟩ : Point Rational) point
  have a : expressions.jacobian.a.denominator.terms = (Sparse.pow denominator 2).terms := by decide
  have b : expressions.jacobian.b.denominator.terms = (Sparse.pow denominator 2).terms := by decide
  have c : expressions.jacobian.c.denominator.terms = (Sparse.constant 1 : Sparse Rational 2).terms := by decide
  have d : expressions.jacobian.d.denominator.terms = (Sparse.constant 1 : Sparse Rational 2).terms := by decide
  change direction.x.denominator.eval (Point.environment point) = _ ∧
    direction.y.denominator.eval (Point.environment point) = _ at ⊢
  change direction.x.denominator.eval (Point.environment point) = _ ∧
    direction.y.denominator.eval (Point.environment point) = _ at actual
  constructor
  · rewrite [actual.1, Sparse.eval_eq_of_terms_eq (Point.environment point) a,
      Sparse.eval_eq_of_terms_eq (Point.environment point) b, Sparse.eval_pow]
    dsimp only [ReversingChart.denominator]
    rewrite [Sparse.eval_add, Sparse.eval_constant, Sparse.eval_atom, Point.environment_zero]
    ring1
  · rewrite [actual.2, Sparse.eval_eq_of_terms_eq (Point.environment point) c,
      Sparse.eval_eq_of_terms_eq (Point.environment point) d, Sparse.eval_constant]
    decide

/-- The actual shared denominator has its genuine unreduced fourth-power reading at every original parameter point. -/
private theorem denominator_value (point : Canonical) :
    source.denominator.eval (Point.environment (⟨point.re, point.im⟩ : Point Rational)) =
      (1 + (Contraction.point ⟨0, 0⟩ ⟨0, 0⟩ ⟨1, 0⟩ point).re) ^ 4 := by
  let input : Point Rational := ⟨point.re, point.im⟩
  have units := Contraction.denominator (⟨0, 0⟩ : Canonical) ⟨0, 0⟩ ⟨1, 0⟩ input
  have first := compose_denominator_of_unit_coordinates direction.x (Point.environment parameters)
    (Point.environment input) units
  have second := compose_denominator_of_unit_coordinates direction.y (Point.environment parameters)
    (Point.environment input) units
  have firstReading := Sparse.eval_congr direction.x.denominator _ _ (fun axis =>
    (parameters.coordinate_eval input axis).symm)
  have secondReading := Sparse.eval_congr direction.y.denominator _ _ (fun axis =>
    (parameters.coordinate_eval input axis).symm)
  rewrite [source.denominator_eq, Sparse.eval_mul, Point.environment_zero, Point.environment_one]
  change (direction.x.compose (Point.environment parameters)).denominator.eval (Point.environment input) *
    (direction.y.compose (Point.environment parameters)).denominator.eval (Point.environment input) = _
  rewrite [first, second, firstReading, secondReading,
    (direction_denominator (parameters.eval input)).1, (direction_denominator (parameters.eval input)).2]
  have parameterReading := Contraction.eval (⟨0, 0⟩ : Canonical) ⟨0, 0⟩ ⟨1, 0⟩ point
  change parameters.eval input = _ at parameterReading
  rewrite [parameterReading]
  exact Fraction.Field.mul_one_direct _

/-- The actual composed polynomial clearing cache has a uniform positive squared denominator floor. -/
private theorem denominator_lower (point : Canonical) (unit : Box.unit.Contains point) :
    (1 : Rational) ≤
      source.denominator.eval (Point.environment (⟨point.re, point.im⟩ : Point Rational)) ^ 2 := by
  have inside := Contraction.inside box (⟨0, 0⟩ : Canonical) ⟨0, 0⟩ ⟨1, 0⟩
    (by decide) (by decide) (by decide) point unit
  have linear := (linear_bounds _ inside).1
  have fourth : (1 : Rational) ≤ (1 + (Contraction.point ⟨0, 0⟩ ⟨0, 0⟩ ⟨1, 0⟩ point).re) ^ 4 :=
    (show (1 : Rational) = 1 ^ 4 by decide).trans_le
      (Arithmetic.pow_le_pow_direct (by decide) linear 4)
  rewrite [denominator_value]
  exact (show (1 : Rational) = 1 ^ 2 by decide).trans_le
    (Arithmetic.pow_le_pow_direct (by decide) fourth 2)

/-- The original horizontal Horner budget is computed once from the same retained cleared coordinates. -/
private def horizontalBounds := Sparse.Bounds.bounds (coordinates 0) Box.unit.normSqBound

/-- The original vertical Horner budget is computed once from the same retained cleared coordinates. -/
private def verticalBounds := Sparse.Bounds.bounds (coordinates 1) Box.unit.normSqBound

/-- The genuine covered negative-Jacobian field constructs the original scan grid with its own exact corner
provenance. -/
private def prepared := Grid.Jacobian.prepare expressions box (⟨0, 0⟩ : Canonical) ⟨0, 0⟩ ⟨1, 0⟩
  (⟨1, 0⟩ : Point Rational) (by decide) (by decide) (by decide)
  direction parameters result rfl rfl parameterSource realization source coordinates rfl
  horizontalBounds verticalBounds rfl rfl 1 (1 / 16) 1 2 (by decide) (by decide) (by decide) (by decide)
  (by decide) bounds denominator_lower

/-- Genuine original mesh incidence and retained independent leaf scans fill the same contracted Jacobian field. -/
private def filled := Grid.fill prepared.1
  (show Box.unit.Proper from ⟨by decide, by decide⟩)

/-- Every actual retained leaf of the genuine Jacobian-domain contraction has zero complete boundary turn. -/
theorem leaf_turn_zero (index : Fin prepared.1.leaves.length) :
    Lifted.sum (by decide : (0 : Rational) < 1)
      (fun slot => (comparison
        (Grid.getLeaf prepared.1 index).originalComparisons slot).traversal.turn)
      (Slot.boundaryOccurrences
        Quadrilateral.disk) =
        Lifted.zero (by decide) :=
  Grid.leaf_turn_zero (Grid.getLeaf prepared.1 index)

/-- The actual lower physical side has zero second tangent coordinate from its retained quotient derivative. -/
private theorem tangent_imaginary (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    ((sideDifferentials.get 0).tangent time).im = 0 := by
  rewrite [(sideCurves.get 0).tangent (sideDifferentials.get 0) (sideExpressions.get 0)
    time (side_defined 0 time lower upper)]
  change (((sideExpressions.get 0).first.get 0).get 1).eval (Point.environment ⟨time, 0⟩) = 0
  have zero : (((sideExpressions.get 0).first.get 0).get 1).numerator.terms =
      (Sparse.constant 0 : Sparse Rational 2).terms := by decide
  change _ / _ = 0
  rewrite [Sparse.eval_eq_of_terms_eq (Point.environment ⟨time, 0⟩) zero, Sparse.eval_constant]
  exact Fraction.Field.zero_mul_direct _

/-- The actual contracted source reads the SAME retained lower-side point at its terminal radial parameter. -/
private theorem terminal_point (time : Rational) :
    Contraction.point (⟨0, 0⟩ : Canonical) ⟨0, 0⟩ ⟨1, 0⟩ ⟨1, time⟩ = ⟨time, 0⟩ := by
  rewrite [Contraction.terminal]
  apply Canonical.ext
  all_goals
    dsimp only [Purelib.Geometry.Rational.Affine.line]
    simp only [add_re, add_im, sub_re, sub_im, mul_re, mul_im, ofCoordinate_re, ofCoordinate_im]
    ring1

/-- The same physical quotient differential is the actual original Jacobian action, rather than a replacement
tangent. -/
private theorem physical_tangent (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (⟨((sideDifferentials.get 0).tangent time).re,
      ((sideDifferentials.get 0).tangent time).im⟩ : Point Rational) =
      Point.Vector.transform
        (Matrix2.RationalFunctions.eval
          (Point.environment (⟨time, 0⟩ : Point Rational)) expressions.jacobian) ⟨1, 0⟩ := by
  have real := side_tangent_real 0 time lower upper
  change ((sideDifferentials.get 0).tangent time).re = 1 / (1 + time) ^ 2 at real
  rewrite [expressions.jacobian_eq]
  apply Point.ext
  · change ((sideDifferentials.get 0).tangent time).re =
      ((expressions.first.get 0).get 0).eval (environment ⟨time, 0⟩) * 1 +
        ((expressions.first.get 1).get 0).eval (environment ⟨time, 0⟩) * 0
    rewrite [real, (jacobian_first ⟨time, 0⟩).1, (jacobian_second ⟨time, 0⟩).1]
    ring1
  · change ((sideDifferentials.get 0).tangent time).im =
      ((expressions.first.get 0).get 1).eval (environment ⟨time, 0⟩) * 1 +
        ((expressions.first.get 1).get 1).eval (environment ⟨time, 0⟩) * 0
    rewrite [tangent_imaginary time lower upper,
      (jacobian_first ⟨time, 0⟩).2, (jacobian_second ⟨time, 0⟩).2]
    ring1

/-- The original filled polynomial field retains the SAME physical side tangent with its actual positive
denominator-square scaling. -/
theorem terminal_tangent (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Grid.image (coordinates 0) (coordinates 1) ⟨1, time⟩ =
      Point.Vector.scale
        (source.denominator.eval (Point.environment (⟨1, time⟩ : Point Rational)) ^ 2)
        ⟨((sideDifferentials.get 0).tangent time).re, ((sideDifferentials.get 0).tangent time).im⟩ := by
  have domain := map_defined (⟨time, 0⟩ : Canonical) (source_inside 0 time lower upper)
  have contractedDomain : map.Defined
      (⟨(Contraction.point ⟨0, 0⟩ ⟨0, 0⟩ ⟨1, 0⟩ ⟨1, time⟩).re,
        (Contraction.point ⟨0, 0⟩ ⟨0, 0⟩ ⟨1, 0⟩ ⟨1, time⟩).im⟩ : Point Rational) := by
    rewrite [terminal_point]
    exact domain
  have actual := Grid.Jacobian.image_value expressions (⟨0, 0⟩ : Canonical) ⟨0, 0⟩ ⟨1, 0⟩
    (⟨1, 0⟩ : Point Rational) direction parameters result rfl rfl parameterSource realization
    source coordinates rfl ⟨1, time⟩ contractedDomain
  rewrite [terminal_point] at actual
  exact actual.trans (congrArg
    (Point.Vector.scale (source.denominator.eval (Point.environment (⟨1, time⟩ : Point Rational)) ^ 2))
    (physical_tangent time lower upper).symm)

/-- The actual terminal physical-tangent scaling is positive throughout its original full side domain. -/
theorem terminal_scale_positive (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    0 < source.denominator.eval (Point.environment (⟨1, time⟩ : Point Rational)) ^ 2 :=
  (by decide : (0 : Rational) < 1).trans_le
    (denominator_lower ⟨1, time⟩
      ⟨(by decide : (0 : Rational) ≤ 1), (by decide : (1 : Rational) ≤ 1), lower, upper⟩)

/-- The SAME actual filled Jacobian grid has zero whole outer turn from its original reverse incidence and
independent scans. -/
theorem boundary_turn_zero :
    Lifted.sum (by decide : (0 : Rational) < 1)
      (fun slot => (comparison filled.originalComparisons slot).traversal.turn)
      (Slot.boundaryOccurrences filled.realization.mesh.triangulation) =
        Lifted.zero (by decide) :=
  Grid.boundary_turn_zero prepared.1 filled.realization.mesh filled.realization.gluing
    filled.realization.incidence filled.originalPaths filled.pathReadback
    filled.originalComparisons filled.comparisonReadback prepared.property

/-- The same original lower quotient curve retains its actual positive linear denominator. -/
private theorem physical_denominator (time : Rational) :
    (sideCurves.get 0).curve.denominatorAt time = (⟨1 + time, 0⟩ : Canonical) := by
  have first : (sideMaps.get 0).x.denominator.terms = denominator.terms := by decide
  have second : (sideMaps.get 0).y.denominator.terms = (Sparse.constant 1 : Sparse Rational 2).terms := by decide
  rewrite [(sideCurves.get 0).denominator_coordinates,
    Sparse.eval_eq_of_terms_eq (Point.environment ⟨time, 0⟩) first,
    Sparse.eval_eq_of_terms_eq (Point.environment ⟨time, 0⟩) second, Sparse.eval_constant]
  dsimp only [ReversingChart.denominator]
  rewrite [Sparse.eval_add, Sparse.eval_constant, Sparse.eval_atom, Point.environment_zero]
  apply Canonical.ext
  · exact Fraction.Field.mul_one_direct _
  · rfl

/-- Retain the original tangent curve of the SAME supplied side differential once. -/
private def tangentCurve : RationalCurve := (sideDifferentials.get 0).tangentCurve

/-- The original acceleration bank differentiates that SAME retained tangent curve once. -/
private def acceleration : tangentCurve.Differential := RationalCurve.Differential.ofCurve tangentCurve

/-- The actual tangent preparation adopts that same original acceleration cache and original unit interval. -/
private def tangentPrepared : Prepared tangentCurve 0 1 := Prepared.ofDifferential acceleration 0 1

/-- The retained tangent curve reads the SAME original side differential at every supplied time. -/
private theorem tangent_point (time : Rational) :
    tangentCurve.point time = (sideDifferentials.get 0).tangent time :=
  (sideDifferentials.get 0).tangentCurve_point time

/-- The retained tangent curve denominator reads the square of the SAME original physical denominator. -/
private theorem tangent_denominator (time : Rational) :
    tangentCurve.denominatorAt time =
      (sideCurves.get 0).curve.denominatorAt time * (sideCurves.get 0).curve.denominatorAt time :=
  (sideDifferentials.get 0).tangentCurve_denominatorAt time

/-- The original lower-side domain defines the actual tangent-curve quotient denominator. -/
private theorem tangent_defined (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    tangentCurve.denominatorAt time ≠ 0 :=
  (sideDifferentials.get 0).tangentCurve_defined time
    ((sideCurves.get 0).defined time (side_defined 0 time lower upper))

/-- The actual tangent denominator quadrance has a genuine whole-side lower bound. -/
private theorem tangent_denominator_lower (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (1 : Rational) ≤ (tangentCurve.denominatorAt time).normSq := by
  have linear := (linear_bounds ⟨time, 0⟩ (source_inside 0 time lower upper)).1
  have paid : (1 : Rational) ≤ (1 + time) ^ 4 :=
    (show (1 : Rational) = 1 ^ 4 by decide).trans_le (Arithmetic.pow_le_pow_direct (by decide) linear 4)
  rewrite [tangent_denominator, physical_denominator]
  exact paid.trans_eq (by dsimp only [Canonical.normSq]; simp only [mul_re, mul_im]; ring1)

/-- True original Jacobian bounds give a genuine lower bound for the same physical tangent quadrance. -/
private theorem tangent_norm_lower (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (1 / 32 : Rational) ≤ (tangentCurve.point time).normSq := by
  have supplied := bounds ⟨time, 0⟩ (source_inside 0 time lower upper)
  have actual := Point.Vector.transform_normSq_lower
    (Matrix2.RationalFunctions.eval (Point.environment (⟨time, 0⟩ : Point Rational)) expressions.jacobian)
    (⟨1, 0⟩ : Point Rational) 1 (1 / 16) 2 (by decide) (by decide) supplied.2.1 (by decide) supplied.2.2
  have reading := congrArg (fun vector : Point Rational => vector.x ^ 2 + vector.y ^ 2)
    (physical_tangent time lower upper)
  rewrite [tangent_point]
  have normReading (value : Canonical) : value.re ^ 2 + value.im ^ 2 = value.normSq := by
    dsimp only [Canonical.normSq]
    ring1
  exact (show (1 / 32 : Rational) = (1 / 16) * 1 / 2 by
      change ((1 : Nat) : Rational) / ((32 : Nat) : Rational) =
        (((1 : Nat) : Rational) / ((16 : Nat) : Rational)) *
          ((1 : Nat) : Rational) / ((2 : Nat) : Rational)
      rewrite [natCast_eq_fromInt 1, natCast_eq_fromInt 32, natCast_eq_fromInt 16, natCast_eq_fromInt 2]
      decide).trans_le
    (actual.trans_eq (reading.symm.trans (normReading ((sideDifferentials.get 0).tangent time))))

/-- The original physical tangent interval uses the exact retained cleared-edge endpoints. -/
private def tangentInterval : Interval.Bounds :=
  ⟨tangentPrepared.edge.start, tangentPrepared.edge.stop,
    by rewrite [tangentPrepared.edge_start, tangentPrepared.edge_stop]; decide⟩

/-- Genuine physical denominator and tangent bounds construct clearance for the same retained tangent preparation. -/
private def tangentClearance : Certificate tangentPrepared.edge.realPart tangentPrepared.edge.imagPart
    tangentInterval := tangentPrepared.clearance tangentInterval 1 (1 / 32)
  (by decide : (0 : Rational) < 1) (by
    change (0 : Rational) < ((1 : Nat) : Rational) / ((32 : Nat) : Rational)
    rewrite [natCast_eq_fromInt 1, natCast_eq_fromInt 32]
    decide : (0 : Rational) < 1 / 32)
  (fun time inside => by
    change tangentPrepared.edge.start ≤ time ∧ time ≤ tangentPrepared.edge.stop at inside
    rewrite [tangentPrepared.edge_start, tangentPrepared.edge_stop] at inside
    exact tangent_defined time inside.1 inside.2)
  (fun time inside => by
    change tangentPrepared.edge.start ≤ time ∧ time ≤ tangentPrepared.edge.stop at inside
    rewrite [tangentPrepared.edge_start, tangentPrepared.edge_stop] at inside
    exact tangent_denominator_lower time inside.1 inside.2)
  (fun time inside => by
    change tangentPrepared.edge.start ≤ time ∧ time ≤ tangentPrepared.edge.stop at inside
    rewrite [tangentPrepared.edge_start, tangentPrepared.edge_stop] at inside
    exact tangent_norm_lower time inside.1 inside.2)

/-- The physical tangent has its own independent original scan built once from genuine whole-interval clearance. -/
private def tangentComparison := Comparison.scan tangentPrepared.edge (by decide : (0 : Rational) < 1)
  (by rewrite [tangentPrepared.edge_start, tangentPrepared.edge_stop]; decide) tangentClearance

/-- The actual terminal side is restricted once from the SAME polynomial Jacobian-field tables. -/
private def terminalEdge := Grid.segment (coordinates 0) (coordinates 1) ⟨1, 0⟩ ⟨1, 1⟩

/-- The retained terminal-side affine parameter follows the original positive vertical orientation. -/
private theorem terminal_parameter (time : Rational) :
    Purelib.Geometry.Rational.Affine.line (⟨1, 0⟩ : Canonical) (⟨1, 1⟩ - ⟨1, 0⟩) time = ⟨1, time⟩ := by
  apply Canonical.ext
  all_goals
    dsimp only [Purelib.Geometry.Rational.Affine.line]
    simp only [add_re, add_im, sub_re, sub_im, mul_re, mul_im, ofCoordinate_re, ofCoordinate_im]
    ring1

/-- The actual restricted polynomial side reads the original Jacobian field at its terminal radial parameter. -/
private theorem terminal_value (time : Rational) :
    Path.value terminalEdge (1 : Rational) time =
      ⟨(Grid.image (coordinates 0) (coordinates 1) ⟨1, time⟩).x,
        (Grid.image (coordinates 0) (coordinates 1) ⟨1, time⟩).y⟩ := by
  have actual := Grid.segment_value (coordinates 0) (coordinates 1) (⟨1, 0⟩ : Canonical) ⟨1, 1⟩ time
  rewrite [terminal_parameter] at actual
  exact actual

/-- The original rational squared floor is strictly positive in its retained scalar representation. -/
private theorem floor_positive : (0 : Rational) < 1 / 32 := by
  change (0 : Rational) < ((1 : Nat) : Rational) / ((32 : Nat) : Rational)
  rewrite [natCast_eq_fromInt 1, natCast_eq_fromInt 32]
  decide

/-- Every actual point of the same contracted Jacobian field satisfies the genuine original squared floor. -/
private theorem field_floor (point : Canonical) (inside : Box.unit.Contains point) :
    (1 / 32 : Rational) ≤ (Grid.image (coordinates 0) (coordinates 1) point).x ^ 2 +
      (Grid.image (coordinates 0) (coordinates 1) point).y ^ 2 := by
  have actual := Grid.Jacobian.image_floor expressions box (⟨0, 0⟩ : Canonical) ⟨0, 0⟩ ⟨1, 0⟩
    (⟨1, 0⟩ : Point Rational) (by decide) (by decide) (by decide) direction parameters result rfl rfl
    parameterSource realization source coordinates rfl 1 (1 / 16) 1 2 (by decide) (by decide) (by decide)
    (by decide) (by decide) bounds denominator_lower point inside
  exact (show (1 / 32 : Rational) = 1 ^ 2 * ((1 / 16) * 1 / 2) by
    change ((1 : Nat) : Rational) / ((32 : Nat) : Rational) =
      ((1 : Nat) : Rational) ^ 2 * ((((1 : Nat) : Rational) / ((16 : Nat) : Rational)) *
        ((1 : Nat) : Rational) / ((2 : Nat) : Rational))
    rewrite [natCast_eq_fromInt 1, natCast_eq_fromInt 32, natCast_eq_fromInt 16, natCast_eq_fromInt 2]
    decide).trans_le actual

/-- The SAME terminal polynomial side adopts genuine clearance from its original whole-box Jacobian floor. -/
private def terminalClearance : Certificate terminalEdge.realPart terminalEdge.imagPart
    ⟨terminalEdge.start, terminalEdge.stop, by
      have unit := Grid.segment_unit (coordinates 0) (coordinates 1) (⟨1, 0⟩ : Canonical) ⟨1, 1⟩
      change terminalEdge.start = 0 ∧ terminalEdge.stop = 1 at unit
      rewrite [unit.1, unit.2]
      decide⟩ :=
  Grid.segment_clearance (coordinates 0) (coordinates 1) Box.unit ⟨1, 0⟩ ⟨1, 1⟩ terminalEdge rfl
    (by
      have unit := Grid.segment_unit (coordinates 0) (coordinates 1) (⟨1, 0⟩ : Canonical) ⟨1, 1⟩
      change terminalEdge.start = 0 ∧ terminalEdge.stop = 1 at unit
      rewrite [unit.1, unit.2]
      decide) (by decide) (by decide) (1 / 32) floor_positive field_floor

/-- The terminal Jacobian side retains a distinct independent original scan and its own endpoint/cut caches. -/
private def terminalComparison := Comparison.scan terminalEdge (by decide : (0 : Rational) < 1)
  (by
    have unit := Grid.segment_unit (coordinates 0) (coordinates 1) (⟨1, 0⟩ : Canonical) ⟨1, 1⟩
    change terminalEdge.start = 0 ∧ terminalEdge.stop = 1 at unit
    rewrite [unit.1, unit.2]
    decide) terminalClearance

/-- The two distinct actual scans retain the same original unit interval. -/
private theorem comparison_interval : tangentComparison.interval = terminalComparison.interval := by
  have physicalFirst := tangentComparison.start_eq.trans tangentPrepared.edge_start
  have physicalLast := tangentComparison.stop_eq.trans tangentPrepared.edge_stop
  have unit := Grid.segment_unit (coordinates 0) (coordinates 1) (⟨1, 0⟩ : Canonical) ⟨1, 1⟩
  change terminalEdge.start = 0 ∧ terminalEdge.stop = 1 at unit
  exact (Interval.Bounds.mk.injEq _ _ _ _ _ _).mpr
    ⟨physicalFirst.trans (terminalComparison.start_eq.trans unit.1).symm,
      physicalLast.trans (terminalComparison.stop_eq.trans unit.2).symm⟩

/-- The genuine positive ratio relates both original cleared scans throughout their shared physical interval. -/
private theorem comparison_scale (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Path.value terminalEdge (1 : Rational) time =
      Pair.scale
        (source.denominator.eval (Point.environment (⟨1, time⟩ : Point Rational)) ^ 2 /
          (tangentCurve.denominatorAt time).normSq)
        (Path.value tangentPrepared.edge (1 : Rational) time) := by
  have physical := tangentPrepared.value_eq 1 time (tangent_defined time lower upper)
  have retained := tangent_point time
  change Path.value tangentPrepared.edge (1 : Rational) time =
    Pair.scale (tangentCurve.denominatorAt time).normSq
      ⟨(tangentCurve.point time).re,
        (tangentCurve.point time).im⟩ at physical
  rewrite [retained] at physical
  have grid := terminal_tangent time lower upper
  rewrite [terminal_value, grid, physical, Pair.scale_scale,
    Fraction.Field.div_mul_cancel_of_ne _ _
      (((by decide : (0 : Rational) < 1).trans_le (tangent_denominator_lower time lower upper)).ne')]
  rfl

/-- The actual ratio of the two retained denominator quadrances is positive on the shared scan interval. -/
private theorem comparison_positive (time : Rational) (inside : tangentComparison.interval.Contains time) :
    0 < source.denominator.eval (Point.environment (⟨1, time⟩ : Point Rational)) ^ 2 /
      (tangentCurve.denominatorAt time).normSq := by
  have lower : 0 ≤ time := tangentPrepared.edge_start ▸ (tangentComparison.start_eq ▸ inside.1)
  have upper : time ≤ 1 := tangentPrepared.edge_stop ▸ (tangentComparison.stop_eq ▸ inside.2)
  exact Field.div_pos_direct (terminal_scale_positive time lower upper)
    ((by decide : (0 : Rational) < 1).trans_le (tangent_denominator_lower time lower upper))

/-- The same actual independent scans have their genuine whole-interval positive-scaling relation. -/
private theorem comparison_reading (time : Rational) (inside : tangentComparison.interval.Contains time) :
    Path.value terminalEdge (1 : Rational) time =
      Pair.scale
        (source.denominator.eval (Point.environment (⟨1, time⟩ : Point Rational)) ^ 2 /
          (tangentCurve.denominatorAt time).normSq)
        (Path.value tangentPrepared.edge (1 : Rational) time) := by
  have lower : 0 ≤ time := tangentPrepared.edge_start ▸ (tangentComparison.start_eq ▸ inside.1)
  have upper : time ≤ 1 := tangentPrepared.edge_stop ▸ (tangentComparison.stop_eq ▸ inside.2)
  exact comparison_scale time lower upper

/-- Both independently retained whole scans have the same FULL lifted turn from genuine positive pointwise scaling. -/
theorem physical_turn : terminalComparison.traversal.turn = tangentComparison.traversal.turn :=
  tangentComparison.turn_eq_of_positive_scale terminalComparison comparison_interval
    (fun time => source.denominator.eval (Point.environment (⟨1, time⟩ : Point Rational)) ^ 2 /
      (tangentCurve.denominatorAt time).normSq) comparison_positive comparison_reading

/-- Both actual independently scanned polynomial owners retain the same original raw Cauchy normalization. -/
theorem physical_raw : terminalEdge.doubledWinding = tangentPrepared.edge.doubledWinding :=
  tangentComparison.raw_eq_of_positive_scale terminalComparison comparison_interval
    (fun time => source.denominator.eval (Point.environment (⟨1, time⟩ : Point Rational)) ^ 2 /
      (tangentCurve.denominatorAt time).normSq) comparison_positive comparison_reading

/-- The original bottom endpoint connector is restricted once from the SAME retained field coordinates. -/
private def firstEdge := Grid.segment (coordinates 0) (coordinates 1) ⟨0, 0⟩ ⟨1, 0⟩

/-- The original upper endpoint connector is restricted once in its true descending radial orientation. -/
private def topEdge := Grid.segment (coordinates 0) (coordinates 1) ⟨1, 1⟩ ⟨0, 1⟩

/-- The independent base-frame path retains its actual increasing parameter before reversal. -/
private def baseEdge := Grid.segment (coordinates 0) (coordinates 1) ⟨0, 0⟩ ⟨0, 1⟩

/-- Each supplied original unit restriction has its genuine proper interval. -/
private theorem segment_proper (first last : Canonical) :
    (Grid.segment (coordinates 0) (coordinates 1) first last).start <
      (Grid.segment (coordinates 0) (coordinates 1) first last).stop := by
  have actual := Grid.segment_unit (coordinates 0) (coordinates 1) first last
  rewrite [actual.1, actual.2]
  decide

/-- The first independent endpoint scan consumes its SAME retained original edge and inherited clearance. -/
private def firstComparison := Comparison.scan firstEdge (by decide : (0 : Rational) < 1)
  (segment_proper ⟨0, 0⟩ ⟨1, 0⟩)
  (Grid.segment_clearance (coordinates 0) (coordinates 1) Box.unit ⟨0, 0⟩ ⟨1, 0⟩ firstEdge rfl
    (segment_proper ⟨0, 0⟩ ⟨1, 0⟩) (by decide) (by decide) (1 / 32) floor_positive field_floor)

/-- The upper independent endpoint scan keeps its SAME actual descending radial polynomial restriction. -/
private def topComparison := Comparison.scan topEdge (by decide : (0 : Rational) < 1)
  (segment_proper ⟨1, 1⟩ ⟨0, 1⟩)
  (Grid.segment_clearance (coordinates 0) (coordinates 1) Box.unit ⟨1, 1⟩ ⟨0, 1⟩ topEdge rfl
    (segment_proper ⟨1, 1⟩ ⟨0, 1⟩) (by decide) (by decide) (1 / 32) floor_positive field_floor)

/-- The independently scanned base-frame path retains its SAME actual edge, clearance and normalization caches. -/
private def baseComparison := Comparison.scan baseEdge (by decide : (0 : Rational) < 1)
  (segment_proper ⟨0, 0⟩ ⟨0, 1⟩)
  (Grid.segment_clearance (coordinates 0) (coordinates 1) Box.unit ⟨0, 0⟩ ⟨0, 1⟩ baseEdge rfl
    (segment_proper ⟨0, 0⟩ ⟨0, 1⟩) (by decide) (by decide) (1 / 32) floor_positive field_floor)

/-- The descending base-frame traversal adopts the SAME independently retained whole base comparison. -/
private def baseBackward := Reversal.ofComparison baseComparison

/-- The SAME saved Jacobian grid retains one actual original recursive side decomposition. -/
private def sideDecomposition := PreparedBoxPartitions.decomposeSides prepared.1.actualDepth

/-- Its four actual ordered leaf-code words are computed once from that SAME retained decomposition. -/
private def sideCodes := Grid.sideIndices prepared.1 sideDecomposition

/-- Every saved code word reads the actual boundary occurrences of its SAME original preparation. -/
private theorem side_codes (side : Fin 4) : sideCodes side = Grid.boundaryIndices prepared.1 side :=
  Grid.sideIndices_original prepared.1 sideDecomposition rfl side

/-- Original checked incidence selects the SAME four retained ordered boundary occurrence words once. -/
private def boundarySlots := Grid.boundarySlots prepared.1 filled.realization.mesh filled.realization.incidence
  ⟨by decide, by decide⟩ prepared.property sideCodes side_codes

/-- The saved first connector has its genuine all-time lower-side polynomial image reading. -/
private theorem first_value (time : Rational) : Path.value firstEdge (1 : Rational) time =
    let point := Affine.line (Corners.sideStart Box.unit 0)
      (Corners.sideFinish Box.unit 0 - Corners.sideStart Box.unit 0) time
    let actual := Grid.image (coordinates 0) (coordinates 1) point
    (⟨actual.x, actual.y⟩ : Pair Rational 1) :=
  Grid.segment_value (coordinates 0) (coordinates 1) ⟨0, 0⟩ ⟨1, 0⟩ time

/-- The SAME saved terminal side has its genuine all-time right-side polynomial image reading. -/
private theorem right_value (time : Rational) : Path.value terminalEdge (1 : Rational) time =
    let point := Affine.line (Corners.sideStart Box.unit 1)
      (Corners.sideFinish Box.unit 1 - Corners.sideStart Box.unit 1) time
    let actual := Grid.image (coordinates 0) (coordinates 1) point
    (⟨actual.x, actual.y⟩ : Pair Rational 1) :=
  Grid.segment_value (coordinates 0) (coordinates 1) ⟨1, 0⟩ ⟨1, 1⟩ time

/-- The saved upper connector retains its actual all-time top-side orientation and polynomial image. -/
private theorem top_value (time : Rational) : Path.value topEdge (1 : Rational) time =
    let point := Affine.line (Corners.sideStart Box.unit 2)
      (Corners.sideFinish Box.unit 2 - Corners.sideStart Box.unit 2) time
    let actual := Grid.image (coordinates 0) (coordinates 1) point
    (⟨actual.x, actual.y⟩ : Pair Rational 1) :=
  Grid.segment_value (coordinates 0) (coordinates 1) ⟨1, 1⟩ ⟨0, 1⟩ time

/-- The same reversed base owner preserves its true descending parameter and the original left-side image. -/
private theorem base_reverse_value (time : Rational) : Path.value baseEdge.reverse (1 : Rational) time =
    let point := Affine.line (Corners.sideStart Box.unit 3)
      (Corners.sideFinish Box.unit 3 - Corners.sideStart Box.unit 3) (1 - time)
    let actual := Grid.image (coordinates 0) (coordinates 1) point
    (⟨actual.x, actual.y⟩ : Pair Rational 1) := by
  have actual := Grid.segment_value (coordinates 0) (coordinates 1) (⟨0, 0⟩ : Canonical) ⟨0, 1⟩ time
  have reversed : Affine.line (⟨0, 0⟩ : Canonical) (⟨0, 1⟩ - ⟨0, 0⟩) time =
      Affine.line (Corners.sideStart Box.unit 3)
        (Corners.sideFinish Box.unit 3 - Corners.sideStart Box.unit 3) (1 - time) := by
    change Affine.line (⟨0, 0⟩ : Canonical) (⟨0, 1⟩ - ⟨0, 0⟩) time =
      Affine.line (⟨0, 1⟩ : Canonical) (⟨0, 0⟩ - ⟨0, 1⟩) (1 - time)
    apply Canonical.ext
    all_goals
      dsimp only [Affine.line]
      simp only [add_re, add_im, sub_re, sub_im, mul_re, mul_im, ofCoordinate_re, ofCoordinate_im]
      ring1
  exact actual.trans (congrArg (fun point : Canonical =>
    (⟨(Grid.image (coordinates 0) (coordinates 1) point).x,
      (Grid.image (coordinates 0) (coordinates 1) point).y⟩ : Pair Rational 1)) reversed)

/-- The genuine contracted Jacobian grid derives the FULL physical connector relation against its SAME base scan.

All four original whole-side comparisons, the cached raw reversal and
actual ordered leaf incidence remain distinct supplied owners. Whole-box
Jacobian and denominator floors construct the missing side clearances;
no winding, reference turn or balance is assumed.
-/
theorem connector_turn : Lifted.compose firstComparison.traversal.turn
    (Lifted.compose terminalComparison.traversal.turn topComparison.traversal.turn) =
      baseComparison.traversal.turn :=
  Grid.Filled.connector_turn filled ⟨by decide, by decide⟩ prepared.property sideDecomposition rfl sideCodes rfl
    boundarySlots
    (Grid.boundarySlots_retained prepared.1 filled.realization.mesh filled.realization.incidence
      ⟨by decide, by decide⟩ prepared.property sideCodes side_codes)
    firstComparison terminalComparison topComparison baseComparison baseBackward
    (Grid.segment_unit (coordinates 0) (coordinates 1) ⟨0, 0⟩ ⟨1, 0⟩)
    (Grid.segment_unit (coordinates 0) (coordinates 1) ⟨1, 0⟩ ⟨1, 1⟩)
    (Grid.segment_unit (coordinates 0) (coordinates 1) ⟨1, 1⟩ ⟨0, 1⟩)
    (Grid.segment_unit (coordinates 0) (coordinates 1) ⟨0, 0⟩ ⟨0, 1⟩)
    first_value right_value top_value base_reverse_value rfl

/-- The SAME independently scanned physical tangent inherits the complete actual endpoint-connector identity. -/
theorem physical_connector_turn : Lifted.compose firstComparison.traversal.turn
    (Lifted.compose tangentComparison.traversal.turn topComparison.traversal.turn) =
      baseComparison.traversal.turn := by
  have actual := connector_turn
  rewrite [physical_turn] at actual
  exact actual

namespace Corner

open Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate (coordinatePolynomial)
open Purelib.Polynomial.Dense.Gaussian.Path

/-- Retain the original parameter corner's radial path in the SAME non-affine chart source box. -/
private def points := Contraction.map (⟨0, 0⟩ : Canonical) ⟨1, 0⟩ ⟨1, 0⟩

/-- Retain the actual incoming and outgoing source-side vectors in their original ordered interpolation. -/
private def vectors := Contraction.rays (⟨1, 0⟩ : Point Rational) ⟨0, 2⟩

/-- Both ray inputs are the actual ordered displacements of the SAME retained original affine source sides. -/
private theorem vectors_original : vectors = Contraction.rays
    (Point.Vector.displacement ((sourcePoints 0).get 0) ((sourcePoints 1).get 0))
    (Point.Vector.displacement ((sourcePoints 0).get 1) ((sourcePoints 1).get 1)) := by
  apply congrArg₂ Contraction.rays
  · apply Point.ext <;> decide
  · apply Point.ext <;> decide

/-- Apply the SAME original Jacobian bank to the supplied point and variable-ray maps once. -/
private def result := expressions.tangentAlong points vectors

/-- Retain the actual variable-ray quotient clearing source before producing its polynomial image coordinates. -/
private def source := Source.ofCoordinates (Point.environment result)

/-- The same source contributes the actual two squared-clearing coordinate tables once. -/
private def coordinates := source.squareCoordinates

/-- The repeated actual source vertex has its exact radial parameter reading, independently of the ray parameter. -/
private theorem points_value (point : Point Rational) : points.eval point = ⟨point.x, 0⟩ := by
  have actual := Contraction.eval (⟨0, 0⟩ : Canonical) ⟨1, 0⟩ ⟨1, 0⟩ ⟨point.x, point.y⟩
  have original : Contraction.point (⟨0, 0⟩ : Canonical) ⟨1, 0⟩ ⟨1, 0⟩ ⟨point.x, point.y⟩ =
      ⟨point.x, 0⟩ := by
    rewrite [Contraction.point_same]
    apply Canonical.ext
    all_goals
      dsimp only [Affine.line]
      simp only [add_re, add_im, sub_re, sub_im, mul_re, mul_im, ofCoordinate_re, ofCoordinate_im]
      ring1
  exact actual.trans (congrArg (fun value : Canonical => (⟨value.re, value.im⟩ : Point Rational)) original)

/-- Literal entry composition retains the actual original Jacobian denominator on the SAME polynomial source map. -/
private theorem entry_denominator (entry : RationalFunction 2) (point : Point Rational) :
    (entry.compose (Point.environment points)).denominator.eval (Point.environment point) =
      entry.denominator.eval (Point.environment (points.eval point)) :=
  (compose_denominator_of_unit_coordinates entry (Point.environment points) (Point.environment point)
    (Contraction.denominator (⟨0, 0⟩ : Canonical) ⟨1, 0⟩ ⟨1, 0⟩ point)).trans
    (Sparse.eval_congr entry.denominator _ _ (fun index => (points.coordinate_eval point index).symm))

/-- The SAME actual unreduced variable-ray result keeps the original fourth-power and unit denominator readings. -/
private theorem result_denominators (point : Point Rational) :
    result.x.denominator.eval (Point.environment point) = (1 + point.x) ^ 4 ∧
      result.y.denominator.eval (Point.environment point) = 1 := by
  have actual := expressions.tangentAlong_denominators points vectors point
  have first := Contraction.rays_denominator (⟨1, 0⟩ : Point Rational) ⟨0, 2⟩ point 0
  have second := Contraction.rays_denominator (⟨1, 0⟩ : Point Rational) ⟨0, 2⟩ point 1
  change vectors.x.denominator.eval (Point.environment point) = 1 at first
  change vectors.y.denominator.eval (Point.environment point) = 1 at second
  rewrite [entry_denominator, entry_denominator, entry_denominator, entry_denominator, first, second] at actual
  have old := expressions.tangent_denominators (⟨1, 0⟩ : Point Rational) (points.eval point)
  have linear := direction_denominator (points.eval point)
  have firstReading : result.x.denominator.eval (Point.environment point) =
      expressions.jacobian.a.denominator.eval (Point.environment (points.eval point)) *
        expressions.jacobian.b.denominator.eval (Point.environment (points.eval point)) :=
    actual.1.trans (by ring1)
  have secondReading : result.y.denominator.eval (Point.environment point) =
      expressions.jacobian.c.denominator.eval (Point.environment (points.eval point)) *
        expressions.jacobian.d.denominator.eval (Point.environment (points.eval point)) :=
    actual.2.trans (by ring1)
  have readings :=
    And.intro (firstReading.trans (old.1.symm.trans linear.1)) (secondReading.trans (old.2.symm.trans linear.2))
  rewrite [points_value] at readings
  exact readings

/-- The original shared clearing denominator reads its actual radial fourth power at every parameter point. -/
private theorem denominator_value (point : Canonical) :
    source.denominator.eval (Point.environment (⟨point.re, point.im⟩ : Point Rational)) = (1 + point.re) ^ 4 := by
  rewrite [source.denominator_eq, Sparse.eval_mul, Point.environment_zero, Point.environment_one,
    (result_denominators ⟨point.re, point.im⟩).1, (result_denominators ⟨point.re, point.im⟩).2]
  exact Fraction.Field.mul_one_direct _

/-- The SAME actual variable-ray raw denominator has a true whole-unit squared floor. -/
private theorem denominator_lower (point : Canonical) (inside : Box.unit.Contains point) :
    (1 : Rational) ≤ source.denominator.eval (Point.environment (⟨point.re, point.im⟩ : Point Rational)) ^ 2 := by
  have linear := (linear_bounds (⟨point.re, 0⟩ : Canonical)
    ⟨inside.1, inside.2.1, (by decide : (0 : Rational) ≤ 0), (by decide : (0 : Rational) ≤ 2)⟩).1
  have fourth : (1 : Rational) ≤ (1 + point.re) ^ 4 :=
    (show (1 : Rational) = 1 ^ 4 by decide).trans_le (Arithmetic.pow_le_pow_direct (by decide) linear 4)
  rewrite [denominator_value]
  exact (show (1 : Rational) = 1 ^ 2 by decide).trans_le
    (Arithmetic.pow_le_pow_direct (by decide) fourth 2)

/-- Retain the original horizontal coefficient budget on the actual variable-ray coordinate table. -/
private def horizontalBounds := Sparse.Bounds.bounds (coordinates 0) Box.unit.normSqBound

/-- Retain the distinct original vertical coefficient budget on the SAME variable-ray image. -/
private def verticalBounds := Sparse.Bounds.bounds (coordinates 1) Box.unit.normSqBound

/-- Genuine original chart bounds and noncollinear physical side rays prepare the SAME finite corner grid. -/
private def prepared := Grid.Jacobian.Corner.prepare expressions box (⟨0, 0⟩ : Canonical) ⟨1, 0⟩
  (⟨1, 0⟩ : Point Rational) ⟨0, 2⟩ (by decide) (by decide) (by decide)
  points vectors result rfl rfl rfl source coordinates rfl horizontalBounds verticalBounds rfl rfl
  1 (1 / 16) 2 (by decide) (by decide) (by decide) bounds denominator_lower

/-- The actual original grid retains its genuine incidence and independent corner-field leaf scans once. -/
private def filled := Grid.fill prepared.1 (show Box.unit.Proper from ⟨by decide, by decide⟩)

/-- The genuine nonconstant variable-ray Jacobian field has zero complete outer turn through its SAME finite filling. -/
theorem boundary_turn_zero : Lifted.sum (by decide : (0 : Rational) < 1)
    (fun slot => (comparison filled.originalComparisons slot).traversal.turn)
    (Slot.boundaryOccurrences filled.realization.mesh.triangulation) = Lifted.zero (by decide) :=
  Grid.boundary_turn_zero prepared.1 filled.realization.mesh filled.realization.gluing
    filled.realization.incidence filled.originalPaths filled.pathReadback
    filled.originalComparisons filled.comparisonReadback prepared.property

/-- The actual incoming physical corner ray reads the SAME original lower-side differential at its endpoint once. -/
private def first := (sideDifferentials.get 0).tangent 1

/-- The actual outgoing physical corner ray reads the distinct SAME original right-side differential once. -/
private def last := (sideDifferentials.get 1).tangent 0

/-- The incoming original quotient differential retains its genuine endpoint tangent coordinates. -/
private theorem first_value : first = (⟨1 / 4, 0⟩ : Canonical) := by
  apply Canonical.ext
  · have actual := side_tangent_real 0 1 (by decide) (by decide)
    change ((sideDifferentials.get 0).tangent 1).re = 1 / (1 + 1) ^ 2 at actual
    exact actual.trans (by decide)
  · exact tangent_imaginary 1 (by decide) (by decide)

/-- The outgoing original quotient differential retains its genuine endpoint tangent coordinates. -/
private theorem last_value : last = (⟨0, -2⟩ : Canonical) := by
  apply Canonical.ext
  · exact side_tangent_real 1 0 (by decide) (by decide)
  · change ((sideDifferentials.get 1).tangent 0).im = -2
    rewrite [(sideCurves.get 1).tangent (sideDifferentials.get 1) (sideExpressions.get 1)
      0 (side_defined 1 0 (by decide) (by decide))]
    change (((sideExpressions.get 1).first.get 0).get 1).eval (Point.environment ⟨0, 0⟩) = -2
    have top : (((sideExpressions.get 1).first.get 0).get 1).numerator.terms =
        (Sparse.constant (-2) : Sparse Rational 2).terms := by decide
    have bottom : (((sideExpressions.get 1).first.get 0).get 1).denominator.terms =
        (Sparse.constant 1 : Sparse Rational 2).terms := by decide
    change _ / _ = -2
    rewrite [Sparse.eval_eq_of_terms_eq (Point.environment ⟨0, 0⟩) top,
      Sparse.eval_eq_of_terms_eq (Point.environment ⟨0, 0⟩) bottom, Sparse.eval_constant, Sparse.eval_constant]
    decide

/-- Construct the actual physical corner chord once from its SAME retained two original tangent endpoint caches. -/
private def physicalEdge := Segment.segment coordinatePolynomial first last

/-- The genuine original signed Jacobian makes the actual physical corner rays noncollinear. -/
private theorem physical_noncollinear : first.re * last.im - first.im * last.re ≠ 0 := by
  rewrite [first_value, last_value]
  decide

/-- The physical corner retains its own independently constructed original cofactor-clearance comparison. -/
private def physicalComparison : Comparison physicalEdge (1 : Rational) :=
  Comparison.ofSegmentEdge (by decide) physicalEdge first last rfl physical_noncollinear

/-- The actual terminal variable-ray field reads the SAME original physical corner chord
with its true squared factor. -/
private theorem terminal_image (time : Rational) : Grid.image (coordinates 0) (coordinates 1) ⟨1, time⟩ =
    Point.Vector.scale (source.denominator.eval (Point.environment (⟨1, time⟩ : Point Rational)) ^ 2)
      ⟨(Path.value physicalEdge (1 : Rational) time).re, (Path.value physicalEdge (1 : Rational) time).im⟩ := by
  have defined : map.Defined (points.eval ⟨1, time⟩) := by
    rewrite [points_value]
    exact map_defined (⟨1, 0⟩ : Canonical) (by decide)
  have actual := Grid.Jacobian.along_image_value expressions points vectors result rfl source coordinates rfl
    ⟨1, time⟩ (Contraction.defined (⟨0, 0⟩ : Canonical) ⟨1, 0⟩ ⟨1, 0⟩ ⟨1, time⟩)
    (Contraction.rays_defined (⟨1, 0⟩ : Point Rational) ⟨0, 2⟩ ⟨1, time⟩) defined
  have physical := Comparison.segment_value (parameter := (1 : Rational)) first last time
  change Path.value physicalEdge (1 : Rational) time = _ at physical
  rewrite [first_value, last_value] at physical
  have real := congrArg (fun value : Pair Rational 1 => value.re) physical
  have imaginary := congrArg (fun value : Pair Rational 1 => value.im) physical
  have rayReading := Contraction.rays_eval (⟨1, 0⟩ : Point Rational) ⟨0, 2⟩ (⟨1, time⟩ : Point Rational)
  change vectors.eval ⟨1, time⟩ = _ at rayReading
  have linear : Point.Vector.transform
      (Matrix2.RationalFunctions.eval (Point.environment (points.eval ⟨1, time⟩)) expressions.jacobian)
      (vectors.eval ⟨1, time⟩) =
        (⟨(Path.value physicalEdge (1 : Rational) time).re,
          (Path.value physicalEdge (1 : Rational) time).im⟩ : Point Rational) := by
    rewrite [points_value, rayReading, expressions.jacobian_eq]
    apply Point.ext
    · rewrite [real]
      change (((expressions.first.get 0).get 0).eval (environment ⟨1, 0⟩)) * ((1 - time) * 1 + time * 0) +
        (((expressions.first.get 1).get 0).eval (environment ⟨1, 0⟩)) * ((1 - time) * 0 + time * 2) =
          1 / 4 + time * (0 - 1 / 4)
      rewrite [(jacobian_first ⟨1, 0⟩).1, (jacobian_second ⟨1, 0⟩).1,
        show (1 / (1 + 1) ^ 2 : Rational) = 1 / 4 by decide]
      ring1
    · rewrite [imaginary]
      change (((expressions.first.get 0).get 1).eval (environment ⟨1, 0⟩)) * ((1 - time) * 1 + time * 0) +
        (((expressions.first.get 1).get 1).eval (environment ⟨1, 0⟩)) * ((1 - time) * 0 + time * 2) =
          0 + time * (-2 - 0)
      rewrite [(jacobian_first ⟨1, 0⟩).2, (jacobian_second ⟨1, 0⟩).2]
      ring1
  exact actual.trans (congrArg
    (Point.Vector.scale (source.denominator.eval (Point.environment (⟨1, time⟩ : Point Rational)) ^ 2)) linear)

/-- The actual variable-ray floor retains the original noncollinear-ray and Jacobian payments without normalization. -/
private def floor : Rational :=
  1 ^ 2 * ((1 / 16) * Point.Vector.affineNormSqFloor (⟨1, 0⟩ : Point Rational) ⟨0, 2⟩ / 2)

/-- Every actual point of the same corner field obeys the genuine derived original image floor. -/
private theorem field_floor : Grid.ImageFloor (coordinates 0) (coordinates 1) Box.unit floor :=
  Grid.Jacobian.Corner.image_floor expressions box (⟨0, 0⟩ : Canonical) ⟨1, 0⟩
    (⟨1, 0⟩ : Point Rational) ⟨0, 2⟩ (by decide) (by decide) (by decide)
    points vectors result rfl rfl rfl source coordinates rfl 1 (1 / 16) 2
    (by decide) (by decide) (by decide) bounds denominator_lower

/-- The actual original ray determinant and all three scalar payments make the SAME retained floor positive. -/
private theorem floor_positive : 0 < floor :=
  Grid.Jacobian.floor_positive 1 (1 / 16)
    (Point.Vector.affineNormSqFloor (⟨1, 0⟩ : Point Rational) ⟨0, 2⟩) 2 (by decide) (by decide)
    (Point.Vector.affineNormSqFloor_pos _ _ (by decide)) (by decide)

/-- Restrict the SAME original corner coordinate bank once to its terminal physical-ray side. -/
private def terminalEdge := Grid.segment (coordinates 0) (coordinates 1) ⟨1, 0⟩ ⟨1, 1⟩

/-- The actual terminal restriction retains its genuine proper unit interval. -/
private theorem terminal_proper : terminalEdge.start < terminalEdge.stop := by
  have unit := Grid.segment_unit (coordinates 0) (coordinates 1) (⟨1, 0⟩ : Canonical) ⟨1, 1⟩
  change terminalEdge.start = 0 ∧ terminalEdge.stop = 1 at unit
  rewrite [unit.1, unit.2]
  decide

/-- Independently scan the SAME actual terminal corner field edge with its genuine inherited whole-box clearance. -/
private def terminalComparison := Comparison.scan terminalEdge (by decide : (0 : Rational) < 1) terminal_proper
  (Grid.segment_clearance (coordinates 0) (coordinates 1) Box.unit ⟨1, 0⟩ ⟨1, 1⟩ terminalEdge rfl
    terminal_proper (by decide) (by decide) floor floor_positive field_floor)

/-- Both actual corner scans retain their same original unit interval and independent endpoint/cut samples. -/
private theorem comparison_interval : physicalComparison.interval = terminalComparison.interval := by
  have physicalUnit := Segment.coordinate_parameters first last
  have terminalUnit := Grid.segment_unit (coordinates 0) (coordinates 1) (⟨1, 0⟩ : Canonical) ⟨1, 1⟩
  change physicalEdge.start = 0 ∧ physicalEdge.stop = 1 at physicalUnit
  change terminalEdge.start = 0 ∧ terminalEdge.stop = 1 at terminalUnit
  exact (Interval.Bounds.mk.injEq _ _ _ _ _ _).mpr
    ⟨(physicalComparison.start_eq.trans physicalUnit.1).trans
      (terminalComparison.start_eq.trans terminalUnit.1).symm,
      (physicalComparison.stop_eq.trans physicalUnit.2).trans
        (terminalComparison.stop_eq.trans terminalUnit.2).symm⟩

/-- The terminal original polynomial restriction reads its SAME actual field on the positive radial side. -/
private theorem terminal_value (time : Rational) : Path.value terminalEdge (1 : Rational) time =
    ⟨(Grid.image (coordinates 0) (coordinates 1) ⟨1, time⟩).x,
      (Grid.image (coordinates 0) (coordinates 1) ⟨1, time⟩).y⟩ := by
  have actual := Grid.segment_value (coordinates 0) (coordinates 1) (⟨1, 0⟩ : Canonical) ⟨1, 1⟩ time
  have parameter : Affine.line (⟨1, 0⟩ : Canonical) (⟨1, 1⟩ - ⟨1, 0⟩) time = ⟨1, time⟩ := by
    apply Canonical.ext
    all_goals
      dsimp only [Affine.line]
      simp only [add_re, add_im, sub_re, sub_im, mul_re, mul_im, ofCoordinate_re, ofCoordinate_im]
      ring1
  rewrite [parameter] at actual
  exact actual

/-- Both retained actual scans have their genuine polynomial-to-physical positive-scaling reading. -/
private theorem comparison_reading (time : Rational) (_inside : physicalComparison.interval.Contains time) :
    Path.value terminalEdge (1 : Rational) time =
      Pair.scale (source.denominator.eval (Point.environment (⟨1, time⟩ : Point Rational)) ^ 2)
        (Path.value physicalEdge (1 : Rational) time) :=
  (terminal_value time).trans (congrArg (fun point : Point Rational => (⟨point.x, point.y⟩ : Pair Rational 1))
    (terminal_image time))

/-- The SAME actual raw source denominator square is positive over the original physical corner interval. -/
private theorem comparison_positive (time : Rational) (inside : physicalComparison.interval.Contains time) :
    0 < source.denominator.eval (Point.environment (⟨1, time⟩ : Point Rational)) ^ 2 := by
  have unit := Segment.coordinate_parameters first last
  change physicalEdge.start = 0 ∧ physicalEdge.stop = 1 at unit
  have lower : 0 ≤ time := unit.1 ▸ (physicalComparison.start_eq ▸ inside.1)
  have upper : time ≤ 1 := unit.2 ▸ (physicalComparison.stop_eq ▸ inside.2)
  exact (by decide : (0 : Rational) < 1).trans_le
    (denominator_lower ⟨1, time⟩
      ⟨(by decide : (0 : Rational) ≤ 1), (by decide : (1 : Rational) ≤ 1), lower, upper⟩)

/-- The same physical quotient-tangent corner and genuine Jacobian corner grid
have equal FULL independent scan turns. -/
theorem physical_turn : terminalComparison.traversal.turn = physicalComparison.traversal.turn :=
  physicalComparison.turn_eq_of_positive_scale terminalComparison comparison_interval
    (fun time => source.denominator.eval (Point.environment (⟨1, time⟩ : Point Rational)) ^ 2)
    comparison_positive comparison_reading

/-- Both actual corner owners retain the same original raw Cauchy normalization as well as the full geometric turn. -/
theorem physical_raw : terminalEdge.doubledWinding = physicalEdge.doubledWinding :=
  physicalComparison.raw_eq_of_positive_scale terminalComparison comparison_interval
    (fun time => source.denominator.eval (Point.environment (⟨1, time⟩ : Point Rational)) ^ 2)
    comparison_positive comparison_reading

/-- Restrict the SAME corner-field coordinates once to their actual lower radial endpoint side. -/
private def bottomEdge := Grid.segment (coordinates 0) (coordinates 1) ⟨0, 0⟩ ⟨1, 0⟩

/-- The original lower corner restriction retains its genuine proper unit interval. -/
private theorem bottom_proper : bottomEdge.start < bottomEdge.stop := by
  have unit := Grid.segment_unit (coordinates 0) (coordinates 1) (⟨0, 0⟩ : Canonical) ⟨1, 0⟩
  change bottomEdge.start = 0 ∧ bottomEdge.stop = 1 at unit
  rewrite [unit.1, unit.2]
  decide

/-- The actual lower corner side has its independent original scan from the SAME true whole-box field floor. -/
private def bottomComparison := Comparison.scan bottomEdge (by decide : (0 : Rational) < 1) bottom_proper
  (Grid.segment_clearance (coordinates 0) (coordinates 1) Box.unit ⟨0, 0⟩ ⟨1, 0⟩ bottomEdge rfl
    bottom_proper (by decide) (by decide) floor floor_positive field_floor)

/-- The SAME new corner edge reads its actual lower radial field point at every parameter. -/
private theorem bottom_value (time : Rational) : Path.value bottomEdge (1 : Rational) time =
    ⟨(Grid.image (coordinates 0) (coordinates 1) ⟨time, 0⟩).x,
      (Grid.image (coordinates 0) (coordinates 1) ⟨time, 0⟩).y⟩ := by
  have actual := Grid.segment_value (coordinates 0) (coordinates 1) (⟨0, 0⟩ : Canonical) ⟨1, 0⟩ time
  have parameter : Affine.line (⟨0, 0⟩ : Canonical) (⟨1, 0⟩ - ⟨0, 0⟩) time = ⟨time, 0⟩ := by
    apply Canonical.ext
    all_goals
      dsimp only [Affine.line]
      simp only [add_re, add_im, sub_re, sub_im, mul_re, mul_im, ofCoordinate_re, ofCoordinate_im]
      ring1
  rewrite [parameter] at actual
  exact actual

/-- The SAME saved preceding endpoint edge has its actual reflected top-side field reading. -/
private theorem previous_value (time : Rational) :
    Path.value JacobianContraction.topEdge (1 : Rational) (1 - time) =
      ⟨(Grid.image (JacobianContraction.coordinates 0) (JacobianContraction.coordinates 1) ⟨time, 1⟩).x,
        (Grid.image (JacobianContraction.coordinates 0) (JacobianContraction.coordinates 1) ⟨time, 1⟩).y⟩ := by
  have actual := Grid.segment_value (JacobianContraction.coordinates 0) (JacobianContraction.coordinates 1)
    (⟨1, 1⟩ : Canonical) ⟨0, 1⟩ (1 - time)
  have parameter : Affine.line (⟨1, 1⟩ : Canonical) (⟨0, 1⟩ - ⟨1, 1⟩) (1 - time) = ⟨time, 1⟩ := by
    apply Canonical.ext
    all_goals
      dsimp only [Affine.line]
      simp only [add_re, add_im, sub_re, sub_im, mul_re, mul_im, ofCoordinate_re, ofCoordinate_im]
      ring1
  rewrite [parameter] at actual
  exact actual

/-- The original preceding side's last parameter gives its SAME actual radial source point. -/
private theorem previous_point (time : Rational) :
    Contraction.point (⟨0, 0⟩ : Canonical) ⟨0, 0⟩ ⟨1, 0⟩ ⟨time, 1⟩ = ⟨time, 0⟩ := by
  rewrite [Contraction.point_finish]
  apply Canonical.ext
  all_goals
    dsimp only [Affine.line]
    simp only [add_re, add_im, sub_re, sub_im, mul_re, mul_im, ofCoordinate_re, ofCoordinate_im]
    ring1

/-- Actual original Jacobian and raw-denominator readings identify both retained radial endpoint fields.

The lower corner ray and preceding upper side use the same source point
and original vector. Their actual unreduced clearing denominators have
the same fourth-power reading; no source, turn or path equality is an
input.
-/
private theorem endpoint_image (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Grid.image (coordinates 0) (coordinates 1) ⟨time, 0⟩ =
      Grid.image (JacobianContraction.coordinates 0) (JacobianContraction.coordinates 1) ⟨time, 1⟩ := by
  have defined := map_defined (⟨time, 0⟩ : Canonical)
    ⟨lower, upper, (by decide : (0 : Rational) ≤ 0), (by decide : (0 : Rational) ≤ 2)⟩
  have newDefined : map.Defined (points.eval ⟨time, 0⟩) := by rewrite [points_value]; exact defined
  have pointReading : points.eval (⟨time, 0⟩ : Point Rational) =
      ⟨(Contraction.point ⟨0, 0⟩ ⟨0, 0⟩ ⟨1, 0⟩ ⟨time, 1⟩).re,
        (Contraction.point ⟨0, 0⟩ ⟨0, 0⟩ ⟨1, 0⟩ ⟨time, 1⟩).im⟩ := by
    rewrite [points_value, previous_point]
    rfl
  have rayReading : vectors.eval (⟨time, 0⟩ : Point Rational) = ⟨1, 0⟩ :=
    (Contraction.rays_eval (⟨1, 0⟩ : Point Rational) ⟨0, 2⟩ (⟨time, 0⟩ : Point Rational)).trans (by
      apply Point.ext
      · change ((1 : Rational) - 0) * 1 + 0 * 0 = 1
        decide
      · change ((1 : Rational) - 0) * 0 + 0 * 2 = 0
        decide)
  have paired := Grid.Jacobian.endpoint_image expressions (⟨0, 0⟩ : Canonical) ⟨0, 0⟩ ⟨1, 0⟩
    (⟨1, 0⟩ : Point Rational) JacobianContraction.direction JacobianContraction.parameters
    JacobianContraction.result rfl rfl JacobianContraction.parameterSource JacobianContraction.realization
    JacobianContraction.source JacobianContraction.coordinates rfl points vectors result rfl source coordinates rfl
    ⟨time, 1⟩ ⟨time, 0⟩ (Contraction.defined (⟨0, 0⟩ : Canonical) ⟨1, 0⟩ ⟨1, 0⟩ ⟨time, 0⟩)
    (Contraction.rays_defined (⟨1, 0⟩ : Point Rational) ⟨0, 2⟩ ⟨time, 0⟩) pointReading rayReading newDefined
  have positive := (by decide : (0 : Rational) < 1).trans_le
    (denominator_lower ⟨time, 0⟩
      ⟨lower, upper, (by decide : (0 : Rational) ≤ 0), (by decide : (0 : Rational) ≤ 1)⟩)
  rewrite [denominator_value] at positive
  have ratio : ((1 + time) ^ 4) ^ 2 / ((1 + time) ^ 4) ^ 2 = (1 : Rational) :=
    (Fraction.Field.div_eq_mul_inv_direct _ _).trans (Fraction.Field.mul_inv_cancel _ positive.ne')
  have actual := paired.2
  rewrite [denominator_value, JacobianContraction.denominator_value, previous_point, ratio,
    Point.Vector.scale_one] at actual
  exact actual

/-- The SAME two independently scanned endpoint paths have their genuine reflected whole-interval value relation. -/
private theorem endpoint_reading (time : Rational) (inside : bottomComparison.interval.Contains time) :
    Path.value bottomEdge (1 : Rational) time =
      Pair.scale 1 (Path.value JacobianContraction.topEdge (1 : Rational) (1 - time)) := by
  have unit := Grid.segment_unit (coordinates 0) (coordinates 1) (⟨0, 0⟩ : Canonical) ⟨1, 0⟩
  change bottomEdge.start = 0 ∧ bottomEdge.stop = 1 at unit
  have lower : 0 ≤ time := unit.1 ▸ (bottomComparison.start_eq ▸ inside.1)
  have upper : time ≤ 1 := unit.2 ▸ (bottomComparison.stop_eq ▸ inside.2)
  exact (bottom_value time).trans
    ((congrArg (fun point : Point Rational => (⟨point.x, point.y⟩ : Pair Rational 1))
      (endpoint_image time lower upper)).trans ((previous_value time).symm.trans (Pair.scale_one _).symm))

/-- The actual reflected start retains the original saved endpoint scan's genuine terminal parameter. -/
private theorem endpoint_initial :
    1 - bottomComparison.interval.lower = JacobianContraction.topComparison.interval.upper := by
  have bottom := Grid.segment_unit (coordinates 0) (coordinates 1) (⟨0, 0⟩ : Canonical) ⟨1, 0⟩
  have previous := Grid.segment_unit (JacobianContraction.coordinates 0) (JacobianContraction.coordinates 1)
    (⟨1, 1⟩ : Canonical) ⟨0, 1⟩
  change bottomEdge.start = 0 ∧ bottomEdge.stop = 1 at bottom
  change JacobianContraction.topEdge.start = 0 ∧ JacobianContraction.topEdge.stop = 1 at previous
  rewrite [bottomComparison.start_eq.trans bottom.1, JacobianContraction.topComparison.stop_eq.trans previous.2]
  decide

/-- The actual reflected finish retains the original saved endpoint scan's genuine initial parameter. -/
private theorem endpoint_terminal :
    1 - bottomComparison.interval.upper = JacobianContraction.topComparison.interval.lower := by
  have bottom := Grid.segment_unit (coordinates 0) (coordinates 1) (⟨0, 0⟩ : Canonical) ⟨1, 0⟩
  have previous := Grid.segment_unit (JacobianContraction.coordinates 0) (JacobianContraction.coordinates 1)
    (⟨1, 1⟩ : Canonical) ⟨0, 1⟩
  change bottomEdge.start = 0 ∧ bottomEdge.stop = 1 at bottom
  change JacobianContraction.topEdge.start = 0 ∧ JacobianContraction.topEdge.stop = 1 at previous
  rewrite [bottomComparison.stop_eq.trans bottom.2, JacobianContraction.topComparison.start_eq.trans previous.1]
  decide

/-- Actual point and vector incidence derives both reflected corner readings through the original denominator ratio. -/
private theorem endpoint_readings :
    bottomComparison.traversal.turn = JacobianContraction.topComparison.traversal.turn.inverse ∧
      bottomEdge.doubledWinding = -JacobianContraction.topEdge.doubledWinding := by
  have domain (time : Rational) (inside : bottomComparison.interval.Contains time) : 0 ≤ time ∧ time ≤ 1 := by
    have unit := Grid.segment_unit (coordinates 0) (coordinates 1) (⟨0, 0⟩ : Canonical) ⟨1, 0⟩
    change bottomEdge.start = 0 ∧ bottomEdge.stop = 1 at unit
    exact ⟨unit.1 ▸ (bottomComparison.start_eq ▸ inside.1), unit.2 ▸ (bottomComparison.stop_eq ▸ inside.2)⟩
  apply Grid.Jacobian.endpoint_readings expressions (⟨0, 0⟩ : Canonical) ⟨0, 0⟩ ⟨1, 0⟩
    (⟨1, 0⟩ : Point Rational) JacobianContraction.direction JacobianContraction.parameters
    JacobianContraction.result rfl rfl JacobianContraction.parameterSource JacobianContraction.realization
    JacobianContraction.source JacobianContraction.coordinates rfl points vectors result rfl source coordinates rfl
    JacobianContraction.topComparison bottomComparison 1 (fun time => ⟨time, 1⟩) (fun time => ⟨time, 0⟩)
    endpoint_initial endpoint_terminal (fun time _inside => previous_value time)
    (fun time _inside => bottom_value time)
  · intro time _inside
    exact Contraction.defined (⟨0, 0⟩ : Canonical) ⟨1, 0⟩ ⟨1, 0⟩ ⟨time, 0⟩
  · intro time _inside
    exact Contraction.rays_defined (⟨1, 0⟩ : Point Rational) ⟨0, 2⟩ ⟨time, 0⟩
  · intro time _inside
    rewrite [points_value, previous_point]
    rfl
  · intro time _inside
    exact (Contraction.rays_eval (⟨1, 0⟩ : Point Rational) ⟨0, 2⟩ (⟨time, 0⟩ : Point Rational)).trans (by
      apply Point.ext
      · change ((1 : Rational) - 0) * 1 + 0 * 0 = 1; decide
      · change ((1 : Rational) - 0) * 0 + 0 * 2 = 0; decide)
  · intro time inside
    rewrite [points_value]
    exact map_defined (⟨time, 0⟩ : Canonical)
      ⟨(domain time inside).1, (domain time inside).2, (by decide : (0 : Rational) ≤ 0),
        (by decide : (0 : Rational) ≤ 2)⟩

/-- True original chart geometry derives inverse FULL turns for the SAME saved side and corner endpoint scans. -/
theorem endpoint_turn : bottomComparison.traversal.turn = JacobianContraction.topComparison.traversal.turn.inverse :=
  endpoint_readings.1

/-- The SAME two actual endpoint owners retain opposite raw readings with their original factor-four and cut phases. -/
theorem endpoint_raw : bottomEdge.doubledWinding = -JacobianContraction.topEdge.doubledWinding :=
  endpoint_readings.2

/-- The original upper endpoint connector is restricted once in its true descending radial orientation. -/
private def topEdge := Grid.segment (coordinates 0) (coordinates 1) ⟨1, 1⟩ ⟨0, 1⟩

/-- The independent base-frame path retains its actual increasing parameter before reversal. -/
private def baseEdge := Grid.segment (coordinates 0) (coordinates 1) ⟨0, 0⟩ ⟨0, 1⟩

/-- Each supplied original unit restriction has its genuine proper interval. -/
private theorem segment_proper (first last : Canonical) :
    (Grid.segment (coordinates 0) (coordinates 1) first last).start <
      (Grid.segment (coordinates 0) (coordinates 1) first last).stop := by
  have actual := Grid.segment_unit (coordinates 0) (coordinates 1) first last
  rewrite [actual.1, actual.2]
  decide

/-- The upper independent endpoint scan keeps its SAME actual descending radial polynomial restriction. -/
private def topComparison := Comparison.scan topEdge (by decide : (0 : Rational) < 1)
  (segment_proper ⟨1, 1⟩ ⟨0, 1⟩)
  (Grid.segment_clearance (coordinates 0) (coordinates 1) Box.unit ⟨1, 1⟩ ⟨0, 1⟩ topEdge rfl
    (segment_proper ⟨1, 1⟩ ⟨0, 1⟩) (by decide) (by decide) floor floor_positive field_floor)

/-- The independently scanned base-frame path retains its SAME actual edge, clearance and normalization caches. -/
private def baseComparison := Comparison.scan baseEdge (by decide : (0 : Rational) < 1)
  (segment_proper ⟨0, 0⟩ ⟨0, 1⟩)
  (Grid.segment_clearance (coordinates 0) (coordinates 1) Box.unit ⟨0, 0⟩ ⟨0, 1⟩ baseEdge rfl
    (segment_proper ⟨0, 0⟩ ⟨0, 1⟩) (by decide) (by decide) floor floor_positive field_floor)

/-- The descending base-frame traversal adopts the SAME independently retained whole base comparison. -/
private def baseBackward := Reversal.ofComparison baseComparison

/-- The SAME saved Jacobian grid retains one actual original recursive side decomposition. -/
private def sideDecomposition := PreparedBoxPartitions.decomposeSides prepared.1.actualDepth

/-- Its four actual ordered leaf-code words are computed once from that SAME retained decomposition. -/
private def sideCodes := Grid.sideIndices prepared.1 sideDecomposition

/-- Every saved code word reads the actual boundary occurrences of its SAME original preparation. -/
private theorem side_codes (side : Fin 4) : sideCodes side = Grid.boundaryIndices prepared.1 side :=
  Grid.sideIndices_original prepared.1 sideDecomposition rfl side

/-- Original checked incidence selects the SAME four retained ordered boundary occurrence words once. -/
private def boundarySlots := Grid.boundarySlots prepared.1 filled.realization.mesh filled.realization.incidence
  ⟨by decide, by decide⟩ prepared.property sideCodes side_codes

/-- The saved first connector has its genuine all-time lower-side polynomial image reading. -/
private theorem bottom_boundary_value (time : Rational) : Path.value bottomEdge (1 : Rational) time =
    let point := Affine.line (Corners.sideStart Box.unit 0)
      (Corners.sideFinish Box.unit 0 - Corners.sideStart Box.unit 0) time
    let actual := Grid.image (coordinates 0) (coordinates 1) point
    (⟨actual.x, actual.y⟩ : Pair Rational 1) :=
  Grid.segment_value (coordinates 0) (coordinates 1) ⟨0, 0⟩ ⟨1, 0⟩ time

/-- The SAME saved terminal side has its genuine all-time right-side polynomial image reading. -/
private theorem right_boundary_value (time : Rational) : Path.value terminalEdge (1 : Rational) time =
    let point := Affine.line (Corners.sideStart Box.unit 1)
      (Corners.sideFinish Box.unit 1 - Corners.sideStart Box.unit 1) time
    let actual := Grid.image (coordinates 0) (coordinates 1) point
    (⟨actual.x, actual.y⟩ : Pair Rational 1) :=
  Grid.segment_value (coordinates 0) (coordinates 1) ⟨1, 0⟩ ⟨1, 1⟩ time

/-- The saved upper connector retains its actual all-time top-side orientation and polynomial image. -/
private theorem top_boundary_value (time : Rational) : Path.value topEdge (1 : Rational) time =
    let point := Affine.line (Corners.sideStart Box.unit 2)
      (Corners.sideFinish Box.unit 2 - Corners.sideStart Box.unit 2) time
    let actual := Grid.image (coordinates 0) (coordinates 1) point
    (⟨actual.x, actual.y⟩ : Pair Rational 1) :=
  Grid.segment_value (coordinates 0) (coordinates 1) ⟨1, 1⟩ ⟨0, 1⟩ time

/-- The same reversed base owner preserves its true descending parameter and the original left-side image. -/
private theorem base_reverse_value (time : Rational) : Path.value baseEdge.reverse (1 : Rational) time =
    let point := Affine.line (Corners.sideStart Box.unit 3)
      (Corners.sideFinish Box.unit 3 - Corners.sideStart Box.unit 3) (1 - time)
    let actual := Grid.image (coordinates 0) (coordinates 1) point
    (⟨actual.x, actual.y⟩ : Pair Rational 1) := by
  have actual := Grid.segment_value (coordinates 0) (coordinates 1) (⟨0, 0⟩ : Canonical) ⟨0, 1⟩ time
  have reversed : Affine.line (⟨0, 0⟩ : Canonical) (⟨0, 1⟩ - ⟨0, 0⟩) time =
      Affine.line (Corners.sideStart Box.unit 3)
        (Corners.sideFinish Box.unit 3 - Corners.sideStart Box.unit 3) (1 - time) := by
    change Affine.line (⟨0, 0⟩ : Canonical) (⟨0, 1⟩ - ⟨0, 0⟩) time =
      Affine.line (⟨0, 1⟩ : Canonical) (⟨0, 0⟩ - ⟨0, 1⟩) (1 - time)
    apply Canonical.ext
    all_goals
      dsimp only [Affine.line]
      simp only [add_re, add_im, sub_re, sub_im, mul_re, mul_im, ofCoordinate_re, ofCoordinate_im]
      ring1
  exact actual.trans (congrArg (fun point : Canonical =>
    (⟨(Grid.image (coordinates 0) (coordinates 1) point).x,
      (Grid.image (coordinates 0) (coordinates 1) point).y⟩ : Pair Rational 1)) reversed)

/-- The genuine contracted Jacobian grid derives the FULL physical connector relation against its SAME base scan.

All four original whole-side comparisons, the cached raw reversal and
actual ordered leaf incidence remain distinct supplied owners. Whole-box
Jacobian and denominator floors construct the missing side clearances;
no winding, reference turn or balance is assumed.
-/
theorem connector_turn : Lifted.compose bottomComparison.traversal.turn
    (Lifted.compose terminalComparison.traversal.turn topComparison.traversal.turn) =
      baseComparison.traversal.turn :=
  Grid.Filled.connector_turn filled ⟨by decide, by decide⟩ prepared.property sideDecomposition rfl sideCodes rfl
    boundarySlots
    (Grid.boundarySlots_retained prepared.1 filled.realization.mesh filled.realization.incidence
      ⟨by decide, by decide⟩ prepared.property sideCodes side_codes)
    bottomComparison terminalComparison topComparison baseComparison baseBackward
    (Grid.segment_unit (coordinates 0) (coordinates 1) ⟨0, 0⟩ ⟨1, 0⟩)
    (Grid.segment_unit (coordinates 0) (coordinates 1) ⟨1, 0⟩ ⟨1, 1⟩)
    (Grid.segment_unit (coordinates 0) (coordinates 1) ⟨1, 1⟩ ⟨0, 1⟩)
    (Grid.segment_unit (coordinates 0) (coordinates 1) ⟨0, 0⟩ ⟨0, 1⟩)
    bottom_boundary_value right_boundary_value top_boundary_value base_reverse_value rfl

/-- The SAME independently scanned physical corner inherits its complete actual endpoint-connector identity. -/
theorem physical_connector_turn : Lifted.compose bottomComparison.traversal.turn
    (Lifted.compose physicalComparison.traversal.turn topComparison.traversal.turn) =
      baseComparison.traversal.turn := by
  have actual := connector_turn
  rewrite [physical_turn] at actual
  exact actual

end Corner

namespace Successor

/-- Retain the actual ordered displacement of the SAME original successor source side once. -/
private def vector := Point.Vector.displacement ((sourcePoints 0).get 1) ((sourcePoints 1).get 1)

/-- The original successor source endpoints give their actual vertical side displacement. -/
private theorem vector_value : vector = (⟨0, 2⟩ : Point Rational) := by
  apply Point.ext <;> decide

/-- Apply the SAME retained original Jacobian to that actual cached successor vector once. -/
private def direction := expressions.tangent vector

/-- The successor contracts its SAME source endpoints within the original covered box. -/
private def parameters := Contraction.map (⟨0, 0⟩ : Canonical) ⟨1, 0⟩ ⟨1, 2⟩

/-- Both actual successor parameter endpoints read their original physical side source owners. -/
private theorem parameters_original : parameters = Contraction.map (⟨0, 0⟩ : Canonical)
    ⟨((sourcePoints 0).get 1).x, ((sourcePoints 0).get 1).y⟩
    ⟨((sourcePoints 1).get 1).x, ((sourcePoints 1).get 1).y⟩ := by
  apply congrArg₂ (Contraction.map (⟨0, 0⟩ : Canonical))
  all_goals apply Canonical.ext <;> decide

/-- Retain the actual original clearing source before composing the successor field. -/
private def parameterSource := Source.ofCoordinates (Point.environment parameters)

/-- Construct the actual successor tangent field once from its retained maps. -/
private def result := direction.compose parameters

/-- The same original composition realization retains its literal supplied maps and field result. -/
private def realization : MapRealization direction parameters parameterSource result :=
  .ofOriginal direction parameters parameterSource result rfl

/-- Cache the successor field's actual unreduced denominator and cross-coordinate numerators once. -/
private def source := Source.ofCoordinates (Point.environment result)

/-- The SAME actual shared denominator square clears both successor coordinate tables once. -/
private def coordinates := source.squareCoordinates

/-- Both successor tangent denominators retain the SAME original Jacobian entry products. -/
private theorem direction_denominator (point : Point Rational) :
    direction.x.denominator.eval (Point.environment point) = (1 + point.x) ^ 4 ∧
      direction.y.denominator.eval (Point.environment point) = 1 := by
  have current := expressions.tangent_denominators vector point
  have previous := expressions.tangent_denominators (⟨1, 0⟩ : Point Rational) point
  have original := JacobianContraction.direction_denominator point
  exact ⟨current.1.trans (previous.1.symm.trans original.1),
    current.2.trans (previous.2.symm.trans original.2)⟩

/-- The successor retains its actual unreduced fourth-power denominator over the original radial source. -/
private theorem denominator_value (point : Canonical) :
    source.denominator.eval (Point.environment (⟨point.re, point.im⟩ : Point Rational)) =
      (1 + (Contraction.point ⟨0, 0⟩ ⟨1, 0⟩ ⟨1, 2⟩ point).re) ^ 4 := by
  let input : Point Rational := ⟨point.re, point.im⟩
  have units := Contraction.denominator (⟨0, 0⟩ : Canonical) ⟨1, 0⟩ ⟨1, 2⟩ input
  have first := compose_denominator_of_unit_coordinates direction.x (Point.environment parameters)
    (Point.environment input) units
  have second := compose_denominator_of_unit_coordinates direction.y (Point.environment parameters)
    (Point.environment input) units
  have firstReading := Sparse.eval_congr direction.x.denominator _ _ (fun axis =>
    (parameters.coordinate_eval input axis).symm)
  have secondReading := Sparse.eval_congr direction.y.denominator _ _ (fun axis =>
    (parameters.coordinate_eval input axis).symm)
  rewrite [source.denominator_eq, Sparse.eval_mul, Point.environment_zero, Point.environment_one]
  change (direction.x.compose (Point.environment parameters)).denominator.eval (Point.environment input) *
    (direction.y.compose (Point.environment parameters)).denominator.eval (Point.environment input) = _
  rewrite [first, second, firstReading, secondReading,
    (direction_denominator (parameters.eval input)).1, (direction_denominator (parameters.eval input)).2]
  have parameterReading := Contraction.eval (⟨0, 0⟩ : Canonical) ⟨1, 0⟩ ⟨1, 2⟩ point
  change parameters.eval input = _ at parameterReading
  rewrite [parameterReading]
  exact Fraction.Field.mul_one_direct _

/-- The SAME successor field has a genuine whole-unit raw denominator-square floor. -/
private theorem denominator_lower (point : Canonical) (unit : Box.unit.Contains point) :
    (1 : Rational) ≤
      source.denominator.eval (Point.environment (⟨point.re, point.im⟩ : Point Rational)) ^ 2 := by
  have inside := Contraction.inside box (⟨0, 0⟩ : Canonical) ⟨1, 0⟩ ⟨1, 2⟩
    (by decide) (by decide) (by decide) point unit
  have linear := (linear_bounds _ inside).1
  have fourth : (1 : Rational) ≤ (1 + (Contraction.point ⟨0, 0⟩ ⟨1, 0⟩ ⟨1, 2⟩ point).re) ^ 4 :=
    (show (1 : Rational) = 1 ^ 4 by decide).trans_le (Arithmetic.pow_le_pow_direct (by decide) linear 4)
  rewrite [denominator_value]
  exact (show (1 : Rational) = 1 ^ 2 by decide).trans_le
    (Arithmetic.pow_le_pow_direct (by decide) fourth 2)

/-- Compute the successor horizontal coefficient bound once on its SAME stored coordinate table. -/
private def horizontalBounds := Sparse.Bounds.bounds (coordinates 0) Box.unit.normSqBound

/-- Compute the successor vertical coefficient bound once on its SAME stored coordinate table. -/
private def verticalBounds := Sparse.Bounds.bounds (coordinates 1) Box.unit.normSqBound

/-- Genuine original covered Jacobian bounds prepare the SAME successor grid once. -/
private def prepared := Grid.Jacobian.prepare expressions box (⟨0, 0⟩ : Canonical) ⟨1, 0⟩ ⟨1, 2⟩
  vector (by decide) (by decide) (by decide) direction parameters result rfl rfl
  parameterSource realization source coordinates rfl horizontalBounds verticalBounds rfl rfl
  1 (1 / 16) 1 2 (by decide) (by decide) (by decide) (by decide)
  (by rewrite [vector_value]; decide) bounds denominator_lower

/-- The original same successor grid retains its actual checked incidence and independent leaf scans once. -/
private def filled := Grid.fill prepared.1 (show Box.unit.Proper from ⟨by decide, by decide⟩)

/-- True original Jacobian and denominator data bound the SAME whole successor polynomial field. -/
private theorem field_floor (point : Canonical) (inside : Box.unit.Contains point) :
    (1 / 32 : Rational) ≤ (Grid.image (coordinates 0) (coordinates 1) point).x ^ 2 +
      (Grid.image (coordinates 0) (coordinates 1) point).y ^ 2 := by
  have actual := Grid.Jacobian.image_floor expressions box (⟨0, 0⟩ : Canonical) ⟨1, 0⟩ ⟨1, 2⟩ vector
    (by decide) (by decide) (by decide) direction parameters result rfl rfl
    parameterSource realization source coordinates rfl 1 (1 / 16) 1 2 (by decide) (by decide) (by decide)
    (by decide) (by rewrite [vector_value]; decide) bounds denominator_lower point inside
  exact (show (1 / 32 : Rational) = 1 ^ 2 * ((1 / 16) * 1 / 2) by
    change ((1 : Nat) : Rational) / ((32 : Nat) : Rational) =
      ((1 : Nat) : Rational) ^ 2 * ((((1 : Nat) : Rational) / ((16 : Nat) : Rational)) *
        ((1 : Nat) : Rational) / ((2 : Nat) : Rational))
    rewrite [natCast_eq_fromInt 1, natCast_eq_fromInt 32, natCast_eq_fromInt 16, natCast_eq_fromInt 2]
    decide).trans_le actual

/-- Restrict the SAME successor lower endpoint field once in its actual positive radial orientation. -/
private def bottomEdge := Grid.segment (coordinates 0) (coordinates 1) ⟨0, 0⟩ ⟨1, 0⟩

/-- The actual retained successor endpoint restriction has its genuine original proper unit interval. -/
private theorem bottom_proper : bottomEdge.start < bottomEdge.stop := by
  have unit := Grid.segment_unit (coordinates 0) (coordinates 1) (⟨0, 0⟩ : Canonical) ⟨1, 0⟩
  change bottomEdge.start = 0 ∧ bottomEdge.stop = 1 at unit
  rewrite [unit.1, unit.2]
  decide

/-- The actual successor endpoint has its independent original scan with inherited whole-box clearance. -/
private def bottomComparison := Comparison.scan bottomEdge (by decide : (0 : Rational) < 1) bottom_proper
  (Grid.segment_clearance (coordinates 0) (coordinates 1) Box.unit ⟨0, 0⟩ ⟨1, 0⟩ bottomEdge rfl
    bottom_proper (by decide) (by decide) (1 / 32) JacobianContraction.floor_positive field_floor)

/-- The successor's actual first parameter gives the SAME radial source vertex as the preceding corner. -/
private theorem point_value (time : Rational) :
    Contraction.point (⟨0, 0⟩ : Canonical) ⟨1, 0⟩ ⟨1, 2⟩ ⟨time, 0⟩ = ⟨time, 0⟩ := by
  rewrite [Contraction.point_start]
  apply Canonical.ext
  all_goals
    dsimp only [Affine.line]
    simp only [add_re, add_im, sub_re, sub_im, mul_re, mul_im, ofCoordinate_re, ofCoordinate_im]
    ring1

/-- The two actual unreduced fields agree at the shared radial endpoint from their SAME original chart data. -/
private theorem endpoint_image (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Grid.image (coordinates 0) (coordinates 1) ⟨time, 0⟩ =
      Grid.image (Corner.coordinates 0) (Corner.coordinates 1) ⟨time, 1⟩ := by
  have defined := map_defined (⟨time, 0⟩ : Canonical)
    ⟨lower, upper, (by decide : (0 : Rational) ≤ 0), (by decide : (0 : Rational) ≤ 2)⟩
  have cornerDefined : map.Defined (Corner.points.eval ⟨time, 1⟩) := by
    rewrite [Corner.points_value]
    exact defined
  have pointReading : Corner.points.eval (⟨time, 1⟩ : Point Rational) =
      ⟨(Contraction.point ⟨0, 0⟩ ⟨1, 0⟩ ⟨1, 2⟩ ⟨time, 0⟩).re,
        (Contraction.point ⟨0, 0⟩ ⟨1, 0⟩ ⟨1, 2⟩ ⟨time, 0⟩).im⟩ := by
    rewrite [Corner.points_value, point_value]
    rfl
  have rayReading : Corner.vectors.eval (⟨time, 1⟩ : Point Rational) = vector := by
    rewrite [vector_value]
    exact (Contraction.rays_eval (⟨1, 0⟩ : Point Rational) ⟨0, 2⟩ (⟨time, 1⟩ : Point Rational)).trans (by
      apply Point.ext
      · change ((1 : Rational) - 1) * 1 + 1 * 0 = 0
        decide
      · change ((1 : Rational) - 1) * 0 + 1 * 2 = 2
        decide)
  have paired := Grid.Jacobian.endpoint_image expressions (⟨0, 0⟩ : Canonical) ⟨1, 0⟩ ⟨1, 2⟩ vector
    direction parameters result rfl rfl parameterSource realization source coordinates rfl
    Corner.points Corner.vectors Corner.result rfl Corner.source Corner.coordinates rfl
    ⟨time, 0⟩ ⟨time, 1⟩ (Contraction.defined (⟨0, 0⟩ : Canonical) ⟨1, 0⟩ ⟨1, 0⟩ ⟨time, 1⟩)
    (Contraction.rays_defined (⟨1, 0⟩ : Point Rational) ⟨0, 2⟩ ⟨time, 1⟩) pointReading rayReading cornerDefined
  have positive := (by decide : (0 : Rational) < 1).trans_le
    (Corner.denominator_lower ⟨time, 1⟩
      ⟨lower, upper, (by decide : (0 : Rational) ≤ 1), (by decide : (1 : Rational) ≤ 1)⟩)
  rewrite [Corner.denominator_value] at positive
  have ratio : ((1 + time) ^ 4) ^ 2 / ((1 + time) ^ 4) ^ 2 = (1 : Rational) :=
    (Fraction.Field.div_eq_mul_inv_direct _ _).trans (Fraction.Field.mul_inv_cancel _ positive.ne')
  have actual := paired.2
  rewrite [Corner.denominator_value, denominator_value, point_value, ratio, Point.Vector.scale_one] at actual
  exact actual.symm

/-- The actual stored successor lower edge retains its SAME whole-field reading. -/
private theorem bottom_value (time : Rational) : Path.value bottomEdge (1 : Rational) time =
    ⟨(Grid.image (coordinates 0) (coordinates 1) ⟨time, 0⟩).x,
      (Grid.image (coordinates 0) (coordinates 1) ⟨time, 0⟩).y⟩ := by
  have actual := Grid.segment_value (coordinates 0) (coordinates 1) (⟨0, 0⟩ : Canonical) ⟨1, 0⟩ time
  have parameter : Affine.line (⟨0, 0⟩ : Canonical) (⟨1, 0⟩ - ⟨0, 0⟩) time = ⟨time, 0⟩ := by
    apply Canonical.ext
    all_goals
      dsimp only [Affine.line]
      simp only [add_re, add_im, sub_re, sub_im, mul_re, mul_im, ofCoordinate_re, ofCoordinate_im]
      ring1
  rewrite [parameter] at actual
  exact actual

/-- The SAME independently stored preceding corner top edge retains its true reflected radial field. -/
private theorem previous_value (time : Rational) : Path.value Corner.topEdge (1 : Rational) (1 - time) =
    ⟨(Grid.image (Corner.coordinates 0) (Corner.coordinates 1) ⟨time, 1⟩).x,
      (Grid.image (Corner.coordinates 0) (Corner.coordinates 1) ⟨time, 1⟩).y⟩ := by
  have actual := Grid.segment_value (Corner.coordinates 0) (Corner.coordinates 1)
    (⟨1, 1⟩ : Canonical) ⟨0, 1⟩ (1 - time)
  have parameter : Affine.line (⟨1, 1⟩ : Canonical) (⟨0, 1⟩ - ⟨1, 1⟩) (1 - time) = ⟨time, 1⟩ := by
    apply Canonical.ext
    all_goals
      dsimp only [Affine.line]
      simp only [add_re, add_im, sub_re, sub_im, mul_re, mul_im, ofCoordinate_re, ofCoordinate_im]
      ring1
  rewrite [parameter] at actual
  exact actual

/-- Actual original endpoint geometry gives reflected positive values on the two SAME independent scans. -/
private theorem endpoint_reading (time : Rational) (inside : bottomComparison.interval.Contains time) :
    Path.value bottomEdge (1 : Rational) time = Pair.scale 1 (Path.value Corner.topEdge (1 : Rational) (1 - time)) := by
  have unit := Grid.segment_unit (coordinates 0) (coordinates 1) (⟨0, 0⟩ : Canonical) ⟨1, 0⟩
  change bottomEdge.start = 0 ∧ bottomEdge.stop = 1 at unit
  have lower : 0 ≤ time := unit.1 ▸ (bottomComparison.start_eq ▸ inside.1)
  have upper : time ≤ 1 := unit.2 ▸ (bottomComparison.stop_eq ▸ inside.2)
  exact (bottom_value time).trans
    ((congrArg (fun point : Point Rational => (⟨point.x, point.y⟩ : Pair Rational 1))
      (endpoint_image time lower upper)).trans ((previous_value time).symm.trans (Pair.scale_one _).symm))

/-- The actual reflected first endpoint retains the original preceding corner scan's last parameter. -/
private theorem endpoint_initial : 1 - bottomComparison.interval.lower = Corner.topComparison.interval.upper := by
  have bottom := Grid.segment_unit (coordinates 0) (coordinates 1) (⟨0, 0⟩ : Canonical) ⟨1, 0⟩
  have previous := Grid.segment_unit (Corner.coordinates 0) (Corner.coordinates 1) (⟨1, 1⟩ : Canonical) ⟨0, 1⟩
  change bottomEdge.start = 0 ∧ bottomEdge.stop = 1 at bottom
  change Corner.topEdge.start = 0 ∧ Corner.topEdge.stop = 1 at previous
  rewrite [bottomComparison.start_eq.trans bottom.1, Corner.topComparison.stop_eq.trans previous.2]
  decide

/-- The actual reflected last endpoint retains the original preceding corner scan's first parameter. -/
private theorem endpoint_terminal : 1 - bottomComparison.interval.upper = Corner.topComparison.interval.lower := by
  have bottom := Grid.segment_unit (coordinates 0) (coordinates 1) (⟨0, 0⟩ : Canonical) ⟨1, 0⟩
  have previous := Grid.segment_unit (Corner.coordinates 0) (Corner.coordinates 1) (⟨1, 1⟩ : Canonical) ⟨0, 1⟩
  change bottomEdge.start = 0 ∧ bottomEdge.stop = 1 at bottom
  change Corner.topEdge.start = 0 ∧ Corner.topEdge.stop = 1 at previous
  rewrite [bottomComparison.stop_eq.trans bottom.2, Corner.topComparison.start_eq.trans previous.1]
  decide

/-- Genuine successor incidence derives both reflected scan readings through the original denominator ratio. -/
private theorem endpoint_readings : Corner.topComparison.traversal.turn = bottomComparison.traversal.turn.inverse ∧
    Corner.topEdge.doubledWinding = -bottomEdge.doubledWinding := by
  have bottomUnit := Grid.segment_unit (coordinates 0) (coordinates 1) (⟨0, 0⟩ : Canonical) ⟨1, 0⟩
  have topUnit := Grid.segment_unit (Corner.coordinates 0) (Corner.coordinates 1) (⟨1, 1⟩ : Canonical) ⟨0, 1⟩
  change bottomEdge.start = 0 ∧ bottomEdge.stop = 1 at bottomUnit
  change Corner.topEdge.start = 0 ∧ Corner.topEdge.stop = 1 at topUnit
  have initial : 1 - Corner.topComparison.interval.lower = bottomComparison.interval.upper := by
    rewrite [Corner.topComparison.start_eq.trans topUnit.1, bottomComparison.stop_eq.trans bottomUnit.2]
    decide
  have terminal : 1 - Corner.topComparison.interval.upper = bottomComparison.interval.lower := by
    rewrite [Corner.topComparison.stop_eq.trans topUnit.2, bottomComparison.start_eq.trans bottomUnit.1]
    decide
  have domain (time : Rational) (inside : Corner.topComparison.interval.Contains time) :
      0 ≤ 1 - time ∧ 1 - time ≤ 1 := by
    have lower : 0 ≤ time := topUnit.1 ▸ (Corner.topComparison.start_eq ▸ inside.1)
    have upper : time ≤ 1 := topUnit.2 ▸ (Corner.topComparison.stop_eq ▸ inside.2)
    refine ⟨Boundary.sub_nonnegative_iff.mpr upper, Arithmetic.sub_le_iff_le_add_direct.mpr ?_⟩
    exact (Arithmetic.add_le_add_direct (Basic.le_refl (1 : Rational)) lower).trans_eq (by ring1)
  apply Grid.Jacobian.endpoint_readings expressions (⟨0, 0⟩ : Canonical) ⟨1, 0⟩ ⟨1, 2⟩ vector
    direction parameters result rfl rfl parameterSource realization source coordinates rfl
    Corner.points Corner.vectors Corner.result rfl Corner.source Corner.coordinates rfl
    bottomComparison Corner.topComparison 1 (fun time => ⟨1 - time, 0⟩) (fun time => ⟨1 - time, 1⟩)
    initial terminal (fun time _inside => bottom_value (1 - time))
    (fun time _inside => by
      have actual := previous_value (1 - time)
      rewrite [show (1 : Rational) - (1 - time) = time by ring1] at actual
      exact actual)
  · intro time _inside
    exact Contraction.defined (⟨0, 0⟩ : Canonical) ⟨1, 0⟩ ⟨1, 0⟩ ⟨1 - time, 1⟩
  · intro time _inside
    exact Contraction.rays_defined (⟨1, 0⟩ : Point Rational) ⟨0, 2⟩ ⟨1 - time, 1⟩
  · intro time _inside
    rewrite [Corner.points_value, point_value]
    rfl
  · intro time _inside
    rewrite [vector_value]
    exact (Contraction.rays_eval (⟨1, 0⟩ : Point Rational) ⟨0, 2⟩
      (⟨1 - time, 1⟩ : Point Rational)).trans (by
      apply Point.ext
      · change ((1 : Rational) - 1) * 1 + 1 * 0 = 0; decide
      · change ((1 : Rational) - 1) * 0 + 1 * 2 = 2; decide)
  · intro time inside
    rewrite [Corner.points_value]
    exact map_defined (⟨1 - time, 0⟩ : Canonical)
      ⟨(domain time inside).1, (domain time inside).2, (by decide : (0 : Rational) ≤ 0),
        (by decide : (0 : Rational) ≤ 2)⟩

/-- Genuine chart data derive inverse FULL turns of the SAME saved successor and corner endpoint scans. -/
theorem endpoint_turn : bottomComparison.traversal.turn = Corner.topComparison.traversal.turn.inverse :=
  ((congrArg Lifted.inverse endpoint_readings.1).trans
    (Lifted.inverse_inverse bottomComparison.traversal.turn)).symm

/-- The SAME actual two endpoint owners retain their opposite original raw4 readings and swapped cut phases. -/
theorem endpoint_raw : bottomEdge.doubledWinding = -Corner.topEdge.doubledWinding :=
  ((congrArg Int.neg endpoint_readings.2).trans (Int.neg_neg bottomEdge.doubledWinding)).symm

/-- Both genuine radial endpoint pairings place the actual physical corner against its SAME scanned base reference.

The full turns of the original preceding side, physical corner and
successor side remain retained. The reference corner is the actual
nonconstant constant-base-Jacobian ray path; its turn is not assumed zero.
-/
theorem paired_corner_turn : Lifted.compose JacobianContraction.topComparison.traversal.turn.inverse
    (Lifted.compose Corner.physicalComparison.traversal.turn bottomComparison.traversal.turn.inverse) =
      Corner.baseComparison.traversal.turn := by
  have topReading := (congrArg Lifted.inverse endpoint_turn).trans
    (Lifted.inverse_inverse Corner.topComparison.traversal.turn)
  have actual := Corner.physical_connector_turn
  rewrite [Corner.endpoint_turn, ← topReading] at actual
  exact actual

/-- The actual ordered side/corner word retains the two independent original grid occurrences. -/
private def bankWord : List Bool := [false, true]

/-- Read the SAME stored polynomial coordinate bank at either original occurrence. -/
private def bankCoordinates (corner : Bool) :=
  match corner with | false => JacobianContraction.coordinates | true => Corner.coordinates

/-- Read the SAME horizontal bound at each actual original occurrence. -/
private def bankHorizontalBounds (corner : Bool) :=
  match corner with | false => JacobianContraction.horizontalBounds | true => Corner.horizontalBounds

/-- Read the SAME vertical bound at each actual original occurrence. -/
private def bankVerticalBounds (corner : Bool) :=
  match corner with | false => JacobianContraction.verticalBounds | true => Corner.verticalBounds

/-- Read the actual separately proved field floor at either retained original grid. -/
private def bankFloor (corner : Bool) : Rational :=
  match corner with | false => 1 ^ 2 * ((1 / 16) * 1 / 2) | true => Corner.floor

/-- Adopt the SAME original preparations through exact bounded occurrence selection. -/
private def bankPrepared (corner : Bool) : Grid.Prepared Box.unit
    ((bankCoordinates corner) 0) ((bankCoordinates corner) 1)
    (bankHorizontalBounds corner) (bankVerticalBounds corner) (bankFloor corner) :=
  match corner with | false => JacobianContraction.prepared.1 | true => Corner.prepared.1

/-- Read the SAME filled mesh, incidence, paths and independent scans at either original occurrence. -/
private def bankFilling (corner : Bool) : Grid.Filled (bankPrepared corner) :=
  match corner with | false => JacobianContraction.filled | true => Corner.filled

/-- Read the SAME original ordered side decomposition at either retained occurrence. -/
private def bankDecomposition (corner : Bool) :
    PreparedBoxPartitions.SideDecomposition (bankPrepared corner).actualDepth :=
  match corner with | false => JacobianContraction.sideDecomposition | true => Corner.sideDecomposition

/-- Read both actual cached code words with their SAME original prepared-grid bounds. -/
private def bankCodes (corner : Bool) : VectorData (List (Fin (bankPrepared corner).leaves.length)) 4 :=
  match corner with | false => JacobianContraction.sideCodes | true => Corner.sideCodes

/-- Read the actual selected slots with the SAME original filled boundary index. -/
private def bankSlots (corner : Bool) :
    VectorData (List (Fin (bankFilling corner).realization.mesh.triangulation.boundary.length)) 4 :=
  match corner with | false => JacobianContraction.boundarySlots | true => Corner.boundarySlots

/-- Read the actual retained lower connector edge at each original occurrence. -/
private def bankFirstEdge (corner : Bool) :=
  match corner with | false => JacobianContraction.firstEdge | true => Corner.bottomEdge

/-- Read the actual retained physical-side or physical-corner field edge. -/
private def bankPhysicalEdge (corner : Bool) :=
  match corner with | false => JacobianContraction.terminalEdge | true => Corner.terminalEdge

/-- Read the SAME actual descending radial connector edges. -/
private def bankTopEdge (corner : Bool) :=
  match corner with | false => JacobianContraction.topEdge | true => Corner.topEdge

/-- Read the two actual independently scanned base-reference edges. -/
private def bankRawEdge (corner : Bool) :=
  match corner with | false => JacobianContraction.baseEdge | true => Corner.baseEdge

/-- Adopt the SAME lower connector comparisons with their original edge indices. -/
private def bankFirst (corner : Bool) : Comparison (bankFirstEdge corner) (1 : Rational) :=
  match corner with | false => JacobianContraction.firstComparison | true => Corner.bottomComparison

/-- Adopt the SAME independent terminal field comparisons with their original edge indices. -/
private def bankPhysical (corner : Bool) : Comparison (bankPhysicalEdge corner) (1 : Rational) :=
  match corner with | false => JacobianContraction.terminalComparison | true => Corner.terminalComparison

/-- Adopt the SAME actual descending connector comparisons. -/
private def bankTop (corner : Bool) : Comparison (bankTopEdge corner) (1 : Rational) :=
  match corner with | false => JacobianContraction.topComparison | true => Corner.topComparison

/-- Adopt the SAME independently scanned base-reference comparisons. -/
private def bankRaw (corner : Bool) : Comparison (bankRawEdge corner) (1 : Rational) :=
  match corner with | false => JacobianContraction.baseComparison | true => Corner.baseComparison

/-- Read the SAME cached original reversal for each actual base-reference scan. -/
private def bankBackward (corner : Bool) : Reversal (bankRawEdge corner).reverse (1 : Rational) :=
  match corner with | false => JacobianContraction.baseBackward | true => Corner.baseBackward

/-- Both retained preparations have their actual original canonical leaf corners. -/
private theorem bank_canonical (corner : Bool) : Grid.CanonicalVertices (bankPrepared corner) := by
  cases corner
  · exact JacobianContraction.prepared.property
  · exact Corner.prepared.property

/-- Both actual side-code banks retain the original recursive decomposition. -/
private theorem bank_decomposed (corner : Bool) :
    bankDecomposition corner = PreparedBoxPartitions.decomposeSides (bankPrepared corner).actualDepth := by
  cases corner <;> rfl

/-- Both actual code banks retain the SAME original prepared-grid side constructor. -/
private theorem bank_codes (corner : Bool) :
    bankCodes corner = Grid.sideIndices (bankPrepared corner) (bankDecomposition corner) := by
  cases corner <;> rfl

/-- Genuine checked incidence links every actual cached code to its SAME retained bounded boundary slot. -/
private theorem bank_selected (corner : Bool) (side : Fin 4) : List.Forall₂ (fun code boundary =>
    (bankFilling corner).realization.incidence.slot
      (Grid.boundaryCorner (bankPrepared corner) (bankFilling corner).realization.mesh code side) =
        .boundary boundary)
    (bankCodes corner side) (bankSlots corner side) := by
  cases corner
  · exact Grid.boundarySlots_retained JacobianContraction.prepared.1 JacobianContraction.filled.realization.mesh
      JacobianContraction.filled.realization.incidence ⟨by decide, by decide⟩
      JacobianContraction.prepared.property JacobianContraction.sideCodes JacobianContraction.side_codes side
  · exact Grid.boundarySlots_retained Corner.prepared.1 Corner.filled.realization.mesh
      Corner.filled.realization.incidence ⟨by decide, by decide⟩ Corner.prepared.property
      Corner.sideCodes Corner.side_codes side

/-- The SAME real side/corner bank consumes the reusable finite connector constructor.

Both nonconstant polynomial fields retain their original independent
whole-side and leaf scans, signed reference reversals and checked boundary
occurrences. Genuine field readbacks produce the complete finite relation;
no local turn or candidate reference equality is supplied.
-/
private theorem bank_connector_turn :
    Lifted.compose (Lifted.sum (by decide) (fun corner => (bankFirst corner).traversal.turn) bankWord)
      (Lifted.compose (Lifted.sum (by decide) (fun corner => (bankPhysical corner).traversal.turn) bankWord)
        (Lifted.sum (by decide) (fun corner => (bankTop corner).traversal.turn) bankWord)) =
      Lifted.sum (by decide) (fun corner => (bankRaw corner).traversal.turn) bankWord := by
  have firstUnit (corner : Bool) : (bankFirstEdge corner).start = 0 ∧ (bankFirstEdge corner).stop = 1 := by
    cases corner <;> exact Grid.segment_unit _ _ _ _
  have physicalUnit (corner : Bool) :
      (bankPhysicalEdge corner).start = 0 ∧ (bankPhysicalEdge corner).stop = 1 := by
    cases corner <;> exact Grid.segment_unit _ _ _ _
  have topUnit (corner : Bool) : (bankTopEdge corner).start = 0 ∧ (bankTopEdge corner).stop = 1 := by
    cases corner <;> exact Grid.segment_unit _ _ _ _
  have rawUnit (corner : Bool) : (bankRawEdge corner).start = 0 ∧ (bankRawEdge corner).stop = 1 := by
    cases corner <;> exact Grid.segment_unit _ _ _ _
  have firstReading (corner : Bool) (time : Rational) : Path.value (bankFirstEdge corner) (1 : Rational) time =
      let point := Affine.line (Corners.sideStart Box.unit 0)
        (Corners.sideFinish Box.unit 0 - Corners.sideStart Box.unit 0) time
      let actual := Grid.image ((bankCoordinates corner) 0) ((bankCoordinates corner) 1) point
      (⟨actual.x, actual.y⟩ : Pair Rational 1) := by
    cases corner
    · exact JacobianContraction.first_value time
    · exact Corner.bottom_boundary_value time
  have physicalReading (corner : Bool) (time : Rational) :
      Path.value (bankPhysicalEdge corner) (1 : Rational) time =
      let point := Affine.line (Corners.sideStart Box.unit 1)
        (Corners.sideFinish Box.unit 1 - Corners.sideStart Box.unit 1) time
      let actual := Grid.image ((bankCoordinates corner) 0) ((bankCoordinates corner) 1) point
      (⟨actual.x, actual.y⟩ : Pair Rational 1) := by
    cases corner
    · exact JacobianContraction.right_value time
    · exact Corner.right_boundary_value time
  have topReading (corner : Bool) (time : Rational) : Path.value (bankTopEdge corner) (1 : Rational) time =
      let point := Affine.line (Corners.sideStart Box.unit 2)
        (Corners.sideFinish Box.unit 2 - Corners.sideStart Box.unit 2) time
      let actual := Grid.image ((bankCoordinates corner) 0) ((bankCoordinates corner) 1) point
      (⟨actual.x, actual.y⟩ : Pair Rational 1) := by
    cases corner
    · exact JacobianContraction.top_value time
    · exact Corner.top_boundary_value time
  have rawReading (corner : Bool) (time : Rational) : Path.value (bankRawEdge corner).reverse (1 : Rational) time =
      let point := Affine.line (Corners.sideStart Box.unit 3)
        (Corners.sideFinish Box.unit 3 - Corners.sideStart Box.unit 3) (1 - time)
      let actual := Grid.image ((bankCoordinates corner) 0) ((bankCoordinates corner) 1) point
      (⟨actual.x, actual.y⟩ : Pair Rational 1) := by
    cases corner
    · exact JacobianContraction.base_reverse_value time
    · exact Corner.base_reverse_value time
  have reversed (corner : Bool) : bankBackward corner = Reversal.ofComparison (bankRaw corner) := by
    cases corner <;> rfl
  exact Grid.Filled.connector_sum (by decide) bankWord (fun _ => Box.unit)
    (fun corner => (bankCoordinates corner) 0) (fun corner => (bankCoordinates corner) 1)
    bankHorizontalBounds bankVerticalBounds bankFloor bankPrepared bankFilling
    (fun corner => (bankFilling corner).originalComparisons)
    (fun _ => ⟨by decide, by decide⟩) bank_canonical bankDecomposition bank_decomposed bankCodes bank_codes
    bankSlots bank_selected bankFirstEdge bankPhysicalEdge bankTopEdge bankRawEdge
    bankFirst bankPhysical bankTop bankRaw bankBackward firstUnit physicalUnit topUnit rawUnit
    firstReading physicalReading topReading rawReading reversed

/-- The actual joined physical side and corner inherit their SAME ordered nonconstant reference bank.

The genuine endpoint pair cancels the internal radial connector. The
successor endpoint remains explicit, as do the original first connector
and both independently scanned base references. Full winding and signed
raw normalization remain owned by the actual scans.
-/
theorem joined_corner_turn : Lifted.compose JacobianContraction.firstComparison.traversal.turn
    (Lifted.compose JacobianContraction.tangentComparison.traversal.turn
      (Lifted.compose Corner.physicalComparison.traversal.turn bottomComparison.traversal.turn.inverse)) =
      Lifted.compose JacobianContraction.baseComparison.traversal.turn Corner.baseComparison.traversal.turn := by
  have actual := bank_connector_turn
  dsimp only [Lifted.sum, bankWord] at actual
  rewrite [Lifted.compose_zero, Lifted.compose_zero, Lifted.compose_zero, Lifted.compose_zero] at actual
  change Lifted.compose
    (Lifted.compose JacobianContraction.firstComparison.traversal.turn Corner.bottomComparison.traversal.turn)
    (Lifted.compose
      (Lifted.compose JacobianContraction.terminalComparison.traversal.turn Corner.terminalComparison.traversal.turn)
      (Lifted.compose JacobianContraction.topComparison.traversal.turn Corner.topComparison.traversal.turn)) =
    Lifted.compose JacobianContraction.baseComparison.traversal.turn Corner.baseComparison.traversal.turn at actual
  have topReading := (congrArg Lifted.inverse endpoint_turn).trans
    (Lifted.inverse_inverse Corner.topComparison.traversal.turn)
  rewrite [Corner.endpoint_turn, JacobianContraction.physical_turn, Corner.physical_turn, ← topReading] at actual
  have cancel (a b c e f : Lifted (1 : Rational)) :
      Lifted.compose (Lifted.compose a e.inverse) (Lifted.compose (Lifted.compose b c) (Lifted.compose e f)) =
      Lifted.compose a (Lifted.compose b (Lifted.compose c f)) := by
    rewrite [Lifted.compose_assoc a e.inverse _,
      ← Lifted.compose_assoc e.inverse (Lifted.compose b c) _,
      Lifted.compose_comm e.inverse (Lifted.compose b c),
      Lifted.compose_assoc (Lifted.compose b c) e.inverse _,
      ← Lifted.compose_assoc e.inverse e f, Lifted.inverse_compose, Lifted.zero_compose,
      Lifted.compose_assoc b c f]
    rfl
  exact (cancel _ _ _ _ _).symm.trans actual

/-- The actual original successor quotient differential has its true constant physical velocity on the full side. -/
private theorem physical_value (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (sideDifferentials.get 1).tangent time = (⟨0, -2⟩ : Canonical) := by
  apply Canonical.ext
  · have real := side_tangent_real 1 time lower upper
    exact real
  · have actual := congrArg Canonical.im ((sideCurves.get 1).tangent (sideDifferentials.get 1)
      (sideExpressions.get 1) time (side_defined 1 time lower upper))
    have top : (((sideExpressions.get 1).first.get 0).get 1).numerator.terms =
        (Sparse.constant (-2) : Sparse Rational 2).terms := by decide
    have bottom : (((sideExpressions.get 1).first.get 0).get 1).denominator.terms =
        (Sparse.constant 1 : Sparse Rational 2).terms := by decide
    change ((sideDifferentials.get 1).tangent time).im =
      (((sideExpressions.get 1).first.get 0).get 1).eval (Point.environment ⟨time, 0⟩) at actual
    change ((sideDifferentials.get 1).tangent time).im = _
    refine actual.trans ?_
    change _ / _ = (-2 : Rational)
    rewrite [Sparse.eval_eq_of_terms_eq (Point.environment ⟨time, 0⟩) top,
      Sparse.eval_eq_of_terms_eq (Point.environment ⟨time, 0⟩) bottom, Sparse.eval_constant, Sparse.eval_constant]
    decide

/-- The same retained original successor quotient has its genuine constant raw physical denominator. -/
private theorem physical_denominator (time : Rational) :
    (sideCurves.get 1).curve.denominatorAt time = (⟨2, 0⟩ : Canonical) := by
  have first : (sideMaps.get 1).x.denominator.terms = (Sparse.constant 2 : Sparse Rational 2).terms := by decide
  have second : (sideMaps.get 1).y.denominator.terms = (Sparse.constant 1 : Sparse Rational 2).terms := by decide
  rewrite [(sideCurves.get 1).denominator_coordinates,
    Sparse.eval_eq_of_terms_eq (Point.environment ⟨time, 0⟩) first,
    Sparse.eval_eq_of_terms_eq (Point.environment ⟨time, 0⟩) second, Sparse.eval_constant, Sparse.eval_constant]
  decide

/-- Retain the original tangent curve of the SAME supplied physical successor differential once. -/
private def tangentCurve : RationalCurve := (sideDifferentials.get 1).tangentCurve

/-- Materialize the actual acceleration bank once for that SAME retained original tangent curve. -/
private def acceleration : tangentCurve.Differential := RationalCurve.Differential.ofCurve tangentCurve

/-- The actual tangent preparation adopts its SAME original acceleration and physical interval. -/
private def tangentPrepared : Prepared tangentCurve 0 1 := Prepared.ofDifferential acceleration 0 1

/-- The retained successor tangent curve reads its SAME original physical quotient differential. -/
private theorem tangent_point (time : Rational) : tangentCurve.point time = (sideDifferentials.get 1).tangent time :=
  (sideDifferentials.get 1).tangentCurve_point time

/-- The actual tangent denominator uses the square of its SAME original physical quotient denominator. -/
private theorem tangent_denominator (time : Rational) : tangentCurve.denominatorAt time =
    (sideCurves.get 1).curve.denominatorAt time * (sideCurves.get 1).curve.denominatorAt time :=
  (sideDifferentials.get 1).tangentCurve_denominatorAt time

/-- The original actual whole-side domain defines the SAME retained tangent quotient. -/
private theorem tangent_defined (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    tangentCurve.denominatorAt time ≠ 0 :=
  (sideDifferentials.get 1).tangentCurve_defined time
    ((sideCurves.get 1).defined time (side_defined 1 time lower upper))

/-- The retained actual tangent denominator has a genuine positive whole-side quadrance floor. -/
private theorem tangent_denominator_lower (time : Rational) :
    (1 : Rational) ≤ (tangentCurve.denominatorAt time).normSq := by
  rewrite [tangent_denominator, physical_denominator]
  decide

/-- The actual retained physical tangent quadrance has a genuine positive whole-side floor. -/
private theorem tangent_norm_lower (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (1 : Rational) ≤ (tangentCurve.point time).normSq := by
  rewrite [tangent_point, physical_value time lower upper]
  decide

/-- The actual physical tangent interval retains its SAME original prepared-edge endpoints. -/
private def tangentInterval : Interval.Bounds :=
  ⟨tangentPrepared.edge.start, tangentPrepared.edge.stop,
    by rewrite [tangentPrepared.edge_start, tangentPrepared.edge_stop]; decide⟩

/-- True original quotient and tangent floors provide clearance for the SAME retained physical tangent edge. -/
private def tangentClearance : Certificate tangentPrepared.edge.realPart tangentPrepared.edge.imagPart
    tangentInterval := tangentPrepared.clearance tangentInterval 1 1 (by decide) (by decide)
  (fun time inside => by
    change tangentPrepared.edge.start ≤ time ∧ time ≤ tangentPrepared.edge.stop at inside
    rewrite [tangentPrepared.edge_start, tangentPrepared.edge_stop] at inside
    exact tangent_defined time inside.1 inside.2)
  (fun time _inside => tangent_denominator_lower time)
  (fun time inside => by
    change tangentPrepared.edge.start ≤ time ∧ time ≤ tangentPrepared.edge.stop at inside
    rewrite [tangentPrepared.edge_start, tangentPrepared.edge_stop] at inside
    exact tangent_norm_lower time inside.1 inside.2)

/-- Independently scan the SAME retained actual physical successor tangent once with its true whole-side clearance. -/
private def tangentComparison := Comparison.scan tangentPrepared.edge (by decide : (0 : Rational) < 1)
  (by rewrite [tangentPrepared.edge_start, tangentPrepared.edge_stop]; decide) tangentClearance

/-- The original terminal radial parameter reads the SAME actual successor source edge. -/
private theorem terminal_point (time : Rational) :
    Contraction.point (⟨0, 0⟩ : Canonical) ⟨1, 0⟩ ⟨1, 2⟩ ⟨1, time⟩ = ⟨1, 2 * time⟩ := by
  rewrite [Contraction.terminal]
  apply Canonical.ext
  all_goals
    dsimp only [Affine.line]
    simp only [add_re, add_im, sub_re, sub_im, mul_re, mul_im, ofCoordinate_re, ofCoordinate_im]
    ring1

/-- The SAME actual original successor differential reads its true retained Jacobian action. -/
private theorem physical_tangent (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (⟨((sideDifferentials.get 1).tangent time).re,
      ((sideDifferentials.get 1).tangent time).im⟩ : Point Rational) =
      Point.Vector.transform
        (Matrix2.RationalFunctions.eval (Point.environment (⟨1, 2 * time⟩ : Point Rational)) expressions.jacobian)
        vector := by
  rewrite [physical_value time lower upper, vector_value, expressions.jacobian_eq]
  apply Point.ext
  · change (0 : Rational) = ((expressions.first.get 0).get 0).eval (environment ⟨1, 2 * time⟩) * 0 +
      ((expressions.first.get 1).get 0).eval (environment ⟨1, 2 * time⟩) * 2
    rewrite [(jacobian_first ⟨1, 2 * time⟩).1, (jacobian_second ⟨1, 2 * time⟩).1]
    ring1
  · change (-2 : Rational) = ((expressions.first.get 0).get 1).eval (environment ⟨1, 2 * time⟩) * 0 +
      ((expressions.first.get 1).get 1).eval (environment ⟨1, 2 * time⟩) * 2
    rewrite [(jacobian_first ⟨1, 2 * time⟩).2, (jacobian_second ⟨1, 2 * time⟩).2]
    ring1

/-- The SAME original terminal field reads the actual physical successor tangent with its genuine raw clearing. -/
private theorem terminal_tangent (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Grid.image (coordinates 0) (coordinates 1) ⟨1, time⟩ =
      Point.Vector.scale
        (source.denominator.eval (Point.environment (⟨1, time⟩ : Point Rational)) ^ 2)
        ⟨((sideDifferentials.get 1).tangent time).re, ((sideDifferentials.get 1).tangent time).im⟩ := by
  have domain := map_defined (⟨1, 2 * time⟩ : Canonical) (source_inside 1 time lower upper)
  have contractedDomain : map.Defined
      (⟨(Contraction.point ⟨0, 0⟩ ⟨1, 0⟩ ⟨1, 2⟩ ⟨1, time⟩).re,
        (Contraction.point ⟨0, 0⟩ ⟨1, 0⟩ ⟨1, 2⟩ ⟨1, time⟩).im⟩ : Point Rational) := by
    rewrite [terminal_point]
    exact domain
  have actual := Grid.Jacobian.image_value expressions (⟨0, 0⟩ : Canonical) ⟨1, 0⟩ ⟨1, 2⟩ vector
    direction parameters result rfl rfl parameterSource realization source coordinates rfl ⟨1, time⟩ contractedDomain
  rewrite [terminal_point] at actual
  exact actual.trans (congrArg
    (Point.Vector.scale (source.denominator.eval (Point.environment (⟨1, time⟩ : Point Rational)) ^ 2))
    (physical_tangent time lower upper).symm)

/-- The actual original successor field's retained raw denominator square is positive throughout its physical side. -/
private theorem terminal_scale_positive (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    0 < source.denominator.eval (Point.environment (⟨1, time⟩ : Point Rational)) ^ 2 :=
  (by decide : (0 : Rational) < 1).trans_le
    (denominator_lower ⟨1, time⟩
      ⟨(by decide : (0 : Rational) ≤ 1), (by decide : (1 : Rational) ≤ 1), lower, upper⟩)

/-- The actual terminal side is restricted once from the SAME polynomial Jacobian-field tables. -/
private def terminalEdge := Grid.segment (coordinates 0) (coordinates 1) ⟨1, 0⟩ ⟨1, 1⟩

/-- The retained terminal-side affine parameter follows the original positive vertical orientation. -/
private theorem terminal_parameter (time : Rational) :
    Purelib.Geometry.Rational.Affine.line (⟨1, 0⟩ : Canonical) (⟨1, 1⟩ - ⟨1, 0⟩) time = ⟨1, time⟩ := by
  apply Canonical.ext
  all_goals
    dsimp only [Purelib.Geometry.Rational.Affine.line]
    simp only [add_re, add_im, sub_re, sub_im, mul_re, mul_im, ofCoordinate_re, ofCoordinate_im]
    ring1

/-- The actual restricted polynomial side reads the original Jacobian field at its terminal radial parameter. -/
private theorem terminal_value (time : Rational) :
    Path.value terminalEdge (1 : Rational) time =
      ⟨(Grid.image (coordinates 0) (coordinates 1) ⟨1, time⟩).x,
        (Grid.image (coordinates 0) (coordinates 1) ⟨1, time⟩).y⟩ := by
  have actual := Grid.segment_value (coordinates 0) (coordinates 1) (⟨1, 0⟩ : Canonical) ⟨1, 1⟩ time
  rewrite [terminal_parameter] at actual
  exact actual

/-- The SAME terminal polynomial side adopts genuine clearance from its original whole-box Jacobian floor. -/
private def terminalClearance : Certificate terminalEdge.realPart terminalEdge.imagPart
    ⟨terminalEdge.start, terminalEdge.stop, by
      have unit := Grid.segment_unit (coordinates 0) (coordinates 1) (⟨1, 0⟩ : Canonical) ⟨1, 1⟩
      change terminalEdge.start = 0 ∧ terminalEdge.stop = 1 at unit
      rewrite [unit.1, unit.2]
      decide⟩ :=
  Grid.segment_clearance (coordinates 0) (coordinates 1) Box.unit ⟨1, 0⟩ ⟨1, 1⟩ terminalEdge rfl
    (by
      have unit := Grid.segment_unit (coordinates 0) (coordinates 1) (⟨1, 0⟩ : Canonical) ⟨1, 1⟩
      change terminalEdge.start = 0 ∧ terminalEdge.stop = 1 at unit
      rewrite [unit.1, unit.2]
      decide) (by decide) (by decide) (1 / 32) JacobianContraction.floor_positive field_floor

/-- The terminal Jacobian side retains a distinct independent original scan and its own endpoint/cut caches. -/
private def terminalComparison := Comparison.scan terminalEdge (by decide : (0 : Rational) < 1)
  (by
    have unit := Grid.segment_unit (coordinates 0) (coordinates 1) (⟨1, 0⟩ : Canonical) ⟨1, 1⟩
    change terminalEdge.start = 0 ∧ terminalEdge.stop = 1 at unit
    rewrite [unit.1, unit.2]
    decide) terminalClearance

/-- The two distinct actual scans retain the same original unit interval. -/
private theorem comparison_interval : tangentComparison.interval = terminalComparison.interval := by
  have physicalFirst := tangentComparison.start_eq.trans tangentPrepared.edge_start
  have physicalLast := tangentComparison.stop_eq.trans tangentPrepared.edge_stop
  have unit := Grid.segment_unit (coordinates 0) (coordinates 1) (⟨1, 0⟩ : Canonical) ⟨1, 1⟩
  change terminalEdge.start = 0 ∧ terminalEdge.stop = 1 at unit
  exact (Interval.Bounds.mk.injEq _ _ _ _ _ _).mpr
    ⟨physicalFirst.trans (terminalComparison.start_eq.trans unit.1).symm,
      physicalLast.trans (terminalComparison.stop_eq.trans unit.2).symm⟩

/-- The genuine positive ratio relates both original cleared scans throughout their shared physical interval. -/
private theorem comparison_scale (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Path.value terminalEdge (1 : Rational) time =
      Pair.scale
        (source.denominator.eval (Point.environment (⟨1, time⟩ : Point Rational)) ^ 2 /
          (tangentCurve.denominatorAt time).normSq)
        (Path.value tangentPrepared.edge (1 : Rational) time) := by
  have physical := tangentPrepared.value_eq 1 time (tangent_defined time lower upper)
  have retained := tangent_point time
  change Path.value tangentPrepared.edge (1 : Rational) time =
    Pair.scale (tangentCurve.denominatorAt time).normSq
      ⟨(tangentCurve.point time).re,
        (tangentCurve.point time).im⟩ at physical
  rewrite [retained] at physical
  have grid := terminal_tangent time lower upper
  rewrite [terminal_value, grid, physical, Pair.scale_scale,
    Fraction.Field.div_mul_cancel_of_ne _ _
      (((by decide : (0 : Rational) < 1).trans_le (tangent_denominator_lower time)).ne')]
  rfl

/-- The actual ratio of the two retained denominator quadrances is positive on the shared scan interval. -/
private theorem comparison_positive (time : Rational) (inside : tangentComparison.interval.Contains time) :
    0 < source.denominator.eval (Point.environment (⟨1, time⟩ : Point Rational)) ^ 2 /
      (tangentCurve.denominatorAt time).normSq := by
  have lower : 0 ≤ time := tangentPrepared.edge_start ▸ (tangentComparison.start_eq ▸ inside.1)
  have upper : time ≤ 1 := tangentPrepared.edge_stop ▸ (tangentComparison.stop_eq ▸ inside.2)
  exact Field.div_pos_direct (terminal_scale_positive time lower upper)
    ((by decide : (0 : Rational) < 1).trans_le (tangent_denominator_lower time))

/-- The same actual independent scans have their genuine whole-interval positive-scaling relation. -/
private theorem comparison_reading (time : Rational) (inside : tangentComparison.interval.Contains time) :
    Path.value terminalEdge (1 : Rational) time =
      Pair.scale
        (source.denominator.eval (Point.environment (⟨1, time⟩ : Point Rational)) ^ 2 /
          (tangentCurve.denominatorAt time).normSq)
        (Path.value tangentPrepared.edge (1 : Rational) time) := by
  have lower : 0 ≤ time := tangentPrepared.edge_start ▸ (tangentComparison.start_eq ▸ inside.1)
  have upper : time ≤ 1 := tangentPrepared.edge_stop ▸ (tangentComparison.stop_eq ▸ inside.2)
  exact comparison_scale time lower upper

/-- Both independently retained whole scans have the same FULL lifted turn from genuine positive pointwise scaling. -/
theorem physical_turn : terminalComparison.traversal.turn = tangentComparison.traversal.turn :=
  tangentComparison.turn_eq_of_positive_scale terminalComparison comparison_interval
    (fun time => source.denominator.eval (Point.environment (⟨1, time⟩ : Point Rational)) ^ 2 /
      (tangentCurve.denominatorAt time).normSq) comparison_positive comparison_reading

/-- Both actual independently scanned polynomial owners retain the same original raw Cauchy normalization. -/
theorem physical_raw : terminalEdge.doubledWinding = tangentPrepared.edge.doubledWinding :=
  tangentComparison.raw_eq_of_positive_scale terminalComparison comparison_interval
    (fun time => source.denominator.eval (Point.environment (⟨1, time⟩ : Point Rational)) ^ 2 /
      (tangentCurve.denominatorAt time).normSq) comparison_positive comparison_reading

/-- The original upper endpoint connector is restricted once in its true descending radial orientation. -/
private def topEdge := Grid.segment (coordinates 0) (coordinates 1) ⟨1, 1⟩ ⟨0, 1⟩

/-- The independent base-frame path retains its actual increasing parameter before reversal. -/
private def baseEdge := Grid.segment (coordinates 0) (coordinates 1) ⟨0, 0⟩ ⟨0, 1⟩

/-- Each supplied original unit restriction has its genuine proper interval. -/
private theorem segment_proper (first last : Canonical) :
    (Grid.segment (coordinates 0) (coordinates 1) first last).start <
      (Grid.segment (coordinates 0) (coordinates 1) first last).stop := by
  have actual := Grid.segment_unit (coordinates 0) (coordinates 1) first last
  rewrite [actual.1, actual.2]
  decide

/-- The upper independent endpoint scan keeps its SAME actual descending radial polynomial restriction. -/
private def topComparison := Comparison.scan topEdge (by decide : (0 : Rational) < 1)
  (segment_proper ⟨1, 1⟩ ⟨0, 1⟩)
  (Grid.segment_clearance (coordinates 0) (coordinates 1) Box.unit ⟨1, 1⟩ ⟨0, 1⟩ topEdge rfl
    (segment_proper ⟨1, 1⟩ ⟨0, 1⟩) (by decide) (by decide) (1 / 32) JacobianContraction.floor_positive field_floor)

/-- The independently scanned base-frame path retains its SAME actual edge, clearance and normalization caches. -/
private def baseComparison := Comparison.scan baseEdge (by decide : (0 : Rational) < 1)
  (segment_proper ⟨0, 0⟩ ⟨0, 1⟩)
  (Grid.segment_clearance (coordinates 0) (coordinates 1) Box.unit ⟨0, 0⟩ ⟨0, 1⟩ baseEdge rfl
    (segment_proper ⟨0, 0⟩ ⟨0, 1⟩) (by decide) (by decide) (1 / 32) JacobianContraction.floor_positive field_floor)

/-- The descending base-frame traversal adopts the SAME independently retained whole base comparison. -/
private def baseBackward := Reversal.ofComparison baseComparison

/-- The SAME saved Jacobian grid retains one actual original recursive side decomposition. -/
private def sideDecomposition := PreparedBoxPartitions.decomposeSides prepared.1.actualDepth

/-- Its four actual ordered leaf-code words are computed once from that SAME retained decomposition. -/
private def sideCodes := Grid.sideIndices prepared.1 sideDecomposition

/-- Every saved code word reads the actual boundary occurrences of its SAME original preparation. -/
private theorem side_codes (side : Fin 4) : sideCodes side = Grid.boundaryIndices prepared.1 side :=
  Grid.sideIndices_original prepared.1 sideDecomposition rfl side

/-- Original checked incidence selects the SAME four retained ordered boundary occurrence words once. -/
private def boundarySlots := Grid.boundarySlots prepared.1 filled.realization.mesh filled.realization.incidence
  ⟨by decide, by decide⟩ prepared.property sideCodes side_codes

/-- The saved first connector has its genuine all-time lower-side polynomial image reading. -/
private theorem bottom_boundary_value (time : Rational) : Path.value bottomEdge (1 : Rational) time =
    let point := Affine.line (Corners.sideStart Box.unit 0)
      (Corners.sideFinish Box.unit 0 - Corners.sideStart Box.unit 0) time
    let actual := Grid.image (coordinates 0) (coordinates 1) point
    (⟨actual.x, actual.y⟩ : Pair Rational 1) :=
  Grid.segment_value (coordinates 0) (coordinates 1) ⟨0, 0⟩ ⟨1, 0⟩ time

/-- The SAME saved terminal side has its genuine all-time right-side polynomial image reading. -/
private theorem right_boundary_value (time : Rational) : Path.value terminalEdge (1 : Rational) time =
    let point := Affine.line (Corners.sideStart Box.unit 1)
      (Corners.sideFinish Box.unit 1 - Corners.sideStart Box.unit 1) time
    let actual := Grid.image (coordinates 0) (coordinates 1) point
    (⟨actual.x, actual.y⟩ : Pair Rational 1) :=
  Grid.segment_value (coordinates 0) (coordinates 1) ⟨1, 0⟩ ⟨1, 1⟩ time

/-- The saved upper connector retains its actual all-time top-side orientation and polynomial image. -/
private theorem top_boundary_value (time : Rational) : Path.value topEdge (1 : Rational) time =
    let point := Affine.line (Corners.sideStart Box.unit 2)
      (Corners.sideFinish Box.unit 2 - Corners.sideStart Box.unit 2) time
    let actual := Grid.image (coordinates 0) (coordinates 1) point
    (⟨actual.x, actual.y⟩ : Pair Rational 1) :=
  Grid.segment_value (coordinates 0) (coordinates 1) ⟨1, 1⟩ ⟨0, 1⟩ time

/-- The same reversed base owner preserves its true descending parameter and the original left-side image. -/
private theorem base_reverse_value (time : Rational) : Path.value baseEdge.reverse (1 : Rational) time =
    let point := Affine.line (Corners.sideStart Box.unit 3)
      (Corners.sideFinish Box.unit 3 - Corners.sideStart Box.unit 3) (1 - time)
    let actual := Grid.image (coordinates 0) (coordinates 1) point
    (⟨actual.x, actual.y⟩ : Pair Rational 1) := by
  have actual := Grid.segment_value (coordinates 0) (coordinates 1) (⟨0, 0⟩ : Canonical) ⟨0, 1⟩ time
  have reversed : Affine.line (⟨0, 0⟩ : Canonical) (⟨0, 1⟩ - ⟨0, 0⟩) time =
      Affine.line (Corners.sideStart Box.unit 3)
        (Corners.sideFinish Box.unit 3 - Corners.sideStart Box.unit 3) (1 - time) := by
    change Affine.line (⟨0, 0⟩ : Canonical) (⟨0, 1⟩ - ⟨0, 0⟩) time =
      Affine.line (⟨0, 1⟩ : Canonical) (⟨0, 0⟩ - ⟨0, 1⟩) (1 - time)
    apply Canonical.ext
    all_goals
      dsimp only [Affine.line]
      simp only [add_re, add_im, sub_re, sub_im, mul_re, mul_im, ofCoordinate_re, ofCoordinate_im]
      ring1
  exact actual.trans (congrArg (fun point : Canonical =>
    (⟨(Grid.image (coordinates 0) (coordinates 1) point).x,
      (Grid.image (coordinates 0) (coordinates 1) point).y⟩ : Pair Rational 1)) reversed)

/-- The genuine contracted Jacobian grid derives the FULL physical connector relation against its SAME base scan.

All four original whole-side comparisons, the cached raw reversal and
actual ordered leaf incidence remain distinct supplied owners. Whole-box
Jacobian and denominator floors construct the missing side clearances;
no winding, reference turn or balance is assumed.
-/
theorem connector_turn : Lifted.compose bottomComparison.traversal.turn
    (Lifted.compose terminalComparison.traversal.turn topComparison.traversal.turn) =
      baseComparison.traversal.turn :=
  Grid.Filled.connector_turn filled ⟨by decide, by decide⟩ prepared.property sideDecomposition rfl sideCodes rfl
    boundarySlots
    (Grid.boundarySlots_retained prepared.1 filled.realization.mesh filled.realization.incidence
      ⟨by decide, by decide⟩ prepared.property sideCodes side_codes)
    bottomComparison terminalComparison topComparison baseComparison baseBackward
    (Grid.segment_unit (coordinates 0) (coordinates 1) ⟨0, 0⟩ ⟨1, 0⟩)
    (Grid.segment_unit (coordinates 0) (coordinates 1) ⟨1, 0⟩ ⟨1, 1⟩)
    (Grid.segment_unit (coordinates 0) (coordinates 1) ⟨1, 1⟩ ⟨0, 1⟩)
    (Grid.segment_unit (coordinates 0) (coordinates 1) ⟨0, 0⟩ ⟨0, 1⟩)
    bottom_boundary_value right_boundary_value top_boundary_value base_reverse_value rfl

/-- The SAME independently scanned physical successor inherits its complete endpoint-connector identity. -/
theorem physical_connector_turn : Lifted.compose bottomComparison.traversal.turn
    (Lifted.compose tangentComparison.traversal.turn topComparison.traversal.turn) =
      baseComparison.traversal.turn := by
  have actual := connector_turn
  rewrite [physical_turn] at actual
  exact actual

/-- Both actual physical side scans and their intervening physical corner inherit the SAME reference inventory.

Original incidence and independently proved radial endpoint geometry
cancel the successor's first connector against the preceding joined
word. The initial and final connectors and all three independently
scanned base references remain explicit, with their full winding.
-/
theorem joined_physical_turn : Lifted.compose JacobianContraction.firstComparison.traversal.turn
    (Lifted.compose JacobianContraction.tangentComparison.traversal.turn
      (Lifted.compose Corner.physicalComparison.traversal.turn
        (Lifted.compose tangentComparison.traversal.turn topComparison.traversal.turn))) =
      Lifted.compose
        (Lifted.compose JacobianContraction.baseComparison.traversal.turn Corner.baseComparison.traversal.turn)
        baseComparison.traversal.turn := by
  have actual := congrArg (fun turn : Lifted (1 : Rational) =>
    Lifted.compose turn baseComparison.traversal.turn) joined_corner_turn
  have appended := congrArg (fun turn : Lifted (1 : Rational) =>
    Lifted.compose (Lifted.compose JacobianContraction.firstComparison.traversal.turn
      (Lifted.compose JacobianContraction.tangentComparison.traversal.turn
        (Lifted.compose Corner.physicalComparison.traversal.turn bottomComparison.traversal.turn.inverse))) turn)
    physical_connector_turn.symm
  have cancel (a c d b p t : Lifted (1 : Rational)) :
      Lifted.compose (Lifted.compose a (Lifted.compose c (Lifted.compose d b.inverse)))
        (Lifted.compose b (Lifted.compose p t)) =
      Lifted.compose a (Lifted.compose c (Lifted.compose d (Lifted.compose p t))) := by
    rewrite [Lifted.compose_assoc a _ _, Lifted.compose_assoc c _ _, Lifted.compose_assoc d _ _,
      ← Lifted.compose_assoc b.inverse b _, Lifted.inverse_compose, Lifted.zero_compose]
    rfl
  exact (cancel JacobianContraction.firstComparison.traversal.turn
    JacobianContraction.tangentComparison.traversal.turn Corner.physicalComparison.traversal.turn
    bottomComparison.traversal.turn tangentComparison.traversal.turn topComparison.traversal.turn).symm.trans
      (appended.symm.trans actual)

end Successor

namespace Boundary

open Purelib.Data.List
open Purelib.Geometry.Surfaces.Triangulation (FaceData Face)
open Purelib.Geometry.Triangles
open Purelib.Geometry.Surfaces.Triangulation.Turning
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Data (Sign)
open Purelib.Data.Sign.Pair

/-- The same original four affine side displacements retain their physical occurrence order. -/
private def vectors : VectorData (Point Rational) 4 :=
  .cons ⟨1, 0⟩ (.cons Successor.vector (.cons ⟨-1, 0⟩ (.cons ⟨0, -2⟩ .nil)))

/-- Every retained source displacement is read from its original physical side endpoints. -/
private theorem vectors_original (side : Fin 4) : vectors.get side =
    Point.Vector.displacement ((sourcePoints 0).get side) ((sourcePoints 1).get side) := by
  rcases side_cases side with rfl | rfl | rfl | rfl
  all_goals apply Point.ext <;> decide

/-- Every actual affine side vector has the same genuine positive squared floor. -/
private theorem vector_floor (side : Fin 4) :
    (1 : Rational) ≤ (vectors.get side).x ^ 2 + (vectors.get side).y ^ 2 := by
  have all : ∀ side : Fin 4, (1 : Rational) ≤
      (vectors.get side).x ^ 2 + (vectors.get side).y ^ 2 := by decide
  exact all side

/-- The original imaginary derivative tables retain all four signed physical side speeds. -/
private theorem tangent_imaginary (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    ((sideDifferentials.get side).tangent time).im =
      ((.cons 0 (.cons (-2) (.cons 0 (.cons 2 .nil)))) : VectorData Rational 4).get side := by
  rcases side_cases side with rfl | rfl | rfl | rfl
  · exact JacobianContraction.tangent_imaginary time lower upper
  · exact congrArg Canonical.im (Successor.physical_value time lower upper)
  · rewrite [(sideCurves.get 2).tangent (sideDifferentials.get 2) (sideExpressions.get 2)
      time (side_defined 2 time lower upper)]
    change (((sideExpressions.get 2).first.get 0).get 1).eval (Point.environment ⟨time, 0⟩) = 0
    have top : (((sideExpressions.get 2).first.get 0).get 1).numerator.terms =
        (Sparse.constant 0 : Sparse Rational 2).terms := by decide
    change _ / _ = 0
    rewrite [Sparse.eval_eq_of_terms_eq (Point.environment ⟨time, 0⟩) top, Sparse.eval_constant]
    exact Fraction.Field.zero_mul_direct _
  · rewrite [(sideCurves.get 3).tangent (sideDifferentials.get 3) (sideExpressions.get 3)
      time (side_defined 3 time lower upper)]
    change (((sideExpressions.get 3).first.get 0).get 1).eval (Point.environment ⟨time, 0⟩) = 2
    have top : (((sideExpressions.get 3).first.get 0).get 1).numerator.terms =
        (Sparse.constant 2 : Sparse Rational 2).terms := by decide
    have bottom : (((sideExpressions.get 3).first.get 0).get 1).denominator.terms =
        (Sparse.constant 1 : Sparse Rational 2).terms := by decide
    change _ / _ = 2
    rewrite [Sparse.eval_eq_of_terms_eq (Point.environment ⟨time, 0⟩) top,
      Sparse.eval_eq_of_terms_eq (Point.environment ⟨time, 0⟩) bottom, Sparse.eval_constant, Sparse.eval_constant]
    decide

/-- Every actual physical side tangent is the same retained Jacobian acting on its original source displacement. -/
private theorem tangent_jacobian (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (⟨((sideDifferentials.get side).tangent time).re,
      ((sideDifferentials.get side).tangent time).im⟩ : Point Rational) =
      Point.Vector.transform (Matrix2.RationalFunctions.eval
        (Point.environment ((sourcePoints time).get side)) expressions.jacobian) (vectors.get side) := by
  have real := side_tangent_real side time lower upper
  have imaginary := tangent_imaginary side time lower upper
  have first := jacobian_first (⟨((sourcePoints time).get side).x, ((sourcePoints time).get side).y⟩ : Canonical)
  have second := jacobian_second (⟨((sourcePoints time).get side).x, ((sourcePoints time).get side).y⟩ : Canonical)
  change ((expressions.first.get 0).get 0).eval (Point.environment ((sourcePoints time).get side)) =
      1 / (1 + ((sourcePoints time).get side).x) ^ 2 ∧
    ((expressions.first.get 0).get 1).eval (Point.environment ((sourcePoints time).get side)) = 0 at first
  change ((expressions.first.get 1).get 0).eval (Point.environment ((sourcePoints time).get side)) = 0 ∧
    ((expressions.first.get 1).get 1).eval (Point.environment ((sourcePoints time).get side)) = -1 at second
  rewrite [expressions.jacobian_eq]
  apply Point.ext
  · change ((sideDifferentials.get side).tangent time).re =
      ((expressions.first.get 0).get 0).eval (Point.environment ((sourcePoints time).get side)) * (vectors.get side).x +
        ((expressions.first.get 1).get 0).eval (Point.environment ((sourcePoints time).get side)) * (vectors.get side).y
    rewrite [real, first.1,
      second.1]
    rcases side_cases side with rfl | rfl | rfl | rfl
    all_goals dsimp only [sourcePoints, vectors, VectorData.get]
    · ring1
    · rewrite [Successor.vector_value]; ring1
    · rewrite [show (1 : Rational) + (1 - time) = 2 - time by ring1]
      rewrite [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
      ring1
    · ring1
  · change ((sideDifferentials.get side).tangent time).im =
      ((expressions.first.get 0).get 1).eval (Point.environment ((sourcePoints time).get side)) * (vectors.get side).x +
        ((expressions.first.get 1).get 1).eval (Point.environment ((sourcePoints time).get side)) * (vectors.get side).y
    rewrite [imaginary, first.2,
      second.2]
    rcases side_cases side with rfl | rfl | rfl | rfl
    all_goals dsimp only [vectors, VectorData.get]
    · ring1
    · rewrite [Successor.vector_value]; ring1
    · ring1
    · ring1

/-- Retain the first two original tangent-curve caches and construct only the two missing original tangent curves. -/
private def tangentCurves : VectorData RationalCurve 4 :=
  .cons JacobianContraction.tangentCurve (.cons Successor.tangentCurve
    (.cons (sideDifferentials.get 2).tangentCurve (.cons (sideDifferentials.get 3).tangentCurve .nil)))

/-- The four retained tangent curves keep their exact original physical differential parents. -/
private theorem tangent_curve_original (side : Fin 4) :
    tangentCurves.get side = (sideDifferentials.get side).tangentCurve := by
  rcases side_cases side with rfl | rfl | rfl | rfl <;> rfl

/-- Adopt both saved acceleration banks and differentiate only the two newly retained tangent curves once. -/
private def accelerations : DependentVector (fun side => (tangentCurves.get side).Differential) :=
  .cons JacobianContraction.acceleration (.cons Successor.acceleration
    (.cons (RationalCurve.Differential.ofCurve (tangentCurves.get 2))
      (.cons (RationalCurve.Differential.ofCurve (tangentCurves.get 3)) .nil)))

/-- Adopt both saved preparations and prepare only the two missing tangent owners from their same accelerations. -/
private def preparations : DependentVector (fun side => Prepared (tangentCurves.get side) 0 1) :=
  .cons JacobianContraction.tangentPrepared (.cons Successor.tangentPrepared
    (.cons (Prepared.ofDifferential (accelerations.get 2) 0 1)
      (.cons (Prepared.ofDifferential (accelerations.get 3) 0 1) .nil)))

/-- Each retained tangent curve reads its same original physical side differential. -/
private theorem tangent_point (side : Fin 4) (time : Rational) :
    (tangentCurves.get side).point time = (sideDifferentials.get side).tangent time :=
  (congrArg (fun curve : RationalCurve => curve.point time) (tangent_curve_original side)).trans
    ((sideDifferentials.get side).tangentCurve_point time)

/-- The retained tangent denominator is the square of its same original physical curve denominator. -/
private theorem tangent_denominator (side : Fin 4) (time : Rational) :
    (tangentCurves.get side).denominatorAt time =
      (sideCurves.get side).curve.denominatorAt time * (sideCurves.get side).curve.denominatorAt time :=
  (congrArg (fun curve : RationalCurve => curve.denominatorAt time) (tangent_curve_original side)).trans
    ((sideDifferentials.get side).tangentCurve_denominatorAt time)

/-- Every retained tangent curve is defined on its same genuine physical side domain. -/
private theorem tangent_defined (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (tangentCurves.get side).denominatorAt time ≠ 0 := by
  rewrite [tangent_curve_original]
  exact (sideDifferentials.get side).tangentCurve_defined time
    ((sideCurves.get side).defined time (side_defined side time lower upper))

/-- The four original physical curve denominators retain their true increasing, constant or descending factors. -/
private theorem physical_denominator (side : Fin 4) (time : Rational) :
    (sideCurves.get side).curve.denominatorAt time =
      ((.cons (⟨1 + time, 0⟩ : Canonical) (.cons ⟨2, 0⟩ (.cons ⟨2 - time, 0⟩ (.cons ⟨1, 0⟩ .nil)))) :
        VectorData Canonical 4).get side := by
  rcases side_cases side with rfl | rfl | rfl | rfl
  · exact JacobianContraction.physical_denominator time
  · exact Successor.physical_denominator time
  · have first : (sideMaps.get 2).x.denominator.terms =
        (Sparse.sub (Sparse.constant 2) (Sparse.atom 0) : Sparse Rational 2).terms := by decide
    have second : (sideMaps.get 2).y.denominator.terms = (Sparse.constant 1 : Sparse Rational 2).terms := by decide
    rewrite [(sideCurves.get 2).denominator_coordinates,
      Sparse.eval_eq_of_terms_eq (Point.environment ⟨time, 0⟩) first,
      Sparse.eval_eq_of_terms_eq (Point.environment ⟨time, 0⟩) second, Sparse.eval_constant,
      Sparse.eval_sub, Sparse.eval_constant, Sparse.eval_atom, Point.environment_zero]
    apply Canonical.ext
    · exact Fraction.Field.mul_one_direct _
    · rfl
  · have first : (sideMaps.get 3).x.denominator.terms = (Sparse.constant 1 : Sparse Rational 2).terms := by decide
    have second : (sideMaps.get 3).y.denominator.terms = (Sparse.constant 1 : Sparse Rational 2).terms := by decide
    rewrite [(sideCurves.get 3).denominator_coordinates,
      Sparse.eval_eq_of_terms_eq (Point.environment ⟨time, 0⟩) first,
      Sparse.eval_eq_of_terms_eq (Point.environment ⟨time, 0⟩) second, Sparse.eval_constant]
    apply Canonical.ext
    · change (1 : Rational) * 1 = 1
      decide
    · rfl

/-- The actual physical denominator's real factor has a genuine uniform lower bound on each retained side. -/
private theorem denominator_real_lower (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (1 : Rational) ≤ ((sideCurves.get side).curve.denominatorAt time).re := by
  rewrite [physical_denominator]
  rcases side_cases side with rfl | rfl | rfl | rfl
  · exact (linear_bounds ⟨time, 0⟩ (source_inside 0 time lower upper)).1
  · change (1 : Rational) ≤ 2; decide
  · exact (show (1 : Rational) = 2 - 1 by decide).trans_le
      (Arithmetic.sub_le_sub_left_direct upper 2)
  · change (1 : Rational) ≤ 1; exact Basic.le_refl _

/-- The same four retained tangent denominators have genuine whole-side quadrance floor one. -/
private theorem denominator_lower (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (1 : Rational) ≤ ((tangentCurves.get side).denominatorAt time).normSq := by
  have paid : (1 : Rational) ≤ ((sideCurves.get side).curve.denominatorAt time).re ^ 4 :=
    (show (1 : Rational) = 1 ^ 4 by decide).trans_le
      (Arithmetic.pow_le_pow_direct (by decide) (denominator_real_lower side time lower upper) 4)
  have imaginary : ((sideCurves.get side).curve.denominatorAt time).im = 0 := by
    rewrite [physical_denominator]
    rcases side_cases side with rfl | rfl | rfl | rfl <;> rfl
  rewrite [tangent_denominator]
  exact paid.trans_eq (by dsimp only [Canonical.normSq]; simp only [mul_re, mul_im, imaginary]; ring1)

/-- True Jacobian and original side-vector bounds give a uniform floor for every actual physical tangent. -/
private theorem tangent_norm_lower (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (1 / 32 : Rational) ≤ ((tangentCurves.get side).point time).normSq := by
  have supplied := bounds ⟨((sourcePoints time).get side).x, ((sourcePoints time).get side).y⟩
    (source_inside side time lower upper)
  have actual := Point.Vector.transform_normSq_lower
    (Matrix2.RationalFunctions.eval (Point.environment ((sourcePoints time).get side)) expressions.jacobian)
    (vectors.get side) 1 (1 / 16) 2 (by decide) (vector_floor side) supplied.2.1 (by decide) supplied.2.2
  have reading := congrArg (fun vector : Point Rational => vector.x ^ 2 + vector.y ^ 2)
    (tangent_jacobian side time lower upper)
  rewrite [← reading] at actual
  rewrite [tangent_point]
  exact (show (1 / 32 : Rational) = (1 / 16) * 1 / 2 by
    change ((1 : Nat) : Rational) / ((32 : Nat) : Rational) =
      (((1 : Nat) : Rational) / ((16 : Nat) : Rational)) *
        ((1 : Nat) : Rational) / ((2 : Nat) : Rational)
    rewrite [natCast_eq_fromInt 1, natCast_eq_fromInt 32, natCast_eq_fromInt 16, natCast_eq_fromInt 2]
    decide).trans_le (actual.trans_eq (by dsimp only [Canonical.normSq]; ring1))

/-- Each retained preparation keeps its original proper physical unit interval. -/
private def interval (side : Fin 4) : Interval.Bounds :=
  ⟨(preparations.get side).edge.start, (preparations.get side).edge.stop,
    by rewrite [(preparations.get side).edge_start, (preparations.get side).edge_stop]; decide⟩

/-- The original true denominator and tangent bounds construct clearance on the supplied prepared side edge. -/
private def clearance (side : Fin 4) : Certificate (preparations.get side).edge.realPart
    (preparations.get side).edge.imagPart (interval side) :=
  (preparations.get side).clearance (interval side) 1 (1 / 32) (by decide) JacobianContraction.floor_positive
    (fun time inside => by
      change (preparations.get side).edge.start ≤ time ∧ time ≤ (preparations.get side).edge.stop at inside
      rewrite [(preparations.get side).edge_start, (preparations.get side).edge_stop] at inside
      exact tangent_defined side time inside.1 inside.2)
    (fun time inside => by
      change (preparations.get side).edge.start ≤ time ∧ time ≤ (preparations.get side).edge.stop at inside
      rewrite [(preparations.get side).edge_start, (preparations.get side).edge_stop] at inside
      exact denominator_lower side time inside.1 inside.2)
    (fun time inside => by
      change (preparations.get side).edge.start ≤ time ∧ time ≤ (preparations.get side).edge.stop at inside
      rewrite [(preparations.get side).edge_start, (preparations.get side).edge_stop] at inside
      exact tangent_norm_lower side time inside.1 inside.2)

/-- Only a missing original side scan is constructed from its same supplied preparation and true clearance. -/
private def newComparison (side : Fin 4) : Comparison (preparations.get side).edge (1 : Rational) :=
  Comparison.scan (preparations.get side).edge (by decide)
    (by rewrite [(preparations.get side).edge_start, (preparations.get side).edge_stop]; decide) (clearance side)

/-- Adopt the first two original independent scans and construct only the two missing physical tangent scans. -/
private def comparisons : DependentVector (fun side => Comparison (preparations.get side).edge (1 : Rational)) :=
  .cons JacobianContraction.tangentComparison (.cons Successor.tangentComparison
    (.cons (newComparison 2) (.cons (newComparison 3) .nil)))

/-- All original physical sides keep their distinct independently scanned owners and actual normalized intervals. -/
private theorem comparison_interval (side : Fin 4) : (comparisons.get side).interval = ⟨0, 1, by decide⟩ :=
  (Interval.Bounds.mk.injEq _ _ _ _ _ _).mpr
    ⟨(comparisons.get side).start_eq.trans (preparations.get side).edge_start,
      (comparisons.get side).stop_eq.trans (preparations.get side).edge_stop⟩

open Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate (coordinatePolynomial)
open Purelib.Polynomial.Dense.Gaussian.Path
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic renaming PolynomialEdge → ScanEdge

/-- The four actual successor indices preserve the original cyclic physical side order. -/
private def successors : VectorData (Fin 4) 4 := .cons 1 (.cons 2 (.cons 3 (.cons 0 .nil)))

/-- Each actual cyclic physical endpoint meets before its tangent corner is constructed. -/
private theorem meeting (side : Fin 4) :
    (sideCurves.get side).curve.point 1 = (sideCurves.get (successors.get side)).curve.point 0 := by
  rcases side_cases side with rfl | rfl | rfl | rfl
  · exact meetings.1
  · exact meetings.2.1
  · exact meetings.2.2.1
  · exact meetings.2.2.2

/-- Read the actual incoming tangent endpoint of each same original physical side once. -/
private def firsts : VectorData Canonical 4 :=
  .cons Corner.first (.cons ((sideDifferentials.get 1).tangent 1)
    (.cons ((sideDifferentials.get 2).tangent 1) (.cons ((sideDifferentials.get 3).tangent 1) .nil)))

/-- Read each actual successor's original outgoing tangent endpoint once. -/
private def lasts : VectorData Canonical 4 :=
  .cons Corner.last (.cons ((sideDifferentials.get 2).tangent 0)
    (.cons ((sideDifferentials.get 3).tangent 0) (.cons ((sideDifferentials.get 0).tangent 0) .nil)))

/-- Every incoming endpoint reader adopts the actual original physical tangent parent. -/
private theorem first_original (side : Fin 4) : firsts.get side = (sideDifferentials.get side).tangent 1 := by
  rcases side_cases side with rfl | rfl | rfl | rfl <;> rfl

/-- Every outgoing endpoint reader adopts the same original successor differential and its actual initial parameter. -/
private theorem last_original (side : Fin 4) :
    lasts.get side = (sideDifferentials.get (successors.get side)).tangent 0 := by
  rcases side_cases side with rfl | rfl | rfl | rfl <;> rfl

/-- Actual cached physical derivative readings determine the four incoming tangent values. -/
private theorem first_values (side : Fin 4) : firsts.get side =
    ((.cons (⟨1 / 4, 0⟩ : Canonical) (.cons ⟨0, -2⟩ (.cons ⟨-1, 0⟩ (.cons ⟨0, 2⟩ .nil)))) :
      VectorData Canonical 4).get side := by
  rewrite [first_original]
  have real := side_tangent_real side 1 (by decide) (by decide)
  have imaginary := tangent_imaginary side 1 (by decide) (by decide)
  apply Canonical.ext
  · rewrite [real]
    rcases side_cases side with rfl | rfl | rfl | rfl
    · change (1 : Rational) / (1 + 1) ^ 2 = 1 / 4; decide
    · rfl
    · change (-1 : Rational) / (2 - 1) ^ 2 = -1; decide
    · rfl
  · rewrite [imaginary]
    rcases side_cases side with rfl | rfl | rfl | rfl <;> rfl

/-- Actual original successor derivatives determine the four outgoing tangent values. -/
private theorem last_values (side : Fin 4) : lasts.get side =
    ((.cons (⟨0, -2⟩ : Canonical) (.cons ⟨-1 / 4, 0⟩ (.cons ⟨0, 2⟩ (.cons ⟨1, 0⟩ .nil)))) :
      VectorData Canonical 4).get side := by
  rewrite [last_original]
  have real := side_tangent_real (successors.get side) 0 (by decide) (by decide)
  have imaginary := tangent_imaginary (successors.get side) 0 (by decide) (by decide)
  apply Canonical.ext
  · rewrite [real]
    rcases side_cases side with rfl | rfl | rfl | rfl
    · rfl
    · change (-1 : Rational) / (2 - 0) ^ 2 = -1 / 4; decide
    · rfl
    · change (1 : Rational) / (1 + 0) ^ 2 = 1; decide
  · rewrite [imaginary]
    rcases side_cases side with rfl | rfl | rfl | rfl <;> rfl

/-- The same negative signed chart Jacobian gives genuine clockwise orientation to all four physical corners. -/
private theorem corner_negative (side : Fin 4) :
    (firsts.get side).re * (lasts.get side).im - (firsts.get side).im * (lasts.get side).re < 0 := by
  rewrite [first_values, last_values]
  rcases side_cases side with rfl | rfl | rfl | rfl
  · change (1 / 4 : Rational) * (-2) - 0 * 0 < 0; decide
  · change (0 : Rational) * 0 - (-2) * (-1 / 4) < 0; decide
  · change (-1 : Rational) * 2 - 0 * 0 < 0; decide
  · change (0 : Rational) * 0 - 2 * 1 < 0; decide

/-- Retain the existing first physical corner edge and construct only the three missing actual corner chords. -/
private def cornerEdges : VectorData ScanEdge 4 :=
  .cons Corner.physicalEdge (.cons (Segment.segment coordinatePolynomial (firsts.get 1) (lasts.get 1))
    (.cons (Segment.segment coordinatePolynomial (firsts.get 2) (lasts.get 2))
      (.cons (Segment.segment coordinatePolynomial (firsts.get 3) (lasts.get 3)) .nil)))

/-- Every retained physical corner edge is its genuine original two-tangent segment. -/
private theorem corner_original (side : Fin 4) : cornerEdges.get side =
    Segment.segment coordinatePolynomial (firsts.get side) (lasts.get side) := by
  rcases side_cases side with rfl | rfl | rfl | rfl <;> rfl

/-- Only a missing physical corner scan is built from the actual saved edge and genuine endpoint determinant. -/
private def newCornerComparison (side : Fin 4) : Comparison (cornerEdges.get side) (1 : Rational) :=
  Comparison.ofSegmentEdge (by decide) (cornerEdges.get side) (firsts.get side) (lasts.get side)
    (corner_original side) (corner_negative side).ne

/-- Adopt the existing independent first corner scan and construct exactly the three missing physical corner scans. -/
private def cornerComparisons : DependentVector (fun side => Comparison (cornerEdges.get side) (1 : Rational)) :=
  .cons Corner.physicalComparison (.cons (newCornerComparison 1)
    (.cons (newCornerComparison 2) (.cons (newCornerComparison 3) .nil)))

/-- Every retained physical corner scan keeps both original unit endpoints. -/
private theorem corner_unit (side : Fin 4) : (cornerEdges.get side).start = 0 ∧ (cornerEdges.get side).stop = 1 := by
  rewrite [corner_original]
  exact Segment.coordinate_parameters _ _

/-- Every actual physical chord has its original affine coordinate readbacks over the whole parameter line. -/
private theorem corner_value (side : Fin 4) (time : Rational) :
    Path.value (cornerEdges.get side) (1 : Rational) time =
      ⟨(firsts.get side).re + time * ((lasts.get side).re - (firsts.get side).re),
        (firsts.get side).im + time * ((lasts.get side).im - (firsts.get side).im)⟩ := by
  rewrite [corner_original]
  exact Comparison.segment_value _ _ time

/-- The original base Jacobian acts on the same retained four source-side vectors. -/
private def axes : VectorData Canonical 4 :=
  .cons ⟨1, 0⟩ (.cons ⟨0, -2⟩ (.cons ⟨-1, 0⟩ (.cons ⟨0, 2⟩ .nil)))

/-- Every displayed base ray is derived from the same original Jacobian and same actual source displacement. -/
private theorem base_action (side : Fin 4) : Point.Vector.transform
    (Matrix2.RationalFunctions.eval (Point.environment (⟨0, 0⟩ : Point Rational)) expressions.jacobian)
    (vectors.get side) = (⟨(axes.get side).re, (axes.get side).im⟩ : Point Rational) := by
  rewrite [expressions.jacobian_eq]
  apply Point.ext
  · change ((expressions.first.get 0).get 0).eval (environment ⟨0, 0⟩) * (vectors.get side).x +
      ((expressions.first.get 1).get 0).eval (environment ⟨0, 0⟩) * (vectors.get side).y = _
    rewrite [(jacobian_first ⟨0, 0⟩).1, (jacobian_second ⟨0, 0⟩).1]
    rcases side_cases side with rfl | rfl | rfl | rfl
    · change (1 / (1 + 0) ^ 2 : Rational) * 1 + 0 * 0 = 1; decide
    · change (1 / (1 + 0) ^ 2 : Rational) * Successor.vector.x + 0 * Successor.vector.y = 0
      rewrite [Successor.vector_value]
      decide
    · change (1 / (1 + 0) ^ 2 : Rational) * (-1) + 0 * 0 = -1; decide
    · change (1 / (1 + 0) ^ 2 : Rational) * 0 + 0 * (-2) = 0; decide
  · change ((expressions.first.get 0).get 1).eval (environment ⟨0, 0⟩) * (vectors.get side).x +
      ((expressions.first.get 1).get 1).eval (environment ⟨0, 0⟩) * (vectors.get side).y = _
    rewrite [(jacobian_first ⟨0, 0⟩).2, (jacobian_second ⟨0, 0⟩).2]
    rcases side_cases side with rfl | rfl | rfl | rfl
    · change (0 : Rational) * 1 + (-1) * 0 = 0; decide
    · change (0 : Rational) * Successor.vector.x + (-1) * Successor.vector.y = -2
      rewrite [Successor.vector_value]
      decide
    · change (0 : Rational) * (-1) + (-1) * 0 = 0; decide
    · change (0 : Rational) * 0 + (-1) * (-2) = 2; decide

/-- Each genuine base-reference corner keeps its actual same-Jacobian endpoint rays. -/
private def referenceFirsts := axes

/-- Each base-reference terminal ray uses the same original successor code as the physical corner. -/
private def referenceLasts : VectorData Canonical 4 := vectorOfFn fun side => axes.get (successors.get side)

/-- The original base-reference ray pairs all have genuine clockwise orientation. -/
private theorem reference_negative (side : Fin 4) :
    (referenceFirsts.get side).re * (referenceLasts.get side).im -
      (referenceFirsts.get side).im * (referenceLasts.get side).re < 0 := by
  rewrite [show referenceLasts.get side = _ from vectorOfFn_apply _ side]
  rcases side_cases side with rfl | rfl | rfl | rfl
  all_goals change (-2 : Rational) < 0; decide

/-- Keep the original first raw Jacobian corner reference beside the three new independent reference edges. -/
private def referenceCornerEdges : VectorData ScanEdge 4 :=
  .cons Corner.baseEdge
    (.cons (Segment.segment coordinatePolynomial (referenceFirsts.get 1) (referenceLasts.get 1))
    (.cons (Segment.segment coordinatePolynomial (referenceFirsts.get 2) (referenceLasts.get 2))
      (.cons (Segment.segment coordinatePolynomial (referenceFirsts.get 3) (referenceLasts.get 3)) .nil)))

/-- The three missing base references are independently scanned from their true original endpoint determinants. -/
private def newReferenceCorner (side : Fin 3) : Comparison (referenceCornerEdges.get side.succ) (1 : Rational) :=
  Comparison.ofSegmentEdge (by decide) (referenceCornerEdges.get side.succ)
    (referenceFirsts.get side.succ) (referenceLasts.get side.succ)
    (by
      have cases : ∀ side : Fin 3, side = 0 ∨ side = 1 ∨ side = 2 := by decide
      rcases cases side with rfl | rfl | rfl <;> rfl)
    (reference_negative side.succ).ne

/-- The first original raw reference scan remains the same pointer alongside the three new independent scans. -/
private def referenceCornerComparisons : DependentVector (fun side =>
    Comparison (referenceCornerEdges.get side) (1 : Rational)) :=
  .cons Corner.baseComparison (.cons (newReferenceCorner 0)
    (.cons (newReferenceCorner 1) (.cons (newReferenceCorner 2) .nil)))

/-- The retained reference scans keep the same four original unit intervals. -/
private theorem reference_corner_unit (side : Fin 4) :
    (referenceCornerEdges.get side).start = 0 ∧ (referenceCornerEdges.get side).stop = 1 := by
  rcases side_cases side with rfl | rfl | rfl | rfl
  · exact Grid.segment_unit (Corner.coordinates 0) (Corner.coordinates 1) ⟨0, 0⟩ ⟨0, 1⟩
  · exact Segment.coordinate_parameters _ _
  · exact Segment.coordinate_parameters _ _
  · exact Segment.coordinate_parameters _ _

/-- The original first raw reference reads its genuine base-Jacobian affine ray field. -/
private theorem first_reference_value (time : Rational) : Path.value Corner.baseEdge (1 : Rational) time =
    (⟨1 - time, -2 * time⟩ : Pair Rational 1) := by
  have actual := Grid.Jacobian.along_image_value expressions Corner.points Corner.vectors Corner.result rfl
    Corner.source Corner.coordinates rfl ⟨0, time⟩
    (Contraction.defined (⟨0, 0⟩ : Canonical) ⟨1, 0⟩ ⟨1, 0⟩ ⟨0, time⟩)
    (Contraction.rays_defined (⟨1, 0⟩ : Point Rational) ⟨0, 2⟩ ⟨0, time⟩)
    (by rewrite [Corner.points_value]; exact map_defined (⟨0, 0⟩ : Canonical) (by decide))
  have denominator : Corner.source.denominator.eval (Point.environment (⟨0, time⟩ : Point Rational)) ^ 2 =
      (1 : Rational) := (congrArg (fun value : Rational => value ^ 2)
    (Corner.denominator_value ⟨0, time⟩)).trans (by
      change ((1 + (0 : Rational)) ^ 4) ^ 2 = 1
      decide)
  have ray := Contraction.rays_eval (⟨1, 0⟩ : Point Rational) ⟨0, 2⟩ (⟨0, time⟩ : Point Rational)
  change Corner.vectors.eval (⟨0, time⟩ : Point Rational) = _ at ray
  have action : Point.Vector.transform
      (Matrix2.RationalFunctions.eval (Point.environment (Corner.points.eval ⟨0, time⟩)) expressions.jacobian)
      (Corner.vectors.eval ⟨0, time⟩) = (⟨1 - time, -2 * time⟩ : Point Rational) := by
    rewrite [Corner.points_value, ray, expressions.jacobian_eq]
    apply Point.ext
    · change ((expressions.first.get 0).get 0).eval (environment ⟨0, 0⟩) * ((1 - time) * 1 + time * 0) +
        ((expressions.first.get 1).get 0).eval (environment ⟨0, 0⟩) * ((1 - time) * 0 + time * 2) = 1 - time
      rewrite [(jacobian_first ⟨0, 0⟩).1, (jacobian_second ⟨0, 0⟩).1,
        show (1 / (1 + 0) ^ 2 : Rational) = 1 by decide]
      ring1
    · change ((expressions.first.get 0).get 1).eval (environment ⟨0, 0⟩) * ((1 - time) * 1 + time * 0) +
        ((expressions.first.get 1).get 1).eval (environment ⟨0, 0⟩) * ((1 - time) * 0 + time * 2) = -2 * time
      rewrite [(jacobian_first ⟨0, 0⟩).2, (jacobian_second ⟨0, 0⟩).2]
      ring1
  rewrite [denominator, action, Point.Vector.scale_one] at actual
  have edge := Grid.segment_value (Corner.coordinates 0) (Corner.coordinates 1)
    (⟨0, 0⟩ : Canonical) ⟨0, 1⟩ time
  have parameter : Affine.line (⟨0, 0⟩ : Canonical) (⟨0, 1⟩ - ⟨0, 0⟩) time = ⟨0, time⟩ := by
    apply Canonical.ext
    all_goals
      dsimp only [Affine.line]
      simp only [add_re, add_im, sub_re, sub_im, mul_re, mul_im, ofCoordinate_re, ofCoordinate_im]
      ring1
  rewrite [parameter] at edge
  exact edge.trans (congrArg (fun point : Point Rational => (⟨point.x, point.y⟩ : Pair Rational 1)) actual)

/-- All four independently scanned reference edges read their same original affine base-Jacobian rays. -/
private theorem reference_corner_value (side : Fin 4) (time : Rational) :
    Path.value (referenceCornerEdges.get side) (1 : Rational) time =
      ⟨(referenceFirsts.get side).re + time * ((referenceLasts.get side).re - (referenceFirsts.get side).re),
        (referenceFirsts.get side).im + time * ((referenceLasts.get side).im - (referenceFirsts.get side).im)⟩ := by
  rcases side_cases side with rfl | rfl | rfl | rfl
  · have last := vectorOfFn_apply (fun side : Fin 4 => axes.get (successors.get side)) (0 : Fin 4)
    change referenceLasts.get 0 = axes.get 1 at last
    apply (first_reference_value time).trans
    rewrite [last]
    change (⟨1 - time, -2 * time⟩ : Pair Rational 1) = ⟨1 + time * (0 - 1), 0 + time * (-2 - 0)⟩
    apply Pair.ext <;> ring1
  · exact Comparison.segment_value _ _ time
  · exact Comparison.segment_value _ _ time
  · exact Comparison.segment_value _ _ time

/-- The actual incoming physical ray has its genuine positive scale of the retained base-Jacobian ray. -/
private def initialFactors : VectorData Rational 4 := .cons (1 / 4) (.cons 1 (.cons 1 (.cons 1 .nil)))

/-- The actual outgoing physical ray keeps its distinct genuine positive base-ray factor. -/
private def terminalFactors : VectorData Rational 4 := .cons 1 (.cons (1 / 4) (.cons 1 (.cons 1 .nil)))

/-- Every actual incoming factor is strictly positive. -/
private theorem initial_factor_positive (side : Fin 4) : 0 < initialFactors.get side := by
  have all : ∀ side : Fin 4, 0 < initialFactors.get side := by decide
  exact all side

/-- Every actual outgoing factor is strictly positive. -/
private theorem terminal_factor_positive (side : Fin 4) : 0 < terminalFactors.get side := by
  have all : ∀ side : Fin 4, 0 < terminalFactors.get side := by decide
  exact all side

/-- Genuine original endpoint tangent readings derive all four incoming ray-scaling equations. -/
private theorem initial_scale (side : Fin 4) :
    (⟨(firsts.get side).re, (firsts.get side).im⟩ : Pair Rational 1) =
      Pair.scale (initialFactors.get side) ⟨(referenceFirsts.get side).re, (referenceFirsts.get side).im⟩ := by
  rewrite [first_values]
  rcases side_cases side with rfl | rfl | rfl | rfl <;> apply Pair.ext <;> decide

/-- Genuine original successor tangent readings derive all four outgoing ray-scaling equations. -/
private theorem terminal_scale (side : Fin 4) :
    (⟨(lasts.get side).re, (lasts.get side).im⟩ : Pair Rational 1) =
      Pair.scale (terminalFactors.get side) ⟨(referenceLasts.get side).re, (referenceLasts.get side).im⟩ := by
  rewrite [last_values, show referenceLasts.get side = _ from vectorOfFn_apply _ side]
  rcases side_cases side with rfl | rfl | rfl | rfl <;> apply Pair.ext <;> decide

/-- Whole affine geometry identifies the full turns of all four actual physical and independent reference corners. -/
private theorem corner_readings_reference (side : Fin 4) : (cornerComparisons.get side).traversal.turn =
    (referenceCornerComparisons.get side).traversal.turn ∧
      (cornerEdges.get side).doubledWinding = (referenceCornerEdges.get side).doubledWinding :=
  Comparison.readings_eq_of_affine_endpoint_scale (referenceCornerComparisons.get side) (cornerComparisons.get side)
    (referenceFirsts.get side) (referenceLasts.get side) (firsts.get side) (lasts.get side)
    (fun time => congrArg (fun value : Pair Rational 1 => value.re) (reference_corner_value side time))
    (fun time => congrArg (fun value : Pair Rational 1 => value.im) (reference_corner_value side time))
    (fun time => congrArg (fun value : Pair Rational 1 => value.re) (corner_value side time))
    (fun time => congrArg (fun value : Pair Rational 1 => value.im) (corner_value side time))
    (reference_corner_unit side).1 (reference_corner_unit side).2 (corner_unit side).1 (corner_unit side).2
    (initialFactors.get side) (terminalFactors.get side) (initial_factor_positive side) (terminal_factor_positive side)
    (initial_scale side) (terminal_scale side) (reference_negative side).ne

/-- The actual two retained affine corner scans agree in their complete signed turn. -/
private theorem corner_turn_reference (side : Fin 4) : (cornerComparisons.get side).traversal.turn =
    (referenceCornerComparisons.get side).traversal.turn := (corner_readings_reference side).1

/-- The same actual corner scans also retain their original factor-four raw index and cut convention. -/
private theorem corner_raw_reference (side : Fin 4) :
    (cornerEdges.get side).doubledWinding = (referenceCornerEdges.get side).doubledWinding :=
  (corner_readings_reference side).2

/-- Retain the two original constant-ray reference edges beside only the two missing reference polynomials. -/
private def referenceEdges : VectorData ScanEdge 4 :=
  .cons JacobianContraction.baseEdge (.cons Successor.baseEdge
    (.cons ⟨DensePolynomial.constant (-1), DensePolynomial.constant 0, 0, 1⟩
      (.cons ⟨DensePolynomial.constant 0, DensePolynomial.constant 2, 0, 1⟩ .nil)))

/-- The saved lower-side raw reference is the same original base-Jacobian ray at every actual parameter. -/
private theorem first_side_reference (time : Rational) :
    Path.value JacobianContraction.baseEdge (1 : Rational) time = (⟨1, 0⟩ : Pair Rational 1) := by
  have actual := Grid.Jacobian.image_value expressions (⟨0, 0⟩ : Canonical) ⟨0, 0⟩ ⟨1, 0⟩
    (⟨1, 0⟩ : Point Rational) JacobianContraction.direction JacobianContraction.parameters
    JacobianContraction.result rfl rfl JacobianContraction.parameterSource JacobianContraction.realization
    JacobianContraction.source JacobianContraction.coordinates rfl ⟨0, time⟩
    (by rewrite [Contraction.initial]; exact map_defined (⟨0, 0⟩ : Canonical) (by decide))
  rewrite [JacobianContraction.denominator_value, Contraction.initial,
    show ((1 + (0 : Rational)) ^ 4) ^ 2 = 1 by decide, Point.Vector.scale_one] at actual
  have action := base_action 0
  change Point.Vector.transform _ (⟨1, 0⟩ : Point Rational) = (⟨1, 0⟩ : Point Rational) at action
  have edge := Grid.segment_value (JacobianContraction.coordinates 0) (JacobianContraction.coordinates 1)
    (⟨0, 0⟩ : Canonical) ⟨0, 1⟩ time
  have parameter : Affine.line (⟨0, 0⟩ : Canonical) (⟨0, 1⟩ - ⟨0, 0⟩) time = ⟨0, time⟩ := by
    apply Canonical.ext
    all_goals
      dsimp only [Affine.line]
      simp only [add_re, add_im, sub_re, sub_im, mul_re, mul_im, ofCoordinate_re, ofCoordinate_im]
      ring1
  rewrite [parameter] at edge
  exact edge.trans (congrArg (fun point : Point Rational => (⟨point.x, point.y⟩ : Pair Rational 1))
    (actual.trans action))

/-- The saved right-side raw reference keeps its same original negative vertical base-Jacobian ray. -/
private theorem second_side_reference (time : Rational) :
    Path.value Successor.baseEdge (1 : Rational) time = (⟨0, -2⟩ : Pair Rational 1) := by
  have actual := Grid.Jacobian.image_value expressions (⟨0, 0⟩ : Canonical) ⟨1, 0⟩ ⟨1, 2⟩ Successor.vector
    Successor.direction Successor.parameters Successor.result rfl rfl Successor.parameterSource Successor.realization
    Successor.source Successor.coordinates rfl ⟨0, time⟩
    (by rewrite [Contraction.initial]; exact map_defined (⟨0, 0⟩ : Canonical) (by decide))
  rewrite [Successor.denominator_value, Contraction.initial,
    show ((1 + (0 : Rational)) ^ 4) ^ 2 = 1 by decide, Point.Vector.scale_one] at actual
  have action := base_action 1
  change Point.Vector.transform _ Successor.vector = (⟨0, -2⟩ : Point Rational) at action
  have edge := Grid.segment_value (Successor.coordinates 0) (Successor.coordinates 1)
    (⟨0, 0⟩ : Canonical) ⟨0, 1⟩ time
  have parameter : Affine.line (⟨0, 0⟩ : Canonical) (⟨0, 1⟩ - ⟨0, 0⟩) time = ⟨0, time⟩ := by
    apply Canonical.ext
    all_goals
      dsimp only [Affine.line]
      simp only [add_re, add_im, sub_re, sub_im, mul_re, mul_im, ofCoordinate_re, ofCoordinate_im]
      ring1
  rewrite [parameter] at edge
  exact edge.trans (congrArg (fun point : Point Rational => (⟨point.x, point.y⟩ : Pair Rational 1))
    (actual.trans action))

/-- Every retained side reference has its actual same-Jacobian constant value on the whole parameter line. -/
private theorem reference_value (side : Fin 4) (time : Rational) :
    Path.value (referenceEdges.get side) (1 : Rational) time =
      (⟨(axes.get side).re, (axes.get side).im⟩ : Pair Rational 1) := by
  rcases side_cases side with rfl | rfl | rfl | rfl
  · exact first_side_reference time
  · exact second_side_reference time
  · apply Pair.ext <;> exact DensePolynomial.eval_constant _ _
  · apply Pair.ext <;> exact DensePolynomial.eval_constant _ _

/-- Every original side reference retains its same actual unit interval. -/
private theorem reference_unit (side : Fin 4) :
    (referenceEdges.get side).start = 0 ∧ (referenceEdges.get side).stop = 1 := by
  rcases side_cases side with rfl | rfl | rfl | rfl
  · exact Grid.segment_unit (JacobianContraction.coordinates 0) (JacobianContraction.coordinates 1) ⟨0, 0⟩ ⟨0, 1⟩
  · exact Grid.segment_unit (Successor.coordinates 0) (Successor.coordinates 1) ⟨0, 0⟩ ⟨0, 1⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-- Actual constant base-ray values supply genuine clearance for a missing original reference scan. -/
private def referenceClearance (side : Fin 4) : Certificate (referenceEdges.get side).realPart
    (referenceEdges.get side).imagPart
    ⟨(referenceEdges.get side).start, (referenceEdges.get side).stop, by
      rewrite [(reference_unit side).1, (reference_unit side).2]; decide⟩ := by
  refine ⟨1, by decide, ?_⟩
  intro time _inside
  have real := congrArg (fun value : Pair Rational 1 => value.re) (reference_value side time)
  have imaginary := congrArg (fun value : Pair Rational 1 => value.im) (reference_value side time)
  change (referenceEdges.get side).realPart.eval time = _ at real
  change (referenceEdges.get side).imagPart.eval time = _ at imaginary
  rewrite [real, imaginary]
  have all : ∀ side : Fin 4, (1 : Rational) ≤ (axes.get side).re ^ 2 + (axes.get side).im ^ 2 := by decide
  exact all side

/-- Construct only a missing original independent side-reference scan from its true constant-ray clearance. -/
private def newReference (side : Fin 4) : Comparison (referenceEdges.get side) (1 : Rational) :=
  Comparison.scan (referenceEdges.get side) (by decide)
    (by rewrite [(reference_unit side).1, (reference_unit side).2]; decide) (referenceClearance side)

/-- Adopt both saved independent raw-reference scans and construct exactly the two missing reference scans. -/
private def references : DependentVector (fun side => Comparison (referenceEdges.get side) (1 : Rational)) :=
  .cons JacobianContraction.baseComparison (.cons Successor.baseComparison
    (.cons (newReference 2) (.cons (newReference 3) .nil)))

/-- Each actual retained side-reference comparison has its original normalized unit interval. -/
private theorem reference_interval (side : Fin 4) : (references.get side).interval = ⟨0, 1, by decide⟩ :=
  (Interval.Bounds.mk.injEq _ _ _ _ _ _).mpr
    ⟨(references.get side).start_eq.trans (reference_unit side).1,
      (references.get side).stop_eq.trans (reference_unit side).2⟩

/-- Read the actual positive speed from each same original physical tangent quotient. -/
private def speeds (side : Fin 4) (time : Rational) : Rational :=
  ((.cons (1 / (1 + time) ^ 2) (.cons 1 (.cons (1 / (2 - time) ^ 2) (.cons 1 .nil)))) :
    VectorData Rational 4).get side

/-- Every actual physical side speed is strictly positive on its genuine original unit domain. -/
private theorem speed_positive (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    0 < speeds side time := by
  have actual := (by decide : (0 : Rational) < 1).trans_le (denominator_real_lower side time lower upper)
  rewrite [physical_denominator] at actual
  rcases side_cases side with rfl | rfl | rfl | rfl
  · exact Field.div_pos_direct (by decide) (Arithmetic.pow_pos_direct actual 2)
  · exact (by decide : (0 : Rational) < 1)
  · exact Field.div_pos_direct (by decide) (Arithmetic.pow_pos_direct actual 2)
  · exact (by decide : (0 : Rational) < 1)

/-- The same original physical quotient position is its true positive multiple of the independently saved base ray. -/
private theorem position_scale (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (preparations.get side).position (1 : Rational) time =
      Pair.scale (speeds side time) (Path.value (referenceEdges.get side) (1 : Rational) time) := by
  rewrite [reference_value]
  change (⟨((tangentCurves.get side).point time).re,
    ((tangentCurves.get side).point time).im⟩ : Pair Rational 1) = _
  rewrite [tangent_point]
  apply Pair.ext
  · rewrite [side_tangent_real side time lower upper]
    rcases side_cases side with rfl | rfl | rfl | rfl
    · change (1 / (1 + time) ^ 2 : Rational) = (1 / (1 + time) ^ 2) * 1
      exact (Fraction.Field.mul_one_direct _).symm
    · change (0 : Rational) = 1 * 0; decide
    · change (-1 : Rational) / (2 - time) ^ 2 = (1 / (2 - time) ^ 2) * (-1)
      rewrite [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
      ring1
    · change (0 : Rational) = 1 * 0; decide
  · rewrite [tangent_imaginary side time lower upper]
    rcases side_cases side with rfl | rfl | rfl | rfl
    · change (0 : Rational) = (1 / (1 + time) ^ 2) * 0
      exact (Fraction.Field.mul_zero_direct _).symm
    · change (-2 : Rational) = 1 * (-2); decide
    · change (0 : Rational) = (1 / (2 - time) ^ 2) * 0
      exact (Fraction.Field.mul_zero_direct _).symm
    · change (2 : Rational) = 1 * 2; decide

/-- All four actual retained physical side scans agree in full turn with their independent original base references. -/
private theorem side_turn_reference (side : Fin 4) : (comparisons.get side).traversal.turn =
    (references.get side).traversal.turn :=
  (preparations.get side).turn_eq_of_position_scale (references.get side) (comparisons.get side)
    ((reference_interval side).trans (comparison_interval side).symm) (speeds side)
    (fun time inside => by rewrite [reference_interval] at inside; exact tangent_defined side time inside.1 inside.2)
    (fun time inside => by rewrite [reference_interval] at inside; exact speed_positive side time inside.1 inside.2)
    (fun time inside => by rewrite [reference_interval] at inside; exact position_scale side time inside.1 inside.2)

/-- Each independently retained side reference derives zero complete turn from its genuine whole-path constancy. -/
private theorem reference_turn_zero (side : Fin 4) :
    (references.get side).traversal.turn = Lifted.zero (by decide : (0 : Rational) < 1) :=
  (references.get side).traversal.turn_of_constant (fun first last _firstInside _lastInside =>
    (reference_value side first).trans (reference_value side last).symm)

/-- The four same-Jacobian reference rays retain their actual normalized axis directions. -/
private def axisDirections : VectorData (Direction (1 : Rational)) 4 :=
  .cons ⟨⟨1, 0⟩, by decide⟩ (.cons ⟨⟨0, -1⟩, by decide⟩
    (.cons ⟨⟨-1, 0⟩, by decide⟩ (.cons ⟨⟨0, 1⟩, by decide⟩ .nil)))

/-- Original L1 normalization of each genuine base-Jacobian ray gives its displayed unit axis. -/
private theorem axis_normalized (side : Fin 4) :
    Direction.normalizedPair (⟨(axes.get side).re, (axes.get side).im⟩ : Pair Rational 1) =
      (axisDirections.get side).value := by
  have all : ∀ side : Fin 4,
      Direction.normalizedPair (⟨(axes.get side).re, (axes.get side).im⟩ : Pair Rational 1) =
        (axisDirections.get side).value := by decide
  exact all side

/-- The first retained sample of every independent reference corner reads its actual same-Jacobian ray. -/
private theorem reference_initial_direction (side : Fin 4) :
    (referenceCornerComparisons.get side).traversal.initial.direction = axisDirections.get side := by
  have time := (referenceCornerComparisons.get side).start_eq.trans (reference_corner_unit side).1
  have endpoint : Path.value (referenceCornerEdges.get side) (1 : Rational)
      (referenceCornerComparisons.get side).interval.lower =
        (⟨(referenceFirsts.get side).re, (referenceFirsts.get side).im⟩ : Pair Rational 1) := by
    apply ((congrArg (Path.value (referenceCornerEdges.get side) (1 : Rational)) time).trans
      (reference_corner_value side 0)).trans
    apply Pair.ext <;> ring1
  have stored := congrArg Direction.value (referenceCornerComparisons.get side).traversal.initial.direction_eq
  change Direction.normalizedPair (Path.value (referenceCornerEdges.get side) (1 : Rational)
    (referenceCornerComparisons.get side).interval.lower) =
      (referenceCornerComparisons.get side).traversal.initial.direction.value at stored
  exact Direction.ext (stored.symm.trans ((congrArg Direction.normalizedPair endpoint).trans (axis_normalized side)))

/-- The actual terminal sample retains the same original successor ray used to construct that reference corner. -/
private theorem reference_terminal_direction (side : Fin 4) :
    (referenceCornerComparisons.get side).traversal.terminal.direction =
      axisDirections.get (successors.get side) := by
  have time := (referenceCornerComparisons.get side).stop_eq.trans (reference_corner_unit side).2
  have endpoint : Path.value (referenceCornerEdges.get side) (1 : Rational)
      (referenceCornerComparisons.get side).interval.upper =
        (⟨(referenceLasts.get side).re, (referenceLasts.get side).im⟩ : Pair Rational 1) := by
    apply ((congrArg (Path.value (referenceCornerEdges.get side) (1 : Rational)) time).trans
      (reference_corner_value side 1)).trans
    apply Pair.ext <;> ring1
  have stored := congrArg Direction.value (referenceCornerComparisons.get side).traversal.terminal.direction_eq
  change Direction.normalizedPair (Path.value (referenceCornerEdges.get side) (1 : Rational)
    (referenceCornerComparisons.get side).interval.upper) =
      (referenceCornerComparisons.get side).traversal.terminal.direction.value at stored
  have last := vectorOfFn_apply (fun side : Fin 4 => axes.get (successors.get side)) side
  change referenceLasts.get side = axes.get (successors.get side) at last
  have normalized : Direction.normalizedPair
      (⟨(referenceLasts.get side).re, (referenceLasts.get side).im⟩ : Pair Rational 1) =
        (axisDirections.get (successors.get side)).value := by
    rewrite [last]
    exact axis_normalized (successors.get side)
  exact Direction.ext (stored.symm.trans ((congrArg Direction.normalizedPair endpoint).trans normalized))

/-- Retain the original positive imaginary quarter as a scalar reading only after the actual reference scans exist. -/
private def quarter : Lifted (1 : Rational) := Lifted.positiveTurn (by decide) ⟨⟨0, 1⟩, by decide⟩

/-- The independent original parameter-mesh reference uses the positive Euclidean Gram form. -/
private def referenceForm : Gram Rational := Gram.ofCoefficients 1 0 1

/-- The actual reference form has true positive leading minors. -/
private theorem reference_positive : referenceForm.Positive := by constructor <;> decide

/-- The original chart's base Jacobian has the actual negative unit coordinate action. -/
private theorem base_matrix : Matrix2.RationalFunctions.eval
    (Point.environment (⟨0, 0⟩ : Point Rational)) expressions.jacobian = (⟨1, 0, 0, -1⟩ : Matrix2 Rational) := by
  rewrite [expressions.jacobian_eq]
  apply Matrix2.ext
  · change ((expressions.first.get 0).get 0).eval (environment (⟨0, 0⟩ : Canonical)) = 1
    exact (jacobian_first ⟨0, 0⟩).1.trans (by decide)
  · exact (jacobian_second ⟨0, 0⟩).1
  · exact (jacobian_first ⟨0, 0⟩).2
  · exact (jacobian_second ⟨0, 0⟩).2

/-- Retain the original evaluated base Jacobian once with its actual nonzero determinant. -/
private def baseMatrix : Matrix2.Invertible Rational :=
  let matrix := Matrix2.RationalFunctions.eval
    (Point.environment (⟨0, 0⟩ : Point Rational)) expressions.jacobian
  ⟨matrix, by
    change (Matrix2.RationalFunctions.eval
      (Point.environment (⟨0, 0⟩ : Point Rational)) expressions.jacobian).determinant ≠ 0
    rewrite [base_matrix]
    decide⟩

/-- The original base Jacobian pulls the same independent reference metric back to itself. -/
private theorem base_pullback : referenceForm.matrix = (referenceForm.pullback baseMatrix.matrix).matrix := by
  change referenceForm.matrix = (referenceForm.pullback
    (Matrix2.RationalFunctions.eval (Point.environment (⟨0, 0⟩ : Point Rational)) expressions.jacobian)).matrix
  rewrite [base_matrix]
  decide

/-- The positive source corner vectors have genuine nonzero orientation in their retained successor order. -/
private theorem source_corner_orientation (side : Fin 4) : 0 < Point.Determinant.positionDeterminant
    (Point.Vector.displacement (⟨0, 0⟩ : Point Rational) (vectors.get side))
    (Point.Vector.displacement (⟨0, 0⟩ : Point Rational) (vectors.get (successors.get side))) := by
  rcases side_cases side with rfl | rfl | rfl | rfl
  all_goals change (0 : Rational) < 2; decide

/-- Retain each original metric corner of the same four source-side vectors once. -/
private def sourceCorners : DependentVector (fun side : Fin 4 =>
    Metric.Corner referenceForm ⟨0, 0⟩ (vectors.get side) (vectors.get (successors.get side))) :=
  DependentVector.ofFn fun side => Metric.Corner.ofVertices referenceForm ⟨0, 0⟩
    (vectors.get side) (vectors.get (successors.get side)) (source_corner_orientation side)

/-- Each stored metric corner reads the same original outgoing physical-side displacement. -/
private theorem source_corner_left (side : Fin 4) : (sourceCorners.get side).left = vectors.get side := by
  rewrite [(sourceCorners.get side).left_eq]
  apply Point.ext <;> dsimp only [Point.Vector.displacement] <;> ring1

/-- Each stored terminal vector reads the same original successor occurrence. -/
private theorem source_corner_right (side : Fin 4) :
    (sourceCorners.get side).right = vectors.get (successors.get side) := by
  rewrite [(sourceCorners.get side).right_eq]
  apply Point.ext <;> dsimp only [Point.Vector.displacement] <;> ring1

/-- The original metric turn cache reads its genuine positive quarter before any target scan comparison. -/
private theorem source_corner_lifted (side : Fin 4) :
    (sourceCorners.get side).lifted reference_positive = quarter := by
  have turn : (sourceCorners.get side).turn = (⟨0, 2⟩ : Pair Rational referenceForm.determinant) := by
    rewrite [(sourceCorners.get side).turn_eq, source_corner_left, source_corner_right]
    rcases side_cases side with rfl | rfl | rfl | rfl
    all_goals apply Pair.ext <;> decide
  apply Lifted.ext
  · apply Direction.ext
    change Direction.normalizedPair (sourceCorners.get side).turn = _
    rewrite [turn]
    decide
  · rfl

/-- Actual negative sector geometry derives one signed clockwise quarter for each independent reference scan. -/
private theorem reference_corner_turn (side : Fin 4) :
    (referenceCornerComparisons.get side).traversal.turn = quarter.inverse := by
  let change := Pair.ParameterMap.identity referenceForm.determinant (by decide : (1 : Rational) ≠ 0)
  have positive : 0 < change.factor := by change (0 : Rational) < 1; decide
  have signed : change.factor = -baseMatrix.matrix.determinant := by
    change (1 : Rational) = -(Matrix2.RationalFunctions.eval
      (Point.environment (⟨0, 0⟩ : Point Rational)) expressions.jacobian).determinant
    rewrite [base_matrix]
    decide
  have first : (⟨(referenceFirsts.get side).re, (referenceFirsts.get side).im⟩ : Point Rational) =
      Point.Vector.transform baseMatrix.matrix (sourceCorners.get side).left := by
    rewrite [source_corner_left]
    exact (base_action side).symm
  have last : (⟨(referenceLasts.get side).re, (referenceLasts.get side).im⟩ : Point Rational) =
      Point.Vector.transform baseMatrix.matrix (sourceCorners.get side).right := by
    rewrite [source_corner_right]
    rewrite [show referenceLasts.get side = _ from vectorOfFn_apply _ side]
    exact (base_action (successors.get side)).symm
  have actual := Metric.Corner.pullback_comparison_turn reference_positive reference_positive
    (by decide) base_pullback change positive true signed (sourceCorners.get side)
    (referenceFirsts.get side) (referenceLasts.get side) first last
    (referenceCornerEdges.get side) (referenceCornerComparisons.get side)
    (fun time => congrArg (fun value : Pair Rational 1 => value.re) (reference_corner_value side time))
    (fun time => congrArg (fun value : Pair Rational 1 => value.im) (reference_corner_value side time))
    (reference_corner_unit side).1 (reference_corner_unit side).2
  change (referenceCornerComparisons.get side).traversal.turn =
    (Lifted.transport change positive reference_positive.2 ((sourceCorners.get side).lifted reference_positive)).inverse
    at actual
  rewrite [Lifted.transport_identity, source_corner_lifted] at actual
  exact actual

/-- The closed physical boundary keeps its four genuine original occurrence codes in their actual cyclic order. -/
private def word : List (Fin 4) := [0, 1, 2, 3]

/-- Fold each independently retained physical side once in the same original cyclic order. -/
private def physicalSides := Lifted.sum (by decide : (0 : Rational) < 1)
  (fun side => (comparisons.get side).traversal.turn) word

/-- Fold the four actual physical corner scans in their original successor order. -/
private def physicalCorners := Lifted.sum (by decide : (0 : Rational) < 1)
  (fun side => (cornerComparisons.get side).traversal.turn) word

/-- The complete retained physical tangent charge includes its actual side paths and genuine corner paths. -/
private def physicalCharge := Lifted.compose physicalSides physicalCorners

/-- The full reference charge retains both independent scan banks until geometry determines it. -/
private def referenceCharge := Lifted.compose
  (Lifted.sum (by decide : (0 : Rational) < 1) (fun side => (references.get side).traversal.turn) word)
  (Lifted.sum (by decide : (0 : Rational) < 1) (fun side => (referenceCornerComparisons.get side).traversal.turn) word)

/-- Whole-side quotient and signed affine-corner geometry identify the two complete boundary charges. -/
private theorem charge_reference : physicalCharge = referenceCharge :=
  congrArg₂ Lifted.compose
    (Lifted.sum_congr (by decide) word _ _ (fun side _member => side_turn_reference side))
    (Lifted.sum_congr (by decide) word _ _ (fun side _member => corner_turn_reference side))

/-- Independent scan geometry derives the negative complete reference turn from the actual clockwise ray sequence. -/
private theorem reference_clockwise : referenceCharge = (Lifted.fullTurn (by decide : (0 : Rational) < 1)).inverse := by
  have sides := Lifted.sum_congr (by decide : (0 : Rational) < 1) word
    (fun side => (references.get side).traversal.turn) (fun _ => Lifted.zero (by decide))
    (fun side _member => reference_turn_zero side)
  have corners := Lifted.sum_congr (by decide : (0 : Rational) < 1) word
    (fun side => (referenceCornerComparisons.get side).traversal.turn) (fun _ => quarter.inverse)
    (fun side _member => reference_corner_turn side)
  change Lifted.compose _ _ = _
  rewrite [sides, Lifted.sum_zero, Lifted.zero_compose, corners]
  change Lifted.compose quarter.inverse (Lifted.compose quarter.inverse
    (Lifted.compose quarter.inverse (Lifted.compose quarter.inverse (Lifted.zero (by decide))))) = _
  apply Lifted.ext
  · apply Direction.ext
    decide
  · decide

/-- The complete actual clockwise physical boundary has the derived negative full turn, preserving all eight scans. -/
private theorem physical_clockwise : physicalCharge = (Lifted.fullTurn (by decide : (0 : Rational) < 1)).inverse :=
  charge_reference.trans reference_clockwise

/-- The same actual side scans preserve their original raw indices through genuine quotient-position scaling. -/
private theorem side_raw_reference (side : Fin 4) :
    (preparations.get side).edge.doubledWinding = (referenceEdges.get side).doubledWinding :=
  (preparations.get side).raw_eq_of_position_scale (references.get side) (comparisons.get side)
    ((reference_interval side).trans (comparison_interval side).symm) (speeds side)
    (fun time inside => by rewrite [reference_interval] at inside; exact tangent_defined side time inside.1 inside.2)
    (fun time inside => by rewrite [reference_interval] at inside; exact speed_positive side time inside.1 inside.2)
    (fun time inside => by rewrite [reference_interval] at inside; exact position_scale side time inside.1 inside.2)

/-- Whole-reference constancy gives zero actual raw winding with the original endpoint phases. -/
private theorem reference_raw_zero (side : Fin 4) : (referenceEdges.get side).doubledWinding = 0 := by
  have raw := (references.get side).closed_raw_eq_four_mul
    ((reference_value side (referenceEdges.get side).stop).trans
      (reference_value side (referenceEdges.get side).start).symm)
  rewrite [reference_turn_zero] at raw
  exact raw.trans (by change (4 : Int) * 0 = 0; decide)

/-- Each actual corner raw index is derived from its retained axis phases and signed whole-reference turn. -/
private theorem reference_corner_raw (side : Fin 4) : (referenceCornerEdges.get side).doubledWinding =
    Cut.quarterPhase
      (Sign.ofCoordinate (axisDirections.get (successors.get side)).value.re)
      (Sign.ofCoordinate (axisDirections.get (successors.get side)).value.im) -
    Cut.quarterPhase
      (Sign.ofCoordinate (axisDirections.get side).value.re)
      (Sign.ofCoordinate (axisDirections.get side).value.im) +
    4 * (Lifted.compose (Lifted.positiveTurn (by decide) (axisDirections.get side)) quarter.inverse).winding := by
  have initial := (referenceCornerComparisons.get side).traversal.initial.quarterPhase_readback
  have terminal := (referenceCornerComparisons.get side).traversal.terminal.quarterPhase_readback
  rewrite [reference_initial_direction] at initial
  rewrite [reference_terminal_direction] at terminal
  rewrite [(referenceCornerComparisons.get side).start_eq] at initial
  rewrite [(referenceCornerComparisons.get side).stop_eq] at terminal
  have raw := (referenceCornerComparisons.get side).raw_eq_final_winding
  rewrite [initial, terminal, reference_initial_direction, reference_corner_turn] at raw
  exact raw

/-- The actual eight independently scanned boundary paths retain their derived clockwise raw charge minus four. -/
theorem physical_raw :
    ((preparations.get 0).edge.doubledWinding + (cornerEdges.get 0).doubledWinding) +
    ((preparations.get 1).edge.doubledWinding + (cornerEdges.get 1).doubledWinding) +
    ((preparations.get 2).edge.doubledWinding + (cornerEdges.get 2).doubledWinding) +
    ((preparations.get 3).edge.doubledWinding + (cornerEdges.get 3).doubledWinding) = -4 := by
  rewrite [side_raw_reference 0, side_raw_reference 1, side_raw_reference 2, side_raw_reference 3,
    corner_raw_reference 0, corner_raw_reference 1, corner_raw_reference 2, corner_raw_reference 3,
    reference_raw_zero, reference_raw_zero, reference_raw_zero, reference_raw_zero,
    reference_corner_raw, reference_corner_raw, reference_corner_raw, reference_corner_raw]
  decide

/-- The original parameter vertices are retained in the same two-triangle quadrilateral's actual vertex order. -/
private def sourceVertices : VectorData (Point Rational) 4 :=
  .cons ((sourcePoints 1).get 1) (.cons ((sourcePoints 0).get 0)
    (.cons ((sourcePoints 1).get 0) (.cons ((sourcePoints 1).get 2) .nil)))

/-- Read each actual physical side code as the same original bounded mesh boundary occurrence. -/
private def boundaryIndex (side : Fin 4) : Fin Quadrilateral.disk.boundary.length :=
  ⟨side.val, by change side.val < 4; exact side.isLt⟩

/-- Retain the original surface's actual traversal and exhaustive boundary cycles once. -/
private def boundaryComponents := BoundaryComponents.ofManifold Quadrilateral.surface

/-- The original checked boundary successor reads the same retained physical side-code successor.

Only the four original boundary-cell endpoint labels are computed. Actual
manifold endpoint incidence and their distinct starts identify the same
bounded successor; no path, turn or cycle count is supplied.
-/
private theorem boundary_next (side : Fin 4) :
    Quadrilateral.surface.nextBoundary (boundaryIndex side) = boundaryIndex (successors.get side) := by
  have retained := Quadrilateral.surface.nextBoundary_endpoints (boundaryIndex side)
  have labels : ∀ entry : Fin 4,
      (Quadrilateral.disk.boundary[(boundaryIndex entry).val]'(boundaryIndex entry).isLt).finish =
        (Quadrilateral.disk.boundary[(boundaryIndex (successors.get entry)).val]'
          (boundaryIndex (successors.get entry)).isLt).start := by decide
  have unique : ∀ first second : Fin Quadrilateral.disk.boundary.length,
      (Quadrilateral.disk.boundary[first.val]'first.isLt).start =
        (Quadrilateral.disk.boundary[second.val]'second.isLt).start → first = second := by decide
  exact unique _ _ (retained.trans (labels side))

/-- Original mesh boundary incidence identifies both actual parameter endpoints of every retained side. -/
private theorem source_boundary (side : Fin 4) :
    (sourcePoints 0).get side =
      sourceVertices.get (Quadrilateral.disk.boundary[(boundaryIndex side).val]'(boundaryIndex side).isLt).start ∧
    (sourcePoints 1).get side =
      sourceVertices.get (Quadrilateral.disk.boundary[(boundaryIndex side).val]'(boundaryIndex side).isLt).finish := by
  have all : ∀ side : Fin 4,
      (sourcePoints 0).get side =
        sourceVertices.get (Quadrilateral.disk.boundary[(boundaryIndex side).val]'(boundaryIndex side).isLt).start ∧
      (sourcePoints 1).get side =
        sourceVertices.get
          (Quadrilateral.disk.boundary[(boundaryIndex side).val]'(boundaryIndex side).isLt).finish := by
    decide
  exact all side

/-- Each original physical side is the actual chart image of its retained mesh endpoint pair. -/
private theorem physical_boundary (side : Fin 4) :
    (sideCurves.get side).curve.point 0 =
      (let point := map.eval
        (sourceVertices.get (Quadrilateral.disk.boundary[(boundaryIndex side).val]'(boundaryIndex side).isLt).start)
       (⟨point.x, point.y⟩ : Canonical)) ∧
    (sideCurves.get side).curve.point 1 =
      (let point := map.eval
        (sourceVertices.get (Quadrilateral.disk.boundary[(boundaryIndex side).val]'(boundaryIndex side).isLt).finish)
       (⟨point.x, point.y⟩ : Canonical)) :=
  ⟨(side_point side 0 (by decide) (by decide)).trans
    (congrArg (fun point : Point Rational => (⟨(map.eval point).x, (map.eval point).y⟩ : Canonical))
      (source_boundary side).1),
    (side_point side 1 (by decide) (by decide)).trans
    (congrArg (fun point : Point Rational => (⟨(map.eval point).x, (map.eval point).y⟩ : Canonical))
      (source_boundary side).2)⟩

/-- Both actual retained parameter triangles are genuinely positively oriented before reference construction. -/
private theorem reference_oriented (index : Fin 2) :
    0 < (FaceData.ofPlanar Quadrilateral.disk sourceVertices index referenceForm).area := by
  have all : ∀ index : Fin 2,
      0 < (FaceData.ofPlanar Quadrilateral.disk sourceVertices index referenceForm).area := by decide
  exact all index

/-- Construct the original independent mesh reference once from the same real vertex, link and incidence owners. -/
private def meshReference := Expression.PlanarReference.build 4 2 Quadrilateral.disk Quadrilateral.gluing
  Quadrilateral.orders Quadrilateral.surface sourceVertices referenceForm reference_positive reference_oriented

/-- The original independently constructed signed path derives its Euler reading from the retained checked links. -/
private theorem mesh_reference_turn : meshReference.path.original.turn =
    Lifted.integerTurns (by decide : (0 : Rational) < 1) Quadrilateral.disk.eulerCharacteristic :=
  meshReference.turn

/-- The original retained planar-reference type keeps the same mesh, positions and Gram parent. -/
private abbrev MeshReference := Expression.PlanarReference Quadrilateral.surface sourceVertices referenceForm

/-- Original face/corner occurrence codes retain the same independent quadrilateral mesh owner. -/
private abbrev MeshCorner := Purelib.Topology.Surface.Triangulation.Corner Quadrilateral.disk

/-- Exact original mapped-segment caches retain the same original reference family. -/
private abbrev MeshCornerBank (reference : MeshReference) :=
  reference.MappedSegments baseMatrix (1 : Rational)

/-- Retain the six independently scanned mapped corners of the same original mesh reference once. -/
private def mappedMeshCorners : MeshCornerBank meshReference :=
  meshReference.mappedSegments baseMatrix (1 : Rational) (by decide)

/-- The actual mapped face-corner bank retains the independent reference reading and its original link half-units. -/
private def MeshReading (reference : MeshReference) (bank : MeshCornerBank reference) : Prop :=
  Lifted.compose
    (Lifted.multiple (Lifted.halfTurn (by decide : (0 : Rational) < 1))
      (2 * (Quadrilateral.surface.interiorVertices.length : Int) +
        (Quadrilateral.surface.boundaryVertices.length : Int))).inverse
    (Lifted.sum (by decide : (0 : Rational) < 1)
      (fun occurrence => (reference.mappedSegmentAt bank occurrence).comparison.traversal.turn)
      reference.enumeration.faces).inverse = reference.path.original.turn.inverse

/-- Genuine original mapped segment caches derive the independent reference reading without a count premise. -/
private theorem mesh_reading (reference : MeshReference) (bank : MeshCornerBank reference) :
    MeshReading reference bank := by
  let change := Pair.ParameterMap.identity referenceForm.determinant (by decide : (1 : Rational) ≠ 0)
  have positive : 0 < change.factor := by change (0 : Rational) < 1; decide
  have signed : change.factor = -baseMatrix.matrix.determinant := by
    change (1 : Rational) = -(Matrix2.RationalFunctions.eval
      (Point.environment (⟨0, 0⟩ : Point Rational)) expressions.jacobian).determinant
    rewrite [base_matrix]
    decide
  have actual := reference.mapped_segments_vertex_sum referenceForm reference_positive (by decide) baseMatrix
    base_pullback change positive true signed bank
  change Lifted.compose
    (Lifted.multiple (Lifted.halfTurn (by decide : (0 : Rational) < 1))
      (2 * (Quadrilateral.surface.interiorVertices.length : Int) +
        (Quadrilateral.surface.boundaryVertices.length : Int))).inverse
    (Lifted.sum (by decide : (0 : Rational) < 1)
      (fun occurrence => (reference.mappedSegmentAt bank occurrence).comparison.traversal.turn)
      reference.enumeration.faces).inverse =
      (Lifted.transport change positive reference_positive.2 reference.path.original.turn).inverse at actual
  rewrite [Lifted.transport_identity] at actual
  exact actual

/-- The six actual cached mapped mesh corners retain that same original independent reference reading. -/
private theorem mapped_mesh_reference : MeshReading meshReference mappedMeshCorners :=
  mesh_reading meshReference mappedMeshCorners

/-- Fold the actual mapped corner scans once with the same original signed link half-unit weight. -/
private def mappedMeshCharge := Lifted.compose
  (Lifted.multiple (Lifted.halfTurn (by decide : (0 : Rational) < 1))
    (2 * (Quadrilateral.surface.interiorVertices.length : Int) +
      (Quadrilateral.surface.boundaryVertices.length : Int))).inverse
  (Lifted.sum (by decide : (0 : Rational) < 1)
    (fun occurrence => (meshReference.mappedSegmentAt mappedMeshCorners occurrence).comparison.traversal.turn)
    meshReference.enumeration.faces).inverse

/-- The actual mapped corner fold derives its signed Euler reading from the original independently built mesh. -/
private theorem mapped_mesh_euler : mappedMeshCharge = (Lifted.fullTurn (by decide : (0 : Rational) < 1)).inverse :=
  mapped_mesh_reference.trans (congrArg Lifted.inverse
    (mesh_reference_turn.trans (congrArg (Lifted.integerTurns (by decide : (0 : Rational) < 1))
      Quadrilateral.euler)))

/-- The actual first three saved physical paths retain the same side-corner-successor prefix. -/
private def physicalPrefix := Lifted.compose JacobianContraction.tangentComparison.traversal.turn
  (Lifted.compose Corner.physicalComparison.traversal.turn Successor.tangentComparison.traversal.turn)

/-- Retain the actual remaining five physical paths once in their original closed-boundary order. -/
private def physicalRemainder := Lifted.compose (cornerComparisons.get 1).traversal.turn
  (Lifted.compose (comparisons.get 2).traversal.turn
    (Lifted.compose (cornerComparisons.get 2).traversal.turn
      (Lifted.compose (comparisons.get 3).traversal.turn (cornerComparisons.get 3).traversal.turn)))

/-- The same original two filled side grids and intervening corner keep their actual reference prefix. -/
private def referencePrefix := Lifted.compose
  (Lifted.compose JacobianContraction.baseComparison.traversal.turn Corner.baseComparison.traversal.turn)
  Successor.baseComparison.traversal.turn

/-- The remaining reference path word retains each of its five independently scanned owners. -/
private def referenceRemainder := Lifted.compose (referenceCornerComparisons.get 1).traversal.turn
  (Lifted.compose (references.get 2).traversal.turn
    (Lifted.compose (referenceCornerComparisons.get 2).traversal.turn
      (Lifted.compose (references.get 3).traversal.turn (referenceCornerComparisons.get 3).traversal.turn)))

/-- Interleaving the same retained side and corner folds recovers the actual physical prefix and remainder. -/
private theorem physical_expansion : physicalCharge = Lifted.compose physicalPrefix physicalRemainder := by
  have interleaved := Lifted.sum_compose (by decide : (0 : Rational) < 1)
    (fun side => (comparisons.get side).traversal.turn) (fun side => (cornerComparisons.get side).traversal.turn) word
  apply interleaved.symm.trans
  dsimp only [word, Lifted.sum]
  change Lifted.compose
    (Lifted.compose JacobianContraction.tangentComparison.traversal.turn Corner.physicalComparison.traversal.turn)
    (Lifted.compose (Lifted.compose Successor.tangentComparison.traversal.turn
      (cornerComparisons.get 1).traversal.turn)
      (Lifted.compose (Lifted.compose (comparisons.get 2).traversal.turn (cornerComparisons.get 2).traversal.turn)
        (Lifted.compose (Lifted.compose (comparisons.get 3).traversal.turn (cornerComparisons.get 3).traversal.turn)
          (Lifted.zero (by decide))))) = _
  dsimp only [physicalPrefix, physicalRemainder]
  repeat rewrite [Lifted.compose_assoc]
  rewrite [Lifted.compose_zero]
  rfl

/-- The same ordered interleaving retains the original complete reference prefix and remainder. -/
private theorem reference_expansion : referenceCharge = Lifted.compose referencePrefix referenceRemainder := by
  have interleaved := Lifted.sum_compose (by decide : (0 : Rational) < 1)
    (fun side => (references.get side).traversal.turn)
    (fun side => (referenceCornerComparisons.get side).traversal.turn) word
  apply interleaved.symm.trans
  dsimp only [word, Lifted.sum]
  change Lifted.compose
    (Lifted.compose JacobianContraction.baseComparison.traversal.turn Corner.baseComparison.traversal.turn)
    (Lifted.compose (Lifted.compose Successor.baseComparison.traversal.turn
      (referenceCornerComparisons.get 1).traversal.turn)
      (Lifted.compose (Lifted.compose (references.get 2).traversal.turn
        (referenceCornerComparisons.get 2).traversal.turn)
        (Lifted.compose (Lifted.compose (references.get 3).traversal.turn
          (referenceCornerComparisons.get 3).traversal.turn) (Lifted.zero (by decide))))) = _
  dsimp only [referencePrefix, referenceRemainder]
  repeat rewrite [Lifted.compose_assoc]
  rewrite [Lifted.compose_zero]
  rfl

/-- Actual closed-boundary geometry derives the remaining connector telescope from the same retained filled prefix.

The original finite filled-grid fold already derives the prefix relation.
The complete independently scanned physical/reference bank supplies its
geometric continuation. Only genuine original connector terms remain;
no outer connector, reference winding or desired balance is assumed zero.
-/
theorem remaining_connector_turn : physicalRemainder =
    Lifted.compose JacobianContraction.firstComparison.traversal.turn
      (Lifted.compose Successor.topComparison.traversal.turn referenceRemainder) := by
  have initialReading : Lifted.compose JacobianContraction.firstComparison.traversal.turn
      (Lifted.compose physicalPrefix Successor.topComparison.traversal.turn) = referencePrefix := by
    dsimp only [physicalPrefix, referencePrefix]
    rewrite [Lifted.compose_assoc, Lifted.compose_assoc]
    exact Successor.joined_physical_turn
  have complete := physical_expansion.symm.trans (charge_reference.trans reference_expansion)
  rewrite [← initialReading] at complete
  have regroup (a p b r : Lifted (1 : Rational)) :
      Lifted.compose (Lifted.compose a (Lifted.compose p b)) r =
        Lifted.compose p (Lifted.compose a (Lifted.compose b r)) := by
    rewrite [Lifted.compose_assoc a _ r, Lifted.compose_assoc p b r,
      ← Lifted.compose_assoc a p (Lifted.compose b r), Lifted.compose_comm a p,
      Lifted.compose_assoc p a (Lifted.compose b r)]
    rfl
  exact Lifted.compose_left_cancel physicalPrefix physicalRemainder
    (Lifted.compose JacobianContraction.firstComparison.traversal.turn
      (Lifted.compose Successor.topComparison.traversal.turn referenceRemainder))
    (complete.trans (regroup JacobianContraction.firstComparison.traversal.turn physicalPrefix
      Successor.topComparison.traversal.turn referenceRemainder))

namespace Domain

/-- Read the four original affine source-side starts once before constructing the missing domain contractions. -/
private def starts : VectorData Canonical 4 :=
  let actual := sourcePoints 0
  vectorOfFn fun side => (⟨(actual.get side).x, (actual.get side).y⟩ : Canonical)

/-- Read the four original source-side finishes once in the same retained physical occurrence order. -/
private def finishes : VectorData Canonical 4 :=
  let actual := sourcePoints 1
  vectorOfFn fun side => (⟨(actual.get side).x, (actual.get side).y⟩ : Canonical)

/-- Retain both saved tangent contractions and construct only the two missing original Jacobian-vector expressions. -/
private def directions : VectorData RationalMap 4 :=
  .cons JacobianContraction.direction (.cons Successor.direction
    (.cons (expressions.tangent (vectors.get 2)) (.cons (expressions.tangent (vectors.get 3)) .nil)))

/-- Retain both original source contractions and construct only the two missing maps from the same endpoint bank. -/
private def parameters : VectorData RationalMap 4 :=
  .cons JacobianContraction.parameters (.cons Successor.parameters
    (.cons (Contraction.map (⟨0, 0⟩ : Canonical) (starts.get 2) (finishes.get 2))
      (.cons (Contraction.map (⟨0, 0⟩ : Canonical) (starts.get 3) (finishes.get 3)) .nil)))

/-- Adopt both saved original parameter sources and clear only the two missing source-map coordinate banks. -/
private def parameterSources : DependentVector (fun side => Source (Point.environment (parameters.get side))) :=
  .cons JacobianContraction.parameterSource (.cons Successor.parameterSource
    (.cons (Source.ofCoordinates (Point.environment (parameters.get 2)))
      (.cons (Source.ofCoordinates (Point.environment (parameters.get 3))) .nil)))

/-- Retain both original composed tangent fields and compute only the two missing literal map compositions. -/
private def results : VectorData RationalMap 4 :=
  .cons JacobianContraction.result (.cons Successor.result
    (.cons ((directions.get 2).compose (parameters.get 2))
      (.cons ((directions.get 3).compose (parameters.get 3)) .nil)))

/-- Both saved composition certificates and the two new literal constructors keep their exact original parents. -/
private def realizations : DependentVector (fun side => MapRealization
    (directions.get side) (parameters.get side) (parameterSources.get side) (results.get side)) :=
  .cons JacobianContraction.realization (.cons Successor.realization
    (.cons (.ofOriginal (directions.get 2) (parameters.get 2) (parameterSources.get 2) (results.get 2) rfl)
      (.cons (.ofOriginal (directions.get 3) (parameters.get 3) (parameterSources.get 3) (results.get 3) rfl) .nil)))

/-- Retain both existing composed clearing sources and build only the two missing actual quotient sources. -/
private def sources : DependentVector (fun side => Source (Point.environment (results.get side))) :=
  .cons JacobianContraction.source (.cons Successor.source
    (.cons (Source.ofCoordinates (Point.environment (results.get 2)))
      (.cons (Source.ofCoordinates (Point.environment (results.get 3))) .nil)))

/-- Adopt both existing squared-coordinate banks and clear only the two missing retained source banks. -/
private def coordinates : VectorData (VectorData (Sparse Rational 2) 2) 4 :=
  .cons JacobianContraction.coordinates (.cons Successor.coordinates
    (.cons (sources.get 2).squareCoordinates (.cons (sources.get 3).squareCoordinates .nil)))

/-- Retain both saved horizontal budgets and compute only the two missing budgets on their same actual tables. -/
private def horizontalBounds : VectorData Horner 4 :=
  .cons JacobianContraction.horizontalBounds (.cons Successor.horizontalBounds
    (.cons (Sparse.Bounds.bounds (coordinates.get 2 0) Box.unit.normSqBound)
      (.cons (Sparse.Bounds.bounds (coordinates.get 3 0) Box.unit.normSqBound) .nil)))

/-- Retain both saved vertical budgets and compute only the two missing budgets on their distinct actual tables. -/
private def verticalBounds : VectorData Horner 4 :=
  .cons JacobianContraction.verticalBounds (.cons Successor.verticalBounds
    (.cons (Sparse.Bounds.bounds (coordinates.get 2 1) Box.unit.normSqBound)
      (.cons (Sparse.Bounds.bounds (coordinates.get 3 1) Box.unit.normSqBound) .nil)))

/-- Every captured source-side start is inside the same retained original source box. -/
private theorem starts_inside (side : Fin 4) : box.Contains (starts.get side) := by
  have all : ∀ side : Fin 4, box.Contains (starts.get side) := by decide
  exact all side

/-- Every captured source-side finish is inside that same source box. -/
private theorem finishes_inside (side : Fin 4) : box.Contains (finishes.get side) := by
  have all : ∀ side : Fin 4, box.Contains (finishes.get side) := by decide
  exact all side

/-- Each retained direction is the original Jacobian contraction on its same physical source displacement. -/
private theorem direction_original (side : Fin 4) : directions.get side = expressions.tangent (vectors.get side) := by
  rcases side_cases side with rfl | rfl | rfl | rfl <;> rfl

/-- All four retained parameter maps contract their actual source endpoint pairs toward the same original base point. -/
private theorem parameters_original (side : Fin 4) : parameters.get side =
    Contraction.map (⟨0, 0⟩ : Canonical) (starts.get side) (finishes.get side) := by
  rcases side_cases side with rfl | rfl | rfl | rfl
  · apply congrArg₂ (Contraction.map (⟨0, 0⟩ : Canonical)) <;> apply Canonical.ext <;> decide
  · apply congrArg₂ (Contraction.map (⟨0, 0⟩ : Canonical)) <;> apply Canonical.ext <;> decide
  · rfl
  · rfl

/-- Every result keeps the literal composition of its same retained direction and parameter-map parents. -/
private theorem results_original (side : Fin 4) : results.get side =
    (directions.get side).compose (parameters.get side) := by
  rcases side_cases side with rfl | rfl | rfl | rfl <;> rfl

/-- Every retained polynomial coordinate pair is the original square-clearing cache of its same actual source. -/
private theorem coordinates_original (side : Fin 4) : coordinates.get side = (sources.get side).squareCoordinates := by
  rcases side_cases side with rfl | rfl | rfl | rfl <;> rfl

/-- Each horizontal Horner budget retains its actual coordinate table and same original unit-box bound. -/
private theorem horizontal_original (side : Fin 4) : horizontalBounds.get side =
    Sparse.Bounds.bounds (coordinates.get side 0) Box.unit.normSqBound := by
  rcases side_cases side with rfl | rfl | rfl | rfl <;> rfl

/-- Each distinct vertical budget retains its own coordinate table and original bound. -/
private theorem vertical_original (side : Fin 4) : verticalBounds.get side =
    Sparse.Bounds.bounds (coordinates.get side 1) Box.unit.normSqBound := by
  rcases side_cases side with rfl | rfl | rfl | rfl <;> rfl

/-- Every supplied tangent expression has its actual original Jacobian-entry denominator products. -/
private theorem direction_denominator (side : Fin 4) (point : Point Rational) :
    (directions.get side).x.denominator.eval (Point.environment point) = (1 + point.x) ^ 4 ∧
      (directions.get side).y.denominator.eval (Point.environment point) = 1 := by
  rewrite [direction_original side]
  have current := expressions.tangent_denominators (vectors.get side) point
  have previous := expressions.tangent_denominators (⟨1, 0⟩ : Point Rational) point
  have original := JacobianContraction.direction_denominator point
  exact ⟨current.1.trans (previous.1.symm.trans original.1),
    current.2.trans (previous.2.symm.trans original.2)⟩

/-- Every actual shared denominator retains its genuine fourth-power reading at its same contracted source point. -/
private theorem denominator_value (side : Fin 4) (point : Canonical) :
    (sources.get side).denominator.eval (Point.environment (⟨point.re, point.im⟩ : Point Rational)) =
      (1 + (Contraction.point ⟨0, 0⟩ (starts.get side) (finishes.get side) point).re) ^ 4 := by
  let input : Point Rational := ⟨point.re, point.im⟩
  have units := Contraction.denominator (⟨0, 0⟩ : Canonical) (starts.get side) (finishes.get side) input
  rewrite [← parameters_original side] at units
  have first := compose_denominator_of_unit_coordinates (directions.get side).x
    (Point.environment (parameters.get side)) (Point.environment input) units
  have second := compose_denominator_of_unit_coordinates (directions.get side).y
    (Point.environment (parameters.get side)) (Point.environment input) units
  have firstReading := Sparse.eval_congr (directions.get side).x.denominator _ _
    (fun axis => ((parameters.get side).coordinate_eval input axis).symm)
  have secondReading := Sparse.eval_congr (directions.get side).y.denominator _ _
    (fun axis => ((parameters.get side).coordinate_eval input axis).symm)
  rewrite [(sources.get side).denominator_eq, Sparse.eval_mul, Point.environment_zero, Point.environment_one,
    results_original side]
  change ((directions.get side).x.compose (Point.environment (parameters.get side))).denominator.eval
      (Point.environment input) *
    ((directions.get side).y.compose (Point.environment (parameters.get side))).denominator.eval
      (Point.environment input) = _
  rewrite [first, second, firstReading, secondReading,
    (direction_denominator side ((parameters.get side).eval input)).1,
    (direction_denominator side ((parameters.get side).eval input)).2]
  have parameterReading := Contraction.eval (⟨0, 0⟩ : Canonical) (starts.get side) (finishes.get side) point
  rewrite [← parameters_original side] at parameterReading
  rewrite [parameterReading]
  exact Fraction.Field.mul_one_direct _

/-- Genuine whole-box coverage derives one uniform positive squared denominator floor for all retained side fields. -/
private theorem denominator_lower (side : Fin 4) (point : Canonical) (unit : Box.unit.Contains point) :
    (1 : Rational) ≤ (sources.get side).denominator.eval
      (Point.environment (⟨point.re, point.im⟩ : Point Rational)) ^ 2 := by
  have inside := Contraction.inside box (⟨0, 0⟩ : Canonical) (starts.get side) (finishes.get side)
    (by decide) (starts_inside side) (finishes_inside side) point unit
  have linear := (linear_bounds _ inside).1
  have fourth : (1 : Rational) ≤
      (1 + (Contraction.point ⟨0, 0⟩ (starts.get side) (finishes.get side) point).re) ^ 4 :=
    (show (1 : Rational) = 1 ^ 4 by decide).trans_le
      (Arithmetic.pow_le_pow_direct (by decide) linear 4)
  rewrite [denominator_value]
  exact (show (1 : Rational) = 1 ^ 2 by decide).trans_le
    (Arithmetic.pow_le_pow_direct (by decide) fourth 2)

/-- The shared numerical payment retains the original determinant, vector and entry budgets of both saved grids. -/
private def floor : Rational := 1 ^ 2 * ((1 / 16) * 1 / 2)

/-- Each prepared side grid retains its same coordinate, coefficient and positive-floor parents. -/
private abbrev Prepared (side : Fin 4) :=
  {retained : Grid.Prepared Box.unit (coordinates.get side 0) (coordinates.get side 1)
      (horizontalBounds.get side) (verticalBounds.get side) floor // Grid.CanonicalVertices retained}

/-- Actual original map and coefficient bounds give every same-table side field its true whole-unit squared floor. -/
private theorem field_floor (side : Fin 4) : Grid.ImageFloor
    (coordinates.get side 0) (coordinates.get side 1) Box.unit floor :=
  Grid.Jacobian.image_floor expressions box (⟨0, 0⟩ : Canonical) (starts.get side) (finishes.get side)
    (vectors.get side) (by decide) (starts_inside side) (finishes_inside side)
    (directions.get side) (parameters.get side) (results.get side) (direction_original side)
    (parameters_original side) (parameterSources.get side) (realizations.get side) (sources.get side)
    (coordinates.get side) (coordinates_original side) 1 (1 / 16) 1 2
    (by decide) (by decide) (by decide) (by decide) (vector_floor side) bounds (denominator_lower side)

/-- Construct a missing domain grid using the same cached scalar floor and original coordinate/Horner banks. -/
private def newPrepared (side : Fin 4) : Prepared side :=
  let actualCoordinates := coordinates.get side
  let actualHorizontal := horizontalBounds.get side
  let actualVertical := verticalBounds.get side
  let paid := floor
  let positive : 0 < paid := by decide
  let uniform := field_floor side
  let retained := Grid.ofBounds Box.unit (actualCoordinates 0) (actualCoordinates 1)
    actualHorizontal actualVertical (horizontal_original side) (vertical_original side) paid positive uniform
  ⟨retained, Grid.ofBounds_vertices Box.unit (actualCoordinates 0) (actualCoordinates 1)
    actualHorizontal actualVertical (horizontal_original side) (vertical_original side) paid positive uniform⟩

/-- Retain both original prepared side grids and construct exactly the two missing same-field preparations. -/
private def prepared : DependentVector Prepared :=
  .cons JacobianContraction.prepared (.cons Successor.prepared
    (.cons (newPrepared 2) (.cons (newPrepared 3) .nil)))

/-- Adopt both original filled side grids and fill only the two missing actual prepared fields once. -/
private def fillings : DependentVector (fun side => Grid.Filled (prepared.get side).val) :=
  .cons JacobianContraction.filled (.cons Successor.filled
    (.cons (Grid.fill (prepared.get 2).val (show Box.unit.Proper from ⟨by decide, by decide⟩))
      (.cons (Grid.fill (prepared.get 3).val (show Box.unit.Proper from ⟨by decide, by decide⟩)) .nil)))

/-- The same retained grid incidence and leaf scans derive zero full boundary turn for every actual domain homotopy. -/
private theorem boundary_turn_zero (side : Fin 4) :
    Lifted.sum (by decide : (0 : Rational) < 1)
      (fun slot => (comparison (fillings.get side).originalComparisons slot).traversal.turn)
      (Slot.boundaryOccurrences (fillings.get side).realization.mesh.triangulation) = Lifted.zero (by decide) :=
  Grid.boundary_turn_zero (prepared.get side).val (fillings.get side).realization.mesh
    (fillings.get side).realization.gluing (fillings.get side).realization.incidence
    (fillings.get side).originalPaths (fillings.get side).pathReadback
    (fillings.get side).originalComparisons (fillings.get side).comparisonReadback (prepared.get side).property

/-- The retained unit restrictions use the original lower, physical, upper and increasing raw-reference starts. -/
private def unitStarts : VectorData Canonical 4 :=
  .cons ⟨0, 0⟩ (.cons ⟨1, 0⟩ (.cons ⟨1, 1⟩ (.cons ⟨0, 0⟩ .nil)))

/-- The same unit restrictions retain their actual ordered finishes, with the raw reference before reversal. -/
private def unitFinishes : VectorData Canonical 4 :=
  .cons ⟨1, 0⟩ (.cons ⟨1, 1⟩ (.cons ⟨0, 1⟩ (.cons ⟨0, 1⟩ .nil)))

/-- Every retained restriction start belongs to its original unit parameter box. -/
private theorem unit_start_inside (part : Fin 4) : Box.unit.Contains (unitStarts.get part) := by
  have all : ∀ part : Fin 4, Box.unit.Contains (unitStarts.get part) := by decide
  exact all part

/-- Every same restriction finish belongs to the original unit parameter box. -/
private theorem unit_finish_inside (part : Fin 4) : Box.unit.Contains (unitFinishes.get part) := by
  have all : ∀ part : Fin 4, Box.unit.Contains (unitFinishes.get part) := by decide
  exact all part

/-- Materialize the four actual original restrictions once from one supplied polynomial coordinate bank. -/
private def restrictionEdges (actual : VectorData (Sparse Rational 2) 2) : VectorData ScanEdge 4 :=
  let horizontal := actual 0
  let vertical := actual 1
  vectorOfFn fun part => Grid.segment horizontal vertical (unitStarts.get part) (unitFinishes.get part)

/-- Each materialized restriction retains its same original polynomial tables and actual endpoint pair. -/
private theorem restrictionEdges_get (actual : VectorData (Sparse Rational 2) 2) (part : Fin 4) :
    (restrictionEdges actual).get part = Grid.segment (actual 0) (actual 1)
      (unitStarts.get part) (unitFinishes.get part) := by
  dsimp only [restrictionEdges]
  exact vectorOfFn_apply
    (fun entry : Fin 4 => Grid.segment (actual 0) (actual 1) (unitStarts.get entry) (unitFinishes.get entry)) part

/-- Each supplied original restriction has its genuine same unit interval. -/
private theorem restriction_unit (actual : VectorData (Sparse Rational 2) 2) (edges : VectorData ScanEdge 4)
    (original : ∀ part, edges.get part = Grid.segment (actual 0) (actual 1)
      (unitStarts.get part) (unitFinishes.get part)) (part : Fin 4) :
    (edges.get part).start = 0 ∧ (edges.get part).stop = 1 := by
  have unit := Grid.segment_unit (actual 0) (actual 1) (unitStarts.get part) (unitFinishes.get part)
  exact ⟨(congrArg (fun edge : ScanEdge => edge.start) (original part)).trans unit.1,
    (congrArg (fun edge : ScanEdge => edge.stop) (original part)).trans unit.2⟩

/-- A supplied retained restriction reads its genuine whole parameter-side image, including the raw left orientation. -/
private theorem restriction_boundary_value (actual : VectorData (Sparse Rational 2) 2)
    (edges : VectorData ScanEdge 4)
    (original : ∀ part, edges.get part = Grid.segment (actual 0) (actual 1)
      (unitStarts.get part) (unitFinishes.get part)) (part : Fin 4) (time : Rational) :
    Path.value (edges.get part) (1 : Rational) time =
      let point := Affine.line (Corners.sideStart Box.unit part)
        (Corners.sideFinish Box.unit part - Corners.sideStart Box.unit part)
        (if part.val = 3 then 1 - time else time)
      let pointImage := Grid.image (actual 0) (actual 1) point
      (⟨pointImage.x, pointImage.y⟩ : Pair Rational 1) := by
  have reading := (congrArg (fun edge : ScanEdge => Path.value edge (1 : Rational) time)
    (original part)).trans
      (Grid.segment_value (actual 0) (actual 1) (unitStarts.get part) (unitFinishes.get part) time)
  rcases side_cases part with rfl | rfl | rfl | rfl
  · exact reading
  · exact reading
  · exact reading
  · have reflected : Affine.line (⟨0, 0⟩ : Canonical) (⟨0, 1⟩ - ⟨0, 0⟩) time =
        Affine.line (⟨0, 1⟩ : Canonical) (⟨0, 0⟩ - ⟨0, 1⟩) (1 - time) := by
      apply Canonical.ext
      all_goals
        dsimp only [Affine.line]
        simp only [add_re, add_im, sub_re, sub_im, mul_re, mul_im, ofCoordinate_re, ofCoordinate_im]
        ring1
    exact reading.trans (congrArg (fun point : Canonical =>
      (⟨(Grid.image (actual 0) (actual 1) point).x,
        (Grid.image (actual 0) (actual 1) point).y⟩ : Pair Rational 1)) reflected)

/-- A supplied unit restriction keeps the exact interval of its same independent comparison. -/
private theorem restriction_interval (actual : VectorData (Sparse Rational 2) 2)
    (edges : VectorData ScanEdge 4)
    (original : ∀ part, edges.get part = Grid.segment (actual 0) (actual 1)
      (unitStarts.get part) (unitFinishes.get part)) (part : Fin 4)
    (compared : Comparison (edges.get part) (1 : Rational)) :
    compared.interval.lower = 0 ∧ compared.interval.upper = 1 :=
  ⟨compared.start_eq.trans (restriction_unit actual edges original part).1,
    compared.stop_eq.trans (restriction_unit actual edges original part).2⟩

/-- The lower retained restriction reads its actual radial coordinate, without reconstructing its polynomial edge. -/
private theorem restriction_bottom_value (actual : VectorData (Sparse Rational 2) 2)
    (edges : VectorData ScanEdge 4)
    (original : ∀ part, edges.get part = Grid.segment (actual 0) (actual 1)
      (unitStarts.get part) (unitFinishes.get part)) (time : Rational) :
    Path.value (edges.get 0) (1 : Rational) time =
      (⟨(Grid.image (actual 0) (actual 1) ⟨time, 0⟩).x,
        (Grid.image (actual 0) (actual 1) ⟨time, 0⟩).y⟩ : Pair Rational 1) := by
  have reading := restriction_boundary_value actual edges original 0 time
  have parameter : Affine.line (⟨0, 0⟩ : Canonical) (⟨1, 0⟩ - ⟨0, 0⟩) time = ⟨time, 0⟩ := by
    apply Canonical.ext
    all_goals
      dsimp only [Affine.line]
      simp only [add_re, add_im, sub_re, sub_im, mul_re, mul_im, ofCoordinate_re, ofCoordinate_im]
      ring1
  exact reading.trans (congrArg (fun point : Canonical =>
    (⟨(Grid.image (actual 0) (actual 1) point).x,
      (Grid.image (actual 0) (actual 1) point).y⟩ : Pair Rational 1)) parameter)

/-- The upper retained restriction keeps its descending radial parameter in the original image. -/
private theorem restriction_top_value (actual : VectorData (Sparse Rational 2) 2)
    (edges : VectorData ScanEdge 4)
    (original : ∀ part, edges.get part = Grid.segment (actual 0) (actual 1)
      (unitStarts.get part) (unitFinishes.get part)) (time : Rational) :
    Path.value (edges.get 2) (1 : Rational) time =
      (⟨(Grid.image (actual 0) (actual 1) ⟨1 - time, 1⟩).x,
        (Grid.image (actual 0) (actual 1) ⟨1 - time, 1⟩).y⟩ : Pair Rational 1) := by
  have reading := restriction_boundary_value actual edges original 2 time
  have parameter : Affine.line (⟨1, 1⟩ : Canonical) (⟨0, 1⟩ - ⟨1, 1⟩) time = ⟨1 - time, 1⟩ := by
    apply Canonical.ext
    all_goals
      dsimp only [Affine.line]
      simp only [add_re, add_im, sub_re, sub_im, mul_re, mul_im, ofCoordinate_re, ofCoordinate_im]
      ring1
  exact reading.trans (congrArg (fun point : Canonical =>
    (⟨(Grid.image (actual 0) (actual 1) point).x,
      (Grid.image (actual 0) (actual 1) point).y⟩ : Pair Rational 1)) parameter)

/-- The right retained restriction reads its actual physical parameter, without reconstructing its polynomial edge. -/
private theorem restriction_right_value (actual : VectorData (Sparse Rational 2) 2)
    (edges : VectorData ScanEdge 4)
    (original : ∀ part, edges.get part = Grid.segment (actual 0) (actual 1)
      (unitStarts.get part) (unitFinishes.get part)) (time : Rational) :
    Path.value (edges.get 1) (1 : Rational) time =
      (⟨(Grid.image (actual 0) (actual 1) ⟨1, time⟩).x,
        (Grid.image (actual 0) (actual 1) ⟨1, time⟩).y⟩ : Pair Rational 1) := by
  have reading := restriction_boundary_value actual edges original 1 time
  have parameter : Affine.line (⟨1, 0⟩ : Canonical) (⟨1, 1⟩ - ⟨1, 0⟩) time = ⟨1, time⟩ := by
    apply Canonical.ext
    all_goals
      dsimp only [Affine.line]
      simp only [add_re, add_im, sub_re, sub_im, mul_re, mul_im, ofCoordinate_re, ofCoordinate_im]
      ring1
  exact reading.trans (congrArg (fun point : Canonical =>
    (⟨(Grid.image (actual 0) (actual 1) point).x,
      (Grid.image (actual 0) (actual 1) point).y⟩ : Pair Rational 1)) parameter)

/-- The retained raw reference reads its increasing base-ray parameter without rebuilding its polynomial edge. -/
private theorem restriction_raw_value (actual : VectorData (Sparse Rational 2) 2)
    (edges : VectorData ScanEdge 4)
    (original : ∀ part, edges.get part = Grid.segment (actual 0) (actual 1)
      (unitStarts.get part) (unitFinishes.get part)) (time : Rational) :
    Path.value (edges.get 3) (1 : Rational) time =
      (⟨(Grid.image (actual 0) (actual 1) ⟨0, time⟩).x,
        (Grid.image (actual 0) (actual 1) ⟨0, time⟩).y⟩ : Pair Rational 1) := by
  have reading := (congrArg (fun edge : ScanEdge => Path.value edge (1 : Rational) time) (original 3)).trans
    (Grid.segment_value (actual 0) (actual 1) (unitStarts.get 3) (unitFinishes.get 3) time)
  have parameter : Affine.line (⟨0, 0⟩ : Canonical) (⟨0, 1⟩ - ⟨0, 0⟩) time = ⟨0, time⟩ := by
    apply Canonical.ext
    all_goals
      dsimp only [Affine.line]
      simp only [add_re, add_im, sub_re, sub_im, mul_re, mul_im, ofCoordinate_re, ofCoordinate_im]
      ring1
  exact reading.trans (congrArg (fun point : Canonical =>
    (⟨(Grid.image (actual 0) (actual 1) point).x,
      (Grid.image (actual 0) (actual 1) point).y⟩ : Pair Rational 1)) parameter)

/-- Scan the same four supplied restrictions once from their true original whole-field floor. -/
private def restrictionComparisons (actual : VectorData (Sparse Rational 2) 2) (edges : VectorData ScanEdge 4)
    (original : ∀ part, edges.get part = Grid.segment (actual 0) (actual 1)
      (unitStarts.get part) (unitFinishes.get part))
    (paid : Rational) (positive : 0 < paid) (uniform : Grid.ImageFloor (actual 0) (actual 1) Box.unit paid) :
    DependentVector (fun part => Comparison (edges.get part) (1 : Rational)) :=
  let horizontal := actual 0
  let vertical := actual 1
  .ofFn fun part =>
    let edge := edges.get part
    let proper : edge.start < edge.stop := by
      rewrite [(restriction_unit actual edges original part).1, (restriction_unit actual edges original part).2]
      decide
    Comparison.scan edge (by decide) proper
      (Grid.segment_clearance horizontal vertical Box.unit (unitStarts.get part) (unitFinishes.get part)
        edge (original part) proper (unit_start_inside part) (unit_finish_inside part) paid positive uniform)

/-- Adopt both saved four-edge words and construct only the missing whole-side restrictions. -/
private def edges : VectorData (VectorData ScanEdge 4) 4 :=
  .cons (.cons JacobianContraction.firstEdge (.cons JacobianContraction.terminalEdge
    (.cons JacobianContraction.topEdge (.cons JacobianContraction.baseEdge .nil))))
  (.cons (.cons Successor.bottomEdge (.cons Successor.terminalEdge
    (.cons Successor.topEdge (.cons Successor.baseEdge .nil))))
    (.cons (restrictionEdges (coordinates.get 2)) (.cons (restrictionEdges (coordinates.get 3)) .nil)))

/-- Every retained whole-side edge is its actual original polynomial restriction, including both saved words. -/
private theorem edges_original (side part : Fin 4) : (edges.get side).get part =
    Grid.segment (coordinates.get side 0) (coordinates.get side 1)
      (unitStarts.get part) (unitFinishes.get part) := by
  rcases side_cases side with rfl | rfl | rfl | rfl
  · rcases side_cases part with rfl | rfl | rfl | rfl <;> rfl
  · rcases side_cases part with rfl | rfl | rfl | rfl <;> rfl
  · exact restrictionEdges_get (coordinates.get 2) part
  · exact restrictionEdges_get (coordinates.get 3) part

/-- A whole-side comparison view retains every original edge owner and bounded part index. -/
private abbrev WholeComparisons (side : Fin 4) :=
  DependentVector (fun part => Comparison ((edges.get side).get part) (1 : Rational))

/-- Keep all eight saved whole-side scans and scan only the eight missing retained restrictions once. -/
private def comparisons : DependentVector WholeComparisons :=
  .cons (.cons JacobianContraction.firstComparison (.cons JacobianContraction.terminalComparison
    (.cons JacobianContraction.topComparison (.cons JacobianContraction.baseComparison .nil))))
  (.cons (.cons Successor.bottomComparison (.cons Successor.terminalComparison
    (.cons Successor.topComparison (.cons Successor.baseComparison .nil))))
    (.cons (restrictionComparisons (coordinates.get 2) (edges.get 2) (edges_original 2)
      floor (by decide) (field_floor 2))
      (.cons (restrictionComparisons (coordinates.get 3) (edges.get 3) (edges_original 3)
        floor (by decide) (field_floor 3)) .nil)))

/-- Keep both original raw reversals and adopt only the two missing same-comparison reverse traversals. -/
private def backwards : DependentVector (fun side => Reversal ((edges.get side).get 3).reverse (1 : Rational)) :=
  .cons JacobianContraction.baseBackward (.cons Successor.baseBackward
    (.cons (Reversal.ofComparison ((comparisons.get 2).get 3))
      (.cons (Reversal.ofComparison ((comparisons.get 3).get 3)) .nil)))

/-- Retain both original side decompositions and compute only the two missing actual prepared-grid decompositions. -/
private def decompositions : DependentVector (fun side =>
    PreparedBoxPartitions.SideDecomposition ((prepared.get side).val).actualDepth) :=
  .cons JacobianContraction.sideDecomposition (.cons Successor.sideDecomposition
    (.cons (PreparedBoxPartitions.decomposeSides ((prepared.get 2).val).actualDepth)
      (.cons (PreparedBoxPartitions.decomposeSides ((prepared.get 3).val).actualDepth) .nil)))

/-- Every retained decomposition has its same original constructor provenance. -/
private theorem decomposed (side : Fin 4) : decompositions.get side =
    PreparedBoxPartitions.decomposeSides ((prepared.get side).val).actualDepth := by
  rcases side_cases side with rfl | rfl | rfl | rfl <;> rfl

/-- Keep both original four-code words and compute only the missing same-preparation side inventories. -/
private def codes : DependentVector (fun side =>
    VectorData (List (Fin ((prepared.get side).val).leaves.length)) 4) :=
  .cons JacobianContraction.sideCodes (.cons Successor.sideCodes
    (.cons (Grid.sideIndices (prepared.get 2).val (decompositions.get 2))
      (.cons (Grid.sideIndices (prepared.get 3).val (decompositions.get 3)) .nil)))

/-- Each retained code bank is the original side-index computation on its same supplied decomposition. -/
private theorem codes_original (side : Fin 4) : codes.get side =
    Grid.sideIndices (prepared.get side).val (decompositions.get side) := by
  rcases side_cases side with rfl | rfl | rfl | rfl <;> rfl

/-- Every code word retains its genuine original ordered boundary-leaf readback. -/
private theorem codes_readback (side part : Fin 4) : (codes.get side) part =
    Grid.boundaryIndices (prepared.get side).val part :=
  (congrArg (fun bank : VectorData (List (Fin ((prepared.get side).val).leaves.length)) 4 => bank part)
    (codes_original side)).trans
      (Grid.sideIndices_original (prepared.get side).val (decompositions.get side) (decomposed side) part)

/-- A slot-word view keeps the same filled triangulation and original bounded boundary indices. -/
private abbrev SlotWords (side : Fin 4) :=
  VectorData (List (Fin (fillings.get side).realization.mesh.triangulation.boundary.length)) 4

/-- Compute a missing slot word using its same stored preparation, filling and actual side-code bank. -/
private def newSlots (side : Fin 4) : SlotWords side :=
  let actual := prepared.get side
  let filled := fillings.get side
  let saved := codes.get side
  @Grid.boundarySlots Box.unit (coordinates.get side 0) (coordinates.get side 1)
    (horizontalBounds.get side) (verticalBounds.get side) floor actual.val filled.realization.mesh
    filled.realization.gluing filled.realization.incidence
    ⟨by decide, by decide⟩ actual.property saved (codes_readback side)

/-- Adopt both original boundary-slot words and select only the missing actual checked occurrences once. -/
private def slots : DependentVector SlotWords :=
  .cons JacobianContraction.boundarySlots (.cons Successor.boundarySlots
    (.cons (newSlots 2) (.cons (newSlots 3) .nil)))

/-- The exact selection proposition retains each original prepared, filled, code and slot parent. -/
private def Selection (side part : Fin 4) : Prop :=
  List.Forall₂ (fun code boundary =>
    (fillings.get side).realization.incidence.slot
      (Grid.boundaryCorner (prepared.get side).val (fillings.get side).realization.mesh code part) =
        .boundary boundary)
    ((codes.get side) part) ((slots.get side) part)

/-- Original incidence proves each retained code and slot belongs to the same actual boundary occurrence. -/
private theorem selected (side part : Fin 4) : Selection side part := by
  rcases side_cases side with rfl | rfl | rfl | rfl
  · exact Grid.boundarySlots_retained JacobianContraction.prepared.val JacobianContraction.filled.realization.mesh
      JacobianContraction.filled.realization.incidence ⟨by decide, by decide⟩
      JacobianContraction.prepared.property JacobianContraction.sideCodes JacobianContraction.side_codes part
  · exact Grid.boundarySlots_retained Successor.prepared.val Successor.filled.realization.mesh
      Successor.filled.realization.incidence ⟨by decide, by decide⟩
      Successor.prepared.property Successor.sideCodes Successor.side_codes part
  · exact @Grid.boundarySlots_retained Box.unit (coordinates.get 2 0) (coordinates.get 2 1)
      (horizontalBounds.get 2) (verticalBounds.get 2) floor (prepared.get 2).val
      (fillings.get 2).realization.mesh (fillings.get 2).realization.gluing (fillings.get 2).realization.incidence
      ⟨by decide, by decide⟩ (prepared.get 2).property (codes.get 2) (codes_readback 2) part
  · exact @Grid.boundarySlots_retained Box.unit (coordinates.get 3 0) (coordinates.get 3 1)
      (horizontalBounds.get 3) (verticalBounds.get 3) floor (prepared.get 3).val
      (fillings.get 3).realization.mesh (fillings.get 3).realization.gluing (fillings.get 3).realization.incidence
      ⟨by decide, by decide⟩ (prepared.get 3).property (codes.get 3) (codes_readback 3) part

/-- Every retained raw reversal is the original traversal over the same saved increasing raw comparison. -/
private theorem backwards_original (side : Fin 4) : backwards.get side =
    Reversal.ofComparison ((comparisons.get side).get 3) := by
  rcases side_cases side with rfl | rfl | rfl | rfl <;> rfl

namespace Corners

/-- Construct one missing radial point map from its same retained original source-side finish. -/
private def newPoints (side : Fin 4) : RationalMap :=
  let vertex := finishes.get side
  Contraction.map (⟨0, 0⟩ : Canonical) vertex vertex

/-- Adopt the original corner point map and construct only its three missing physical successor occurrences. -/
private def points : VectorData RationalMap 4 :=
  .cons JacobianContraction.Corner.points
    (.cons (newPoints 1) (.cons (newPoints 2) (.cons (newPoints 3) .nil)))

/-- Construct one missing original ordered ray map from the same adjacent source-side displacement bank. -/
private def newVectors (side : Fin 4) : RationalMap :=
  Contraction.rays (vectors.get side) (vectors.get (successors.get side))

/-- Adopt the original variable-ray map and construct exactly the three missing same-bank ray interpolations. -/
private def rays : VectorData RationalMap 4 :=
  .cons JacobianContraction.Corner.vectors
    (.cons (newVectors 1) (.cons (newVectors 2) (.cons (newVectors 3) .nil)))

/-- Apply the same actual Jacobian to the three missing retained point/ray maps, preserving the saved first field. -/
private def results : VectorData RationalMap 4 :=
  .cons JacobianContraction.Corner.result
    (.cons (expressions.tangentAlong (points.get 1) (rays.get 1))
      (.cons (expressions.tangentAlong (points.get 2) (rays.get 2))
        (.cons (expressions.tangentAlong (points.get 3) (rays.get 3)) .nil)))

/-- Retain the original corner clearing source and build only three missing actual field sources. -/
private def sources : DependentVector (fun side => Source (Point.environment (results.get side))) :=
  .cons JacobianContraction.Corner.source
    (.cons (Source.ofCoordinates (Point.environment (results.get 1)))
      (.cons (Source.ofCoordinates (Point.environment (results.get 2)))
        (.cons (Source.ofCoordinates (Point.environment (results.get 3))) .nil)))

/-- Retain the original corner coordinates and clear exactly the three missing supplied source banks once. -/
private def coordinates : VectorData (VectorData (Sparse Rational 2) 2) 4 :=
  .cons JacobianContraction.Corner.coordinates
    (.cons (sources.get 1).squareCoordinates
      (.cons (sources.get 2).squareCoordinates (.cons (sources.get 3).squareCoordinates .nil)))

/-- Keep the original first horizontal budget and compute only the missing same-table budgets. -/
private def horizontalBounds : VectorData Horner 4 :=
  .cons JacobianContraction.Corner.horizontalBounds
    (.cons (Sparse.Bounds.bounds (coordinates.get 1 0) Box.unit.normSqBound)
      (.cons (Sparse.Bounds.bounds (coordinates.get 2 0) Box.unit.normSqBound)
        (.cons (Sparse.Bounds.bounds (coordinates.get 3 0) Box.unit.normSqBound) .nil)))

/-- Keep the distinct original first vertical budget and compute only the missing retained-table budgets. -/
private def verticalBounds : VectorData Horner 4 :=
  .cons JacobianContraction.Corner.verticalBounds
    (.cons (Sparse.Bounds.bounds (coordinates.get 1 1) Box.unit.normSqBound)
      (.cons (Sparse.Bounds.bounds (coordinates.get 2 1) Box.unit.normSqBound)
        (.cons (Sparse.Bounds.bounds (coordinates.get 3 1) Box.unit.normSqBound) .nil)))

/-- Every point map contracts its same physical source vertex toward the original retained base. -/
private theorem points_original (side : Fin 4) : points.get side =
    Contraction.map (⟨0, 0⟩ : Canonical) (finishes.get side) (finishes.get side) := by
  rcases side_cases side with rfl | rfl | rfl | rfl
  · apply congrArg₂ (Contraction.map (⟨0, 0⟩ : Canonical)) <;> apply Canonical.ext <;> decide
  · rfl
  · rfl
  · rfl

/-- Each ray interpolation retains the original incoming and successor source-side vectors in their genuine order. -/
private theorem rays_original (side : Fin 4) : rays.get side =
    Contraction.rays (vectors.get side) (vectors.get (successors.get side)) := by
  rcases side_cases side with rfl | rfl | rfl | rfl
  · apply congrArg₂ Contraction.rays <;> apply Point.ext <;> decide
  · rfl
  · rfl
  · rfl

/-- Every corner field is the actual same-Jacobian contraction of its retained point and ray maps. -/
private theorem results_original (side : Fin 4) : results.get side =
    expressions.tangentAlong (points.get side) (rays.get side) := by
  rcases side_cases side with rfl | rfl | rfl | rfl <;> rfl

/-- Each corner coordinate table is its same retained clearing source's original squared cache. -/
private theorem coordinates_original (side : Fin 4) : coordinates.get side = (sources.get side).squareCoordinates := by
  rcases side_cases side with rfl | rfl | rfl | rfl <;> rfl

/-- Every horizontal budget retains its actual original coordinate table. -/
private theorem horizontal_original (side : Fin 4) : horizontalBounds.get side =
    Sparse.Bounds.bounds (coordinates.get side 0) Box.unit.normSqBound := by
  rcases side_cases side with rfl | rfl | rfl | rfl <;> rfl

/-- Every distinct vertical budget retains its actual original coordinate table. -/
private theorem vertical_original (side : Fin 4) : verticalBounds.get side =
    Sparse.Bounds.bounds (coordinates.get side 1) Box.unit.normSqBound := by
  rcases side_cases side with rfl | rfl | rfl | rfl <;> rfl

/-- Each original adjacent source-vector pair has genuine nonzero signed area. -/
private theorem noncollinear (side : Fin 4) :
    (vectors.get side).x * (vectors.get (successors.get side)).y -
      (vectors.get side).y * (vectors.get (successors.get side)).x ≠ 0 := by
  have all : ∀ side : Fin 4,
      (vectors.get side).x * (vectors.get (successors.get side)).y -
        (vectors.get side).y * (vectors.get (successors.get side)).x ≠ 0 := by decide
  exact all side

/-- Each original point map reads its true source contraction at every retained two-parameter input. -/
private theorem points_value (side : Fin 4) (point : Point Rational) : (points.get side).eval point =
    (⟨(Contraction.point ⟨0, 0⟩ (finishes.get side) (finishes.get side) ⟨point.x, point.y⟩).re,
      (Contraction.point ⟨0, 0⟩ (finishes.get side) (finishes.get side) ⟨point.x, point.y⟩).im⟩ : Point Rational) := by
  rewrite [points_original]
  exact Contraction.eval (⟨0, 0⟩ : Canonical) (finishes.get side) (finishes.get side) ⟨point.x, point.y⟩

/-- Literal composition with each retained polynomial source preserves the actual original entry denominator. -/
private theorem entry_denominator (side : Fin 4) (entry : RationalFunction 2) (point : Point Rational) :
    (entry.compose (Point.environment (points.get side))).denominator.eval (Point.environment point) =
      entry.denominator.eval (Point.environment ((points.get side).eval point)) := by
  have units := Contraction.denominator (⟨0, 0⟩ : Canonical) (finishes.get side) (finishes.get side) point
  rewrite [← points_original side] at units
  exact (compose_denominator_of_unit_coordinates entry (Point.environment (points.get side))
    (Point.environment point) units).trans
      (Sparse.eval_congr entry.denominator _ _ (fun axis => ((points.get side).coordinate_eval point axis).symm))

/-- Each actual field denominator retains the original composed Jacobian and ordered ray factors. -/
private theorem result_denominators (side : Fin 4) (point : Point Rational) :
    (results.get side).x.denominator.eval (Point.environment point) =
      (1 + ((points.get side).eval point).x) ^ 4 ∧
    (results.get side).y.denominator.eval (Point.environment point) = 1 := by
  rewrite [results_original]
  have actual := expressions.tangentAlong_denominators (points.get side) (rays.get side) point
  have first := Contraction.rays_denominator (vectors.get side) (vectors.get (successors.get side)) point 0
  have second := Contraction.rays_denominator (vectors.get side) (vectors.get (successors.get side)) point 1
  rewrite [← rays_original side] at first
  rewrite [← rays_original side] at second
  change (rays.get side).x.denominator.eval (Point.environment point) = 1 at first
  change (rays.get side).y.denominator.eval (Point.environment point) = 1 at second
  rewrite [entry_denominator, entry_denominator, entry_denominator, entry_denominator, first, second] at actual
  have old := expressions.tangent_denominators (⟨1, 0⟩ : Point Rational) ((points.get side).eval point)
  have original := JacobianContraction.direction_denominator ((points.get side).eval point)
  have firstReading : (expressions.tangentAlong (points.get side) (rays.get side)).x.denominator.eval
      (Point.environment point) = expressions.jacobian.a.denominator.eval
        (Point.environment ((points.get side).eval point)) * expressions.jacobian.b.denominator.eval
          (Point.environment ((points.get side).eval point)) := actual.1.trans (by ring1)
  have secondReading : (expressions.tangentAlong (points.get side) (rays.get side)).y.denominator.eval
      (Point.environment point) = expressions.jacobian.c.denominator.eval
        (Point.environment ((points.get side).eval point)) * expressions.jacobian.d.denominator.eval
          (Point.environment ((points.get side).eval point)) := actual.2.trans (by ring1)
  exact ⟨firstReading.trans (old.1.symm.trans original.1), secondReading.trans (old.2.symm.trans original.2)⟩

/-- Each actual shared corner denominator reads its original fourth power at the true radial source point. -/
private theorem denominator_value (side : Fin 4) (point : Canonical) :
    (sources.get side).denominator.eval (Point.environment (⟨point.re, point.im⟩ : Point Rational)) =
      (1 + (Contraction.point ⟨0, 0⟩ (finishes.get side) (finishes.get side) point).re) ^ 4 := by
  rewrite [(sources.get side).denominator_eq, Sparse.eval_mul, Point.environment_zero, Point.environment_one,
    (result_denominators side ⟨point.re, point.im⟩).1, (result_denominators side ⟨point.re, point.im⟩).2,
    points_value]
  exact Fraction.Field.mul_one_direct _

/-- Actual source coverage gives a genuine whole-unit squared denominator floor for every original corner field. -/
private theorem denominator_lower (side : Fin 4) (point : Canonical) (unit : Box.unit.Contains point) :
    (1 : Rational) ≤ (sources.get side).denominator.eval
      (Point.environment (⟨point.re, point.im⟩ : Point Rational)) ^ 2 := by
  have inside := Contraction.inside box (⟨0, 0⟩ : Canonical) (finishes.get side) (finishes.get side)
    (by decide) (finishes_inside side) (finishes_inside side) point unit
  have linear := (linear_bounds _ inside).1
  have fourth : (1 : Rational) ≤
      (1 + (Contraction.point ⟨0, 0⟩ (finishes.get side) (finishes.get side) point).re) ^ 4 :=
    (show (1 : Rational) = 1 ^ 4 by decide).trans_le
      (Arithmetic.pow_le_pow_direct (by decide) linear 4)
  rewrite [denominator_value]
  exact (show (1 : Rational) = 1 ^ 2 by decide).trans_le
    (Arithmetic.pow_le_pow_direct (by decide) fourth 2)

/-- Compute one missing corner floor from its same ordered source rays and original three scalar payments. -/
private def newFloor (side : Fin 4) : Rational :=
  1 ^ 2 * ((1 / 16) * Point.Vector.affineNormSqFloor
    (vectors.get side) (vectors.get (successors.get side)) / 2)

/-- Retain the original first corner floor and compute only the three missing actual ray-floor payments. -/
private def floors : VectorData Rational 4 :=
  .cons JacobianContraction.Corner.floor (.cons (newFloor 1) (.cons (newFloor 2) (.cons (newFloor 3) .nil)))

/-- Every retained floor reads the same original affine-ray, determinant and entry budget. -/
private theorem floors_original (side : Fin 4) : floors.get side =
    1 ^ 2 * ((1 / 16) * Point.Vector.affineNormSqFloor
      (vectors.get side) (vectors.get (successors.get side)) / 2) := by
  rcases side_cases side with rfl | rfl | rfl | rfl
  · change 1 ^ 2 * ((1 / 16) * Point.Vector.affineNormSqFloor
        (⟨1, 0⟩ : Point Rational) ⟨0, 2⟩ / 2) =
      1 ^ 2 * ((1 / 16) * Point.Vector.affineNormSqFloor
        (⟨1, 0⟩ : Point Rational) Successor.vector / 2)
    rewrite [Successor.vector_value]
    rfl
  · rfl
  · rfl
  · rfl

/-- An exact prepared-corner view retains the same polynomial and coefficient owners at its supplied scalar floor. -/
private abbrev PreparedAt (side : Fin 4) (paid : Rational) :=
  {retained : Grid.Prepared Box.unit (coordinates.get side 0) (coordinates.get side 1)
      (horizontalBounds.get side) (verticalBounds.get side) paid // Grid.CanonicalVertices retained}

/-- Every requested corner preparation retains its same actual cached scalar floor. -/
private abbrev Prepared (side : Fin 4) := PreparedAt side (floors.get side)

/-- Actual noncollinear source rays and original Jacobian budgets prove each retained scalar floor strictly positive. -/
private theorem floor_positive (side : Fin 4) : 0 < floors.get side := by
  have actual := Grid.Jacobian.floor_positive 1 (1 / 16)
    (Point.Vector.affineNormSqFloor (vectors.get side) (vectors.get (successors.get side))) 2
    (by decide) (by decide) (Point.Vector.affineNormSqFloor_pos _ _ (noncollinear side)) (by decide)
  exact (floors_original side).symm ▸ actual

/-- The same original point, ray and coefficient banks derive the genuine whole-box floor of every corner field. -/
private theorem field_floor (side : Fin 4) : Grid.ImageFloor
    (coordinates.get side 0) (coordinates.get side 1) Box.unit (floors.get side) := by
  have actual := Grid.Jacobian.Corner.image_floor expressions box (⟨0, 0⟩ : Canonical) (finishes.get side)
    (vectors.get side) (vectors.get (successors.get side)) (by decide) (finishes_inside side) (noncollinear side)
    (points.get side) (rays.get side) (results.get side) (points_original side) (rays_original side)
    (results_original side) (sources.get side) (coordinates.get side) (coordinates_original side)
    1 (1 / 16) 2 (by decide) (by decide) (by decide) bounds (denominator_lower side)
  exact (floors_original side).symm ▸ actual

/-- Construct one missing corner grid by consuming its same retained scalar floor and original coefficient banks. -/
private def newPrepared (side : Fin 4) : Prepared side :=
  let actualCoordinates := coordinates.get side
  let actualHorizontal := horizontalBounds.get side
  let actualVertical := verticalBounds.get side
  let paid := floors.get side
  let positive := floor_positive side
  let uniform := field_floor side
  let retained := Grid.ofBounds Box.unit (actualCoordinates 0) (actualCoordinates 1)
    actualHorizontal actualVertical (horizontal_original side) (vertical_original side) paid positive uniform
  ⟨retained, Grid.ofBounds_vertices Box.unit (actualCoordinates 0) (actualCoordinates 1)
    actualHorizontal actualVertical (horizontal_original side) (vertical_original side) paid positive uniform⟩

/-- Keep the original first corner preparation and build exactly the three missing actual corner grids once. -/
private def prepared : DependentVector Prepared :=
  .cons JacobianContraction.Corner.prepared
    (.cons (newPrepared 1) (.cons (newPrepared 2) (.cons (newPrepared 3) .nil)))

/-- Keep the original filled corner and fill only its three missing same-field successor preparations. -/
private def fillings : DependentVector (fun side => Grid.Filled (prepared.get side).val) :=
  .cons JacobianContraction.Corner.filled
    (.cons (Grid.fill (prepared.get 1).val (show Box.unit.Proper from ⟨by decide, by decide⟩))
      (.cons (Grid.fill (prepared.get 2).val (show Box.unit.Proper from ⟨by decide, by decide⟩))
        (.cons (Grid.fill (prepared.get 3).val (show Box.unit.Proper from ⟨by decide, by decide⟩)) .nil)))

/-- The same retained grid incidence and leaf scans derive zero full boundary turn for every actual domain homotopy. -/
private theorem boundary_turn_zero (side : Fin 4) :
    Lifted.sum (by decide : (0 : Rational) < 1)
      (fun slot => (comparison (fillings.get side).originalComparisons slot).traversal.turn)
      (Slot.boundaryOccurrences (fillings.get side).realization.mesh.triangulation) = Lifted.zero (by decide) :=
  Grid.boundary_turn_zero (prepared.get side).val (fillings.get side).realization.mesh
    (fillings.get side).realization.gluing (fillings.get side).realization.incidence
    (fillings.get side).originalPaths (fillings.get side).pathReadback
    (fillings.get side).originalComparisons (fillings.get side).comparisonReadback (prepared.get side).property

/-- Keep the original four corner restrictions and construct exactly the twelve missing same-field edges. -/
private def edges : VectorData (VectorData ScanEdge 4) 4 :=
  .cons (.cons JacobianContraction.Corner.bottomEdge (.cons JacobianContraction.Corner.terminalEdge
    (.cons JacobianContraction.Corner.topEdge (.cons JacobianContraction.Corner.baseEdge .nil))))
    (.cons (restrictionEdges (coordinates.get 1))
      (.cons (restrictionEdges (coordinates.get 2)) (.cons (restrictionEdges (coordinates.get 3)) .nil)))

/-- Every retained corner restriction has its actual original coordinate and endpoint readback. -/
private theorem edges_original (side part : Fin 4) : (edges.get side).get part =
    Grid.segment (coordinates.get side 0) (coordinates.get side 1)
      (unitStarts.get part) (unitFinishes.get part) := by
  rcases side_cases side with rfl | rfl | rfl | rfl
  · rcases side_cases part with rfl | rfl | rfl | rfl <;> rfl
  · exact restrictionEdges_get (coordinates.get 1) part
  · exact restrictionEdges_get (coordinates.get 2) part
  · exact restrictionEdges_get (coordinates.get 3) part

/-- Each retained whole-corner comparison keeps its original edge and bounded part owner. -/
private abbrev WholeComparisons (side : Fin 4) :=
  DependentVector (fun part => Comparison ((edges.get side).get part) (1 : Rational))

/-- Keep the original four whole-corner scans and construct only the twelve missing independent comparisons. -/
private def comparisons : DependentVector WholeComparisons :=
  .cons (.cons JacobianContraction.Corner.bottomComparison (.cons JacobianContraction.Corner.terminalComparison
    (.cons JacobianContraction.Corner.topComparison (.cons JacobianContraction.Corner.baseComparison .nil))))
    (.cons (restrictionComparisons (coordinates.get 1) (edges.get 1) (edges_original 1)
      (floors.get 1) (floor_positive 1) (field_floor 1))
      (.cons (restrictionComparisons (coordinates.get 2) (edges.get 2) (edges_original 2)
        (floors.get 2) (floor_positive 2) (field_floor 2))
        (.cons (restrictionComparisons (coordinates.get 3) (edges.get 3) (edges_original 3)
          (floors.get 3) (floor_positive 3) (field_floor 3)) .nil)))

/-- Keep the original raw-corner reversal and retain the three missing reversals of the same actual raw scans. -/
private def backwards : DependentVector (fun side => Reversal ((edges.get side).get 3).reverse (1 : Rational)) :=
  .cons JacobianContraction.Corner.baseBackward
    (.cons (Reversal.ofComparison ((comparisons.get 1).get 3))
      (.cons (Reversal.ofComparison ((comparisons.get 2).get 3))
        (.cons (Reversal.ofComparison ((comparisons.get 3).get 3)) .nil)))

/-- Keep the original corner decomposition and compute only the three missing same-grid decompositions. -/
private def decompositions : DependentVector (fun side =>
    PreparedBoxPartitions.SideDecomposition ((prepared.get side).val).actualDepth) :=
  .cons JacobianContraction.Corner.sideDecomposition
    (.cons (PreparedBoxPartitions.decomposeSides ((prepared.get 1).val).actualDepth)
      (.cons (PreparedBoxPartitions.decomposeSides ((prepared.get 2).val).actualDepth)
        (.cons (PreparedBoxPartitions.decomposeSides ((prepared.get 3).val).actualDepth) .nil)))

/-- Every corner decomposition retains its actual original prepared-depth constructor. -/
private theorem decomposed (side : Fin 4) : decompositions.get side =
    PreparedBoxPartitions.decomposeSides ((prepared.get side).val).actualDepth := by
  rcases side_cases side with rfl | rfl | rfl | rfl <;> rfl

/-- Keep the original corner side-code words and construct only the missing three retained-grid inventories. -/
private def codes : DependentVector (fun side =>
    VectorData (List (Fin ((prepared.get side).val).leaves.length)) 4) :=
  .cons JacobianContraction.Corner.sideCodes
    (.cons (Grid.sideIndices (prepared.get 1).val (decompositions.get 1))
      (.cons (Grid.sideIndices (prepared.get 2).val (decompositions.get 2))
        (.cons (Grid.sideIndices (prepared.get 3).val (decompositions.get 3)) .nil)))

/-- Every retained corner code bank has its same original computation and decomposition parents. -/
private theorem codes_original (side : Fin 4) : codes.get side =
    Grid.sideIndices (prepared.get side).val (decompositions.get side) := by
  rcases side_cases side with rfl | rfl | rfl | rfl <;> rfl

/-- Each same-grid corner code word reads its actual ordered boundary-leaf list. -/
private theorem codes_readback (side part : Fin 4) : (codes.get side) part =
    Grid.boundaryIndices (prepared.get side).val part :=
  (congrArg (fun bank : VectorData (List (Fin ((prepared.get side).val).leaves.length)) 4 => bank part)
    (codes_original side)).trans
      (Grid.sideIndices_original (prepared.get side).val (decompositions.get side) (decomposed side) part)

/-- Corner slot words retain the exact original filled mesh and bounded boundary occurrences. -/
private abbrev SlotWords (side : Fin 4) :=
  VectorData (List (Fin (fillings.get side).realization.mesh.triangulation.boundary.length)) 4

/-- Select a missing corner slot bank from its same stored original preparation, filling and code words. -/
private def newSlots (side : Fin 4) : SlotWords side :=
  let actual := prepared.get side
  let filled := fillings.get side
  let saved := codes.get side
  @Grid.boundarySlots Box.unit (coordinates.get side 0) (coordinates.get side 1)
    (horizontalBounds.get side) (verticalBounds.get side) (floors.get side) actual.val filled.realization.mesh
    filled.realization.gluing filled.realization.incidence
    ⟨by decide, by decide⟩ actual.property saved (codes_readback side)

/-- Keep the original corner slot bank and construct only the missing three actual occurrence selections. -/
private def slots : DependentVector SlotWords :=
  .cons JacobianContraction.Corner.boundarySlots
    (.cons (newSlots 1) (.cons (newSlots 2) (.cons (newSlots 3) .nil)))

/-- The exact selection proposition retains each original prepared, filled, code and slot parent. -/
private def Selection (side part : Fin 4) : Prop :=
  List.Forall₂ (fun code boundary =>
    (fillings.get side).realization.incidence.slot
      (Grid.boundaryCorner (prepared.get side).val (fillings.get side).realization.mesh code part) =
        .boundary boundary)
    ((codes.get side) part) ((slots.get side) part)

/-- Original incidence proves each retained code and slot belongs to the same actual boundary occurrence. -/
private theorem selected (side part : Fin 4) : Selection side part := by
  rcases side_cases side with rfl | rfl | rfl | rfl
  · exact Grid.boundarySlots_retained JacobianContraction.Corner.prepared.val
      JacobianContraction.Corner.filled.realization.mesh
      JacobianContraction.Corner.filled.realization.incidence ⟨by decide, by decide⟩
      JacobianContraction.Corner.prepared.property JacobianContraction.Corner.sideCodes
      JacobianContraction.Corner.side_codes part
  · exact @Grid.boundarySlots_retained Box.unit (coordinates.get 1 0) (coordinates.get 1 1)
      (horizontalBounds.get 1) (verticalBounds.get 1) (floors.get 1) (prepared.get 1).val
      (fillings.get 1).realization.mesh (fillings.get 1).realization.gluing (fillings.get 1).realization.incidence
      ⟨by decide, by decide⟩ (prepared.get 1).property (codes.get 1) (codes_readback 1) part
  · exact @Grid.boundarySlots_retained Box.unit (coordinates.get 2 0) (coordinates.get 2 1)
      (horizontalBounds.get 2) (verticalBounds.get 2) (floors.get 2) (prepared.get 2).val
      (fillings.get 2).realization.mesh (fillings.get 2).realization.gluing (fillings.get 2).realization.incidence
      ⟨by decide, by decide⟩ (prepared.get 2).property (codes.get 2) (codes_readback 2) part
  · exact @Grid.boundarySlots_retained Box.unit (coordinates.get 3 0) (coordinates.get 3 1)
      (horizontalBounds.get 3) (verticalBounds.get 3) (floors.get 3) (prepared.get 3).val
      (fillings.get 3).realization.mesh (fillings.get 3).realization.gluing (fillings.get 3).realization.incidence
      ⟨by decide, by decide⟩ (prepared.get 3).property (codes.get 3) (codes_readback 3) part

/-- Every corner raw reversal retains the same actual original raw comparison controller. -/
private theorem backwards_original (side : Fin 4) : backwards.get side =
    Reversal.ofComparison ((comparisons.get side).get 3) := by
  rcases side_cases side with rfl | rfl | rfl | rfl <;> rfl

end Corners

/-- The original incoming seam keeps both actual clearing-denominator squares. -/
private def incomingRatio (side : Fin 4) (time : Rational) : Rational :=
  (Corners.sources.get side).denominator.eval (Point.environment (⟨time, 0⟩ : Point Rational)) ^ 2 /
    (sources.get side).denominator.eval (Point.environment (⟨time, 1⟩ : Point Rational)) ^ 2

/-- Genuine whole-path incoming geometry retains both independent scans before any turn reading. -/
private def IncomingScale (side : Fin 4) : Prop :=
  ∀ time, ((Corners.comparisons.get side).get 0).interval.Contains time →
    0 < incomingRatio side time ∧ Path.value ((Corners.edges.get side).get 0) (1 : Rational) time =
      Pair.scale (incomingRatio side time) (Path.value ((edges.get side).get 2) (1 : Rational) (1 - time))

/-- Actual original map, vector and clearing readbacks derive the incoming positive reflected scale. -/
private theorem incoming_scaled (side : Fin 4) : IncomingScale side := by
  have cornerUnit := restriction_interval (Corners.coordinates.get side) (Corners.edges.get side)
    (Corners.edges_original side) 0 ((Corners.comparisons.get side).get 0)
  apply Grid.Jacobian.endpoint_scaled expressions (⟨0, 0⟩ : Canonical)
    (starts.get side) (finishes.get side) (vectors.get side)
    (directions.get side) (parameters.get side) (results.get side) (direction_original side)
    (parameters_original side) (parameterSources.get side) (realizations.get side)
    (sources.get side) (coordinates.get side) (coordinates_original side)
    (Corners.points.get side) (Corners.rays.get side) (Corners.results.get side) (Corners.results_original side)
    (Corners.sources.get side) (Corners.coordinates.get side) (Corners.coordinates_original side)
    ((comparisons.get side).get 2) ((Corners.comparisons.get side).get 0) 1
    (fun time => ⟨time, 1⟩) (fun time => ⟨time, 0⟩)
  · intro time _inside
    have actual := restriction_top_value (coordinates.get side) (edges.get side) (edges_original side) (1 - time)
    rewrite [show (1 : Rational) - (1 - time) = time by ring1] at actual
    exact actual
  · intro time _inside
    exact restriction_bottom_value (Corners.coordinates.get side) (Corners.edges.get side)
      (Corners.edges_original side) time
  · intro time _inside
    rewrite [Corners.points_original side]
    exact Contraction.defined (⟨0, 0⟩ : Canonical) (finishes.get side) (finishes.get side) ⟨time, 0⟩
  · intro time _inside
    rewrite [Corners.rays_original side]
    exact Contraction.rays_defined (vectors.get side) (vectors.get (successors.get side)) ⟨time, 0⟩
  · intro time _inside
    rewrite [Corners.points_value side ⟨time, 0⟩, Contraction.point_same, Contraction.point_finish]
    rfl
  · intro time _inside
    rewrite [Corners.rays_original side]
    exact (Contraction.rays_eval (vectors.get side) (vectors.get (successors.get side)) ⟨time, 0⟩).trans (by
      apply Point.ext
      all_goals change (1 - (0 : Rational)) * _ + 0 * _ = _; ring1)
  · intro time inside
    have lower : 0 ≤ time := cornerUnit.1 ▸ inside.1
    have upper : time ≤ 1 := cornerUnit.2 ▸ inside.2
    rewrite [Corners.points_value side ⟨time, 0⟩]
    exact (bounds _ (Contraction.inside box (⟨0, 0⟩ : Canonical) (finishes.get side) (finishes.get side)
      (by decide) (finishes_inside side) (finishes_inside side) ⟨time, 0⟩
      ⟨lower, upper, (by decide : (0 : Rational) ≤ 0), (by decide : (0 : Rational) ≤ 1)⟩)).1

/-- Original quadrilateral boundary incidence meets each actual source finish with the next retained side start. -/
private theorem source_meeting (side : Fin 4) : finishes.get side = starts.get (successors.get side) := by
  have incidence := boundaryComponents.traversal_endpoints (boundaryIndex side)
  have code := (boundaryComponents.traversal_forward (boundaryIndex side)).trans (boundary_next side)
  rewrite [code] at incidence
  have physical := (source_boundary side).2.trans
    ((congrArg (fun index => sourceVertices.get index) incidence.symm).trans
      (source_boundary (successors.get side)).1.symm)
  have first : finishes.get side =
      (⟨((sourcePoints 1).get side).x, ((sourcePoints 1).get side).y⟩ : Canonical) :=
    vectorOfFn_apply (fun entry => (⟨((sourcePoints 1).get entry).x,
      ((sourcePoints 1).get entry).y⟩ : Canonical)) side
  have last : starts.get (successors.get side) =
      (⟨((sourcePoints 0).get (successors.get side)).x,
        ((sourcePoints 0).get (successors.get side)).y⟩ : Canonical) :=
    vectorOfFn_apply (fun entry => (⟨((sourcePoints 0).get entry).x,
      ((sourcePoints 0).get entry).y⟩ : Canonical)) (successors.get side)
  exact first.trans ((congrArg (fun point : Point Rational =>
    (⟨point.x, point.y⟩ : Canonical)) physical).trans last.symm)

/-- The original outgoing seam keeps both actual clearing-denominator squares. -/
private def outgoingRatio (side : Fin 4) (time : Rational) : Rational :=
  (Corners.sources.get side).denominator.eval (Point.environment (⟨1 - time, 1⟩ : Point Rational)) ^ 2 /
    (sources.get (successors.get side)).denominator.eval
      (Point.environment (⟨1 - time, 0⟩ : Point Rational)) ^ 2

/-- Genuine whole-path outgoing geometry retains both independent scans before any turn reading. -/
private def OutgoingScale (side : Fin 4) : Prop :=
  ∀ time, ((Corners.comparisons.get side).get 2).interval.Contains time →
    0 < outgoingRatio side time ∧ Path.value ((Corners.edges.get side).get 2) (1 : Rational) time =
      Pair.scale (outgoingRatio side time)
        (Path.value ((edges.get (successors.get side)).get 0) (1 : Rational) (1 - time))

/-- Actual original map, vector and clearing readbacks derive the outgoing positive reflected scale. -/
private theorem outgoing_scaled (side : Fin 4) : OutgoingScale side := by
  have cornerUnit := restriction_interval (Corners.coordinates.get side) (Corners.edges.get side)
    (Corners.edges_original side) 2 ((Corners.comparisons.get side).get 2)
  apply Grid.Jacobian.endpoint_scaled expressions (⟨0, 0⟩ : Canonical)
    (starts.get (successors.get side)) (finishes.get (successors.get side)) (vectors.get (successors.get side))
    (directions.get (successors.get side)) (parameters.get (successors.get side)) (results.get (successors.get side))
    (direction_original (successors.get side)) (parameters_original (successors.get side))
    (parameterSources.get (successors.get side)) (realizations.get (successors.get side))
    (sources.get (successors.get side)) (coordinates.get (successors.get side))
    (coordinates_original (successors.get side))
    (Corners.points.get side) (Corners.rays.get side) (Corners.results.get side) (Corners.results_original side)
    (Corners.sources.get side) (Corners.coordinates.get side) (Corners.coordinates_original side)
    ((comparisons.get (successors.get side)).get 0) ((Corners.comparisons.get side).get 2) 1
    (fun time => ⟨1 - time, 0⟩) (fun time => ⟨1 - time, 1⟩)
  · intro time _inside
    exact restriction_bottom_value (coordinates.get (successors.get side)) (edges.get (successors.get side))
      (edges_original (successors.get side)) (1 - time)
  · intro time _inside
    exact restriction_top_value (Corners.coordinates.get side) (Corners.edges.get side)
      (Corners.edges_original side) time
  · intro time _inside
    rewrite [Corners.points_original side]
    exact Contraction.defined (⟨0, 0⟩ : Canonical) (finishes.get side) (finishes.get side) ⟨1 - time, 1⟩
  · intro time _inside
    rewrite [Corners.rays_original side]
    exact Contraction.rays_defined (vectors.get side) (vectors.get (successors.get side)) ⟨1 - time, 1⟩
  · intro time _inside
    rewrite [Corners.points_value side ⟨1 - time, 1⟩, Contraction.point_same, Contraction.point_start,
      ← source_meeting side]
    rfl
  · intro time _inside
    rewrite [Corners.rays_original side]
    exact (Contraction.rays_eval (vectors.get side) (vectors.get (successors.get side)) ⟨1 - time, 1⟩).trans (by
      apply Point.ext
      all_goals change (1 - (1 : Rational)) * _ + 1 * _ = _; ring1)
  · intro time inside
    have lower : 0 ≤ time := cornerUnit.1 ▸ inside.1
    have upper : time ≤ 1 := cornerUnit.2 ▸ inside.2
    have reflectedLower : 0 ≤ 1 - time := Arithmetic.sub_nonneg_direct upper
    have reflectedUpper : 1 - time ≤ 1 := Arithmetic.sub_le_iff_le_add_direct.mpr
      ((Arithmetic.add_le_add_direct (Basic.le_refl (1 : Rational)) lower).trans_eq (by ring1))
    rewrite [Corners.points_value side ⟨1 - time, 1⟩]
    exact (bounds _ (Contraction.inside box (⟨0, 0⟩ : Canonical) (finishes.get side) (finishes.get side)
      (by decide) (finishes_inside side) (finishes_inside side) ⟨1 - time, 1⟩
      ⟨reflectedLower, reflectedUpper, (by decide : (0 : Rational) ≤ 1),
        (by decide : (1 : Rational) ≤ 1)⟩)).1

/-- The actual successor map preserves the complete ordered boundary occurrence inventory. -/
private theorem successor_order : List.Perm (word.map successors.get) word := by
  let project (index : Fin Quadrilateral.disk.boundary.length) : Fin 4 :=
    ⟨index.val, show index.val < 4 from index.isLt⟩
  let carrier := List.ofFn fun index : Fin Quadrilateral.disk.boundary.length => index
  have original := Permutation.map project boundaryComponents.successor_permutation
  have forward (index : Fin Quadrilateral.disk.boundary.length) :
      project (Quadrilateral.surface.nextBoundary index) = successors.get (project index) := by
    have code : boundaryIndex (project index) = index := Fin.ext rfl
    have actual := boundary_next (project index)
    rewrite [code] at actual
    exact (congrArg project actual).trans (congrArg successors.get (show project (boundaryIndex (project index)) =
      project index from Fin.ext rfl))
  have mapped : (carrier.map Quadrilateral.surface.nextBoundary).map project =
      (carrier.map project).map successors.get :=
    (Map.map_map project Quadrilateral.surface.nextBoundary carrier).trans
      ((Map.map_congr_left (fun index _member => forward index)).trans
        (Map.map_map successors.get project carrier).symm)
  have actualWord : carrier.map project = word := by decide
  change List.Perm ((carrier.map Quadrilateral.surface.nextBoundary).map project) (carrier.map project) at original
  rewrite [mapped, actualWord] at original
  exact original

/-- The exact domain-fold reading retains all eight terminal scans and their independently scanned base references. -/
private def ClosedReading : Prop :=
  Lifted.compose
    (Lifted.sum (by decide) (fun side => ((comparisons.get side).get 1).traversal.turn) word)
    (Lifted.sum (by decide) (fun side => ((Corners.comparisons.get side).get 1).traversal.turn) word) =
  Lifted.compose
    (Lifted.sum (by decide) (fun side => ((comparisons.get side).get 3).traversal.turn) word)
    (Lifted.sum (by decide) (fun side => ((Corners.comparisons.get side).get 3).traversal.turn) word)

/-- Genuine domain fillings and actual cyclic endpoint incidence derive the complete physical/base-reference reading.

All connector turns cancel through independently proved reflected
geometry. Each side and corner retains its original full turn, raw scan,
clearing source, Jacobian and checked grid; the base references remain
independently scanned complete paths with no proposed reading.
-/
private theorem closed_reading : ClosedReading := by
  let sideEntry (side : Fin 4) : Bool × Fin 4 := (false, side)
  let cornerEntry (side : Fin 4) : Bool × Fin 4 := (true, side)
  let items := word.map sideEntry ++ word.map cornerEntry
  let next : Bool × Fin 4 → Bool × Fin 4
    | (false, side) => cornerEntry side
    | (true, side) => sideEntry (successors.get side)
  let actualCoordinates : Bool × Fin 4 → VectorData (Sparse Rational 2) 2
    | (false, side) => coordinates.get side
    | (true, side) => Corners.coordinates.get side
  let actualHorizontal : Bool × Fin 4 → Horner
    | (false, side) => horizontalBounds.get side
    | (true, side) => Corners.horizontalBounds.get side
  let actualVertical : Bool × Fin 4 → Horner
    | (false, side) => verticalBounds.get side
    | (true, side) => Corners.verticalBounds.get side
  let actualFloor : Bool × Fin 4 → Rational
    | (false, _side) => floor
    | (true, side) => Corners.floors.get side
  let actualPrepared : ∀ item, Grid.Prepared Box.unit
      (actualCoordinates item 0) (actualCoordinates item 1)
      (actualHorizontal item) (actualVertical item) (actualFloor item)
    | (false, side) => (prepared.get side).val
    | (true, side) => (Corners.prepared.get side).val
  let actualFilling : ∀ item, Grid.Filled (actualPrepared item)
    | (false, side) => fillings.get side
    | (true, side) => Corners.fillings.get side
  let actualDecomposition : ∀ item, PreparedBoxPartitions.SideDecomposition (actualPrepared item).actualDepth
    | (false, side) => decompositions.get side
    | (true, side) => Corners.decompositions.get side
  let actualCodes : ∀ item, VectorData (List (Fin (actualPrepared item).leaves.length)) 4
    | (false, side) => codes.get side
    | (true, side) => Corners.codes.get side
  let actualSlots : ∀ item,
      VectorData (List (Fin (actualFilling item).realization.mesh.triangulation.boundary.length)) 4
    | (false, side) => slots.get side
    | (true, side) => Corners.slots.get side
  let actualEdges : Bool × Fin 4 → VectorData ScanEdge 4
    | (false, side) => edges.get side
    | (true, side) => Corners.edges.get side
  let actualComparisons : ∀ item,
      DependentVector (fun part => Comparison ((actualEdges item).get part) (1 : Rational))
    | (false, side) => comparisons.get side
    | (true, side) => Corners.comparisons.get side
  let actualBackward : ∀ item, Reversal ((actualEdges item).get 3).reverse (1 : Rational)
    | (false, side) => backwards.get side
    | (true, side) => Corners.backwards.get side
  have original (item : Bool × Fin 4) (part : Fin 4) : (actualEdges item).get part =
      Grid.segment (actualCoordinates item 0) (actualCoordinates item 1)
        (unitStarts.get part) (unitFinishes.get part) := by
    rcases item with ⟨flag, side⟩
    cases flag
    · exact edges_original side part
    · exact Corners.edges_original side part
  have interval (item : Bool × Fin 4) (part : Fin 4) :
      ((actualComparisons item).get part).interval.lower = 0 ∧
        ((actualComparisons item).get part).interval.upper = 1 :=
    restriction_interval (actualCoordinates item) (actualEdges item) (original item) part
      ((actualComparisons item).get part)
  have order : List.Perm (items.map next) items := by
    have mapping : items.map next = word.map cornerEntry ++ (word.map successors.get).map sideEntry :=
      (Map.map_append next (word.map sideEntry) (word.map cornerEntry)).trans
        (congrArg₂ (fun left right => left ++ right)
          (Map.map_map next sideEntry word)
          ((Map.map_map next cornerEntry word).trans (Map.map_map sideEntry successors.get word).symm))
    rewrite [mapping]
    have shifted := Permutation.append_left (word.map cornerEntry) (Permutation.map sideEntry successor_order)
    have swapped := Permutation.append_swap (word.map cornerEntry) (word.map sideEntry) []
    rewrite [Append.append_nil, Append.append_nil] at swapped
    exact shifted.trans swapped
  let ratio : Bool × Fin 4 → Rational → Rational
    | (false, side), time => incomingRatio side time
    | (true, side), time => 1 / outgoingRatio side (1 - time)
  have geometry (item : Bool × Fin 4) (time : Rational)
      (inside : ((actualComparisons (next item)).get 0).interval.Contains time) :
      0 < ratio item time ∧ Path.value ((actualEdges (next item)).get 0) (1 : Rational) time =
        Pair.scale (ratio item time) (Path.value ((actualEdges item).get 2) (1 : Rational) (1 - time)) := by
    rcases item with ⟨flag, side⟩
    cases flag
    · exact incoming_scaled side time inside
    · have firstUnit := interval (next (true, side)) 0
      have cornerUnit := interval (true, side) 2
      have lower : 0 ≤ time := firstUnit.1 ▸ inside.1
      have upper : time ≤ 1 := firstUnit.2 ▸ inside.2
      have reflectedLower : 0 ≤ 1 - time := Arithmetic.sub_nonneg_direct upper
      have reflectedUpper : 1 - time ≤ 1 := Arithmetic.sub_le_iff_le_add_direct.mpr
        ((Arithmetic.add_le_add_direct (Basic.le_refl (1 : Rational)) lower).trans_eq (by ring1))
      have contained : ((Corners.comparisons.get side).get 2).interval.Contains (1 - time) :=
        ⟨cornerUnit.1 ▸ reflectedLower, reflectedUpper.trans_eq cornerUnit.2.symm⟩
      have actual := outgoing_scaled side (1 - time) contained
      have positive := Field.div_pos_direct (by decide : (0 : Rational) < 1) actual.1
      refine ⟨positive, ?_⟩
      have geometric := actual.2
      rewrite [show (1 : Rational) - (1 - time) = time by ring1] at geometric
      have inverted := congrArg (Pair.scale (1 / outgoingRatio side (1 - time))) geometric
      rewrite [Pair.scale_scale, Fraction.Field.div_mul_cancel_of_ne _ _ actual.1.ne', Pair.scale_one] at inverted
      exact inverted.symm
  have retained := Grid.Filled.closed_connector_sum (by decide) items (fun _ => Box.unit)
    (fun item => actualCoordinates item 0) (fun item => actualCoordinates item 1)
    actualHorizontal actualVertical actualFloor actualPrepared actualFilling
    (fun item => (actualFilling item).originalComparisons)
    (fun _ => ⟨by decide, by decide⟩)
    (by rintro ⟨flag, side⟩; cases flag
        · exact (prepared.get side).property
        · exact (Corners.prepared.get side).property)
    actualDecomposition
    (by rintro ⟨flag, side⟩; cases flag
        · exact decomposed side
        · exact Corners.decomposed side)
    actualCodes
    (by rintro ⟨flag, side⟩; cases flag
        · exact codes_original side
        · exact Corners.codes_original side)
    actualSlots
    (by rintro ⟨flag, side⟩ part; cases flag
        · exact selected side part
        · exact Corners.selected side part)
    (fun item => (actualEdges item).get 0) (fun item => (actualEdges item).get 1)
    (fun item => (actualEdges item).get 2) (fun item => (actualEdges item).get 3)
    (fun item => (actualComparisons item).get 0) (fun item => (actualComparisons item).get 1)
    (fun item => (actualComparisons item).get 2) (fun item => (actualComparisons item).get 3) actualBackward
    (fun item => restriction_unit (actualCoordinates item) (actualEdges item) (original item) 0)
    (fun item => restriction_unit (actualCoordinates item) (actualEdges item) (original item) 1)
    (fun item => restriction_unit (actualCoordinates item) (actualEdges item) (original item) 2)
    (fun item => restriction_unit (actualCoordinates item) (actualEdges item) (original item) 3)
    (fun item time => restriction_boundary_value (actualCoordinates item) (actualEdges item) (original item) 0 time)
    (fun item time => restriction_boundary_value (actualCoordinates item) (actualEdges item) (original item) 1 time)
    (fun item time => restriction_boundary_value (actualCoordinates item) (actualEdges item) (original item) 2 time)
    (fun item time => restriction_boundary_value (actualCoordinates item) (actualEdges item) (original item) 3 time)
    (by rintro ⟨flag, side⟩; cases flag
        · exact backwards_original side
        · exact Corners.backwards_original side)
    next order (fun _ => 1) ratio
    (by intro item; rewrite [(interval (next item) 0).1, (interval item 2).2]; decide)
    (by intro item; rewrite [(interval (next item) 0).2, (interval item 2).1]; decide)
    (fun item time inside => (geometry item time inside).1)
    (fun item time inside => (geometry item time inside).2)
  have reading := retained.1
  rewrite [Lifted.sum_append, Lifted.sum_append, Lifted.sum_map, Lifted.sum_map,
    Lifted.sum_map, Lifted.sum_map] at reading
  exact reading

/-- Every retained source contraction reads its same actual affine physical source side at radial time one. -/
private theorem source_terminal (side : Fin 4) (time : Rational) :
    Contraction.point (⟨0, 0⟩ : Canonical) (starts.get side) (finishes.get side) ⟨1, time⟩ =
      (⟨((sourcePoints time).get side).x, ((sourcePoints time).get side).y⟩ : Canonical) := by
  have first : starts.get side =
      (⟨((sourcePoints 0).get side).x, ((sourcePoints 0).get side).y⟩ : Canonical) :=
    vectorOfFn_apply (fun entry => (⟨((sourcePoints 0).get entry).x,
      ((sourcePoints 0).get entry).y⟩ : Canonical)) side
  have last : finishes.get side =
      (⟨((sourcePoints 1).get side).x, ((sourcePoints 1).get side).y⟩ : Canonical) :=
    vectorOfFn_apply (fun entry => (⟨((sourcePoints 1).get entry).x,
      ((sourcePoints 1).get entry).y⟩ : Canonical)) side
  rewrite [Contraction.terminal, first, last]
  rcases side_cases side with rfl | rfl | rfl | rfl
  all_goals apply Canonical.ext
  all_goals dsimp only [sourcePoints, VectorData.get, Affine.line]
  all_goals simp only [add_re, add_im, sub_re, sub_im, mul_re, mul_im, ofCoordinate_re, ofCoordinate_im]
  all_goals ring1

/-- The actual terminal Jacobian-domain field reads the same original physical side tangent with its true raw square. -/
private theorem terminal_tangent (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Grid.image (coordinates.get side 0) (coordinates.get side 1) ⟨1, time⟩ =
      Point.Vector.scale ((sources.get side).denominator.eval (Point.environment (⟨1, time⟩ : Point Rational)) ^ 2)
        ⟨((sideDifferentials.get side).tangent time).re, ((sideDifferentials.get side).tangent time).im⟩ := by
  have domain : map.Defined (⟨(Contraction.point (⟨0, 0⟩ : Canonical)
      (starts.get side) (finishes.get side) ⟨1, time⟩).re,
      (Contraction.point (⟨0, 0⟩ : Canonical) (starts.get side) (finishes.get side) ⟨1, time⟩).im⟩ :
        Point Rational) := by
    rewrite [source_terminal]
    exact map_defined (⟨((sourcePoints time).get side).x,
      ((sourcePoints time).get side).y⟩ : Canonical) (source_inside side time lower upper)
  have actual := Grid.Jacobian.image_value expressions (⟨0, 0⟩ : Canonical) (starts.get side) (finishes.get side)
    (vectors.get side) (directions.get side) (parameters.get side) (results.get side)
    (direction_original side) (parameters_original side) (parameterSources.get side) (realizations.get side)
    (sources.get side) (coordinates.get side) (coordinates_original side) ⟨1, time⟩ domain
  rewrite [source_terminal] at actual
  exact actual.trans (congrArg
    (Point.Vector.scale ((sources.get side).denominator.eval (Point.environment (⟨1, time⟩ : Point Rational)) ^ 2))
    (tangent_jacobian side time lower upper).symm)

/-- Actual physical and domain-side scans keep the same original proper interval and both endpoint caches. -/
private theorem physical_interval (side : Fin 4) :
    (Boundary.comparisons.get side).interval = ((comparisons.get side).get 1).interval := by
  have unit := restriction_interval (coordinates.get side) (edges.get side) (edges_original side) 1
    ((comparisons.get side).get 1)
  exact (Boundary.comparison_interval side).trans
    ((Interval.Bounds.mk.injEq _ _ _ _ _ _).mpr ⟨unit.1, unit.2⟩).symm

/-- The true two-denominator ratio relates the independent terminal-domain and same physical tangent scans. -/
private theorem physical_scale (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Path.value ((edges.get side).get 1) (1 : Rational) time =
      Pair.scale ((sources.get side).denominator.eval (Point.environment (⟨1, time⟩ : Point Rational)) ^ 2 /
        ((tangentCurves.get side).denominatorAt time).normSq)
        (Path.value (preparations.get side).edge (1 : Rational) time) := by
  have physical := (preparations.get side).value_eq 1 time (tangent_defined side time lower upper)
  change Path.value (preparations.get side).edge (1 : Rational) time =
    Pair.scale ((tangentCurves.get side).denominatorAt time).normSq
      ⟨((tangentCurves.get side).point time).re, ((tangentCurves.get side).point time).im⟩ at physical
  rewrite [tangent_point side time] at physical
  have actual := restriction_right_value (coordinates.get side) (edges.get side) (edges_original side) time
  rewrite [terminal_tangent side time lower upper] at actual
  rewrite [physical, Pair.scale_scale, Fraction.Field.div_mul_cancel_of_ne _ _
    (((by decide : (0 : Rational) < 1).trans_le (Boundary.denominator_lower side time lower upper)).ne')]
  exact actual

/-- Both independently retained physical/domain comparisons preserve complete turn and raw readings by true scaling. -/
private theorem physical_readings (side : Fin 4) :
    ((comparisons.get side).get 1).traversal.turn = (Boundary.comparisons.get side).traversal.turn ∧
      ((edges.get side).get 1).doubledWinding = (preparations.get side).edge.doubledWinding := by
  let ratio := fun time =>
    (sources.get side).denominator.eval (Point.environment (⟨1, time⟩ : Point Rational)) ^ 2 /
      ((tangentCurves.get side).denominatorAt time).normSq
  have positive (time : Rational) (inside : (Boundary.comparisons.get side).interval.Contains time) :
      0 < ratio time := by
    rewrite [Boundary.comparison_interval side] at inside
    exact Field.div_pos_direct
      ((by decide : (0 : Rational) < 1).trans_le (denominator_lower side ⟨1, time⟩
        ⟨(by decide : (0 : Rational) ≤ 1), (by decide : (1 : Rational) ≤ 1), inside.1, inside.2⟩))
      ((by decide : (0 : Rational) < 1).trans_le (Boundary.denominator_lower side time inside.1 inside.2))
  have reading (time : Rational) (inside : (Boundary.comparisons.get side).interval.Contains time) :
      Path.value ((edges.get side).get 1) (1 : Rational) time =
        Pair.scale (ratio time) (Path.value (preparations.get side).edge (1 : Rational) time) := by
    rewrite [Boundary.comparison_interval side] at inside
    exact physical_scale side time inside.1 inside.2
  exact ⟨(Boundary.comparisons.get side).turn_eq_of_positive_scale ((comparisons.get side).get 1)
    (physical_interval side) ratio positive reading,
    (Boundary.comparisons.get side).raw_eq_of_positive_scale ((comparisons.get side).get 1)
      (physical_interval side) ratio positive reading⟩

/-- Original source incidence also retains the same actual point-coordinate endpoint caches. -/
private theorem source_point_meeting (side : Fin 4) :
    (sourcePoints 1).get side = (sourcePoints 0).get (successors.get side) := by
  have actual := source_meeting side
  have first : finishes.get side =
      (⟨((sourcePoints 1).get side).x, ((sourcePoints 1).get side).y⟩ : Canonical) :=
    vectorOfFn_apply (fun entry => (⟨((sourcePoints 1).get entry).x,
      ((sourcePoints 1).get entry).y⟩ : Canonical)) side
  have last : starts.get (successors.get side) =
      (⟨((sourcePoints 0).get (successors.get side)).x,
        ((sourcePoints 0).get (successors.get side)).y⟩ : Canonical) :=
    vectorOfFn_apply (fun entry => (⟨((sourcePoints 0).get entry).x,
      ((sourcePoints 0).get entry).y⟩ : Canonical)) (successors.get side)
  rewrite [first, last] at actual
  exact congrArg (fun point : Canonical => (⟨point.re, point.im⟩ : Point Rational)) actual

/-- The same corner point map reaches its actual retained incoming physical source vertex at radial time one. -/
private theorem corner_terminal_point (side : Fin 4) (time : Rational) :
    (Corners.points.get side).eval ⟨1, time⟩ = (sourcePoints 1).get side := by
  have actual := Corners.points_value side ⟨1, time⟩
  have first : finishes.get side =
      (⟨((sourcePoints 1).get side).x, ((sourcePoints 1).get side).y⟩ : Canonical) :=
    vectorOfFn_apply (fun entry => (⟨((sourcePoints 1).get entry).x,
      ((sourcePoints 1).get entry).y⟩ : Canonical)) side
  rewrite [Contraction.point_same, Affine.line_one, first] at actual
  exact actual

/-- The retained variable-ray corner field reaches the same physical chord between actual adjacent tangent caches. -/
private theorem corner_terminal_image (side : Fin 4) (time : Rational) :
    Grid.image (Corners.coordinates.get side 0) (Corners.coordinates.get side 1) ⟨1, time⟩ =
      Point.Vector.scale
        ((Corners.sources.get side).denominator.eval (Point.environment (⟨1, time⟩ : Point Rational)) ^ 2)
        ⟨(Path.value (cornerEdges.get side) (1 : Rational) time).re,
          (Path.value (cornerEdges.get side) (1 : Rational) time).im⟩ := by
  have pointDomain : (Corners.points.get side).Defined (⟨1, time⟩ : Point Rational) := by
    rewrite [Corners.points_original side]
    exact Contraction.defined (⟨0, 0⟩ : Canonical) (finishes.get side) (finishes.get side) ⟨1, time⟩
  have domain : map.Defined ((Corners.points.get side).eval ⟨1, time⟩) := by
    rewrite [corner_terminal_point side time]
    exact map_defined (⟨((sourcePoints 1).get side).x,
      ((sourcePoints 1).get side).y⟩ : Canonical) (source_inside side 1 (by decide) (by decide))
  have first : Point.Vector.transform
      (Matrix2.RationalFunctions.eval (Point.environment ((Corners.points.get side).eval ⟨1, time⟩))
        expressions.jacobian) (vectors.get side) =
      (⟨(firsts.get side).re, (firsts.get side).im⟩ : Point Rational) := by
    rewrite [corner_terminal_point side time]
    exact (tangent_jacobian side 1 (by decide) (by decide)).symm.trans
      (congrArg (fun value : Canonical => (⟨value.re, value.im⟩ : Point Rational)) (first_original side).symm)
  have last : Point.Vector.transform
      (Matrix2.RationalFunctions.eval (Point.environment ((Corners.points.get side).eval ⟨1, time⟩))
        expressions.jacobian) (vectors.get (successors.get side)) =
      (⟨(lasts.get side).re, (lasts.get side).im⟩ : Point Rational) := by
    rewrite [corner_terminal_point side time, source_point_meeting side]
    exact (tangent_jacobian (successors.get side) 0 (by decide) (by decide)).symm.trans
      (congrArg (fun value : Canonical => (⟨value.re, value.im⟩ : Point Rational)) (last_original side).symm)
  have actual := Grid.Jacobian.along_image_affine expressions (Corners.points.get side) (Corners.rays.get side)
    (Corners.results.get side) (Corners.results_original side) (Corners.sources.get side)
    (Corners.coordinates.get side) (Corners.coordinates_original side) (vectors.get side)
    (vectors.get (successors.get side)) (Corners.rays_original side) ⟨1, time⟩ pointDomain domain
    ⟨(firsts.get side).re, (firsts.get side).im⟩ ⟨(lasts.get side).re, (lasts.get side).im⟩ first last
  exact actual.trans (congrArg
    (Point.Vector.scale
      ((Corners.sources.get side).denominator.eval (Point.environment (⟨1, time⟩ : Point Rational)) ^ 2))
    (congrArg (fun value : Pair Rational 1 => (⟨value.re, value.im⟩ : Point Rational))
      (corner_value side time)).symm)

/-- Retained physical/domain corner comparisons preserve full turn and raw readings by genuine whole-path scaling. -/
private theorem corner_physical_readings (side : Fin 4) :
    ((Corners.comparisons.get side).get 1).traversal.turn = (cornerComparisons.get side).traversal.turn ∧
      ((Corners.edges.get side).get 1).doubledWinding = (cornerEdges.get side).doubledWinding := by
  let factor := fun time =>
    (Corners.sources.get side).denominator.eval (Point.environment (⟨1, time⟩ : Point Rational)) ^ 2
  have wholeUnit := corner_unit side
  have unit := restriction_interval (Corners.coordinates.get side) (Corners.edges.get side)
    (Corners.edges_original side) 1 ((Corners.comparisons.get side).get 1)
  have interval : (cornerComparisons.get side).interval = ((Corners.comparisons.get side).get 1).interval :=
    (Interval.Bounds.mk.injEq _ _ _ _ _ _).mpr
      ⟨((cornerComparisons.get side).start_eq.trans wholeUnit.1).trans unit.1.symm,
        ((cornerComparisons.get side).stop_eq.trans wholeUnit.2).trans unit.2.symm⟩
  have positive (time : Rational) (inside : (cornerComparisons.get side).interval.Contains time) :
      0 < factor time := by
    have lower : 0 ≤ time := wholeUnit.1 ▸ ((cornerComparisons.get side).start_eq ▸ inside.1)
    have upper : time ≤ 1 := wholeUnit.2 ▸ ((cornerComparisons.get side).stop_eq ▸ inside.2)
    exact (by decide : (0 : Rational) < 1).trans_le (Corners.denominator_lower side ⟨1, time⟩
      ⟨(by decide : (0 : Rational) ≤ 1), (by decide : (1 : Rational) ≤ 1), lower, upper⟩)
  have reading (time : Rational) (_inside : (cornerComparisons.get side).interval.Contains time) :
      Path.value ((Corners.edges.get side).get 1) (1 : Rational) time =
        Pair.scale (factor time) (Path.value (cornerEdges.get side) (1 : Rational) time) :=
    (restriction_right_value (Corners.coordinates.get side) (Corners.edges.get side)
      (Corners.edges_original side) time).trans
      (congrArg (fun point : Point Rational => (⟨point.x, point.y⟩ : Pair Rational 1))
        (corner_terminal_image side time))
  exact ⟨(cornerComparisons.get side).turn_eq_of_positive_scale ((Corners.comparisons.get side).get 1)
    interval factor positive reading,
    (cornerComparisons.get side).raw_eq_of_positive_scale ((Corners.comparisons.get side).get 1)
      interval factor positive reading⟩

/-- At the source base, each Jacobian field reads its retained base ray with its actual denominator square. -/
private theorem base_reference_image (side : Fin 4) (time : Rational) :
    Grid.image (coordinates.get side 0) (coordinates.get side 1) ⟨0, time⟩ =
      Point.Vector.scale ((sources.get side).denominator.eval (Point.environment (⟨0, time⟩ : Point Rational)) ^ 2)
        ⟨(axes.get side).re, (axes.get side).im⟩ := by
  have actual := Grid.Jacobian.base_image expressions (⟨0, 0⟩ : Canonical)
    (starts.get side) (finishes.get side) (vectors.get side)
    (directions.get side) (parameters.get side) (results.get side)
    (direction_original side) (parameters_original side) (parameterSources.get side) (realizations.get side)
    (sources.get side) (coordinates.get side) (coordinates_original side) baseMatrix.matrix rfl
    (map_defined (⟨0, 0⟩ : Canonical) (by decide)) time
  exact actual.trans (congrArg
    (Point.Vector.scale ((sources.get side).denominator.eval (Point.environment (⟨0, time⟩ : Point Rational)) ^ 2))
    (base_action side))

/-- Independent domain/raw-reference scans preserve full turn and raw by actual base-Jacobian geometry. -/
private theorem reference_readings (side : Fin 4) :
    ((comparisons.get side).get 3).traversal.turn = (references.get side).traversal.turn ∧
      ((edges.get side).get 3).doubledWinding = (referenceEdges.get side).doubledWinding := by
  let factor := fun time =>
    (sources.get side).denominator.eval (Point.environment (⟨0, time⟩ : Point Rational)) ^ 2
  have unit := restriction_interval (coordinates.get side) (edges.get side) (edges_original side) 3
    ((comparisons.get side).get 3)
  have interval : (references.get side).interval = ((comparisons.get side).get 3).interval :=
    (reference_interval side).trans ((Interval.Bounds.mk.injEq _ _ _ _ _ _).mpr ⟨unit.1, unit.2⟩).symm
  have positive (time : Rational) (inside : (references.get side).interval.Contains time) : 0 < factor time := by
    rewrite [reference_interval side] at inside
    exact (by decide : (0 : Rational) < 1).trans_le (denominator_lower side ⟨0, time⟩
      ⟨(by decide : (0 : Rational) ≤ 0), (by decide : (0 : Rational) ≤ 1), inside.1, inside.2⟩)
  have reading (time : Rational) (_inside : (references.get side).interval.Contains time) :
      Path.value ((edges.get side).get 3) (1 : Rational) time =
        Pair.scale (factor time) (Path.value (referenceEdges.get side) (1 : Rational) time) := by
    rewrite [reference_value side time]
    exact (restriction_raw_value (coordinates.get side) (edges.get side) (edges_original side) time).trans
      (congrArg (fun point : Point Rational => (⟨point.x, point.y⟩ : Pair Rational 1))
        (base_reference_image side time))
  exact ⟨(references.get side).turn_eq_of_positive_scale ((comparisons.get side).get 3)
    interval factor positive reading,
    (references.get side).raw_eq_of_positive_scale ((comparisons.get side).get 3)
      interval factor positive reading⟩

/-- Actual base Jacobian actions identify the same retained corner reference image with its true raw square. -/
private theorem corner_reference_image (side : Fin 4) (time : Rational) :
    Grid.image (Corners.coordinates.get side 0) (Corners.coordinates.get side 1) ⟨0, time⟩ =
      Point.Vector.scale
        ((Corners.sources.get side).denominator.eval (Point.environment (⟨0, time⟩ : Point Rational)) ^ 2)
        ⟨(Path.value (referenceCornerEdges.get side) (1 : Rational) time).re,
          (Path.value (referenceCornerEdges.get side) (1 : Rational) time).im⟩ := by
  have first : Point.Vector.transform baseMatrix.matrix (vectors.get side) =
      (⟨(referenceFirsts.get side).re, (referenceFirsts.get side).im⟩ : Point Rational) :=
    base_action side
  have last : Point.Vector.transform baseMatrix.matrix (vectors.get (successors.get side)) =
      (⟨(referenceLasts.get side).re, (referenceLasts.get side).im⟩ : Point Rational) := by
    have retained : referenceLasts.get side = axes.get (successors.get side) :=
      vectorOfFn_apply (fun entry : Fin 4 => axes.get (successors.get entry)) side
    exact (base_action (successors.get side)).trans
      (congrArg (fun value : Canonical => (⟨value.re, value.im⟩ : Point Rational)) retained.symm)
  have actual := Grid.Jacobian.Corner.base_image expressions (⟨0, 0⟩ : Canonical) (finishes.get side)
    (vectors.get side) (vectors.get (successors.get side)) (Corners.points.get side) (Corners.rays.get side)
    (Corners.results.get side) (Corners.points_original side) (Corners.rays_original side)
    (Corners.results_original side) (Corners.sources.get side) (Corners.coordinates.get side)
    (Corners.coordinates_original side) baseMatrix.matrix rfl
    (map_defined (⟨0, 0⟩ : Canonical) (by decide)) time
  change Grid.image (Corners.coordinates.get side 0) (Corners.coordinates.get side 1) ⟨0, time⟩ =
    Point.Vector.scale
      ((Corners.sources.get side).denominator.eval (Point.environment (⟨0, time⟩ : Point Rational)) ^ 2)
      ⟨(Point.Vector.transform baseMatrix.matrix (vectors.get side)).x + time *
        ((Point.Vector.transform baseMatrix.matrix (vectors.get (successors.get side))).x -
          (Point.Vector.transform baseMatrix.matrix (vectors.get side)).x),
        (Point.Vector.transform baseMatrix.matrix (vectors.get side)).y + time *
        ((Point.Vector.transform baseMatrix.matrix (vectors.get (successors.get side))).y -
          (Point.Vector.transform baseMatrix.matrix (vectors.get side)).y)⟩ at actual
  rewrite [first, last] at actual
  exact actual.trans (congrArg
    (Point.Vector.scale
      ((Corners.sources.get side).denominator.eval (Point.environment (⟨0, time⟩ : Point Rational)) ^ 2))
    (congrArg (fun value : Pair Rational 1 => (⟨value.re, value.im⟩ : Point Rational))
      (reference_corner_value side time)).symm)

/-- Actual base geometry compares both retained corner references in full turn and raw, without a proposed reading. -/
private theorem corner_reference_readings (side : Fin 4) :
    ((Corners.comparisons.get side).get 3).traversal.turn = (referenceCornerComparisons.get side).traversal.turn ∧
      ((Corners.edges.get side).get 3).doubledWinding = (referenceCornerEdges.get side).doubledWinding := by
  let factor := fun time =>
    (Corners.sources.get side).denominator.eval (Point.environment (⟨0, time⟩ : Point Rational)) ^ 2
  have wholeUnit := reference_corner_unit side
  have unit := restriction_interval (Corners.coordinates.get side) (Corners.edges.get side)
    (Corners.edges_original side) 3 ((Corners.comparisons.get side).get 3)
  have interval : (referenceCornerComparisons.get side).interval =
      ((Corners.comparisons.get side).get 3).interval :=
    (Interval.Bounds.mk.injEq _ _ _ _ _ _).mpr
      ⟨((referenceCornerComparisons.get side).start_eq.trans wholeUnit.1).trans unit.1.symm,
        ((referenceCornerComparisons.get side).stop_eq.trans wholeUnit.2).trans unit.2.symm⟩
  have positive (time : Rational) (inside : (referenceCornerComparisons.get side).interval.Contains time) :
      0 < factor time := by
    have lower : 0 ≤ time := wholeUnit.1 ▸ ((referenceCornerComparisons.get side).start_eq ▸ inside.1)
    have upper : time ≤ 1 := wholeUnit.2 ▸ ((referenceCornerComparisons.get side).stop_eq ▸ inside.2)
    exact (by decide : (0 : Rational) < 1).trans_le (Corners.denominator_lower side ⟨0, time⟩
      ⟨(by decide : (0 : Rational) ≤ 0), (by decide : (0 : Rational) ≤ 1), lower, upper⟩)
  have reading (time : Rational) (_inside : (referenceCornerComparisons.get side).interval.Contains time) :
      Path.value ((Corners.edges.get side).get 3) (1 : Rational) time =
        Pair.scale (factor time) (Path.value (referenceCornerEdges.get side) (1 : Rational) time) :=
    (restriction_raw_value (Corners.coordinates.get side) (Corners.edges.get side)
      (Corners.edges_original side) time).trans
      (congrArg (fun point : Point Rational => (⟨point.x, point.y⟩ : Pair Rational 1))
        (corner_reference_image side time))
  exact ⟨(referenceCornerComparisons.get side).turn_eq_of_positive_scale ((Corners.comparisons.get side).get 3)
    interval factor positive reading,
    (referenceCornerComparisons.get side).raw_eq_of_positive_scale ((Corners.comparisons.get side).get 3)
      interval factor positive reading⟩

/-- The saved physical/reference charge follows from all eight Jacobian-domain fillings and endpoint incidence.

The four terminal side and four terminal corner comparisons are related
to the retained physical banks through their actual positive denominator
ratios. Their independently scanned base references keep their complete
turns. Original incidence cancels only the radial connectors before the
same finite folds are transported; no total turn is an input.
-/
private theorem physical_reference : Boundary.physicalCharge = referenceCharge := by
  have sidePhysical := Lifted.sum_congr (by decide : (0 : Rational) < 1) word
    (fun side => ((comparisons.get side).get 1).traversal.turn)
    (fun side => (Boundary.comparisons.get side).traversal.turn)
    (fun side _member => (physical_readings side).1)
  have cornerPhysical := Lifted.sum_congr (by decide : (0 : Rational) < 1) word
    (fun side => ((Corners.comparisons.get side).get 1).traversal.turn)
    (fun side => (cornerComparisons.get side).traversal.turn)
    (fun side _member => (corner_physical_readings side).1)
  have sideReference := Lifted.sum_congr (by decide : (0 : Rational) < 1) word
    (fun side => ((comparisons.get side).get 3).traversal.turn)
    (fun side => (references.get side).traversal.turn)
    (fun side _member => (reference_readings side).1)
  have cornerReference := Lifted.sum_congr (by decide : (0 : Rational) < 1) word
    (fun side => ((Corners.comparisons.get side).get 3).traversal.turn)
    (fun side => (referenceCornerComparisons.get side).traversal.turn)
    (fun side _member => (corner_reference_readings side).1)
  have physical := congrArg₂ (fun first last : Lifted (1 : Rational) => Lifted.compose first last)
    sidePhysical cornerPhysical
  have reference := congrArg₂ (fun first last : Lifted (1 : Rational) => Lifted.compose first last)
    sideReference cornerReference
  exact physical.symm.trans (closed_reading.trans reference)

end Domain

/-- Actual chart orientation relates the full closed physical tangent bank to the independent mesh reference.

All eight genuine Jacobian-domain fillings and their independent scans
derive the same physical/reference charge through actual endpoint
incidence and positive denominator ratios. The chart has negative Jacobian, so the
inverse of its derived clockwise charge has the original positive
parameter-mesh reference's full signed turn. Independent checked links
and actual reference scans determine Euler; no desired count or balance
is supplied.
-/
theorem physical_mesh_reference : physicalCharge.inverse = meshReference.path.original.turn := by
  have physical := congrArg Lifted.inverse (Domain.physical_reference.trans reference_clockwise)
  rewrite [Lifted.inverse_inverse] at physical
  have reference := mesh_reference_turn
  rewrite [Quadrilateral.euler] at reference
  exact physical.trans reference.symm

/-- The same complete physical/reference construction has the independent original mesh Euler coefficient. -/
theorem physical_euler : physicalCharge.inverse =
    Lifted.integerTurns (by decide : (0 : Rational) < 1) Quadrilateral.disk.eulerCharacteristic :=
  physical_mesh_reference.trans mesh_reference_turn

/-- The same physical boundary reaches the genuine mapped mesh-corner reading through its retained domain fillings. -/
private theorem physical_mapped_mesh : physicalCharge = mappedMeshCharge :=
  (Lifted.inverse_inverse physicalCharge).symm.trans
    ((congrArg Lifted.inverse physical_mesh_reference).trans mapped_mesh_reference.symm)

end Boundary

end JacobianContraction

end TestPurelib.RationalFunctions.MappedBoxStokes
