module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeNorth.AngularSourceHorizontalReversal

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.North.Angular
import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeNorth.AngularSourceHorizontal

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.Triangle

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.North.Mesh

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.North

public import Purelib.Geometry.Rational.Plane.Turn.Path.Differential
public import Purelib.Polynomial.Dense.Rational.Pair.Path.Differential
import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
public import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Geometry.Rational.Plane.Turn.Differential
public import Purelib.Integration.Program.Comparison
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Polynomial.Dense.Derivative
import Purelib.Integration.Program.Gaussian.Rational.Affine
import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.Geometry.Rational.Affine
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.RationalFunctions.Ascending.Rational.Basic
import Purelib.RationalFunctions.Multivariate.Restriction
import Purelib.Polynomial.Ascending.Rational.GaussianEvaluation
import Purelib.Polynomial.Ascending.Rational.Dense
import Purelib.Polynomial.Multivariate.Rational.Restriction
import Purelib.Approximation.Gaussian.Name.Coherent
public import Purelib.Data.Gaussian.Basic
import Purelib.Polynomial.Multivariate.Rational.Partial
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Polynomial.Dense.Basic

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

namespace Coframe.North.Angular.Source.Horizontal.Attachment

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Metric.Connection.Scaled (FrameChange)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Polynomial.Ascending.Rational
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Algebra.Quadratic (Pair)

/-- The same original horizontal restriction reads its actual retained coordinate table. -/
private theorem horizontal_value (table : Sparse Rational 2) (time : Rational) :
    (Dense.toDense (Sparse.horizontal 1 table)).eval time =
      table.eval (Point.environment (⟨time, 1⟩ : Point Rational)) := by
  rewrite [Dense.eval]
  have actual := congrArg Basic.re (Sparse.horizontal_eval 1 time table)
  change (GaussianEvaluation.eval (Sparse.horizontal 1 table)
    (RationalEmbedding.ComplexLog.scalar time)).re = _ at actual
  rewrite [GaussianEvaluation.eval_scalar] at actual
  exact actual

/-- The same retained horizontal table's genuine formal derivative reads its actual first sparse partial. -/
private theorem horizontal_partial (table : Sparse Rational 2) (time : Rational) :
    (Purelib.Polynomial.Dense.Derivative.derivative (Dense.toDense (Sparse.horizontal 1 table))).eval time =
      (table.derivative 0).eval (Point.environment (⟨time, 1⟩ : Point Rational)) := by
  rewrite [Dense.derivative_eval]
  have actual := congrArg Basic.re (Sparse.horizontal_derivative_eval 1 time table)
  change (GaussianEvaluation.eval (Derivative.derivative (Sparse.horizontal 1 table))
    (RationalEmbedding.ComplexLog.scalar time)).re = _ at actual
  rewrite [GaussianEvaluation.eval_scalar] at actual
  exact actual

/-- The genuine horizontal restriction reads the same retained north top image point. -/
private theorem horizontal_position (time : Rational) :
    Path.value (⟨Dense.toDense (Sparse.horizontal 1 (coordinates 0)),
      Dense.toDense (Sparse.horizontal 1 (coordinates 1)), 0, 1⟩ : PolynomialEdge) 1 time =
      (⟨(coordinates 0).eval (Point.environment (⟨time, 1⟩ : Point Rational)),
        (coordinates 1).eval (Point.environment (⟨time, 1⟩ : Point Rational))⟩ : Pair Rational 1) := by
  apply Pair.ext <;> exact horizontal_value _ _

/-- The actual retained north top edge keeps its descending time and the genuine next bottom edge keeps its order. -/
private theorem connector_value (time : Rational) :
    Path.value ((Triangle.whole 3).edges 0) 1 time =
      (⟨(coordinates 0).eval (Point.environment (⟨time, 1⟩ : Point Rational)),
        (coordinates 1).eval (Point.environment (⟨time, 1⟩ : Point Rational))⟩ : Pair Rational 1) := by
  have previous := (Triangle.whole 2).value 2 (1 - time)
  rewrite [Triangle.top_parameter] at previous
  have reading := congrArg (fun selected =>
    let actual := Grid.image (selected 0) (selected 1) (⟨time, 1⟩ : Canonical)
    (⟨actual.x, actual.y⟩ : Pair Rational 1)) Triangle.north_coordinates
  exact (Triangle.reflected 2 time).trans (previous.trans reading)

/-- The saved neighboring connector scan supplies true whole-interval zero exclusion at its original endpoints. -/
private theorem connector_nonzero (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Path.value ((Triangle.whole 3).edges 0) 1 time ≠ 0 := by
  have actual := ((Triangle.whole 3).comparisons.get 0).eval_ne_zero
    ⟨((Triangle.whole 3).unit 0).1.trans_le lower,
      upper.trans_eq ((Triangle.whole 3).unit 0).2.symm⟩
  intro zero
  rcases actual with real | imaginary
  · exact real (congrArg Pair.re zero)
  · exact imaginary (congrArg Pair.im zero)

/-- Original image jets and reflected whole-polynomial geometry identify the actual next connector coefficient. -/
private theorem coefficient (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Reversal.coefficient time =
      (⟨Path.turning ((Triangle.whole 3).edges 0) ((Triangle.whole 3).edges 0).derivatives 1 time, 0⟩ :
        Canonical) := by
  let edge : PolynomialEdge := ⟨Dense.toDense (Sparse.horizontal 1 (coordinates 0)),
    Dense.toDense (Sparse.horizontal 1 (coordinates 1)), 0, 1⟩
  have position (amount : Rational) : Path.value edge 1 amount =
      Path.value ((Triangle.whole 3).edges 0) 1 amount :=
    (horizontal_position amount).trans (connector_value amount).symm
  have targetNonzero : Path.value edge 1 time ≠ 0 := by
    intro zero
    exact connector_nonzero time lower upper ((position time).symm.trans zero)
  have samples (amount : Rational) (_afterZero : 0 < amount) (_beforeOne : amount < 1) :
      Pair.scale ((DensePolynomial.constant (1 : Rational)).eval amount) (Path.value edge 1 amount) =
        Pair.scale ((DensePolynomial.constant (1 : Rational)).eval amount)
          (Path.value ((Triangle.whole 3).edges 0) 1 (0 + 1 * amount)) :=
    congrArg (Pair.scale ((DensePolynomial.constant (1 : Rational)).eval amount))
      ((position amount).trans (congrArg (Path.value ((Triangle.whole 3).edges 0) 1) (by ring1)))
  have sourceNonzero : Path.value ((Triangle.whole 3).edges 0) 1 (0 + 1 * time) ≠ 0 := by
    rewrite [show (0 : Rational) + 1 * time = time by ring1]
    exact connector_nonzero time lower upper
  have sameTurn := Path.turning_affine_of_cross_scaled_values ((Triangle.whole 3).edges 0) edge
    (DensePolynomial.constant 1) (DensePolynomial.constant 1) _ _ rfl rfl 1 (by decide)
    0 1 0 1 (by decide) samples time sourceNonzero targetNonzero
    (by rewrite [DensePolynomial.eval_constant]; decide) (by rewrite [DensePolynomial.eval_constant]; decide)
  rewrite [show (0 : Rational) + 1 * time = time by ring1] at sameTurn
  have same : Path.turning edge edge.derivatives 1 time =
      Path.turning ((Triangle.whole 3).edges 0) ((Triangle.whole 3).edges 0).derivatives 1 time :=
    sameTurn.trans (by ring1)
  have firstValue (axis : Fin 2) :
      ((first.get 0).get axis).eval (Point.environment (⟨time, 1⟩ : Point Rational)) =
        ((coordinates axis).derivative 0).eval (Point.environment (⟨time, 1⟩ : Point Rational)) := by
    rewrite [first_equations 0 axis]
    rcases (by decide : ∀ axis : Fin 2, axis = 0 ∨ axis = 1) axis with rfl | rfl
    · rewrite [Point.environment_zero]
      dsimp only [image]
      exact RationalFunction.derivative_eval_ofPolynomial _ _ _
    · rewrite [Point.environment_one]
      dsimp only [image]
      exact RationalFunction.derivative_eval_ofPolynomial _ _ _
  have inside : Box.unit.Contains (⟨time, 1⟩ : Canonical) :=
    ⟨lower, upper, (show (0 : Rational) ≤ 1 by decide), (show (1 : Rational) ≤ 1 by decide)⟩
  have form := FrameChange.formOfFirst_eval image first first_equations norm (⟨time, 1⟩ : Point Rational)
    (image_defined _) (norm_defined _) (norm_nonzero (⟨time, 1⟩ : Canonical) inside) 0
  rewrite [← form_original 0, firstValue 0, firstValue 1, norm_value] at form
  dsimp only [image, RationalMap.eval] at form
  rewrite [RationalFunction.eval_ofPolynomial, RationalFunction.eval_ofPolynomial] at form
  have angular : (forms.get 0).eval (Point.environment (⟨time, 1⟩ : Point Rational)) =
      Path.turning edge edge.derivatives 1 time := by
    dsimp only [Path.turning]
    rewrite [PolynomialEdge.tangent_readback edge edge.derivatives rfl]
    dsimp only [Differential.eta, Path.value, edge, Pair.norm]
    rewrite [horizontal_value, horizontal_value, horizontal_partial, horizontal_partial]
    exact form.trans (congrArg (fun denominator : Rational =>
      ((coordinates 0).eval (Point.environment (⟨time, 1⟩ : Point Rational)) *
          ((coordinates 1).derivative 0).eval (Point.environment (⟨time, 1⟩ : Point Rational)) -
        (coordinates 1).eval (Point.environment (⟨time, 1⟩ : Point Rational)) *
          ((coordinates 0).derivative 0).eval (Point.environment (⟨time, 1⟩ : Point Rational))) / denominator)
      (by ring1))
  have restriction := (forms.get 0).horizontal_eval 1 time
    (form_defined (⟨time, 1⟩ : Canonical) inside 0)
  change (raw.get 1).eval ⟨time, 0⟩ = _
  rewrite [raw_original]
  exact restriction.trans (congrArg (fun value : Rational => (⟨value, 0⟩ : Canonical)) (angular.trans same))

/-- The same original descending north top retains zero exclusion on its entire original unit interval. -/
private theorem top_nonzero (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Path.value ((Triangle.whole 2).edges 2) 1 time ≠ 0 := by
  have actual := ((Triangle.whole 2).comparisons.get 2).eval_ne_zero
    ⟨((Triangle.whole 2).unit 2).1.trans_le lower, upper.trans_eq ((Triangle.whole 2).unit 2).2.symm⟩
  intro zero
  rcases actual with real | imaginary
  · exact real (congrArg Pair.re zero)
  · exact imaginary (congrArg Pair.im zero)

/-- The original adjacent whole connector derivatives retain the actual time reflection and negative derivative. -/
private theorem reflected_turning (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Path.turning ((Triangle.whole 3).edges 0) ((Triangle.whole 3).edges 0).derivatives 1 time =
      -Path.turning ((Triangle.whole 2).edges 2) ((Triangle.whole 2).edges 2).derivatives 1 (1 - time) := by
  have afterZero := Arithmetic.sub_nonneg_direct upper
  have beforeOne : 1 - time ≤ (1 : Rational) :=
    (Arithmetic.sub_le_sub_left_direct lower 1).trans_eq (by ring1)
  have values (amount : Rational) (_lower : 0 < amount) (_upper : amount < 1) :
      Pair.scale ((DensePolynomial.constant (1 : Rational)).eval amount)
          (Path.value ((Triangle.whole 3).edges 0) 1 amount) =
        Pair.scale ((DensePolynomial.constant (1 : Rational)).eval amount)
          (Path.value ((Triangle.whole 2).edges 2) 1 (1 + -1 * amount)) :=
    congrArg (Pair.scale ((DensePolynomial.constant (1 : Rational)).eval amount))
      ((Triangle.reflected 2 amount).trans
        (congrArg (Path.value ((Triangle.whole 2).edges 2) 1) (by ring1)))
  have sourceNonzero : Path.value ((Triangle.whole 2).edges 2) 1 (1 + -1 * time) ≠ 0 := by
    rewrite [show (1 : Rational) + -1 * time = 1 - time by ring1]
    exact top_nonzero (1 - time) afterZero beforeOne
  have actual := Path.turning_affine_of_cross_scaled_values
    ((Triangle.whole 2).edges 2) ((Triangle.whole 3).edges 0)
    (DensePolynomial.constant 1) (DensePolynomial.constant 1) _ _ rfl rfl 1 (by decide)
    1 (-1) 0 1 (by decide) values time sourceNonzero (connector_nonzero time lower upper)
    (by rewrite [DensePolynomial.eval_constant]; decide) (by rewrite [DensePolynomial.eval_constant]; decide)
  rewrite [show (1 : Rational) + -1 * time = 1 - time by ring1] at actual
  exact actual.trans (by ring1)

/-- The saved descending top source coefficient is its original whole edge's genuine turning differential. -/
private theorem top_coefficient (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    ((⟨(intervals.get 1).finish - (intervals.get 1).start, 0⟩ : Canonical) *
      (raw.get 1).eval
        ⟨(intervals.get 1).start + ((intervals.get 1).finish - (intervals.get 1).start) * time, 0⟩) =
      (⟨Path.turning ((Triangle.whole 2).edges 2) ((Triangle.whole 2).edges 2).derivatives 1 time, 0⟩ :
        Canonical) := by
  have afterZero := Arithmetic.sub_nonneg_direct upper
  have beforeOne : 1 - time ≤ (1 : Rational) :=
    (Arithmetic.sub_le_sub_left_direct lower 1).trans_eq (by ring1)
  have actual := congrArg (fun value : Canonical => -value) (Reversal.coefficient_reverse (1 - time))
  have negneg (value : Canonical) : - -value = value := by
    apply Basic.ext <;> dsimp only [Basic.neg_re, Basic.neg_im] <;> ring1
  rewrite [show (1 : Rational) - (1 - time) = time by ring1, negneg] at actual
  have next := coefficient (1 - time) afterZero beforeOne
  have reflected := reflected_turning (1 - time) afterZero beforeOne
  rewrite [show (1 : Rational) - (1 - time) = time by ring1] at reflected
  exact actual.symm.trans ((congrArg (fun value : Canonical => -value) next).trans
    ((congrArg (fun value : Rational => -(⟨value, 0⟩ : Canonical)) reflected).trans (by
      apply Basic.ext <;> dsimp only [Basic.neg_re, Basic.neg_im] <;> ring1)))

/-- The old descending top programme admits the angular source of its same original polynomial edge. -/
private theorem top_admitted : (sources.get 1).program.Admits (fun time =>
    (⟨Path.turning ((Triangle.whole 2).edges 2) ((Triangle.whole 2).edges 2).derivatives 1 time, 0⟩ : Canonical)) :=
  (signed_admitted 1).congr top_coefficient

/-- The original forward top programme is adopted as a source for its actual neighboring retained bottom edge. -/
public abbrev program := Reversal.program

/-- The same complete new forward observation remains the retained parent at the neighboring occurrence. -/
public abbrev observation : program.Observation := Reversal.observation

/-- Actual whole-polynomial jets admit that same saved programme to the neighboring connector coefficient. -/
public theorem admitted : program.Admits (fun time =>
    (⟨Path.turning ((Triangle.whole 3).edges 0) ((Triangle.whole 3).edges 0).derivatives 1 time, 0⟩ : Canonical)) :=
  Reversal.admitted.congr coefficient

/-- The neighboring source retains its complete original top programme, rather than a reconstructed source. -/
private theorem program_original : program = Reversal.program := by rfl

/-- The actual neighbor adopts the entire saved forward observation, including both its geometry and controller. -/
private theorem observation_original : HEq observation Reversal.observation := by rfl

/-- The actual neighbor's saved controller remains the same original complete comparison pointer. -/
private theorem comparison_original : HEq observation.comparison Reversal.observation.comparison := by rfl

/-- Keep the entire same neighbor observation and its actual completed comparison as retained data. -/
private def saved := (observation, observation.comparison)

/-- The complete neighbor cache adopter retains both exact original values. -/
private theorem saved_original : saved = (Reversal.observation, Reversal.observation.comparison) := by rfl

/-- The exact original reverse-FTC cancellation now has the two genuinely adjacent original geometric sources. -/
@[expose] public def cancellation := Reversal.cancellation

/-- The paid cancellation is the same saved factor with no observation or controller factory replay. -/
private theorem cancellation_original : cancellation = Reversal.cancellation := by rfl

end Coframe.North.Angular.Source.Horizontal.Attachment

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
