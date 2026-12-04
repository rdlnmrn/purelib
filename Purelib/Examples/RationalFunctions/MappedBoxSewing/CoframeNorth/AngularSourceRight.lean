module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.North.Angular

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.North

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Traces.Sources.Curvature

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Traces
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Relative
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.RelativeScans

import Purelib.RationalFunctions.Curve.Turning
import Purelib.Geometry.Rational.Plane.Turn.Path.Differential
import Purelib.Polynomial.Dense.Rational.Pair.Path.Differential
import Purelib.Algebra.Quadratic.Pair.Scale
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
import Purelib.Geometry.Plane.Metric.Connection.Scaled
import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange
import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Curve
import Purelib.RationalFunctions.Curve.Basic
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
public import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Geometry.Rational.Plane.Turn.Differential
public import Purelib.Integration.Program.Comparison
import Purelib.Polynomial.Dense.Derivative
import Purelib.Geometry.Plane.Point.RationalMap.Curve
import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Metric.Curvature.Expressions
import Purelib.Geometry.Plane.Metric.Connection.Expressions
import Purelib.Geometry.Plane.Metric.Field.Pullback
import Purelib.Geometry.Plane.Metric.Field
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.RationalFunctions.Multivariate.Composition.Guarded
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Algebra.Quadratic.Pair.Basic
public import Purelib.Geometry.Rational.Box.Polynomial.Rational.Source
import Purelib.Polynomial.Ascending.Rational.GaussianEvaluation
import Purelib.Polynomial.Ascending.Rational.Dense
import Purelib.Polynomial.Multivariate.Rational.Restriction
import Purelib.RationalFunctions.Curve.Turning.Map.Differential
import Purelib.Data.Gaussian.Basic
import Purelib.Polynomial.Multivariate.Rational.Partial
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

namespace Coframe.North.Angular.Source.Right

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
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Polynomial.Ascending.Rational
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning renaming Prepared → CurvePrepared
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Algebra.Quadratic (Pair)
open Jacobian.Boundary

/-- The original vertical restriction retains the actual scalar value of the same sparse coefficient table. -/
private theorem vertical_value (table : Sparse Rational 2) (time : Rational) :
    (Dense.toDense (Sparse.vertical 1 table)).eval time =
      table.eval (Point.environment (⟨1, time⟩ : Point Rational)) := by
  rewrite [Dense.eval]
  have actual := congrArg Basic.re (Sparse.vertical_eval 1 time table)
  change (GaussianEvaluation.eval (Sparse.vertical 1 table)
    (RationalEmbedding.ComplexLog.scalar time)).re = _ at actual
  rewrite [GaussianEvaluation.eval_scalar] at actual
  exact actual

/-- The same original vertical table's formal derivative reads its genuine transverse sparse partial. -/
private theorem vertical_partial (table : Sparse Rational 2) (time : Rational) :
    (Purelib.Polynomial.Dense.Derivative.derivative (Dense.toDense (Sparse.vertical 1 table))).eval time =
      (table.derivative 1).eval (Point.environment (⟨1, time⟩ : Point Rational)) := by
  rewrite [Dense.derivative_eval]
  have actual := congrArg Basic.re (Sparse.vertical_derivative_eval 1 time table)
  change (GaussianEvaluation.eval (Derivative.derivative (Sparse.vertical 1 table))
    (RationalEmbedding.ComplexLog.scalar time)).re = _ at actual
  rewrite [GaussianEvaluation.eval_scalar] at actual
  exact actual

/-- Two original vertical restrictions read the same whole coordinate curve, independently of all scans. -/
private theorem vertical_position (horizontal vertical : Sparse Rational 2) (edge : PolynomialEdge)
    (original : edge = ⟨Dense.toDense (Sparse.vertical 1 horizontal),
      Dense.toDense (Sparse.vertical 1 vertical), 0, 1⟩) (time : Rational) :
    Path.value edge 1 time =
      (⟨horizontal.eval (Point.environment (⟨1, time⟩ : Point Rational)),
        vertical.eval (Point.environment (⟨1, time⟩ : Point Rational))⟩ : Pair Rational 1) := by
  rewrite [original]
  apply Pair.ext <;> exact vertical_value _ _

/-- Original coordinate derivative laws give the true angular quotient on the whole vertical restriction. -/
private theorem vertical_turning (horizontal vertical : Sparse Rational 2) (edge : PolynomialEdge)
    (original : edge = ⟨Dense.toDense (Sparse.vertical 1 horizontal),
      Dense.toDense (Sparse.vertical 1 vertical), 0, 1⟩) (time : Rational) :
    Path.turning edge edge.derivatives 1 time =
      (horizontal.eval (Point.environment (⟨1, time⟩ : Point Rational)) *
          (vertical.derivative 1).eval (Point.environment (⟨1, time⟩ : Point Rational)) -
        vertical.eval (Point.environment (⟨1, time⟩ : Point Rational)) *
          (horizontal.derivative 1).eval (Point.environment (⟨1, time⟩ : Point Rational))) /
      (horizontal.eval (Point.environment (⟨1, time⟩ : Point Rational)) ^ 2 +
        vertical.eval (Point.environment (⟨1, time⟩ : Point Rational)) ^ 2) := by
  dsimp only [Path.turning]
  rewrite [PolynomialEdge.tangent_readback edge edge.derivatives rfl, original]
  dsimp only [Differential.eta, Path.value, Pair.norm]
  rewrite [vertical_value, vertical_value, vertical_partial, vertical_partial]
  apply congrArg (fun denominator : Rational =>
    (horizontal.eval (Point.environment (⟨1, time⟩ : Point Rational)) *
      (vertical.derivative 1).eval (Point.environment (⟨1, time⟩ : Point Rational)) -
    vertical.eval (Point.environment (⟨1, time⟩ : Point Rational)) *
      (horizontal.derivative 1).eval (Point.environment (⟨1, time⟩ : Point Rational))) / denominator)
  ring1

/-- Both genuine original row denominators make the same retained coframe clearing exactly one in this chart. -/
private theorem clearing_one (point : Point Rational) : Coframe.retained.1.eval (Point.environment point) = 1 := by
  dsimp only [Coframe.retained]
  rewrite [Matrix.RationalFunctions.squareCoefficients_eq]
  change (Sparse.mul Coframe.first.denominator Coframe.last.denominator).eval (Point.environment point) = 1
  rewrite [Sparse.eval_mul, North.first_denominator, North.last_denominator]
  decide

/-- The actual full terminal curve is the SAME old relative cleared edge, with all whole-interval values retained. -/
private theorem terminal_value (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    terminal time = Path.value (PhysicalSources.Relative.retained.get 1).preparation.edge 1 time := by
  have actual := terminal_relative time lower upper
  have factor := congrArg (fun value : Rational => Pair.scale (value ^ 2)
    ((PhysicalSources.Relative.retained.get 1).preparation.position 1 time))
      (clearing_one ((sourcePoints time).get 1))
  exact actual.trans (factor.trans ((show Pair.scale ((1 : Rational) ^ 2)
    ((PhysicalSources.Relative.retained.get 1).preparation.position 1 time) =
      (PhysicalSources.Relative.retained.get 1).preparation.position 1 time from Pair.scale_one _).trans
        (PhysicalSources.Relative.relative_scan_value 1 time).symm))

/-- Same original endpoint and comparison data give whole unit-path zero-exclusion without projection rewriting. -/
private theorem unit_nonzero (edge : PolynomialEdge) (compared : Path.Winding.Comparison edge 1)
    (start : edge.start = 0) (stop : edge.stop = 1)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) : Path.value edge 1 time ≠ 0 := by
  have actual := compared.eval_ne_zero ⟨start.trans_le lower, upper.trans_eq stop.symm⟩
  intro zero
  rcases actual with real | imaginary
  · exact real (congrArg Pair.re zero)
  · exact imaginary (congrArg Pair.im zero)

/-- The same original whole Relative comparison supplies actual zero-exclusion on its original unit interval. -/
private theorem source_nonzero (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Path.value (PhysicalSources.Relative.retained.get 1).preparation.edge 1 time ≠ 0 :=
  unit_nonzero (PhysicalSources.Relative.retained.get 1).preparation.edge
    (PhysicalSources.Relative.Scans.scans.get 1)
    (CurvePrepared.edge_start (PhysicalSources.Relative.retained.get 1).preparation)
    (CurvePrepared.edge_stop (PhysicalSources.Relative.retained.get 1).preparation) time lower upper

/-- True interval-wide polynomial equality preserves the same original derivative turning reading. -/
private theorem same_turning (source target : PolynomialEdge)
    (values : ∀ amount : Rational, 0 < amount → amount < 1 → Path.value target 1 amount = Path.value source 1 amount)
    (time : Rational) (sourceNonzero : Path.value source 1 time ≠ 0)
    (targetNonzero : Path.value target 1 time ≠ 0) :
    Path.turning target target.derivatives 1 time = Path.turning source source.derivatives 1 time := by
  have cross (amount : Rational) (lower : 0 < amount) (upper : amount < 1) :
      Pair.scale ((DensePolynomial.constant (1 : Rational)).eval amount) (Path.value target 1 amount) =
        Pair.scale ((DensePolynomial.constant (1 : Rational)).eval amount)
          (Path.value source 1 (0 + 1 * amount)) :=
    congrArg (Pair.scale ((DensePolynomial.constant (1 : Rational)).eval amount))
      ((values amount lower upper).trans (congrArg (Path.value source 1) (by ring1)))
  have sourceOriginal : Path.value source 1 (0 + 1 * time) ≠ 0 := by
    rewrite [show (0 : Rational) + 1 * time = time by ring1]
    exact sourceNonzero
  have actual := Path.turning_affine_of_cross_scaled_values source target
    (DensePolynomial.constant 1) (DensePolynomial.constant 1) _ _ rfl rfl 1 (by decide)
    0 1 0 1 (by decide) cross time sourceOriginal targetNonzero
    (by rewrite [DensePolynomial.eval_constant]; decide) (by rewrite [DensePolynomial.eval_constant]; decide)
  exact actual.trans ((congrArg (fun amount : Rational => 1 * Path.turning source source.derivatives 1 amount)
    (by ring1)).trans (by ring1))

/-- True original first jets read the exact partials of the SAME terminal coordinate tables. -/
private theorem terminal_first (time : Rational) (axis : Fin 2) :
    ((first.get 1).get axis).eval (Point.environment (⟨1, time⟩ : Point Rational)) =
      ((coordinates axis).derivative 1).eval (Point.environment (⟨1, time⟩ : Point Rational)) := by
  rewrite [first_equations 1 axis]
  rcases (by decide : ∀ axis : Fin 2, axis = 0 ∨ axis = 1) axis with rfl | rfl
  · rewrite [Point.environment_zero]
    dsimp only [image]
    exact RationalFunction.derivative_eval_ofPolynomial _ _ _
  · rewrite [Point.environment_one]
    dsimp only [image]
    exact RationalFunction.derivative_eval_ofPolynomial _ _ _

/-- The actual unit-box right coefficient is its original angular form at the true chronological point. -/
private theorem right_unit (form : RationalFunction 2) (time : Rational) :
    Box.rightCoefficient Box.unit form time =
      (⟨form.eval (Point.environment (⟨1, time⟩ : Point Rational)), 0⟩ : Canonical) := by
  dsimp only [Box.rightCoefficient, Box.unit]
  rewrite [show (0 : Rational) + time * (1 - 0) = time by ring1]
  apply Basic.ext
  · change ((1 : Rational) - 0) * form.eval
      (fun component => if component.val = 0 then 1 else time) =
        form.eval (Point.environment (⟨1, time⟩ : Point Rational))
    apply (show ((1 : Rational) - 0) * form.eval
      (fun component => if component.val = 0 then 1 else time) =
        form.eval (fun component => if component.val = 0 then 1 else time) by ring1).trans
    apply RationalFunction.eval_congr
    intro axis
    rcases (by decide : ∀ axis : Fin 2, axis = 0 ∨ axis = 1) axis with rfl | rfl
    · exact (Point.environment_zero (⟨1, time⟩ : Point Rational)).symm
    · exact (Point.environment_one (⟨1, time⟩ : Point Rational)).symm
  · rfl

/-- The same original prepared quotient and its actual derivative caches read the original unit source coefficient. -/
private theorem prepared_coefficient {curve : Purelib.RationalFunctions.Curve.RationalCurve}
    (prepared : CurvePrepared curve 0 1) (time : Rational) (defined : curve.denominatorAt time ≠ 0)
    (nonzero : prepared.position 1 time ≠ 0) :
    (⟨Path.turning prepared.edge prepared.edge.derivatives 1 time, 0⟩ : Canonical) =
      prepared.turningCoefficient 1 time :=
  (congrArg (fun value : Rational => (⟨value, 0⟩ : Canonical))
    (prepared.edge_turning_parameter (by decide : (0 : Rational) < 1) prepared.edge.derivatives rfl
      time defined nonzero)).trans (CurvePrepared.turningCoefficient_unit prepared 1 time).symm

/-- Whole polynomial geometry and actual original quotient jets identify the terminal angular coefficient. -/
private theorem coefficient (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Box.rightCoefficient Box.unit (forms.get 1) time = PhysicalSources.Relative.coefficient 1 time := by
  let edge : PolynomialEdge := ⟨Dense.toDense (Sparse.vertical 1 (coordinates 0)),
    Dense.toDense (Sparse.vertical 1 (coordinates 1)), 0, 1⟩
  have position (amount : Rational) : Path.value edge 1 amount = terminal amount :=
    vertical_position (coordinates 0) (coordinates 1) edge rfl amount
  have values (amount : Rational) (afterZero : 0 < amount) (beforeOne : amount < 1) :
      Path.value edge 1 amount = Path.value (PhysicalSources.Relative.retained.get 1).preparation.edge 1 amount :=
    (position amount).trans (terminal_value amount afterZero.le beforeOne.le)
  have targetNonzero : Path.value edge 1 time ≠ 0 := by
    intro zero
    exact source_nonzero time lower upper
      (((position time).trans (terminal_value time lower upper)).symm.trans zero)
  have sameTurn := same_turning (PhysicalSources.Relative.retained.get 1).preparation.edge edge
    values time (source_nonzero time lower upper) targetNonzero
  have inside : Box.unit.Contains (⟨1, time⟩ : Canonical) :=
    ⟨(show (0 : Rational) ≤ 1 by decide), (show (1 : Rational) ≤ 1 by decide), lower, upper⟩
  have form := FrameChange.formOfFirst_eval image first first_equations norm (⟨1, time⟩ : Point Rational)
    (image_defined _) (norm_defined _) (norm_nonzero _ inside) 1
  rewrite [← form_original 1, terminal_first time 0, terminal_first time 1, norm_value] at form
  dsimp only [image, RationalMap.eval] at form
  rewrite [RationalFunction.eval_ofPolynomial, RationalFunction.eval_ofPolynomial] at form
  have quotient := (vertical_turning (coordinates 0) (coordinates 1) edge rfl time).symm.trans sameTurn
  have formEdge : (forms.get 1).eval (Point.environment (⟨1, time⟩ : Point Rational)) =
      Path.turning (PhysicalSources.Relative.retained.get 1).preparation.edge
        (PhysicalSources.Relative.retained.get 1).preparation.edge.derivatives 1 time :=
    form.trans ((congrArg (fun denominator : Rational =>
      ((coordinates 0).eval (Point.environment (⟨1, time⟩ : Point Rational)) *
        ((coordinates 1).derivative 1).eval (Point.environment (⟨1, time⟩ : Point Rational)) -
      (coordinates 1).eval (Point.environment (⟨1, time⟩ : Point Rational)) *
        ((coordinates 0).derivative 1).eval (Point.environment (⟨1, time⟩ : Point Rational))) / denominator)
      (by ring1)).trans quotient)
  have defined : (PhysicalSources.Relative.retained.get 1).horizontal.curve.denominatorAt time ≠ 0 := by
    rewrite [PhysicalSources.Relative.Scans.relative_denominator]
    decide
  have pointNonzero : (PhysicalSources.Relative.retained.get 1).preparation.position 1 time ≠ 0 := by
    intro zero
    exact source_nonzero time lower upper ((PhysicalSources.Relative.relative_scan_value 1 time).trans zero)
  exact (right_unit (forms.get 1) time).trans ((congrArg
    (fun value : Rational => (⟨value, 0⟩ : Canonical)) formEdge).trans
      (prepared_coefficient (PhysicalSources.Relative.retained.get 1).preparation time defined pointNonzero))

/-- Adopt the same original relative programme at the original north-side occurrence. -/
public abbrev program := PhysicalSources.Relative.programs.get 1

/-- Adopt the complete original relative observation, including both retained head and geometry and its controller. -/
public abbrev observation : program.Observation := PhysicalSources.Relative.observations.get 1

/-- Whole polynomial/jet coefficient correspondence admits the SAME saved programme to the actual right source. -/
public theorem admitted : program.Admits (Box.rightCoefficient Box.unit (forms.get 1)) :=
  (PhysicalSources.Relative.program_admitted 1).congr (fun time lower upper => (coefficient time lower upper).symm)

/-- The complete original relative observation remains the same retained owner after source admission. -/
private theorem observation_original : HEq observation (PhysicalSources.Relative.observations.get 1) := by rfl

end Coframe.North.Angular.Source.Right

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
