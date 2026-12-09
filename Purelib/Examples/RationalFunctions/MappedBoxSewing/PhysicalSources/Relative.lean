module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Base
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Traces
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Traces.Sources
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.Connectors
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Core
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Side
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Normalized
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.NormalizedOutput
import Purelib.RationalFunctions.Curve.Differential

public import Purelib.Geometry.Plane.Metric.Frame
public import Purelib.RationalFunctions.Curve.Turning
import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.Base
public import Purelib.Examples.RationalFunctions.MappedBoxSewing
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
import Purelib.Geometry.Plane.Metric.Connection.Scaled
import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange
public import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Curve
public import Purelib.Integration.Program.Gaussian.Admission
public import Purelib.Geometry.Rational.Plane.Turn.Differential
public import Purelib.Integration.Program.Comparison
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Polynomial.Bounds.Horner
public import Purelib.Integration.Program.Gaussian.Rational.Affine
import Purelib.RationalFunctions.Multivariate.Identity
import Purelib.Geometry.Plane.Point.RationalMap.Curve
public import Purelib.RationalFunctions.Curve.Turning.Map
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Metric.Curvature.Expressions
import Purelib.Geometry.Plane.Metric.Connection.Expressions
public import Purelib.Geometry.Plane.Metric.Field.DeterminantFactor.Frame
import Purelib.Geometry.Plane.Metric.Field.Pullback
public import Purelib.Geometry.Plane.Metric.Field
import Purelib.Geometry.Plane.Metric.Gram
public import Purelib.Geometry.Plane.Point.Basic
public import Purelib.Geometry.Plane.Point.Vector.Matrix
public import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Polynomial.Multivariate.Sparse
public import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.Algebra.Quadratic.Pair.Parameter
import Purelib.Polynomial.Multivariate.Evaluation
public import Purelib.Algebra.Quadratic.Pair.Basic
public import Purelib.Approximation.Gaussian.Name.Coherent
public import Purelib.Data.Gaussian.Basic
import Purelib.Polynomial.Multivariate.Rational.Partial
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
namespace Jacobian.Boundary.PhysicalSources.Relative

open Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange (Trace)

/-- Retain only missing source-frame relative curves on the same four physical-side Trace source and clearing banks. -/
@[expose] public def retained : DependentVector fun side : Fin 4 =>
    Trace.Relative (Traces.retained.get side) sourceDensity :=
  .ofFn fun side => Trace.Relative.prepare (Traces.retained.get side) sourceDensity

/-- Each saved relative row reads its complete original once-built cache tuple. -/
private theorem retained_original (side : Fin 4) : retained.get side =
    Trace.Relative.prepare (Traces.retained.get side) sourceDensity :=
  DependentVector.ofFn_get (fun side => Trace.Relative.prepare (Traces.retained.get side) sourceDensity) side

/-- Every retained relative source-frame curve has the genuine physical metric and signed-density domain. -/
public theorem defined (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (retained.get side).coordinates.Defined (⟨time, 0⟩ : Point Rational) :=
  (retained.get side).defined time (source_defined side time lower upper)
    (unitSourceAdmitted side time lower upper).1
    (localFactor.density_defined _ (unitSourceAdmitted side time lower upper) (source_domain side time lower upper))

/-- Each whole relative quotient curve reads its actual source-frame row on the same supplied physical velocity. -/
private theorem position (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (retained.get side).preparation.position 1 time =
      ⟨sourceMetric.xx.eval (Point.environment ((sourcePreparations.get side).chartPoint time)) *
          ((sourcePreparations.get side).chartTangent time).x +
        sourceMetric.xy.eval (Point.environment ((sourcePreparations.get side).chartPoint time)) *
          ((sourcePreparations.get side).chartTangent time).y,
        sourceDensity.eval (Point.environment ((sourcePreparations.get side).chartPoint time)) *
          ((sourcePreparations.get side).chartTangent time).y⟩ :=
  (retained.get side).position time (source_defined side time lower upper)
    (unitSourceAdmitted side time lower upper).1
    (localFactor.density_defined _ (unitSourceAdmitted side time lower upper) (source_domain side time lower upper))

/-- Exact finite coefficient tables identify the same retained Trace source first bank with the true side velocity. -/
private theorem source_first_identity (side : Fin 4) (coordinate : Fin 2) :
    (((Traces.retained.get side).coordinate.sourcePartials.get 0).get coordinate).Identity
      (RationalFunction.constant (Point.environment (sourceVelocities.get side) coordinate)) := by
  rewrite [(Traces.retained.get side).coordinate.sourcePartials_eq 0 coordinate,
    (Traces.retained.get side).coordinate.source_eq]
  have cases : ∀ coordinate : Fin 2, coordinate = 0 ∨ coordinate = 1 := by decide
  rcases side_cases side with rfl | rfl | rfl | rfl <;>
    rcases cases coordinate with rfl | rfl <;> decide

/-- Differentiating the actual first-bank coefficient identity derives zero acceleration on each original side. -/
public theorem source_second_zero (side : Fin 4) (coordinate : Fin 2) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    ((((Traces.retained.get side).coordinate.sourcePartials.get 0).get coordinate).derivative 0).eval
      (Point.environment (⟨time, 0⟩ : Point Rational)) = 0 :=
  ((source_first_identity side coordinate).derivative_eval 0 (Point.environment (⟨time, 0⟩ : Point Rational))
    (RationalMap.FirstDerivatives.defined (Traces.retained.get side).coordinate.sourcePartials
      (Traces.retained.get side).coordinate.sourcePartials_eq _
      ((Traces.retained.get side).source_defined time (source_defined side time lower upper)) 0 coordinate)
    (RationalFunction.defined_constant _ _)).trans (RationalFunction.derivative_eval_constant _ _ _)

/-- The exact derivative proposition names the same relative and source derivative rows before specialization. -/
private def TangentReading (side : Fin 4) (time : Rational) : Prop :=
    let sourcePrepared := sourcePreparations.get side
    let traceRow := Traces.retained.get side
    let row := retained.get side
    let point := sourcePrepared.chartPoint time
    let velocity := sourcePrepared.chartTangent time
    let acceleration : Point Rational :=
      ⟨(((traceRow.coordinate.sourcePartials.get 0).get 0).derivative 0).eval
          (Point.environment (⟨time, 0⟩ : Point Rational)),
        (((traceRow.coordinate.sourcePartials.get 0).get 1).derivative 0).eval
          (Point.environment (⟨time, 0⟩ : Point Rational))⟩
    row.preparation.tangent 1 time =
      ⟨((sourceMetric.xx.derivative 0).eval (Point.environment point) * velocity.x +
          (sourceMetric.xx.derivative 1).eval (Point.environment point) * velocity.y) * velocity.x +
          sourceMetric.xx.eval (Point.environment point) * acceleration.x +
        ((sourceMetric.xy.derivative 0).eval (Point.environment point) * velocity.x +
          (sourceMetric.xy.derivative 1).eval (Point.environment point) * velocity.y) * velocity.y +
          sourceMetric.xy.eval (Point.environment point) * acceleration.y,
        ((sourceDensity.derivative 0).eval (Point.environment point) * velocity.x +
          (sourceDensity.derivative 1).eval (Point.environment point) * velocity.y) * velocity.y +
          sourceDensity.eval (Point.environment point) * acceleration.y⟩

/-- Original finite guarded derivatives specialize to the actual retained side curves without a pointwise shortcut. -/
private theorem tangent (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    TangentReading side time :=
  Trace.Relative.tangent (trace := Traces.retained.get side) (prepared := sourcePreparations.get side)
    (parameter := 1) (curve := (sourceSides.get side).curve) (start := 0) (stop := 1)
    (sourceDensity := sourceDensity) (retained.get side) time (source_defined side time lower upper)
    (unitSourceAdmitted side time lower upper).1
    (localFactor.density_defined _ (unitSourceAdmitted side time lower upper) (source_domain side time lower upper))

/-- The actual local source frame reads the retained relative curve on the same original velocity. -/
public theorem frame_position (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (retained.get side).preparation.position 1 time =
      ⟨(Point.Vector.transform
          (localFactor.frame (unitSourceData side time lower upper) (source_domain side time lower upper)).map.matrix
          ((sourcePreparations.get side).chartTangent time)).x,
        (Point.Vector.transform
          (localFactor.frame (unitSourceData side time lower upper) (source_domain side time lower upper)).map.matrix
          ((sourcePreparations.get side).chartTangent time)).y⟩ :=
  (retained.get side).frame_position time (source_defined side time lower upper)
    (unitSourceData side time lower upper)
    (localFactor.frame (unitSourceData side time lower upper) (source_domain side time lower upper))
    (localFactor.density_defined _ (unitSourceAdmitted side time lower upper) (source_domain side time lower upper))
    (localFactor.parameterMap_factor (unitSourceData side time lower upper) (source_domain side time lower upper))

/-- The exact product proposition retains both whole preparations and the original Jacobian/frame tuple. -/
@[expose] public def ProductReading (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) : Prop :=
    (Traces.retained.get side).output.outputPrepared.position 1 time *
        (retained.get side).preparation.position 1 time =
      Pair.scale (sourceMetric.xx.eval (Point.environment ((sourcePreparations.get side).chartPoint time)))
        ⟨(Point.Vector.transform (unitFrame side time lower upper).map.matrix
            (Point.Vector.transform (unitMapData side time lower upper).jacobian
              ((sourcePreparations.get side).chartTangent time))).x,
          (Point.Vector.transform (unitFrame side time lower upper).map.matrix
            (Point.Vector.transform (unitMapData side time lower upper).jacobian
              ((sourcePreparations.get side).chartTangent time))).y⟩

/-- Actual retained frames specialize the complete signed source-frame product without unfolding the closed tuples. -/
public theorem product (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    ProductReading side time lower upper := by
  have targetFactor : (flatFactor.parameterMap (unitTargetData side time lower upper)).factor = 1 := by
    change (RationalFunction.constant (1 : Rational)).eval
      (Point.environment (unitMapData side time lower upper).image) = 1
    exact RationalFunction.eval_constant _ _
  have transport :
      (localFactor.parameterMap (unitSourceData side time lower upper) (source_domain side time lower upper)).factor =
        (flatFactor.parameterMap (unitTargetData side time lower upper)).factor *
          (unitMapData side time lower upper).factor := by
    rewrite [localFactor.parameterMap_factor, targetFactor, Fraction.Field.one_mul]
    exact (unitMapData side time lower upper).factor_original.symm
  have oriented : 0 < (unitMapData side time lower upper).factor := by
    have actual := unit_orientation side time lower upper
    rewrite [Fraction.Field.one_mul] at actual
    exact actual
  let traceRow : Trace physicalChange (sourcePreparations.get side) := Traces.retained.get side
  let relativeRow : Trace.Relative traceRow sourceDensity := retained.get side
  have actual := Trace.Relative.product (trace := traceRow) (prepared := sourcePreparations.get side)
    (parameter := 1) (curve := (sourceSides.get side).curve) (start := 0) (stop := 1)
    (sourceDensity := sourceDensity)
    (expressions := slopeExpressions) (pullback := physicalPullback) (change := physicalChange)
    (factor := flatFactor) (mapAdmitted := unitMapAdmitted side time lower upper)
    (targetAdmitted := unitTargetAdmitted side time lower upper)
    (targetData := unitTargetData side time lower upper)
    (sourceAdmitted := unitSourceAdmitted side time lower upper)
    (sourceChange := localFactor.parameterMap (unitSourceData side time lower upper)
      (source_domain side time lower upper)) relativeRow time (source_defined side time lower upper)
    (unitMapData side time lower upper) (unitFrame side time lower upper) (unitSourceData side time lower upper)
    (localFactor.frame (unitSourceData side time lower upper) (source_domain side time lower upper))
    (localFactor.density_defined _ (unitSourceAdmitted side time lower upper) (source_domain side time lower upper))
    (localFactor.parameterMap_factor (unitSourceData side time lower upper) (source_domain side time lower upper))
    oriented transport
  have original := congrArg (fun form : Metric.Gram Rational => form.matrix.a)
    (unitSourceData side time lower upper).form_eq
  change (unitSourceData side time lower upper).form.matrix.a =
    sourceMetric.xx.eval (Point.environment ((sourcePreparations.get side).chartPoint time)) at original
  exact actual.trans (congrArg (fun amount : Rational => Pair.scale amount
    (⟨(Point.Vector.transform (unitFrame side time lower upper).map.matrix
        (Point.Vector.transform (unitMapData side time lower upper).jacobian
          ((sourcePreparations.get side).chartTangent time))).x,
      (Point.Vector.transform (unitFrame side time lower upper).map.matrix
        (Point.Vector.transform (unitMapData side time lower upper).jacobian
          ((sourcePreparations.get side).chartTangent time))).y⟩ : Pair Rational 1)) original)

open Purelib.Geometry.Rational.Plane

/-- The original first frame-coordinate table is constant in the first source coordinate. -/
private theorem real_first : (Sparse.derivative 0 (Sparse.sub (Sparse.constant 1) (Sparse.pow (Sparse.atom 1)
      2))).terms =
    (Sparse.constant (arity := 2) (0 : Rational)).terms :=
  by decide
/-- The original first frame-coordinate table has its exact second-coordinate derivative. -/
private theorem real_second : (Sparse.derivative 1 (Sparse.sub (Sparse.constant 1) (Sparse.pow (Sparse.atom 1)
      2))).terms =
    (Sparse.mul (Sparse.constant (-2 : Rational)) (Sparse.atom 1 : Sparse Rational 2)).terms :=
  by decide
/-- The original second frame-coordinate table is constant in the first source coordinate. -/
private theorem imaginary_first : (Sparse.derivative 0 (Sparse.mul (Sparse.constant 2) (Sparse.atom 1))).terms =
    (Sparse.constant (arity := 2) (0 : Rational)).terms := by decide
/-- The original second frame-coordinate table has its exact retained slope. -/
private theorem imaginary_second : (Sparse.derivative 1 (Sparse.mul (Sparse.constant 2) (Sparse.atom 1))).terms =
    (Sparse.constant (arity := 2) (2 : Rational)).terms := by decide

/-- The primitive finite coordinate identities derive the original frame-coordinate tangent on any supplied velocity. -/
private theorem coordinate_tangent (point velocity : Point Rational)
    (defined : physicalChange.coordinates.Defined point) :
    physicalChange.coordinateTangent point velocity = ⟨-2 * point.y * velocity.y, 2 * velocity.y⟩ := by
  have x0 := Traces.real_identity.derivative_eval 0 (Point.environment point) defined.1
    (RationalFunction.defined_ofPolynomial _ _)
  have x1 := Traces.real_identity.derivative_eval 1 (Point.environment point) defined.1
    (RationalFunction.defined_ofPolynomial _ _)
  have y0 := Traces.imaginary_identity.derivative_eval 0 (Point.environment point) defined.2
    (RationalFunction.defined_ofPolynomial _ _)
  have y1 := Traces.imaginary_identity.derivative_eval 1 (Point.environment point) defined.2
    (RationalFunction.defined_ofPolynomial _ _)
  change (physicalChange.coordinates.x.derivative 0).eval (Point.environment point) =
    ((RationalFunction.ofPolynomial (Sparse.sub (Sparse.constant 1) (Sparse.pow (Sparse.atom 1) 2))).derivative
      0).eval (Point.environment point) at x0
  change (physicalChange.coordinates.x.derivative 1).eval (Point.environment point) =
    ((RationalFunction.ofPolynomial (Sparse.sub (Sparse.constant 1) (Sparse.pow (Sparse.atom 1) 2))).derivative
      1).eval (Point.environment point) at x1
  change (physicalChange.coordinates.y.derivative 0).eval (Point.environment point) =
    ((RationalFunction.ofPolynomial (Sparse.mul (Sparse.constant 2) (Sparse.atom 1))).derivative 0).eval
      (Point.environment point) at y0
  change (physicalChange.coordinates.y.derivative 1).eval (Point.environment point) =
    ((RationalFunction.ofPolynomial (Sparse.mul (Sparse.constant 2) (Sparse.atom 1))).derivative 1).eval
      (Point.environment point) at y1
  rewrite [RationalFunction.derivative_eval_ofPolynomial] at x0 x1 y0 y1
  have xx0 := Sparse.eval_eq_of_terms_eq (Point.environment point) real_first
  have xx1 := Sparse.eval_eq_of_terms_eq (Point.environment point) real_second
  have yy0 := Sparse.eval_eq_of_terms_eq (Point.environment point) imaginary_first
  have yy1 := Sparse.eval_eq_of_terms_eq (Point.environment point) imaginary_second
  rewrite [Sparse.eval_constant] at xx0 yy0 yy1
  rewrite [Sparse.eval_mul, Sparse.eval_constant, Sparse.eval_atom] at xx1
  rewrite [Point.environment_one] at xx1
  have x0 := x0.trans xx0
  have x1 := x1.trans xx1
  have y0 := y0.trans yy0
  have y1 := y1.trans yy1
  dsimp only [Scaled.FrameChange.coordinateTangent]
  rewrite [physicalChange.partials.first_eq 0 0, physicalChange.partials.first_eq 1 0,
    physicalChange.partials.first_eq 0 1, physicalChange.partials.first_eq 1 1,
    Point.environment_zero, Point.environment_one, x0, x1, y0, y1]
  apply Point.ext <;> dsimp only <;> ring1

/-- The actual finite coefficient table derives this original source partial without differentiating point values. -/
private theorem first_zero (point : Point Rational) :
    (sourceMetric.xx.derivative 0).eval (Point.environment point) = 0 := by
  rewrite [source_first, RationalFunction.derivative_eval_ofPolynomial]
  have terms : (Sparse.derivative 0
      (Sparse.pow slopeDenominator 2)).terms =
      (Sparse.constant 0 : Sparse Rational 2).terms := by decide
  apply (Sparse.eval_eq_of_terms_eq (Point.environment point) terms).trans
  exact Sparse.eval_constant _ _

/-- The actual finite coefficient table derives this original source partial without differentiating point values. -/
private theorem first_second (point : Point Rational) :
    (sourceMetric.xx.derivative 1).eval (Point.environment point) = 4 * point.y * (1 + point.y ^ 2) := by
  rewrite [source_first, RationalFunction.derivative_eval_ofPolynomial]
  have terms : (Sparse.derivative 1
      (Sparse.pow slopeDenominator 2)).terms =
      (Sparse.mul (Sparse.mul (Sparse.constant 4) (Sparse.atom 1)) slopeDenominator : Sparse Rational 2).terms :=
      by decide
  apply (Sparse.eval_eq_of_terms_eq (Point.environment point) terms).trans
  dsimp only [sourceRadius, slopeDenominator]
  simp only [-eq_self, -iff_self, Sparse.eval_mul, Sparse.eval_constant, Sparse.eval_atom,
    Sparse.eval_add, Sparse.eval_pow,
    Point.environment_one]
  rfl

/-- The actual finite coefficient table derives this original source partial without differentiating point values. -/
private theorem mixed_first (point : Point Rational) :
    (sourceMetric.xy.derivative 0).eval (Point.environment point) = 2 * point.y * (1 + point.y ^ 2) := by
  rewrite [source_mixed, RationalFunction.derivative_eval_ofPolynomial]
  have terms : (Sparse.derivative 0
      (Sparse.mul (Sparse.mul (Sparse.constant 2) sourceRadius) (Sparse.mul (Sparse.atom 1)
      slopeDenominator))).terms =
      (Sparse.mul (Sparse.mul (Sparse.constant 2) (Sparse.atom 1)) slopeDenominator : Sparse Rational 2).terms :=
      by decide
  apply (Sparse.eval_eq_of_terms_eq (Point.environment point) terms).trans
  dsimp only [sourceRadius, slopeDenominator]
  simp only [-eq_self, -iff_self, Sparse.eval_mul, Sparse.eval_constant, Sparse.eval_atom,
    Sparse.eval_add, Sparse.eval_pow,
    Point.environment_one]
  rfl

/-- The actual finite coefficient table derives this original source partial without differentiating point values. -/
private theorem mixed_second (point : Point Rational) :
    (sourceMetric.xy.derivative 1).eval (Point.environment point) = 2 * (1 + point.x) * (1 + 3 * point.y ^ 2) := by
  rewrite [source_mixed, RationalFunction.derivative_eval_ofPolynomial]
  have terms : (Sparse.derivative 1
      (Sparse.mul (Sparse.mul (Sparse.constant 2) sourceRadius) (Sparse.mul (Sparse.atom 1)
      slopeDenominator))).terms =
      (Sparse.mul (Sparse.mul (Sparse.constant 2) sourceRadius) (Sparse.add (Sparse.constant 1) (Sparse.mul
      (Sparse.constant 3) (Sparse.pow (Sparse.atom 1) 2))) : Sparse Rational 2).terms := by decide
  apply (Sparse.eval_eq_of_terms_eq (Point.environment point) terms).trans
  dsimp only [sourceRadius, slopeDenominator]
  simp only [-eq_self, -iff_self, Sparse.eval_mul, Sparse.eval_constant, Sparse.eval_atom,
    Sparse.eval_add, Sparse.eval_pow,
    Point.environment_zero, Point.environment_one]
  rfl

/-- The actual finite coefficient table derives this original source partial without differentiating point values. -/
private theorem density_first (point : Point Rational) :
    (sourceDensity.derivative 0).eval (Point.environment point) = 2 * (1 + point.y ^ 2) := by
  rewrite [source_density, RationalFunction.derivative_eval_ofPolynomial]
  have terms : (Sparse.derivative 0
      (Sparse.mul (Sparse.mul (Sparse.constant 2) sourceRadius) slopeDenominator)).terms =
      (Sparse.mul (Sparse.constant 2) slopeDenominator : Sparse Rational 2).terms := by decide
  apply (Sparse.eval_eq_of_terms_eq (Point.environment point) terms).trans
  dsimp only [sourceRadius, slopeDenominator]
  simp only [-eq_self, -iff_self, Sparse.eval_mul, Sparse.eval_constant, Sparse.eval_atom,
    Sparse.eval_add, Sparse.eval_pow,
    Point.environment_one]
  rfl

/-- The actual finite coefficient table derives this original source partial without differentiating point values. -/
private theorem density_second (point : Point Rational) :
    (sourceDensity.derivative 1).eval (Point.environment point) = 4 * (1 + point.x) * point.y := by
  rewrite [source_density, RationalFunction.derivative_eval_ofPolynomial]
  have terms : (Sparse.derivative 1
      (Sparse.mul (Sparse.mul (Sparse.constant 2) sourceRadius) slopeDenominator)).terms =
      (Sparse.mul (Sparse.mul (Sparse.constant 4) sourceRadius) (Sparse.atom 1) : Sparse Rational 2).terms := by
      decide
  apply (Sparse.eval_eq_of_terms_eq (Point.environment point) terms).trans
  dsimp only [sourceRadius, slopeDenominator]
  simp only [-eq_self, -iff_self, Sparse.eval_mul, Sparse.eval_constant, Sparse.eval_atom, Sparse.eval_add,
    Point.environment_zero, Point.environment_one]
  rfl

/-- The original metric first coordinate reads its actual retained squared circle denominator. -/
public theorem first_value (point : Point Rational) :
    sourceMetric.xx.eval (Point.environment point) = (1 + point.y ^ 2) ^ 2 := by
  rewrite [source_first, RationalFunction.eval_ofPolynomial]
  dsimp only [slopeDenominator]
  simp only [-eq_self, -iff_self, Sparse.eval_pow, Sparse.eval_add, Sparse.eval_constant,
    Sparse.eval_atom, Point.environment_one]
  rfl

/-- The original mixed metric coordinate reads the actual signed radial-circle table. -/
public theorem mixed_value (point : Point Rational) :
    sourceMetric.xy.eval (Point.environment point) = 2 * (1 + point.x) * (point.y * (1 + point.y ^ 2)) := by
  rewrite [source_mixed, RationalFunction.eval_ofPolynomial]
  dsimp only [sourceRadius, slopeDenominator]
  simp only [-eq_self, -iff_self, Sparse.eval_mul, Sparse.eval_add, Sparse.eval_constant,
    Sparse.eval_atom, Sparse.eval_pow,
    Point.environment_zero, Point.environment_one]
  rfl

/-- The original signed density reads its retained radial-circle value before any normalization. -/
public theorem density_value (point : Point Rational) :
    sourceDensity.eval (Point.environment point) = 2 * (1 + point.x) * (1 + point.y ^ 2) := by
  rewrite [source_density, RationalFunction.eval_ofPolynomial]
  dsimp only [sourceRadius, slopeDenominator]
  simp only [-eq_self, -iff_self, Sparse.eval_mul, Sparse.eval_add, Sparse.eval_constant,
    Sparse.eval_atom, Sparse.eval_pow,
    Point.environment_zero, Point.environment_one]
  rfl

/-- The retained relative curve reads the full original source frame on each genuine signed physical velocity. -/
public theorem relative_position (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    let point := (sourcePoints time).get side
    let velocity := sourceVelocities.get side
    (retained.get side).preparation.position 1 time =
      ⟨(1 + point.y ^ 2) ^ 2 * velocity.x +
          2 * (1 + point.x) * point.y * (1 + point.y ^ 2) * velocity.y,
        2 * (1 + point.x) * (1 + point.y ^ 2) * velocity.y⟩ := by
  have actual := position side time lower upper
  apply actual.trans
  apply Pair.ext
  all_goals dsimp only
  all_goals rewrite [source_point, source_tangent]
  · rewrite [first_value, mixed_value]
    ring1
  · rewrite [density_value]
    rfl

/-- The retained relative tangent follows the actual coefficient derivatives and zero source-side acceleration. -/
private theorem relative_tangent (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    let point := (sourcePoints time).get side
    let velocity := sourceVelocities.get side
    (retained.get side).preparation.tangent 1 time =
      ⟨4 * point.y * (1 + point.y ^ 2) * velocity.y * velocity.x +
          (2 * point.y * (1 + point.y ^ 2) * velocity.x +
            2 * (1 + point.x) * (1 + 3 * point.y ^ 2) * velocity.y) * velocity.y,
        (2 * (1 + point.y ^ 2) * velocity.x + 4 * (1 + point.x) * point.y * velocity.y) * velocity.y⟩ := by
  have actual := tangent side time lower upper
  dsimp only [TangentReading] at actual
  apply actual.trans
  apply Pair.ext
  all_goals dsimp only
  all_goals rewrite [source_point, source_tangent]
  · rewrite [first_zero, first_second, mixed_first, mixed_second,
      source_second_zero side 0 time lower upper, source_second_zero side 1 time lower upper]
    ring1
  · rewrite [density_first, density_second, source_second_zero side 1 time lower upper]
    ring1

/-- The exact scalar proposition retains the original physical form and both actual coordinate banks. -/
private def FrameEtaReading (side : Fin 4) (time : Rational) : Prop :=
    physicalChange.alongCurve (sourcePreparations.get side) time =
      Turn.Differential.eta
        (⟨(physicalChange.coordinates.eval ((sourcePreparations.get side).chartPoint time)).x,
          (physicalChange.coordinates.eval ((sourcePreparations.get side).chartPoint time)).y⟩ : Pair Rational 1)
        ⟨(physicalChange.coordinateTangent ((sourcePreparations.get side).chartPoint time)
            ((sourcePreparations.get side).chartTangent time)).x,
          (physicalChange.coordinateTangent ((sourcePreparations.get side).chartPoint time)
            ((sourcePreparations.get side).chartTangent time)).y⟩

/-- The original admitted frame form reads its same retained coordinate banks along the original side. -/
private theorem frame_eta (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    FrameEtaReading side time :=
  Scaled.FrameChange.alongCurve_eq_eta
    (expressions := slopeExpressions) (pullback := physicalPullback) (scaled := flatScaled)
    (factor := flatFactor) (parameter := 1) (curve := (sourceSides.get side).curve) (start := 0) (stop := 1)
    (admitted := unitMapAdmitted side time lower upper) (targetAdmitted := unitTargetAdmitted side time lower upper)
    (targetData := unitTargetData side time lower upper)
    physicalChange (sourcePreparations.get side) time
    (unitMapData side time lower upper) (unitFrame side time lower upper)

/-- Actual source incidence transports only point and velocity before reading the retained frame form. -/
private theorem frame_form (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    physicalChange.alongCurve (sourcePreparations.get side) time =
      Turn.Differential.eta
        (⟨1 - ((sourcePoints time).get side).y ^ 2,
          2 * ((sourcePoints time).get side).y⟩ : Pair Rational 1)
        ⟨-2 * ((sourcePoints time).get side).y * (sourceVelocities.get side).y,
          2 * (sourceVelocities.get side).y⟩ := by
  have defined := physicalChange.coordinates_defined (factor := flatFactor)
    (unitMapData side time lower upper) (unitTargetAdmitted side time lower upper)
  have definedPoint : physicalChange.coordinates.Defined ((sourcePoints time).get side) :=
    (source_point side time) ▸ defined
  have derivative := (congrArg₂
    (fun point velocity : Point Rational => physicalChange.coordinateTangent point velocity)
    (source_point side time) (source_tangent side time)).trans
      (coordinate_tangent ((sourcePoints time).get side) (sourceVelocities.get side) definedPoint)
  have point := Traces.coordinate_value side time lower upper
  have actual := frame_eta side time lower upper
  dsimp only [FrameEtaReading] at actual
  apply actual.trans
  exact congrArg₂
    (fun position tangent : Pair Rational 1 => Turn.Differential.eta position tangent)
    (congrArg (fun value : Point Rational => (⟨value.x, value.y⟩ : Pair Rational 1)) point)
    (congrArg (fun value : Point Rational => (⟨value.x, value.y⟩ : Pair Rational 1)) derivative)

/-- The actual physical line position reads the full Jacobian action on its retained signed side velocity. -/
public theorem physical_position (side : Fin 4) (time : Rational) :
    let point := (sourcePoints time).get side
    let velocity := sourceVelocities.get side
    (Side.prepared side).position 1 time =
      ⟨(1 - point.y ^ 2) * velocity.x - 2 * (1 + point.x) * point.y * velocity.y,
        2 * point.y * velocity.x + 2 * (1 + point.x) * velocity.y⟩ := by
  apply ((Side.position side time).trans (Side.edge_value side time)).trans
  rewrite [Normalized.side_points]
  rcases side_cases side with rfl | rfl | rfl | rfl
  all_goals apply Pair.ext
  all_goals dsimp only [sourcePoints, sourceVelocities, VectorData.get]
  all_goals ring1

/-- The actual original line derivative cache reads the true mapped side acceleration. -/
public theorem physical_tangent (side : Fin 4) (time : Rational) :
    let point := (sourcePoints time).get side
    let velocity := sourceVelocities.get side
    (Side.prepared side).tangent 1 time =
      ⟨-4 * point.y * velocity.x * velocity.y - 2 * (1 + point.x) * velocity.y ^ 2,
        4 * velocity.x * velocity.y⟩ := by
  have actual : (Side.prepared side).tangent 1 time =
      ⟨(Side.endpoints.get side).2.re - (Side.endpoints.get side).1.re,
        (Side.endpoints.get side).2.im - (Side.endpoints.get side).1.im⟩ :=
    congrArg (fun value : Canonical => (⟨value.re, value.im⟩ : Pair Rational 1))
      (Line.segment_tangent _ _ (Side.prepared side).differential time)
  apply actual.trans
  rewrite [Normalized.side_points]
  rcases side_cases side with rfl | rfl | rfl | rfl
  all_goals apply Pair.ext
  all_goals dsimp only [sourcePoints, sourceVelocities, VectorData.get]
  all_goals ring1

/-- Finite coordinate multiplication retains the complete source-frame factor on the true mapped velocity. -/
public theorem product_position_scalar (x y vx vy : Rational) :
    (⟨1 - y ^ 2, 2 * y⟩ : Pair Rational 1) *
        ⟨(1 + y ^ 2) ^ 2 * vx + 2 * (1 + x) * y * (1 + y ^ 2) * vy,
          2 * (1 + x) * (1 + y ^ 2) * vy⟩ =
      Pair.scale ((1 + y ^ 2) ^ 2)
        ⟨(1 - y ^ 2) * vx - 2 * (1 + x) * y * vy,
          2 * y * vx + 2 * (1 + x) * vy⟩ := by
  apply Pair.ext
  all_goals simp only [Pair.mul_re, Pair.mul_im, Pair.scale]
  all_goals ring1

/-- The same finite partial tables satisfy the full product rule including the varying radial derivative. -/
private theorem product_tangent_scalar (x y vx vy : Rational) :
    (⟨-2 * y * vy, 2 * vy⟩ : Pair Rational 1) *
        ⟨(1 + y ^ 2) ^ 2 * vx + 2 * (1 + x) * y * (1 + y ^ 2) * vy,
          2 * (1 + x) * (1 + y ^ 2) * vy⟩ +
      (⟨1 - y ^ 2, 2 * y⟩ : Pair Rational 1) *
        ⟨4 * y * (1 + y ^ 2) * vy * vx +
            (2 * y * (1 + y ^ 2) * vx + 2 * (1 + x) * (1 + 3 * y ^ 2) * vy) * vy,
          (2 * (1 + y ^ 2) * vx + 4 * (1 + x) * y * vy) * vy⟩ =
      Pair.scale ((1 + y ^ 2) ^ 2)
        ⟨-4 * y * vx * vy - 2 * (1 + x) * vy ^ 2, 4 * vx * vy⟩ +
      Pair.scale (4 * y * (1 + y ^ 2) * vy)
        ⟨(1 - y ^ 2) * vx - 2 * (1 + x) * y * vy,
          2 * y * vx + 2 * (1 + x) * vy⟩ := by
  apply Pair.ext
  all_goals simp only [Pair.add_re, Pair.add_im, Pair.mul_re, Pair.mul_im, Pair.scale]
  all_goals ring1

/-- The exact angular proposition keeps the physical tangent, full frame correction and relative tangent distinct. -/
private def AngularReading (side : Fin 4) (time : Rational) : Prop :=
    Turn.Differential.eta ((Side.prepared side).position 1 time) ((Side.prepared side).tangent 1 time) =
      physicalChange.alongCurve (sourcePreparations.get side) time +
        Turn.Differential.eta ((retained.get side).preparation.position 1 time)
          ((retained.get side).preparation.tangent 1 time)

/-- The original physical angular coefficient splits by the genuine full derivative and varying radial product rule.

The original independent physical scan supplies nonvanishing. Both actual
retained frame curves and their original derivative banks remain operands;
the complete frame-form term survives without a source or count premise.
-/
private theorem angular (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    AngularReading side time := by
  let point := (sourcePoints time).get side
  let velocity := sourceVelocities.get side
  let factor : Pair Rational 1 := ⟨1 - point.y ^ 2, 2 * point.y⟩
  let factorDerivative : Pair Rational 1 := ⟨-2 * point.y * velocity.y, 2 * velocity.y⟩
  let relative := (retained.get side).preparation.position 1 time
  let relativeDerivative := (retained.get side).preparation.tangent 1 time
  let image := (Side.prepared side).position 1 time
  let imageDerivative := (Side.prepared side).tangent 1 time
  let clearing := (1 + point.y ^ 2) ^ 2
  let clearingDerivative := 4 * point.y * (1 + point.y ^ 2) * velocity.y
  have circlePositive : 0 < 1 + point.y ^ 2 :=
    (Traces.axis_scale_positive side time).trans_eq (by dsimp only [point]; ring1)
  have circleNonzero : 1 + point.y ^ 2 ≠ 0 := circlePositive.ne'
  have clearingNonzero : clearing ≠ 0 := by
    have square : clearing = (1 + point.y ^ 2) * (1 + point.y ^ 2) := by dsimp only [clearing]; ring1
    intro zero
    exact (Fraction.Field.mul_ne_zero_direct circleNonzero circleNonzero) (square.symm.trans zero)
  have normFactor : factor.norm = clearing := by dsimp only [factor, clearing, Pair.norm]; ring1
  have factorNonzero : factor ≠ 0 := by
    intro zero
    apply clearingNonzero
    apply normFactor.symm.trans
    apply (congrArg Pair.norm zero).trans
    change (0 : Rational) * 0 + 1 * 0 * 0 = 0
    ring1
  have imageNonzero : image ≠ 0 := by
    intro zero
    exact Side.nonzero side time lower upper ((Side.position side time).symm.trans zero)
  have positionOriginal : factor * relative = Pair.scale clearing image := by
    apply ((congrArg (fun value : Pair Rational 1 => factor * value)
      (relative_position side time lower upper)).trans
      (product_position_scalar point.x point.y velocity.x velocity.y)).trans
    exact congrArg (Pair.scale clearing) (physical_position side time).symm
  have derivativeOriginal : factorDerivative * relative + factor * relativeDerivative =
      Pair.scale clearing imageDerivative + Pair.scale clearingDerivative image := by
    apply ((congrArg₂ (fun value derivative : Pair Rational 1 => factorDerivative * value + factor * derivative)
      (relative_position side time lower upper) (relative_tangent side time lower upper)).trans
      (product_tangent_scalar point.x point.y velocity.x velocity.y)).trans
    exact congrArg₂
      (fun position tangent : Pair Rational 1 => Pair.scale clearing tangent + Pair.scale clearingDerivative position)
      (physical_position side time).symm (physical_tangent side time).symm
  have relativeNonzero : relative ≠ 0 := by
    intro zero
    have productZero : factor * relative = 0 := by
      apply (congrArg (fun value : Pair Rational 1 => factor * value) zero).trans
      apply Pair.ext
      all_goals simp only [Pair.mul_re, Pair.mul_im, Pair.zero_re, Pair.zero_im]
      all_goals ring1
    have scaleZero := positionOriginal.symm.trans productZero
    have scalar := congrArg Pair.norm scaleZero
    rewrite [Pair.norm_scale] at scalar
    apply (Fraction.Field.mul_ne_zero_direct
      (Fraction.Field.mul_ne_zero_direct clearingNonzero clearingNonzero)
      (Turn.Differential.denominator_nonzero (by decide) image imageNonzero))
    apply scalar.trans
    change (0 : Rational) * 0 + 1 * 0 * 0 = 0
    ring1
  have scaled := (Turn.Differential.scale_radial (by decide) image imageDerivative imageNonzero
    clearing clearingDerivative clearingNonzero).symm
  have multiplied := Turn.Differential.product_derivative (by decide) factor relative factorDerivative
    relativeDerivative factorNonzero relativeNonzero
  have joined := (congrArg₂
    (fun position tangent : Pair Rational 1 => Turn.Differential.eta position tangent)
    positionOriginal.symm derivativeOriginal.symm).trans multiplied
  exact (scaled.trans joined).trans
    (congrArg (fun coefficient : Rational => coefficient + Turn.Differential.eta relative relativeDerivative)
      (frame_form side time lower upper).symm)

open Purelib.Integration.Program
open Purelib.RationalFunctions.Curve.RationalCurve.Turning renaming Prepared → CurvePrepared

/-- The same circle denominator remains nonzero before reading any original source coefficient. -/
private theorem circle_nonzero (side : Fin 4) (time : Rational) :
    1 + ((sourcePoints time).get side).y ^ 2 ≠ 0 :=
  ((Traces.axis_scale_positive side time).trans_eq (by ring1)).ne'

/-- The same independently scanned physical line reads its genuine signed angular kernel on the whole interval. -/
private theorem physical_rate (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Turn.Differential.eta ((Side.prepared side).position 1 time) ((Side.prepared side).tangent 1 time) =
      (sourceVelocities.get side).y / (1 + ((sourcePoints time).get side).y ^ 2) := by
  have nonzero : (Side.prepared side).position 1 time ≠ 0 := by
    intro zero
    exact Side.nonzero side time lower upper ((Side.position side time).symm.trans zero)
  dsimp only [Turn.Differential.eta]
  apply Fraction.Field.div_eq_div_of_cross_mul
    (Turn.Differential.denominator_nonzero (by decide) _ nonzero) (circle_nonzero side time)
  rewrite [physical_position, physical_tangent]
  rcases side_cases side with rfl | rfl | rfl | rfl
  all_goals dsimp only [sourcePoints, sourceVelocities, VectorData.get, Pair.norm]
  all_goals ring1

/-- The actual retained physical frame form reads the complete signed twice-kernel factor. -/
private theorem frame_rate (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    physicalChange.alongCurve (sourcePreparations.get side) time =
      2 * (sourceVelocities.get side).y / (1 + ((sourcePoints time).get side).y ^ 2) := by
  apply (frame_form side time lower upper).trans
  have norm : (⟨1 - ((sourcePoints time).get side).y ^ 2,
      2 * ((sourcePoints time).get side).y⟩ : Pair Rational 1).norm =
      (1 + ((sourcePoints time).get side).y ^ 2) * (1 + ((sourcePoints time).get side).y ^ 2) := by
    dsimp only [Pair.norm]
    ring1
  have nonzero : (⟨1 - ((sourcePoints time).get side).y ^ 2,
      2 * ((sourcePoints time).get side).y⟩ : Pair Rational 1).norm ≠ 0 := by
    intro zero
    exact (Fraction.Field.mul_ne_zero_direct (circle_nonzero side time) (circle_nonzero side time))
      (norm.symm.trans zero)
  dsimp only [Turn.Differential.eta]
  apply Fraction.Field.div_eq_div_of_cross_mul nonzero (circle_nonzero side time)
  dsimp only [Pair.norm]
  ring1

/-- The proved full physical angular split derives the same relative kernel with its genuine signed velocity. -/
public theorem relative_rate (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Turn.Differential.eta ((retained.get side).preparation.position 1 time)
        ((retained.get side).preparation.tangent 1 time) =
      -(sourceVelocities.get side).y / (1 + ((sourcePoints time).get side).y ^ 2) := by
  have actual := angular side time lower upper
  dsimp only [AngularReading] at actual
  have rearrange : Turn.Differential.eta ((retained.get side).preparation.position 1 time)
      ((retained.get side).preparation.tangent 1 time) =
      (physicalChange.alongCurve (sourcePreparations.get side) time +
        Turn.Differential.eta ((retained.get side).preparation.position 1 time)
          ((retained.get side).preparation.tangent 1 time)) -
      physicalChange.alongCurve (sourcePreparations.get side) time := by ring1
  apply (rearrange.trans (congrArg
    (fun value : Rational => value - physicalChange.alongCurve (sourcePreparations.get side) time)
    actual.symm)).trans
  apply (congrArg₂ (fun first last : Rational => first - last)
    (physical_rate side time lower upper) (frame_rate side time lower upper)).trans
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- The exact relative coefficient keeps its original complete preparation and signed unit-interval map. -/
@[expose] public def coefficient (side : Fin 4) : Rational → Canonical :=
  (retained.get side).preparation.turningCoefficient 1

/-- One retained scalar multiplier supplies every actual relative programme row. -/
public def multiplier : Canonical := ⟨-1 / 2, 0⟩

/-- Genuine physical and relative derivatives derive the scaled frame coefficient internally. -/
private theorem coefficient_scaled (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    coefficient side time =
      multiplier * (⟨physicalChange.alongCurve (sourcePreparations.get side) time, 0⟩ : Canonical) := by
  have half_double (value : Rational) : (-1 / 2) * (2 * value) = -value := by
    calc
      (-1 / 2) * (2 * value) = ((-1 / 2) * 2) * value := by ring1
      _ = -value := by
        rewrite [show (-1 / 2 : Rational) * 2 = -1 by decide]
        ring1

  have half_quotient (value denominator : Rational) :
      (-1 / 2) * (2 * value / denominator) = -value / denominator := by
    have rearrange : 2 * value / denominator = 2 * (value / denominator) := by
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1
    apply ((congrArg (fun actual : Rational => (-1 / 2) * actual) rearrange).trans
      (half_double (value / denominator))).trans
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  have scalar : Turn.Differential.eta ((retained.get side).preparation.position 1 time)
      ((retained.get side).preparation.tangent 1 time) =
      (-1 / 2) * physicalChange.alongCurve (sourcePreparations.get side) time := by
    apply (relative_rate side time lower upper).trans
    exact (half_quotient (sourceVelocities.get side).y
      (1 + ((sourcePoints time).get side).y ^ 2)).symm.trans
      (congrArg (fun value : Rational => (-1 / 2) * value) (frame_rate side time lower upper)).symm
  apply (CurvePrepared.turningCoefficient_unit (retained.get side).preparation 1 time).trans
  apply Canonical.ext
  · apply scalar.trans
    change (-1 / 2) * physicalChange.alongCurve (sourcePreparations.get side) time =
      (-1 / 2) * physicalChange.alongCurve (sourcePreparations.get side) time - 0 * 0
    ring1
  · change (0 : Rational) = (-1 / 2) * 0 + 0 * physicalChange.alongCurve (sourcePreparations.get side) time
    ring1

/-- Construct only missing relative programmes by actual integrand scaling of the retained admitted frame banks. -/
@[expose] public def programs : VectorData RefinementProgram 4 := vectorOfFn fun side =>
  (angularPrograms.get side).scale multiplier

/-- Every new programme keeps its actual original frame programme and shared scalar as construction parents. -/
private theorem program_original (side : Fin 4) :
    programs.get side = (angularPrograms.get side).scale multiplier := vectorOfFn_apply _ side

/-- Original scaling admission and the full-time derivative identity admit the actual relative curve programme. -/
public theorem program_admitted (side : Fin 4) : (programs.get side).Admits (coefficient side) := by
  rewrite [program_original]
  exact ((Traces.form_admitted side).scale multiplier).congr fun time lower upper =>
    (coefficient_scaled side time lower upper).symm

/-- The actual angular split identifies all three programme coefficients on the same physical interval. -/
public theorem coefficients (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (Side.prepared side).turningCoefficient 1 time =
      (⟨physicalChange.alongCurve (sourcePreparations.get side) time, 0⟩ : Canonical) + coefficient side time := by
  have actual := angular side time lower upper
  dsimp only [AngularReading] at actual
  apply (CurvePrepared.turningCoefficient_unit (Side.prepared side) 1 time).trans
  apply (congrArg (fun value : Rational => (⟨value, 0⟩ : Canonical)) actual).trans
  apply Eq.trans ?_ (congrArg
    (fun value : Canonical => (⟨physicalChange.alongCurve (sourcePreparations.get side) time, 0⟩ : Canonical) + value)
    (CurvePrepared.turningCoefficient_unit (retained.get side).preparation 1 time).symm)
  apply Canonical.ext
  · rfl
  · change (0 : Rational) = 0 + 0
    ring1

/-- Complete only the genuinely missing scaled-relative programme observations, once outside every request. -/
@[expose]
public def observations : DependentVector fun side : Fin 4 => RefinementProgram.Observation (programs.get side) :=
  .ofFn fun side => RefinementProgram.Observation.prepare (programs.get side)

/-- Adopt the old physical heads and geometric streams, completing only their missing same-programme controllers. -/
@[expose] public def physicalObservations : DependentVector fun side : Fin 4 =>
    RefinementProgram.Observation (PhysicalSources.source false side).program := .ofFn fun side =>
  let program := (PhysicalSources.source false side).program
  let head := Normalized.Output.physicalHead false side
  let view := Normalized.Output.physicalGeometric false side
  let headOriginal := Normalized.Output.physicalHead_original false side
  let viewOriginal := Normalized.Output.physicalGeometric_original false side
  let compared := Comparison.output_equivalent_geometric_ofObservations program head view headOriginal viewOriginal
  RefinementProgram.Observation.ofCaches program head view headOriginal viewOriginal compared rfl

/-- Adopt the same old frame heads and geometric streams without replacing their programme or observation owners. -/
@[expose] public def frameObservations : DependentVector fun side : Fin 4 =>
    RefinementProgram.Observation (angularPrograms.get side) := .ofFn fun side =>
  let program := angularPrograms.get side
  let head := angularObservations.get side
  let view := Traces.Sources.angularGeometric.get side
  let headOriginal := angular_observation_original side
  let viewOriginal := Traces.Sources.angular_geometric_original side
  let compared := Comparison.output_equivalent_geometric_ofObservations program head view headOriginal viewOriginal
  RefinementProgram.Observation.ofCaches program head view headOriginal viewOriginal compared rfl

/-- Cache each genuine side comparison with its same supplied Relative observation.

The existing pair container evaluates and retains the derived controller
once when the side bank is built. Its first payload is the original saved
Relative observation, and all three compared observation tuples stay supplied.
-/
@[expose] public def comparisons : DependentVector fun side : Fin 4 =>
    RefinementProgram.Observation (programs.get side) × Equivalence.NamedEquivalent
      (RefinementProgram.Observation.output (physicalObservations.get side)).name
      (CoherentNamed.add (RefinementProgram.Observation.output (frameObservations.get side))
        (RefinementProgram.Observation.output (observations.get side))).name := .ofFn fun side =>
  let correction := observations.get side
  (correction,
    (Side.admitted side).add_output_equivalent_ofObservations (Traces.form_admitted side) (program_admitted side)
      (coefficients side) (physicalObservations.get side) (frameObservations.get side) correction)

/-- The cached comparison retains the entire same saved Relative observation payload. -/
private theorem comparison_observation (side : Fin 4) :
    (comparisons.get side).1 = observations.get side := by
  dsimp only [comparisons]
  rewrite [DependentVector.ofFn_get]
  rfl

/-- Physical cache adoption keeps its entire original output head exactly. -/
public theorem physical_observation_head (side : Fin 4) :
    RefinementProgram.Observation.output (physicalObservations.get side) =
      Normalized.Output.physicalHead false side := by
  dsimp only [physicalObservations]
  rewrite [DependentVector.ofFn_get]
  exact RefinementProgram.Observation.ofCaches_output _ _ _ _ _ _ _

/-- Frame cache adoption keeps its same independently retained source output head. -/
public theorem frame_observation_head (side : Fin 4) :
    RefinementProgram.Observation.output (frameObservations.get side) = angularObservations.get side := by
  dsimp only [frameObservations]
  rewrite [DependentVector.ofFn_get]
  exact RefinementProgram.Observation.ofCaches_output _ _ _ _ _ _ _

/-- Read the completed comparison on the same original physical and frame output names by erased index transport. -/
public def source_meaning (side : Fin 4) : Equivalence.NamedEquivalent
    (Normalized.Output.physicalHead false side).name
    (CoherentNamed.add (angularObservations.get side)
      (RefinementProgram.Observation.output (observations.get side))).name := by
  have actual := (comparisons.get side).2
  rewrite [physical_observation_head side, frame_observation_head side] at actual
  exact actual

end Jacobian.Boundary.PhysicalSources.Relative

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
