module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Traces
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.Connectors
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Core
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Side
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Relative

public import Purelib.RationalFunctions.Curve.Turning
import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Base
public import Purelib.Examples.RationalFunctions.MappedBoxSewing
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
import Purelib.Geometry.Plane.Metric.Connection.Scaled
import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange
import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Curve
public import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Curve.Geodesic
import Purelib.Geometry.Plane.Metric.Connection.Geodesic
public import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Geometry.Rational.Plane.Turn.Differential
public import Purelib.Integration.Program.Comparison
import Purelib.Polynomial.Bounds.Horner
public import Purelib.Integration.Program.Gaussian.Rational.Affine
import Purelib.RationalFunctions.Multivariate.Identity
import Purelib.Geometry.Plane.Point.RationalMap.Curve
public import Purelib.RationalFunctions.Curve.Turning.Map
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Metric.Field.Constant
import Purelib.Geometry.Plane.Metric.Curvature.Expressions
import Purelib.Geometry.Plane.Metric.Connection.Expressions
public import Purelib.Geometry.Plane.Metric.Field.DeterminantFactor.Frame
import Purelib.Geometry.Plane.Metric.Euclidean
import Purelib.Geometry.Plane.Metric.Field.Pullback
import Purelib.Geometry.Plane.Metric.Field
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
import Purelib.Geometry.Plane.Point.Determinant
import Purelib.Algebra.Quadratic.Pair.Parameter
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.RationalFunctions.Ascending.Rational.Basic
import Purelib.Approximation.Gaussian.Name.Coherent
public import Purelib.Data.Gaussian.Basic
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
namespace Jacobian.Boundary.PhysicalSources.Relative.Geodesic

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Metric
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

/-- The original relative curve supplies intrinsic curvature with its same locally positive density. -/
@[expose] public def coefficient (side : Fin 4) : Rational → Canonical :=
  (retained.get side).geodesicCoefficient (parameter := 1) localFactor.factorization sourceConnection

/-- Each original signed side has nonzero physical velocity. -/
private theorem velocity_nonzero (side : Fin 4) : sourceVelocities.get side ≠ ⟨0, 0⟩ := by
  rcases side_cases side with rfl | rfl | rfl | rfl
  all_goals decide

/-- The retained preparation has the same nonzero velocity throughout its actual unit parameter. -/
public theorem nonzero (side : Fin 4) (time : Rational) :
    (sourcePreparations.get side).chartTangent time ≠ ⟨0, 0⟩ := by
  intro zero
  exact velocity_nonzero side ((source_tangent side time).symm.trans zero)

/-- The local source connection and original chart correction give the same coefficient. -/
private theorem connection_original (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    RationalForm.coefficient sourceScaled.forms (sourceSides.get side).curve
      (sourcePreparations.get side).differential time =
      (⟨physicalChange.alongCurve (sourcePreparations.get side) time, 0⟩ : Canonical) := by
  have frame := unit_correction_coefficient side time lower upper
  have unit : (⟨1 * RationalForm.value physicalChange.forms
      ((sourcePreparations.get side).chartPoint time) ((sourcePreparations.get side).chartTangent time), 0⟩ :
      Canonical) = ⟨physicalChange.alongCurve (sourcePreparations.get side) time, 0⟩ :=
    Canonical.ext (Fraction.Field.one_mul _) rfl
  exact (unit_source_coefficient side time lower upper).symm.trans (frame.trans unit)

/-- The locally admitted intrinsic coefficient transports through the same actual image and Jacobian derivative.

Only the original source-box density is positive. The source acceleration
is read from the same retained Trace partial bank, and the image derivative
is the actual product-rule reading of the original numeric map cache.
-/
public theorem coefficient_pullback (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    let prepared := sourcePreparations.get side
    let actual := unitMapData side time lower upper
    let velocity := prepared.chartTangent time
    let acceleration : Point Rational :=
      ⟨((((Traces.retained.get side).coordinate.sourcePartials.get 0).get 0).derivative 0).eval
          (Point.environment (⟨time, 0⟩ : Point Rational)),
        ((((Traces.retained.get side).coordinate.sourcePartials.get 0).get 1).derivative 0).eval
          (Point.environment (⟨time, 0⟩ : Point Rational))⟩
    coefficient side time =
      (⟨Connection.Geodesic.expressionValue flatFactor.factorization flatConnection actual.image
        (Point.Vector.transform actual.jacobian velocity) (Point.Vector.transform actual.jacobian velocity)
        (actual.pushforwardDerivative velocity velocity acceleration), 0⟩ : Canonical) := by
  let velocity := (sourcePreparations.get side).chartTangent time
  let acceleration : Point Rational :=
    ⟨((((Traces.retained.get side).coordinate.sourcePartials.get 0).get 0).derivative 0).eval
        (Point.environment (⟨time, 0⟩ : Point Rational)),
      ((((Traces.retained.get side).coordinate.sourcePartials.get 0).get 1).derivative 0).eval
        (Point.environment (⟨time, 0⟩ : Point Rational))⟩
  have actual := Connection.Geodesic.expressionValue_pullback_of_positive
    (pullback := physicalPullback) (mapData := unitMapData side time lower upper)
    (target := unitTargetConnection side time lower upper) (source := unitSourceConnection side time lower upper)
    (orientation := 1) (orientationSquare := by decide) (orientationPositive := unit_orientation side time lower upper)
    (targetExpressions := flatConnection) (sourceExpressions := sourceConnection)
    (targetRetained := rfl) (sourceRetained := rfl)
    flatFactor.factorization localFactor.factorization
    (flatFactor.density_defined _ (unitTargetAdmitted side time lower upper))
    (localFactor.density_defined _ (unitSourceAdmitted side time lower upper) (source_domain side time lower upper))
    (flatFactor.density_positive _ (unitTargetAdmitted side time lower upper))
    (localFactor.density_positive _ (unitSourceAdmitted side time lower upper) (source_domain side time lower upper))
    velocity velocity acceleration
  rewrite [Fraction.one_mul] at actual
  exact congrArg (fun rate : Rational => (⟨rate, 0⟩ : Canonical)) actual.symm

/-- The original cached Jacobian partials retain these exact finite coefficient identities. -/
private theorem jacobian_partial_identities :
    ((slopeExpressions.jacobianDerivatives.get 0).a).Identity (RationalFunction.constant 0) ∧
    ((slopeExpressions.jacobianDerivatives.get 0).b).Identity
      (RationalFunction.ofPolynomial (Sparse.mul (Sparse.constant (-2)) (Sparse.atom 1))) ∧
    ((slopeExpressions.jacobianDerivatives.get 0).c).Identity (RationalFunction.constant 0) ∧
    ((slopeExpressions.jacobianDerivatives.get 0).d).Identity (RationalFunction.constant 2) ∧
    ((slopeExpressions.jacobianDerivatives.get 1).a).Identity
      (RationalFunction.ofPolynomial (Sparse.mul (Sparse.constant (-2)) (Sparse.atom 1))) ∧
    ((slopeExpressions.jacobianDerivatives.get 1).b).Identity
      (RationalFunction.ofPolynomial (Sparse.mul (Sparse.constant (-2))
        (Sparse.add (Sparse.constant 1) (Sparse.atom 0)))) ∧
    ((slopeExpressions.jacobianDerivatives.get 1).c).Identity (RationalFunction.constant 2) ∧
    ((slopeExpressions.jacobianDerivatives.get 1).d).Identity (RationalFunction.constant 0) := by
  constructor
  · decide
  constructor
  · decide
  constructor
  · decide
  constructor
  · decide
  constructor
  · decide
  constructor
  · decide
  constructor <;> decide

/-- Both retained Jacobian partial matrices read the same original formal derivatives at any source point. -/
private theorem jacobian_partial_values (point : Point Rational) :
    Matrix.RationalFunctions.eval (Point.environment point) (slopeExpressions.jacobianDerivatives.get 0) =
      ⟨0, -2 * point.y, 0, 2⟩ ∧
    Matrix.RationalFunctions.eval (Point.environment point) (slopeExpressions.jacobianDerivatives.get 1) =
      ⟨-2 * point.y, -2 * (1 + point.x), 2, 0⟩ := by
  have first := slopeExpressions.jacobian_derivatives_defined point (slope_defined ⟨point.x, point.y⟩) 0
  have second := slopeExpressions.jacobian_derivatives_defined point (slope_defined ⟨point.x, point.y⟩) 1
  rcases jacobian_partial_identities with ⟨a, b, c, d, e, f, g, h⟩
  constructor
  · apply Matrix.ext
    · exact (a.eval _ first.1 (RationalFunction.defined_constant _ _)).trans
        (RationalFunction.eval_constant _ _)
    · apply (b.eval _ first.2.1 (RationalFunction.defined_ofPolynomial _ _)).trans
      rewrite [RationalFunction.eval_ofPolynomial, Sparse.eval_mul, Sparse.eval_constant, Sparse.eval_atom]
      rfl
    · exact (c.eval _ first.2.2.1 (RationalFunction.defined_constant _ _)).trans
        (RationalFunction.eval_constant _ _)
    · exact (d.eval _ first.2.2.2 (RationalFunction.defined_constant _ _)).trans
        (RationalFunction.eval_constant _ _)
  · apply Matrix.ext
    · apply (e.eval _ second.1 (RationalFunction.defined_ofPolynomial _ _)).trans
      rewrite [RationalFunction.eval_ofPolynomial, Sparse.eval_mul, Sparse.eval_constant, Sparse.eval_atom]
      rfl
    · apply (f.eval _ second.2.1 (RationalFunction.defined_ofPolynomial _ _)).trans
      rewrite [RationalFunction.eval_ofPolynomial, Sparse.eval_mul, Sparse.eval_add, Sparse.eval_constant,
        Sparse.eval_constant, Sparse.eval_atom]
      rfl
    · exact (g.eval _ second.2.2.1 (RationalFunction.defined_constant _ _)).trans
        (RationalFunction.eval_constant _ _)
    · exact (h.eval _ second.2.2.2 (RationalFunction.defined_constant _ _)).trans
        (RationalFunction.eval_constant _ _)

/-- The displayed retained radial-chart partial matrices give their exact product derivative with zero acceleration. -/
private theorem radial_acceleration (jacobian : Matrix Rational) (point velocity : Point Rational) :
    let first : Matrix Rational := ⟨0, -2 * point.y, 0, 2⟩
    let second : Matrix Rational := ⟨-2 * point.y, -2 * (1 + point.x), 2, 0⟩
    let original := Point.Vector.transform jacobian (⟨0, 0⟩ : Point Rational)
    let variation := Point.Vector.transform
      (Matrix.add (Matrix.scalarScale velocity.x first) (Matrix.scalarScale velocity.y second)) velocity
    (⟨original.x + variation.x, original.y + variation.y⟩ : Point Rational) =
      ⟨-4 * point.y * velocity.x * velocity.y - 2 * (1 + point.x) * velocity.y ^ 2,
        4 * velocity.x * velocity.y⟩ := by
  apply Point.ext <;> dsimp only [Point.Vector.transform, Matrix.add, Matrix.scalarScale] <;> ring1

/-- The genuine original map product derivative equals the retained physical line's formal acceleration. -/
public theorem physical_acceleration (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    let velocity := (sourcePreparations.get side).chartTangent time
    let acceleration : Point Rational :=
      ⟨((((Traces.retained.get side).coordinate.sourcePartials.get 0).get 0).derivative 0).eval
          (Point.environment (⟨time, 0⟩ : Point Rational)),
        ((((Traces.retained.get side).coordinate.sourcePartials.get 0).get 1).derivative 0).eval
          (Point.environment (⟨time, 0⟩ : Point Rational))⟩
    (Side.prepared side).tangent 1 time =
      (⟨((unitMapData side time lower upper).pushforwardDerivative velocity velocity acceleration).x,
        ((unitMapData side time lower upper).pushforwardDerivative velocity velocity acceleration).y⟩ :
          Pair Rational 1) := by
  let actual := unitMapData side time lower upper
  let point := (sourcePoints time).get side
  let velocity := (sourcePreparations.get side).chartTangent time
  let acceleration : Point Rational :=
    ⟨((((Traces.retained.get side).coordinate.sourcePartials.get 0).get 0).derivative 0).eval
        (Point.environment (⟨time, 0⟩ : Point Rational)),
      ((((Traces.retained.get side).coordinate.sourcePartials.get 0).get 1).derivative 0).eval
        (Point.environment (⟨time, 0⟩ : Point Rational))⟩
  have accelerationZero : acceleration = ⟨0, 0⟩ :=
    Point.ext (source_second_zero side 0 time lower upper) (source_second_zero side 1 time lower upper)
  have first : actual.derivatives.get 0 = (⟨0, -2 * point.y, 0, 2⟩ : Matrix Rational) :=
    (actual.derivatives_eq 0).trans (((jacobian_partial_values _).1).trans
      (congrArg (fun original : Point Rational => (⟨0, -2 * original.y, 0, 2⟩ : Matrix Rational))
        (source_point side time)))
  have second : actual.derivatives.get 1 =
      (⟨-2 * point.y, -2 * (1 + point.x), 2, 0⟩ : Matrix Rational) :=
    (actual.derivatives_eq 1).trans (((jacobian_partial_values _).2).trans
      (congrArg (fun original : Point Rational =>
        (⟨-2 * original.y, -2 * (1 + original.x), 2, 0⟩ : Matrix Rational)) (source_point side time)))
  have computed : actual.pushforwardDerivative velocity velocity acceleration =
      (⟨-4 * point.y * velocity.x * velocity.y - 2 * (1 + point.x) * velocity.y ^ 2,
        4 * velocity.x * velocity.y⟩ : Point Rational) := by
    dsimp only [Point.RationalMap.Differential.pushforwardDerivative,
      Point.RationalMap.Differential.jacobianVariation]
    rewrite [accelerationZero, first, second]
    exact radial_acceleration actual.jacobian point velocity
  have retained := physical_tangent side time
  dsimp only at retained
  exact retained.trans ((congrArg (fun image : Point Rational => (⟨image.x, image.y⟩ : Pair Rational 1))
    computed).trans (congrArg (fun original : Point Rational =>
      (⟨-4 * point.y * original.x * original.y - 2 * (1 + point.x) * original.y ^ 2,
        4 * original.x * original.y⟩ : Pair Rational 1)) (source_tangent side time))).symm

/-- The original constant target connection has zero contraction from its same retained first metric bank. -/
private theorem target_along_zero (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1)
    (velocity : Point Rational) : (unitTargetConnection side time lower upper).along velocity = ⟨0, 0, 0, 0⟩ := by
  have first (direction : Fin 2) : (unitTargetData side time lower upper).first.get direction = ⟨0, 0, 0, 0⟩ :=
    ((unitTargetData side time lower upper).first_original direction).trans
      (Field.constant_derivative _ _ direction)
  dsimp only [Connection.along]
  rewrite [(unitTargetConnection side time lower upper).forms_zero_of_first first 0,
    (unitTargetConnection side time lower upper).forms_zero_of_first first 1]
  apply Matrix.ext <;> dsimp only [Matrix.add, Matrix.scalarScale] <;> ring1

/-- The retained flat target expression reads the actual ordinary turning of any supplied nonzero field. -/
private theorem target_intrinsic (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1)
    (velocity derivative : Point Rational) :
    Connection.Geodesic.expressionValue flatFactor.factorization flatConnection
      (unitMapData side time lower upper).image velocity velocity derivative =
      Turn.Differential.eta (⟨velocity.x, velocity.y⟩ : Pair Rational 1) ⟨derivative.x, derivative.y⟩ := by
  apply (Connection.Geodesic.expressionValue_eq flatFactor.factorization flatConnection rfl
    (unitTargetConnection side time lower upper) velocity velocity derivative).trans
  have form : (unitTargetData side time lower upper).form = Gram.euclidean :=
    (unitTargetData side time lower upper).form_eq.trans
      (Field.constant_formAt Gram.euclidean (unitMapData side time lower upper).image)
  dsimp only [Connection.Geodesic.value, Connection.covariantDerivative]
  rewrite [target_along_zero, form, RationalFunction.eval_constant]
  rewrite [Fraction.one_mul]
  dsimp only [Turn.Differential.eta]
  apply congrArg₂ (fun numerator denominator : Rational => numerator / denominator)
  · dsimp only [Point.Determinant.positionDeterminant]
    ring1
  · exact Gram.diagonal_quadrance 1 velocity

/-- Genuine local metric and frame derivatives identify the original physical programme coefficient. -/
public theorem coefficient_original (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    coefficient side time = (Side.prepared side).turningCoefficient 1 time := by
  have source := coefficient_pullback side time lower upper
  dsimp only at source
  rewrite [target_intrinsic] at source
  have position : (Side.prepared side).position 1 time =
      (⟨(Point.Vector.transform (unitMapData side time lower upper).jacobian
        ((sourcePreparations.get side).chartTangent time)).x,
        (Point.Vector.transform (unitMapData side time lower upper).jacobian
        ((sourcePreparations.get side).chartTangent time)).y⟩ : Pair Rational 1) := by
    rewrite [physical_position, (unitMapData side time lower upper).jacobian_eq,
      Jacobian.jacobian_value, source_point, source_tangent]
    apply Pair.ext
    · dsimp only [Point.Vector.transform]
      ring1
    · rfl
  have tangent := physical_acceleration side time lower upper
  dsimp only at tangent
  rewrite [← position, ← tangent] at source
  exact source.trans ((Side.prepared side).turningCoefficient_unit 1 time).symm

/-- The same original physical source genuinely admits the local intrinsic geodesic coefficient. -/
public theorem admitted (side : Fin 4) :
    (PhysicalSources.source false side).program.Admits (coefficient side) :=
  (Side.admitted side).congr fun time lower upper => (coefficient_original side time lower upper).symm

/-- The intrinsic reading retains one original physical observation and the two original summand heads. -/
public abbrev ObservedReading (side : Fin 4) :=
  RefinementProgram.Observation (PhysicalSources.source false side).program ×
    Equivalence.NamedEquivalent (physicalObservations.get side).output.name
      (CoherentNamed.add (observations.get side).output (frameObservations.get side).output).name

/-- Complete each missing intrinsic comparison once beside its same retained physical observation.

The actual local frame and density readbacks derive the output addition.
All three programmes and complete output observations are the old supplied
objects; neither a positive global extension nor a source balance is input.
-/
@[expose] public def comparisons : DependentVector ObservedReading := .ofFn fun side =>
  let original := physicalObservations.get side
  (original,
    (retained.get side).geodesic_addition (parameter := 1) localFactor.factorization sourceScaled
      (unitSourceAdmitted side) (unitSourceData side) (fun _ _ _ => rfl)
      (unitSourceConnection side) (unitSourceDifferential side)
      (fun time lower upper => localFactor.parameterMap
        (unitSourceData side time lower upper) (source_domain side time lower upper))
      (fun time lower upper => localFactor.frame
        (unitSourceData side time lower upper) (source_domain side time lower upper))
      (fun time lower upper => localFactor.density_defined _
        (unitSourceAdmitted side time lower upper) (source_domain side time lower upper))
      (fun time lower upper => localFactor.parameterMap_factor
        (unitSourceData side time lower upper) (source_domain side time lower upper))
      (source_defined side) (fun time _ _ => nonzero side time)
      (PhysicalSources.source false side).program (programs.get side) (angularPrograms.get side)
      (admitted side) (program_admitted side) (unit_source_admitted side)
      original.output (observations.get side).output (frameObservations.get side).output
      original.output_original (observations.get side).output_original (frameObservations.get side).output_original)

/-- Each completed intrinsic reading preserves the entire original physical observation. -/
public theorem comparison_observation (side : Fin 4) :
    (comparisons.get side).1 = physicalObservations.get side := by
  dsimp only [comparisons]
  rewrite [DependentVector.ofFn_get]
  rfl

/-- Read the saved intrinsic frame-plus-connection controller without reconstructing any preparation. -/
private def reading (side : Fin 4) : Equivalence.NamedEquivalent
    (physicalObservations.get side).output.name
    (CoherentNamed.add (observations.get side).output (frameObservations.get side).output).name :=
  (comparisons.get side).2

end Jacobian.Boundary.PhysicalSources.Relative.Geodesic

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
